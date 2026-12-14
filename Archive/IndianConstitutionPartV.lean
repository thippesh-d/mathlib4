/-
Copyright (c) 2026 The Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

/-!
Semantic model of selected provisions of Part V (The Union, Arts. 52–151) of the Constitution of
India (text as on 10 September 2026): the President and Vice-President (Chapter I), Parliament
(Chapter II), legislative procedure, ordinances (Chapter III) and the appointment/removal rules of
Supreme Court Judges (Chapter IV).

Conventions as in `IndianConstitutionPartIII.lean`: numeric thresholds in the text are proved
exactly; open-textured notions (e.g. "satisfied", "misbehaviour") are abstract flags.
Art. 74's proviso and Art. 75(1A) are included in their current form.

Not modelled: the Comptroller and Auditor-General (Arts. 148–151), financial procedure
(Arts. 112–117), privileges (Arts. 105–106), the jurisdiction of the Supreme Court
(Arts. 131–144), pardons (Art. 72) and the full oaths.   No Mathlib import.
-/

@[expose] public section

namespace IndianConstitutionPartV

/-! ## Chapter I: the Executive -/

/-! ### Art. 54–55: election of the President -/

/-- Art. 55(2)(a),(b): votes of an elected member of a State Legislative Assembly:
multiples of one thousand in `population / members`, plus one if the remainder is ≥ 500. -/
def assemblyMemberVotes (population members : Nat) : Nat :=
  let q := population / members
  q / 1000 + (if 500 ≤ q % 1000 then 1 else 0)

/-- Art. 55(2)(c): votes of an elected Member of Parliament: total assembly votes divided by
the number of elected MPs, fractions exceeding one-half counted as one, others disregarded. -/
def mpVotes (totalAssemblyVotes mps : Nat) : Nat :=
  totalAssemblyVotes / mps + (if mps < 2 * (totalAssemblyVotes % mps) then 1 else 0)

theorem assembly_rounding_up : assemblyMemberVotes 150000 100 = 2 := by decide
theorem assembly_rounding_down : assemblyMemberVotes 149900 100 = 1 := by decide
theorem assembly_exactly_five_hundred_rounds_up : assemblyMemberVotes 1500 1 = 2 := by decide
theorem mp_fraction_exactly_half_disregarded : mpVotes 5 2 = 2 := by decide
theorem mp_fraction_over_half_counted : mpVotes 8 3 = 3 := by decide

/-- Art. 55(2): by construction the Union and the States have (almost) equal weight.
Here: with 4 MPs and total assembly votes 400, each MP has exactly 100 votes. -/
theorem parity_example : mpVotes 400 4 = 100 := by decide

/-! ### Arts. 56–59, 63–69: term, eligibility, conditions of office -/

/-- Art. 58(1),(2): qualifications for election as President. -/
def PresidentEligible (citizen : Bool) (age : Nat) (qualifiedForHoP holdsOfficeOfProfit : Bool) :
    Prop :=
  citizen = true ∧ 35 ≤ age ∧ qualifiedForHoP = true ∧ holdsOfficeOfProfit = false

/-- Art. 66(3),(4): Vice-President; must be qualified for the Council of States. -/
def VicePresidentEligible (citizen : Bool) (age : Nat) (qualifiedForCoS holdsOfficeOfProfit :
    Bool) :
    Prop :=
  citizen = true ∧ 35 ≤ age ∧ qualifiedForCoS = true ∧ holdsOfficeOfProfit = false

instance (c : Bool) (a : Nat) (q h : Bool) : Decidable (PresidentEligible c a q h) := by
  unfold PresidentEligible; infer_instance
instance (c : Bool) (a : Nat) (q h : Bool) : Decidable (VicePresidentEligible c a q h) := by
  unfold VicePresidentEligible; infer_instance

theorem president_age_boundary :
    PresidentEligible true 35 true false ∧ ¬ PresidentEligible true 34 true false := by decide

theorem office_of_profit_disqualifies : ¬ PresidentEligible true 60 true true := by decide

/-- Arts. 56(1), 67: both offices run for five years (years) and the incumbent continues until
the successor enters upon office. -/
def termYears : Nat := 5

def inOffice (yearsSinceEntry : Nat) (successorEntered : Bool) : Bool :=
  decide (yearsSinceEntry < termYears) || !successorEntered

theorem holds_over_after_term : inOffice 5 false = true ∧ inOffice 5 true = false := by decide

/-- Art. 57: a person who has held office as President is eligible for re-election
(no term limit). -/
def ReEligible (_previousTerms : Nat) : Bool := true

theorem no_term_limit (n : Nat) : ReEligible n = true := rfl

/-- Art. 59(1): a member of Parliament or of a State Legislature elected President is deemed
to have vacated the seat on the date he enters office.  Likewise Art. 66(2) for the VP. -/
def SeatAfterElection (memberOfLegislature : Bool) (enteredOffice : Bool) : Bool :=
  memberOfLegislature && !enteredOffice

theorem seat_vacated_on_entering_office :
    SeatAfterElection true true = false := rfl

/-- Art. 65: acting President.  The Vice-President acts as President on a vacancy or while the
President is unable to discharge functions, and then has all powers and immunities of the
President (Art. 65(3)) while not performing the duties of Chairman of the Council of States
(Art. 64 proviso). -/
structure OfficeState where
  presidentAvailable : Bool
  vicePresidentAvailable : Bool

inductive Acting
  | president | vicePresident | nobody
  deriving DecidableEq, Repr

def whoActs (s : OfficeState) : Acting :=
  if s.presidentAvailable then .president
  else if s.vicePresidentAvailable then .vicePresident
  else .nobody

theorem vp_acts_when_president_absent :
    whoActs ⟨false, true⟩ = .vicePresident := rfl

theorem president_acts_if_available (v : Bool) : whoActs ⟨true, v⟩ = .president := rfl

/-- Art. 64 proviso: the VP does not perform the Chairman's duties while acting as President. -/
def VPChairsCouncil (actingAsPresident : Bool) : Bool := !actingAsPresident

theorem vp_does_not_chair_while_acting : VPChairsCouncil true = false := rfl

/-! ### Arts. 61 and 67: removal -/

/-- Art. 61(2): a charge of violating the Constitution can be preferred by a House only by a
resolution (a) after at least fourteen days' notice signed by ≥ one-fourth of the total members
and (b) passed by at least two-thirds of the **total membership**. -/
def ChargePreferred (noticeDays signers yes total : Nat) : Prop :=
  14 ≤ noticeDays ∧ total ≤ 4 * signers ∧ 2 * total ≤ 3 * yes

/-- Art. 61(4): removal needs a resolution by two-thirds of the total membership of the
investigating House declaring the charge sustained. -/
def RemovalResolution (yes total : Nat) : Prop := 2 * total ≤ 3 * yes

instance (a b c d : Nat) : Decidable (ChargePreferred a b c d) := by
  unfold ChargePreferred; infer_instance
instance (a b : Nat) : Decidable (RemovalResolution a b) := by
  unfold RemovalResolution; infer_instance

theorem short_notice_invalid : ¬ ChargePreferred 13 100 400 500 := by decide
theorem valid_charge : ChargePreferred 14 125 334 500 := by decide
theorem two_thirds_of_total_not_of_present : ¬ ChargePreferred 20 200 300 500 := by decide

/-- Art. 67(b): the Vice-President can be removed by a resolution of the Council of States
passed by a majority of all the then members and agreed to by the House of the People,
with at least fourteen days' notice. -/
def VPRemoved (noticeDays csYes csMembers : Nat) (hopAgrees : Bool) : Prop :=
  14 ≤ noticeDays ∧ csMembers < 2 * csYes ∧ hopAgrees = true

theorem vp_removal_needs_both_houses (n y m : Nat) : ¬ VPRemoved n y m false := by
  unfold VPRemoved; intro h; cases h.2.2

/-- A resolution carried by two-thirds of the total membership (Art. 61(4)) is in particular a
majority of the total membership. -/
theorem removal_implies_total_majority (yes total : Nat) (hpos : 0 < total)
    (h : RemovalResolution yes total) : total < 2 * yes := by
  unfold RemovalResolution at h; omega

/-! ### Arts. 74–75: Council of Ministers -/

/-- Art. 74(1) with proviso: the President acts in accordance with the advice; he may require
reconsideration once, but must follow the advice tendered after reconsideration. -/
def presidentActsOn {A : Type} (first second : A) (returnedForReconsideration : Bool) : A :=
  if returnedForReconsideration then second else first

theorem president_follows_latest_advice {A : Type} (a b : A) :
    presidentActsOn a b true = b ∧ presidentActsOn a b false = a := ⟨rfl, rfl⟩

/-- Art. 75(1A): the Council of Ministers (including the Prime Minister) may not exceed fifteen
per cent. of the total number of members of the House of the People. -/
def CouncilSizeOK (ministers hopMembers : Nat) : Prop := 100 * ministers ≤ 15 * hopMembers

instance (a b : Nat) : Decidable (CouncilSizeOK a b) := by unfold CouncilSizeOK; infer_instance

/-- With 543 members, the maximum is 81 (15 % of 543 = 81.45). -/
theorem council_size_543 : CouncilSizeOK 81 543 ∧ ¬ CouncilSizeOK 82 543 := by decide

/-- Art. 75(5): a Minister who is not a member of either House for six consecutive months
ceases to be a Minister at the expiration of that period. -/
def StillMinister (monthsNotAMember : Nat) : Prop := monthsNotAMember < 6

instance (m : Nat) : Decidable (StillMinister m) := by unfold StillMinister; infer_instance

theorem six_month_rule : StillMinister 5 ∧ ¬ StillMinister 6 := by decide

/-- Art. 75(3): collective responsibility to the House of the People: the Council survives
only while it commands the House. -/
def CouncilContinues (commandsConfidenceOfHoP : Bool) : Bool := commandsConfidenceOfHoP

/-! ## Chapter II: Parliament -/

/-- Art. 84(b): minimum age for the Council of States (30) and the House of the People (25). -/
inductive House | councilOfStates | houseOfThePeople
  deriving DecidableEq, Repr

def minAge : House → Nat
  | .councilOfStates => 30
  | .houseOfThePeople => 25

theorem min_ages : minAge .councilOfStates = 30 ∧ minAge .houseOfThePeople = 25 := ⟨rfl, rfl⟩

/-- Art. 83(2): the House of the People continues for five years from its first meeting, unless
sooner dissolved; the term may be extended during an Emergency by at most one year at a time
(Parliament by law) and never beyond six months after the Emergency ceases. -/
def HoPTermYears : Nat := 5

def HoPTermExtensionOK (emergencyInOperation : Bool) (extensionMonths : Nat)
    (monthsBeyondEmergency : Nat) : Prop :=
  emergencyInOperation = true ∧ extensionMonths ≤ 12 ∧ monthsBeyondEmergency ≤ 6

theorem no_extension_without_emergency (m b : Nat) : ¬ HoPTermExtensionOK false m b := by
  unfold HoPTermExtensionOK; intro h; cases h.1

/-- Art. 85(1): six months shall not intervene between the last sitting of a session and the
first sitting of the next (at least two sessions a year in effect). -/
def SessionGapOK (monthsBetweenSessions : Nat) : Prop := monthsBetweenSessions < 6

instance (m : Nat) : Decidable (SessionGapOK m) := by unfold SessionGapOK; infer_instance

theorem session_gap : SessionGapOK 5 ∧ ¬ SessionGapOK 6 := by decide

/-- Art. 100(1): questions are decided by a majority of members present and voting, other than
the presiding officer, who has a casting vote on a tie only. -/
inductive Outcome | passed | defeated
  deriving DecidableEq, Repr

def decide100 (yes no : Nat) (castingVoteForYes : Bool) : Outcome :=
  if no < yes then .passed
  else if yes < no then .defeated
  else if castingVoteForYes then .passed else .defeated

theorem tie_goes_to_casting_vote :
    decide100 10 10 true = .passed ∧ decide100 10 10 false = .defeated := ⟨rfl, rfl⟩

theorem casting_vote_irrelevant_without_tie (y n : Nat) (h : n < y) (c : Bool) :
    decide100 y n c = .passed := by
  unfold decide100; simp [h]

/-- Art. 100(3): until Parliament provides otherwise, the quorum is one-tenth of the total
membership. -/
def HasQuorum (present total : Nat) : Prop := total ≤ 10 * present

instance (a b : Nat) : Decidable (HasQuorum a b) := by unfold HasQuorum; infer_instance

theorem quorum_example : HasQuorum 55 543 ∧ ¬ HasQuorum 54 543 := by decide

/-! ### Arts. 107–111: how a Bill becomes law -/

/-- Art. 107(2): a (non-money) Bill is passed only if agreed to by both Houses. -/
def PassedByBothHouses (hop cos : Bool) : Bool := hop && cos

/-- Art. 108: joint sitting for deadlock, not available for Money Bills.  It requires that
the Bill was rejected by the other House, or the Houses finally disagree, or more than six
months elapsed without the other House passing it (excluding periods of prorogation or of
adjournment for more than four consecutive days — Art. 108(2)). -/
def DeadlockForJointSitting (rejected finalDisagreement : Bool) (monthsElapsed : Nat)
    (isMoneyBill : Bool) : Bool :=
  !isMoneyBill && (rejected || finalDisagreement || decide (6 < monthsElapsed))

theorem no_joint_sitting_for_money_bill (a b : Bool) (m : Nat) :
    DeadlockForJointSitting a b m true = false := by
  simp [DeadlockForJointSitting]

/-- Art. 108(4): at the joint sitting the Bill is passed by a majority of the total number of
members of both Houses *present and voting*. -/
def JointSittingPasses (yes no : Nat) : Prop := no < yes

instance (a b : Nat) : Decidable (JointSittingPasses a b) := by
  unfold JointSittingPasses; infer_instance

/-- Art. 109: Money Bills.  They are not introduced in the Council of States; after the House
of the People passes one, the Council has 14 days; whatever it recommends (or does nothing),
the Bill is deemed passed by both Houses. -/
def MoneyBillDeemedPassed (hopPassed : Bool) (daysSinceTransmission : Nat)
    (councilReturned : Bool) : Bool :=
  hopPassed && (councilReturned || decide (14 ≤ daysSinceTransmission))

theorem council_cannot_block_money_bill (d : Nat) (h : 14 ≤ d) :
    MoneyBillDeemedPassed true d false = true := by
  simp [MoneyBillDeemedPassed, h]

theorem money_bill_needs_hop (d : Nat) (r : Bool) :
    MoneyBillDeemedPassed false d r = false := by
  simp [MoneyBillDeemedPassed]

/-- Art. 110(3): the Speaker's decision that a Bill is a Money Bill is final. -/
def IsMoneyBill (speakerCertifies : Bool) : Bool := speakerCertifies

/-- Art. 111: the President either assents or withholds assent; he may return a Bill that is
not a Money Bill once for reconsideration; if it is passed again he shall not withhold assent. -/
inductive PresidentAction
  | assent | withhold | returnForReconsideration
  deriving DecidableEq, Repr

/-- Whether the action is permitted, given whether the Bill is a Money Bill and whether this
is a re-presentation after reconsideration. -/
def ActionPermitted (isMoneyBill representedAfterReturn : Bool) : PresidentAction → Bool
  | .assent => true
  | .withhold => !representedAfterReturn
  | .returnForReconsideration => !isMoneyBill && !representedAfterReturn

theorem money_bill_cannot_be_returned (r : Bool) :
    ActionPermitted true r .returnForReconsideration = false := by
  simp [ActionPermitted]

theorem cannot_withhold_after_reconsideration (m : Bool) :
    ActionPermitted m true .withhold = false := by simp [ActionPermitted]

theorem can_always_assent (m r : Bool) : ActionPermitted m r .assent = true := rfl

/-! ## Chapter III: ordinances (Art. 123) -/

/-- Art. 123(2): an Ordinance has the force of an Act, but ceases to operate at the expiration of
six weeks from the reassembly of Parliament, or on the passing of disapproving resolutions by both
Houses, and may be withdrawn at any time by the President. -/
def OrdinanceInForce (weeksSinceReassembly : Nat) (bothHousesDisapproved withdrawn : Bool) : Bool :=
  decide (weeksSinceReassembly < 6) && !bothHousesDisapproved && !withdrawn

theorem ordinance_lapses_after_six_weeks (d w : Bool) :
    OrdinanceInForce 6 d w = false := by simp [OrdinanceInForce]

theorem one_house_disapproval_not_enough :
    OrdinanceInForce 2 false false = true := by decide

/-- Art. 123(1): an Ordinance can only be promulgated when both Houses are not in session. -/
def CanPromulgate (bothHousesInSession : Bool) : Bool := !bothHousesInSession

theorem no_ordinance_during_session : CanPromulgate true = false := rfl

/-! ## Chapter IV: the Supreme Court (Art. 124) -/

/-- Art. 124(3): qualification for appointment as a Supreme Court Judge: citizen of India and
(a) ≥ 5 years a High Court Judge, or (b) ≥ 10 years an advocate of a High Court, or (c) in the
opinion of the President a distinguished jurist. -/
def SCJudgeQualified (citizen : Bool) (yearsHCJudge yearsAdvocate : Nat)
    (distinguishedJurist : Bool) : Prop :=
  citizen = true ∧ (5 ≤ yearsHCJudge ∨ 10 ≤ yearsAdvocate ∨ distinguishedJurist = true)

instance (c : Bool) (a b : Nat) (d : Bool) : Decidable (SCJudgeQualified c a b d) := by
  unfold SCJudgeQualified; infer_instance

theorem sc_qualification_examples :
    SCJudgeQualified true 5 0 false ∧ SCJudgeQualified true 0 10 false ∧
      SCJudgeQualified true 0 0 true ∧ ¬ SCJudgeQualified true 4 9 false ∧
      ¬ SCJudgeQualified false 20 20 true := by decide

/-- Art. 124(4): removal of a Judge needs an address by *each* House supported by a majority of
its total membership and by two-thirds of the members present and voting, presented in the same
session, on the ground of proved misbehaviour or incapacity. -/
structure HouseAddress where
  total : Nat
  yes : Nat
  no : Nat

def HouseAddress.Supports (a : HouseAddress) : Prop :=
  a.total < 2 * a.yes ∧ 2 * (a.yes + a.no) ≤ 3 * a.yes

def JudgeRemovable (cos hop : HouseAddress) (sameSession : Bool)
    (provedMisbehaviourOrIncapacity : Bool) : Prop :=
  cos.Supports ∧ hop.Supports ∧ sameSession = true ∧ provedMisbehaviourOrIncapacity = true

theorem judge_removal_needs_both_houses (cos hop : HouseAddress) (s p : Bool)
    (h : JudgeRemovable cos hop s p) : cos.Supports ∧ hop.Supports := ⟨h.1, h.2.1⟩

theorem judge_removal_needs_ground (cos hop : HouseAddress) (s : Bool) :
    ¬ JudgeRemovable cos hop s false := by
  unfold JudgeRemovable; intro h; cases h.2.2.2

/-- The impeachment threshold of Art. 61 (two-thirds of the total membership) is strictly
stronger than the "special majority" of Arts. 124(4) and 368(2): if two-thirds of the *total*
membership vote yes, then both limbs of the special majority hold. -/
theorem impeachment_threshold_implies_special_majority (total yes no : Nat)
    (hpos : 0 < total) (hvotes : yes + no ≤ total) (h : RemovalResolution yes total) :
    total < 2 * yes ∧ 2 * (yes + no) ≤ 3 * yes := by
  unfold RemovalResolution at h; omega

end IndianConstitutionPartV
