/-
Copyright (c) 2026 The Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

/-!
Semantic model of selected provisions of Part VI (The States, Arts. 152–237) of the Constitution of
India (text as on 10 September 2026): the Governor, the State Council of Ministers, State
Legislatures, how State Bills become law (including reservation for the President), ordinances,
and the appointment of High Court Judges.

Conventions as in the other `IndianConstitution*.lean` files: numeric thresholds in the text are
proved exactly; open-textured notions ("satisfied", "in his discretion", "misbehaviour") are
abstract flags.  Not modelled: the list of States with Legislative Councils (Art. 168(1)),
financial procedure (Arts. 202–207), privileges (Arts. 194–195), the Panchayat-like provisions for
subordinate courts beyond Art. 233, and the Governor's special responsibilities under Art. 371.
No Mathlib import.
-/

@[expose] public section

namespace IndianConstitutionPartVI

/-! ## Chapter II: the Governor -/

/-- Art. 157: a Governor must be a citizen of India aged at least 35. -/
def GovernorEligible (citizen : Bool) (age : Nat) : Prop := citizen = true ∧ 35 ≤ age

instance (c : Bool) (a : Nat) : Decidable (GovernorEligible c a) := by
  unfold GovernorEligible; infer_instance

theorem governor_age_boundary :
    GovernorEligible true 35 ∧ ¬ GovernorEligible true 34 ∧ ¬ GovernorEligible false 50 := by
  decide

/-- Art. 156(1): the Governor holds office during the pleasure of the President; Art. 156(3):
nominal term of five years, but he continues until his successor enters upon office. -/
def Governor.inOffice (yearsSinceEntry : Nat) (successorEntered : Bool)
    (presidentWithdrewPleasure resigned : Bool) : Bool :=
  !presidentWithdrewPleasure && !resigned &&
    (decide (yearsSinceEntry < 5) || !successorEntered)

theorem governor_holds_over : Governor.inOffice 5 false false false = true := by decide
theorem governor_term_ends_with_successor : Governor.inOffice 5 true false false = false := by
  decide
theorem governor_serves_at_presidents_pleasure (y : Nat) (s r : Bool) :
    Governor.inOffice y s true r = false := by simp [Governor.inOffice]

/-- Art. 158(1),(2),(4): the Governor holds no seat in Parliament or a State Legislature (the
seat is vacated on entering office), no other office of profit, and his emoluments and
allowances are not diminished during his term. -/
def EmolumentsNotDiminished (before after : Nat) : Prop := before ≤ after

theorem emoluments_example : EmolumentsNotDiminished 100 100 ∧ ¬ EmolumentsNotDiminished 100 90 :=
    by
  unfold EmolumentsNotDiminished; decide

/-! ## Art. 163–164: Council of Ministers -/

/-- Art. 163(1): the Governor acts on the aid and advice of the Council of Ministers, except in so
far as he is by or under the Constitution required to act in his discretion.  Art. 163(2): in
a dispute whether a matter is one of discretion, the Governor's decision is final. -/
inductive GovernorCapacity | onAdvice | inDiscretion
  deriving DecidableEq, Repr

def capacity (matterIsDiscretionary : Bool) (governorDeclaresDiscretionary : Bool) :
    GovernorCapacity :=
  if matterIsDiscretionary || governorDeclaresDiscretionary then .inDiscretion else .onAdvice

theorem governor_declaration_is_final (m : Bool) :
    capacity m true = .inDiscretion := by simp [capacity]

theorem default_is_ministerial_advice : capacity false false = .onAdvice := rfl

/-- Art. 164(1A): the Council of Ministers (including the Chief Minister) may not exceed fifteen
per cent. of the members of the Legislative Assembly, but may not be fewer than twelve. -/
def StateCouncilSizeOK (ministers assemblyMembers : Nat) : Prop :=
  100 * ministers ≤ 15 * assemblyMembers ∧ 12 ≤ ministers

instance (m a : Nat) : Decidable (StateCouncilSizeOK m a) := by
  unfold StateCouncilSizeOK; infer_instance

/-- In an Assembly of 60 members, 15 % is 9, but the minimum of twelve prevails: with the two
rules both applied no council is valid unless `12 ≤ 15 % of members`, i.e. unless the
Assembly has at least 80 members. -/
theorem small_assembly_has_no_valid_council : ∀ m, ¬ StateCouncilSizeOK m 60 := by
  intro m; unfold StateCouncilSizeOK; omega

theorem assembly_of_80_allows_exactly_twelve :
    StateCouncilSizeOK 12 80 ∧ ¬ StateCouncilSizeOK 13 80 := by decide

/-- The smallest Assembly size that admits any legal council is 80. -/
theorem min_assembly_for_council (a : Nat) (h : ∃ m, StateCouncilSizeOK m a) : 80 ≤ a := by
  obtain ⟨m, hm⟩ := h
  unfold StateCouncilSizeOK at hm; omega

/-- Art. 164(4): a Minister who is not a member of the State Legislature for six consecutive
months ceases to be a Minister. -/
def StillStateMinister (monthsNotAMember : Nat) : Prop := monthsNotAMember < 6

/-- Art. 164(2): collective responsibility to the Legislative Assembly. -/
def CouncilContinues (commandsAssembly : Bool) : Bool := commandsAssembly

/-! ## Chapter III: the State Legislature -/

/-- Art. 170(1): a Legislative Assembly has not fewer than sixty and not more than five hundred
members chosen by direct election (subject to Art. 333 and special rules for small States). -/
def AssemblySizeOK (members : Nat) : Prop := 60 ≤ members ∧ members ≤ 500

instance (m : Nat) : Decidable (AssemblySizeOK m) := by unfold AssemblySizeOK; infer_instance

theorem assembly_size_bounds : AssemblySizeOK 60 ∧ AssemblySizeOK 500 ∧
    ¬ AssemblySizeOK 59 ∧ ¬ AssemblySizeOK 501 := by decide

/-- Art. 171(1): a Legislative Council has at most one-third the members of the Assembly and
in no case fewer than forty. -/
def CouncilSizeOK (councilMembers assemblyMembers : Nat) : Prop :=
  3 * councilMembers ≤ assemblyMembers ∧ 40 ≤ councilMembers

instance (c a : Nat) : Decidable (CouncilSizeOK c a) := by unfold CouncilSizeOK; infer_instance

/-- A State with an Assembly under 120 members can never have a Legislative Council. -/
theorem small_assembly_has_no_council (c a : Nat) (h : a < 120) : ¬ CouncilSizeOK c a := by
  unfold CouncilSizeOK; omega

theorem council_size_example : CouncilSizeOK 40 120 ∧ ¬ CouncilSizeOK 39 200 := by decide

/-- Art. 171(3): the composition of the Council, as fractions of its total (in twelfths):
local authorities one-third, graduates one-twelfth, teachers one-twelfth, members of the
Assembly one-third, remainder nominated by the Governor (cl. (3)(e)). -/
def councilTwelfths : List Nat := [4, 1, 1, 4]   -- (a), (b), (c), (d)

theorem governor_nominates_one_sixth :
    12 - councilTwelfths.sum = 2 := by decide

/-- Art. 172(1): the Assembly lasts five years from its first meeting unless sooner dissolved;
during an Emergency Parliament may extend by at most one year at a time and never beyond six
months after the Emergency ceases.  The Council is not subject to dissolution; one-third retire
every second year (Art. 172(2)). -/
def AssemblyTermExtensionOK (emergencyInOperation : Bool) (extensionMonths monthsBeyondEmergency :
    Nat) :
    Prop :=
  emergencyInOperation = true ∧ extensionMonths ≤ 12 ∧ monthsBeyondEmergency ≤ 6

theorem no_extension_without_emergency (m b : Nat) : ¬ AssemblyTermExtensionOK false m b := by
  unfold AssemblyTermExtensionOK; intro h; cases h.1

/-- Art. 173(b): minimum age 25 for the Assembly, 30 for the Council. -/
inductive StateHouse | assembly | council
  deriving DecidableEq, Repr

def minAge : StateHouse → Nat
  | .assembly => 25
  | .council => 30

theorem state_min_ages : minAge .assembly = 25 ∧ minAge .council = 30 := ⟨rfl, rfl⟩

/-- Art. 174(1): six months shall not intervene between sessions. -/
def SessionGapOK (monthsBetween : Nat) : Prop := monthsBetween < 6

/-- Art. 191(1): grounds of disqualification (any one disqualifies). -/
structure PersonFacts where
  holdsOfficeOfProfit : Bool
  declaredUnsoundMind : Bool
  undischargedInsolvent : Bool
  notCitizenOrForeignAllegiance : Bool
  disqualifiedByParliamentLaw : Bool
  disqualifiedUnderTenthSchedule : Bool

def PersonFacts.Disqualified (p : PersonFacts) : Bool :=
  p.holdsOfficeOfProfit || p.declaredUnsoundMind || p.undischargedInsolvent ||
    p.notCitizenOrForeignAllegiance || p.disqualifiedByParliamentLaw ||
    p.disqualifiedUnderTenthSchedule

theorem insolvent_is_disqualified (p : PersonFacts) (h : p.undischargedInsolvent = true) :
    p.Disqualified = true := by simp [PersonFacts.Disqualified, h]

/-- Art. 169: Parliament may by law abolish or create a Legislative Council if the Assembly passes
a resolution by a majority of its total membership **and** two-thirds of the members present and
voting.  Art. 169(3): such a law is not an amendment of the Constitution for the purposes of
Art. 368 (so no State ratification is required). -/
structure AssemblyResolution where
  total : Nat
  yes : Nat
  no : Nat

def AssemblyResolution.Passes (r : AssemblyResolution) : Prop :=
  r.total < 2 * r.yes ∧ 2 * (r.yes + r.no) ≤ 3 * r.yes

def CanChangeCouncil (r : AssemblyResolution) (parliamentLaw : Bool) : Prop :=
  r.Passes ∧ parliamentLaw = true

theorem council_abolition_needs_assembly_resolution (r : AssemblyResolution) (l : Bool)
    (h : CanChangeCouncil r l) : r.Passes := h.1

/-- Art. 169(3): changing a Council needs no ratification by the States, unlike the Art. 368(2)
proviso. -/
def Art169NeedsStateRatification : Bool := false

/-! ## Arts. 200–201: assent to State Bills -/

inductive GovernorAction
  | assent | withhold | reserveForPresident | returnForReconsideration
  deriving DecidableEq, Repr

/-- Art. 200: the Governor may assent, withhold assent, reserve the Bill for the President, or
return it (unless it is a Money Bill) for reconsideration; after reconsideration he shall not
withhold assent.  Second proviso: he shall *not assent to but shall reserve* any Bill that would so
derogate from the powers of the High Court as to endanger its constitutional position. -/
def GovernorActionPermitted (isMoneyBill representedAfterReturn derogatesFromHighCourt : Bool) :
    GovernorAction → Bool
  | .assent => !derogatesFromHighCourt
  | .withhold => !representedAfterReturn && !derogatesFromHighCourt
  | .reserveForPresident => true
  | .returnForReconsideration => !isMoneyBill && !representedAfterReturn && !derogatesFromHighCourt

theorem governor_cannot_assent_to_bill_endangering_high_court (m r : Bool) :
    GovernorActionPermitted m r true .assent = false := rfl

theorem governor_may_always_reserve (m r d : Bool) :
    GovernorActionPermitted m r d .reserveForPresident = true := rfl

theorem no_withholding_after_reconsideration (m d : Bool) :
    GovernorActionPermitted m true d .withhold = false := by
  simp [GovernorActionPermitted]

theorem money_bill_not_returnable (r d : Bool) :
    GovernorActionPermitted true r d .returnForReconsideration = false := by
  simp [GovernorActionPermitted]

/-- Art. 201: where a Bill is reserved, the President assents or withholds assent; for a Bill that
is not a Money Bill he may direct the Governor to return it, and the House(s) must reconsider
within **six months**. -/
def ReconsiderationInTime (monthsSinceMessage : Nat) : Prop := monthsSinceMessage ≤ 6

theorem six_month_reconsideration : ReconsiderationInTime 6 ∧ ¬ ReconsiderationInTime 7 := by
  unfold ReconsiderationInTime; decide

/-! ## Art. 213: ordinances of the Governor -/

/-- Art. 213(1) proviso: the Governor may not promulgate an Ordinance without instructions from
the President in three cases (previous-sanction Bills, Bills he would have reserved, and laws
needing the President's assent to be valid). -/
def OrdinanceNeedsPresidentInstructions (needsPreviousSanction wouldReserve invalidWithoutAssent :
    Bool) :
    Bool := needsPreviousSanction || wouldReserve || invalidWithoutAssent

theorem reserved_type_ordinance_needs_instructions (a c : Bool) :
    OrdinanceNeedsPresidentInstructions a true c = true := by
  simp [OrdinanceNeedsPresidentInstructions]

/-- Art. 213(2): an Ordinance ceases to operate six weeks after the Legislature reassembles, or
earlier when the Assembly passes (and the Council, if any, agrees to) a disapproving resolution;
the Governor may withdraw it at any time. -/
def StateOrdinanceInForce (weeksSinceReassembly : Nat) (assemblyDisapproves councilAgrees hasCouncil
    withdrawn : Bool) : Bool :=
  let disapproved := assemblyDisapproves && (!hasCouncil || councilAgrees)
  decide (weeksSinceReassembly < 6) && !disapproved && !withdrawn

theorem ordinance_lapses_after_six_weeks (a c h w : Bool) :
    StateOrdinanceInForce 6 a c h w = false := by simp [StateOrdinanceInForce]

theorem council_can_save_ordinance_from_assembly_alone :
    StateOrdinanceInForce 2 true false true false = true ∧
      StateOrdinanceInForce 2 true true true false = false := by decide

/-! ## Chapter V: High Courts -/

/-- Art. 217(1): High Court Judges hold office until sixty-two. -/
def HCJudgeInOffice (age : Nat) : Prop := age ≤ 62

instance (a : Nat) : Decidable (HCJudgeInOffice a) := by unfold HCJudgeInOffice; infer_instance

/-- Contrast with the Supreme Court (Art. 124(2)): sixty-five. -/
theorem hc_retires_before_sc : HCJudgeInOffice 62 ∧ ¬ HCJudgeInOffice 63 := by decide

/-- Art. 217(2): qualification for a High Court Judge: citizen of India and ten years' judicial
office or ten years an advocate of a High Court. -/
def HCJudgeQualified (citizen : Bool) (yearsJudicialOffice yearsAdvocate : Nat) : Prop :=
  citizen = true ∧ (10 ≤ yearsJudicialOffice ∨ 10 ≤ yearsAdvocate)

instance (c : Bool) (a b : Nat) : Decidable (HCJudgeQualified c a b) := by
  unfold HCJudgeQualified; infer_instance

theorem hc_qualification_examples :
    HCJudgeQualified true 10 0 ∧ HCJudgeQualified true 0 10 ∧ ¬ HCJudgeQualified true 9 9 ∧
      ¬ HCJudgeQualified false 20 20 := by decide

/-- Unlike the Supreme Court (Art. 124(3)(c)), there is no "distinguished jurist" route for a High
Court Judge: with fewer than ten years in each category nobody qualifies. -/
theorem no_jurist_route_for_hc (c : Bool) (a b : Nat) (h1 : a < 10) (h2 : b < 10) :
    ¬ HCJudgeQualified c a b := by
  unfold HCJudgeQualified; omega

/-- Art. 217(1)(b): removal of a High Court Judge is "in the manner provided in clause (4) of
Art. 124", i.e. exactly like a Supreme Court Judge; we record this as an identity of predicates. -/
structure Address where
  total : Nat
  yes : Nat
  no : Nat

def Address.Supports (a : Address) : Prop :=
  a.total < 2 * a.yes ∧ 2 * (a.yes + a.no) ≤ 3 * a.yes

def HCJudgeRemovable (cos hop : Address) (sameSession proved : Bool) : Prop :=
  cos.Supports ∧ hop.Supports ∧ sameSession = true ∧ proved = true

theorem hc_removal_needs_both_houses_of_parliament (cos hop : Address) (s p : Bool)
    (h : HCJudgeRemovable cos hop s p) : cos.Supports ∧ hop.Supports := ⟨h.1, h.2.1⟩

end IndianConstitutionPartVI
