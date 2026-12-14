/-
Copyright (c) 2026 The Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

/-!
Semantic model of selected Schedules of the Constitution of India (text as on 10 September 2026):
the Fourth Schedule (allocation of seats in the Council of States), the Seventh Schedule (the three
Lists), the Eighth Schedule (languages), the Tenth Schedule (anti-defection), and the Eleventh and
Twelfth Schedules (functions of Panchayats and Municipalities).

The First (States and Union territories), Second, Third, Fifth, Sixth and Ninth Schedules are
indexed
in `IndianConstitutionIndex.lean`; their detailed content (territories, oaths, emoluments, tribal
areas, validated Acts) is long administrative text and is not formalised.
The Fourth Schedule table below is transcribed from the official text and its total is checked.
No Mathlib import.
-/

@[expose] public section

namespace IndianConstitutionSchedules

/-! ## Fourth Schedule: seats in the Council of States -/

/-- Rows `(State or Union territory, seats)` of the Fourth Schedule (Arts. 4(1) and 80(2)). -/
def councilSeats : List (String × Nat) :=
  [("Andhra Pradesh", 11), ("Telangana", 7), ("Assam", 7), ("Bihar", 16), ("Jharkhand", 6),
   ("Goa", 1), ("Gujarat", 11), ("Haryana", 5), ("Keralam", 9), ("Madhya Pradesh", 11),
   ("Chhattisgarh", 5), ("Tamil Nadu", 18), ("Maharashtra", 19), ("Karnataka", 12), ("Odisha", 10),
   ("Punjab", 7), ("Rajasthan", 10), ("Uttar Pradesh", 31), ("Uttarakhand", 3), ("West Bengal", 16),
   ("Nagaland", 1), ("Himachal Pradesh", 3), ("Manipur", 1), ("Tripura", 1), ("Meghalaya", 1),
   ("Sikkim", 1), ("Mizoram", 1), ("Arunachal Pradesh", 1), ("Delhi", 3), ("Puducherry", 1),
   ("Jammu and Kashmir", 4)]

def totalElectedSeats : Nat := (councilSeats.map (·.2)).sum

theorem thirty_one_rows : councilSeats.length = 31 := by decide

/-- The Schedule allots 233 seats in total. -/
theorem total_233 : totalElectedSeats = 233 := by decide

/-- Art. 80(1)(b): at most 238 representatives of States and Union territories. -/
theorem within_art80_limit : totalElectedSeats ≤ 238 := by decide

/-- Art. 80(1)(a): twelve nominated members; hence the Council has at most 245 members, and
the Art. 80 ceiling of 250 leaves room for five more elected seats. -/
theorem council_total_245 : totalElectedSeats + 12 = 245 := by decide
theorem room_under_art80_ceiling : 250 - (totalElectedSeats + 12) = 5 := by decide

/-- Uttar Pradesh has the most seats; every row has at least one. -/
theorem up_is_largest : ∀ r ∈ councilSeats, r.2 ≤ 31 := by decide
theorem every_row_has_a_seat : ∀ r ∈ councilSeats, 1 ≤ r.2 := by decide

/-! ## Seventh Schedule: the three Lists -/

/-- The highest entry number of each List: Union List 97, State List 66, Concurrent List 47. Some
entries (e.g. Union List 92 and 92C; State List 52 and 55) have been omitted. -/
def lastEntry : String → Nat
  | "Union" => 97
  | "State" => 66
  | "Concurrent" => 47
  | _ => 0

theorem list_sizes : lastEntry "Union" = 97 ∧ lastEntry "State" = 66 ∧
    lastEntry "Concurrent" = 47 := by
  decide

/-- Residuary subjects (Union List entry 97, Art. 248) lie with Parliament: "any other matter not
enumerated in List II or List III including any tax not mentioned in either of those Lists". -/
def ResiduaryWithParliament : Bool := true

/-! ## Eighth Schedule: languages -/

inductive Language
  | assamese | bengali | bodo | dogri | gujarati | hindi | kannada | kashmiri | konkani | maithili
  | malayalam | manipuri | marathi | nepali | odia | punjabi | sanskrit | santhali | sindhi | tamil
  | telugu | urdu
  deriving DecidableEq, Repr

def eighthSchedule : List Language :=
  [.assamese, .bengali, .bodo, .dogri, .gujarati, .hindi, .kannada, .kashmiri, .konkani, .maithili,
   .malayalam, .manipuri, .marathi, .nepali, .odia, .punjabi, .sanskrit, .santhali, .sindhi, .tamil,
   .telugu, .urdu]

theorem twenty_two_languages : eighthSchedule.length = 22 := by decide
theorem hindi_listed : Language.hindi ∈ eighthSchedule := by decide
theorem no_duplicates : eighthSchedule.Nodup := by decide

/-- Art. 351 and Art. 344(1): the Schedule is the reference for the Official Language Commission and
for enriching Hindi from the forms, style and expressions of the Languages specified in it. -/
def LanguagesFedToHindi : List Language := eighthSchedule

/-! ## Tenth Schedule: disqualification on ground of defection -/

/-- Paragraph 2(1): a member belonging to a political party is disqualified (a) if he has
voluntarily
given up membership of the party, or (b) if he votes or abstains contrary to the party's direction
without prior permission and the act is not condoned within fifteen days. -/
structure MemberConduct where
  voluntarilyGaveUpMembership : Bool
  votedAgainstDirection : Bool
  hadPriorPermission : Bool
  condonedWithinDays : Option Nat

def MemberConduct.Disqualified2_1 (m : MemberConduct) : Bool :=
  m.voluntarilyGaveUpMembership ||
    (m.votedAgainstDirection && !m.hadPriorPermission &&
      (match m.condonedWithinDays with
       | none => true
       | some d => decide (15 < d)))

theorem giving_up_membership_disqualifies :
    (MemberConduct.mk true false false none).Disqualified2_1 = true := rfl

theorem condonation_within_fifteen_days_saves :
    (MemberConduct.mk false true false (some 15)).Disqualified2_1 = false := rfl

theorem condonation_after_fifteen_days_too_late :
    (MemberConduct.mk false true false (some 16)).Disqualified2_1 = true := rfl

theorem prior_permission_saves :
    (MemberConduct.mk false true true none).Disqualified2_1 = false := rfl

/-- Paragraph 2(2),(3): an independent elected member who joins a party after election is
disqualified; a nominated member is disqualified if he joins a party after six months from taking
his seat. -/
def IndependentDisqualified (joinsPartyAfterElection : Bool) : Bool := joinsPartyAfterElection
def NominatedDisqualified (monthsAfterTakingSeat : Nat) (joinsParty : Bool) : Bool :=
  joinsParty && decide (6 < monthsAfterTakingSeat)

theorem nominated_member_six_months :
    NominatedDisqualified 6 true = false ∧ NominatedDisqualified 7 true = true := by decide

/-- Paragraph 4: no disqualification on a *merger* of the original political party, which is deemed
to have taken place if and only if not less than two-thirds of the members of the legislature party
agree to it.  (The earlier one-third "split" paragraph 3 was omitted by the 91st Amendment.) -/
def MergerDeemed (agreeing legislaturePartySize : Nat) : Prop :=
    2 * legislaturePartySize ≤ 3 * agreeing

instance (a n : Nat) : Decidable (MergerDeemed a n) := by unfold MergerDeemed; infer_instance

theorem two_thirds_merger_rule : MergerDeemed 20 30 ∧ ¬ MergerDeemed 19 30 := by decide

/-- A bare one-third split no longer protects: with the whole party of 30, only 10 agreeing is not a
merger (paragraph 3 omitted). -/
theorem one_third_split_no_longer_protects : ¬ MergerDeemed 10 30 := by decide

/-- Paragraph 5: the presiding officers (Speaker, Deputy Speaker, Chairman, Deputy Chairman) are
exempt if they give up party membership on election and do not rejoin while in office. -/
def PresidingOfficerExempt (gaveUpMembershipOnElection rejoinedWhileInOffice : Bool) : Bool :=
  gaveUpMembershipOnElection && !rejoinedWhileInOffice

theorem rejoining_in_office_loses_exemption (g : Bool) : PresidingOfficerExempt g true = false := by
  simp [PresidingOfficerExempt]

/-- Paragraph 6(1): the question is decided by the Chairman/Speaker of the House, whose decision
"shall be final" (within the text of the Schedule). -/
inductive DefectionDecider | chairmanOrSpeaker | court
  deriving DecidableEq, Repr

def decider : DefectionDecider := .chairmanOrSpeaker

/-! ## Eleventh and Twelfth Schedules -/

/-- Eleventh Schedule (Art. 243G): 29 matters for Panchayats; Twelfth Schedule (Art. 243W): 18
matters
for Municipalities. -/
def eleventhScheduleMatters : Nat := 29
def twelfthScheduleMatters : Nat := 18

theorem panchayats_have_more_functions : twelfthScheduleMatters < eleventhScheduleMatters := by
    decide

end IndianConstitutionSchedules
