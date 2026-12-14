/-
Copyright (c) 2026 The Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

/-!
Semantic model of Part XIV (Services under the Union and the States, Arts. 308–323), Part XIVA
(Tribunals, Arts. 323A–323B), Part XV (Elections, Arts. 324–329A), Part XVI (Special Provisions
Relating to Certain Classes, Arts. 330–342A) and Part XVII (Official Language, Arts. 343–351) of
the Constitution of India (text as on 10 September 2026).

Years are calendar years; the Constitution commenced on 26 January 1950 (Art. 394).
No Mathlib import.
-/

@[expose] public section

namespace IndianConstitutionPartsXIV_to_XVII

def commencementYear : Nat := 1950

/-! ## Part XIV: services -/

/-- Art. 310(1): every person serving the Union holds office during the pleasure of the President
(and State servants during that of the Governor), "except as expressly provided by this
Constitution" (the safeguard of Art. 311). -/
inductive Appointer | president | governor
  deriving DecidableEq, Repr

/-- Art. 311(1): no civil servant may be dismissed or removed by an authority subordinate to the one
that appointed him.  Ranks are modelled as natural numbers (higher = senior). -/
def DismissalByCompetentAuthority (appointerRank dismisserRank : Nat) : Prop :=
  appointerRank ≤ dismisserRank

instance (a d : Nat) : Decidable (DismissalByCompetentAuthority a d) := by
  unfold DismissalByCompetentAuthority; infer_instance

theorem subordinate_cannot_dismiss : ¬ DismissalByCompetentAuthority 5 3 := by decide
theorem equal_or_higher_can_dismiss : DismissalByCompetentAuthority 5 5 ∧
    DismissalByCompetentAuthority 5 7 := by
  decide

/-- Art. 311(2): dismissal, removal or reduction in rank requires an inquiry with notice of the
charges and a reasonable opportunity of being heard, except (a) conviction on a criminal charge,
(b) where the authority records in writing that holding the inquiry is not reasonably practicable,
(c) where the President or Governor is satisfied that, in the interest of the security of the
State, it is not expedient to hold it. -/
structure DismissalFacts where
  inquiryHeld : Bool
  convictedOnCriminalCharge : Bool
  inquiryImpracticableRecordedInWriting : Bool
  securityOfStateCertified : Bool

def DismissalFacts.Valid (d : DismissalFacts) : Bool :=
  d.inquiryHeld || d.convictedOnCriminalCharge || d.inquiryImpracticableRecordedInWriting ||
    d.securityOfStateCertified

theorem no_inquiry_no_exception_invalid :
    (DismissalFacts.mk false false false false).Valid = false := rfl

theorem conviction_dispenses_with_inquiry :
    (DismissalFacts.mk false true false false).Valid = true := rfl

/-- Art. 316(2): a Public Service Commission member holds office for six years or until age 65
(Union) / 62 (State or Joint Commission), whichever is earlier. -/
inductive Commission | union | stateOrJoint
  deriving DecidableEq, Repr

def retirementAge : Commission → Nat
  | .union => 65
  | .stateOrJoint => 62

/-- Years of office completed for a member appointed at `ageAtEntry`: the lesser of six and the
years until the retirement age. -/
def maxYearsInOffice (c : Commission) (ageAtEntry : Nat) : Nat :=
  min 6 (retirementAge c - ageAtEntry)

theorem six_year_term_binds_for_young_member : maxYearsInOffice .union 55 = 6 := by decide
theorem age_limit_binds_for_older_member : maxYearsInOffice .union 62 = 3 ∧
    maxYearsInOffice .stateOrJoint 60 = 2 := by
  decide

/-- Art. 316(3): a member is ineligible for re-appointment to the same office on expiry of term. -/
def ReappointmentAllowed : Bool := false

/-- Art. 316(1) proviso: as nearly as may be one-half of the members of a Commission must have held
office for at least ten years under a Government. -/
def CommissionCompositionOK (seasoned total : Nat) : Prop := total ≤ 2 * seasoned

/-- Art. 317(1): a member can be removed for misbehaviour only after the Supreme Court, on a
reference by the President, reports that he ought to be removed; Art. 317(3): the President may
remove
without reference for insolvency, outside paid employment, or infirmity of mind or body. -/
def PSCMemberRemovable (supremeCourtReportsRemoval : Bool) (insolvent outsideEmployment infirm :
    Bool)
    : Bool := supremeCourtReportsRemoval || insolvent || outsideEmployment || infirm

theorem misbehaviour_alone_is_not_enough : PSCMemberRemovable false false false false = false := rfl

/-! ## Part XV: elections -/

/-- Art. 326: adult suffrage: every citizen aged at least eighteen, not otherwise disqualified on
the
ground of non-residence, unsoundness of mind, crime or corrupt or illegal practice, is entitled to
be
registered as a voter. -/
def EntitledToVote (isCitizen : Bool) (age : Nat) (disqualified : Bool) : Bool :=
  isCitizen && decide (18 ≤ age) && !disqualified

theorem voting_age_boundary : EntitledToVote true 18 false = true ∧
    EntitledToVote true 17 false = false := by
  decide

theorem only_citizens_vote (a : Nat) (d : Bool) : EntitledToVote false a d = false := by
  simp [EntitledToVote]

/-- Art. 325: one general electoral roll per constituency; no one is ineligible for inclusion or may
claim a special roll on grounds only of religion, race, caste or sex. -/
def numberOfGeneralRollsPerConstituency : Nat := 1

/-- Art. 324(5) proviso: the Chief Election Commissioner is removable only like a Supreme Court
Judge
(Art. 124(4)); other Election Commissioners only on the CEC's recommendation. -/
inductive ElectionOfficial | chief | other
  deriving DecidableEq, Repr

def RemovalRoute324 : ElectionOfficial → String
  | .chief => "as a Judge of the Supreme Court (Art. 124(4))"
  | .other => "on the recommendation of the Chief Election Commissioner"

/-- Art. 329: (a) laws on delimitation or allotment of seats cannot be questioned in any court;
(b) an election can be called in question only by an election petition. -/
def CourtMayQuestionDelimitationLaw : Bool := false
def ElectionChallengeRoute (viaElectionPetition : Bool) : Bool := viaElectionPetition

theorem no_court_challenge_to_delimitation : CourtMayQuestionDelimitationLaw = false := rfl
theorem election_only_by_petition : ElectionChallengeRoute false = false := rfl

/-! ## Part XIVA: tribunals -/

/-- Art. 323A: Parliament may by law provide for administrative tribunals for recruitment and
service
matters of public servants; Art. 323B: the appropriate Legislature for the matters in cl. (2). -/
inductive TribunalSource | parliament | appropriateLegislature
  deriving DecidableEq, Repr

/-! ## Part XVI: special provisions for certain classes -/

/-- Art. 330(2): seats reserved for SC/ST in the House of the People in a State bear, as nearly as
may be, the same proportion to the State's seats as their population bears to the total population.
Exact proportionality is impossible in general; we model the constraint as `|reserved·pop −
seats·scPop|`
being minimal, here expressed by the two rounding bounds. -/
def ProportionalReservation (reserved seats scPop totalPop : Nat) : Prop :=
  seats * scPop < (reserved + 1) * totalPop ∧ reserved * totalPop ≤ seats * scPop + totalPop

theorem reservation_example : ProportionalReservation 16 80 20 100 := by
  unfold ProportionalReservation; decide

/-- Art. 330A(3) (and 332A): at least one-third of the seats filled by direct election — *including*
the SC/ST women's seats — are reserved for women.  The women's reservation takes effect only after a
delimitation exercise following the first census after commencement of the 106th Amendment (Art.
334A(1)), and ceases fifteen years after that commencement. -/
def WomenSeatsOK (womenSeats totalSeats : Nat) : Prop := totalSeats ≤ 3 * womenSeats

theorem women_quota_543 : WomenSeatsOK 181 543 ∧ ¬ WomenSeatsOK 180 543 := by
  unfold WomenSeatsOK; decide

/-- Art. 334: reservation of seats for SC/ST in the House of the People and State Assemblies ceases
on expiry of eighty years from commencement (the Anglo-Indian nomination: seventy years). -/
def reservationLastsUntil : Nat := commencementYear + 80
def angloIndianNominationLastsUntil : Nat := commencementYear + 70

theorem reservation_sunset_2030 : reservationLastsUntil = 2030 := by decide
theorem nomination_sunset_2020 : angloIndianNominationLastsUntil = 2020 := by decide

/-- Art. 334 proviso: nothing affects representation in the existing House or Assembly until its
dissolution. -/
def RepresentationAffected (afterSunset : Bool) (existingHouseDissolved : Bool) : Bool :=
  afterSunset && existingHouseDissolved

theorem sunset_does_not_unseat_sitting_house : RepresentationAffected true false = false := rfl

/-- Art. 335: claims of SC/ST to services are considered *consistently with the maintenance of
efficiency of administration* — a conjunction, not a priority. -/
def AppointmentConsidersSCST (considersClaims maintainsEfficiency : Bool) : Bool :=
  considersClaims && maintainsEfficiency

/-- Arts. 341–342: the President may by public notification specify SC (resp. ST); Parliament may by
law include or exclude (cl. (2)); no later notification may vary the list (the notification of cl.
(1)
is binding unless Parliament varies it). -/
inductive ListChange | presidentialNotification | parliamentLaw | laterNotification
  deriving DecidableEq, Repr

def MayVaryList : ListChange → Bool
  | .presidentialNotification => true     -- first specification
  | .parliamentLaw => true
  | .laterNotification => false

theorem later_notification_cannot_vary : MayVaryList .laterNotification = false := rfl
theorem parliament_can_vary_list : MayVaryList .parliamentLaw = true := rfl

/-! ## Part XVII: official language -/

/-- Art. 343(1): Hindi in Devanagari is the official language of the Union, with the international
form of Indian numerals; Art. 343(2): English continued for fifteen years from commencement; Art.
343(3): Parliament may by law provide for the use of English or Devanagari numerals thereafter. -/
def englishTransitionEnds : Nat := commencementYear + 15

theorem english_transition_1965 : englishTransitionEnds = 1965 := by decide

def EnglishMayContinue (year : Nat) (parliamentLaw : Bool) : Bool :=
  decide (year < englishTransitionEnds) || parliamentLaw

theorem english_in_1960_by_default : EnglishMayContinue 1960 false = true := by decide
theorem english_after_1965_needs_parliament_law :
    EnglishMayContinue 1970 false = false ∧ EnglishMayContinue 1970 true = true := by decide

/-- Art. 345: a State Legislature may adopt any one or more languages in use in the State, or Hindi,
for its official purposes; until it does so, English continues. -/
def StateOfficialLanguageCount (adopted : Nat) : Prop := 1 ≤ adopted

/-- Art. 348(1): until Parliament by law otherwise provides, proceedings in the Supreme Court and
every High Court, and the authoritative texts of Bills, Acts and delegated legislation, are in
English. -/
def authoritativeLanguageDefault : String := "English"

/-- Art. 349: during the first fifteen years, a Bill on the language of Art. 348(1) cannot be
introduced without the President's previous sanction, given only after considering the Official
Language Commission's recommendations and the Parliamentary Committee's report. -/
def LanguageBillMayBeIntroduced (year : Nat) (presidentSanction commissionConsidered : Bool) :
    Bool :=
  decide (englishTransitionEnds ≤ year) || (presidentSanction && commissionConsidered)

theorem sanction_needed_during_transition :
    LanguageBillMayBeIntroduced 1960 false true = false ∧
      LanguageBillMayBeIntroduced 1960 true true = true := by decide

theorem free_after_transition : LanguageBillMayBeIntroduced 1970 false false = true := by decide

/-- Art. 350A: facilities for instruction in the mother tongue at the primary stage for children of
linguistic minority groups. -/
def PrimaryStageMotherTongueFacility (linguisticMinorityChild : Bool) : Bool :=
    linguisticMinorityChild

end IndianConstitutionPartsXIV_to_XVII
