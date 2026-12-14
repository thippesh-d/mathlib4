/-
Copyright (c) 2026 The Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

/-!
Semantic model of Part III (Fundamental Rights, Arts. 12–35) of the Constitution of India
(text as on 10 September 2026).

Each section models one article (or group) and proves facts that can be read straight off the
text: which grounds an article forbids or permits, numeric thresholds (ages, hours, months,
percentages), and who may legislate.  Open-textured notions ("reasonable", "public order",
"procedure established by law") are modelled as abstract inputs (`Prop`/`Bool` flags) because
their content is fixed by courts, not by the text; we only prove how the text *combines* them.

Not modelled: Art. 12 (definition of "the State"), Arts. 31A–31C (savings of laws),
Art. 19's amendment history, and the pending, not-yet-notified substitution of Art. 22(4)
by the 44th Amendment (see footnote in the official text).  No Mathlib import.
-/

@[expose] public section

namespace IndianConstitutionPartIII

/-! ## Grounds of discrimination (Arts. 15, 16, 23, 29) -/

inductive Ground
  | religion | race | caste | sex | descent | placeOfBirth | residence | language | cls
  deriving DecidableEq, Repr

/-- Art. 15(1) and 15(2): religion, race, caste, sex, place of birth. -/
def art15Grounds : List Ground := [.religion, .race, .caste, .sex, .placeOfBirth]
/-- Art. 16(2): adds descent and residence. -/
def art16Grounds : List Ground :=
  [.religion, .race, .caste, .sex, .descent, .placeOfBirth, .residence]
/-- Art. 23(2): compulsory service must not discriminate on religion, race, caste or class. -/
def art23Grounds : List Ground := [.religion, .race, .caste, .cls]
/-- Art. 29(2): admission to State-maintained/aided educational institutions. -/
def art29Grounds : List Ground := [.religion, .race, .caste, .language]

theorem descent_barred_in_employment_not_in_art15 :
    Ground.descent ∈ art16Grounds ∧ Ground.descent ∉ art15Grounds := by decide

theorem residence_barred_by_art16_only :
    Ground.residence ∈ art16Grounds ∧ Ground.residence ∉ art15Grounds := by decide

theorem language_barred_only_in_art29 :
    Ground.language ∈ art29Grounds ∧ Ground.language ∉ art15Grounds ∧
      Ground.language ∉ art16Grounds := by decide

theorem sex_not_barred_by_art29 : Ground.sex ∉ art29Grounds := by decide

/-- Every Art. 15 ground is also an Art. 16 ground (employment protection is wider). -/
theorem art15_subset_art16 : ∀ g ∈ art15Grounds, g ∈ art16Grounds := by decide

/-- Art. 16(4) is a carve-out: the State may reserve posts for backward classes. -/
def ReservationPermitted16_4 (backward inadequatelyRepresentedInStateOpinion : Prop) : Prop :=
  backward ∧ inadequatelyRepresentedInStateOpinion

/-- Art. 15(6)(b) (EWS): reservation in admissions is additional to existing reservations
and capped at ten per cent of the total seats in the category. -/
def ewsSeatsOK (ewsSeats totalSeats : Nat) : Prop := 10 * ewsSeats ≤ totalSeats

theorem ews_cap_example : ewsSeatsOK 10 100 ∧ ¬ ewsSeatsOK 11 100 := by
  unfold ewsSeatsOK; decide

/-! ## Art. 17, 18: untouchability and titles -/

/-- Art. 18(1): no title may be conferred by the State, except a military or academic
distinction. -/
def StateMayConferTitle (militaryOrAcademic : Bool) : Bool := militaryOrAcademic

theorem state_title_forbidden_unless_distinction :
    StateMayConferTitle false = false ∧ StateMayConferTitle true = true := ⟨rfl, rfl⟩

/-- Art. 18(2): no citizen may accept a title from a foreign State (no exceptions). -/
def CitizenMayAcceptForeignTitle : Bool := false

/-- Art. 18(3): a non-citizen holding office of profit or trust needs the President's consent. -/
def NonCitizenOfficeholderMayAcceptForeignTitle (presidentConsent : Bool) : Bool :=
  presidentConsent

/-! ## Art. 19: the six freedoms and their permissible restrictions -/

/-- The surviving sub-clauses of Art. 19(1); (f) (property) was omitted in 1979. -/
inductive Freedom
  | speech        -- (a)
  | assembly      -- (b)
  | association   -- (c)
  | movement      -- (d)
  | residence     -- (e)
  | occupation    -- (g)
  deriving DecidableEq, Repr

/-- Grounds named in Art. 19(2)–(6). -/
inductive Ground19
  | sovereigntyIntegrity | securityOfState | friendlyRelations | publicOrder | decency
  | morality | contemptOfCourt | defamation | incitementToOffence
  | generalPublic | scheduledTribeInterest | professionalQualification | stateMonopoly
  deriving DecidableEq, Repr

/-- Which grounds justify (reasonable) restrictions on which freedom:
cl. (2) speech; (3) assembly; (4) association; (5) movement and residence; (6) occupation. -/
def permitted : Freedom → Ground19 → Bool
  | .speech, g => g ∈ [.sovereigntyIntegrity, .securityOfState, .friendlyRelations,
      .publicOrder, .decency, .morality, .contemptOfCourt, .defamation, .incitementToOffence]
  | .assembly, g => g ∈ [.sovereigntyIntegrity, .publicOrder]
  | .association, g => g ∈ [.sovereigntyIntegrity, .publicOrder, .morality]
  | .movement, g => g ∈ [.generalPublic, .scheduledTribeInterest]
  | .residence, g => g ∈ [.generalPublic, .scheduledTribeInterest]
  | .occupation, g => g ∈ [.generalPublic, .professionalQualification, .stateMonopoly]

theorem defamation_restricts_speech_only :
    permitted .speech .defamation = true ∧ permitted .assembly .defamation = false ∧
      permitted .association .defamation = false := by decide

theorem morality_restricts_speech_and_association_not_assembly :
    permitted .speech .morality = true ∧ permitted .association .morality = true ∧
      permitted .assembly .morality = false := by decide

/-- Public order can restrict speech, assembly and association, but not movement
or residence (which are governed by "general public" interests). -/
theorem public_order_scope :
    permitted .speech .publicOrder = true ∧ permitted .assembly .publicOrder = true ∧
      permitted .association .publicOrder = true ∧ permitted .movement .publicOrder = false ∧
      permitted .residence .publicOrder = false := by decide

/-- Sovereignty and integrity of India is a ground for the three freedoms of cl. (2)–(4) only. -/
theorem sovereignty_scope :
    (∀ f : Freedom, permitted f .sovereigntyIntegrity = true ↔
      f = .speech ∨ f = .assembly ∨ f = .association) := by
  intro f; cases f <;> decide

/-- Freedoms of movement and residence have exactly the same permitted grounds (cl. (5)). -/
theorem movement_residence_same_grounds :
    ∀ g : Ground19, permitted .movement g = permitted .residence g := by
  intro g; cases g <;> decide

/-- A restriction is valid iff its ground is permitted for that freedom and it is reasonable.
"Reasonable" is an abstract (judicially determined) flag. -/
def ValidRestriction (f : Freedom) (g : Ground19) (reasonable : Bool) : Bool :=
  permitted f g && reasonable

theorem unreasonable_restriction_invalid (f : Freedom) (g : Ground19) :
    ValidRestriction f g false = false := by simp [ValidRestriction]

theorem wrong_ground_invalid (reasonable : Bool) :
    ValidRestriction .assembly .defamation reasonable = false := by
  simp [ValidRestriction, permitted]

/-- Art. 19 applies to citizens only (cf. Art. 21, which applies to every "person"). -/
def Art19Holder (isCitizen : Bool) : Bool := isCitizen

/-! ## Art. 20: protection in respect of conviction for offences -/

/-- A conviction and the facts Art. 20 looks at. -/
structure Conviction where
  /-- A law prohibiting the act was in force when the act was done. -/
  lawInForceAtActTime : Bool
  /-- Maximum penalty (in some unit) under the law in force at the time of the act. -/
  maxPenaltyAtActTime : Nat
  /-- Penalty actually imposed. -/
  imposed : Nat

/-- Art. 20(1): no conviction except for violating a law in force at the time of the act,
and no penalty greater than that then prescribed (no ex post facto criminal law). -/
def Conviction.Valid20_1 (c : Conviction) : Prop :=
  c.lawInForceAtActTime = true ∧ c.imposed ≤ c.maxPenaltyAtActTime

theorem retrospective_offence_invalid (c : Conviction) (h : c.lawInForceAtActTime = false) :
    ¬ c.Valid20_1 := fun h' => by simp_all [Conviction.Valid20_1]

theorem heavier_penalty_invalid (c : Conviction) (h : c.maxPenaltyAtActTime < c.imposed) :
    ¬ c.Valid20_1 := fun h' => by
  have := h'.2; omega

/-- Art. 20(2): no person shall be prosecuted *and punished* for the same offence more than
once.  `punishments` is the number of punishments imposed for one offence. -/
def Art20_2_OK (punishments : Nat) : Prop := punishments ≤ 1

theorem double_punishment_forbidden : ¬ Art20_2_OK 2 := by
  unfold Art20_2_OK; decide

/-- Art. 20(3): an accused cannot be compelled to be a witness against himself. -/
def CompelledSelfIncrimination (accused compelled : Bool) : Bool := accused && compelled
def Art20_3_OK (accused compelled : Bool) : Bool := !(CompelledSelfIncrimination accused compelled)

theorem accused_cannot_be_compelled : Art20_3_OK true true = false := rfl

/-! ## Art. 21 and 21A: life, liberty and education -/

/-- Art. 21: no *person* (citizen or not) is deprived of life or personal liberty except
according to procedure established by law.  Whether a procedure is "established by law" is
an abstract flag. -/
def DeprivationLawful (procedureEstablishedByLaw : Bool) : Bool := procedureEstablishedByLaw

theorem deprivation_without_procedure_unlawful : DeprivationLawful false = false := rfl

/-- Art. 21A: free and compulsory education for children of age six to fourteen. -/
def Has21ARight (age : Nat) : Prop := 6 ≤ age ∧ age ≤ 14

/-- Art. 24: no child *below* fourteen may work in a factory, mine or hazardous employment. -/
def BarredFromHazardousWork (age : Nat) : Prop := age < 14

instance (a : Nat) : Decidable (Has21ARight a) := by unfold Has21ARight; infer_instance
instance (a : Nat) : Decidable (BarredFromHazardousWork a) := by
  unfold BarredFromHazardousWork; infer_instance

/-- Boundary: a fourteen-year-old has the right to education (21A) but is not covered by
the Art. 24 prohibition, whereas a thirteen-year-old is covered by both. -/
theorem age_boundaries :
    Has21ARight 14 ∧ ¬ BarredFromHazardousWork 14 ∧
      Has21ARight 13 ∧ BarredFromHazardousWork 13 ∧
      ¬ Has21ARight 5 ∧ BarredFromHazardousWork 5 := by decide

/-- Every child covered by Art. 21A who is under 14 is also protected by Art. 24. -/
theorem schoolchildren_under_14_protected (a : Nat) (_h1 : Has21ARight a) (h2 : a < 14) :
    BarredFromHazardousWork a := h2

/-! ## Art. 22: arrest and detention -/

/-- Art. 22(2): an arrested person must be produced before the nearest magistrate within
24 hours, excluding the journey time (here in hours). -/
def ProducedInTime (hoursSinceArrest journeyHours : Nat) : Prop :=
  hoursSinceArrest ≤ 24 + journeyHours

instance (a b : Nat) : Decidable (ProducedInTime a b) := by unfold ProducedInTime; infer_instance

theorem journey_time_excluded : ProducedInTime 30 6 ∧ ¬ ProducedInTime 31 6 := by decide

/-- Art. 22(3): clauses (1),(2) do not apply to an enemy alien or to a person arrested or
detained under preventive detention law. -/
def Art22_1_2_Apply (enemyAlien preventiveDetention : Bool) : Bool :=
  !(enemyAlien || preventiveDetention)

theorem preventive_detention_exempt_from_22_2 :
    Art22_1_2_Apply false true = false := rfl

/-- Art. 22(4) (text in force): preventive detention beyond three months requires an Advisory
Board report of sufficient cause (or a Parliamentary law under cl. (7), not modelled). -/
def PreventiveDetentionOK (months : Nat) (advisoryBoardApproved : Bool) : Prop :=
  months ≤ 3 ∨ advisoryBoardApproved = true

instance (m : Nat) (b : Bool) : Decidable (PreventiveDetentionOK m b) := by
  unfold PreventiveDetentionOK; infer_instance

theorem three_month_rule :
    PreventiveDetentionOK 3 false ∧ ¬ PreventiveDetentionOK 4 false ∧
      PreventiveDetentionOK 4 true := by decide

/-! ## Art. 23, 24: exploitation -/

/-- Art. 23(2): compulsory service for public purposes is allowed, but may not discriminate
on the grounds of Art. 23(2). -/
def CompulsoryServiceOK (groundsUsed : List Ground) : Prop :=
  ∀ g ∈ groundsUsed, g ∉ art23Grounds

theorem compulsory_service_by_caste_forbidden : ¬ CompulsoryServiceOK [.caste] := by
  unfold CompulsoryServiceOK; decide

theorem compulsory_service_by_sex_not_barred_by_23 : CompulsoryServiceOK [.sex] := by
  unfold CompulsoryServiceOK; decide

/-! ## Arts. 25–28: religion -/

/-- Art. 25(1): freedom of conscience is subject to public order, morality and health and
to the other provisions of Part III. -/
def Art25Free (publicOrder morality health otherPartIII : Bool) : Bool :=
  publicOrder && morality && health && otherPartIII

/-- Art. 27: nobody may be compelled to pay taxes specifically appropriated for the promotion
of a particular religion. -/
def TaxCompulsionAllowed27 (specificallyForReligion : Bool) : Bool := !specificallyForReligion

/-- Art. 28: religious instruction in institutions. -/
inductive Institution
  | whollyStateFunded
  | stateAdministeredUnderTrust   -- Art. 28(2)
  | recognisedOrAided
  | private_
  deriving DecidableEq, Repr

/-- Art. 28(1)–(2): no religious instruction in an institution wholly maintained out of State
funds, except one administered by the State but established under a trust requiring it. -/
def InstructionPermitted (i : Institution) : Bool :=
  match i with
  | .whollyStateFunded => false
  | _ => true

/-- Art. 28(3): attendance is compulsory for nobody in recognised/aided institutions
unless the person (or the guardian of a minor) consents. -/
def MayRequireAttendance (i : Institution) (consent : Bool) : Bool :=
  match i with
  | .recognisedOrAided => consent
  | .stateAdministeredUnderTrust => consent
  | _ => true

theorem state_school_no_religious_instruction :
    InstructionPermitted .whollyStateFunded = false := rfl

theorem aided_school_needs_consent :
    MayRequireAttendance .recognisedOrAided false = false := rfl

/-! ## Arts. 29–30: cultural and educational rights -/

/-- Art. 29(2): no citizen may be denied admission on grounds only of religion, race, caste,
language or any of them. -/
def AdmissionDenialLawful (grounds : List Ground) : Prop :=
  ∀ g ∈ grounds, g ∉ art29Grounds

theorem admission_denial_on_language_forbidden : ¬ AdmissionDenialLawful [.language] := by
  unfold AdmissionDenialLawful; decide

/-- Art. 30(2): the State may not discriminate in aid against an institution on the ground
that it is managed by a minority (religious or linguistic). -/
def AidDiscriminationLawful (managedByMinority : Bool) (aidDeniedBecauseMinority : Bool) : Bool :=
  !(managedByMinority && aidDeniedBecauseMinority)

theorem aid_denied_due_to_minority_unlawful :
    AidDiscriminationLawful true true = false := rfl

/-! ## Art. 32: remedies -/

/-- The five writs of Art. 32(2). -/
inductive Writ
  | habeasCorpus | mandamus | prohibition | quoWarranto | certiorari
  deriving DecidableEq, Repr

def writs : List Writ := [.habeasCorpus, .mandamus, .prohibition, .quoWarranto, .certiorari]

theorem five_writs : writs.length = 5 := by decide

/-- Art. 32(1) and (4): the right to approach the Supreme Court is guaranteed and cannot be
suspended except as the Constitution itself provides (`providedByConstitution`). -/
def Art32Available (suspendedByConstitutionalProvision : Bool) : Bool :=
  !suspendedByConstitutionalProvision

/-! ## Arts. 33–35: Parliament's special powers -/

inductive Legislator
  | parliament | stateLegislature
  deriving DecidableEq, Repr

/-- Matters reserved by Arts. 16(3), 32(3), 33, 34 and offences under Part III (Art. 35(a)). -/
inductive Matter35
  | residenceRequirement16_3
  | otherCourtsWrits32_3
  | forcesRestriction33
  | martialLawIndemnity34
  | punishmentForPartIIIOffence35aii
  deriving DecidableEq, Repr

/-- Art. 35(a): Parliament alone (not State Legislatures) may legislate on these matters. -/
def mayLegislate (l : Legislator) (_ : Matter35) : Bool :=
  match l with
  | .parliament => true
  | .stateLegislature => false

theorem states_cannot_legislate_art35_matters (m : Matter35) :
    mayLegislate .stateLegislature m = false := rfl

theorem parliament_can_legislate_art35_matters (m : Matter35) :
    mayLegislate .parliament m = true := rfl

/-- Art. 33: Parliament may restrict or abrogate rights of armed forces, police-type forces,
intelligence bureaux and their telecom staff to ensure discipline. -/
inductive ForceMember
  | armedForces | publicOrderForces | intelligenceStaff | forceTelecomStaff | ordinaryCitizen
  deriving DecidableEq, Repr

def Art33Applies : ForceMember → Bool
  | .ordinaryCitizen => false
  | _ => true

theorem art33_does_not_reach_ordinary_citizens : Art33Applies .ordinaryCitizen = false := rfl

end IndianConstitutionPartIII
