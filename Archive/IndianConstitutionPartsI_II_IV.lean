/-
Copyright (c) 2026 The Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

/-!
Semantic model of Part I (The Union and its Territory, Arts. 1–4), Part II (Citizenship, Arts.
5–11),
Part IV (Directive Principles of State Policy, Arts. 36–51) and Part IVA (Fundamental Duties,
Art. 51A) of the Constitution of India (text as on 10 September 2026).

Dates are encoded as `yyyymmdd` natural numbers so that the order on `Nat` is chronological.
No Mathlib import.
-/

@[expose] public section

namespace IndianConstitutionPartsI_II_IV

/-! ## Part I: the Union and its territory -/

/-- Art. 1(3): the territory of India comprises (a) the territories of the States,
(b) the Union territories specified in the First Schedule, and (c) such other territories as may
be acquired. -/
inductive TerritoryComponent | states | unionTerritories | acquired
  deriving DecidableEq, Repr

def territoryComponents : List TerritoryComponent := [.states, .unionTerritories, .acquired]

theorem territory_has_three_components : territoryComponents.length = 3 := by decide

/-- Art. 3: Parliament may by law (a) form a new State, (b) increase the area, (c) diminish the
area, (d) alter the boundaries, (e) alter the name of any State. -/
inductive Art3Power | formNewState | increaseArea | diminishArea | alterBoundaries | alterName
  deriving DecidableEq, Repr

def art3Powers : List Art3Power :=
  [.formNewState, .increaseArea, .diminishArea, .alterBoundaries, .alterName]

theorem five_art3_powers : art3Powers.length = 5 := by decide

/-- Art. 3 proviso: no such Bill may be introduced except on the recommendation of the President
and, where the proposal affects the area, boundaries or name of a State, only after the Bill has
been referred to that State's Legislature and the period specified for its views has expired. -/
def Art3BillMayBeIntroduced (presidentRecommends affectsAState referredToLegislature periodExpired :
    Bool) :
    Bool :=
  presidentRecommends && (!affectsAState || (referredToLegislature && periodExpired))

theorem no_art3_bill_without_recommendation (a r p : Bool) :
    Art3BillMayBeIntroduced false a r p = false := by simp [Art3BillMayBeIntroduced]

theorem state_must_be_consulted (p : Bool) :
    Art3BillMayBeIntroduced true true false p = false := by simp [Art3BillMayBeIntroduced]

/-- Note that the proviso only requires the State's *views* to be sought, not its consent:
once the period has expired the Bill may be introduced whatever the State said. -/
theorem state_views_not_binding :
    Art3BillMayBeIntroduced true true true true = true := rfl

/-- Art. 4(2): a law under Art. 2 or 3 is *not* an amendment for the purposes of
Art. 368, so no special majority and no ratification by the States is needed. -/
def Art4NeedsArt368Procedure : Bool := false

/-! ## Part II: Citizenship at the commencement of the Constitution (26 January 1950) -/

/-- The facts that Arts. 5–9 look at. -/
structure Person where
  domiciledInIndia : Bool
  bornInIndia : Bool
  parentBornInIndia : Bool
  yearsResidentBeforeCommencement : Nat
  /-- he or a parent or grandparent was born in "India" as defined in the Government of India
  Act, 1935 (Arts. 6, 8). -/
  ancestorBornInUndividedIndia : Bool
  migratedFromPakistan : Bool
  migrationDate : Nat          -- yyyymmdd, for Art. 6/7
  ordinarilyResidentSinceMigration : Bool
  registeredByOfficer : Bool
  residentSixMonthsBeforeApplication : Bool
  migratedToPakistanAfter1Mar1947 : Bool
  returnedUnderPermit : Bool
  residesOutsideIndia : Bool
  registeredByConsul : Bool
  voluntarilyAcquiredForeignCitizenship : Bool

/-- Art. 5: domicile in India and (a) born in India, or (b) a parent born in India, or
(c) ordinarily resident for not less than five years immediately before commencement. -/
def Person.Art5 (p : Person) : Bool :=
  p.domiciledInIndia &&
    (p.bornInIndia || p.parentBornInIndia || decide (5 ≤ p.yearsResidentBeforeCommencement))

/-- Art. 6: migrants from Pakistan: an ancestor born in undivided India and either
(i) migrated before 19 July 1948 and has been ordinarily resident since, or
(ii) migrated on or after 19 July 1948, registered by an officer after at least six months'
residence. -/
def Person.Art6 (p : Person) : Bool :=
  p.migratedFromPakistan && p.ancestorBornInUndividedIndia &&
    (if p.migrationDate < 19480719 then p.ordinarilyResidentSinceMigration
     else p.registeredByOfficer && p.residentSixMonthsBeforeApplication)

/-- Art. 7: persons who migrated to Pakistan after 1 March 1947 are not citizens by Arts. 5–6,
unless they returned under a permit for resettlement or permanent return. -/
def Person.Art7Excludes (p : Person) : Bool :=
  p.migratedToPakistanAfter1Mar1947 && !p.returnedUnderPermit

/-- Art. 8: persons of Indian origin residing outside India, registered by a diplomatic or
consular representative. -/
def Person.Art8 (p : Person) : Bool :=
  p.ancestorBornInUndividedIndia && p.residesOutsideIndia && p.registeredByConsul

/-- Art. 9: voluntary acquisition of foreign citizenship defeats Arts. 5, 6 and 8. -/
def Person.CitizenAtCommencement (p : Person) : Bool :=
  (p.Art5 || p.Art6 || p.Art8) && !p.Art7Excludes && !p.voluntarilyAcquiredForeignCitizenship

theorem art9_overrides (p : Person) (h : p.voluntarilyAcquiredForeignCitizenship = true) :
    p.CitizenAtCommencement = false := by simp [Person.CitizenAtCommencement, h]

theorem art7_overrides_art5 (p : Person) (h : p.migratedToPakistanAfter1Mar1947 = true)
    (h' : p.returnedUnderPermit = false) : p.CitizenAtCommencement = false := by
  simp [Person.CitizenAtCommencement, Person.Art7Excludes, h, h']

/-- A concrete person: born in India, domiciled, never left, no foreign citizenship. -/
def nativeBorn : Person :=
  { domiciledInIndia := true, bornInIndia := true, parentBornInIndia := true,
    yearsResidentBeforeCommencement := 30, ancestorBornInUndividedIndia := true,
    migratedFromPakistan := false, migrationDate := 0, ordinarilyResidentSinceMigration := false,
    registeredByOfficer := false, residentSixMonthsBeforeApplication := false,
    migratedToPakistanAfter1Mar1947 := false, returnedUnderPermit := false,
    residesOutsideIndia := false, registeredByConsul := false,
    voluntarilyAcquiredForeignCitizenship := false }

theorem native_born_is_citizen : nativeBorn.CitizenAtCommencement = true := by decide

/-- A person who is not born in India and has no parent born there, resident `y` years. -/
def residentFor (y : Nat) : Person :=
  { nativeBorn with
    bornInIndia := false
    parentBornInIndia := false
    yearsResidentBeforeCommencement := y }

/-- Art. 5(c): the five-year residence boundary. -/
theorem five_year_residence_boundary : (residentFor 5).Art5 = true ∧ (residentFor 4).Art5 = false :=
    by
  decide

/-- A migrant from Pakistan on the given date. -/
def migrantOn (d : Nat) : Person :=
  { nativeBorn with
    migratedFromPakistan := true
    migrationDate := d
    ordinarilyResidentSinceMigration := true }

/-- Art. 6: the 19 July 1948 date divides the two routes: before it, residence suffices; on or
after it, registration (which this person lacks) is required. -/
theorem art6_date_boundary : (migrantOn 19480718).Art6 = true ∧ (migrantOn 19480719).Art6 = false :=
    by
  decide

/-- Art. 11: nothing in Part II derogates from Parliament's power to regulate citizenship by law
(modelled as: Parliament's power is not restricted by Arts. 5–10). -/
def ParliamentMayRegulateCitizenship : Bool := true

/-! ## Part IV: Directive Principles of State Policy -/

/-- Art. 37: the provisions of Part IV are not enforceable by any court, but are fundamental in the
governance of the country and it is the duty of the State to apply them in making laws. -/
inductive ConstitutionalPart | partIII | partIV | other
  deriving DecidableEq, Repr

def CourtEnforceable : ConstitutionalPart → Bool
  | .partIV => false
  | _ => true

def DutyOnStateWhenMakingLaws : ConstitutionalPart → Bool
  | .partIV => true
  | _ => false

theorem directives_not_enforceable : CourtEnforceable .partIV = false := rfl
theorem directives_bind_lawmaking : DutyOnStateWhenMakingLaws .partIV = true := rfl

/-- The substantive directive articles 38–51 (with lettered articles), as `(number, suffix)`. -/
def directiveArticles : List (Nat × String) :=
  [(38, ""), (39, ""), (39, "A"), (40, ""), (41, ""), (42, ""), (43, ""), (43, "A"), (43, "B"),
   (44, ""), (45, ""), (46, ""), (47, ""), (48, ""), (48, "A"), (49, ""), (50, ""), (51, "")]

theorem eighteen_directive_articles : directiveArticles.length = 18 := by decide

/-- Art. 39(a)–(f): the six policy objectives. -/
theorem art39_has_six_objectives : (["a", "b", "c", "d", "e", "f"] : List String).length = 6 := by
  decide

/-- Art. 39(d): equal pay for equal work for both men and women — modelled as a predicate on pay. -/
def EqualPayForEqualWork (payMen payWomen : Nat) : Prop := payMen = payWomen

/-- Art. 45 (early childhood: until age six), Art. 21A (free compulsory education, ages 6–14) and
Art. 51A(k) (parents' duty, ages 6–14) fit together: every age 0..14 is covered by exactly one of
Art. 45 or Art. 21A. -/
def CoveredBy45 (age : Nat) : Prop := age < 6
def CoveredBy21A (age : Nat) : Prop := 6 ≤ age ∧ age ≤ 14

theorem childhood_coverage (age : Nat) (h : age ≤ 14) :
    (CoveredBy45 age ∨ CoveredBy21A age) ∧ ¬ (CoveredBy45 age ∧ CoveredBy21A age) := by
  unfold CoveredBy45 CoveredBy21A; omega

/-- Art. 44: a uniform civil code is a directive (an "endeavour"), hence by Art. 37 not
court-enforceable. -/
def Art44Enforceable : Bool := CourtEnforceable .partIV

theorem ucc_not_enforceable : Art44Enforceable = false := rfl

/-! ## Part IVA: Fundamental Duties (Art. 51A) -/

/-- The eleven duties of Art. 51A(a)–(k) ((k) inserted by the 86th Amendment; the others by
the 42nd Amendment). -/
inductive Duty
  | abideByConstitution | cherishFreedomIdeals | upholdSovereignty | defendCountry
  | promoteHarmony | preserveHeritage | protectEnvironment | scientificTemper
  | safeguardPublicProperty | strivForExcellence | provideEducationToChild
  deriving DecidableEq, Repr

def duties : List Duty :=
  [.abideByConstitution, .cherishFreedomIdeals, .upholdSovereignty, .defendCountry,
   .promoteHarmony, .preserveHeritage, .protectEnvironment, .scientificTemper,
   .safeguardPublicProperty, .strivForExcellence, .provideEducationToChild]

theorem eleven_duties : duties.length = 11 := by decide

/-- Art. 51A applies to every *citizen* (not every person), like Art. 19. -/
def DutyBearer (isCitizen : Bool) : Bool := isCitizen

/-- Art. 51A(k): a parent or guardian must provide opportunities for education to a child between
six and fourteen — the same age range as the State's duty under Art. 21A. -/
def ParentDutyApplies (childAge : Nat) : Prop := CoveredBy21A childAge

theorem parent_duty_matches_21A (age : Nat) : ParentDutyApplies age ↔ CoveredBy21A age := Iff.rfl

end IndianConstitutionPartsI_II_IV
