/-
Copyright (c) 2026 The Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

/-!
Semantic model of Part XIX (Miscellaneous, Arts. 361–367), Part XXI (Temporary, Transitional and
Special Provisions, Arts. 369–392) and Part XXII (Short title, commencement, authoritative Hindi
text and repeals, Arts. 393–395) of the Constitution of India (text as on 10 September 2026).
(Part XX, i.e. Art. 368, is modelled in `IndianConstitution.lean`; Part XVIII in
`IndianConstitutionPartXVIII.lean`.)

Dates are `yyyymmdd` natural numbers.  No Mathlib import.
-/

@[expose] public section

namespace IndianConstitutionPartsXIX_XXI_XXII

/-! ## Part XIX: Miscellaneous -/

/-- Art. 361: the President and Governors are not answerable to any court for the exercise of their
office; no criminal proceedings may be instituted or continued against them during the term; no
process for arrest or imprisonment may issue; civil proceedings for personal acts need two months'
prior written notice. -/
inductive Proceeding
  | official            -- acts in the exercise of the office (361(1))
  | criminal            -- 361(2)
  | arrestProcess       -- 361(3)
  | civilPersonal       -- 361(4)
  | againstGovernment   -- second proviso to 361(1)
  deriving DecidableEq, Repr

/-- Whether the proceeding can be brought against the President/Governor in office.
`monthsSinceNotice` is used only for `civilPersonal`. -/
def ProceedingAllowed (p : Proceeding) (monthsSinceNotice : Nat) : Bool :=
  match p with
  | .official => false
  | .criminal => false
  | .arrestProcess => false
  | .civilPersonal => decide (2 ≤ monthsSinceNotice)
  | .againstGovernment => true

theorem no_criminal_proceedings_in_office : ProceedingAllowed .criminal 100 = false := rfl
theorem civil_suit_needs_two_months_notice :
    ProceedingAllowed .civilPersonal 1 = false ∧ ProceedingAllowed .civilPersonal 2 = true := by
        decide
theorem government_still_suable : ProceedingAllowed .againstGovernment 0 = true := rfl

/-- Art. 361(1) first proviso: the President's conduct may be reviewed by a body designated by
either
House for investigating a charge under Art. 61 (impeachment). -/
def ConductReviewableUnderArt61 (bodyDesignatedByHouse : Bool) : Bool := bodyDesignatedByHouse

/-- Art. 361A: publication of a substantially true report of Parliamentary/Legislative proceedings
is
protected, unless made with malice, and not for secret sittings. -/
def ReportProtected (substantiallyTrue malice secretSitting : Bool) : Bool :=
  substantiallyTrue && !malice && !secretSitting

theorem malicious_report_unprotected (t s : Bool) : ReportProtected t true s = false := by
  simp [ReportProtected]

/-- Art. 361B: a member disqualified under the Tenth Schedule is also disqualified from any
remunerative political post until his term would expire or he is re-elected, whichever is earlier.
-/
def DisqualifiedFromPoliticalPost (monthsSinceDisqualification remainingTermMonths : Nat)
    (reelected : Bool) : Bool :=
  decide (monthsSinceDisqualification < remainingTermMonths) && !reelected

theorem reelection_ends_disqualification (m r : Nat) :
    DisqualifiedFromPoliticalPost m r true = false := by
  simp [DisqualifiedFromPoliticalPost]

/-- Art. 363: no court has jurisdiction in disputes arising out of pre-Constitution treaties with
Indian Rulers (subject to Art. 143 advisory reference). -/
def CourtHasJurisdictionOverRulerTreaty (viaArt143Reference : Bool) : Bool := viaArt143Reference

theorem courts_barred_from_ruler_treaties : CourtHasJurisdictionOverRulerTreaty false = false := rfl

/-- Art. 365: failure to comply with a Union direction entitles the President to hold that the
State's
Government cannot be carried on in accordance with the Constitution — a gateway to Art. 356. -/
def MayInvokeArt356Via365 (stateDefiedUnionDirection : Bool) : Bool := stateDefiedUnionDirection

/-- Art. 367(2): a reference to an Act of Parliament or a State Legislature includes an Ordinance.
Art. 367(3): "foreign State" means any State other than India. -/
inductive LegislativeInstrument | act | ordinance
  deriving DecidableEq, Repr

def CountsAsAct367 : LegislativeInstrument → Bool
  | .act => true
  | .ordinance => true

theorem ordinance_counts_as_act (i : LegislativeInstrument) : CountsAsAct367 i = true := by
  cases i <;> rfl

/-! ## Part XXI: temporary, transitional and special provisions -/

def commencementDate : Nat := 19500126

/-- Art. 369: for five years from commencement, Parliament could legislate on certain State List
trade matters as if they were in the Concurrent List; laws lapse on expiry (except things done). -/
def Art369Active (date : Nat) : Bool := decide (date < 19550126)

theorem art369_sunset : Art369Active 19540101 = true ∧ Art369Active 19550126 = false := by decide

/-- Art. 372(3): the President's power to adapt existing laws expired three years after commencement
(Art. 372(1): existing laws continue until altered or repealed by a competent authority). -/
def MayAdaptExistingLaw (date : Nat) : Bool := decide (date < 19530126)

theorem adaptation_window : MayAdaptExistingLaw 19521231 = true ∧
    MayAdaptExistingLaw 19530126 = false := by
  decide

def ExistingLawContinues (alteredOrRepealed : Bool) : Bool := !alteredOrRepealed

theorem existing_law_survives_until_changed : ExistingLawContinues false = true := rfl

/-- Art. 373: until Parliament legislated under Art. 22(7), or one year from commencement, whichever
is earlier, the President stood in for Parliament in Art. 22(4) and (7). -/
def Art373InForce (date : Nat) (parliamentLegislatedUnder22_7 : Bool) : Bool :=
  decide (date < 19510126) && !parliamentLegislatedUnder22_7

theorem art373_lapses_on_parliament_law : Art373InForce 19500601 true = false := by decide
theorem art373_lapses_after_a_year : Art373InForce 19510126 false = false := by decide

/-- Art. 392: removal-of-difficulties orders could not be made after the first meeting of Parliament
duly constituted, and had to be laid before Parliament. -/
def Art392OrderMayBeMade (parliamentHasMet : Bool) : Bool := !parliamentHasMet

theorem no_392_order_after_parliament_meets : Art392OrderMayBeMade true = false := rfl

/-- Arts. 371–371J: special provisions for particular States.  We record the list of States
concerned (Art. 371: Maharashtra and Gujarat; 371A Nagaland; 371B Assam; 371C Manipur; 371D
Andhra Pradesh/Telangana; 371E (university); 371F Sikkim; 371G Mizoram; 371H Arunachal Pradesh;
371I Goa; 371J Karnataka). -/
def specialProvisionArticles : List String :=
  ["371", "371A", "371B", "371C", "371D", "371E", "371F", "371G", "371H", "371I", "371J"]

theorem eleven_special_provision_articles : specialProvisionArticles.length = 11 := by decide

/-! ## Part XXII: short title, commencement, Hindi text, repeals -/

/-- Art. 394: certain articles came into force at once (on 26 November 1949); the rest on 26 January
1950, "the commencement of this Constitution". -/
def articlesInForceAtOnce : List Nat := [394, 5, 6, 7, 8, 9, 60, 324, 366, 367, 379, 380, 388, 391,
    392, 393]

def adoptionDate : Nat := 19491126

theorem sixteen_articles_in_force_at_once : articlesInForceAtOnce.length = 16 := by decide

theorem commencement_after_adoption : adoptionDate < commencementDate := by decide

def InForce (article : Nat) (date : Nat) : Bool :=
  if articlesInForceAtOnce.contains article then decide (adoptionDate ≤ date)
  else decide (commencementDate ≤ date)

theorem art_14_not_in_force_before_commencement : InForce 14 19491201 = false := by decide
theorem art_324_in_force_at_once : InForce 324 19491201 = true := by decide
theorem art_14_in_force_on_commencement : InForce 14 19500126 = true := by decide

/-- Art. 394A: the Hindi translation, published under the President's authority, is the
authoritative
Hindi text and has the same meaning as the original. -/
def HindiTextAuthoritative (publishedUnderPresidentsAuthority : Bool) : Bool :=
    publishedUnderPresidentsAuthority

/-- Art. 395: the Indian Independence Act, 1947 and the Government of India Act, 1935 (with their
amendments), are repealed — except the Abolition of Privy Council Jurisdiction Act, 1949. -/
inductive Enactment
  | indianIndependenceAct1947 | govtOfIndiaAct1935 | amendingActs1935 |
      abolitionOfPrivyCouncilAct1949
  deriving DecidableEq, Repr

def RepealedByArt395 : Enactment → Bool
  | .abolitionOfPrivyCouncilAct1949 => false
  | _ => true

theorem privy_council_abolition_survives :
    RepealedByArt395 .abolitionOfPrivyCouncilAct1949 = false := rfl
theorem govt_of_india_act_repealed : RepealedByArt395 .govtOfIndiaAct1935 = true := rfl

end IndianConstitutionPartsXIX_XXI_XXII
