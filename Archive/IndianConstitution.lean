/-
Copyright (c) 2026 The Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

/-!
A small formalisation of parts of the Constitution of India (text as on 10 September 2026).

Scope.  This is not the whole Constitution (which has 395+ articles and 12 Schedules); it
formalises a few self-contained, checkable provisions, each tagged with the article it models:

* Art. 79, 80, 81, 124(2): size/age bounds of Parliament and the Supreme Court;
* Art. 368: the amending procedure (special majority, entrenched provisions needing
  ratification by half the States, assent);
* Art. 13: ordinary laws abridging Part III are void, amendments under Art. 368 are not;
* Art. 14/15: non-discrimination as a predicate on State action.

Judicial doctrines (e.g. the basic structure doctrine) are *not* in the text and are therefore
modelled as an explicit, separate hypothesis (`BasicStructure`), never as part of the text.
No Mathlib import: this file only needs Lean core.
-/

@[expose] public section

namespace IndianConstitution

/-! ## Article identifiers -/

/-- An article number such as `21` or `21A`. -/
structure ArticleId where
  num : Nat
  suffix : Option Char := none
  deriving DecidableEq, Repr

/-- The article with number `n` and no letter suffix. -/
def art (n : Nat) : ArticleId := ⟨n, none⟩

/-- Part III (Fundamental Rights) is Articles 12–35, including lettered articles such as 21A. -/
def InPartIII (a : ArticleId) : Prop := 12 ≤ a.num ∧ a.num ≤ 35

instance (a : ArticleId) : Decidable (InPartIII a) := by unfold InPartIII; infer_instance

example : InPartIII (art 14) := by decide
example : InPartIII ⟨21, some 'A'⟩ := by decide
example : ¬ InPartIII (art 36) := by decide

/-! ## Structure of Parliament and the Supreme Court -/

/-- Art. 79: Parliament consists of the President and two Houses. -/
inductive ParliamentComponent
  | president | councilOfStates | houseOfThePeople
  deriving DecidableEq, Repr

/-- Art. 80(1): 12 nominated members plus at most 238 representatives of States and UTs. -/
structure CouncilOfStates where
  nominated : Nat
  representatives : Nat
  hNom : nominated = 12
  hRep : representatives ≤ 238

/-- Art. 81(1): at most 530 members from States and at most 20 from Union territories. -/
structure HouseOfThePeople where
  fromStates : Nat
  fromUTs : Nat
  hStates : fromStates ≤ 530
  hUTs : fromUTs ≤ 20

def CouncilOfStates.size (c : CouncilOfStates) : Nat := c.nominated + c.representatives
def HouseOfThePeople.size (h : HouseOfThePeople) : Nat := h.fromStates + h.fromUTs

/-- Art. 80: the Council of States has at most 250 members. -/
theorem CouncilOfStates.size_le (c : CouncilOfStates) : c.size ≤ 250 := by
  have := c.hNom; have := c.hRep; unfold size; omega

/-- Art. 81: the House of the People has at most 550 members. -/
theorem HouseOfThePeople.size_le (h : HouseOfThePeople) : h.size ≤ 550 := by
  have := h.hStates; have := h.hUTs; unfold size; omega

/-- Art. 124(2): a Supreme Court Judge holds office until the age of sixty-five,
unless he resigns or is removed (Art. 124(2)(a),(b), 124(4)). -/
def holdsSCOffice (age : Nat) (resigned removed : Bool) : Prop :=
  age ≤ 65 ∧ resigned = false ∧ removed = false

theorem sc_judge_retires_at_65 (age : Nat) (r d : Bool) (h : 65 < age) :
    ¬ holdsSCOffice age r d := by
  unfold holdsSCOffice; omega

/-! ## Article 368: amendment of the Constitution -/

/-- A provision of the Constitution that an amendment bill may seek to change. -/
inductive Provision
  | article (a : ArticleId)
  | seventhScheduleList          -- Art. 368(2) proviso (c)
  | stateRepresentation          -- proviso (d): representation of States in Parliament
  deriving DecidableEq

/-- Art. 368(2) proviso (a),(b),(e): the provisions that need ratification by the States.
(a) Arts. 54, 55, 73, 162, 241, 279A;
(b) Chapter IV of Part V (Arts. 124–147), Chapter V of Part VI (Arts. 214–231),
    Chapter I of Part XI (Arts. 245–255);
(c) the Lists in the Seventh Schedule; (d) representation of States in Parliament;
(e) Art. 368 itself. -/
def Entrenched : Provision → Prop
  | .article a =>
      a ∈ [art 54, art 55, art 73, art 162, art 241, ⟨279, some 'A'⟩, art 368]
        ∨ (124 ≤ a.num ∧ a.num ≤ 147)
        ∨ (214 ≤ a.num ∧ a.num ≤ 231)
        ∨ (245 ≤ a.num ∧ a.num ≤ 255)
  | .seventhScheduleList => True
  | .stateRepresentation => True

/-- The Union Judiciary (e.g. Art. 124) is entrenched. -/
theorem art124_entrenched : Entrenched (.article (art 124)) := by
  right; left; decide

/-- Art. 368 itself can only be amended with State ratification (Art. 368(2)(e)). -/
theorem art368_entrenched : Entrenched (.article (art 368)) := by
  left; decide

/-- Fundamental rights (Art. 14) are *not* entrenched in the sense of the proviso. -/
theorem art14_not_entrenched : ¬ Entrenched (.article (art 14)) := by
  unfold Entrenched; decide

/-- The votes cast in one House on an amendment Bill.  Abstentions are neither in `yes` nor
`no`; `yes + no` is the number *present and voting*. -/
structure HouseVote where
  /-- total membership of the House -/
  total : Nat
  yes : Nat
  no : Nat

/-- Art. 368(2): the Bill is passed by a majority of the total membership of the House
**and** by a majority of not less than two-thirds of the members present and voting. -/
def HouseVote.Passes (v : HouseVote) : Prop :=
  v.total < 2 * v.yes ∧ 2 * (v.yes + v.no) ≤ 3 * v.yes

/-- Two-thirds of those present and voting really is a two-thirds majority. -/
theorem HouseVote.passes_two_thirds (v : HouseVote) (h : v.Passes) : v.no ≤ v.yes / 2 := by
  unfold Passes at h; omega

/-- A Bill that passes has strictly more "yes" than "no" votes. -/
theorem HouseVote.passes_yes_gt_no (v : HouseVote) (h : v.Passes) : v.no < v.yes := by
  unfold Passes at h; omega

/-- An amendment Bill and the progress made by it. -/
structure AmendmentBill where
  changes : List Provision
  lokSabha : HouseVote          -- House of the People
  rajyaSabha : HouseVote        -- Council of States
  /-- Number of States whose Legislatures have passed ratifying resolutions
  *before* the Bill was presented for assent. -/
  ratifiedStates : Nat
  /-- Total number of States. -/
  totalStates : Nat
  presentedToPresident : Bool
  presidentAssented : Bool

/-- Art. 368(2) proviso: if any entrenched provision is changed, at least one half of the
States must have ratified. -/
def AmendmentBill.RatificationOK (b : AmendmentBill) : Prop :=
  (∃ p ∈ b.changes, Entrenched p) → b.totalStates ≤ 2 * b.ratifiedStates

/-- The Bill satisfies every procedural requirement of Art. 368(2). -/
def AmendmentBill.Valid (b : AmendmentBill) : Prop :=
  b.lokSabha.Passes ∧ b.rajyaSabha.Passes ∧ b.RatificationOK ∧
    b.presentedToPresident = true ∧ b.presidentAssented = true

/-- Art. 368(2): a valid Bill amends the Constitution, i.e. the Constitution "shall stand
amended in accordance with the terms of the Bill". -/
def AmendmentBill.TakesEffect (b : AmendmentBill) : Prop := b.Valid

/-- Both Houses must pass by special majority — one House alone is not enough. -/
theorem amendment_needs_both_houses (b : AmendmentBill) (h : b.TakesEffect) :
    b.lokSabha.Passes ∧ b.rajyaSabha.Passes := ⟨h.1, h.2.1⟩

/-- An amendment touching Art. 368, or any other entrenched provision, requires that at least
half of the States ratified it. -/
theorem entrenched_needs_ratification (b : AmendmentBill) (h : b.TakesEffect)
    (p : Provision) (hp : p ∈ b.changes) (hE : Entrenched p) :
    b.totalStates ≤ 2 * b.ratifiedStates :=
  h.2.2.1 ⟨p, hp, hE⟩

/-- Concretely: amending Art. 124 with fewer than half the States ratifying never takes effect. -/
theorem amend_art124_without_states_fails (b : AmendmentBill)
    (hc : Provision.article (art 124) ∈ b.changes)
    (hs : 2 * b.ratifiedStates < b.totalStates) : ¬ b.TakesEffect :=
  fun h => by
    have := entrenched_needs_ratification b h _ hc art124_entrenched
    omega

/-- Art. 14 may be amended without State ratification (only the special majorities and assent). -/
theorem amend_art14_needs_no_states (b : AmendmentBill)
    (hc : b.changes = [Provision.article (art 14)])
    (h1 : b.lokSabha.Passes) (h2 : b.rajyaSabha.Passes)
    (hp : b.presentedToPresident = true) (ha : b.presidentAssented = true) :
    b.TakesEffect := by
  refine ⟨h1, h2, ?_, hp, ha⟩
  rintro ⟨q, hq, hE⟩
  rw [hc] at hq
  simp only [List.mem_singleton] at hq
  subst hq
  exact absurd hE art14_not_entrenched

/-- The assent is not optional: a Bill without assent cannot take effect. -/
theorem amendment_needs_assent (b : AmendmentBill) (h : b.TakesEffect) :
    b.presidentAssented = true := h.2.2.2.2

/-! ## Articles 12–13: the State and laws inconsistent with fundamental rights -/

/-- What kind of instrument is under consideration (Art. 13(3)(a), 13(4), 368(3)). -/
inductive Instrument
  | ordinaryLaw          -- Act, Ordinance, order, bye-law, rule, regulation, custom, usage…
  | constitutionalAmendment  -- made under Art. 368
  deriving DecidableEq, Repr

/-- Art. 13(2): the State shall not make any law which takes away or abridges the rights
conferred by Part III; such a law is void to the extent of the contravention.
Art. 13(4) and 368(3): Art. 13 does not apply to amendments made under Art. 368. -/
def VoidUnderArt13 (i : Instrument) (abridgesPartIII : Prop) : Prop :=
  i = Instrument.ordinaryLaw ∧ abridgesPartIII

theorem ordinary_law_abridging_rights_void (P : Prop) (hP : P) :
    VoidUnderArt13 .ordinaryLaw P := ⟨rfl, hP⟩

/-- Art. 13(4): an amendment is never void *under Art. 13*, however it affects Part III. -/
theorem amendment_not_void_under_art13 (P : Prop) :
    ¬ VoidUnderArt13 .constitutionalAmendment P := by
  rintro ⟨h, _⟩; cases h

/-- A law consistent with Part III is not void under Art. 13. -/
theorem consistent_law_not_void (i : Instrument) (P : Prop) (hP : ¬ P) :
    ¬ VoidUnderArt13 i P := fun h => hP h.2

/-! ## Articles 14–15: non-discrimination -/

/-- Grounds enumerated in Art. 15(1). -/
inductive Ground
  | religion | race | caste | sex | placeOfBirth
  deriving DecidableEq, Repr

/-- A State action treats citizens differently, and states the reasons for doing so. -/
structure StateAction where
  /-- The grounds on which the action discriminates. -/
  grounds : List Ground
  /-- Whether any ground other than those of Art. 15(1) is used. -/
  otherGround : Bool := false

/-- Art. 15(1): the State shall not discriminate against any citizen on grounds *only* of
religion, race, caste, sex, place of birth or any of them.  Modelled here as: the action
is prohibited iff it relies on at least one listed ground and no other ground. -/
def ProhibitedByArt15_1 (a : StateAction) : Prop :=
  a.grounds ≠ [] ∧ a.otherGround = false

/-- Art. 15(3): special provision for women and children is permitted. -/
def SpecialProvisionForWomenChildren (a : StateAction) : Prop :=
  a.grounds = [Ground.sex]

/-- An action that discriminates solely on the ground of caste is prohibited. -/
theorem caste_only_prohibited :
    ProhibitedByArt15_1 { grounds := [.caste] } := by
  refine ⟨by simp, rfl⟩

/-- An action that also relies on a non-listed ground is not caught by Art. 15(1) ("only"). -/
theorem mixed_grounds_not_15_1 (gs : List Ground) :
    ¬ ProhibitedByArt15_1 { grounds := gs, otherGround := true } := by
  rintro ⟨_, h⟩; cases h

/-! ## A basic-structure hypothesis (judicial doctrine, *not* constitutional text)

Art. 368(5) (inserted by the 42nd Amendment) declared that there is *no limitation whatever*
on the constituent power, but it was held invalid in *Minerva Mills* (see the footnote to
Art. 368 in the official text). We therefore model the "basic structure" restriction as an
optional extra hypothesis, kept apart from the textual theorems above. -/

/-- A predicate saying which proposed changes would destroy the basic structure. -/
def BasicStructure := Provision → Prop

/-- Under the basic-structure doctrine an amendment is effective iff it is valid under
Art. 368 **and** it changes no provision in the protected core. -/
def AmendmentBill.EffectiveWithDoctrine (core : BasicStructure) (b : AmendmentBill) : Prop :=
  b.TakesEffect ∧ ∀ p ∈ b.changes, ¬ core p

/-- The doctrine only ever restricts: anything effective with the doctrine is effective by the text.
-/
theorem effectiveWithDoctrine_implies_takesEffect (core : BasicStructure) (b : AmendmentBill)
    (h : b.EffectiveWithDoctrine core) : b.TakesEffect := h.1

/-- Without any protected core the doctrine adds nothing: the two notions coincide. -/
theorem effective_iff_no_core (b : AmendmentBill) :
    b.EffectiveWithDoctrine (fun _ => False) ↔ b.TakesEffect :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ h => h⟩⟩

end IndianConstitution
