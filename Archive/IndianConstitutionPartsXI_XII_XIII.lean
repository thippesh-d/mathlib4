/-
Copyright (c) 2026 The Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

/-!
Semantic model of Part XI (Relations between the Union and the States, Arts. 245–263), Part XII
(Finance, Property, Contracts and Suits, Arts. 264–300A) and Part XIII (Trade, Commerce and
Intercourse, Arts. 301–307) of the Constitution of India (text as on 10 September 2026).

Highlights: who may legislate on which List (Arts. 245–255), repugnancy between Union and State
laws (Arts. 251, 254), the Goods and Services Tax Council's weighted voting (Art. 279A), the
Finance Commission (Art. 280), borrowing (Arts. 292–293) and the right to property (Art. 300A).
No Mathlib import.
-/

@[expose] public section

namespace IndianConstitutionPartsXI_XII_XIII

/-! ## Part XI, Chapter I: legislative relations -/

/-- The Lists of the Seventh Schedule, plus residuary matters (Art. 248). -/
inductive Subject
  | unionList | stateList | concurrentList | residuary
  deriving DecidableEq, Repr

inductive Legislature
  | parliament | state
  deriving DecidableEq, Repr

/-- The special situations in which Parliament may legislate on a State List matter. -/
structure SpecialContext where
  /-- Art. 249: a Council of States resolution (two-thirds present and voting) is in force. -/
  councilResolutionInForce : Bool := false
  /-- Art. 250: a Proclamation of Emergency is in operation. -/
  emergencyInOperation : Bool := false
  /-- Art. 252: two or more States have consented by resolution (and the Act applies to them). -/
  statesConsented : Bool := false
  /-- Art. 253: implementing a treaty, agreement or convention. -/
  implementsTreaty : Bool := false
  /-- Art. 246(4): the matter concerns territory not included in a State. -/
  territoryOutsideStates : Bool := false

/-- Art. 246 and 248: who may make a law on a subject. -/
def mayLegislate (who : Legislature) (s : Subject) (c : SpecialContext := {}) : Bool :=
  match who, s with
  | .parliament, .unionList => true
  | .state, .unionList => false                                  -- Art. 246(1): exclusive
  | .parliament, .concurrentList => true                         -- Art. 246(2)
  | .state, .concurrentList => true
  | .parliament, .stateList =>                                   -- Arts. 249, 250, 252, 253, 246(4)
      c.councilResolutionInForce || c.emergencyInOperation || c.statesConsented ||
        c.implementsTreaty || c.territoryOutsideStates
  | .state, .stateList => true                                   -- Art. 246(3)
  | .parliament, .residuary => true                              -- Art. 248
  | .state, .residuary => false

theorem union_list_is_exclusive : mayLegislate .state .unionList = false := rfl
theorem concurrent_list_is_shared : mayLegislate .parliament .concurrentList = true ∧
    mayLegislate .state .concurrentList = true := ⟨rfl, rfl⟩
theorem residuary_is_parliaments : mayLegislate .parliament .residuary = true ∧
    mayLegislate .state .residuary = false := ⟨rfl, rfl⟩

/-- In ordinary times Parliament cannot legislate on the State List. -/
theorem parliament_needs_special_reason_for_state_list :
    mayLegislate .parliament .stateList = false := rfl

theorem emergency_opens_state_list : mayLegislate .parliament .stateList { emergencyInOperation :=
    true } = true := rfl
theorem treaty_opens_state_list : mayLegislate .parliament .stateList { implementsTreaty :=
    true } = true := rfl
theorem council_resolution_opens_state_list :
    mayLegislate .parliament .stateList { councilResolutionInForce := true } = true := rfl

/-- Art. 249(1): the Council of States resolution requires two-thirds of members present and
voting. -/
def CouncilResolution249Passes (yes no : Nat) : Prop := 2 * (yes + no) ≤ 3 * yes

instance (y n : Nat) : Decidable (CouncilResolution249Passes y n) := by
  unfold CouncilResolution249Passes; infer_instance

theorem resolution_249_example : CouncilResolution249Passes 20 10 ∧
    ¬ CouncilResolution249Passes 19 10 := by
  decide

/-- Art. 249(2): a resolution lasts at most one year, but may be renewed year by year.
Art. 249(3), 250(2): the resulting laws cease six months after the resolution/Proclamation ends. -/
def ResolutionTermOK (months : Nat) : Prop := months ≤ 12

def LawSurvivalMonthsAfterEnd : Nat := 6

theorem resolution_cap : ResolutionTermOK 12 ∧ ¬ ResolutionTermOK 13 := by
  unfold ResolutionTermOK; decide

/-- Art. 254: repugnancy in the Concurrent List.  The State law prevails (in that State) only if it
is later than the Parliamentary law, was reserved for the President and received his assent, and
Parliament has not subsequently legislated on the same matter. -/
inductive Winner | parliament | state
  deriving DecidableEq, Repr

def repugnancy254 (stateLawLater : Bool) (reservedAndAssented : Bool)
    (parliamentLegislatedAgain : Bool) : Winner :=
  if stateLawLater && reservedAndAssented && !parliamentLegislatedAgain then .state else .parliament

theorem earlier_state_law_loses (r p : Bool) : repugnancy254 false r p = .parliament := by
  simp [repugnancy254]

theorem unreserved_state_law_loses (l p : Bool) : repugnancy254 l false p = .parliament := by
  simp [repugnancy254]

theorem presidential_assent_lets_state_law_prevail :
    repugnancy254 true true false = .state := rfl

/-- Art. 254(2) proviso: Parliament can override the State law at any time by new legislation. -/
theorem parliament_can_override_later : repugnancy254 true true true = .parliament := rfl

/-- Art. 251: for matters Parliament legislated on under Arts. 249/250, the Union law prevails over
a
repugnant State law, but only *so long as* the Union law has effect — the State law is merely
inoperative, not void. -/
inductive Status251 | operative | inoperative
  deriving DecidableEq, Repr

def stateLawStatus251 (repugnant : Bool) (unionLawStillInEffect : Bool) : Status251 :=
  if repugnant && unionLawStillInEffect then .inoperative else .operative

theorem state_law_revives_when_union_law_lapses (r : Bool) :
    stateLawStatus251 r false = .operative := by simp [stateLawStatus251]

/-- Art. 255: a missing recommendation or previous sanction does not invalidate an Act if the right
authority later gave assent (Governor's recommendation: assent by Governor or President; the
President's sanction: assent by the President). -/
def Art255Saves (requiredFromPresident : Bool) (assentedByPresident assentedByGovernor : Bool) :
    Bool :=
  if requiredFromPresident then assentedByPresident else (assentedByPresident || assentedByGovernor)

theorem governor_recommendation_can_be_cured_by_either :
    Art255Saves false true false = true ∧ Art255Saves false false true = true := ⟨rfl, rfl⟩

theorem presidents_sanction_needs_presidents_assent :
    Art255Saves true false true = false := rfl

/-- Art. 245(2): no law made by Parliament is invalid because of extra-territorial operation. -/
def InvalidForExtraTerritoriality : Bool := false

/-! ### Part XI, Chapter II: administrative relations; Art. 262–263 -/

/-- Art. 256: State executive power must ensure compliance with Union laws; the Union may give
directions to a State for that purpose. -/
def UnionMayDirectStateForCompliance : Bool := true

/-- Art. 262(2): Parliament may by law oust the jurisdiction of all courts (including the Supreme
Court) over inter-State water disputes. -/
def CourtsMayHearWaterDispute (parliamentOustedJurisdiction : Bool) : Bool :=
    !parliamentOustedJurisdiction

theorem water_disputes_can_be_ousted : CourtsMayHearWaterDispute true = false := rfl

/-! ## Part XII: finance -/

/-- Art. 265: no tax shall be levied or collected except by authority of law. -/
def TaxValid (authorityOfLaw : Bool) : Bool := authorityOfLaw

theorem no_tax_without_law : TaxValid false = false := rfl

/-- Art. 280(1): a Finance Commission is constituted at the expiration of every fifth year (or
earlier if the President considers it necessary), with a Chairman and four other members. -/
def FinanceCommissionSize : Nat := 1 + 4

def FinanceCommissionDue (yearsSinceLast : Nat) (earlierIfNecessary : Bool) : Bool :=
  decide (5 ≤ yearsSinceLast) || earlierIfNecessary

theorem finance_commission_five_members : FinanceCommissionSize = 5 := rfl
theorem commission_every_fifth_year : FinanceCommissionDue 5 false = true ∧
    FinanceCommissionDue 4 false = false ∧ FinanceCommissionDue 2 true = true := by decide

/-- Art. 279A(9): decisions of the GST Council need not less than three-fourths of the weighted
votes of members present and voting, where the Centre's vote has weight one-third and the votes
of all States taken together have weight two-thirds (each State voting having an equal share).

With `n` States voting, `y` of which vote yes, and the Centre voting yes iff `c`:
the weighted yes share is `c/3 + (2/3)(y/n)`, so the condition is `4·c·n + 8·y ≥ 9·n`. -/
def GSTDecisionPasses (centreYes : Bool) (statesVoting statesYes : Nat) : Prop :=
  9 * statesVoting ≤ 4 * (if centreYes then statesVoting else 0) + 8 * statesYes

instance (c : Bool) (n y : Nat) : Decidable (GSTDecisionPasses c n y) := by
  unfold GSTDecisionPasses; infer_instance

/-- The Centre has a veto: without its vote no decision can pass (if any State votes). -/
theorem centre_has_veto (n y : Nat) (hn : 0 < n) (hy : y ≤ n) : ¬ GSTDecisionPasses false n y := by
  unfold GSTDecisionPasses; simp; omega

/-- With the Centre's vote, a decision passes iff at least five-eighths of the voting States agree
(`8y ≥ 5n`). -/
theorem centre_yes_needs_five_eighths (n y : Nat) :
    GSTDecisionPasses true n y ↔ 5 * n ≤ 8 * y := by
  unfold GSTDecisionPasses; simp; omega

/-- States can therefore block a decision with just over three-eighths of the States opposing:
out of 8 voting States, 3 opposing (5 yes) is exactly enough to pass, 4 opposing is not. -/
theorem three_eighths_blocking : GSTDecisionPasses true 8 5 ∧ ¬ GSTDecisionPasses true 8 4 := by
    decide

/-- States alone (without the Centre) cannot pass anything, even unanimously. -/
theorem unanimous_states_not_enough : ¬ GSTDecisionPasses false 29 29 := by decide

/-- Art. 279A(7): one-half of the total members form the quorum. -/
def GSTQuorum (present total : Nat) : Prop := total ≤ 2 * present

instance (p t : Nat) : Decidable (GSTQuorum p t) := by unfold GSTQuorum; infer_instance

/-- Art. 292, 293: executive power to borrow within limits fixed by law; a State may not raise a
loan without the Government of India's consent while a Union loan or guaranteed loan is
outstanding. -/
def StateMayBorrow (outstandingUnionLoanOrGuarantee : Bool) (unionConsent : Bool) : Bool :=
  !outstandingUnionLoanOrGuarantee || unionConsent

theorem state_needs_consent_while_indebted_to_union : StateMayBorrow true false = false := rfl
theorem state_free_when_no_union_loan (c : Bool) : StateMayBorrow false c = true := rfl

/-- Art. 299(1): contracts are made in the name of the President or the Governor; Art. 299(2):
neither
is personally liable, nor is any person executing the contract on their behalf. -/
def ContractFormValid (expressedInNameOfPresidentOrGovernor : Bool) (executedByAuthorisedPerson :
    Bool) : Bool :=
  expressedInNameOfPresidentOrGovernor && executedByAuthorisedPerson

def PersonallyLiable299 (_isPresidentOrGovernorOrExecutor : Bool) : Bool := false

theorem no_personal_liability (b : Bool) : PersonallyLiable299 b = false := rfl

/-- Art. 300A: no person (citizen or not) shall be deprived of property save by authority of law.
The right is constitutional but, since the 44th Amendment, is *not* in Part III (it is a Part XII
provision), so Art. 32 is not available in the same way. -/
def PropertyDeprivationLawful (authorityOfLaw : Bool) : Bool := authorityOfLaw

theorem property_deprivation_needs_law : PropertyDeprivationLawful false = false := rfl

/-- Art. 300A is in Part XII, not Part III. -/
def art300A_partNumber : Nat := 12

theorem art300A_not_fundamental_right : art300A_partNumber ≠ 3 := by decide

/-! ## Part XIII: trade, commerce and intercourse -/

/-- Art. 301: trade, commerce and intercourse throughout India shall be free, subject to Arts.
302–305. -/
def TradeFree (restrictedByParliament302 restrictedByState304 : Bool) : Bool :=
  !(restrictedByParliament302 || restrictedByState304)

/-- Art. 303(1): neither Parliament nor a State may, by virtue of a Seventh Schedule entry on trade
and commerce, give preference to one State over another or discriminate between States — except
when Parliament declares that this is necessary for dealing with scarcity of goods (Art. 303(2)). -/
def PreferenceBetweenStatesAllowed (parliamentDeclaresScarcity : Bool) : Bool :=
    parliamentDeclaresScarcity

theorem no_preference_without_scarcity_declaration :
    PreferenceBetweenStatesAllowed false = false := rfl

/-- Art. 304(b): a State may impose reasonable restrictions on trade with or within it in the public
interest, but a Bill for that purpose needs the President's previous sanction. -/
def StateTradeRestrictionBillMayBeIntroduced (presidentPreviousSanction : Bool) : Bool :=
  presidentPreviousSanction

end IndianConstitutionPartsXI_XII_XIII
