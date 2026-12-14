/-
Copyright (c) 2026 The Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

/-!
Semantic model of Part XVIII (Emergency Provisions, Arts. 352–360) of the Constitution of India
(text as on 10 September 2026): national emergency (Art. 352), its effects (Arts. 353, 354, 358,
359), the duty of the Union (Art. 355), President's rule in a State (Arts. 356–357) and
financial emergency (Art. 360).

Time is measured in whole months (or days where the text says "thirty days"/"fourteen days").
Whether the President is "satisfied" is not modelled; Art. 352(3) (written decision of the
Union Cabinet) is.  The Punjab provisos of Arts. 356(4) and 356(5) (1987) are omitted.
No Mathlib import.
-/

@[expose] public section

namespace IndianConstitutionPartXVIII

/-! ## Majorities of Houses -/

/-- Votes in a House on a resolution.  `yes + no` = members present and voting. -/
structure Votes where
  total : Nat
  yes : Nat
  no : Nat

/-- Art. 352(6): a resolution under Art. 352(4),(5) passes only by a majority of the **total
membership** and by at least two-thirds of the members present and voting. -/
def Votes.Special (v : Votes) : Prop := v.total < 2 * v.yes ∧ 2 * (v.yes + v.no) ≤ 3 * v.yes

/-- Arts. 356(3), 360(2)(c): "approved by resolutions of both Houses" — an ordinary majority of
members present and voting (Art. 100(1)); no special majority is required. -/
def Votes.Ordinary (v : Votes) : Prop := v.no < v.yes

/-- A special-majority resolution is in particular an ordinary one. -/
theorem Votes.special_implies_ordinary (v : Votes) (h : v.Special) : v.Ordinary := by
  unfold Votes.Special at h; unfold Votes.Ordinary; omega

/-- The converse fails: 6 yes, 5 no out of 11 present of 20 members is an ordinary majority, but
not a majority of the total membership. -/
theorem ordinary_not_special : ∃ v : Votes, v.Ordinary ∧ ¬ v.Special :=
  ⟨⟨20, 6, 5⟩, by unfold Votes.Ordinary; decide, by unfold Votes.Special; decide⟩

/-! ## Art. 352: Proclamation of (national) Emergency -/

/-- Grounds of Art. 352(1) (and the 1978 substitution of "armed rebellion" for
"internal disturbance"). -/
inductive Ground352
  | war | externalAggression | armedRebellion
  deriving DecidableEq, Repr

/-- Art. 352(3): a Proclamation (or a varying Proclamation) cannot be issued unless the
Union Cabinet's decision has been communicated to the President in writing. -/
def CanIssue352 (cabinetDecisionInWriting : Bool) : Bool := cabinetDecisionInWriting

theorem no_emergency_without_cabinet_in_writing : CanIssue352 false = false := rfl

/-- Art. 352(4): unless approved by resolutions of both Houses (with the Art. 352(6) majority)
within one month, the Proclamation ceases to operate. -/
def Approved352 (cos hop : Votes) : Prop := cos.Special ∧ hop.Special

/-- Art. 352(4) first proviso: if the House of the People was dissolved, and the Council of States
approved, the Proclamation survives until thirty days after the House first sits, unless it also
approves within that period. -/
def SurvivesDissolution352 (councilApproved : Bool) (daysSinceHoPFirstSits : Nat)
    (hopApprovedInTime : Bool) : Bool :=
  councilApproved && (decide (daysSinceHoPFirstSits < 30) || hopApprovedInTime)

theorem dissolution_proviso :
    SurvivesDissolution352 true 29 false = true ∧ SurvivesDissolution352 true 30 false = false ∧
      SurvivesDissolution352 true 45 true = true ∧ SurvivesDissolution352 false 5 true = false := by
  decide

/-- Art. 352(4),(5): months for which a Proclamation remains in force, given the month `m0`
(≤ 1) in which both Houses approved it and the number of continuance resolutions `k`.
Each approval gives six months; each continuance resolution six more. -/
def monthsInForce352 (m0 k : Nat) : Nat := m0 + 6 * (k + 1)

theorem first_approval_gives_six_months : monthsInForce352 1 0 = 7 := by decide

/-- There is **no upper bound** on a national emergency under Art. 352: for every bound there
is a number of renewals which exceeds it. Contrast with `art356_max_months` below. -/
theorem art352_unbounded (bound : Nat) : ∃ k, bound < monthsInForce352 1 k :=
  ⟨bound, by unfold monthsInForce352; omega⟩

/-- Art. 352(7): the President shall revoke the Proclamation if the House of the People passes a
resolution disapproving it (or its continuance).  Only the House of the People matters. -/
def MustRevoke352 (hopDisapproves _councilDisapproves : Bool) : Bool := hopDisapproves

theorem council_cannot_force_revocation : MustRevoke352 false true = false := rfl

/-- Art. 352(8): a notice signed by not less than one-tenth of the total number of members of the
House of the People for a disapproval resolution forces a special sitting within fourteen days. -/
def SpecialSittingRequired (signers total : Nat) : Prop := total ≤ 10 * signers

instance (a b : Nat) : Decidable (SpecialSittingRequired a b) := by
  unfold SpecialSittingRequired; infer_instance

theorem one_tenth_rule : SpecialSittingRequired 55 543 ∧ ¬ SpecialSittingRequired 54 543 := by
  decide

/-- Art. 352(9): different Proclamations on different grounds may coexist. -/
def MayIssueAnother352 (_existingInOperation : Bool) : Bool := true

/-! ## Art. 353: effect of a Proclamation -/

/-- Art. 353: while a Proclamation of Emergency is in operation, the Union may give directions
to any State on how it exercises its executive power, and Parliament may legislate on any matter
(even outside the Union List) conferring powers and duties on Union authorities.  Where the
Proclamation covers only a part of India, this extends to other States only if the security of
India is threatened by activities in or in relation to the part under Emergency. -/
def UnionMayDirectState (emergencyInOperation : Bool) (stateInEmergencyArea : Bool)
    (emergencyOnlyInPart : Bool) (threatFromEmergencyArea : Bool) : Bool :=
  emergencyInOperation &&
    (!emergencyOnlyInPart || stateInEmergencyArea || threatFromEmergencyArea)

theorem no_directions_without_emergency (a b c : Bool) :
    UnionMayDirectState false a b c = false := by simp [UnionMayDirectState]

theorem partial_emergency_spillover :
    UnionMayDirectState true false true true = true ∧
      UnionMayDirectState true false true false = false := by decide

/-! ## Art. 354: revenue distribution -/

/-- Art. 354: the President may modify arts. 268–279 while the Emergency lasts, but not beyond the
end of the financial year in which it ceases. -/
def Art354OrderValid (emergencyInOperation : Bool) (extendsPastFYEnd : Bool) : Bool :=
  emergencyInOperation && !extendsPastFYEnd

/-! ## Art. 355: duty of the Union -/

/-- Art. 355: the Union must protect every State against external aggression and internal
disturbance and ensure that every State's government is carried on in accordance with the
Constitution. -/
inductive Threat | externalAggression | internalDisturbance | unconstitutionalGovernment
  deriving DecidableEq, Repr

def UnionDutyToProtect (_ : Threat) (_stateName : Nat) : Bool := true

theorem union_protects_every_state (t : Threat) (s : Nat) : UnionDutyToProtect t s = true := rfl

/-! ## Art. 358: automatic suspension of Art. 19 -/

/-- Art. 358(1): Art. 19 is suspended only while the Emergency was declared on the ground of
**war or external aggression** — not armed rebellion. -/
def Art19Suspended (g : Ground352) : Bool :=
  match g with
  | .war | .externalAggression => true
  | .armedRebellion => false

theorem armed_rebellion_does_not_suspend_art19 : Art19Suspended .armedRebellion = false := rfl
theorem war_suspends_art19 : Art19Suspended .war = true := rfl

/-- Art. 358(2): the suspension protects a law only if it contains a recital that it is in
relation to the Proclamation in operation (and an executive action only if taken under such a
law). -/
def Art358Protects (g : Ground352) (lawHasRecital : Bool) : Bool :=
  Art19Suspended g && lawHasRecital

theorem no_recital_no_protection (g : Ground352) : Art358Protects g false = false := by
  simp [Art358Protects]

/-! ## Art. 359: suspension of the right to move courts -/

/-- A Part III article, identified by number and optional letter suffix (`21A`). -/
abbrev PartIIIArticle := Nat × Option Char

/-- Art. 359(1): the President may suspend the right to move any court to enforce any Part III
right **except Arts. 20 and 21**. -/
def Suspendable (a : PartIIIArticle) : Bool :=
  decide (12 ≤ a.1) && decide (a.1 ≤ 35) && !(decide (a = (20, none)) || decide (a = (21, none)))

theorem arts_20_21_never_suspendable :
    Suspendable (20, none) = false ∧ Suspendable (21, none) = false := by decide

theorem other_rights_suspendable :
    Suspendable (14, none) = true ∧ Suspendable (19, none) = true ∧ Suspendable (22, none) = true
      ∧ Suspendable (32, none) = true := by decide

/-- Note the letter: Art. 21A (right to education) is a different article from Art. 21 and is
therefore suspendable. -/
theorem art21A_is_suspendable : Suspendable (21, some 'A') = true := by decide

/-- Art. 359(1A),(1B): the State's freed power is subject to the same recital requirement. -/
def Art359Protects (articleSuspended : Bool) (lawHasRecital : Bool) : Bool :=
  articleSuspended && lawHasRecital

/-- Art. 359 and Art. 358 compared: Art. 358 is automatic but limited to Art. 19 and to war
or external aggression; Art. 359 needs a Presidential order but covers (almost) all of Part III
and any Emergency ground. -/
theorem art358_vs_359_ground :
    Art19Suspended .armedRebellion = false ∧
      Suspendable (19, none) = true := by decide

/-! ## Art. 356–357: President's rule in a State -/

/-- Art. 356(1) proviso: the President cannot assume High Court powers or suspend constitutional
provisions relating to High Courts. -/
inductive Power356
  | stateExecutive | governorPowers | bodyOrAuthority | stateLegislaturePowersToParliament
  | highCourtPowers | highCourtProvisions
  deriving DecidableEq, Repr

def Art356Permits : Power356 → Bool
  | .highCourtPowers => false
  | .highCourtProvisions => false
  | _ => true

theorem high_courts_protected_in_presidents_rule :
    Art356Permits .highCourtPowers = false ∧ Art356Permits .highCourtProvisions = false := ⟨rfl,
        rfl⟩

/-- Art. 356(3): a Proclamation ceases at the end of two months unless approved by both
Houses (ordinary majority). -/
def Lapses356 (monthsSinceIssue : Nat) (approved : Bool) : Bool :=
  decide (2 ≤ monthsSinceIssue) && !approved

theorem proclamation_lapses_without_approval : Lapses356 2 false = true := by decide
theorem proclamation_survives_with_approval (m : Nat) : Lapses356 m true = false := by
  simp [Lapses356]

/-- Art. 356(4),(5): a Proclamation lasts six months from issue, extendable by six months at a
time by both Houses, but never more than three years in total; beyond one year it needs both
(a) a Proclamation of Emergency in operation and (b) an Election Commission certificate. -/
def Valid356Duration (months : Nat) (emergencyInOperation ecCertifies : Bool) : Prop :=
  months ≤ 36 ∧ (12 < months → emergencyInOperation = true ∧ ecCertifies = true)

instance (m : Nat) (a b : Bool) : Decidable (Valid356Duration m a b) := by
  unfold Valid356Duration; infer_instance

theorem art356_max_months (m : Nat) (a b : Bool) (h : Valid356Duration m a b) : m ≤ 36 := h.1

theorem within_first_year_needs_nothing : Valid356Duration 12 false false := by decide
theorem second_year_needs_emergency_and_ec :
    ¬ Valid356Duration 18 false false ∧ ¬ Valid356Duration 18 true false ∧
      Valid356Duration 18 true true := by decide
theorem never_beyond_three_years (a b : Bool) : ¬ Valid356Duration 37 a b := by
  unfold Valid356Duration; omega

/-- Art. 357(2): laws made by Parliament/the President for the State during President's rule
continue after the Proclamation ceases until altered or repealed by a competent authority. -/
def President'sRuleLawContinues (alteredOrRepealed : Bool) : Bool := !alteredOrRepealed

/-- The key structural contrast with Art. 352: President's rule is capped (36 months) whereas a
national emergency is not. -/
theorem art356_bounded_art352_not :
    (∀ m a b, Valid356Duration m a b → m ≤ 36) ∧ (∀ bound, ∃ k, bound < monthsInForce352 1 k) :=
  ⟨fun _ _ _ h => h.1, art352_unbounded⟩

/-! ## Art. 360: financial emergency -/

/-- Art. 360(2)(c): ceases after two months unless approved by both Houses (ordinary majority).
The Article sets no outer limit on its duration. -/
def Lapses360 (monthsSinceIssue : Nat) (approved : Bool) : Bool :=
  decide (2 ≤ monthsSinceIssue) && !approved

/-- Art. 360(4)(b): during a financial emergency the President may direct salary reductions for
persons serving the Union, including Judges of the Supreme Court and the High Courts. -/
inductive ServingUnion | civilServant | supremeCourtJudge | highCourtJudge
  deriving DecidableEq, Repr

def SalaryReductionDirectable (_ : ServingUnion) : Bool := true

theorem judges_included : SalaryReductionDirectable .supremeCourtJudge = true ∧
    SalaryReductionDirectable .highCourtJudge = true := ⟨rfl, rfl⟩

/-- Initial approval windows differ: one month (Art. 352(4)), two months (Arts. 356(3), 360). -/
def approvalWindowMonths : Nat → Nat
  | 352 => 1
  | 356 => 2
  | 360 => 2
  | _ => 0

theorem national_emergency_has_shortest_window :
    approvalWindowMonths 352 < approvalWindowMonths 356 ∧
      approvalWindowMonths 356 = approvalWindowMonths 360 := by decide

end IndianConstitutionPartXVIII
