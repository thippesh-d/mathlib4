/-
Copyright (c) 2026 The Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Archive.IndianConstitutionIndex

/-!
# Constitution of India: a small language for writing a Bill

A `Bill` is a list of `Edit`s to articles or Schedules, introduced either as a constitutional
amendment (Art. 368) or as an ordinary law that the Constitution itself allows to change certain
provisions "not an amendment for the purposes of Art. 368" (Arts. 4(2), 169(3), 239A(2), the Fifth
Schedule para. 7, the Sixth Schedule para. 21).

* `Bill.route` says which legislative procedure the Bill needs, using the proviso to Art. 368(2):
  amendments touching Arts. 54, 55, 73, 162, 241, 279A, Chapter IV of Part V (Arts. 124–147),
  Chapter V of Part VI (Arts. 214–231), Chapter I of Part XI (Arts. 245–255), the Seventh
  Schedule, the representation of States in Parliament (modelled as Arts. 80, 81 and the Fourth
  Schedule) or Art. 368 itself also need ratification by one half of the State Legislatures.
* `Bill.apply` runs a Bill on the table of articles of `IndianConstitutionIndex`, so that the
  effect of a Bill on the list of articles can be checked.

Not modelled: the wording of the edits, the Lists of the Seventh Schedule entry by entry, and the
historical practice of ratification; the routing follows the text of the proviso only.
No Mathlib import.
-/

@[expose] public section

namespace IndianConstitutionBill

open IndianConstitutionIndex

/-- What a Bill changes: an article `(number, suffix)` or one of the twelve Schedules. -/
inductive Target
  | article (num : Nat) (suffix : String)
  | schedule (k : Nat)
  deriving DecidableEq, Repr

/-- What the Bill does there. -/
inductive Op
  | insert (title : String) (part : Part)
  | omit
  | substitute
  deriving Repr

/-- One edit. -/
structure Edit where
  target : Target
  op : Op
  deriving Repr

/-- How the Bill is introduced. -/
inductive Mode
  | amendment368
  | ordinaryLaw
  deriving DecidableEq, Repr

/-- A Bill. -/
structure Bill where
  mode : Mode
  edits : List Edit
  deriving Repr

/-- The procedure a Bill needs. -/
inductive Route
  | simpleMajority
  | specialMajority
  | specialMajorityWithStates
  | notAllowed
  deriving DecidableEq, Repr

/-! ## Entrenchment (the proviso to Art. 368(2)) -/

/-- Does the proviso to Art. 368(2) cover this target? -/
def Entrenched : Target → Bool
  | .article n s =>
      n == 54 || n == 55 || n == 73 || n == 162 || n == 241 || (n == 279 && s == "A")
        || (124 ≤ n && n ≤ 147) || (214 ≤ n && n ≤ 231) || (245 ≤ n && n ≤ 255)
        || n == 80 || n == 81 || n == 368
  | .schedule k => k == 4 || k == 7

/-- Targets that an ordinary law may change without being an amendment under Art. 368: the First
and Fourth Schedules (Art. 4(2)), the Fifth Schedule (para. 7) and the Sixth Schedule (para. 21). -/
def OrdinaryLawMayChange : Target → Bool
  | .schedule k => k == 1 || k == 4 || k == 5 || k == 6
  | .article _ _ => false

/-- The procedure for a Bill. -/
def Bill.route (b : Bill) : Route :=
  match b.mode with
  | .ordinaryLaw =>
      if b.edits.all (fun e => OrdinaryLawMayChange e.target) then .simpleMajority
      else .notAllowed
  | .amendment368 =>
      if b.edits.any (fun e => Entrenched e.target) then .specialMajorityWithStates
      else .specialMajority

/-! ## Running a Bill on the table of articles -/

/-- Does the entry carry this article id? -/
def isId (e : Entry) (n : Nat) (s : String) : Bool := e.num == n && e.suffix == s

/-- Entry `(n, s)` comes before `(m, t)` in the order used by the Index. -/
def before (n : Nat) (s : String) (m : Nat) (t : String) : Bool :=
  n < m || (n == m && decide (s.toList < t.toList))

/-- Insert an entry in its sorted position. -/
def insertSorted (x : Entry) : List Entry → List Entry
  | [] => [x]
  | y :: ys => if before x.num x.suffix y.num y.suffix then x :: y :: ys else y :: insertSorted x ys

/-- Is the edit permitted on this table?  An article can be inserted only if it is new; it can be
omitted or substituted only if it exists and is not already omitted.  Schedule edits always pass
here (the Schedules are not part of the table). -/
def Edit.valid (es : List Entry) (e : Edit) : Bool :=
  match e.target, e.op with
  | .article n s, .insert _ _ => !(es.any fun x => isId x n s)
  | .article n s, _ => es.any fun x => isId x n s && !x.omitted
  | .schedule _, _ => true

/-- The effect of one edit on the table (assuming it is valid). -/
def Edit.apply (es : List Entry) (e : Edit) : List Entry :=
  match e.target, e.op with
  | .article n s, .insert t p => insertSorted ⟨n, s, t, p, false⟩ es
  | .article n s, .omit => es.map fun x => if isId x n s then { x with omitted := true } else x
  | _, _ => es

/-- Run the edits one after another, failing at the first invalid one. -/
def applyAll : List Entry → List Edit → Option (List Entry)
  | es, [] => some es
  | es, e :: rest => if e.valid es then applyAll (e.apply es) rest else none

/-- The table of articles after the Bill, if every edit is valid. -/
def Bill.apply (b : Bill) : Option (List Entry) := applyAll entries b.edits

/-! ## Facts about entrenchment -/

/-- Fundamental rights (Part III) are not entrenched: amending them needs no State ratification. -/
theorem part_III_not_entrenched :
    (entries.filter fun e => e.part == .PIII).all
      (fun e => !Entrenched (.article e.num e.suffix)) = true := by decide +kernel

/-- Every entrenched article of the Index lies in one of Parts V, VI, VIII, XI, XII or XX. -/
theorem entrenched_articles_are_in_few_parts :
    (entries.filter fun e => Entrenched (.article e.num e.suffix)).all
      (fun e => e.part == .PV || e.part == .PVI || e.part == .PVIII || e.part == .PXI
        || e.part == .PXII || e.part == .PXX) = true := by decide +kernel

/-- How many articles of the Index are entrenched. -/
theorem entrenched_count :
    (entries.filter fun e => Entrenched (.article e.num e.suffix)).length = 73 := by
  decide +kernel

/-- Part XX has one article, Art. 368, and it is entrenched. -/
theorem art_368_entrenched : Entrenched (.article 368 "") = true := by decide

/-- The Directive Principles (Part IV) are not entrenched either. -/
theorem part_IV_not_entrenched :
    (entries.filter fun e => e.part == .PIV).all
      (fun e => !Entrenched (.article e.num e.suffix)) = true := by decide +kernel

/-! ## Example Bills -/

/-- Changing the voting age (Art. 326): special majority, no ratification. -/
def votingAgeBill : Bill := ⟨.amendment368, [⟨.article 326 "", .substitute⟩]⟩

theorem votingAgeBill_route : votingAgeBill.route = .specialMajority := by decide

/-- Changing the GST Council (Art. 279A): needs ratification by the States. -/
def gstBill : Bill := ⟨.amendment368, [⟨.article 279 "A", .substitute⟩]⟩

theorem gstBill_route : gstBill.route = .specialMajorityWithStates := by decide

/-- A Bill that touches Art. 368 itself needs ratification. -/
def amendTheAmendingPower : Bill := ⟨.amendment368, [⟨.article 368 "", .substitute⟩]⟩

theorem amendTheAmendingPower_route :
    amendTheAmendingPower.route = .specialMajorityWithStates := by decide

/-- Adding a State: an ordinary law amends the First and Fourth Schedules. -/
def newStateBill : Bill :=
  ⟨.ordinaryLaw, [⟨.schedule 1, .substitute⟩, ⟨.schedule 4, .substitute⟩]⟩

theorem newStateBill_route : newStateBill.route = .simpleMajority := by decide

/-- An ordinary law cannot touch a fundamental right, e.g. Art. 21. -/
def ordinaryLawOnArt21 : Bill := ⟨.ordinaryLaw, [⟨.article 21 "", .substitute⟩]⟩

theorem ordinaryLawOnArt21_route : ordinaryLawOnArt21.route = .notAllowed := by decide

/-- A mixed Bill: one entrenched edit makes the whole Bill need ratification. -/
theorem one_entrenched_edit_taints_the_bill :
    (⟨.amendment368, [⟨.article 326 "", .substitute⟩, ⟨.article 124 "", .omit⟩]⟩ : Bill).route
      = .specialMajorityWithStates := by decide

/-! ## Running a Bill -/

/-- A Bill that inserts a new Art. 21B in Part III and omits Art. 49. -/
def sampleBill : Bill :=
  ⟨.amendment368,
    [⟨.article 21 "B", .insert "Right to clean air" .PIII⟩, ⟨.article 49 "", .omit⟩]⟩

/-- The sample Bill is valid and adds exactly one entry. -/
theorem sampleBill_adds_one :
    (sampleBill.apply.map (·.length)) = some 504 := by decide +kernel

/-- After the sample Bill the table is still strictly sorted. -/
theorem sampleBill_keeps_order :
    (sampleBill.apply.map strictlySorted) = some true := by decide +kernel

/-- After the sample Bill, Art. 49 is marked omitted and two more entries are omitted than now. -/
theorem sampleBill_omits_49 :
    (sampleBill.apply.map fun es => (es.filter (·.omitted)).length) = some 36 := by
  decide +kernel

/-- Omitting the same article twice is invalid: the second edit fails. -/
theorem double_omission_invalid :
    (Bill.apply ⟨.amendment368, [⟨.article 49 "", .omit⟩, ⟨.article 49 "", .omit⟩]⟩) = none := by
  decide +kernel

/-- Inserting an article that already exists (Art. 21A) is invalid. -/
theorem reinserting_21A_invalid :
    (Bill.apply ⟨.amendment368, [⟨.article 21 "A", .insert "Right to education" .PIII⟩]⟩)
      = none := by decide +kernel

/-- A Bill cannot substitute an article that was omitted (Art. 31). -/
theorem substituting_omitted_invalid :
    (Bill.apply ⟨.amendment368, [⟨.article 31 "", .substitute⟩]⟩) = none := by decide +kernel

end IndianConstitutionBill
