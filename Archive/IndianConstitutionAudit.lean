/-
Copyright (c) 2026 The Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Archive.IndianConstitutionIndex

/-!
# Constitution of India: an audit of the printed text

Facts about the PDF (text as on 10 September 2026) that were found by checking it, as opposed to
facts about what the Constitution means.  There are two kinds.

* Structural facts about the table of articles, proved from the Index: the Parts partition the
  articles, the omitted articles are as listed, and so on.
* Printing slips, recorded as data: a place where the printed words differ from the words the
  amendment history says should be there.  A Lean proof cannot check a PDF, so each slip is a
  quotation with its article; what Lean checks is that the article exists and is in force.

The slips listed are those found while checking this one PDF; the list is not exhaustive.
No Mathlib import.
-/

@[expose] public section

namespace IndianConstitutionAudit

open IndianConstitutionIndex

/-- A place where the printed text looks wrong. -/
structure Slip where
  num : Nat
  suffix : String
  clause : String
  printed : String
  expected : String
  deriving Repr

/-- Slips found in the PDF. -/
def slips : List Slip := [
  ⟨335, "", "proviso", "reservation in matters or promotion",
    "reservation in matters of promotion"⟩,
  ⟨108, "", "(1)", "unless the Bill has elapsed by reason of a dissolution",
    "unless the Bill has lapsed by reason of a dissolution"⟩
]

/-- Every slip is in an article that exists and is in force. -/
theorem slips_are_in_force :
    slips.all (fun s => entries.any fun e => e.num == s.num && e.suffix == s.suffix && !e.omitted)
      = true := by decide +kernel

/-- The Parts partition the articles: the sizes of the Parts add up to the number of entries. -/
theorem parts_partition_entries :
    (Part.all.map countIn).sum = entries.length := by decide +kernel

/-- The articles marked omitted in the Index. -/
def omittedList : List (Nat × String) :=
  (entries.filter (·.omitted)).map fun e => (e.num, e.suffix)

/-- There are 35 omitted articles in all. -/
theorem omittedList_length : omittedList.length = 35 := by decide +kernel

/-- Thirteen of them (Arts. 379–391) are the transitional provisions of Part XXI. -/
theorem omitted_in_partXXI :
    (entries.filter fun e => e.omitted && e.part == .PXXI).length = 13 := by decide +kernel

/-- There are 108 lettered articles (such as 21A), each inserted after 1949. -/
theorem lettered_articles_count :
    (entries.filter fun e => e.suffix != "").length = 108 := by decide +kernel

/-- The 108 lettered articles plus the 395 plain numbers make up the 503 entries. -/
theorem plain_plus_lettered :
    (entries.filter fun e => e.suffix == "").length = 395 := by decide +kernel

end IndianConstitutionAudit
