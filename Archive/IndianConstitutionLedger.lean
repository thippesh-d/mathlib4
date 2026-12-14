/-
Copyright (c) 2026 The Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Archive.IndianConstitutionIndex

/-!
# Constitution of India: the amendment ledger

The printed Constitution (text as on 10 September 2026) carries footnotes such as
"Ins. by the Constitution (Eighty-sixth Amendment) Act, 2002, s. 2".  This file records, for each
such footnote, which amendment it cites, the year of the Act, the article whose text carries the
footnote marker, and what kind of change the footnote reports.

How the data was obtained: footnote numbers on each page of the PDF were matched with the marker
in the page body, and the marker was assigned to the article heading it follows.  The ledger is
therefore a record of *footnoted touches*, not a complete amendment history: footnotes that
cover a whole Part or a Schedule, and amendments cited only there, are not attributed to
articles.  The theorems below prove structural facts about the recorded data and say exactly which
of the 106 amendments are not recoverable this way.  No Mathlib import.
-/

@[expose] public section

namespace IndianConstitutionLedger

open IndianConstitutionIndex

/-- What a footnote reports. -/
inductive Kind
  | ins | subs | omit | other
  deriving DecidableEq, Repr

/-- One footnoted touch: amendment number, year of the Act, article, and kind of change. -/
structure Citation where
  amendment : Nat
  year : Nat
  num : Nat
  suffix : String
  kind : Kind
  deriving Repr

/-- All footnoted touches, ordered by amendment number and then by article. -/
def citations : List Citation := [
  ⟨1, 1951, 174, "", .subs⟩,
  ⟨1, 1951, 176, "", .other⟩,
  ⟨1, 1951, 176, "", .subs⟩,
  ⟨1, 1951, 18, "", .other⟩,
  ⟨1, 1951, 31, "A", .ins⟩,
  ⟨1, 1951, 31, "B", .ins⟩,
  ⟨1, 1951, 341, "", .subs⟩,
  ⟨1, 1951, 342, "", .subs⟩,
  ⟨1, 1951, 372, "", .subs⟩,
  ⟨1, 1951, 376, "", .ins⟩,
  ⟨1, 1951, 85, "", .subs⟩,
  ⟨1, 1951, 87, "", .other⟩,
  ⟨1, 1951, 87, "", .subs⟩,
  ⟨3, 1954, 33, "", .subs⟩,
  ⟨4, 1955, 14, "", .other⟩,
  ⟨4, 1955, 305, "", .subs⟩,
  ⟨4, 1955, 31, "A", .ins⟩,
  ⟨4, 1955, 31, "A", .subs⟩,
  ⟨6, 1956, 269, "", .ins⟩,
  ⟨6, 1956, 286, "", .omit⟩,
  ⟨6, 1956, 286, "", .subs⟩,
  ⟨6, 1956, 54, "", .subs⟩,
  ⟨6, 1956, 91, "", .ins⟩,
  ⟨7, 1956, 1, "", .omit⟩,
  ⟨7, 1956, 1, "", .other⟩,
  ⟨7, 1956, 101, "", .other⟩,
  ⟨7, 1956, 101, "", .subs⟩,
  ⟨7, 1956, 11, "", .subs⟩,
  ⟨7, 1956, 112, "", .subs⟩,
  ⟨7, 1956, 12, "", .subs⟩,
  ⟨7, 1956, 131, "", .subs⟩,
  ⟨7, 1956, 143, "", .omit⟩,
  ⟨7, 1956, 143, "", .subs⟩,
  ⟨7, 1956, 151, "", .omit⟩,
  ⟨7, 1956, 152, "", .subs⟩,
  ⟨7, 1956, 153, "", .ins⟩,
  ⟨7, 1956, 158, "", .ins⟩,
  ⟨7, 1956, 168, "", .ins⟩,
  ⟨7, 1956, 168, "", .subs⟩,
  ⟨7, 1956, 170, "", .subs⟩,
  ⟨7, 1956, 171, "", .subs⟩,
  ⟨7, 1956, 2, "", .ins⟩,
  ⟨7, 1956, 2, "", .omit⟩,
  ⟨7, 1956, 2, "", .other⟩,
  ⟨7, 1956, 214, "", .omit⟩,
  ⟨7, 1956, 217, "", .other⟩,
  ⟨7, 1956, 217, "", .subs⟩,
  ⟨7, 1956, 219, "", .omit⟩,
  ⟨7, 1956, 220, "", .subs⟩,
  ⟨7, 1956, 222, "", .omit⟩,
  ⟨7, 1956, 224, "", .subs⟩,
  ⟨7, 1956, 229, "", .other⟩,
  ⟨7, 1956, 230, "", .subs⟩,
  ⟨7, 1956, 237, "", .subs⟩,
  ⟨7, 1956, 239, "", .subs⟩,
  ⟨7, 1956, 24, "", .subs⟩,
  ⟨7, 1956, 240, "", .subs⟩,
  ⟨7, 1956, 241, "", .subs⟩,
  ⟨7, 1956, 242, "", .other⟩,
  ⟨7, 1956, 244, "", .other⟩,
  ⟨7, 1956, 246, "", .other⟩,
  ⟨7, 1956, 246, "", .subs⟩,
  ⟨7, 1956, 254, "", .other⟩,
  ⟨7, 1956, 258, "A", .ins⟩,
  ⟨7, 1956, 267, "", .omit⟩,
  ⟨7, 1956, 268, "", .subs⟩,
  ⟨7, 1956, 283, "", .omit⟩,
  ⟨7, 1956, 290, "A", .ins⟩,
  ⟨7, 1956, 298, "", .subs⟩,
  ⟨7, 1956, 299, "", .omit⟩,
  ⟨7, 1956, 3, "", .omit⟩,
  ⟨7, 1956, 3, "", .subs⟩,
  ⟨7, 1956, 304, "", .ins⟩,
  ⟨7, 1956, 308, "", .subs⟩,
  ⟨7, 1956, 309, "", .omit⟩,
  ⟨7, 1956, 310, "", .other⟩,
  ⟨7, 1956, 315, "", .omit⟩,
  ⟨7, 1956, 316, "", .omit⟩,
  ⟨7, 1956, 317, "", .omit⟩,
  ⟨7, 1956, 32, "", .omit⟩,
  ⟨7, 1956, 32, "", .other⟩,
  ⟨7, 1956, 320, "", .omit⟩,
  ⟨7, 1956, 323, "", .omit⟩,
  ⟨7, 1956, 324, "", .omit⟩,
  ⟨7, 1956, 330, "", .ins⟩,
  ⟨7, 1956, 332, "", .other⟩,
  ⟨7, 1956, 333, "", .omit⟩,
  ⟨7, 1956, 337, "", .other⟩,
  ⟨7, 1956, 339, "", .other⟩,
  ⟨7, 1956, 339, "", .subs⟩,
  ⟨7, 1956, 341, "", .ins⟩,
  ⟨7, 1956, 348, "", .omit⟩,
  ⟨7, 1956, 35, "", .omit⟩,
  ⟨7, 1956, 350, "A", .ins⟩,
  ⟨7, 1956, 356, "", .omit⟩,
  ⟨7, 1956, 361, "", .omit⟩,
  ⟨7, 1956, 366, "", .omit⟩,
  ⟨7, 1956, 366, "", .subs⟩,
  ⟨7, 1956, 367, "", .omit⟩,
  ⟨7, 1956, 367, "", .other⟩,
  ⟨7, 1956, 368, "", .other⟩,
  ⟨7, 1956, 372, "A", .ins⟩,
  ⟨7, 1956, 378, "A", .ins⟩,
  ⟨7, 1956, 395, "", .subs⟩,
  ⟨7, 1956, 4, "", .omit⟩,
  ⟨7, 1956, 4, "", .other⟩,
  ⟨7, 1956, 4, "", .subs⟩,
  ⟨7, 1956, 40, "", .subs⟩,
  ⟨7, 1956, 42, "", .subs⟩,
  ⟨7, 1956, 49, "", .subs⟩,
  ⟨7, 1956, 58, "", .omit⟩,
  ⟨7, 1956, 66, "", .omit⟩,
  ⟨7, 1956, 67, "", .subs⟩,
  ⟨7, 1956, 73, "", .other⟩,
  ⟨7, 1956, 79, "", .subs⟩,
  ⟨7, 1956, 8, "", .other⟩,
  ⟨7, 1956, 8, "", .subs⟩,
  ⟨7, 1956, 80, "", .ins⟩,
  ⟨7, 1956, 80, "", .other⟩,
  ⟨7, 1956, 80, "", .subs⟩,
  ⟨7, 1956, 81, "", .subs⟩,
  ⟨7, 1956, 9, "", .other⟩,
  ⟨7, 1956, 9, "", .subs⟩,
  ⟨9, 1960, 6, "", .ins⟩,
  ⟨10, 1961, 240, "", .subs⟩,
  ⟨10, 1961, 8, "", .ins⟩,
  ⟨11, 1961, 66, "", .subs⟩,
  ⟨13, 1962, 368, "", .subs⟩,
  ⟨13, 1962, 371, "A", .ins⟩,
  ⟨14, 1962, 240, "", .ins⟩,
  ⟨15, 1963, 124, "", .ins⟩,
  ⟨15, 1963, 128, "", .ins⟩,
  ⟨15, 1963, 217, "", .ins⟩,
  ⟨15, 1963, 217, "", .subs⟩,
  ⟨15, 1963, 222, "", .ins⟩,
  ⟨15, 1963, 311, "", .subs⟩,
  ⟨15, 1963, 316, "", .ins⟩,
  ⟨15, 1963, 78, "", .ins⟩,
  ⟨16, 1963, 11, "", .ins⟩,
  ⟨16, 1963, 11, "", .subs⟩,
  ⟨16, 1963, 173, "", .subs⟩,
  ⟨16, 1963, 84, "", .subs⟩,
  ⟨17, 1964, 21, "", .other⟩,
  ⟨17, 1964, 31, "A", .ins⟩,
  ⟨17, 1964, 31, "A", .subs⟩,
  ⟨19, 1966, 324, "", .other⟩,
  ⟨20, 1966, 233, "A", .ins⟩,
  ⟨22, 1969, 244, "A", .ins⟩,
  ⟨22, 1969, 275, "", .ins⟩,
  ⟨22, 1969, 371, "A", .ins⟩,
  ⟨23, 1969, 333, "", .subs⟩,
  ⟨24, 1971, 368, "", .ins⟩,
  ⟨24, 1971, 368, "", .other⟩,
  ⟨24, 1971, 368, "", .subs⟩,
  ⟨25, 1971, 31, "C", .ins⟩,
  ⟨26, 1971, 363, "A", .ins⟩,
  ⟨26, 1971, 366, "", .subs⟩,
  ⟨27, 1971, 239, "B", .ins⟩,
  ⟨27, 1971, 240, "", .ins⟩,
  ⟨27, 1971, 240, "", .subs⟩,
  ⟨27, 1971, 371, "C", .ins⟩,
  ⟨28, 1972, 312, "A", .ins⟩,
  ⟨29, 1972, 65, "", .ins⟩,
  ⟨30, 1972, 133, "", .subs⟩,
  ⟨31, 1973, 330, "", .ins⟩,
  ⟨31, 1973, 81, "", .ins⟩,
  ⟨31, 1973, 81, "", .subs⟩,
  ⟨32, 1973, 371, "", .omit⟩,
  ⟨32, 1973, 371, "", .subs⟩,
  ⟨32, 1973, 371, "D", .ins⟩,
  ⟨32, 1973, 371, "D", .subs⟩,
  ⟨32, 1973, 63, "", .subs⟩,
  ⟨33, 1974, 101, "", .ins⟩,
  ⟨33, 1974, 101, "", .subs⟩,
  ⟨33, 1974, 190, "", .ins⟩,
  ⟨33, 1974, 190, "", .subs⟩,
  ⟨34, 1974, 67, "", .ins⟩,
  ⟨35, 1974, 80, "", .subs⟩,
  ⟨35, 1974, 81, "", .subs⟩,
  ⟨36, 1975, 371, "F", .ins⟩,
  ⟨36, 1975, 6, "", .ins⟩,
  ⟨36, 1975, 80, "", .other⟩,
  ⟨36, 1975, 81, "", .other⟩,
  ⟨38, 1975, 352, "", .ins⟩,
  ⟨38, 1975, 352, "", .subs⟩,
  ⟨38, 1975, 356, "", .ins⟩,
  ⟨38, 1975, 359, "", .ins⟩,
  ⟨38, 1975, 360, "", .ins⟩,
  ⟨39, 1975, 329, "", .subs⟩,
  ⟨40, 1976, 297, "", .subs⟩,
  ⟨41, 1976, 316, "", .subs⟩,
  ⟨42, 1976, 1, "", .subs⟩,
  ⟨42, 1976, 10, "", .omit⟩,
  ⟨42, 1976, 100, "", .omit⟩,
  ⟨42, 1976, 102, "", .subs⟩,
  ⟨42, 1976, 103, "", .subs⟩,
  ⟨42, 1976, 105, "", .subs⟩,
  ⟨42, 1976, 11, "", .ins⟩,
  ⟨42, 1976, 131, "A", .ins⟩,
  ⟨42, 1976, 139, "A", .ins⟩,
  ⟨42, 1976, 144, "A", .ins⟩,
  ⟨42, 1976, 145, "", .ins⟩,
  ⟨42, 1976, 145, "", .subs⟩,
  ⟨42, 1976, 150, "", .subs⟩,
  ⟨42, 1976, 170, "", .ins⟩,
  ⟨42, 1976, 170, "", .subs⟩,
  ⟨42, 1976, 172, "", .subs⟩,
  ⟨42, 1976, 189, "", .omit⟩,
  ⟨42, 1976, 191, "", .subs⟩,
  ⟨42, 1976, 192, "", .subs⟩,
  ⟨42, 1976, 194, "", .subs⟩,
  ⟨42, 1976, 2, "", .omit⟩,
  ⟨42, 1976, 2, "", .subs⟩,
  ⟨42, 1976, 217, "", .ins⟩,
  ⟨42, 1976, 217, "", .subs⟩,
  ⟨42, 1976, 225, "", .omit⟩,
  ⟨42, 1976, 226, "", .subs⟩,
  ⟨42, 1976, 226, "A", .ins⟩,
  ⟨42, 1976, 227, "", .subs⟩,
  ⟨42, 1976, 228, "", .subs⟩,
  ⟨42, 1976, 228, "A", .ins⟩,
  ⟨42, 1976, 25, "", .subs⟩,
  ⟨42, 1976, 257, "A", .ins⟩,
  ⟨42, 1976, 28, "", .omit⟩,
  ⟨42, 1976, 2, "A", .ins⟩,
  ⟨42, 1976, 31, "", .ins⟩,
  ⟨42, 1976, 311, "", .omit⟩,
  ⟨42, 1976, 311, "", .subs⟩,
  ⟨42, 1976, 312, "", .ins⟩,
  ⟨42, 1976, 312, "", .subs⟩,
  ⟨42, 1976, 31, "C", .subs⟩,
  ⟨42, 1976, 323, "", .ins⟩,
  ⟨42, 1976, 33, "", .ins⟩,
  ⟨42, 1976, 330, "", .ins⟩,
  ⟨42, 1976, 352, "", .ins⟩,
  ⟨42, 1976, 353, "", .ins⟩,
  ⟨42, 1976, 356, "", .subs⟩,
  ⟨42, 1976, 357, "", .subs⟩,
  ⟨42, 1976, 358, "", .ins⟩,
  ⟨42, 1976, 359, "", .ins⟩,
  ⟨42, 1976, 366, "", .ins⟩,
  ⟨42, 1976, 368, "", .ins⟩,
  ⟨42, 1976, 371, "F", .subs⟩,
  ⟨42, 1976, 39, "", .subs⟩,
  ⟨42, 1976, 39, "A", .ins⟩,
  ⟨42, 1976, 43, "A", .ins⟩,
  ⟨42, 1976, 48, "A", .ins⟩,
  ⟨42, 1976, 51, "", .ins⟩,
  ⟨42, 1976, 55, "", .subs⟩,
  ⟨42, 1976, 74, "", .subs⟩,
  ⟨42, 1976, 81, "", .ins⟩,
  ⟨42, 1976, 82, "", .ins⟩,
  ⟨42, 1976, 83, "", .subs⟩,
  ⟨43, 1977, 145, "", .omit⟩,
  ⟨43, 1977, 145, "", .subs⟩,
  ⟨43, 1977, 226, "", .other⟩,
  ⟨43, 1977, 228, "", .other⟩,
  ⟨44, 1978, 105, "", .subs⟩,
  ⟨44, 1978, 132, "", .omit⟩,
  ⟨44, 1978, 132, "", .subs⟩,
  ⟨44, 1978, 133, "", .subs⟩,
  ⟨44, 1978, 134, "", .subs⟩,
  ⟨44, 1978, 134, "A", .ins⟩,
  ⟨44, 1978, 139, "A", .subs⟩,
  ⟨44, 1978, 150, "", .subs⟩,
  ⟨44, 1978, 194, "", .subs⟩,
  ⟨44, 1978, 217, "", .ins⟩,
  ⟨44, 1978, 217, "", .other⟩,
  ⟨44, 1978, 226, "", .other⟩,
  ⟨44, 1978, 226, "", .subs⟩,
  ⟨44, 1978, 30, "", .ins⟩,
  ⟨44, 1978, 300, "", .ins⟩,
  ⟨44, 1978, 31, "A", .subs⟩,
  ⟨44, 1978, 31, "C", .subs⟩,
  ⟨44, 1978, 329, "", .other⟩,
  ⟨44, 1978, 352, "", .ins⟩,
  ⟨44, 1978, 352, "", .subs⟩,
  ⟨44, 1978, 358, "", .ins⟩,
  ⟨44, 1978, 358, "", .subs⟩,
  ⟨44, 1978, 359, "", .ins⟩,
  ⟨44, 1978, 359, "", .subs⟩,
  ⟨44, 1978, 360, "", .subs⟩,
  ⟨44, 1978, 361, "A", .ins⟩,
  ⟨44, 1978, 38, "", .ins⟩,
  ⟨44, 1978, 38, "", .other⟩,
  ⟨44, 1978, 74, "", .ins⟩,
  ⟨44, 1978, 86, "", .omit⟩,
  ⟨46, 1982, 269, "", .subs⟩,
  ⟨46, 1982, 366, "", .ins⟩,
  ⟨46, 1982, 91, "", .ins⟩,
  ⟨47, 1984, 189, "", .ins⟩,
  ⟨49, 1984, 12, "", .ins⟩,
  ⟨49, 1984, 17, "", .ins⟩,
  ⟨49, 1984, 17, "", .omit⟩,
  ⟨49, 1984, 20, "", .ins⟩,
  ⟨49, 1984, 20, "", .subs⟩,
  ⟨49, 1984, 244, "", .subs⟩,
  ⟨49, 1984, 3, "", .ins⟩,
  ⟨49, 1984, 7, "", .subs⟩,
  ⟨50, 1984, 33, "", .subs⟩,
  ⟨51, 1984, 330, "", .subs⟩,
  ⟨51, 1984, 332, "", .subs⟩,
  ⟨52, 1985, 101, "", .subs⟩,
  ⟨52, 1985, 102, "", .ins⟩,
  ⟨52, 1985, 102, "", .subs⟩,
  ⟨52, 1985, 190, "", .subs⟩,
  ⟨52, 1985, 191, "", .ins⟩,
  ⟨52, 1985, 191, "", .subs⟩,
  ⟨52, 1985, 284, "", .other⟩,
  ⟨53, 1986, 371, "G", .ins⟩,
  ⟨54, 1986, 125, "", .subs⟩,
  ⟨54, 1986, 221, "", .subs⟩,
  ⟨54, 1986, 9, "", .subs⟩,
  ⟨55, 1986, 371, "H", .ins⟩,
  ⟨56, 1987, 371, "H", .ins⟩,
  ⟨57, 1987, 332, "", .ins⟩,
  ⟨58, 1987, 392, "", .ins⟩,
  ⟨58, 1987, 394, "A", .ins⟩,
  ⟨60, 1988, 276, "", .subs⟩,
  ⟨61, 1988, 326, "", .subs⟩,
  ⟨63, 1989, 356, "", .omit⟩,
  ⟨64, 1990, 356, "", .ins⟩,
  ⟨65, 1990, 338, "", .other⟩,
  ⟨65, 1990, 338, "", .subs⟩,
  ⟨66, 1990, 203, "", .ins⟩,
  ⟨67, 1990, 356, "", .subs⟩,
  ⟨69, 1991, 239, "AA", .ins⟩,
  ⟨70, 1992, 239, "AA", .ins⟩,
  ⟨70, 1992, 239, "AA", .subs⟩,
  ⟨70, 1992, 54, "", .ins⟩,
  ⟨72, 1992, 332, "", .ins⟩,
  ⟨73, 1992, 280, "", .ins⟩,
  ⟨73, 1992, 8, "", .other⟩,
  ⟨74, 1992, 243, "O", .ins⟩,
  ⟨74, 1992, 280, "", .ins⟩,
  ⟨74, 1992, 280, "", .subs⟩,
  ⟨74, 1992, 29, "", .other⟩,
  ⟨75, 1993, 323, "B", .ins⟩,
  ⟨75, 1993, 323, "B", .subs⟩,
  ⟨76, 1994, 257, "A", .ins⟩,
  ⟨78, 1995, 258, "", .ins⟩,
  ⟨80, 2000, 269, "", .subs⟩,
  ⟨80, 2000, 270, "", .subs⟩,
  ⟨82, 2000, 335, "", .ins⟩,
  ⟨83, 2000, 243, "M", .ins⟩,
  ⟨84, 2001, 170, "", .subs⟩,
  ⟨84, 2001, 330, "", .subs⟩,
  ⟨84, 2001, 332, "", .subs⟩,
  ⟨84, 2001, 55, "", .subs⟩,
  ⟨84, 2001, 81, "", .subs⟩,
  ⟨84, 2001, 82, "", .subs⟩,
  ⟨86, 2002, 21, "A", .ins⟩,
  ⟨86, 2002, 45, "", .subs⟩,
  ⟨86, 2002, 51, "A", .ins⟩,
  ⟨87, 2003, 170, "", .subs⟩,
  ⟨87, 2003, 330, "", .subs⟩,
  ⟨87, 2003, 81, "", .subs⟩,
  ⟨87, 2003, 82, "", .subs⟩,
  ⟨88, 2003, 270, "", .ins⟩,
  ⟨88, 2003, 270, "", .subs⟩,
  ⟨88, 2003, 91, "", .ins⟩,
  ⟨89, 2003, 338, "", .omit⟩,
  ⟨89, 2003, 338, "", .subs⟩,
  ⟨90, 2003, 332, "", .ins⟩,
  ⟨91, 2003, 1, "", .omit⟩,
  ⟨91, 2003, 164, "", .ins⟩,
  ⟨91, 2003, 2, "", .subs⟩,
  ⟨91, 2003, 361, "B", .ins⟩,
  ⟨91, 2003, 75, "", .ins⟩,
  ⟨92, 2003, 10, "", .other⟩,
  ⟨92, 2003, 18, "", .ins⟩,
  ⟨92, 2003, 18, "", .other⟩,
  ⟨92, 2003, 3, "", .ins⟩,
  ⟨92, 2003, 4, "", .other⟩,
  ⟨94, 2006, 164, "", .subs⟩,
  ⟨96, 2011, 10, "", .subs⟩,
  ⟨97, 2011, 243, "ZG", .ins⟩,
  ⟨97, 2011, 43, "B", .ins⟩,
  ⟨98, 2012, 371, "J", .ins⟩,
  ⟨99, 2014, 124, "", .omit⟩,
  ⟨99, 2014, 124, "", .subs⟩,
  ⟨99, 2014, 124, "A", .ins⟩,
  ⟨99, 2014, 127, "", .subs⟩,
  ⟨99, 2014, 128, "", .subs⟩,
  ⟨99, 2014, 217, "", .subs⟩,
  ⟨99, 2014, 222, "", .subs⟩,
  ⟨99, 2014, 224, "", .subs⟩,
  ⟨99, 2014, 224, "A", .ins⟩,
  ⟨99, 2014, 224, "A", .subs⟩,
  ⟨100, 2015, 2, "", .ins⟩,
  ⟨100, 2015, 6, "", .ins⟩,
  ⟨101, 2016, 246, "A", .ins⟩,
  ⟨101, 2016, 248, "", .subs⟩,
  ⟨101, 2016, 249, "", .ins⟩,
  ⟨101, 2016, 250, "", .ins⟩,
  ⟨101, 2016, 268, "", .other⟩,
  ⟨101, 2016, 269, "", .ins⟩,
  ⟨101, 2016, 269, "A", .ins⟩,
  ⟨101, 2016, 271, "", .ins⟩,
  ⟨101, 2016, 279, "A", .ins⟩,
  ⟨101, 2016, 286, "", .omit⟩,
  ⟨101, 2016, 286, "", .subs⟩,
  ⟨101, 2016, 366, "", .ins⟩,
  ⟨101, 2016, 368, "", .subs⟩,
  ⟨101, 2016, 52, "", .omit⟩,
  ⟨101, 2016, 55, "", .omit⟩,
  ⟨101, 2016, 62, "", .subs⟩,
  ⟨101, 2016, 8, "", .ins⟩,
  ⟨101, 2016, 8, "", .omit⟩,
  ⟨101, 2016, 84, "", .subs⟩,
  ⟨101, 2016, 92, "", .omit⟩,
  ⟨102, 2018, 338, "", .other⟩,
  ⟨102, 2018, 338, "B", .ins⟩,
  ⟨102, 2018, 342, "A", .ins⟩,
  ⟨102, 2018, 366, "", .ins⟩,
  ⟨104, 2019, 334, "", .subs⟩,
  ⟨105, 2021, 338, "B", .ins⟩,
  ⟨105, 2021, 342, "A", .ins⟩,
  ⟨105, 2021, 342, "A", .subs⟩,
  ⟨106, 2023, 239, "AA", .ins⟩,
  ⟨106, 2023, 330, "A", .ins⟩,
  ⟨106, 2023, 334, "A", .ins⟩
]

/-- Whole Parts inserted (or re-inserted) by one amendment, as stated in the footnote to the Part
heading: Part IX by the 73rd Amendment (1992), Part IXA by the 74th (1992), Part IXB by the 97th
(2011). -/
def partInsertions : List (Part × Nat × Nat) :=
  [(.PIX, 73, 1992), (.PIXA, 74, 1992), (.PIXB, 97, 2011)]

/-- Does the Index have an entry with this number and suffix? -/
def exists_ (num : Nat) (suffix : String) : Bool :=
  entries.any fun e => e.num == num && e.suffix == suffix

/-- The year printed for amendment `k`, if the ledger records one. -/
def yearOf (k : Nat) : Option Nat :=
  (citations.find? fun c => c.amendment == k).map (·.year)

/-- The amendments (1 to 106) that no recorded footnote cites. -/
def uncited : List Nat :=
  (List.range 107).filter fun k => 0 < k && !(citations.any fun c => c.amendment == k)

/-- Lettered articles (such as `21A`) that carry no recorded footnote. -/
def letteredWithoutFootnote : List (Nat × String) :=
  (entries.filter fun e => e.suffix != "").filterMap fun e =>
    if citations.any (fun c => c.num == e.num && c.suffix == e.suffix) then none
    else some (e.num, e.suffix)

/-- Every cited article exists in the Index. -/
theorem citations_refer_to_real_articles :
    citations.all (fun c => exists_ c.num c.suffix) = true := by decide +kernel

/-- Within the ledger, one amendment has one year. -/
theorem one_year_per_amendment :
    citations.all (fun c => yearOf c.amendment == some c.year) = true := by decide +kernel

/-- The ledger is sorted by amendment number. -/
theorem ledger_sorted_by_amendment :
    (citations.zip citations.tail).all (fun p => p.1.amendment ≤ p.2.amendment) = true := by
  decide +kernel

/-- Amendments are enacted in order, so their years never decrease. -/
theorem years_monotone :
    (citations.zip citations.tail).all (fun p => p.1.year ≤ p.2.year) = true := by
  decide +kernel

/-- The earliest and the latest cited amendments. -/
theorem first_and_last_amendment :
    yearOf 1 = some 1951 ∧ (citations.getLast?.map (·.amendment)) = some 106 := by
  decide +kernel

/-- The number of recorded footnoted touches. -/
theorem citations_length : citations.length = 422 := by decide +kernel

/-- Amendments that cannot be recovered from article footnotes. -/
theorem uncited_amendments :
    uncited = [2, 5, 8, 12, 18, 21, 37, 45, 48, 59, 62, 68, 71, 77, 79, 81, 85, 93, 95, 103] := by
  decide +kernel

/-- The 73rd, 74th and 97th Amendments each insert a whole Part, and the Part exists. -/
theorem part_insertions_are_parts :
    partInsertions.all (fun p => entries.any fun e => e.part == p.1) = true := by decide +kernel

end IndianConstitutionLedger
