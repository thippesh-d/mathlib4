/-
Copyright (c) 2026 The Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

/-!
Semantic model of Part VIII (The Union Territories, Arts. 239–242), Part IX (The Panchayats,
Arts. 243–243O), Part IXA (The Municipalities, Arts. 243P–243ZG), Part IXB (The Co-operative
Societies, Arts. 243ZH–243ZT) and Part X (The Scheduled and Tribal Areas, Arts. 244–244A) of the
Constitution of India (text as on 10 September 2026).

Reservation and size rules are stated as exact numeric constraints on seat counts (with
"one-third" written as `3 * x ≥ y`).  No Mathlib import.
-/

@[expose] public section

namespace IndianConstitutionPartsVIII_IX_X

/-! ## Part VIII: the Union territories -/

/-- Art. 239(2): the Governor of a State appointed administrator of an adjoining Union territory
acts independently of his Council of Ministers. -/
def AdministratorActsOnAdvice (isGovernorOfAdjoiningState : Bool) : Bool :=
  !isGovernorOfAdjoiningState

theorem governor_administrator_is_independent : AdministratorActsOnAdvice true = false := rfl

/-- Art. 239A(2) (and Art. 4(2), 169(3)): a law creating a local Legislature or Council of
Ministers for a Union territory is not an amendment under Art. 368, even if it has the effect
of amending the Constitution. -/
def Art239ALawNeedsArt368 : Bool := false

/-! ## Common helper: one-third rule -/

/-- "Not less than one-third of `total`" — `3 * x ≥ total`. -/
def AtLeastOneThird (x total : Nat) : Prop := total ≤ 3 * x

instance (x t : Nat) : Decidable (AtLeastOneThird x t) := by unfold AtLeastOneThird; infer_instance

/-! ## Part IX: Panchayats -/

/-- Art. 243B(2): intermediate-level Panchayats are optional in a State whose population does not
exceed twenty lakhs (2,000,000). -/
def IntermediateTierRequired (populationInLakhs : Nat) : Prop := 20 < populationInLakhs

instance (p : Nat) : Decidable (IntermediateTierRequired p) := by
  unfold IntermediateTierRequired; infer_instance

theorem twenty_lakh_boundary : ¬ IntermediateTierRequired 20 ∧ IntermediateTierRequired 21 := by
  decide

/-- Art. 243E(1): every Panchayat continues for five years from its first meeting. (Art. 243C(2):
all seats are filled by direct election; 243C(5)(b): intermediate and
district Chairpersons are elected by and from the elected members.) -/
def Art243E_TermYears : Nat := 5

/-- Art. 243D(1)–(3): the seat reservation counts.  Given `total` seats filled by direct election,
`sc` and `st` reserved for Scheduled Castes and Tribes, `scWomen` and `stWomen` of those reserved
for
women, and `women` reserved for women overall (including SC/ST women), the Constitution requires
 * not less than one-third of the SC seats to be for SC women (cl. (2)),
 * not less than one-third of the ST seats to be for ST women (cl. (2)),
 * not less than one-third of all seats to be for women, *including* the SC/ST women (cl. (3)). -/
structure SeatPlan where
  total : Nat
  sc : Nat
  st : Nat
  scWomen : Nat
  stWomen : Nat
  women : Nat

def SeatPlan.Valid (p : SeatPlan) : Prop :=
  AtLeastOneThird p.scWomen p.sc ∧ AtLeastOneThird p.stWomen p.st ∧
    AtLeastOneThird p.women p.total ∧ p.scWomen + p.stWomen ≤ p.women ∧ p.sc + p.st ≤ p.total

instance (p : SeatPlan) : Decidable p.Valid := by unfold SeatPlan.Valid; infer_instance

/-- Example: 30 seats, 6 SC (2 for women), 3 ST (1 for women), 10 for women overall. -/
theorem seat_plan_example : (SeatPlan.mk 30 6 3 2 1 10).Valid := by decide

/-- Too few women seats overall violates Art. 243D(3). -/
theorem too_few_women_seats : ¬ (SeatPlan.mk 30 6 3 2 1 9).Valid := by decide

/-- The women quota in cl. (3) *includes* SC/ST women: a plan whose women seats merely add the
SC/ST women to one-third of the remaining seats is not required; the minimum is one-third of the
total.  Hence `women ≥ ⌈total/3⌉`. -/
theorem women_at_least_ceil_third (p : SeatPlan) (h : p.Valid) : p.total ≤ 3 * p.women := h.2.2.1

/-- Art. 243D(4): at least one-third of the Chairperson offices at each level are reserved for
women (Proviso 2), with rotation. -/
def ChairpersonWomenOK (womenOffices totalOffices : Nat) : Prop :=
    AtLeastOneThird womenOffices totalOffices

/-- Art. 243E(1),(3),(4): five-year term; an election must be completed before expiry or within
six months of dissolution; a successor body serves only the remainder of the term. -/
def PanchayatElectionOnTime (monthsSinceDissolution : Nat) (remainderMonths : Nat) : Prop :=
  monthsSinceDissolution ≤ 6 ∨ remainderMonths < 6

theorem election_within_six_months : PanchayatElectionOnTime 6 12 ∧
    ¬ PanchayatElectionOnTime 7 12 := by
  unfold PanchayatElectionOnTime; decide

theorem short_remainder_needs_no_election : PanchayatElectionOnTime 20 5 := by
  unfold PanchayatElectionOnTime; decide

/-- Art. 243E(4): a replacement Panchayat continues only for the remainder of the five-year term. -/
def replacementTermMonths (monthsAlreadyElapsed : Nat) : Nat := 60 - monthsAlreadyElapsed

theorem replacement_term_example : replacementTermMonths 24 = 36 := by decide

/-- Art. 243F(1)(a) proviso: a person aged at least twenty-one cannot be disqualified from
Panchayat membership merely for being under twenty-five. -/
def DisqualifiedByAge243F (age : Nat) : Bool := decide (age < 21)

theorem twenty_one_boundary : DisqualifiedByAge243F 21 = false ∧ DisqualifiedByAge243F 20 = true :=
    by
  decide

/-- Art. 243I: Finance Commissions are constituted at the expiration of every fifth year. -/
def FinanceCommissionDue (yearsSinceLast : Nat) : Prop := 5 ≤ yearsSinceLast

/-- Art. 243K: State Election Commissioner is removable only as a High Court Judge is. -/
def Art243K_RemovalLikeHighCourtJudge : Bool := true

/-! ## Part IXA: Municipalities -/

/-- Art. 243Q: three kinds of Municipality. -/
inductive MunicipalityKind | nagarPanchayat | municipalCouncil | municipalCorporation
  deriving DecidableEq, Repr

def municipalityKinds : List MunicipalityKind :=
  [.nagarPanchayat, .municipalCouncil, .municipalCorporation]

theorem three_kinds : municipalityKinds.length = 3 := by decide

/-- Art. 243S(1): Wards Committees are constituted in Municipalities with population of three lakhs
or more. -/
def WardsCommitteeRequired (populationLakhs : Nat) : Prop := 3 ≤ populationLakhs

instance (p : Nat) : Decidable (WardsCommitteeRequired p) := by
  unfold WardsCommitteeRequired; infer_instance

theorem three_lakh_boundary : WardsCommitteeRequired 3 ∧ ¬ WardsCommitteeRequired 2 := by decide

/-- Art. 243U(1) proviso: a Municipality must be given a reasonable opportunity of being heard
before dissolution. -/
def MayDissolveMunicipality (heard : Bool) : Bool := heard

theorem no_dissolution_without_hearing : MayDissolveMunicipality false = false := rfl

/-- Art. 243R(2)(a) proviso: nominated experts (para (i)) have no right to vote. -/
def ExpertMayVote : Bool := false

/-- Art. 243ZD: at least four-fifths of a District Planning Committee are elected by and from the
elected members of the district Panchayat and the Municipalities. -/
def DPCComposition (elected total : Nat) : Prop := 5 * elected ≥ 4 * total

instance (e t : Nat) : Decidable (DPCComposition e t) := by unfold DPCComposition; infer_instance

theorem dpc_four_fifths : DPCComposition 4 5 ∧ ¬ DPCComposition 3 5 := by decide

/-! ## Part IXB: Co-operative societies -/

/-- Art. 243ZJ(1): at most twenty-one directors (functional directors excluded), plus at most two
co-opted members (Art. 243ZJ(3)) who may not vote in elections or be office bearers. -/
def BoardSizeOK (elected coopted : Nat) : Prop := elected ≤ 21 ∧ coopted ≤ 2

instance (e c : Nat) : Decidable (BoardSizeOK e c) := by unfold BoardSizeOK; infer_instance

theorem board_size_bounds : BoardSizeOK 21 2 ∧ ¬ BoardSizeOK 22 0 ∧ ¬ BoardSizeOK 21 3 := by decide

/-- Art. 243ZJ(2): five-year term from the date of election. -/
def CoopTermYears : Nat := 5

/-- Art. 243ZJ(2) proviso: a casual vacancy may be filled by nomination only if the remaining term
is less than half the original term. -/
def MayFillCasualVacancyByNomination (remainingYears : Nat) : Prop := 2 * remainingYears < 5

instance (r : Nat) : Decidable (MayFillCasualVacancyByNomination r) := by
  unfold MayFillCasualVacancyByNomination; infer_instance

theorem casual_vacancy_boundary :
    MayFillCasualVacancyByNomination 2 ∧ ¬ MayFillCasualVacancyByNomination 3 := by decide

/-- Art. 243ZL(1): a board may not be superseded or suspended for more than six months (one year
for a non-multi-State banking society), and not at all where there is no Government shareholding,
loan, assistance or guarantee. -/
def MaxSuspensionMonths (isNonMultiStateBank : Bool) : Nat := if isNonMultiStateBank then 12 else 6

def SupersessionOK (months : Nat) (isNonMultiStateBank governmentStake : Bool) : Prop :=
  governmentStake = true ∧ months ≤ MaxSuspensionMonths isNonMultiStateBank

theorem six_month_cap : SupersessionOK 6 false true ∧ ¬ SupersessionOK 7 false true := by
  unfold SupersessionOK MaxSuspensionMonths; decide

theorem bank_gets_one_year : SupersessionOK 12 true true := by
  unfold SupersessionOK MaxSuspensionMonths; decide

theorem no_stake_no_supersession (m : Nat) (b : Bool) : ¬ SupersessionOK m b false := by
  unfold SupersessionOK; intro h; cases h.1

/-- Art. 243ZN: the annual general body meeting is to be convened within six months of the close
of the financial year. -/
def AGMOnTime (monthsAfterFYEnd : Nat) : Prop := monthsAfterFYEnd ≤ 6

/-- Art. 243ZJ(1) proviso 2: reservation of one seat for SC/ST and two for women. -/
def CoopReservedSeats : Nat × Nat := (1, 2)

theorem coop_reservation : CoopReservedSeats = (1, 2) := rfl

/-! ## Part X: Scheduled and Tribal Areas (Art. 244) -/

/-- Art. 244: the Fifth Schedule applies to Scheduled Areas and Scheduled Tribes in any State other
than Assam, Meghalaya, Tripura and Mizoram; the Sixth Schedule to the tribal areas of those four. -/
inductive StateRef | assam | meghalaya | tripura | mizoram | otherState
  deriving DecidableEq, Repr

inductive Schedule | fifth | sixth
  deriving DecidableEq, Repr

def tribalRegime : StateRef → Schedule
  | .assam | .meghalaya | .tripura | .mizoram => .sixth
  | .otherState => .fifth

theorem northeast_states_use_sixth_schedule (s : StateRef) (h : s ≠ .otherState) :
    tribalRegime s = .sixth := by cases s <;> simp_all [tribalRegime]

theorem each_state_has_exactly_one_regime (s : StateRef) :
    (tribalRegime s = .fifth) ≠ (tribalRegime s = .sixth) := by
  cases s <;> simp [tribalRegime]

end IndianConstitutionPartsVIII_IX_X
