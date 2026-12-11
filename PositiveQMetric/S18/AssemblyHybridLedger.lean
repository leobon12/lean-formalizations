import PositiveQMetric.S18.AssemblyHybridGlue

/-!
# The ledger's hybrid cost from S17's hybrid obligation, through a glued hybrid code

* `glued_mem_localHybridDomain`: the glued code (`hybAssembledCM`, original = a label's visit
  code, inserted curves confined to the other working regions) lies in S17's hybrid domain
  `localHybridDomain` when the original is locally admissible and the code has finite `E`-length;
* `hhybrid_of_glued`: S17's strict restoration of the glued assembled path gives the ledger's
  `hhybrid` bound (`hhybrid_of_hybridCode` with the glued incidences, `E`-curve, membership and
  weight conditions from the pieces);
* `hhybrid_of_hybridObligation`: the same with the restoration taken from S17's hybrid
  obligation (`localHybridObligation`, general budget) on its domain — the conclusion of the
  working event's hybrid clause.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

open S17

variable {X : Type*} [MetricSpace X] {n : ℕ}

/-- **The glued code is in S17's hybrid domain.** -/
theorem glued_mem_localHybridDomain {S : Type*} [MeasurableSpace S] (D E : S → LSCMetric X)
    (w : X → ℝ) (B W Bt : Set X) (A : ℝ) (other : Fin n → Set X) (s : S)
    (O : C(unitInterval, X)) (st sp : Fin (n + 1) → ℝ) (Ins : Fin n → C(unitInterval, X))
    (h1 : ∀ i, 0 ≤ st i ∧ st i ≤ sp i ∧ sp i ≤ 1) (h2 : st 0 = 0) (h3 : sp (Fin.last n) = 1)
    (h4 : ∀ i : Fin n, sp i.castSucc ≤ st i.succ)
    (h5 : ∀ i : Fin n, Ins i 0 = IccExtend zero_le_one O (sp i.castSucc) ∧
      Ins i 1 = IccExtend zero_le_one O (st i.succ))
    (hconf : ∀ i, MapsTo (Ins i) univ (other i))
    (hadm : (s, O) ∈ localAdmissibleCodes D E w B W A)
    (hfin : (E s).toExtMetric.len (IccExtend zero_le_one (hybAssembledCM O st sp Ins h5)) 0 1 < ∞) :
    (s, ((hybAssembledCM O st sp Ins h5, O, st, sp, Ins) : FiniteHybridCode X n)) ∈
      localHybridDomain D E w B W Bt A other :=
  ⟨hybridIncidences_glued O st sp Ins h1 h2 h3 h4 h5, hconf, hadm,
    s18_localRectifiableIn_of_len _ Bt _ hfin⟩

/-- **The ledger's `hhybrid` bound from a strict restoration of the glued assembled path.** -/
theorem hhybrid_of_glued {α : Type*} (D E : ExtMetric X) (K : Set X) (wT f : X → ℝ)
    (P : ℝ → X) {L Cl c₁ : ℝ} (hCl : 0 ≤ Cl) (hc₁ : 0 ≤ c₁)
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal Cl * D (x, y))
    (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L)) {ra rb : ℝ} (hra : 0 ≤ ra) (hrab : ra ≤ rb)
    (hrb : rb ≤ L) (O : C(unitInterval, X))
    (hOcode : ∀ σ : unitInterval, O σ = P (ra + (σ : ℝ) * (rb - ra)))
    (st sp : Fin (n + 1) → ℝ) (Ins : Fin n → C(unitInterval, X))
    (h1 : ∀ i, 0 ≤ st i ∧ st i ≤ sp i ∧ sp i ≤ 1) (h2 : st 0 = 0) (h3 : sp (Fin.last n) = 1)
    (h4 : ∀ i : Fin n, sp i.castSucc ≤ st i.succ)
    (h5 : ∀ i : Fin n, Ins i 0 = IccExtend zero_le_one O (sp i.castSucc) ∧
      Ins i 1 = IccExtend zero_le_one O (st i.succ))
    (hins : ∀ i : Fin n, E.len (IccExtend zero_le_one (Ins i)) 0 1 ≤
      ENNReal.ofReal (c₁ * (rb - ra) * (st i.succ - sp i.castSucc)))
    (hOE : ContinuousOn (E.pt ∘ IccExtend zero_le_one O) (Icc 0 1))
    (hIE : ∀ i, ContinuousOn (E.pt ∘ IccExtend zero_le_one (Ins i)) (Icc 0 1))
    (hOK : ∀ u, O u ∈ K) (hIK : ∀ i u, Ins i u ∈ K)
    (hOw : ∀ u, f (O u) ≤ 0 → wT (O u) ≤ 1) (hIw : ∀ i u, f (Ins i u) ≤ 0 → wT (Ins i u) ≤ 1)
    (buffers : ℕ → Set X) {Arest q S : ℝ} (hbudget : 0 ≤ 2 * Arest * q * S)
    (hcostT : ∀ k x y, x ∈ K → y ∈ K →
      E.weightedDistOn wT K (x, y) ≤ S17.restorationEndpointCost E (buffers k) x y)
    (hrest : S17.StrictRestoration E f buffers (ENNReal.ofReal (2 * Arest * q * S))
      (hybAssembledCM O st sp Ins h5))
    (Sw : Finset α) (sa sb : α → ℝ)
    (hsw : ∑ j ∈ Sw, (sb j - sa j) = (rb - ra) * ∑ i : Fin n, (st i.succ - sp i.castSucc)) :
    E.weightedDistOn wT K (P ra, P rb) ≤
      ENNReal.ofReal (Cl * ((rb - ra) - ∑ j ∈ Sw, (sb j - sa j)) +
        c₁ * ∑ j ∈ Sw, (sb j - sa j) + 2 * Arest * q * S) :=
  hhybrid_of_hybridCode D E K wT f P hCl hc₁ hcomp hunit hra hrab hrb
    ((hybAssembledCM O st sp Ins h5, O, st, sp, Ins) : FiniteHybridCode X n)
    (hybridIncidences_glued O st sp Ins h1 h2 h3 h4 h5) hOcode hins
    (hybAssembled_isCurve E O st sp Ins h1 h5 hOE hIE)
    (hybAssembled_mem O st sp Ins h5 K hOK hIK)
    (fun σ => hybAssembled_mem O st sp Ins h5 {x | f x ≤ 0 → wT x ≤ 1} hOw hIw σ)
    buffers hbudget hcostT hrest Sw sa sb hsw

/-- **The ledger's `hhybrid` bound from S17's hybrid obligation** (working event's hybrid
clause, general budget `2 A_rest q S`) applied to the glued code in its domain. -/
theorem hhybrid_of_hybridObligation {S α : Type*} [MeasurableSpace S] (Dm Em : S → LSCMetric X)
    (s : S) (w : X → ℝ) (B W Bt U : Set X) (A b c1 : ℝ) (other : Fin n → Set X)
    (K : Set X) (wT f : X → ℝ) (P : ℝ → X) {L Cl c₁ : ℝ} (hCl : 0 ≤ Cl) (hc₁ : 0 ≤ c₁)
    (hcomp : ∀ x y, (Em s).toExtMetric (x, y) ≤ ENNReal.ofReal Cl * (Dm s).toExtMetric (x, y))
    (hunit : HasUnitSpeedOn ((Dm s).toExtMetric.pt ∘ P) (Icc 0 L)) {ra rb : ℝ} (hra : 0 ≤ ra)
    (hrab : ra ≤ rb) (hrb : rb ≤ L) (O : C(unitInterval, X))
    (hOcode : ∀ σ : unitInterval, O σ = P (ra + (σ : ℝ) * (rb - ra)))
    (st sp : Fin (n + 1) → ℝ) (Ins : Fin n → C(unitInterval, X))
    (h1 : ∀ i, 0 ≤ st i ∧ st i ≤ sp i ∧ sp i ≤ 1) (h2 : st 0 = 0) (h3 : sp (Fin.last n) = 1)
    (h4 : ∀ i : Fin n, sp i.castSucc ≤ st i.succ)
    (h5 : ∀ i : Fin n, Ins i 0 = IccExtend zero_le_one O (sp i.castSucc) ∧
      Ins i 1 = IccExtend zero_le_one O (st i.succ))
    (hins : ∀ i : Fin n, (Em s).toExtMetric.len (IccExtend zero_le_one (Ins i)) 0 1 ≤
      ENNReal.ofReal (c₁ * (rb - ra) * (st i.succ - sp i.castSucc)))
    (hOE : ContinuousOn ((Em s).toExtMetric.pt ∘ IccExtend zero_le_one O) (Icc 0 1))
    (hIE : ∀ i, ContinuousOn ((Em s).toExtMetric.pt ∘ IccExtend zero_le_one (Ins i)) (Icc 0 1))
    (hOK : ∀ u, O u ∈ K) (hIK : ∀ i u, Ins i u ∈ K)
    (hOw : ∀ u, f (O u) ≤ 0 → wT (O u) ≤ 1) (hIw : ∀ i u, f (Ins i u) ≤ 0 → wT (Ins i u) ≤ 1)
    (buffers : ℕ → Set X) {Arest q S' : ℝ} (hbudget : 0 ≤ 2 * Arest * q * S')
    (hcostT : ∀ k x y, x ∈ K → y ∈ K → (Em s).toExtMetric.weightedDistOn wT K (x, y) ≤
      S17.restorationEndpointCost (Em s).toExtMetric (buffers k) x y)
    (hconf : ∀ i, MapsTo (Ins i) univ (other i))
    (hadm : (s, O) ∈ localAdmissibleCodes Dm Em w B W A)
    (hfin : (Em s).toExtMetric.len (IccExtend zero_le_one (hybAssembledCM O st sp Ins h5)) 0 1 < ∞)
    (rI : ℝ≥0∞)
    (hobl : ∀ c : FiniteHybridCode X n, (s, c) ∈ localHybridDomain Dm Em w B W Bt A other →
      (s, c) ∈ localHybridObligation Dm Em w U b c1 f buffers rI
        (ENNReal.ofReal (2 * Arest * q * S')))
    (Sw : Finset α) (sa sb : α → ℝ)
    (hsw : ∑ j ∈ Sw, (sb j - sa j) = (rb - ra) * ∑ i : Fin n, (st i.succ - sp i.castSucc)) :
    (Em s).toExtMetric.weightedDistOn wT K (P ra, P rb) ≤
      ENNReal.ofReal (Cl * ((rb - ra) - ∑ j ∈ Sw, (sb j - sa j)) +
        c₁ * ∑ j ∈ Sw, (sb j - sa j) + 2 * Arest * q * S') := by
  have hdom := glued_mem_localHybridDomain Dm Em w B W Bt A other s O st sp Ins h1 h2 h3 h4 h5
    hconf hadm hfin
  have hrest := (hobl _ hdom).2
  exact hhybrid_of_glued (Dm s).toExtMetric (Em s).toExtMetric K wT f P hCl hc₁ hcomp hunit hra
    hrab hrb O hOcode st sp Ins h1 h2 h3 h4 h5 hins hOE hIE hOK hIK hOw hIw buffers hbudget
    hcostT hrest Sw sa sb hsw

end PositiveQMetric

#print axioms PositiveQMetric.glued_mem_localHybridDomain
#print axioms PositiveQMetric.hhybrid_of_glued
#print axioms PositiveQMetric.hhybrid_of_hybridObligation
