import AllChargeCovariance.StatementField
import LQGMetric.Papers.DFGPS.L3_20Concat

/-!
# The end of a chain (passage to the endpoints in the proof of Theorem A)

`D` is an `LSCMetric` (separating, values in `[0, ∞]`, lower semicontinuous for the ambient topology), `U` is closed, `v n → x` in the ambient topology and
`D(v n, v (n+1); U) ≤ s n`. Then `D(v m, x; U) ≤ ∑_{n ≥ m} s n`.

* `chain_end`: values in `[0, ∞]`. No summability is needed (if the sum is infinite there is nothing to prove), and `v n ∈ U` is not needed (it follows from finite steps).
* `chain_end_from`: the same if the steps are bounded for `n ≥ m` only (`U` may then depend on `m`).
* `chain_end_ofReal`: real summable bounds.
* `chain_end_of_subset`: the step `n` is measured in its own set `W n ⊆ U`.
* `two_chains`, `two_chains_ofReal`: two chains, to `x` and to `y`, and a link between their first points.

The versions for `NonposCharge.intDist` and closed boxes are in `A13Box.lean`.

Proof: lower semicontinuity gives `D(v n, x) ≤ ∑_{k ≥ n} s k → 0`, so `v n → x` for `D`; then `LQGMetric.DFGPS.L320.internalEDist_le_tsum_of_chain`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric LQGMetric.MetricGeometry
open scoped ENNReal

namespace SubcriticalLimit.A13

section General
variable {α : Type*} [TopologicalSpace α]

local notation "iD" => AllChargeCovariance.intDist

omit [TopologicalSpace α] in
/-- Points at finite internal distance lie in the set. -/
theorem mem_of_lt_top {D : ExtMetric α} {U : Set α} {x y : α} (h : iD D U x y < ∞) : x ∈ U ∧ y ∈ U := by
  obtain ⟨p, -⟩ := iInf_lt_iff.1 h
  have h0 := p.2 0
  have h1 := p.2 1
  rw [p.1.source] at h0
  rw [p.1.target] at h1
  obtain ⟨a, ha, hax⟩ := h0
  obtain ⟨b, hb, hby⟩ := h1
  exact ⟨(show a = x from hax) ▸ ha, (show b = y from hby) ▸ hb⟩

/-- Along a chain with finite total length the ambient limit is also the limit for `D`. -/
theorem tendsto_pt (D : LSCMetric α) {v : ℕ → α} {x : α} (hv : Tendsto v atTop (𝓝 x)) {s : ℕ → ℝ≥0∞} (hs : ∑' n, s n ≠ ∞)
    (hstep : ∀ n, D (v n, v (n + 1)) ≤ s n) : Tendsto (fun n => D.toExtMetric.pt (v n)) atTop (𝓝 (D.toExtMetric.pt x)) := by
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.tendsto_sum_nat_add s hs) (fun _ => zero_le) fun n => ?_
  change D (v n, x) ≤ ∑' k, s (k + n)
  have hcl : IsClosed {p : α × α | D p ≤ ∑' k, s (k + n)} := D.lowerSemicontinuous.isClosed_preimage _
  refine hcl.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hv) (eventually_atTop.2 ⟨n, fun m hm => ?_⟩)
  have h1 : edist (D.toExtMetric.pt (v n)) (D.toExtMetric.pt (v m)) ≤ ∑ i ∈ Finset.Ico n m, s i :=
    edist_le_Ico_sum_of_edist_le (f := fun k => D.toExtMetric.pt (v k)) hm fun _ _ => hstep _
  refine (show D (v n, v m) ≤ _ from h1).trans ?_
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [add_comm n]
  exact ENNReal.sum_le_tsum _

/-- **`A13Chain`, first point.** -/
theorem chain_end_zero (D : LSCMetric α) {U : Set α} (hU : IsClosed U) {v : ℕ → α} {x : α} (hv : Tendsto v atTop (𝓝 x)) {s : ℕ → ℝ≥0∞}
    (hstep : ∀ n, iD D.toExtMetric U (v n) (v (n + 1)) ≤ s n) : iD D.toExtMetric U (v 0) x ≤ ∑' n, s n := by
  by_cases hs : ∑' n, s n = ∞
  · rw [hs]; exact le_top
  have hvU : ∀ n, v n ∈ U := fun n => (mem_of_lt_top ((hstep n).trans_lt (ENNReal.ne_top_of_tsum_ne_top hs n).lt_top)).1
  have hxU : x ∈ U := hU.mem_of_tendsto hv (Eventually.of_forall hvU)
  exact LQGMetric.DFGPS.L320.internalEDist_le_tsum_of_chain (mem_image_of_mem _ hxU)
    (tendsto_pt D hv hs fun n => (edist_le_internalEDist _ _ _).trans (hstep n)) hs hstep

/-- **`A13Chain`** with the steps bounded from `m` on only. -/
theorem chain_end_from (D : LSCMetric α) {U : Set α} (hU : IsClosed U) {v : ℕ → α} {x : α} (hv : Tendsto v atTop (𝓝 x)) {s : ℕ → ℝ≥0∞} {m : ℕ}
    (hstep : ∀ n, m ≤ n → iD D.toExtMetric U (v n) (v (n + 1)) ≤ s n) : iD D.toExtMetric U (v m) x ≤ ∑' n, s (n + m) := by
  have h := chain_end_zero D hU (v := fun n => v (n + m)) (s := fun n => s (n + m)) ((tendsto_add_atTop_iff_nat m).2 hv) fun n => by
    have := hstep (n + m) (Nat.le_add_left _ _)
    rwa [add_right_comm] at this
  simpa only [zero_add] using h

/-- **`A13Chain`. The end of a chain.** -/
theorem chain_end (D : LSCMetric α) {U : Set α} (hU : IsClosed U) {v : ℕ → α} {x : α} (hv : Tendsto v atTop (𝓝 x)) {s : ℕ → ℝ≥0∞}
    (hstep : ∀ n, iD D.toExtMetric U (v n) (v (n + 1)) ≤ s n) (m : ℕ) : iD D.toExtMetric U (v m) x ≤ ∑' n, s (n + m) :=
  chain_end_from D hU hv fun n _ => hstep n

/-- **`A13Chain`** where the step `n` is measured in a set `W n ⊆ U`. -/
theorem chain_end_of_subset (D : LSCMetric α) {U : Set α} (hU : IsClosed U) {v : ℕ → α} {x : α} (hv : Tendsto v atTop (𝓝 x)) {s : ℕ → ℝ≥0∞} {m : ℕ}
    {W : ℕ → Set α} (hW : ∀ n, m ≤ n → W n ⊆ U) (hstep : ∀ n, m ≤ n → iD D.toExtMetric (W n) (v n) (v (n + 1)) ≤ s n) :
    iD D.toExtMetric U (v m) x ≤ ∑' n, s (n + m) :=
  chain_end_from D hU hv fun n hn => (internalEDist_anti (image_mono (hW n hn)) _ _).trans (hstep n hn)

/-- **`A13Chain`** with real bounds. -/
theorem chain_end_ofReal (D : LSCMetric α) {U : Set α} (hU : IsClosed U) {v : ℕ → α} {x : α} (hv : Tendsto v atTop (𝓝 x)) {s : ℕ → ℝ} {m : ℕ}
    (h0 : ∀ n, m ≤ n → 0 ≤ s n) (hs : Summable s) (hstep : ∀ n, m ≤ n → iD D.toExtMetric U (v n) (v (n + 1)) ≤ ENNReal.ofReal (s n)) :
    iD D.toExtMetric U (v m) x ≤ ENNReal.ofReal (∑' n, s (n + m)) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => h0 _ (Nat.le_add_left _ _)) ((summable_nat_add_iff m).2 hs)]
  exact chain_end_from D hU hv hstep

/-- **Two chains and a link** (the use in `StA15`). -/
theorem two_chains (D : LSCMetric α) {U : Set α} (hU : IsClosed U) {v w : ℕ → α} {x y : α} (hv : Tendsto v atTop (𝓝 x)) (hw : Tendsto w atTop (𝓝 y))
    {s t : ℕ → ℝ≥0∞} {b : ℝ≥0∞} {m : ℕ} (hsv : ∀ n, m ≤ n → iD D.toExtMetric U (v n) (v (n + 1)) ≤ s n)
    (htw : ∀ n, m ≤ n → iD D.toExtMetric U (w n) (w (n + 1)) ≤ t n) (hb : iD D.toExtMetric U (v m) (w m) ≤ b) :
    iD D.toExtMetric U x y ≤ ∑' n, s (n + m) + b + ∑' n, t (n + m) := by
  have h1 : iD D.toExtMetric U x (v m) ≤ ∑' n, s (n + m) := (internalEDist_comm _ _ _).trans_le (chain_end_from D hU hv hsv)
  have h2 := chain_end_from D hU hw htw
  exact (internalEDist_triangle _ _ (D.toExtMetric.pt (w m)) _).trans
    (add_le_add ((internalEDist_triangle _ _ (D.toExtMetric.pt (v m)) _).trans (add_le_add h1 hb)) h2)

/-- **Two chains and a link**, real bounds. -/
theorem two_chains_ofReal (D : LSCMetric α) {U : Set α} (hU : IsClosed U) {v w : ℕ → α} {x y : α} (hv : Tendsto v atTop (𝓝 x))
    (hw : Tendsto w atTop (𝓝 y)) {s t : ℕ → ℝ} {b : ℝ} {m : ℕ} (hs0 : ∀ n, m ≤ n → 0 ≤ s n) (ht0 : ∀ n, m ≤ n → 0 ≤ t n) (hb0 : 0 ≤ b)
    (hs : Summable s) (ht : Summable t) (hsv : ∀ n, m ≤ n → iD D.toExtMetric U (v n) (v (n + 1)) ≤ ENNReal.ofReal (s n))
    (htw : ∀ n, m ≤ n → iD D.toExtMetric U (w n) (w (n + 1)) ≤ ENNReal.ofReal (t n)) (hb : iD D.toExtMetric U (v m) (w m) ≤ ENNReal.ofReal b) :
    iD D.toExtMetric U x y ≤ ENNReal.ofReal (∑' n, s (n + m) + b + ∑' n, t (n + m)) := by
  have hS : 0 ≤ ∑' n, s (n + m) := tsum_nonneg fun n => hs0 _ (Nat.le_add_left _ _)
  have hT : 0 ≤ ∑' n, t (n + m) := tsum_nonneg fun n => ht0 _ (Nat.le_add_left _ _)
  rw [ENNReal.ofReal_add (add_nonneg hS hb0) hT, ENNReal.ofReal_add hS hb0,
    ENNReal.ofReal_tsum_of_nonneg (fun n => hs0 _ (Nat.le_add_left _ _)) ((summable_nat_add_iff m).2 hs),
    ENNReal.ofReal_tsum_of_nonneg (fun n => ht0 _ (Nat.le_add_left _ _)) ((summable_nat_add_iff m).2 ht)]
  exact two_chains D hU hv hw hsv htw hb

end General


end SubcriticalLimit.A13
