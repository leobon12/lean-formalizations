import ChargeContinuity.B4Main
import ChargeContinuity.B4Range
import NonposCharge.Proofs.S10SysG

/-!
# `StB4` for labelings by the noise: the form for `StB5`

`O k`: the open sites, `Q k`: the sites whose edge to the next level is good, both almost surely functions of the noise of scales `< 2^{-k}` near the site (`IsNoiseEvent`).

* `eligible a O Q k`: open, with a good edge to the next level, and the child and all its `∗`-neighbours are open (these contain the two-step paths to the children of the neighbours).
* **`routes_noise`**: `StB4` for these labelings. The threshold `p` depends on `d`, `ℓ`, `a`, the kernel radius `c` and the radius `C₀` of the tests only.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory HigherDimLFPP.Perc StrongConfluence StrongConfluence.Noi PositiveQMetric
open NonposCharge (Setup)
open scoped ENNReal

namespace ChargeContinuity.B4

variable {d : ℕ}

/-- the noise of scales `< 2^{-k}` near the ball of radius `C 2^{-k}` around the site `z` of level `k` -/
def near (ℓ c C : ℝ) (k : ℕ) (z : Zd d) : Set (ℝ × Space d) := region c (Metric.closedBall (pt ℓ k z) (C * 2⁻¹ ^ k)) (2⁻¹ ^ k)

/-- **the eligible sites** of level `k` -/
def eligible (a : Zd d) (O Q : ℕ → Set (Zd d)) (k : ℕ) : Set (Zd d) := {z | z ∈ O k ∧ z ∈ Q k ∧ ∀ w, WithinInf 1 w (child a z) → w ∈ O (k + 1)}

theorem eligible_subset (a : Zd d) (O Q : ℕ → Set (Zd d)) (k : ℕ) : eligible a O Q k ⊆ O k := fun _ h => h.1

theorem eligible_child {a : Zd d} {O Q : ℕ → Set (Zd d)} {k : ℕ} {z : Zd d} (h : z ∈ eligible a O Q k) : child a z ∈ O (k + 1) ∧ ∀ w, LAdj (child a z) w → w ∈ O (k + 1) :=
  ⟨h.2.2 _ (withinInf_refl zero_le_one _), fun w hw => h.2.2 w hw.symm.withinInf⟩

theorem not_eligible (a : Zd d) (O Q : ℕ → Set (Zd d)) (k : ℕ) (z : Zd d) : z ∉ eligible a O Q k ↔ z ∉ O k ∨ z ∉ Q k ∨ ∃ w ∈ boxF (child a z) 1, w ∉ O (k + 1) := by
  simp only [eligible, Set.mem_ofPred_eq, not_and_or, not_forall, mem_boxF, exists_prop, Nat.cast_one]

theorem near_mono {ℓ c C C' : ℝ} (h : C ≤ C') (k : ℕ) (z : Zd d) : near ℓ c C k z ⊆ near ℓ c C' k z :=
  region_mono le_rfl (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right h (by positivity))) le_rfl

/-- the radius for "eligible" -/
def rad (d : ℕ) (ℓ : ℝ) (a : Zd d) (C : ℝ) : ℝ := C + d * (ℓ * (siz a + 1))

theorem near_child {ℓ C : ℝ} (hℓ : 0 < ℓ) (hC : 0 ≤ C) (c : ℝ) {a z w : Zd d} (h : WithinInf 1 w (child a z)) (k : ℕ) : near ℓ c C (k + 1) w ⊆ near ℓ c (rad d ℓ a C) k z := by
  have hh : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  have ha := siz_nonneg a
  refine region_mono le_rfl (Metric.closedBall_subset_closedBall' ?_) (by rw [half_pow]; linarith)
  have h1 : dist (pt ℓ (k + 1) w) (pt ℓ k z) ≤ d * (ℓ * (2⁻¹ ^ k / 2) * (siz a + 1)) := dist_le_of_coord (by positivity) fun i => by
    have h2 : |(w i : ℝ) - (2 * z i + a i)| ≤ 1 := by exact_mod_cast h i
    have h3 : pt ℓ (k + 1) w i - pt ℓ k z i = ℓ * (2⁻¹ ^ k / 2) * (((w i : ℝ) - (2 * z i + a i)) + a i) := by rw [pt_apply, pt_apply, half_pow]; ring
    rw [h3, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith [le_siz a i])) (by positivity)
  have h4 : 0 ≤ d * (ℓ * (siz a + 1)) * (2⁻¹ : ℝ) ^ k := by positivity
  have h5 : 0 ≤ C * (2⁻¹ : ℝ) ^ k := by positivity
  rw [half_pow]; unfold rad; linarith

/-- the range of the labeling "eligible" -/
noncomputable def rng (d : ℕ) (ℓ : ℝ) (a : Zd d) (c C : ℝ) : ℕ := ⌈(2 * rad d ℓ a C + 2 * c) / ℓ⌉₊

/-- the threshold for "open" and "good edge to the next level" -/
noncomputable def thrN (d : ℕ) (ℓ : ℝ) (a : Zd d) (c C : ℝ) : ℝ≥0∞ := thr d (rng d ℓ a c C) / (3 ^ d + 2)

theorem thrN_pos (d : ℕ) (ℓ : ℝ) (a : Zd d) (c C : ℝ) : 0 < thrN d ℓ a c C := ENNReal.div_pos (thr_pos _ _).ne' (by finiteness)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem prob_eligible {a : Zd d} {O Q : ℕ → Ω → Set (Zd d)} {p : ℝ≥0∞} (hO : ∀ k z, P {ω | z ∉ O k ω} ≤ p) (hQ : ∀ k z, P {ω | z ∉ Q k ω} ≤ p) (k : ℕ) (z : Zd d) :
    P {ω | z ∉ eligible a (fun j => O j ω) (fun j => Q j ω) k} ≤ (3 ^ d + 2) * p := by
  have h1 : {ω | z ∉ eligible a (fun j => O j ω) (fun j => Q j ω) k} ⊆ {ω | z ∉ O k ω} ∪ ({ω | z ∉ Q k ω} ∪ ⋃ w ∈ boxF (child a z) 1, {ω | w ∉ O (k + 1) ω}) := fun ω h => by
    simpa only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] using (not_eligible a _ _ k z).1 h
  have h2 : P (⋃ w ∈ boxF (child a z) 1, {ω | w ∉ O (k + 1) ω}) ≤ 3 ^ d * p := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ p fun w _ => hO (k + 1) w).trans_eq ?_)
    rw [card_boxF, nsmul_eq_mul]; push_cast; norm_num
  refine (measure_mono h1).trans ((measure_union_le _ _).trans ((add_le_add (hO k z) ((measure_union_le _ _).trans (add_le_add (hQ k z) h2))).trans_eq ?_))
  ring

variable [NeZero d] {K : NoiseKernel d}

theorem measurable_eligible (S : Setup K P) {ℓ c C : ℝ} (hℓ : 0 < ℓ) (hC : 0 ≤ C) {a : Zd d} {O Q : ℕ → Ω → Set (Zd d)} (mO : ∀ k z, MeasurableSet[noiseBlockSigma P S.W (near ℓ c C k z)] {ω | z ∉ O k ω})
    (mQ : ∀ k z, MeasurableSet[noiseBlockSigma P S.W (near ℓ c C k z)] {ω | z ∉ Q k ω}) (k : ℕ) (z : Zd d) :
    MeasurableSet[noiseBlockSigma P S.W (near ℓ c (rad d ℓ a C) k z)] {ω | z ∉ eligible a (fun j => O j ω) (fun j => Q j ω) k} := by
  have h0 : C ≤ rad d ℓ a C := by have := siz_nonneg a; unfold rad; linarith [(by positivity : 0 ≤ d * (ℓ * (siz a + 1)))]
  have h1 : {ω | z ∉ eligible a (fun j => O j ω) (fun j => Q j ω) k} = {ω | z ∉ O k ω} ∪ ({ω | z ∉ Q k ω} ∪ ⋃ w ∈ boxF (child a z) 1, {ω | w ∉ O (k + 1) ω}) := by
    ext ω
    simpa only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] using not_eligible a _ _ k z
  rw [h1]
  have hm := NonposCharge.Proofs.Sys.noise_mono (P := P) (W := S.W) (near_mono (ℓ := ℓ) (c := c) h0 k z)
  refine (hm _ (mO k z)).union ((hm _ (mQ k z)).union (Finset.measurableSet_biUnion _ fun w hw => ?_))
  exact NonposCharge.Proofs.Sys.noise_mono (P := P) (W := S.W) (near_child hℓ hC c (mem_boxF.1 hw) k) _ (mO (k + 1) w)

/-- the event `B` is almost surely an event of the noise in `V` -/
def IsNoiseEvent (S : Setup K P) (V : Set (ℝ × Space d)) (B : Set Ω) : Prop := ∃ B', MeasurableSet[noiseBlockSigma P S.W V] B' ∧ B =ᵐ[P] B'

/-- **finite range of the two labelings** -/
theorem productBound_labels (S : Setup K P) {ℓ c C : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c) (hC : 0 ≤ C) {a : Zd d} {O Q : ℕ → Ω → Set (Zd d)} (mO : ∀ k z, IsNoiseEvent S (near ℓ c C k z) {ω | z ∉ O k ω})
    (mQ : ∀ k z, IsNoiseEvent S (near ℓ c C k z) {ω | z ∉ Q k ω}) (k : ℕ) :
    ProductBound P (fun z => {ω | z ∉ O k ω}) (rng d ℓ a c C) ∧ ProductBound P (fun z => {ω | z ∉ eligible a (fun j => O j ω) (fun j => Q j ω) k}) (rng d ℓ a c C) := by
  have h0 : C ≤ rad d ℓ a C := by have := siz_nonneg a; unfold rad; linarith [(by positivity : 0 ≤ d * (ℓ * (siz a + 1)))]
  choose BO h1 h2 using mO
  choose BQ h3 h4 using mQ
  have e : ∀ (B : ℕ → Zd d → Set Ω) (k : ℕ) (z : Zd d), {ω | z ∉ {z | ω ∉ B k z}} = B k z := fun B k z => by ext ω; simp
  have h5 : ∀ᵐ ω ∂P, ∀ k, O k ω = {z | ω ∉ BO k z} := ae_all_iff.2 fun k => by
    filter_upwards [ae_all_iff.2 fun z => h2 k z] with ω h
    ext z; exact not_iff_not.1 ((iff_of_eq (h z)).trans not_not.symm)
  have h6 : ∀ᵐ ω ∂P, ∀ k, Q k ω = {z | ω ∉ BQ k z} := ae_all_iff.2 fun k => by
    filter_upwards [ae_all_iff.2 fun z => h4 k z] with ω h
    ext z; exact not_iff_not.1 ((iff_of_eq (h z)).trans not_not.symm)
  refine ⟨productBound_congr (productBound_noise S hℓ hc k fun z => NonposCharge.Proofs.Sys.noise_mono (P := P) (W := S.W) (near_mono (ℓ := ℓ) (c := c) h0 k z) _ (h1 k z)) fun z => h2 k z, ?_⟩
  refine productBound_congr (productBound_noise S hℓ hc k fun z => measurable_eligible S hℓ hC (a := a) (O := fun k ω => {z | ω ∉ BO k z}) (Q := fun k ω => {z | ω ∉ BQ k z})
    (fun k z => by rw [e]; exact h1 k z) (fun k z => by rw [e]; exact h3 k z) k z) fun z => ?_
  filter_upwards [h5, h6] with ω h7 h8
  rw [funext h7, funext h8]

omit [NeZero d] in
/-- **`StB4` for labelings by the noise.** `C₀`: the radius of the tests at one site, in units `2^{-k}`; `c`: a kernel radius. If every site is open and has a good edge to the next level with probability `≥ 1 - thrN d ℓ a c C₀`, then off probability `C exp(d(n+3)k - k²)` the conclusion `Routed` holds at the level `k`. -/
theorem routes_noise (hd : 2 ≤ d) {ℓ : ℝ} (hℓ : 0 < ℓ) (a : Zd d) {A B : ℝ} (hA : d * ℓ ≤ A) (hB : 0 ≤ B) (n : ℕ) : ∃ C Λ : ℝ, 0 < C ∧ 0 < Λ ∧
    ∀ [NeZero d] {K : NoiseKernel d} {c C₀ : ℝ}, 0 < c → 0 ≤ C₀ → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (S : Setup K P) {O Q : ℕ → Ω → Set (Zd d)},
      (∀ k z, IsNoiseEvent S (near ℓ c C₀ k z) {ω | z ∉ O k ω}) → (∀ k z, IsNoiseEvent S (near ℓ c C₀ k z) {ω | z ∉ Q k ω}) →
      (∀ k z, P {ω | z ∉ O k ω} ≤ thrN d ℓ a c C₀) → (∀ k z, P {ω | z ∉ Q k ω} ≤ thrN d ℓ a c C₀) →
      ∀ k : ℕ, ∃ N, MeasurableSet N ∧ P N ≤ ENNReal.ofReal (C * Real.exp (d * (n + 3) * k - (k : ℝ) ^ 2)) ∧
        ∀ ω ∉ N, Routed ℓ a (fun j => O j ω) (eligible a (fun j => O j ω) (fun j => Q j ω)) (fun j => mainSites (eligible a (fun j => O j ω) (fun j => Q j ω) j) (side ℓ a A B n j)) (reg d B n k) A Λ k := by
  obtain ⟨C, Λ, hC, hΛ, h⟩ := routes hd hℓ a hA hB n
  refine ⟨C, Λ, hC, hΛ, ?_⟩
  intro _ K c C₀ hc hC₀ Ω _ P _ S O Q mO mQ hO hQ
  exact h (r := rng d ℓ a c C₀) (O := O) (E := fun k ω => eligible a (fun j => O j ω) (fun j => Q j ω) k) (fun k ω => eligible_subset _ _ _ k) (fun k ω z hz => eligible_child hz)
    (fun k => (productBound_labels S hℓ hc hC₀ (a := a) mO mQ k).1) (fun k => (productBound_labels S hℓ hc hC₀ mO mQ k).2) fun k z => (prob_eligible hO hQ k z).trans ENNReal.mul_div_le

end ChargeContinuity.B4
