import PositiveQMetric.S18.EscC7
import PositiveQMetric.S15.BridgedCentreCore
import PositiveQMetric.S12.BridgedLemma21

/-!
# E-Ingr (2): Gaussian maxima of sphere-average increments over a grid (`egauss_max`)

Ingredient (2) of the escape-shell repair (AUD-KT-1 F1, AUD-KT-2 F1 §4.3; ruling Q69): for a finite
family `G` of `N` centres and scales `0 < s`, `0 < R`,

  `P(min_{z ∈ G} (h_s(z) − h_R(z)) ≤ −(√(2 log N)·σ + t)) ≤ e^{−t²/(2σ²)}`,  `t ≥ 0`,

with `σ² = Var(h_s(z) − h_R(z))` the **exact** variance, which does not depend on `z`
(`egauss_var_eq`) and is `log(R/s) + O(1)` (`egaussVar_log`). This is the union bound with the exact
Gaussian tail (no factor 2): `(a + t)² ≥ a² + t²` with `a² = 2σ² log N` turns each term into
`e^{−t²/(2σ²)}/N`.

* `egauss_tail`: the Chernoff lower tail `P(X ≤ −u) ≤ e^{−u²/(2V)}` of a centred Gaussian with
  `Var X ≤ V` (Mathlib's `measure_le_le_exp_mul_mgf`, `mgf_gaussianReal`); for `V = 0` the bound
  is `1`.
* `egauss_max_family`: Gaussian maxima for any finite family of centred Gaussians with variances
  `≤ σ²`.
* **`egauss_max`**: the target, for `h_s(z) − h_R(z)` under the pinned law `i11Law p`, with
  `σ = √(egaussVar p s R)`.
* `egauss_max_centres`, `egauss_max_pinned`: any centres `z_i, w_i` with a variance majorant; and
  AUD-KT-2's pinned form `h_s(z) − h_R(0)` with `σ² = log(R/s) + K` for `|z| ≤ L·R`.
* `egauss_unit_ratio`: the deterministic link to the units of `S18/EscC7.lean`:
  `h_s(z) − h_R(w) ≥ −M` gives `u(s, z) ≥ (c_s/c_R)·e^{−ξM}·u(R, w)`, `u = i11RawUnit p c`.
* `egauss_max_meso`: `egauss_max` at the mesoscopic shell `s = t18MesoRadius R (c7Nν ε ν)/2`.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

open Set MeasureTheory ProbabilityTheory
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces

/-! ## §1. The Gaussian lower tail and Gaussian maxima for a finite family -/

/-- **Chernoff lower tail of a centred Gaussian with a variance majorant**: if `X` is centred
Gaussian with `Var X ≤ V`, then `P(X ≤ −u) ≤ e^{−u²/(2V)}` for `u ≥ 0`. (For `V = 0` the right side
is `e^0 = 1`.) -/
theorem egauss_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hG : HasGaussianLaw X P) (hm : P[X] = 0) {V u : ℝ} (hV : Var[X; P] ≤ V)
    (hu : 0 ≤ u) :
    P {ω | X ω ≤ -u} ≤ ENNReal.ofReal (Real.exp (-u ^ 2 / (2 * V))) := by
  have hV0 : 0 ≤ V := (variance_nonneg X P).trans hV
  rcases hV0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, div_zero, Real.exp_zero, ENNReal.ofReal_one]
    exact prob_le_one
  · have hlaw : HasLaw X (gaussianReal 0 (Var[X; P]).toNNReal) P := by
      refine ⟨hG.aemeasurable, ?_⟩
      rw [hG.map_eq_gaussianReal, hm]
    set τ : ℝ := -(u / V) with hτdef
    have hτ : τ ≤ 0 := neg_nonpos.mpr (div_nonneg hu hpos.le)
    have hint : Integrable (fun ω => Real.exp (τ * X ω)) P := by
      rw [← mgf_pos_iff, mgf_gaussianReal hlaw]; exact Real.exp_pos _
    have h := measure_le_le_exp_mul_mgf (-u) hτ hint
    rw [mgf_gaussianReal hlaw, ← Real.exp_add] at h
    have hexp : -τ * -u + (0 * τ + ((Var[X; P]).toNNReal : ℝ) * τ ^ 2 / 2) ≤
        -u ^ 2 / (2 * V) := by
      rw [Real.coe_toNNReal _ (variance_nonneg X P)]
      have key : Var[X; P] * τ ^ 2 / 2 ≤ V * τ ^ 2 / 2 := by gcongr
      have e1 : -τ * -u + V * τ ^ 2 / 2 = -u ^ 2 / (2 * V) := by
        rw [hτdef]; field_simp; ring
      linarith
    calc P {ω | X ω ≤ -u} = ENNReal.ofReal (P.real {ω | X ω ≤ -u}) :=
          (ofReal_measureReal (measure_ne_top P _)).symm
      _ ≤ ENNReal.ofReal (Real.exp (-u ^ 2 / (2 * V))) :=
          ENNReal.ofReal_le_ofReal (h.trans (Real.exp_le_exp.2 hexp))

/-- **Gaussian maxima over a finite family** (union bound with the exact Gaussian tail): if every
`X_i`, `i ∈ G`, is centred Gaussian with `Var X_i ≤ σ²`, then for `t ≥ 0`,
`P(∃ i ∈ G, X_i ≤ −(√(2 log |G|)·σ + t)) ≤ e^{−t²/(2σ²)}`. -/
theorem egauss_max_family {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} (G : Finset ι) (X : ι → Ω → ℝ) (hG : ∀ i ∈ G, HasGaussianLaw (X i) P)
    (hm : ∀ i ∈ G, P[X i] = 0) {σ t : ℝ} (hσ : 0 ≤ σ) (hV : ∀ i ∈ G, Var[X i; P] ≤ σ ^ 2)
    (ht : 0 ≤ t) :
    P {ω | ∃ i ∈ G, X i ω ≤ -(Real.sqrt (2 * Real.log G.card) * σ + t)} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
  rcases G.eq_empty_or_nonempty with hG0 | hGne
  · have : {ω | ∃ i ∈ G, X i ω ≤ -(Real.sqrt (2 * Real.log G.card) * σ + t)} = ∅ := by
      ext ω; simp [hG0]
    rw [this, measure_empty]; exact zero_le
  rcases hσ.eq_or_lt with h0 | hpos
  · rw [← h0]
    have : -t ^ 2 / (2 * (0 : ℝ) ^ 2) = 0 := by simp
    rw [this, Real.exp_zero, ENNReal.ofReal_one]
    exact prob_le_one
  set N : ℝ := (G.card : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast hGne.card_pos
  have hN0 : 0 < N := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  set a : ℝ := Real.sqrt (2 * Real.log N) * σ with ha
  have ha0 : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) hσ
  have ha2 : a ^ 2 = 2 * Real.log N * σ ^ 2 := by
    rw [ha, mul_pow, Real.sq_sqrt (by positivity)]
  set u : ℝ := a + t with hu
  have hu0 : 0 ≤ u := by positivity
  have hσ2 : 0 < 2 * σ ^ 2 := by positivity
  set e : ℝ := Real.exp (-t ^ 2 / (2 * σ ^ 2)) with he
  -- each term is at most `e / N`
  have hterm : ∀ i ∈ G, P {ω | X i ω ≤ -u} ≤ ENNReal.ofReal (e / N) := by
    intro i hi
    refine (egauss_tail (hG i hi) (hm i hi) (hV i hi) hu0).trans (ENNReal.ofReal_le_ofReal ?_)
    have hu2 : 2 * σ ^ 2 * Real.log N + t ^ 2 ≤ u ^ 2 := by
      rw [hu]; nlinarith [mul_nonneg ha0 ht]
    have hle : -u ^ 2 / (2 * σ ^ 2) ≤ -Real.log N + -t ^ 2 / (2 * σ ^ 2) := by
      have h1 : -u ^ 2 / (2 * σ ^ 2) ≤ -(2 * σ ^ 2 * Real.log N + t ^ 2) / (2 * σ ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) hσ2.le
      have h2 : -(2 * σ ^ 2 * Real.log N + t ^ 2) / (2 * σ ^ 2) =
          -Real.log N + -t ^ 2 / (2 * σ ^ 2) := by
        field_simp
        ring
      linarith
    calc Real.exp (-u ^ 2 / (2 * σ ^ 2)) ≤ Real.exp (-Real.log N + -t ^ 2 / (2 * σ ^ 2)) :=
          Real.exp_le_exp.2 hle
      _ = e / N := by
          rw [Real.exp_add, Real.exp_neg, Real.exp_log hN0, he]
          field_simp
  have hsub : {ω | ∃ i ∈ G, X i ω ≤ -(Real.sqrt (2 * Real.log G.card) * σ + t)} ⊆
      ⋃ i ∈ G, {ω | X i ω ≤ -u} := by
    intro ω ⟨i, hi, hω⟩
    exact mem_iUnion₂.mpr ⟨i, hi, hω⟩
  calc P {ω | ∃ i ∈ G, X i ω ≤ -(Real.sqrt (2 * Real.log G.card) * σ + t)}
      ≤ P (⋃ i ∈ G, {ω | X i ω ≤ -u}) := measure_mono hsub
    _ ≤ ∑ i ∈ G, P {ω | X i ω ≤ -u} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ G, ENNReal.ofReal (e / N) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (N * (e / N)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal e := by
        congr 1; field_simp

/-! ## §2. The sphere-average increments of the pinned field -/

/-- **The exact variance `σ²(s, R) = Var(h_s(0) − h_R(0))`** of the pinned field (it is the variance
of `h_s(z) − h_R(z)` at every centre `z`, `egauss_var_eq`). -/
def egaussVar (p : Parameters) (s R : ℝ) : ℝ :=
  Var[fun h : Distribution p.d => HigherDimLQGMetric.sphereAvg h s 0 -
    HigherDimLQGMetric.sphereAvg h R 0; i11Law p]

theorem egaussVar_nonneg (p : Parameters) (s R : ℝ) : 0 ≤ egaussVar p s R :=
  variance_nonneg _ _

/-- **The same-centre increment has the same exact variance at every centre** (Lemma 2.1's exact
formula, `IsWholeSpaceLGF.variance_sphereAvg_sub_eq`: the integrand depends on `z` only through
`z + s·u − z = s·u`). -/
theorem egauss_var_eq (p : Parameters) {s R : ℝ} (hs : 0 < s) (hR : 0 < R) (z : Space p.d) :
    Var[fun h : Distribution p.d => HigherDimLQGMetric.sphereAvg h s z -
      HigherDimLQGMetric.sphereAvg h R z; i11Law p] = egaussVar p s R := by
  have hd := i11_two_le_dim p
  have hid := (i11_isNormalizedLGF_id p).1
  have h1 := hid.variance_sphereAvg_sub_eq hd hs hR z z
  have h0 := hid.variance_sphereAvg_sub_eq hd hs hR (0 : Space p.d) 0
  simp only [add_sub_cancel_left, zero_add, sub_zero] at h1 h0
  exact h1.trans h0.symm

/-- **`σ² ≍ log(R/s)`**: there is `K` with `|egaussVar p s R − log(R/s)| ≤ K` for all
`0 < s ≤ R` (`exists_abs_variance_sphereAvg_sub_sub_log_le` at `L = 0`). -/
theorem egaussVar_log (p : Parameters) :
    ∃ K : ℝ, ∀ {s R : ℝ}, 0 < s → s ≤ R → |egaussVar p s R - Real.log (R / s)| ≤ K := by
  obtain ⟨K, hK⟩ := HigherDimLQGMetric.exists_abs_variance_sphereAvg_sub_sub_log_le
    (i11_two_le_dim p) 0
  refine ⟨K, fun {s R} hs hsR => ?_⟩
  exact hK (i11_isNormalizedLGF_id p).1 hs hsR (0 : Space p.d) 0 (by simp)

/-- The increment `h_s(z) − h_R(w)` of the pinned field is centred Gaussian. -/
theorem egauss_gaussian (p : Parameters) {s R : ℝ} (hs : 0 < s) (hR : 0 < R) (z w : Space p.d) :
    HasGaussianLaw (fun h : Distribution p.d => HigherDimLQGMetric.sphereAvg h s z -
      HigherDimLQGMetric.sphereAvg h R w) (i11Law p) ∧
    (i11Law p)[fun h : Distribution p.d => HigherDimLQGMetric.sphereAvg h s z -
      HigherDimLQGMetric.sphereAvg h R w] = 0 :=
  hasGaussianLaw_sphereAvg_sub (i11_two_le_dim p) (i11_isNormalizedLGF_id p).1 hs hR z w

/-- **Gaussian maxima for arbitrary centres with a variance majorant**: if
`Var(h_s(z_i) − h_R(w_i)) ≤ σ²` for every `i ∈ G`, then for `t ≥ 0`,
`P(∃ i ∈ G, h_s(z_i) − h_R(w_i) ≤ −(√(2 log |G|)·σ + t)) ≤ e^{−t²/(2σ²)}`. -/
theorem egauss_max_centres (p : Parameters) {ι : Type*} (G : Finset ι) (z w : ι → Space p.d)
    {s R σ t : ℝ} (hs : 0 < s) (hR : 0 < R) (hσ : 0 ≤ σ)
    (hV : ∀ i ∈ G, Var[fun h : Distribution p.d => HigherDimLQGMetric.sphereAvg h s (z i) -
      HigherDimLQGMetric.sphereAvg h R (w i); i11Law p] ≤ σ ^ 2) (ht : 0 ≤ t) :
    i11Law p {h | ∃ i ∈ G, HigherDimLQGMetric.sphereAvg h s (z i) -
      HigherDimLQGMetric.sphereAvg h R (w i) ≤ -(Real.sqrt (2 * Real.log G.card) * σ + t)} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * σ ^ 2))) :=
  egauss_max_family G (fun i h => HigherDimLQGMetric.sphereAvg h s (z i) -
      HigherDimLQGMetric.sphereAvg h R (w i))
    (fun i _ => (egauss_gaussian p hs hR (z i) (w i)).1)
    (fun i _ => (egauss_gaussian p hs hR (z i) (w i)).2) hσ hV ht

/-- **`egauss_max` (the target)**: for a finite family `G` of `N = |G|` centres, scales `s, R > 0`
and `t ≥ 0`, with `σ² = egaussVar p s R = Var(h_s(z) − h_R(z))` (the exact variance, the same at
every centre; `≍ log(R/s)` by `egaussVar_log`),
`P(min_{z ∈ G} (h_s(z) − h_R(z)) ≤ −(√(2 log N)·σ + t)) ≤ e^{−t²/(2σ²)}`. -/
theorem egauss_max (p : Parameters) (G : Finset (Space p.d)) {s R t : ℝ} (hs : 0 < s)
    (hR : 0 < R) (ht : 0 ≤ t) :
    i11Law p {h | ∃ z ∈ G, HigherDimLQGMetric.sphereAvg h s z -
      HigherDimLQGMetric.sphereAvg h R z ≤
        -(Real.sqrt (2 * Real.log G.card) * Real.sqrt (egaussVar p s R) + t)} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * egaussVar p s R))) := by
  have hσ2 : Real.sqrt (egaussVar p s R) ^ 2 = egaussVar p s R :=
    Real.sq_sqrt (egaussVar_nonneg p s R)
  have h := egauss_max_centres p G id id hs hR (Real.sqrt_nonneg (egaussVar p s R))
    (fun z _ => by rw [hσ2]; exact (egauss_var_eq p hs hR z).le) ht
  rw [hσ2] at h
  exact h

/-- **AUD-KT-2's pinned form** `h_s(z) − h_R(0)`: for every `L` there is `K ≥ 0` such that for every
finite family `G` with `|z| ≤ L·R` on `G`, `0 < s ≤ R` and `t ≥ 0`, with `σ² = log(R/s) + K`,
`P(∃ z ∈ G, h_s(z) − h_R(0) ≤ −(√(2 log |G|)·σ + t)) ≤ e^{−t²/(2σ²)}`. -/
theorem egauss_max_pinned (p : Parameters) (L : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (G : Finset (Space p.d)) {s R t : ℝ}, 0 < s → s ≤ R → 0 ≤ t →
      (∀ z ∈ G, ‖z‖ ≤ L * R) →
      i11Law p {h | ∃ z ∈ G, HigherDimLQGMetric.sphereAvg h s z -
        HigherDimLQGMetric.sphereAvg h R 0 ≤
          -(Real.sqrt (2 * Real.log G.card) * Real.sqrt (Real.log (R / s) + K) + t)} ≤
        ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * (Real.log (R / s) + K)))) := by
  obtain ⟨K, hK⟩ := HigherDimLQGMetric.exists_abs_variance_sphereAvg_sub_sub_log_le
    (i11_two_le_dim p) L
  refine ⟨max K 0, le_max_right _ _, fun G {s R t} hs hsR ht hG => ?_⟩
  have hR : 0 < R := hs.trans_le hsR
  have hlog : 0 ≤ Real.log (R / s) := Real.log_nonneg ((one_le_div hs).mpr hsR)
  have hV0 : 0 ≤ Real.log (R / s) + max K 0 := by positivity
  have hσ2 : Real.sqrt (Real.log (R / s) + max K 0) ^ 2 = Real.log (R / s) + max K 0 :=
    Real.sq_sqrt hV0
  have h := egauss_max_centres p G id (fun _ => (0 : Space p.d)) hs hR (Real.sqrt_nonneg _)
    (σ := Real.sqrt (Real.log (R / s) + max K 0)) (fun z hz => by
      rw [hσ2]
      have h1 := hK (i11_isNormalizedLGF_id p).1 hs hsR z 0 (by rw [sub_zero]; exact hG z hz)
      have h2 : Var[fun h : Distribution p.d => HigherDimLQGMetric.sphereAvg h s z -
          HigherDimLQGMetric.sphereAvg h R 0; i11Law p] - Real.log (R / s) ≤ K := (abs_le.mp h1).2
      have h3 : K ≤ max K 0 := le_max_left _ _
      change Var[fun h : Distribution p.d => HigherDimLQGMetric.sphereAvg h s z -
          HigherDimLQGMetric.sphereAvg h R 0; i11Law p] ≤ Real.log (R / s) + max K 0
      linarith) ht
  rw [hσ2] at h
  exact h

/-! ## §3. The link to the units of `S18/EscC7.lean` -/

/-- **The unit ratio from a sphere-average increment** (deterministic): if
`h_s(z) − h_R(w) ≥ −M` then `u(s, z) ≥ (c_s/c_R)·e^{−ξM}·u(R, w)`, `u = i11RawUnit p c`
(for `c_R > 0`, `c_s ≥ 0`; profiles are positive). -/
theorem egauss_unit_ratio (p : Parameters) {c : ℝ → ℝ} {s R M : ℝ} (hcR : 0 < c R)
    (hcs : 0 ≤ c s) (z w : Space p.d) (ω : Distribution p.d)
    (hinc : -M ≤ HigherDimLQGMetric.sphereAvg ω s z - HigherDimLQGMetric.sphereAvg ω R w) :
    c s / c R * Real.exp (-(p.ξ.1 * M)) * i11RawUnit p c R w ω ≤ i11RawUnit p c s z ω := by
  unfold i11RawUnit
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hexp : Real.exp (-(p.ξ.1 * M)) * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg ω R w) ≤
      Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg ω s z) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc c s / c R * Real.exp (-(p.ξ.1 * M)) *
        (c R * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg ω R w))
      = c s * (Real.exp (-(p.ξ.1 * M)) *
          Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg ω R w)) := by
        field_simp
    _ ≤ c s * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg ω s z) :=
        mul_le_mul_of_nonneg_left hexp hcs

/-- **`egauss_max` at the mesoscopic shell of `S18/EscC7.lean`** (`s = t18MesoRadius R (c7Nν ε ν)/2`,
macroscopic scale `R`): the grid minimum of `h_s(z) − h_R(z)` is below
`−(√(2 log |G|)·σ + t)` with probability `≤ e^{−t²/(2σ²)}`, `σ² = egaussVar p s R`. -/
theorem egauss_max_meso (p : Parameters) (G : Finset (Space p.d)) {ε ν R t : ℝ} (hR : 0 < R)
    (ht : 0 ≤ t) :
    i11Law p {h | ∃ z ∈ G, HigherDimLQGMetric.sphereAvg h (t18MesoRadius R (c7Nν ε ν) / 2) z -
      HigherDimLQGMetric.sphereAvg h R z ≤
        -(Real.sqrt (2 * Real.log G.card) *
          Real.sqrt (egaussVar p (t18MesoRadius R (c7Nν ε ν) / 2) R) + t)} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 /
        (2 * egaussVar p (t18MesoRadius R (c7Nν ε ν) / 2) R))) := by
  have hs : 0 < t18MesoRadius R (c7Nν ε ν) / 2 := by unfold t18MesoRadius; positivity
  exact egauss_max p G hs hR ht

end PositiveQMetric

#print axioms PositiveQMetric.egauss_tail
#print axioms PositiveQMetric.egauss_max_family
#print axioms PositiveQMetric.egaussVar_nonneg
#print axioms PositiveQMetric.egauss_var_eq
#print axioms PositiveQMetric.egaussVar_log
#print axioms PositiveQMetric.egauss_gaussian
#print axioms PositiveQMetric.egauss_max_centres
#print axioms PositiveQMetric.egauss_max
#print axioms PositiveQMetric.egauss_max_pinned
#print axioms PositiveQMetric.egauss_unit_ratio
#print axioms PositiveQMetric.egauss_max_meso
