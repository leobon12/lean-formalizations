import LBMHigherDim.GMC.L1Phase.EngineGood

/-!
# The good-points engine, step 3 (a): tails of the good weights (packet LBM-GMC1; blueprint L1, Thm L1.7 step 3 (ii))

* `goodQ`: `E[goodW_S(x) goodW_T(y)](Z + s)` (real-valued, in `[0,1]`), and `pairQ = ofReal goodQ` (`pairQ_eq_ofReal`);
* `measureReal_bad_le`: `P(γ̄ k ≤ Z(G k x) + s) ≤ e^{bD + b²c/2} r^k`, `r = e^{−b²/2}`, `b = γ̄ − α`, if `s ≤ αk + D` and
  `Var Z(G k x) ≤ k + c`;
* `abs_goodQ_sub_le` (**truncation of the good weights**): `|goodQ(Icc n₀ N₁, Icc n₀ N₂) − goodQ(Icc n₀ n₁, Icc n₀ n₁)|
  ≤ 2 e^{bD + b²c/2} r^{n₁+1}/(1 − r)` for `n₁ ≤ N₁, N₂`, uniformly in the shift `s` (given the bounds `s ≤ αk + D`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLFPP (Rd)

variable {d : ℕ}

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : I → Ω → ℝ}

/-- `E[goodW_S(x) goodW_T(y)](Z + s)`. -/
noncomputable def goodQ (P : Measure Ω) (Z : I → Ω → ℝ) (gb : ℝ) (G : ℕ → Rd d → I) (S T : Finset ℕ) (x y : Rd d)
    (s : I → ℝ) : ℝ :=
  ∫ ω, goodW G gb S x (fun k => Z k ω + s k) * goodW G gb T y (fun k => Z k ω + s k) ∂P

theorem measurable_goodW_shift (hZm : ∀ i, Measurable (Z i)) (G : ℕ → Rd d → I) (gb : ℝ) (S : Finset ℕ)
    (x : Rd d) (s : I → ℝ) : Measurable fun ω => goodW G gb S x (fun k => Z k ω + s k) :=
  (measurable_goodW G gb S x).comp (measurable_pi_iff.2 fun k => (hZm k).add_const _)

theorem integrable_goodW_mul (hZm : ∀ i, Measurable (Z i)) (G : ℕ → Rd d → I) (gb : ℝ) (S T : Finset ℕ)
    (x y : Rd d) (s : I → ℝ) :
    Integrable (fun ω => goodW G gb S x (fun k => Z k ω + s k) * goodW G gb T y (fun k => Z k ω + s k)) P := by
  refine Integrable.of_bound (C := 1) ((measurable_goodW_shift hZm G gb S x s).mul
    (measurable_goodW_shift hZm G gb T y s)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (goodW_nonneg G gb S x _) (goodW_nonneg G gb T y _))]
  exact mul_le_one₀ (goodW_le_one G gb S x _) (goodW_nonneg G gb T y _) (goodW_le_one G gb T y _)

theorem goodQ_nonneg (gb : ℝ) (G : ℕ → Rd d → I) (S T : Finset ℕ) (x y : Rd d) (s : I → ℝ) :
    0 ≤ goodQ P Z gb G S T x y s :=
  integral_nonneg fun ω => mul_nonneg (goodW_nonneg G gb S x _) (goodW_nonneg G gb T y _)

theorem pairQ_eq_ofReal (hZm : ∀ i, Measurable (Z i)) (α gb : ℝ) (G : ℕ → Rd d → I) (S T : Finset ℕ) (i j : I)
    (x y : Rd d) :
    pairQ P Z α gb G S T i j x y =
      ENNReal.ofReal (goodQ P Z gb G S T x y fun k => α * cov[Z k, Z i; P] + α * cov[Z k, Z j; P]) := by
  unfold pairQ goodQ
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_goodW_mul hZm G gb S T x y _)
    (ae_of_all _ fun ω => mul_nonneg (goodW_nonneg G gb S x _) (goodW_nonneg G gb T y _))]

/-- The ratio `r = e^{−b²/2}` of the geometric tails. -/
noncomputable def tailR (α gb : ℝ) : ℝ := Real.exp (-(gb - α) ^ 2 / 2)

theorem tailR_nonneg (α gb : ℝ) : 0 ≤ tailR α gb := (Real.exp_pos _).le

theorem tailR_lt_one {α gb : ℝ} (hb : α < gb) : tailR α gb < 1 := by
  unfold tailR
  have : 0 < (gb - α) ^ 2 := by have := sub_pos.2 hb; positivity
  have h := Real.exp_lt_exp.2 (show -(gb - α) ^ 2 / 2 < 0 by linarith)
  rwa [Real.exp_zero] at h

/-- **Tail of one bad event**: `P(γ̄ k ≤ Z(G k x) + s) ≤ e^{bD + b²c/2} r^k` if `s ≤ αk + D`, `Var ≤ k + c`. -/
theorem measureReal_bad_le (hZ : IsGaussianProcess Z P) (hZc : ∀ i, P[Z i] = 0) (G : ℕ → Rd d → I)
    {α gb c D : ℝ} (hb : α ≤ gb) (k : ℕ) (x : Rd d) (sk : ℝ) (hs : sk ≤ α * k + D)
    (hvar : cov[Z (G k x), Z (G k x); P] ≤ k + c) :
    P.real {ω | gb * k ≤ Z (G k x) ω + sk} ≤
      Real.exp ((gb - α) * D + (gb - α) ^ 2 * c / 2) * tailR α gb ^ k := by
  have hb0 : 0 ≤ gb - α := by linarith
  have hG := hZ.hasGaussianLaw_eval (G k x)
  have hV : Var[Z (G k x); P] ≤ k + c := by
    rw [← covariance_self hG.aemeasurable]
    exact hvar
  have h := measure_le_add_ge_le hG (hZc _) hV hb0 (gb * k) sk
  rw [← ofReal_measureReal] at h
  refine (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le |>.1 h).trans ?_
  unfold tailR
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : (gb - α) * sk ≤ (gb - α) * (α * k + D) := mul_le_mul_of_nonneg_left hs hb0
  nlinarith

/-- Geometric tails: `Σ_{k ∈ Icc n₀ N \ Icc n₀ n₁} r^k ≤ r^{n₁+1}/(1 − r)`. -/
theorem sum_sdiff_Icc_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n0 n1 N : ℕ) :
    ∑ k ∈ Finset.Icc n0 N \ Finset.Icc n0 n1, r ^ k ≤ r ^ (n1 + 1) / (1 - r) := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Ico (n1 + 1) (N + 1)) ?_
    fun k _ _ => pow_nonneg hr0 k) (geom_sum_Ico_le_of_lt_one hr0 hr1)
  intro k hk
  simp only [Finset.mem_sdiff, Finset.mem_Icc, not_and, not_le] at hk
  simp only [Finset.mem_Ico]
  constructor
  · exact hk.2 hk.1.1
  · omega

/-- **Truncation of the good weights** (blueprint L1, Thm L1.7 step 3 (ii)), uniform in the shift. -/
theorem abs_goodQ_sub_le (hZ : IsGaussianProcess Z P) (hZm : ∀ i, Measurable (Z i)) (hZc : ∀ i, P[Z i] = 0)
    (G : ℕ → Rd d → I) {α gb c D : ℝ} (hb : α < gb) (x y : Rd d) (s : I → ℝ)
    (hsx : ∀ k : ℕ, s (G k x) ≤ α * k + D) (hsy : ∀ k : ℕ, s (G k y) ≤ α * k + D)
    (hvx : ∀ k : ℕ, cov[Z (G k x), Z (G k x); P] ≤ k + c) (hvy : ∀ k : ℕ, cov[Z (G k y), Z (G k y); P] ≤ k + c)
    (n0 n1 N1 N2 : ℕ) (h1 : n1 ≤ N1) (h2 : n1 ≤ N2) :
    |goodQ P Z gb G (Finset.Icc n0 N1) (Finset.Icc n0 N2) x y s -
        goodQ P Z gb G (Finset.Icc n0 n1) (Finset.Icc n0 n1) x y s| ≤
      2 * (Real.exp ((gb - α) * D + (gb - α) ^ 2 * c / 2) * (tailR α gb ^ (n1 + 1) / (1 - tailR α gb))) := by
  classical
  set U := Finset.Icc n0 n1 with hU
  set S := Finset.Icc n0 N1 with hS
  set T := Finset.Icc n0 N2 with hT
  have hUS : U ⊆ S := Finset.Icc_subset_Icc le_rfl h1
  have hUT : U ⊆ T := Finset.Icc_subset_Icc le_rfl h2
  set E := Real.exp ((gb - α) * D + (gb - α) ^ 2 * c / 2) with hE
  set r := tailR α gb with hr
  have hr0 := tailR_nonneg α gb
  have hr1 := tailR_lt_one hb
  -- the indicator sums
  set Bx : Ω → ℝ := fun ω => ∑ k ∈ S \ U, {ω | gb * k ≤ Z (G k x) ω + s (G k x)}.indicator 1 ω with hBx
  set By : Ω → ℝ := fun ω => ∑ k ∈ T \ U, {ω | gb * k ≤ Z (G k y) ω + s (G k y)}.indicator 1 ω with hBy
  have hmeasS : ∀ (z : Rd d) (k : ℕ), MeasurableSet {ω | gb * k ≤ Z (G k z) ω + s (G k z)} := fun z k =>
    measurableSet_le measurable_const ((hZm _).add_const _)
  have hBxi : Integrable Bx P := integrable_finset_sum _ fun k _ =>
    (integrable_const (1 : ℝ)).indicator (hmeasS x k)
  have hByi : Integrable By P := integrable_finset_sum _ fun k _ =>
    (integrable_const (1 : ℝ)).indicator (hmeasS y k)
  -- pointwise bound
  have hgw : ∀ (z : Rd d) (V : Finset ℕ), U ⊆ V → ∀ ω, 0 ≤ goodW G gb U z (fun k => Z k ω + s k) -
      goodW G gb V z (fun k => Z k ω + s k) ∧ goodW G gb U z (fun k => Z k ω + s k) -
      goodW G gb V z (fun k => Z k ω + s k) ≤
      ∑ k ∈ V \ U, {ω | gb * k ≤ Z (G k z) ω + s (G k z)}.indicator 1 ω := by
    intro z V hUV ω
    have h := prod_sub_prod_le_sum hUV (a := fun k => cutχ (Z (G k z) ω + s (G k z) - gb * k))
      (fun _ => cutχ_nonneg _) fun _ => cutχ_le_one _
    refine ⟨h.1, h.2.trans (Finset.sum_le_sum fun k _ => ?_)⟩
    refine (one_sub_cutχ_le _).trans ?_
    by_cases hk : 0 < Z (G k z) ω + s (G k z) - gb * k
    · rw [Set.indicator_of_mem (show _ ∈ Set.Ioi (0 : ℝ) from hk),
        Set.indicator_of_mem (show ω ∈ {ω | gb * k ≤ Z (G k z) ω + s (G k z)} by
          simp only [mem_ofPred_eq]; linarith)]
      simp
    · rw [Set.indicator_of_notMem (show _ ∉ Set.Ioi (0 : ℝ) from hk)]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hpt : ∀ ω, |goodW G gb S x (fun k => Z k ω + s k) * goodW G gb T y (fun k => Z k ω + s k) -
      goodW G gb U x (fun k => Z k ω + s k) * goodW G gb U y (fun k => Z k ω + s k)| ≤ Bx ω + By ω := by
    intro ω
    obtain ⟨a1, a2⟩ := hgw x S hUS ω
    obtain ⟨b1, b2⟩ := hgw y T hUT ω
    have g1 := goodW_nonneg G gb S x (fun k => Z k ω + s k)
    have g2 := goodW_nonneg G gb T y (fun k => Z k ω + s k)
    have g3 := goodW_le_one G gb U x (fun k => Z k ω + s k)
    have g4 := goodW_le_one G gb U y (fun k => Z k ω + s k)
    have g5 := goodW_le_one G gb T y (fun k => Z k ω + s k)
    rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
    nlinarith
  have hint : |goodQ P Z gb G S T x y s - goodQ P Z gb G U U x y s| ≤ ∫ ω, (Bx ω + By ω) ∂P := by
    unfold goodQ
    rw [← integral_sub (integrable_goodW_mul hZm G gb S T x y s) (integrable_goodW_mul hZm G gb U U x y s)]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _)
      (hBxi.add hByi) (ae_of_all _ hpt))
  refine hint.trans ?_
  have hIx : ∫ ω, Bx ω ∂P = ∑ k ∈ S \ U, P.real {ω | gb * k ≤ Z (G k x) ω + s (G k x)} := by
    simp only [hBx]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun k _ => integral_indicator_one (hmeasS x k)
    · intro k _
      exact (integrable_const (1 : ℝ)).indicator (hmeasS x k)
  have hIy : ∫ ω, By ω ∂P = ∑ k ∈ T \ U, P.real {ω | gb * k ≤ Z (G k y) ω + s (G k y)} := by
    simp only [hBy]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun k _ => integral_indicator_one (hmeasS y k)
    · intro k _
      exact (integrable_const (1 : ℝ)).indicator (hmeasS y k)
  rw [integral_add hBxi hByi, hIx, hIy]
  have hsum : ∀ (z : Rd d) (N : ℕ), (∀ k : ℕ, s (G k z) ≤ α * k + D) →
      (∀ k : ℕ, cov[Z (G k z), Z (G k z); P] ≤ k + c) →
      ∑ k ∈ Finset.Icc n0 N \ U, P.real {ω | gb * k ≤ Z (G k z) ω + s (G k z)} ≤ E * (r ^ (n1 + 1) / (1 - r)) := by
    intro z N hs hv
    calc ∑ k ∈ Finset.Icc n0 N \ U, P.real {ω | gb * k ≤ Z (G k z) ω + s (G k z)}
        ≤ ∑ k ∈ Finset.Icc n0 N \ U, E * r ^ k :=
          Finset.sum_le_sum fun k _ => measureReal_bad_le hZ hZc G hb.le k z _ (hs k) (hv k)
      _ = E * ∑ k ∈ Finset.Icc n0 N \ U, r ^ k := by rw [Finset.mul_sum]
      _ ≤ E * (r ^ (n1 + 1) / (1 - r)) :=
          mul_le_mul_of_nonneg_left (sum_sdiff_Icc_pow_le hr0 hr1 n0 n1 N) (Real.exp_pos _).le
  have := hsum x N1 hsx hvx
  have := hsum y N2 hsy hvy
  linarith

end LBMHigherDim
