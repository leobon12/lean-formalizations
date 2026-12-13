import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gaussian Choquet–Deny on `ℝ` (packet ERG-CD)

Node `LM:lem3.1#choquet-deny` (new node added by route GCR B4 of `planning/PACKETS-LM.md`; blueprint `LM-A` A18). It replaces
the harmonic-indicator step of the source, LM l. 599–606: a measurable `[0,1]`-valued function `p` on `ℝ` that is a.e. invariant
under convolution with every centred Gaussian `N(0,n)`, `n ≥ 1`, is a.e. constant.

Proof. Write `u_n v = ∫ p (v + y) dN(0,n)(y) = ∫ p (√n x) dN(v/√n, 1)(x)`. For `0 ≤ p ≤ 1`,
`|u_n v - u_n w| ≤ ∫ |φ_{v/√n} - φ_{w/√n}|`, where `φ_a` is the `N(a,1)` density, and this tends to `0` by dominated convergence
(envelope `2 e^{1/2} e^{-x²/4}`). Off the null set where `p ≠ u_n` for some `n ≥ 1`, `|p v - p w| ≤ |u_n v - u_n w| → 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace LocalMeasureNonexistence.Ergodic

/-- Envelope of the unit-variance Gaussian densities with mean in `[-1, 1]`. -/
lemma choquetDeny_gaussianPDFReal_le {a : ℝ} (ha : |a| ≤ 1) (x : ℝ) :
    gaussianPDFReal a 1 x ≤ Real.exp (1 / 2) * Real.exp (-(1 / 4) * x ^ 2) := by
  rw [gaussianPDFReal, ← Real.exp_add]
  have h1 : (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    rw [NNReal.coe_one, mul_one]
    apply Real.one_le_sqrt.mpr
    nlinarith [Real.two_le_pi]
  have ha2 : a ^ 2 ≤ 1 := by
    have := sq_abs a ▸ (pow_le_one₀ (abs_nonneg a) ha (n := 2)); linarith
  have h2 : Real.exp (-(x - a) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ Real.exp (1 / 2 + -(1 / 4) * x ^ 2) := by
    apply Real.exp_le_exp.mpr
    rw [NNReal.coe_one, mul_one]
    nlinarith [sq_nonneg (x - 2 * a)]
  calc (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * Real.exp (-(x - a) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
      ≤ 1 * Real.exp (-(x - a) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ ≤ Real.exp (1 / 2 + -(1 / 4) * x ^ 2) := by rw [one_mul]; exact h2

/-- The `L¹` distance between `N(a_n, 1)` and `N(b_n, 1)` densities tends to `0` when `a_n, b_n → 0`. -/
lemma choquetDeny_tendsto_integral_abs_sub {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {a b : ι → ℝ} (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) :
    Tendsto (fun i => ∫ x, |gaussianPDFReal (a i) 1 x - gaussianPDFReal (b i) 1 x|) l (𝓝 0) := by
  have hcont : ∀ x, Continuous fun m : ℝ => gaussianPDFReal m 1 x := by
    intro x; unfold gaussianPDFReal; fun_prop
  have hlim : (∫ x, |gaussianPDFReal 0 1 x - gaussianPDFReal 0 1 x|) = 0 := by simp
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => 2 * (Real.exp (1 / 2) * Real.exp (-(1 / 4) * x ^ 2))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun i =>
      (continuous_abs.measurable.comp
        ((measurable_gaussianPDFReal _ _).sub (measurable_gaussianPDFReal _ _))).aestronglyMeasurable
  · have hA : ∀ᶠ i in l, |a i| ≤ 1 := by
      have := (ha.abs).eventually (ge_mem_nhds (show |(0 : ℝ)| < 1 by simp))
      exact this
    have hB : ∀ᶠ i in l, |b i| ≤ 1 :=
      (hb.abs).eventually (ge_mem_nhds (show |(0 : ℝ)| < 1 by simp))
    filter_upwards [hA, hB] with i hai hbi
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_abs]
    calc |gaussianPDFReal (a i) 1 x - gaussianPDFReal (b i) 1 x|
        ≤ |gaussianPDFReal (a i) 1 x| + |gaussianPDFReal (b i) 1 x| := abs_sub _ _
      _ = gaussianPDFReal (a i) 1 x + gaussianPDFReal (b i) 1 x := by
          rw [abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      _ ≤ _ := by
          have := choquetDeny_gaussianPDFReal_le hai x
          have := choquetDeny_gaussianPDFReal_le hbi x
          linarith
  · exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _).const_mul _
  · refine Eventually.of_forall fun x => ?_
    have h1 := ((hcont x).tendsto 0).comp ha
    have h2 := ((hcont x).tendsto 0).comp hb
    exact (h1.sub h2).abs

/-- Integrals of a `[0,1]`-valued function against two unit-variance Gaussians differ by at most the `L¹` distance of the
densities. -/
lemma choquetDeny_abs_sub_le {h : ℝ → ℝ} (hh : Measurable h) (h01 : ∀ x, h x ∈ Icc (0 : ℝ) 1) (a b : ℝ) :
    |∫ x, h x ∂(gaussianReal a 1) - ∫ x, h x ∂(gaussianReal b 1)| ≤
      ∫ x, |gaussianPDFReal a 1 x - gaussianPDFReal b 1 x| := by
  have hne : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [integral_gaussianReal_eq_integral_smul hne, integral_gaussianReal_eq_integral_smul hne]
  simp only [smul_eq_mul]
  have hbd : ∀ x, ‖h x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h01 x).1]; exact (h01 x).2
  have hint : ∀ c : ℝ, Integrable (fun x => gaussianPDFReal c 1 x * h x) := fun c =>
    (integrable_gaussianPDFReal c 1).mul_bdd hh.aestronglyMeasurable (Eventually.of_forall hbd)
  rw [← integral_sub (hint a) (hint b)]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun x => abs_nonneg _) ?_ (Eventually.of_forall fun x => ?_))
  · exact ((integrable_gaussianPDFReal a 1).sub (integrable_gaussianPDFReal b 1)).abs
  · simp only
    rw [← sub_mul, abs_mul]
    calc |gaussianPDFReal a 1 x - gaussianPDFReal b 1 x| * |h x|
        ≤ |gaussianPDFReal a 1 x - gaussianPDFReal b 1 x| * 1 :=
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hbd x) (abs_nonneg _)
      _ = _ := mul_one _

/-- Rescaling: `∫ p (v + y) dN(0,n)(y) = ∫ p (√n x) dN(v/√n, 1)(x)` for `n ≥ 1`. -/
lemma choquetDeny_integral_eq {p : ℝ → ℝ} (hp : Measurable p) (n : ℕ) (hn : 1 ≤ n) (v : ℝ) :
    ∫ y, p (v + y) ∂(gaussianReal 0 n) =
      ∫ x, p (√(n : ℝ) * x) ∂(gaussianReal (v / √(n : ℝ)) 1) := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have h1 : (gaussianReal 0 n).map (v + ·) = gaussianReal v n := by
    rw [gaussianReal_map_const_add, zero_add]
  have h2 : (gaussianReal (v / √(n : ℝ)) 1).map (√(n : ℝ) * ·) = gaussianReal v n := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · field_simp
    · ext; simp [Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [← integral_map (measurable_const_add v).aemeasurable hp.aestronglyMeasurable, h1, ← h2,
    integral_map (measurable_const_mul _).aemeasurable hp.aestronglyMeasurable]

/-- ERG-CD (A18, node `LM:lem3.1#choquet-deny`, replaces LM l. 599–606): Gaussian Choquet–Deny on `ℝ`. -/
theorem ae_const_of_gaussian_harmonic {p : ℝ → ℝ} (hp : Measurable p) (hp01 : ∀ v, p v ∈ Icc (0 : ℝ) 1)
    (hharm : ∀ n : ℕ, 1 ≤ n → p =ᵐ[volume] fun v => ∫ y, p (v + y) ∂(gaussianReal 0 n)) :
    ∃ q : ℝ, p =ᵐ[volume] fun _ => q := by
  have hall : ∀ᵐ v ∂(volume : Measure ℝ), ∀ n : ℕ, 1 ≤ n → p v = ∫ y, p (v + y) ∂(gaussianReal 0 n) := by
    rw [ae_all_iff]; intro n
    by_cases hn : 1 ≤ n
    · filter_upwards [hharm n hn] with v hv using fun _ => hv
    · exact Eventually.of_forall fun v h => absurd h hn
  -- the key estimate: two good points carry the same value
  have key : ∀ v w : ℝ, (∀ n : ℕ, 1 ≤ n → p v = ∫ y, p (v + y) ∂(gaussianReal 0 n)) →
      (∀ n : ℕ, 1 ≤ n → p w = ∫ y, p (w + y) ∂(gaussianReal 0 n)) → p v = p w := by
    intro v w hv hw
    have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hdiv : ∀ c : ℝ, Tendsto (fun n : ℕ => c / √(n : ℝ)) atTop (𝓝 0) := fun c =>
      tendsto_const_nhds.div_atTop hsq
    have hT := choquetDeny_tendsto_integral_abs_sub (hdiv v) (hdiv w)
    have hle : ∀ᶠ n : ℕ in atTop, |p v - p w| ≤
        ∫ x, |gaussianPDFReal (v / √(n : ℝ)) 1 x - gaussianPDFReal (w / √(n : ℝ)) 1 x| := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hv n hn, hw n hn, choquetDeny_integral_eq hp n hn, choquetDeny_integral_eq hp n hn]
      exact choquetDeny_abs_sub_le (hp.comp (measurable_const_mul _)) (fun x => hp01 _) _ _
    have h0 : |p v - p w| ≤ 0 := ge_of_tendsto hT hle
    have := abs_nonpos_iff.mp h0
    linarith
  obtain ⟨v₀, hv₀⟩ := hall.exists
  exact ⟨p v₀, by filter_upwards [hall] with v hv using key v v₀ hv hv₀⟩

end LocalMeasureNonexistence.Ergodic
