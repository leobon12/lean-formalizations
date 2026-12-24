import AlmostSureLFPP.NeaRad
import AlmostSureLFPP.ExqSup
import AlmostSureLFPP.StatementCutoffs
import LQGMetric.Papers.DFGPS.L2_1PolarSwap
import HigherDimLFPPAS.Gauss.CubeSup

/-!
# J12(b), part 2: a kernel near the heat kernel gives a field near the heat field, on every cell

If `|κ(w) - π⁻¹e^{-|w|²}| ≤ s (1+|w|)^{-4}` then on every cube of size `ε` the fields `h ∗ κ_ε` and `h ∗ p_{ε²/2}` differ by more than `η` with probability `≤ C e^{-cη²/s²}` (`cell_tail`); `c`, `C` are absolute.
By scaling `ε = 1`. There the difference is the limit of the pairings of `h` with small radial test functions (`NeaRad.lean`), and a Gaussian field with small variance and small increments has a small supremum.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF sphereAvg)
open HigherDimLFPP.DGZ (cbox)
open HigherDimLFPP (e₁)
open HigherDimLFPPAS.Gauss (cubeCoordF2b)
open LQGMetric (heatMollify heatTrunc heatKernel)
open LQGMetric.DFGPS (radTrunc radCut)
open AlmostSureLFPP.Exq
open scoped ENNReal

namespace AlmostSureLFPP.Nea

/-- the heat kernel at the cutoff `1`: `p_{1/2}(x) = π⁻¹ e^{-|x|²}` -/
def gam (x : Space 2) : ℝ := Real.pi⁻¹ * Real.exp (-‖x‖ ^ 2)

theorem gam_pos (x : Space 2) : 0 < gam x := by unfold gam; positivity

/-- the Gaussian decays faster than `(1+|x|)^{-5}` -/
theorem gam_le (x : Space 2) : gam x ≤ 120 * Real.exp 2 * ((1 + ‖x‖) ^ 5)⁻¹ := by
  have h0 := norm_nonneg x
  have h1 := Real.pow_div_factorial_le_exp (1 + ‖x‖) (by positivity) 5
  have h2 : Real.exp (-‖x‖ ^ 2) ≤ Real.exp 2 * Real.exp (-(1 + ‖x‖)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (‖x‖ - 1 / 2)])
  have h3 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have h4 : Real.exp (-(1 + ‖x‖)) ≤ 120 * ((1 + ‖x‖) ^ 5)⁻¹ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ (by positivity)] at h1
    simpa [Nat.factorial] using h1
  calc gam x ≤ 1 * (Real.exp 2 * (120 * ((1 + ‖x‖) ^ 5)⁻¹)) := by unfold gam; gcongr; exact h2.trans (by gcongr)
    _ = _ := by ring

theorem heatKernel_eq (z w : ℂ) : heatKernel (1 ^ 2 / 2) z w = gam (iso w - iso z) := by
  rw [heatKernel, gam, ← map_sub, iso.norm_map, norm_sub_rev]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- the approximations of the difference at the point `x` -/
def tst (κ : Mollifier 2) (n : ℕ) (x : Space 2) : Test 2 := mollifierTest κ ⟨1, one_pos⟩ x - push (radTrunc (1 ^ 2 / 2) (iso.symm x) n)

theorem tst_apply (κ : Mollifier 2) (n : ℕ) (x w : Space 2) : tst κ n x w = κ.1 (‖w - x‖ • e₁ 2) - gam (‖w - x‖ • e₁ 2) * radCut n (‖w - x‖ : ℂ) := by
  change mollifierTest κ ⟨1, one_pos⟩ x w - push (radTrunc (1 ^ 2 / 2) (iso.symm x) n) w = _
  rw [mollifierTest_apply, push_apply, LQGMetric.DFGPS.radTrunc_apply, heatKernel_eq, iso.apply_symm_apply, iso.apply_symm_apply, LQGMetric.DFGPS.radCut_radial, ← map_sub, iso.symm.norm_map]
  have e1 : κ.1 ((1 : ℝ)⁻¹ • (x - w)) = κ.1 (‖w - x‖ • e₁ 2) := κ.2.2.1 _ _ (by rw [inv_one, one_smul, norm_smul_e₁ (norm_nonneg _), norm_sub_rev])
  have e2 : gam (w - x) = gam (‖w - x‖ • e₁ 2) := by rw [gam, gam, norm_smul_e₁ (norm_nonneg _)]
  rw [e2, ← e1]
  simp

theorem tst_small {κ : Mollifier 2} {s : ℝ} (hκ : ∀ w, |κ.1 w - gam w| ≤ s * ((1 + ‖w‖) ^ 4)⁻¹) (n : ℕ) : IsSmall (tst κ n) (s + 120 * Real.exp 2 * ((n : ℝ) + 1)⁻¹) := by
  refine ⟨fun x w => ?_, fun w => ?_⟩
  · rw [tst_apply, tst_apply, sub_zero, norm_smul_e₁ (norm_nonneg _)]
  · have hn : ‖‖w‖ • e₁ 2‖ = ‖w‖ := norm_smul_e₁ (norm_nonneg _)
    have h1 := hκ (‖w‖ • e₁ 2)
    have h2 := gam_le (‖w‖ • e₁ 2)
    have h3 := gam_pos (‖w‖ • e₁ 2)
    rw [hn] at h1 h2
    rw [tst_apply, sub_zero]
    set g := gam (‖w‖ • e₁ 2)
    set k := κ.1 (‖w‖ • e₁ 2)
    set q := radCut n (‖w‖ : ℂ) with hq
    have h0 := norm_nonneg w
    have hI := LQGMetric.DFGPS.radCut_mem_Icc n (‖w‖ : ℂ)
    have h4 : g * (1 - q) ≤ 120 * Real.exp 2 * ((n : ℝ) + 1)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹ := by
      by_cases hw : ‖w‖ ≤ (n : ℝ) + 1
      · rw [hq, LQGMetric.DFGPS.radCut_eq_one n (by simpa using hw), sub_self, mul_zero]; positivity
      · push Not at hw
        calc g * (1 - q) ≤ g * 1 := mul_le_mul_of_nonneg_left (by linarith [hI.1]) h3.le
          _ ≤ 120 * Real.exp 2 * ((1 + ‖w‖) ^ 5)⁻¹ := by rw [mul_one]; exact h2
          _ = 120 * Real.exp 2 * (1 + ‖w‖)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹ := by rw [pow_succ (1 + ‖w‖) 4, mul_inv]; ring
          _ ≤ _ := by
            have h6 : (1 + ‖w‖)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) (by linarith)
            gcongr
    have h5 : 0 ≤ g * (1 - q) := mul_nonneg h3.le (by linarith [hI.2])
    calc |k - g * q| = |(k - g) + g * (1 - q)| := by congr 1; ring
      _ ≤ |k - g| + |g * (1 - q)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg h5, add_mul]; exact add_le_add h1 h4

/-- the difference of the fields at scale one -/
def dif (κ : Mollifier 2) (x : Space 2) (g : Distribution 2) : ℝ := mollify κ ⟨1, one_pos⟩ g x - heatMollify 1 (toC g) (iso.symm x)

theorem measurable_dif (κ : Mollifier 2) (x : Space 2) : Measurable (dif κ x) :=
  (HigherDimLQGMetric.measurable_distOn_apply _).sub ((LQGMetric.measurable_heatMollify_left 1 _).comp measurable_toC)

theorem ae_tendsto_dif (κ : Mollifier 2) (x : Space 2) : ∀ᵐ g ∂normLGFLaw 2, Tendsto (fun n => g (tst κ n x)) atTop (𝓝 (dif κ x g)) := by
  have hh := isWholePlaneGFF_toC isNormalizedLGF_id.1
  filter_upwards [hh.ae_tendsto_heatMollify 1 one_ne_zero (iso.symm x), LQGMetric.DFGPS.ae_tendsto_heatTrunc_sub_radTrunc hh (s := 1 ^ 2 / 2) (by norm_num) (iso.symm x)] with g h1 h2
  have h3 := (h1.sub h2).const_sub (mollify κ ⟨1, one_pos⟩ g x)
  rw [sub_zero] at h3
  refine h3.congr fun n => ?_
  rw [tst, map_sub, sub_sub_cancel]
  rfl

theorem ae_continuous_dif (κ : Mollifier 2) : ∀ᵐ g ∂normLGFLaw 2, Continuous fun x => dif κ x g := by
  filter_upwards [(isWholePlaneGFF_toC isNormalizedLGF_id.1).ae_tendstoLocallyUniformly_heatMollify 1 one_ne_zero] with g hg
  exact (continuous_mollify κ _ g).sub (hg.2.comp iso.symm.continuous)

theorem gaussian_dif (κ : Mollifier 2) : IsGaussianProcess (dif κ) (normLGFLaw 2) :=
  LQGMetric.CircleAvgIndep.isGaussianProcess_of_ae_tendsto (Yn := fun n x (g : Distribution 2) => g (tst κ n x)) (fun n => gaussian_apply.1.comp_right (tst κ n)) (fun _ _ => gaussian_apply.2 _)
    (measurable_dif κ) (ae_tendsto_dif κ)

theorem tendsto_sml (A s : ℝ) : Tendsto (fun n : ℕ => A * (s + 120 * Real.exp 2 * ((n : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 (A * s ^ 2)) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 := (((h.const_mul (120 * Real.exp 2)).const_add s).pow 2).const_mul A
  simpa using h1

/-- the moments of the difference -/
theorem moments_dif : ∃ A : ℝ, 0 < A ∧ ∀ (κ : Mollifier 2) (s : ℝ), 0 ≤ s → (∀ w, |κ.1 w - gam w| ≤ s * ((1 + ‖w‖) ^ 4)⁻¹) →
    (∀ x, ∫ g, dif κ x g ∂normLGFLaw 2 = 0) ∧ (∀ x : Space 2, ‖x‖ ≤ 2 → Var[dif κ x; normLGFLaw 2] ≤ A * s ^ 2) ∧
      ∀ x y : Space 2, ∫ g, (dif κ x g - dif κ y g) ^ 2 ∂normLGFLaw 2 ≤ A * s ^ 2 * ‖x - y‖ := by
  obtain ⟨A, hA, H⟩ := exists_moments 2 two_pos.le
  refine ⟨A, hA, fun κ s hs hκ => ?_⟩
  have hG := gaussian_apply.1
  have h1 := fun x => LQGMetric.CircleAvgIndep.gaussian_of_ae_tendsto (Y := fun n (g : Distribution 2) => g (tst κ n x)) (fun n => (hG.comp_right (tst κ n)).hasGaussianLaw_eval x)
    (fun n => gaussian_apply.2 _) (measurable_dif κ x).aemeasurable (ae_tendsto_dif κ x)
  have hs' : ∀ n : ℕ, 0 ≤ s + 120 * Real.exp 2 * ((n : ℝ) + 1)⁻¹ := fun n => by positivity
  have hv : ∀ {Y : Distribution 2 → ℝ}, Measurable Y → ∫ g, Y g ∂normLGFLaw 2 = 0 → Var[Y; normLGFLaw 2] = ∫ g, Y g ^ 2 ∂normLGFLaw 2 := fun hY h => variance_of_integral_eq_zero hY.aemeasurable h
  have hm : ∀ φ : Test 2, Measurable fun g : Distribution 2 => g φ := fun φ => HigherDimLQGMetric.measurable_distOn_apply φ
  refine ⟨fun x => (h1 x).2.1, fun x hx => ?_, fun x y => ?_⟩
  · refine le_of_tendsto_of_tendsto' (h1 x).2.2 (tendsto_sml A s) fun n => ?_
    rw [hv (hm _) (gaussian_apply.2 _)]
    exact (H isNormalizedLGF_id (tst_small hκ n) (hs' n)).1 x hx
  · have h2 := LQGMetric.CircleAvgIndep.gaussian_of_ae_tendsto (Y := fun n (g : Distribution 2) => g (tst κ n x - tst κ n y)) (Z := fun g => dif κ x g - dif κ y g) (P := normLGFLaw 2)
      (fun n => hG.hasGaussianLaw_eval _) (fun n => gaussian_apply.2 _) ((measurable_dif κ x).sub (measurable_dif κ y)).aemeasurable (by
        filter_upwards [ae_tendsto_dif κ x, ae_tendsto_dif κ y] with g a b
        simpa only [map_sub] using a.sub b)
    have h3 := hv (Y := fun g => dif κ x g - dif κ y g) ((measurable_dif κ x).sub (measurable_dif κ y)) h2.2.1
    rw [← h3]
    refine le_of_tendsto_of_tendsto' h2.2.2 ((tendsto_sml A s).mul_const ‖x - y‖) fun n => ?_
    rw [hv (hm _) (gaussian_apply.2 _)]
    simp only [map_sub]
    exact (H isNormalizedLGF_id (tst_small hκ n) (hs' n)).2 x y

/-- the cube `[-1,1]²` -/
def cub (p : Fin 2 → unitInterval) : Space 2 := WithLp.toLp 2 fun i => 2 * (p i : ℝ) - 1

theorem continuous_cub : Continuous cub := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const)

theorem exists_cub {x : Space 2} (hx : x ∈ cbox (0 : Space 2) 1) : ∃ p, cub p = x := by
  have h : ∀ i, |x i| ≤ 1 := fun i => by simpa using hx i
  refine ⟨fun i => ⟨(x i + 1) / 2, by have := abs_le.1 (h i); constructor <;> linarith [this.1, this.2]⟩, ?_⟩
  ext i
  change 2 * ((x i + 1) / 2) - 1 = x i
  ring

theorem norm_le_two_mul {x : Space 2} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, |x i| ≤ M) : ‖x‖ ≤ 2 * M := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 2, M ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    _ ≤ _ := by simp; nlinarith [sq_nonneg M]

theorem norm_cub_le (p : Fin 2 → unitInterval) : ‖cub p‖ ≤ 2 := by
  have := norm_le_two_mul (x := cub p) zero_le_one fun i => by
    change |2 * (p i : ℝ) - 1| ≤ 1
    rw [abs_le]; constructor <;> linarith [(p i).2.1, (p i).2.2]
  linarith

theorem norm_cub_sub_le (p q : Fin 2 → unitInterval) : ‖cub p - cub q‖ ≤ 4 * ‖cubeCoordF2b p - cubeCoordF2b q‖ := by
  have := norm_le_two_mul (x := cub p - cub q) (M := 2 * ‖cubeCoordF2b p - cubeCoordF2b q‖) (by positivity) fun i => by
    change |(2 * (p i : ℝ) - 1) - (2 * (q i : ℝ) - 1)| ≤ _
    have h := norm_le_pi_norm (cubeCoordF2b p - cubeCoordF2b q) i
    rw [show (2 * (p i : ℝ) - 1) - (2 * (q i : ℝ) - 1) = 2 * ((p i : ℝ) - q i) by ring, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left h two_pos.le
  linarith

/-- **The tail at scale one.** -/
theorem unit_tail : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (κ : Mollifier 2) (s : ℝ), 0 < s → (∀ w, |κ.1 w - gam w| ≤ s * ((1 + ‖w‖) ^ 4)⁻¹) → ∀ η : ℝ, 0 < η →
    normLGFLaw 2 {g | ∃ x ∈ cbox (0 : Space 2) 1, η < |dif κ x g|} ≤ ENNReal.ofReal (C * Real.exp (-(c * η ^ 2 / s ^ 2))) := by
  obtain ⟨A, hA, H⟩ := moments_dif
  refine ⟨1 / (16 * A), 2 * Real.exp 3000, by positivity, by positivity, fun κ s hs hκ η hη => ?_⟩
  obtain ⟨m0, m1, m2⟩ := H κ s hs.le hκ
  set V : ℝ := 4 * A * s ^ 2 with hV
  have hV0 : 0 < V := by positivity
  have hsV : √V ^ 2 = V := Real.sq_sqrt hV0.le
  have hc := ae_continuous_dif κ
  have ht := HigherDimLFPPAS.Gauss.cube_sup_tail_F2b (X := fun p => dif κ (cub p)) (σ := √V) ((gaussian_dif κ).comp_right cub) (fun p => m0 _) (hc.mono fun g hg => hg.comp continuous_cub) (Real.sqrt_nonneg V)
    (fun p q => by
      rw [hsV]
      refine (m2 _ _).trans ?_
      calc A * s ^ 2 * ‖cub p - cub q‖ ≤ A * s ^ 2 * (4 * ‖cubeCoordF2b p - cubeCoordF2b q‖) := mul_le_mul_of_nonneg_left (norm_cub_sub_le p q) (by positivity)
        _ = _ := by rw [hV]; ring)
    (fun p => by rw [hsV]; exact (m1 _ (norm_cub_le p)).trans (by rw [hV]; nlinarith [mul_pos hA (pow_pos hs 2)])) hη.le
  have e1 : (20 * √5 * √V * √(((2 : ℕ) + 1 : ℝ) * 1)) ^ 2 / (2 * √V ^ 2) = 3000 := by
    have h5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hm : √(((2 : ℕ) + 1 : ℝ) * 1) ^ 2 = 3 := by rw [mul_one]; rw [Real.sq_sqrt (by positivity)]; norm_num
    rw [mul_pow, mul_pow, mul_pow, h5, hm, hsV]; field_simp; norm_num
  have e2 : -η ^ 2 / (2 * (2 * √V ^ 2)) = -(1 / (16 * A) * η ^ 2 / s ^ 2) := by rw [hsV, hV]; field_simp; ring
  rw [e1, e2] at ht
  calc _ ≤ normLGFLaw 2 {g | η ≤ ⨆ p, |dif κ (cub p) g|} := by
        refine measure_mono_ae ?_
        filter_upwards [hc] with g hg
        rintro ⟨x, hx, hl⟩
        obtain ⟨p, rfl⟩ := exists_cub hx
        exact hl.le.trans (le_ciSup (f := fun p => |dif κ (cub p) g|) (isCompact_range (hg.comp continuous_cub).abs).bddAbove p)
    _ = ENNReal.ofReal ((normLGFLaw 2).real {g | η ≤ ⨆ p, |dif κ (cub p) g|}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal ht

/-- the heat versions are the pathwise heat mollification -/
theorem ae_heat_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution 2} {X : Scale → Ω → C(Space 2, ℝ)} (hh : IsNormalizedLGF h P) (hX : IsHeatConvolution P h X) (ε : Scale) :
    ∀ᵐ ω ∂P, ∀ x, X ε ω x = heatMollify ε.1 (toC (h ω)) (iso.symm x) := by
  have hg := isWholePlaneGFF_toC hh.1
  filter_upwards [ae_all_iff.2 fun n => hX.version ε (denseSeq ℂ n), hg.ae_tendstoLocallyUniformly_heatMollify ε.1 ε.2.ne'] with ω h1 h2
  have h3 : (fun z : ℂ => X ε ω (iso z)) = heatMollify ε.1 (toC (h ω)) := by
    refine Continuous.ext_on (denseRange_denseSeq ℂ) ((X ε ω).continuous.comp iso.continuous) h2.2 ?_
    rintro _ ⟨n, rfl⟩
    exact tendsto_nhds_unique (h1 n) ((tendstoLocallyUniformlyOn_univ.2 h2.1).tendsto_at (mem_univ _))
  intro x
  rw [← h3]; simp

/-- **The tail on every cell.** -/
theorem cell_tail : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (κ : Mollifier 2) (s : ℝ), 0 < s → (∀ w, |κ.1 w - gam w| ≤ s * ((1 + ‖w‖) ^ 4)⁻¹) → ∀ η : ℝ, 0 < η →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (X : Scale → Ω → C(Space 2, ℝ)), IsNormalizedLGF h P → IsHeatConvolution P h X →
      ∀ (ε : Scale) (y : Space 2), P {ω | ∃ x ∈ cbox y ε.1, η < |mollify κ ε (h ω) x - X ε ω x|} ≤ ENNReal.ofReal (C * Real.exp (-(c * η ^ 2 / s ^ 2))) := by
  obtain ⟨c, C, hc, hC, H⟩ := unit_tail
  refine ⟨c, C, hc, hC, fun κ s hs hκ η hη Ω _ P _ h X hh hX ε y => ?_⟩
  have hε := ε.2
  let E : Set (Distribution 2) := {g | ∃ x ∈ cbox y ε.1, η < |mollify κ ε g x - heatMollify ε.1 (toC g) (iso.symm x)|}
  have h1 : P {ω | ∃ x ∈ cbox y ε.1, η < |mollify κ ε (h ω) x - X ε ω x|} ≤ P (h ⁻¹' E) := by
    refine measure_mono_ae ?_
    filter_upwards [ae_heat_eq hh hX ε] with ω hω
    rintro ⟨x, hx, hl⟩
    exact ⟨x, hx, by rwa [← hω x]⟩
  have h2 : P (h ⁻¹' E) ≤ normLGFLaw 2 E := by
    rw [← map_normLGF hh]
    exact Measure.le_map_apply hh.1.measurable.aemeasurable E
  refine h1.trans (h2.trans (le_trans ?_ ((prob_resc_le hε y _).trans (H κ s hs hκ η hη))))
  refine measure_mono_ae ?_
  filter_upwards [heat_resc hε hε y] with g hg
  rintro ⟨x, hx, hl⟩
  have e : ε.1 • (ε.1⁻¹ • (x - y)) + y = x := by rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul, sub_add_cancel]
  refine ⟨ε.1⁻¹ • (x - y), fun i => ?_, ?_⟩
  · have := hx i
    change |ε.1⁻¹ * (x i - y i) - 0| ≤ 1
    rw [sub_zero, abs_mul, abs_of_pos (inv_pos.2 hε), inv_mul_le_iff₀ hε, mul_one]
    exact this
  · have a1 := mollify_resc κ ε ε y (ε.1⁻¹ • (x - y)) g
    rw [e, show S11.divScale ε ε = ⟨1, one_pos⟩ from Subtype.ext (div_self hε.ne')] at a1
    have a2 := hg (iso.symm (ε.1⁻¹ • (x - y)))
    have e2 : iso.symm y + ε.1 * iso.symm (ε.1⁻¹ • (x - y)) = iso.symm x := by
      conv_rhs => rw [← e]
      rw [map_add, map_smul iso.symm ε.1, Complex.real_smul, add_comm]
    rw [e2, div_self hε.ne'] at a2
    rw [a1, a2] at hl
    simpa only [dif, add_sub_add_right_eq_sub] using hl

end AlmostSureLFPP.Nea
