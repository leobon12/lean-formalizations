import PositiveQMetric.S05.FieldSplit
import PositiveQMetric.S05.B_ShellOscillation

/-!
# Coarse shell comparison for the actual convolution field (second prover)

Discharges `CoarseShellOscillationInput` (producing step SV-02.6, (2.13)–(2.14) with the
convolution comparison of paper text lines 1256–1258) for the F-0 stationary convolution
model of PR-SV-05 (`FieldSplit.lean`): `X_n = H_{0,∞} * ρ_(2^-n)` (`convField`), coarse field
`G_(k,n) = H_k * ρ_(2^-n)` (`convCoarse`), and the barrier field is the sharp `H_k`.

The source's argument, made literal: the mollifier is nonnegative with unit mass and support
in `ball(0, R_ρ)`, so `G_(k,n)(y)` is at least the infimum of `H_k` over
`closedBall(y, R_ρ 2^-n)`, and since `n ≥ k` that ball lies in `cbox x ((a + R_ρ) 2^-k)` for
`y ∈ cbox x (a 2^-k)`. On E-21's polynomial oscillation event (2.14) for the SHARP field,
`H_k ≥ H_k(x) - γk` there. Hence no estimate of the convolution field itself (E-21's
conditional kernel bounds P1–P3) is needed for this input.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal

namespace PositiveQMetric

/-- A compactly supported function vanishes outside some fixed radius (local copy of
PR-SV-05's `exists_support_radius`, so that this file does not import `FieldLocality`, whose
`wnsNoiseSpace_mono` clashes with `S03.SourceBridge`). -/
theorem B_exists_support_radius {d : ℕ} {f : Space d → ℝ} (hf : HasCompactSupport f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ v : Space d, R ≤ ‖v‖ → f v = 0 := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0 + 1, by positivity, fun v hv => image_eq_zero_of_notMem_tsupport
    (fun hmem => ?_)⟩
  have h := hR hmem
  rw [mem_closedBall, dist_zero_right] at h
  linarith [le_max_left R 0]

/-- The mollifier test function at `x` is supported within `R_ρ ε` of `x` (local copy of
PR-SV-05's `tsupport_mollifierTest_subset`). -/
theorem B_tsupport_mollifierTest_subset {d : ℕ} (ρ : Mollifier d) (ε : Scale) (x : Space d)
    {Rρ : ℝ} (hRρ : ∀ v, Rρ ≤ ‖v‖ → ρ.1 v = 0) :
    tsupport (mollifierTest ρ ε x : Space d → ℝ) ⊆ closedBall x (Rρ * ε.1) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  by_contra hfar
  push Not at hfar
  apply hy
  change mollifierAt ρ ε (x - y) = 0
  unfold mollifierAt
  rw [hRρ, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ε.2, inv_mul_eq_div,
    le_div_iff₀ ε.2]
  linarith

/-- A mollification is at least the infimum of the function over the mollifier's support. -/
theorem B_le_integral_mollifierTest_mul {d : ℕ} (ρ : Mollifier d) (ε : Scale) (x : Space d)
    {f : Space d → ℝ} (hf : Continuous f) {Rρ : ℝ} (hRρ : ∀ v, Rρ ≤ ‖v‖ → ρ.1 v = 0)
    {m : ℝ} (hm : ∀ u ∈ closedBall x (Rρ * ε.1), m ≤ f u) :
    m ≤ ∫ u, mollifierTest ρ ε x u * f u := by
  have hφc : Continuous (mollifierTest ρ ε x : Space d → ℝ) := (mollifierTest ρ ε x).continuous
  have hφs : HasCompactSupport (mollifierTest ρ ε x : Space d → ℝ) :=
    (mollifierTest ρ ε x).hasCompactSupport
  have hint1 : Integrable (fun u => mollifierTest ρ ε x u * f u) :=
    (hφc.mul hf).integrable_of_hasCompactSupport (hφs.mul_right)
  have hint2 : Integrable (fun u => mollifierTest ρ ε x u * m) :=
    (hφc.mul continuous_const).integrable_of_hasCompactSupport (hφs.mul_right)
  have hmass : ∫ u, mollifierTest ρ ε x u * m = m := by
    rw [integral_mul_const, integral_mollifierTest, one_mul]
  rw [← hmass]
  refine integral_mono hint2 hint1 fun u => ?_
  by_cases hu : u ∈ tsupport (mollifierTest ρ ε x : Space d → ℝ)
  · exact mul_le_mul_of_nonneg_left (hm u (B_tsupport_mollifierTest_subset ρ ε x hRρ hu))
      (mollifierTest_nonneg ρ ε x u)
  · rw [image_eq_zero_of_notMem_tsupport hu, zero_mul, zero_mul]

/-- **`CoarseShellOscillationInput` for the convolution model** (`G_(k,n) = H_k * ρ_(2^-n)`). -/
theorem coarseShellOscillation_conv {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (ρ : Mollifier d) (Hk : ℕ → Space d → Ω → ℝ)
    (hH : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (Hk k))
    (Kc : Set (Space d)) {RK : ℝ} (hRK : 0 ≤ RK) (hKc : Kc ⊆ HigherDimLFPP.DGZ.cbox 0 RK)
    {a Rt At : ℝ} (ha : 0 ≤ a) (hRt : 0 ≤ Rt) (hAt : 0 ≤ At)
    (Tpoly : ℕ → Space d → Set (Space d))
    (hT : ∀ k x, Tpoly k x ⊆ HigherDimLFPP.DGZ.cbox x (Rt * (1 + (k : ℝ)) ^ At * rscale k)) :
    CoarseShellOscillationInput P Hk (convCoarse ρ Hk hH) Kc a Tpoly := by
  intro γ hγ
  have hL0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨Rρ, hRρ0, hRρ⟩ := B_exists_support_radius ρ.1.hasCompactSupport
  set R := a + Rρ + Rt with hR
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨C, c, hC, hc, hev⟩ := sharp_field_polynomial_oscillation_tail K.2
    (R := R) (S := RK) (A := At) (δ := γ) hR0 hRK hAt hγ 0
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  set k₀ : ℕ := ⌈M₀⌉₊ with hk₀
  set C' := C + Real.exp (c * (k₀ : ℝ) ^ 2 / Real.log 2) with hC'
  have hC'0 : 0 < C' := by positivity
  refine ⟨C', c, hC'0, hc, fun k n hkn => ?_⟩
  set r := R * ((1 + (k : ℝ)) ^ At * (2 : ℝ) ^ (-(k : ℝ))) with hr
  set Bad := {ω | ∃ x ∈ HigherDimLFPP.Osc.box 0 RK,
      ∃ z ∈ HigherDimLFPP.Osc.box x r, ∃ w ∈ HigherDimLFPP.Osc.box x r,
      γ * (k : ℝ) < |Hk k z ω - Hk k w ω|} with hBad
  have hrscale : rscale k = (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [rscale, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  have hpow1 : 1 ≤ (1 + (k : ℝ)) ^ At :=
    Real.one_le_rpow (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith) hAt
  have h2pos : 0 < (2 : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hscale_le : (dyadicScale (n : ℝ≥0)).1 ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
    simp only [dyadicScale, NNReal.coe_natCast]
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  -- any radius `s ≤ R` times the polynomial scale is inside the oscillation box
  have hbox : ∀ s : ℝ, 0 ≤ s → s ≤ R → ∀ x y : Space d,
      y ∈ HigherDimLFPP.DGZ.cbox x (s * (2 : ℝ) ^ (-(k : ℝ))) → y ∈ HigherDimLFPP.Osc.box x r := by
    intro s hs hsR x y hy i
    refine (hy i).trans ?_
    rw [hr]
    calc s * (2 : ℝ) ^ (-(k : ℝ)) ≤ R * (2 : ℝ) ^ (-(k : ℝ)) :=
          mul_le_mul_of_nonneg_right hsR h2pos.le
      _ ≤ R * ((1 + (k : ℝ)) ^ At * (2 : ℝ) ^ (-(k : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hR0
          exact le_mul_of_one_le_left h2pos.le hpow1
  by_cases hk : M₀ ≤ (k : ℝ)
  · refine ⟨(toMeasurable P Bad)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
    · rw [compl_compl, measureReal_def, measure_toMeasurable]
      have hBn : HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ) ^ (-(k : ℝ))) 1 (Hk k) := by
        have h := hH k
        simp only [IsSharpVersion, dyadicScale, NNReal.coe_natCast] at h
        exact h
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((hM₀ k hk hW hBn).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [hC']
      linarith [Real.exp_pos (c * (k₀ : ℝ) ^ 2 / Real.log 2)]
    · intro ω hω x hx
      have hnot : ω ∉ Bad := fun h => hω (subset_toMeasurable P Bad h)
      simp only [hBad, mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
      have hxbox : x ∈ HigherDimLFPP.Osc.box 0 RK := hKc hx
      have hself : x ∈ HigherDimLFPP.Osc.box x r := by
        intro i
        simp only [sub_self, abs_zero]
        positivity
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · -- the mollified coarse field at `y` is at least `H_k(x) - γk`
        show Hk k x ω - γ * k ≤ coarseMollification ρ (n : ℝ≥0) (coarseCont Hk hH k ω) y
        rw [coarseMollification_eq_integral]
        refine B_le_integral_mollifierTest_mul ρ _ y ((hH k).continuous ω) hRρ fun u hu => ?_
        have hub : u ∈ HigherDimLFPP.Osc.box x r := by
          apply hbox (a + Rρ) (by positivity) (by rw [hR]; linarith) x u
          intro i
          have h1 : |u i - y i| ≤ ‖u - y‖ := by
            have := PiLp.norm_apply_le (u - y) i
            rwa [PiLp.sub_apply, Real.norm_eq_abs] at this
          have h2 : ‖u - y‖ ≤ Rρ * (2 : ℝ) ^ (-(k : ℝ)) := by
            rw [mem_closedBall, dist_eq_norm] at hu
            exact hu.trans (mul_le_mul_of_nonneg_left hscale_le hRρ0)
          have h3 : |y i - x i| ≤ a * rscale k := hy i
          rw [hrscale] at h3
          calc |u i - x i| ≤ |u i - y i| + |y i - x i| := abs_sub_le _ _ _
            _ ≤ Rρ * (2 : ℝ) ^ (-(k : ℝ)) + a * (2 : ℝ) ^ (-(k : ℝ)) := by linarith
            _ = (a + Rρ) * (2 : ℝ) ^ (-(k : ℝ)) := by ring
        have h := hnot x hxbox u hub x hself
        have := neg_abs_le (Hk k u ω - Hk k x ω)
        show Hk k x ω - γ * k ≤ (coarseCont Hk hH k ω) u
        simp only [coarseCont, ContinuousMap.coe_mk]
        linarith
      · have hyb : y ∈ HigherDimLFPP.Osc.box x r := by
          intro i
          refine (hT k x hy i).trans ?_
          rw [hrscale, hr]
          have : Rt ≤ R := by rw [hR]; linarith
          have h1 : 0 ≤ (1 + (k : ℝ)) ^ At * (2 : ℝ) ^ (-(k : ℝ)) := by positivity
          calc Rt * (1 + (k : ℝ)) ^ At * (2 : ℝ) ^ (-(k : ℝ))
              = Rt * ((1 + (k : ℝ)) ^ At * (2 : ℝ) ^ (-(k : ℝ))) := by ring
            _ ≤ R * ((1 + (k : ℝ)) ^ At * (2 : ℝ) ^ (-(k : ℝ))) :=
                mul_le_mul_of_nonneg_right this h1
        exact hnot x hxbox y hyb x hself
  · refine ⟨∅, MeasurableSet.empty, ?_, fun ω hω => by simp at hω⟩
    rw [compl_empty, probReal_univ]
    have hkk : (k : ℝ) ≤ k₀ := by
      have := Nat.le_ceil M₀
      push Not at hk
      exact_mod_cast (show (k : ℝ) ≤ (k₀ : ℝ) by rw [hk₀]; linarith)
    have hlog : Real.log 2 ≤ Real.log ((k : ℝ) + 2) :=
      Real.log_le_log (by norm_num) (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith)
    have hq : c * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2) ≤ c * (k₀ : ℝ) ^ 2 / Real.log 2 := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      calc c * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2) ≤ c * (k : ℝ) ^ 2 / Real.log 2 :=
            div_le_div_of_nonneg_left (by positivity) hL0 hlog
        _ ≤ c * (k₀ : ℝ) ^ 2 / Real.log 2 := by
            apply div_le_div_of_nonneg_right _ hL0.le
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk0 hkk 2) hc.le
    have hexp : 1 ≤ Real.exp (c * (k₀ : ℝ) ^ 2 / Real.log 2) *
        Real.exp (-c * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      rw [neg_mul, neg_div]
      linarith
    calc (1 : ℝ) ≤ Real.exp (c * (k₀ : ℝ) ^ 2 / Real.log 2) *
          Real.exp (-c * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) := hexp
      _ ≤ C' * Real.exp (-c * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          rw [hC']
          linarith

end PositiveQMetric

#print axioms PositiveQMetric.B_le_integral_mollifierTest_mul
#print axioms PositiveQMetric.coarseShellOscillation_conv
