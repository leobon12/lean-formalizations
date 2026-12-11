import LBMHigherDim.Cone.RadialTwo
import GMCTilings.Forgetting.Tail
import Mathlib

/-!
# Forgetting of the height (blueprint L5, Lemma 6.6 with `m = 0`, `𝓗 = 𝒢₀`, deterministic heights; Remark L5.14)

For a deterministic height `c`, the laws of `(S_{u+s} + c)_{s ≥ 0}` and `(S_{u+s})_{s ≥ 0}` under the radial law `lgfRadialLaw d`
are close in total variation for large `u`, uniformly in `|c| ≤ N`:
* `d ≥ 3` (every parity): GMCTilings' full-future forgetting `Forgetting.tv_future` with past difference `η = 0` and height
  difference `c₁ − c₂`, after conditioning on the past `stopAt 0` (`Forgetting.measure_inter_stopAt`), with `S = maPath d W`;
* `d = 2`: `S` is the two-sided Brownian motion and `S + c = W + H` on `[u, ∞)` for the smooth step `H = c χ(·/u)`, so
  GMCTilings' Cameron–Martin bound `Forgetting.tv_shift` applies, with energy `≤ cChi 1² c² / (3u)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open GMCTilings GMCTilings.Forgetting

variable {d : ℕ}

/-- From a bound on the difference of the real parts to a one-sided bound in `ℝ≥0∞`. -/
lemma le_add_ofReal_of_abs_toReal_sub_le {a b : ℝ≥0∞} {δ : ℝ} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : |a.toReal - b.toReal| ≤ δ) : a ≤ b + ENNReal.ofReal δ := by
  have h0 : 0 ≤ δ := (abs_nonneg _).trans h
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_add ENNReal.toReal_nonneg h0]
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 h).2])

/-- The zero past path. -/
lemma isPast_zero : IsPast (fun _ : ℝ => (0 : ℝ)) :=
  ⟨continuous_const, by simp⟩

lemma pastNorm_zero : pastNorm (fun _ : ℝ => (0 : ℝ)) = 0 := by simp [pastNorm]

/-- The height functional of the state at time `0`: `m_c(π)(s) = S_d(π)_0 + c + hgt + M(u + s)`. -/
noncomputable def heightFun (d : ℕ) (u c : ℝ) (pa : C(ℝ, ℝ)) (s : ℝ≥0) : ℝ :=
  Sd d pa 0 + c + hgt d 0 pa 0 + Mt d pa 0 (u + s)

/-- The future of `S = maPath d (glue 0 π y)` after `u`, in the form of `tv_future`. -/
lemma maPath_glue_zero (hd : 3 ≤ d) {u : ℝ} (hu : 0 ≤ u) {pa y : C(ℝ, ℝ)} (hpa : IsStopped 0 pa) (hy : IsFlat y)
    (hpaG : PolyGrowth pa) (hyG : PolyGrowth y) (c : ℝ) (s : ℝ≥0) :
    maPath d (glue 0 pa y) (u + s) + c = heightFun d u c pa s + Lam d (u + s) y := by
  have h1 := maPath_glue_eq hd le_rfl hpa hy hpaG hyG (t := 0) (T := u) le_rfl (by linarith) s
  simp only [sub_zero, neg_zero] at h1
  have h2 : maPath d (glue 0 pa y) 0 = Sd d pa 0 := by
    rw [maPath_apply hd (polyGrowth_glue hpaG hyG 0)]
    refine Sd_congr_past le_rfl (fun x hx => ?_) le_rfl
    show pa x + y (x - 0) = pa x
    rw [hy _ (by linarith), add_zero]
  rw [h2] at h1
  have h3 : futG d 0 0 u pa y s = hgt d 0 pa 0 + Mt d pa 0 (u + s) + Lam d (u + s) y := rfl
  rw [heightFun]
  linarith

/-- **Height forgetting, `d ≥ 3`.** -/
theorem abs_real_height_sub_le_three (hd : 3 ≤ d) {u : ℝ} (hu : 3 ≤ u) (c₁ c₂ : ℝ) {A : Set (ℝ≥0 → ℝ)}
    (hA : MeasurableSet A) :
    |twoSidedWienerLaw.real {ω | (fun s : ℝ≥0 => maPath d ω (u + s) + c₁) ∈ A} -
      twoSidedWienerLaw.real {ω | (fun s : ℝ≥0 => maPath d ω (u + s) + c₂) ∈ A}| ≤ Delta d u |c₁ - c₂| := by
  have hu0 : 0 ≤ u := by linarith
  have hE : ∀ c : ℝ, MeasurableSet {ω : C(ℝ, ℝ) | (fun s : ℝ≥0 => maPath d ω (u + s) + c) ∈ A} := fun c =>
    (measurable_pi_iff.2 fun s => ((continuous_eval_const _).measurable.comp (measurable_maPath d)).add_const c) hA
  have hF : ∀ (c : ℝ) (pa : C(ℝ, ℝ)),
      MeasurableSet {y : C(ℝ, ℝ) | (fun s : ℝ≥0 => heightFun d u c pa s + Lam d (u + s) y) ∈ A} := fun c pa =>
    (measurable_pi_iff.2 fun s => (measurable_Lam _).const_add _) hA
  -- the conditional representation
  have key : ∀ c : ℝ, twoSidedWienerLaw {ω | (fun s : ℝ≥0 => maPath d ω (u + s) + c) ∈ A} =
      ∫⁻ pa, twoSidedWienerLaw {ω | (fun s : ℝ≥0 => heightFun d u c pa s + Lam d (u + s) (futAt 0 ω)) ∈ A} ∂muP 0 := by
    intro c
    have := measure_inter_stopAt le_rfl (hE c) (MeasurableSet.univ (α := C(ℝ, ℝ)))
    rw [preimage_univ, inter_univ, Measure.restrict_univ] at this
    rw [this]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_muP 0] with pa hpa
    have e1 : muF 0 {y | (fun s : ℝ≥0 => maPath d (glue 0 pa y) (u + s) + c) ∈ A} =
        muF 0 {y | (fun s : ℝ≥0 => heightFun d u c pa s + Lam d (u + s) y) ∈ A} := by
      refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
      filter_upwards [ae_muF 0] with y hy
      show (fun s : ℝ≥0 => maPath d (glue 0 pa y) (u + s) + c) ∈ A ↔ _
      have : (fun s : ℝ≥0 => maPath d (glue 0 pa y) (u + s) + c) =
          fun s : ℝ≥0 => heightFun d u c pa s + Lam d (u + s) y := funext fun s =>
        maPath_glue_zero hd hu0 hpa.1 hy.1 hpa.2 hy.2 c s
      rw [this]
    show muF 0 {y | (fun s : ℝ≥0 => maPath d (glue 0 pa y) (u + s) + c) ∈ A} = _
    rw [e1, muF, Measure.map_apply (measurable_futAt 0) (hF c pa)]
    rfl
  have hpt : ∀ pa : C(ℝ, ℝ),
      |twoSidedWienerLaw.real {ω | (fun s : ℝ≥0 => heightFun d u c₁ pa s + Lam d (u + s) (futAt 0 ω)) ∈ A} -
        twoSidedWienerLaw.real {ω | (fun s : ℝ≥0 => heightFun d u c₂ pa s + Lam d (u + s) (futAt 0 ω)) ∈ A}| ≤
        Delta d u |c₁ - c₂| := fun pa => by
    have := tv_future hd (isFutBM_W2 0) hu (c₁ - c₂) isPast_zero (heightFun d u c₁ pa) (heightFun d u c₂ pa)
      (fun s => by simp only [heightFun, mul_zero, integral_zero]; ring) hA
    rwa [pastNorm_zero, add_zero] at this
  have hone : ∀ {c c' : ℝ}, (∀ pa : C(ℝ, ℝ),
      |twoSidedWienerLaw.real {ω | (fun s : ℝ≥0 => heightFun d u c pa s + Lam d (u + s) (futAt 0 ω)) ∈ A} -
        twoSidedWienerLaw.real {ω | (fun s : ℝ≥0 => heightFun d u c' pa s + Lam d (u + s) (futAt 0 ω)) ∈ A}| ≤
        Delta d u |c₁ - c₂|) →
      twoSidedWienerLaw {ω | (fun s : ℝ≥0 => maPath d ω (u + s) + c) ∈ A} ≤
        twoSidedWienerLaw {ω | (fun s : ℝ≥0 => maPath d ω (u + s) + c') ∈ A} +
          ENNReal.ofReal (Delta d u |c₁ - c₂|) := by
    intro c c' h
    rw [key c, key c']
    calc ∫⁻ pa, twoSidedWienerLaw {ω | (fun s : ℝ≥0 => heightFun d u c pa s + Lam d (u + s) (futAt 0 ω)) ∈ A} ∂muP 0
        ≤ ∫⁻ pa, (twoSidedWienerLaw {ω | (fun s : ℝ≥0 => heightFun d u c' pa s + Lam d (u + s) (futAt 0 ω)) ∈ A} +
            ENNReal.ofReal (Delta d u |c₁ - c₂|)) ∂muP 0 :=
          lintegral_mono fun pa => le_add_ofReal_of_abs_toReal_sub_le (measure_ne_top _ _) (measure_ne_top _ _) (h pa)
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have h1 := hone hpt
  have h2 := hone (c := c₂) (c' := c₁) fun pa => by rw [abs_sub_comm]; exact hpt pa
  exact Cone.toReal_abs_sub_le (Delta_nonneg _ _ _) (measure_ne_top _ _) (measure_ne_top _ _) h1 h2

/-! ### `d = 2`: Cameron–Martin for the smooth step `c χ(·/u)` -/

/-- The smooth step `c χ(·/u)` and its derivatives form a `DSeq`. -/
lemma dSeq_constSeq {u : ℝ} (hu : 0 < u) (c : ℝ) : DSeq (constSeq c u) where
  hasDeriv i w := hasDerivAt_constSeq c u i w
  zero i w hw := by
    have : w / u ≤ 1 / 3 := (div_nonpos_of_nonpos_of_nonneg hw hu.le).trans (by norm_num)
    simp [constSeq, chiD_of_le i this]

lemma expDecay_constSeq {u : ℝ} (hu : 3 ≤ u) (c : ℝ) {i : ℕ} (hi : 1 ≤ i) : ExpDecay (constSeq c u i) := by
  have hc : 0 ≤ cChi i * (|c| / u) := mul_nonneg (cChi_nonneg i) (div_nonneg (abs_nonneg c) (by linarith))
  refine ⟨cChi i * (|c| / u) * Real.exp (4 * u / 3), fun s => ?_⟩
  have h := abs_constSeq_le hu c hi s
  by_cases hs : s ∈ Icc (u / 3) (2 * u / 3)
  · rw [indicator_of_mem hs] at h
    refine h.trans ?_
    have : 1 ≤ Real.exp (4 * u / 3) * Real.exp (-2 * s) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hs.2])
    calc cChi i * (|c| / u) = cChi i * (|c| / u) * 1 := (mul_one _).symm
      _ ≤ cChi i * (|c| / u) * (Real.exp (4 * u / 3) * Real.exp (-2 * s)) := mul_le_mul_of_nonneg_left this hc
      _ = _ := by ring
  · rw [indicator_of_notMem hs, mul_zero] at h
    refine h.trans ?_
    positivity

/-- The energy of the smooth step: `∫_0^∞ (c χ(·/u))'² ≤ cChi 1² c² / (3u)`. -/
lemma integral_constSeq_sq_le {u : ℝ} (hu : 3 ≤ u) (c : ℝ) :
    ∫ s in Ioi 0, constSeq c u 1 s ^ 2 ≤ cChi 1 ^ 2 * c ^ 2 / (3 * u) := by
  have hu0 : 0 < u := by linarith
  set g : ℝ → ℝ := (Icc (u / 3) (2 * u / 3)).indicator (fun _ => (cChi 1 * (|c| / u)) ^ 2) with hg
  have hgi : Integrable g := by
    rw [hg, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp)
  have hle : ∀ s, constSeq c u 1 s ^ 2 ≤ g s := fun s => by
    have h := abs_constSeq_le hu c le_rfl s
    rw [← sq_abs]
    by_cases hs : s ∈ Icc (u / 3) (2 * u / 3)
    · rw [hg, indicator_of_mem hs]
      rw [indicator_of_mem hs] at h
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    · rw [hg, indicator_of_notMem hs]
      rw [indicator_of_notMem hs, mul_zero] at h
      have : |constSeq c u 1 s| = 0 := le_antisymm h (abs_nonneg _)
      rw [this]; norm_num
  have hg0 : ∀ s, 0 ≤ g s := fun s => (sq_nonneg _).trans (hle s)
  calc ∫ s in Ioi 0, constSeq c u 1 s ^ 2 ≤ ∫ s in Ioi 0, g s :=
        integral_mono_of_nonneg (ae_of_all _ fun s => sq_nonneg _) hgi.integrableOn (ae_of_all _ hle)
    _ ≤ ∫ s, g s := setIntegral_le_integral hgi (ae_of_all _ hg0)
    _ = cChi 1 ^ 2 * c ^ 2 / (3 * u) := by
        rw [hg, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le (by linarith),
          smul_eq_mul, mul_pow, div_pow, sq_abs]
        field_simp
        ring

/-- **Height forgetting, `d = 2`** (the radial law is the two-sided Wiener law). -/
theorem abs_real_height_sub_le_two {u : ℝ} (hu : 3 ≤ u) (c : ℝ) {A : Set (ℝ≥0 → ℝ)} (hA : MeasurableSet A) :
    |twoSidedWienerLaw.real {ω | (fun s : ℝ≥0 => ω (u + s) + c) ∈ A} -
      twoSidedWienerLaw.real {ω | (fun s : ℝ≥0 => ω (u + s)) ∈ A}| ≤
      Real.sqrt (Real.exp (cChi 1 ^ 2 * c ^ 2 / (3 * u)) - 1) := by
  have hu0 : 0 < u := by linarith
  have hG := dSeq_constSeq hu0 c
  set B' : Set C(ℝ, ℝ) := {S | (fun s : ℝ≥0 => S (u + s)) ∈ A} with hB'def
  have hB' : MeasurableSet B' := (measurable_pi_iff.2 fun s => (continuous_eval_const _).measurable) hA
  have hC : ∀ x, |constSeq c u 0 x| ≤ |c| * cChi 0 := fun x => by
    simp only [constSeq, pow_zero, mul_one, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_chiD_le 0 _) (abs_nonneg c)
  have key := tv_shift (isFutBM_W2 0) hG (expDecay_constSeq hu c le_rfl) (expDecay_constSeq hu c one_le_two) hC hB'
  have hfut : ∀ ω : C(ℝ, ℝ), ω 0 = 0 → ∀ s : ℝ≥0, futAt 0 ω (u + s) = ω (u + s) := fun ω h0 s => by
    have hs : 0 ≤ u + s := by positivity
    show ω (0 + max (u + s) 0) - ω 0 = ω (u + s)
    rw [max_eq_left hs, zero_add, h0, sub_zero]
  have hstep : ∀ s : ℝ≥0, constSeq c u 0 (u + s) = c := fun s => by
    have e0 : chiD 0 = chi := by funext x; simp [chiD]
    have : chi ((u + s) / u) = 1 := chi_of_ge (by
      rw [le_div_iff₀ hu0]; have := NNReal.coe_nonneg s; linarith)
    simp only [constSeq, pow_zero, mul_one, e0, this]
  have h0 := isBMPath_id.zero
  simp only [id] at h0
  have e1 : twoSidedWienerLaw.real {ω | (fun s : ℝ≥0 => ω (u + s) + c) ∈ A} =
      twoSidedWienerLaw.real {ω | futAt 0 ω + ⟨constSeq c u 0, hG.continuous 0⟩ ∈ B'} := by
    refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [h0] with ω hω
    show _ ↔ (fun s : ℝ≥0 => (futAt 0 ω + ⟨constSeq c u 0, hG.continuous 0⟩ : C(ℝ, ℝ)) (u + s)) ∈ A
    have : (fun s : ℝ≥0 => ω (u + s) + c) =
        fun s : ℝ≥0 => (futAt 0 ω + ⟨constSeq c u 0, hG.continuous 0⟩ : C(ℝ, ℝ)) (u + s) := funext fun s => by
      show ω (u + s) + c = futAt 0 ω (u + s) + constSeq c u 0 (u + s)
      rw [hfut ω hω s, hstep s]
    rw [this]
  have e2 : twoSidedWienerLaw.real {ω | (fun s : ℝ≥0 => ω (u + s)) ∈ A} =
      twoSidedWienerLaw.real {ω | futAt 0 ω ∈ B'} := by
    refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [h0] with ω hω
    show _ ↔ (fun s : ℝ≥0 => futAt 0 ω (u + s)) ∈ A
    have : (fun s : ℝ≥0 => ω (u + s)) = fun s : ℝ≥0 => futAt 0 ω (u + s) := funext fun s => (hfut ω hω s).symm
    rw [this]
  rw [e1, e2]
  refine key.trans (Real.sqrt_le_sqrt (sub_le_sub_right (Real.exp_le_exp.2 (integral_constSeq_sq_le hu c)) 1))

/-- `√(exp(K/u) − 1) → 0` as `u → ∞`. -/
lemma tendsto_sqrt_exp_div (K : ℝ) : Tendsto (fun u : ℝ => Real.sqrt (Real.exp (K / u) - 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => K / u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 := ((Real.continuous_exp.tendsto 0).comp h1).sub_const 1
  simp only [Real.exp_zero, sub_self] at h2
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rwa [Real.sqrt_zero] at h3

/-- **Height forgetting** (Lemma 6.6 at `m = 0` with deterministic heights; every `d ≥ 2`): for every `N` and `ε > 0` there is
`u₀` such that for `u ≥ u₀` and `|c| ≤ N` the laws of `(S_{u+s} + c)_{s≥0}` and `(S_{u+s})_{s≥0}` under `lgfRadialLaw d` are
`ε`-close on every measurable set of paths. -/
theorem forget_height (hd : 2 ≤ d) (N : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ : ℝ, 3 ≤ u₀ ∧ ∀ u ≥ u₀, ∀ c : ℝ, |c| ≤ N → ∀ {A : Set (ℝ≥0 → ℝ)}, MeasurableSet A →
      |(lgfRadialLaw d).real {S | (fun s : ℝ≥0 => S (u + s) + c) ∈ A} -
        (lgfRadialLaw d).real {S | (fun s : ℝ≥0 => S (u + s)) ∈ A}| ≤ ε := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · have ht := tendsto_sqrt_exp_div (cChi 1 ^ 2 * N ^ 2 / 3)
    obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1 (ht.eventually (ge_mem_nhds hε))
    refine ⟨max u₁ 3, le_max_right _ _, fun u hu c hc A hA => ?_⟩
    have hu3 : 3 ≤ u := (le_max_right _ _).trans hu
    rw [lgfRadialLaw_two', Copy.twoSidedWienerLaw_eq]
    refine (abs_real_height_sub_le_two hu3 c hA).trans ((Real.sqrt_le_sqrt (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)).trans
      (hu₁ u ((le_max_left _ _).trans hu)))
    have hcN : c ^ 2 ≤ N ^ 2 := by
      rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg c) hc 2
    have hu0 : 0 < u := by linarith
    rw [div_div, mul_comm (3 : ℝ) u, ← div_div, ← div_div]
    gcongr
  · have hd3' : 3 ≤ d := by omega
    obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1 ((tendsto_Delta d N).eventually (ge_mem_nhds hε))
    refine ⟨max u₁ 3, le_max_right _ _, fun u hu c hc A hA => ?_⟩
    have hu3 : 3 ≤ u := (le_max_right _ _).trans hu
    have hm : ∀ c' : ℝ, MeasurableSet {S : C(ℝ, ℝ) | (fun s : ℝ≥0 => S (u + s) + c') ∈ A} := fun c' =>
      (measurable_pi_iff.2 fun s => (continuous_eval_const _).measurable.add_const c') hA
    have e : ∀ c' : ℝ, (lgfRadialLaw d).real {S | (fun s : ℝ≥0 => S (u + s) + c') ∈ A} =
        twoSidedWienerLaw.real {ω | (fun s : ℝ≥0 => maPath d ω (u + s) + c') ∈ A} := fun c' => by
      rw [← map_twoSidedWienerLaw_maPath hd3', map_measureReal_apply (measurable_maPath d) (hm c')]
      rfl
    have e0 : {S : C(ℝ, ℝ) | (fun s : ℝ≥0 => S (u + s)) ∈ A} = {S | (fun s : ℝ≥0 => S (u + s) + 0) ∈ A} := by
      simp only [add_zero]
    rw [e0, e c, e 0]
    refine (abs_real_height_sub_le_three hd3' hu3 c 0 hA).trans ((Delta_mono_right d u (abs_nonneg _) ?_).trans
      (hu₁ u ((le_max_left _ _).trans hu)))
    rwa [sub_zero]

end LBMHigherDim
