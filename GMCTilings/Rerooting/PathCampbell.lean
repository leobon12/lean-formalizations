import GMCTilings.Rerooting.LMeasure

/-!
# The Campbell formula at a fixed path (block F, T4 Prop 5.C(d))

For a fixed two-sided path `w` avoiding `0` off time `0` and a fixed additive constant `c`, with `g_H = H - α log|·| + c`:
`Law(H)(dH) dF_{g_H, w}(s)` is `W_c(s) ds Law(H + α C(·, w_s))(dH)`, with `W_c(s) = e^{αc} |w_s|^{-α²} q(w_s)`.
The mollified identity is W4's Lemma 4.D; the limit uses the continuity of the right side off `0` and, on the left, the uniform second moment along the path (W9).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

namespace GMCTilings
namespace Rerooting

open Cone HigherDimLQGMetric BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The mollified value of a function continuous at a point. -/
theorem tendsto_lintegral_mollTest {G : Euc d → ℝ≥0∞} {x₀ : Euc d} (hG : ContinuousAt G x₀) :
    Tendsto (fun ε : ℝ => ∫⁻ y, ENNReal.ofReal (mollTest ε x₀ y) * G y) (𝓝[>] 0) (𝓝 (G x₀)) := by
  have hkey : ∀ {ε : ℝ}, 0 < ε → ∀ (a : ℝ≥0∞) (hle : ∀ y, ‖y - x₀‖ < ε → a ≤ G y), a ≤ ∫⁻ y, ENNReal.ofReal (mollTest ε x₀ y) * G y := by
    intro ε hε a hle
    have h1 : ∫⁻ y, ENNReal.ofReal (mollTest ε x₀ y) * a = a := by
      rw [lintegral_mul_const _ (measurable_ofReal_mollTest_right x₀), lintegral_ofReal_mollTest hε, one_mul]
    calc a = _ := h1.symm
      _ ≤ _ := lintegral_mono fun y => by
        by_cases hy : ‖y - x₀‖ < ε
        · exact mul_le_mul' le_rfl (hle y hy)
        · rw [mollTest_eq_zero hε (not_lt.1 hy)]
          simp
  have hkey2 : ∀ {ε : ℝ}, 0 < ε → ∀ (b : ℝ≥0∞) (hle : ∀ y, ‖y - x₀‖ < ε → G y ≤ b), ∫⁻ y, ENNReal.ofReal (mollTest ε x₀ y) * G y ≤ b := by
    intro ε hε b hle
    have h1 : ∫⁻ y, ENNReal.ofReal (mollTest ε x₀ y) * b = b := by
      rw [lintegral_mul_const _ (measurable_ofReal_mollTest_right x₀), lintegral_ofReal_mollTest hε, one_mul]
    calc _ ≤ ∫⁻ y, ENNReal.ofReal (mollTest ε x₀ y) * b := lintegral_mono fun y => by
          by_cases hy : ‖y - x₀‖ < ε
          · exact mul_le_mul' le_rfl (hle y hy)
          · rw [mollTest_eq_zero hε (not_lt.1 hy)]
            simp
      _ = b := h1
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have h := hG.eventually (lt_mem_nhds ha)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < r := by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hr] with ε h0 h1 using ⟨h0, h1.2⟩
    obtain ⟨a', ha1, ha2⟩ := exists_between ha
    have h' := hG.eventually (lt_mem_nhds ha2)
    obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff.1 h'
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hr'] with ε h0 h1
    refine ha1.trans_le (hkey h0 a' fun y hy => (hball' ?_).le)
    rw [dist_eq_norm]
    exact hy.trans h1.2
  · obtain ⟨b', hb1, hb2⟩ := exists_between hb
    have h' := hG.eventually (gt_mem_nhds hb1)
    obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff.1 h'
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hr'] with ε h0 h1
    refine (hkey2 h0 b' fun y hy => (hball' ?_).le).trans_lt hb2
    rw [dist_eq_norm]
    exact hy.trans h1.2

/-- The bound of the mollified value on a set where `G` is bounded. -/
theorem lintegral_mollTest_le {G : Euc d → ℝ≥0∞} {x₀ : Euc d} {ε : ℝ} (hε : 0 < ε) {M : ℝ≥0∞} (hle : ∀ y, ‖y - x₀‖ < ε → G y ≤ M) :
    ∫⁻ y, ENNReal.ofReal (mollTest ε x₀ y) * G y ≤ M := by
  have h1 : ∫⁻ y, ENNReal.ofReal (mollTest ε x₀ y) * M = M := by
    rw [lintegral_mul_const _ (measurable_ofReal_mollTest_right x₀), lintegral_ofReal_mollTest hε, one_mul]
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (mollTest ε x₀ y) * M := lintegral_mono fun y => by
        by_cases hy : ‖y - x₀‖ < ε
        · exact mul_le_mul' le_rfl (hle y hy)
        · rw [mollTest_eq_zero hε (not_lt.1 hy)]
          simp
    _ = M := h1

theorem ofReal_sub_min_le {x A : ℝ} (hx : 0 ≤ x) (hA : 0 < A) : ENNReal.ofReal (x - min x A) ≤ ENNReal.ofReal (x ^ 2) / ENNReal.ofReal A := by
  rcases le_total x A with h | h
  · rw [min_eq_left h, sub_self, ENNReal.ofReal_zero]
    exact zero_le
  · rw [min_eq_right h, ← ENNReal.ofReal_div_of_pos hA]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hA]
    nlinarith

/-- **Vitali, with an `L²` bound**: if `X_k → Y` a.e., `E X_k² ≤ C`, and `f` is bounded, then `E f X_k → E f Y`. -/
theorem tendsto_lintegral_mul_of_sq_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hXm : ∀ k, Measurable (X k)) (hYm : Measurable Y) (hX0 : ∀ k ω, 0 ≤ X k ω) (hlim : ∀ᵐ ω ∂P, Tendsto (fun k => X k ω) atTop (𝓝 (Y ω)))
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hsq : ∀ᶠ k in atTop, ∫⁻ ω, ENNReal.ofReal (X k ω ^ 2) ∂P ≤ C) {f : Ω → ℝ≥0∞} (hf : Measurable f) {M : ℝ≥0} (hM : ∀ ω, f ω ≤ M) :
    Tendsto (fun k => ∫⁻ ω, f ω * ENNReal.ofReal (X k ω) ∂P) atTop (𝓝 (∫⁻ ω, f ω * ENNReal.ofReal (Y ω) ∂P)) := by
  have hY0 : ∀ᵐ ω ∂P, 0 ≤ Y ω := by
    filter_upwards [hlim] with ω hω using ge_of_tendsto' hω fun k => hX0 k ω
  -- the truncations
  set b : ℕ → ℝ → ℝ≥0∞ := fun k A => ∫⁻ ω, f ω * ENNReal.ofReal (min (X k ω) A) ∂P with hb
  set bL : ℝ → ℝ≥0∞ := fun A => ∫⁻ ω, f ω * ENNReal.ofReal (min (Y ω) A) ∂P with hbL
  have hconv : ∀ A : ℝ, 0 ≤ A → Tendsto (fun k => b k A) atTop (𝓝 (bL A)) := by
    intro A hA
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (M : ℝ≥0∞) * ENNReal.ofReal A) (fun k => hf.mul ?_) (fun k => ae_of_all _ fun ω => ?_) ?_ ?_
    · exact ((hXm k).min measurable_const).ennreal_ofReal
    · exact mul_le_mul' (hM ω) (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    · simp [ENNReal.mul_eq_top, ENNReal.ofReal_ne_top]
    · filter_upwards [hlim] with ω hω
      exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (hω.min tendsto_const_nhds)) (Or.inr (ne_top_of_le_ne_top ENNReal.coe_ne_top (hM ω)))
  -- the upper bound of the tail
  have hup : ∀ {Z : Ω → ℝ}, (∀ᵐ ω ∂P, 0 ≤ Z ω) → Measurable Z → ∀ {A : ℝ}, 0 < A →
      ∫⁻ ω, f ω * ENNReal.ofReal (Z ω) ∂P ≤ ∫⁻ ω, f ω * ENNReal.ofReal (min (Z ω) A) ∂P + M * ((∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P) / ENNReal.ofReal A) := by
    intro Z hZ0 hZm A hA
    have hm1 : Measurable fun ω => f ω * ENNReal.ofReal (min (Z ω) A) := hf.mul (hZm.min measurable_const).ennreal_ofReal
    have hm2 : Measurable fun ω => ENNReal.ofReal (Z ω ^ 2) := (hZm.pow_const 2).ennreal_ofReal
    calc ∫⁻ ω, f ω * ENNReal.ofReal (Z ω) ∂P
        ≤ ∫⁻ ω, f ω * ENNReal.ofReal (min (Z ω) A) + M * (ENNReal.ofReal (Z ω ^ 2) / ENNReal.ofReal A) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hZ0] with ω hω
          have h1 : ENNReal.ofReal (Z ω) ≤ ENNReal.ofReal (min (Z ω) A) + ENNReal.ofReal (Z ω - min (Z ω) A) := by
            rw [← ENNReal.ofReal_add (le_min hω hA.le) (sub_nonneg.2 (min_le_left _ _))]
            exact ENNReal.ofReal_le_ofReal (by linarith)
          calc f ω * ENNReal.ofReal (Z ω) ≤ f ω * (ENNReal.ofReal (min (Z ω) A) + ENNReal.ofReal (Z ω - min (Z ω) A)) := mul_le_mul' le_rfl h1
            _ = f ω * ENNReal.ofReal (min (Z ω) A) + f ω * ENNReal.ofReal (Z ω - min (Z ω) A) := mul_add _ _ _
            _ ≤ _ := add_le_add le_rfl (mul_le_mul' (hM ω) (ofReal_sub_min_le hω hA))
      _ = _ := by
          rw [lintegral_add_left hm1]
          congr 1
          rw [lintegral_const_mul _ (hm2.div_const _)]
          congr 1
          simp only [div_eq_mul_inv]
          rw [lintegral_mul_const _ hm2]
  -- Fatou for `Y`
  have hYsq : ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P ≤ C := by
    have h1 : ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P = ∫⁻ ω, liminf (fun k => ENNReal.ofReal (X k ω ^ 2)) atTop ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hlim] with ω hω
      exact ((ENNReal.tendsto_ofReal (hω.pow 2)).liminf_eq).symm
    rw [h1]
    refine (lintegral_liminf_le fun k => ((hXm k).pow_const 2).ennreal_ofReal).trans ?_
    refine (liminf_le_liminf hsq).trans ?_
    simp
  -- the error terms vanish
  have herr : Tendsto (fun n : ℕ => (M : ℝ≥0∞) * (C / ENNReal.ofReal ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) + 1)) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ => C * (ENNReal.ofReal ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => (ENNReal.ofReal ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
        have := h1.inv
        simpa using this
      have := ENNReal.Tendsto.const_mul hinv (Or.inr hC) (a := C)
      simpa using this
    have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.coe_ne_top) (a := (M : ℝ≥0∞))
    simpa [div_eq_mul_inv] using h3
  refine tendsto_order.2 ⟨fun a' ha' => ?_, fun c hc => ?_⟩
  · -- from below
    have hsup : ⨆ n : ℕ, bL ((n : ℝ) + 1) = ∫⁻ ω, f ω * ENNReal.ofReal (Y ω) ∂P := by
      simp only [hbL]
      have hmf : ∀ n : ℕ, Measurable fun ω => f ω * ENNReal.ofReal (min (Y ω) ((n : ℝ) + 1)) := fun n => hf.mul (hYm.min measurable_const).ennreal_ofReal
      rw [← lintegral_iSup hmf]
      · refine lintegral_congr_ae ?_
        filter_upwards [hY0] with ω hω
        rw [← ENNReal.mul_iSup]
        congr 1
        apply le_antisymm
        · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
        · obtain ⟨n, hn⟩ := exists_nat_ge (Y ω)
          refine le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min le_rfl (by linarith)))
      · intro a c hac ω
        have : (a : ℝ) ≤ c := by exact_mod_cast hac
        exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by linarith)))
    rw [← hsup] at ha'
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 ha'
    filter_upwards [(hconv ((n : ℝ) + 1) (by positivity)).eventually (lt_mem_nhds hn)] with k hk
    refine hk.trans_le (lintegral_mono fun ω => mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  · -- from above
    obtain ⟨a₁, ha₁, ha₂⟩ := exists_between hc
    have hgap : 0 < c - a₁ := tsub_pos_of_lt ha₂
    obtain ⟨n, hn⟩ := (herr.eventually (gt_mem_nhds hgap)).exists
    have hbLle : bL ((n : ℝ) + 1) < a₁ := by
      refine lt_of_le_of_lt ?_ ha₁
      refine lintegral_mono_ae ?_
      filter_upwards [hY0] with ω _
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    filter_upwards [(hconv ((n : ℝ) + 1) (by positivity)).eventually (gt_mem_nhds hbLle), hsq] with k hk hk2
    have h1 := hup (Z := X k) (ae_of_all _ (hX0 k)) (hXm k) (A := (n : ℝ) + 1) (by positivity)
    have h2 : (M : ℝ≥0∞) * ((∫⁻ ω, ENNReal.ofReal (X k ω ^ 2) ∂P) / ENNReal.ofReal ((n : ℝ) + 1)) ≤ M * (C / ENNReal.ofReal ((n : ℝ) + 1)) := by
      gcongr
    refine lt_of_le_of_lt (h1.trans (add_le_add le_rfl h2)) ?_
    calc b k ((n : ℝ) + 1) + M * (C / ENNReal.ofReal ((n : ℝ) + 1)) < a₁ + (c - a₁) := ENNReal.add_lt_add hk hn
      _ = c := add_tsub_cancel_of_le ha₂.le

section Fixed

variable {α : ℝ}

/-- `g = H - α log|·| + c`. -/
noncomputable def gField (α c : ℝ) (H : DistRd d) : DistRd d := addConst (H + logD α 0) c

/-- `|x|^{-α²}`, as the density of the insertion. -/
noncomputable def wIns (α : ℝ) (x : Euc d) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (α * logIns α 0 x))

theorem measurable_wIns (α : ℝ) : Measurable (wIns (d := d) α) :=
  (Real.measurable_exp.comp ((measurable_logIns α 0).const_mul α)).ennreal_ofReal

theorem measurable_gField (α c : ℝ) : Measurable (gField (d := d) α c) := by
  refine Measurable.addConst ?_ measurable_const
  refine measurable_distOn_iff.2 fun φ => ?_
  show Measurable fun H : DistRd d => H φ + logD α 0 φ
  exact (measurable_distOn_apply φ).add_const _

/-- The right side density at `y`, for a test function `Θ` of the field. -/
noncomputable def gbOf (α c : ℝ) (Θ : DistRd d → ℝ≥0∞) (y : Euc d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (α * c)) * wIns α y * ENNReal.ofReal (Normalizer.qDens α y) * ∫⁻ H, Θ (H + Normalizer.insF α y) ∂normLGFLaw d

/-- The GMC of `g`, almost surely. -/
theorem ae_gmc_gField (hd : 3 ≤ d) (hα0 : α ^ 2 + α * α < 1) (hα1 : α ^ 2 < 1) :
    ∀ᵐ H ∂normLGFLaw d, ∀ c : ℝ, gmc α (gField α c H) = ENNReal.ofReal (Real.exp (α * c)) • (gmc α H).withDensity (wIns α) := by
  have hd2 : 2 ≤ d := by omega
  have hQ : IsCovField (id : DistRd d → DistRd d) (normLGFLaw d) := IsNormalizedLGF.isCovField hd2 (normLGFLaw_spec d hd2).2.1
  have h := hQ.ae_gmc_insW hd (β := α) (a := α) (by nlinarith [sq_nonneg α]) hα0 hα1 (0 : Rd d)
  filter_upwards [h] with H hH c
  obtain ⟨-, h2, -, -, h3⟩ := hH
  have e : gField α c H = addConst (H + distOfFun (logIns α 0)) c := rfl
  have h2' : IsGMCLimit α (H + distOfFun (logIns α 0)) (gmc α (H + distOfFun (logIns α 0))) := h2
  have h3' : gmc α (H + distOfFun (logIns α 0)) = (gmc α H).withDensity fun x => ENNReal.ofReal (Real.exp (α * logIns α 0 x)) := h3
  rw [e, gmc_addConst ⟨_, h2'⟩, h3']
  rfl

/-- The approximate clock increment, as a double integral. -/
theorem ofReal_approxR_sub (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) (w : PathR d) {p q : ℝ} (hpq : p ≤ q) :
    ENNReal.ofReal (approxR ν ε w q - approxR ν ε w p) = ∫⁻ u in Ioc p q, ∫⁻ y, ENNReal.ofReal (mollTest ε (w u) y) ∂ν := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun v => mollDens ν ε (w v)) volume a b := fun a b =>
    (continuous_mollDens_path hε w).intervalIntegrable _ _
  have h1 : approxR ν ε w q - approxR ν ε w p = ∫ u in Ioc p q, mollDens ν ε (w u) := by
    simp only [approxR]
    rw [intervalIntegral.integral_interval_sub_left (hi 0 q) (hi 0 p), intervalIntegral.integral_of_le hpq]
  rw [h1, ofReal_integral_eq_lintegral_ofReal ((continuous_mollDens_path hε w).integrableOn_Ioc)
    (ae_of_all _ fun u => mollDens_nonneg hε _ _)]
  refine lintegral_congr fun u => ?_
  exact ofReal_integral_eq_lintegral_ofReal (integrable_mollTest_measure ν ε _) (ae_of_all _ fun y => mollTest_nonneg hε _ y)

/-- Tonelli, against a weighted measure. -/
theorem lintegral_smul_withDensity_swap {μ : Measure (Euc d)} [SFinite μ] {ρ : ℝ × Euc d → ℝ≥0∞} (hρ : Measurable ρ) (I : Set ℝ) {W : Euc d → ℝ≥0∞} (hW : Measurable W) (C : ℝ≥0∞) :
    ∫⁻ u in I, ∫⁻ y, ρ (u, y) ∂(C • μ.withDensity W) = ∫⁻ y, C * (W y * ∫⁻ u in I, ρ (u, y)) ∂μ := by
  have hin : ∀ u : ℝ, Measurable fun y => ρ (u, y) := fun u => hρ.comp measurable_prodMk_left
  have e : ∀ u : ℝ, ∫⁻ y, ρ (u, y) ∂(C • μ.withDensity W) = ∫⁻ y, C * (W y * ρ (u, y)) ∂μ := fun u => by
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _ hW (hin u),
      ← lintegral_const_mul _ (hW.mul (hin u))]
    rfl
  simp_rw [e]
  have hj : Measurable fun q : ℝ × Euc d => C * (W q.2 * ρ q) := ((hW.comp measurable_snd).mul hρ).const_mul C
  rw [lintegral_lintegral_swap (f := fun (u : ℝ) (y : Euc d) => C * (W y * ρ (u, y))) hj.aemeasurable]
  refine lintegral_congr fun y => ?_
  have hy : Measurable fun u : ℝ => ρ (u, y) := hρ.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_const_mul _ (hy.const_mul _), lintegral_const_mul _ hy]

/-- `∫_p^q ρ_ε(w_u, y) du`. -/
noncomputable def timeKer (ε : ℝ) (w : PathR d) (p q : ℝ) (y : Euc d) : ℝ≥0∞ := ∫⁻ u in Ioc p q, ENNReal.ofReal (mollTest ε (w u) y)

theorem measurable_mollTest_path {ε : ℝ} (hε : 0 < ε) (w : PathR d) : Measurable fun x : ℝ × Euc d => ENNReal.ofReal (mollTest ε (w x.1) x.2) := by
  have : Continuous fun x : ℝ × Euc d => mollTest ε (w x.1) x.2 := by
    have e : (fun x : ℝ × Euc d => mollTest ε (w x.1) x.2) = fun x => (ε ^ d)⁻¹ * rhoM d (ε⁻¹ • (x.2 - w x.1)) := by
      funext x
      exact mollTest_apply_eq hε _ _
    rw [e]
    exact continuous_const.mul (continuous_rhoM.comp ((continuous_snd.sub (w.continuous.comp continuous_fst)).const_smul ε⁻¹))
  exact this.measurable.ennreal_ofReal

theorem measurable_timeKer {ε : ℝ} (hε : 0 < ε) (w : PathR d) (p q : ℝ) : Measurable (timeKer ε w p q) :=
  ((measurable_mollTest_path hε w).comp measurable_swap).lintegral_prod_right'

/-- The increment of the approximate clock, against the field. -/
theorem ae_ofReal_approxR_sub (hd : 3 ≤ d) (hα0 : α ^ 2 + α * α < 1) (hα1 : α ^ 2 < 1) (c : ℝ) {ε : ℝ} (hε : 0 < ε) (w : PathR d) {p q : ℝ} (hpq : p ≤ q) :
    ∀ᵐ H ∂normLGFLaw d, ENNReal.ofReal (approxR (gmc α (gField α c H)) ε w q - approxR (gmc α (gField α c H)) ε w p) =
      ∫⁻ y, ENNReal.ofReal (Real.exp (α * c)) * (wIns α y * timeKer ε w p q y) ∂gmc α H := by
  filter_upwards [ae_gmc_gField hd hα0 hα1] with H hH
  have hlf := isLocallyFiniteMeasure_gmc α H
  have hlfg := isLocallyFiniteMeasure_gmc α (gField α c H)
  have e1 := ofReal_approxR_sub (gmc α (gField α c H)) hε w hpq
  rw [e1, hH c]
  exact lintegral_smul_withDensity_swap (μ := gmc α H) (ρ := fun x : ℝ × Euc d => ENNReal.ofReal (mollTest ε (w x.1) x.2)) (measurable_mollTest_path hε w) (Ioc p q)
    (measurable_wIns α) _

theorem measurable_gbOf (hd : 2 ≤ d) (α c : ℝ) {Θ : DistRd d → ℝ≥0∞} (hΘ : Measurable Θ) : Measurable (gbOf (d := d) α c Θ) := by
  have := isProbabilityMeasure_normLGFLaw (d := d) hd
  have h1 : Measurable fun q : Euc d × DistRd d => Θ (q.2 + Normalizer.insF α q.1) :=
    hΘ.comp (Normalizer.measurable_add_insF hd α measurable_snd measurable_fst)
  have hq : Measurable fun z : Euc d => ENNReal.ofReal (Normalizer.qDens α z) := by
    unfold Normalizer.qDens
    exact (Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul (continuous_sphPot hd)))).measurable.ennreal_ofReal
  exact (((measurable_wIns α).const_mul _).mul hq).mul h1.lintegral_prod_right'

theorem ennreal_rearr (q I C W A : ℝ≥0∞) : q * (I * (C * (W * A))) = A * (C * W * q * I) := by ring

set_option maxHeartbeats 400000 in
/-- **The mollified Campbell formula at a fixed path.** -/
theorem lintegral_approxR_sub (hd : 3 ≤ d) (hα : α ^ 2 + 2 < d) (hα0 : α ^ 2 + α * α < 1) (hα1 : α ^ 2 < 1) (c : ℝ) {Θ : DistRd d → ℝ≥0∞} (hΘ : Measurable Θ)
    {ε : ℝ} (hε : 0 < ε) (w : PathR d) {p q : ℝ} (hpq : p ≤ q) :
    ∫⁻ H, Θ H * ENNReal.ofReal (approxR (gmc α (gField α c H)) ε w q - approxR (gmc α (gField α c H)) ε w p) ∂normLGFLaw d =
      ∫⁻ u in Ioc p q, ∫⁻ y, ENNReal.ofReal (mollTest ε (w u) y) * gbOf α c Θ y := by
  have hd2 : 2 ≤ d := by omega
  have hprob := isProbabilityMeasure_normLGFLaw (d := d) hd2
  have hAm := measurable_timeKer hε w p q
  have hwm := measurable_wIns (d := d) α
  have hF : Measurable fun x : DistRd d × Euc d => Θ x.1 * (ENNReal.ofReal (Real.exp (α * c)) * (wIns α x.2 * timeKer ε w p q x.2)) :=
    (hΘ.comp measurable_fst).mul (((hwm.comp measurable_snd).mul (hAm.comp measurable_snd)).const_mul _)
  have hstep := lintegral_insertion_univ hd hα (β := α) (F := fun H y => Θ H * (ENNReal.ofReal (Real.exp (α * c)) * (wIns α y * timeKer ε w p q y))) hF
  have hLHS : ∫⁻ H, Θ H * ENNReal.ofReal (approxR (gmc α (gField α c H)) ε w q - approxR (gmc α (gField α c H)) ε w p) ∂normLGFLaw d =
      ∫⁻ H, ∫⁻ y, Θ H * (ENNReal.ofReal (Real.exp (α * c)) * (wIns α y * timeKer ε w p q y)) ∂gmc α H ∂normLGFLaw d := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_ofReal_approxR_sub hd hα0 hα1 c hε w hpq] with H hH
    have hmy : Measurable fun y : Euc d => ENNReal.ofReal (Real.exp (α * c)) * (wIns α y * timeKer ε w p q y) := (hwm.mul hAm).const_mul _
    rw [hH]
    exact (lintegral_const_mul (μ := gmc α H) (Θ H) hmy).symm
  rw [hLHS, hstep]
  have hshift : ∀ y : Euc d, Measurable fun H : DistRd d => Θ (H + Normalizer.insF α y) := fun y =>
    hΘ.comp (Normalizer.measurable_add_insF hd2 α measurable_id measurable_const)
  have hgb := measurable_gbOf hd2 α c hΘ
  have hj : Measurable fun x : ℝ × Euc d => ENNReal.ofReal (mollTest ε (w x.1) x.2) * gbOf α c Θ x.2 := (measurable_mollTest_path hε w).mul (hgb.comp measurable_snd)
  rw [lintegral_lintegral_swap (f := fun (u : ℝ) (y : Euc d) => ENNReal.ofReal (mollTest ε (w u) y) * gbOf α c Θ y) hj.aemeasurable]
  refine lintegral_congr fun y => ?_
  have hy : Measurable fun u : ℝ => ENNReal.ofReal (mollTest ε (w u) y) :=
    Measurable.comp (g := fun x : ℝ × Euc d => ENNReal.ofReal (mollTest ε (w x.1) x.2)) (f := fun u : ℝ => (u, y)) (measurable_mollTest_path hε w) (measurable_id.prodMk measurable_const)
  have h1 := lintegral_mul_const (μ := normLGFLaw d) (ENNReal.ofReal (Real.exp (α * c)) * (wIns α y * timeKer ε w p q y)) (hshift y)
  have h2 := lintegral_mul_const (μ := (volume : Measure ℝ).restrict (Ioc p q)) (gbOf α c Θ y) hy
  rw [h1, h2]
  exact ennreal_rearr _ _ _ _ _

/-- The cylinder test function on fields. -/
noncomputable def cylF {J : Finset (TestRd d)} (f : (J → ℝ) →ᵇ ℝ≥0) (H : DistRd d) : ℝ≥0∞ := (f (pairF J H) : ℝ≥0∞)

theorem measurable_cylF {J : Finset (TestRd d)} (f : (J → ℝ) →ᵇ ℝ≥0) : Measurable (cylF f) :=
  measurable_coe_nnreal_ennreal.comp (f.continuous.measurable.comp (measurable_pairF J))

/-- The expected shifted test function is continuous in the point. -/
theorem continuous_lintegral_cylF (hd : 2 ≤ d) (α : ℝ) {J : Finset (TestRd d)} (f : (J → ℝ) →ᵇ ℝ≥0) :
    Continuous fun y : Euc d => ∫⁻ H, cylF f (H + Normalizer.insF α y) ∂normLGFLaw d := by
  have hprob := isProbabilityMeasure_normLGFLaw (d := d) hd
  rw [continuous_iff_continuousAt]
  intro y₀
  have hm : ∀ y : Euc d, Measurable fun H : DistRd d => cylF f (H + Normalizer.insF α y) := fun y =>
    (measurable_cylF f).comp (Normalizer.measurable_add_insF hd α measurable_id measurable_const)
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => ((nndist f 0 : ℝ≥0) : ℝ≥0∞)) (Eventually.of_forall hm)
    (Eventually.of_forall fun y => ae_of_all _ fun H => ?_) (by simp) (ae_of_all _ fun H => ?_)
  · exact ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f _)
  · have hc : Continuous fun y : Euc d => pairF J (H + Normalizer.insF α y) := by
      refine continuous_pi fun i => ?_
      have e : ∀ y : Euc d, pairF J (H + Normalizer.insF α y) i = H i.1 + α * covLim i.1 y := fun y => by
        show H i.1 + Normalizer.insF α y i.1 = _
        rw [insF_apply hd]
      simp_rw [e]
      exact continuous_const.add (continuous_const.mul (continuous_covLim hd i.1))
    have hcf : Continuous fun y : Euc d => cylF f (H + Normalizer.insF α y) :=
      ENNReal.continuous_coe.comp (f.continuous.comp hc)
    exact hcf.continuousAt

theorem lintegral_cylF_ne_top (hd : 2 ≤ d) {J : Finset (TestRd d)} (f : (J → ℝ) →ᵇ ℝ≥0) (T : DistRd d → DistRd d) :
    ∫⁻ H, cylF f (T H) ∂normLGFLaw d ≠ ⊤ := by
  have hprob := isProbabilityMeasure_normLGFLaw (d := d) hd
  have h : ∫⁻ H, cylF f (T H) ∂normLGFLaw d ≤ ((nndist f 0 : ℝ≥0) : ℝ≥0∞) := by
    calc _ ≤ ∫⁻ _, ((nndist f 0 : ℝ≥0) : ℝ≥0∞) ∂normLGFLaw d := lintegral_mono fun H => ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f _)
      _ = _ := by simp
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top h

theorem continuousAt_wIns {α : ℝ} {y : Euc d} (hy : y ≠ 0) : ContinuousAt (wIns (d := d) α) y := by
  unfold wIns
  have h1 : ContinuousAt (logIns (d := d) α 0) y :=
    (continuousOn_logIns α 0).continuousAt (isOpen_compl_singleton.mem_nhds (by simpa using hy))
  exact ENNReal.continuous_ofReal.continuousAt.comp (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul h1))

/-- `gbOf` is finite and continuous off `0`, for cylinder test functions. -/
theorem continuousAt_gbOf_cyl (hd : 2 ≤ d) (α c : ℝ) {J : Finset (TestRd d)} (f : (J → ℝ) →ᵇ ℝ≥0) {y : Euc d} (hy : y ≠ 0) :
    ContinuousAt (gbOf α c (cylF f)) y := by
  have hprob := isProbabilityMeasure_normLGFLaw (d := d) hd
  have h1 : ContinuousAt (fun z : Euc d => ENNReal.ofReal (Real.exp (α * c)) * wIns α z) y :=
    ENNReal.continuousAt_const_mul (Or.inl ENNReal.ofReal_ne_top) |>.comp (continuousAt_wIns hy)
  have hq : Continuous fun z : Euc d => ENNReal.ofReal (Normalizer.qDens α z) := by
    unfold Normalizer.qDens
    exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul (continuous_sphPot hd))))
  have hwf : wIns α y ≠ ⊤ := ENNReal.ofReal_ne_top
  have h2 : ContinuousAt (fun z : Euc d => ENNReal.ofReal (Real.exp (α * c)) * wIns α z * ENNReal.ofReal (Normalizer.qDens α z)) y :=
    ENNReal.Tendsto.mul h1 (Or.inr ENNReal.ofReal_ne_top) hq.continuousAt (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwf))
  have hfin : ∫⁻ H, cylF f (H + Normalizer.insF α y) ∂normLGFLaw d ≠ ⊤ := lintegral_cylF_ne_top hd f _
  exact ENNReal.Tendsto.mul h2 (Or.inr hfin) (continuous_lintegral_cylF hd α f).continuousAt
    (Or.inr (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwf) ENNReal.ofReal_ne_top))

/-- **The mollified right side converges**, on a time interval whose image avoids `0`. -/
theorem tendsto_rect_right (hd : 2 ≤ d) (α c : ℝ) {J : Finset (TestRd d)} (f : (J → ℝ) →ᵇ ℝ≥0) (w : PathR d) {p q : ℝ} (hw : ∀ u ∈ Icc p q, w u ≠ 0) :
    Tendsto (fun k : ℕ => ∫⁻ u in Ioc p q, ∫⁻ y, ENNReal.ofReal (mollTest (dya k) (w u) y) * gbOf α c (cylF f) y) atTop
      (𝓝 (∫⁻ u in Ioc p q, gbOf α c (cylF f) (w u))) := by
  have hdya : Tendsto dya atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall dya_pos⟩
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  set G := gbOf α c (cylF (d := d) f) with hG
  have hGm : Measurable G := measurable_gbOf hd α c (measurable_cylF f)
  -- the bound
  have hKc : IsCompact (w '' Icc p q) := isCompact_Icc.image w.continuous
  have hsub : w '' Icc p q ⊆ ({0}ᶜ : Set (Euc d)) := by
    rintro _ ⟨u, hu, rfl⟩
    simpa using hw u hu
  obtain ⟨r, hr, hth⟩ := hKc.exists_cthickening_subset_open isOpen_compl_singleton hsub
  have hK'c : IsCompact (cthickening r (w '' Icc p q)) := hKc.cthickening
  obtain ⟨M, hMt, hM⟩ : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ y ∈ cthickening r (w '' Icc p q), G y ≤ M := by
    rcases (cthickening r (w '' Icc p q)).eq_empty_or_nonempty with he | hne
    · exact ⟨0, by simp, by simp [he]⟩
    · have hco : ContinuousOn G (cthickening r (w '' Icc p q)) := fun y hy =>
        (continuousAt_gbOf_cyl hd α c f (by simpa using hth hy)).continuousWithinAt
      obtain ⟨y₀, hy₀, hmax⟩ := hK'c.exists_isMaxOn hne hco
      refine ⟨G y₀, ?_, fun y hy => hmax hy⟩
      have hfin : ∫⁻ H, cylF f (H + Normalizer.insF α y₀) ∂normLGFLaw d ≠ ⊤ := lintegral_cylF_ne_top hd f _
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) hfin
  have hsmall : ∀ᶠ k : ℕ in atTop, dya k < r := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually (gt_mem_nhds hr)
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun k => ?_
    have hj : Measurable fun x : Euc d × Euc d => ENNReal.ofReal (mollTest (dya k) x.1 x.2) := (continuous_mollTest_uncurry (dya_pos k)).measurable.ennreal_ofReal
    have hj2 : Measurable fun x : ℝ × Euc d => ENNReal.ofReal (mollTest (dya k) (w x.1) x.2) * G x.2 :=
      (measurable_mollTest_path (dya_pos k) w).mul (hGm.comp measurable_snd)
    exact hj2.lintegral_prod_right'
  · filter_upwards [hsmall] with k hk
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    refine lintegral_mollTest_le (dya_pos k) fun y hy => hM y ?_
    refine mem_cthickening_of_dist_le y (w u) r _ ⟨u, Ioc_subset_Icc_self hu, rfl⟩ ?_
    rw [dist_eq_norm]
    exact (hy.trans hk).le
  · rw [lintegral_const]
    simp only [MeasurableSet.univ, Measure.restrict_apply, univ_inter, Real.volume_Ioc]
    exact ENNReal.mul_ne_top hMt ENNReal.ofReal_ne_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hcont := continuousAt_gbOf_cyl hd α c f (hw u (Ioc_subset_Icc_self hu))
    exact (tendsto_lintegral_mollTest hcont).comp hdya

/-- The segment of the path after time `p`. -/
def zOf (w : PathR d) (p : ℝ) : BrownianPath d := ⟨fun t => w (p + t), by fun_prop⟩

theorem timeKer_eq {ε : ℝ} (hε : 0 < ε) (w : PathR d) {p q : ℝ} (hpq : p ≤ q) (y : Euc d) :
    timeKer ε w p q y = ENNReal.ofReal (pathKernel ε (zOf w p) (q - p).toNNReal y) := by
  rw [ofReal_pathKernel hε, timeKer]
  have hQ : ((q - p).toNNReal : ℝ) = q - p := Real.coe_toNNReal _ (by linarith)
  rw [hQ]
  have hm : Measurable fun u : ℝ => ENNReal.ofReal (mollTest ε (w u) y) :=
    Measurable.comp (g := fun x : ℝ × Euc d => ENNReal.ofReal (mollTest ε (w x.1) x.2)) (f := fun u : ℝ => (u, y)) (measurable_mollTest_path hε w) (measurable_id.prodMk measurable_const)
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_add_left_eq_self (μ := (volume : Measure ℝ)) ((Ioc p q).indicator fun u => ENNReal.ofReal (mollTest ε (w u) y)) p]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Ioc 0 (q - p)
  · have h1 : p + s ∈ Ioc p q := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [indicator_of_mem h1, indicator_of_mem hs]
    have hs0 : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal _ hs.1.le
    show _ = ENNReal.ofReal (mollTest ε (w (p + (s.toNNReal : ℝ))) y)
    rw [hs0]
  · have h1 : p + s ∉ Ioc p q := fun h => hs ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [indicator_of_notMem h1, indicator_of_notMem hs]

set_option maxHeartbeats 1000000 in
/-- The uniform second moment along the path. -/
theorem exists_sq_bound (hd : 3 ≤ d) (hα : α ^ 2 + 2 < d) (hα0 : α ^ 2 + α * α < 1) (hα1 : α ^ 2 < 1) (c : ℝ) (w : PathR d) {p q : ℝ} (hpq : p ≤ q) (hw : ∀ u ∈ Icc p q, w u ≠ 0)
    (hE : pathEnergy (α ^ 2) (zOf w p) (q - p).toNNReal < ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ k : ℕ in atTop,
      ∫⁻ H, ENNReal.ofReal ((approxR (gmc α (gField α c H)) (dya k) w q - approxR (gmc α (gField α c H)) (dya k) w p) ^ 2) ∂normLGFLaw d ≤ C := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hprob := isProbabilityMeasure_normLGFLaw (d := d) hd2
  have hQ : IsCovField (id : DistRd d → DistRd d) (normLGFLaw d) := IsNormalizedLGF.isCovField hd2 (normLGFLaw_spec d hd2).2.1
  have hKc : IsCompact (w '' Icc p q) := isCompact_Icc.image w.continuous
  have hsub : w '' Icc p q ⊆ ({0}ᶜ : Set (Euc d)) := by
    rintro _ ⟨u, hu, rfl⟩
    simpa using hw u hu
  obtain ⟨r, hr, hth⟩ := hKc.exists_cthickening_subset_open isOpen_compl_singleton hsub
  have hK'c : IsCompact (cthickening r (w '' Icc p q)) := hKc.cthickening
  -- the bound of the insertion
  obtain ⟨K, hKt, hK⟩ : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ y ∈ cthickening r (w '' Icc p q), wIns α y ≤ K := by
    rcases (cthickening r (w '' Icc p q)).eq_empty_or_nonempty with he | hne
    · exact ⟨0, by simp, by simp [he]⟩
    · have hco : ContinuousOn (wIns (d := d) α) (cthickening r (w '' Icc p q)) := fun y hy =>
        (continuousAt_wIns (by simpa using hth hy)).continuousWithinAt
      obtain ⟨y₀, -, hmax⟩ := hK'c.exists_isMaxOn hne hco
      exact ⟨wIns α y₀, ENNReal.ofReal_ne_top, fun y hy => hmax hy⟩
  obtain ⟨R, hR⟩ := hK'c.isBounded.subset_closedBall (0 : Euc d)
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_lintegral_moll_rzE_le (d := d) hd1 (κ := α ^ 2) (sq_nonneg α) (by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    nlinarith)
  set Q := (q - p).toNNReal with hQdef
  set z := zOf w p with hz
  have hzsub : z '' Set.Iic Q ⊆ w '' Icc p q := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' : (t : ℝ) ≤ q - p := by
      have : (t : ℝ) ≤ Q := by exact_mod_cast ht
      rwa [hQdef, Real.coe_toNNReal _ (by linarith)] at this
    exact ⟨p + t, ⟨by linarith [t.coe_nonneg], by linarith⟩, rfl⟩
  set C₀ := ENNReal.ofReal (Real.exp (α * c)) with hC₀
  set Cr := ENNReal.ofReal (Real.exp (3 * α ^ 2 * kappaSphere d + 4 * α ^ 2 * (2 ^ d + Real.log (R + 2)) + α ^ 2 * (cPotUp d + Real.log 2))) with hCr
  refine ⟨(C₀ * K) ^ 2 * (Cr * (ENNReal.ofReal C₁ * pathEnergy (α ^ 2) z Q)), ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKt))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE.ne))
  have hsmall : ∀ᶠ k : ℕ in atTop, dya k ≤ r := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually (gt_mem_nhds hr)).mono fun _ h => le_of_lt h
  filter_upwards [hsmall] with k hk
  have hε := dya_pos k
  set ψ := pathKernel (dya k) z Q with hψ
  have hψc : Continuous ψ := continuous_pathKernel hε z Q
  have hψs : HasCompactSupport ψ := hasCompactSupport_pathKernel hε z Q
  have hψ0 : ∀ y, 0 ≤ ψ y := pathKernel_nonneg hε z Q
  have hzero : ∀ y, y ∉ cthickening r (w '' Icc p q) → ψ y = 0 := fun y hy => by
    refine pathKernel_eq_zero hε z Q fun hmem => hy ?_
    exact (cthickening_subset_of_subset _ hzsub) ((cthickening_mono hk _) hmem)
  have hψR : ∀ x, ψ x ≠ 0 → ‖x‖ ≤ R := fun x hx => by
    have hmem : x ∈ cthickening r (w '' Icc p q) := by
      by_contra hn
      exact hx (hzero x hn)
    simpa using hR hmem
  have hmom := hQ.lintegral_sq_integral_gmc_le hd hα hψc hψs hψ0 hψR
  have hen := lintegral_pathKernel_rzE_le (κ := α ^ 2) hC₁ hε z Q
  have hpt : ∀ᵐ H ∂normLGFLaw d, ENNReal.ofReal ((approxR (gmc α (gField α c H)) (dya k) w q - approxR (gmc α (gField α c H)) (dya k) w p) ^ 2) ≤
      (C₀ * K) ^ 2 * ENNReal.ofReal ((∫ x, ψ x ∂gmc α (id H)) ^ 2) := by
    filter_upwards [ae_ofReal_approxR_sub hd hα0 hα1 c hε w hpq] with H hH
    have hlf := isLocallyFiniteMeasure_gmc α H
    have hlfg := isLocallyFiniteMeasure_gmc α (gField α c H)
    have hX0 : 0 ≤ approxR (gmc α (gField α c H)) (dya k) w q - approxR (gmc α (gField α c H)) (dya k) w p :=
      sub_nonneg.2 (monotone_approxR hε w hpq)
    have hZ0 : 0 ≤ ∫ x, ψ x ∂gmc α H := integral_nonneg hψ0
    have hint : Integrable ψ (gmc α H) := hψc.integrable_of_hasCompactSupport hψs
    have hle : ENNReal.ofReal (approxR (gmc α (gField α c H)) (dya k) w q - approxR (gmc α (gField α c H)) (dya k) w p) ≤
        C₀ * K * ENNReal.ofReal (∫ x, ψ x ∂gmc α H) := by
      rw [hH, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hψ0), mul_assoc, ← lintegral_const_mul' _ _ hKt, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y => mul_le_mul' le_rfl ?_
      rw [timeKer_eq hε w hpq]
      by_cases hy : y ∈ cthickening r (w '' Icc p q)
      · exact mul_le_mul' (hK y hy) le_rfl
      · have : ψ y = 0 := hzero y hy
        rw [← hψ, this]
        simp
    calc _ = (ENNReal.ofReal (approxR (gmc α (gField α c H)) (dya k) w q - approxR (gmc α (gField α c H)) (dya k) w p)) ^ 2 := ENNReal.ofReal_pow hX0 2
      _ ≤ (C₀ * K * ENNReal.ofReal (∫ x, ψ x ∂gmc α H)) ^ 2 := pow_le_pow_left' hle 2
      _ = _ := by
        rw [mul_pow]
        congr 1
        exact (ENNReal.ofReal_pow hZ0 2).symm
  calc _ ≤ ∫⁻ H, (C₀ * K) ^ 2 * ENNReal.ofReal ((∫ x, ψ x ∂gmc α (id H)) ^ 2) ∂normLGFLaw d := lintegral_mono_ae hpt
    _ = (C₀ * K) ^ 2 * ∫⁻ H, ENNReal.ofReal ((∫ x, ψ x ∂gmc α (id H)) ^ 2) ∂normLGFLaw d :=
        lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKt))
    _ ≤ _ := mul_le_mul' le_rfl (hmom.trans (mul_le_mul' le_rfl hen))

/-- **The Campbell identity on a time interval**, for a cylinder test function. -/
theorem rect_eq (hd : 3 ≤ d) (hα : α ^ 2 + 2 < d) (hα0 : α ^ 2 + α * α < 1) (hα1 : α ^ 2 < 1) (c : ℝ) (w : PathR d) {p q : ℝ} (hpq : p ≤ q) (hw : ∀ u ∈ Icc p q, w u ≠ 0)
    (hE : pathEnergy (α ^ 2) (zOf w p) (q - p).toNNReal < ⊤) (hgood : ∀ᵐ H ∂normLGFLaw d, IsGoodClock (gmc α (gField α c H)) w)
    {J : Finset (TestRd d)} (f : (J → ℝ) →ᵇ ℝ≥0) :
    ∫⁻ H, cylF f H * ENNReal.ofReal (clkR (gmc α (gField α c H)) w q - clkR (gmc α (gField α c H)) w p) ∂normLGFLaw d =
      ∫⁻ u in Ioc p q, gbOf α c (cylF f) (w u) := by
  have hd2 : 2 ≤ d := by omega
  have hprob := isProbabilityMeasure_normLGFLaw (d := d) hd2
  obtain ⟨C, hC, hsq⟩ := exists_sq_bound hd hα hα0 hα1 c w hpq hw hE
  have hmx : ∀ (ε : ℝ) (_ : 0 < ε) (t : ℝ), Measurable fun H : DistRd d => approxR (gmc α (gField α c H)) ε w t := fun ε hε t =>
    Measurable.comp (g := fun x : ℝ × (DistRd d × PathR d) => approxR (gmc α x.2.1) ε x.2.2 x.1) (f := fun H : DistRd d => ((t, (gField α c H, w)) : ℝ × (DistRd d × PathR d)))
      (measurable_approxR_gmc α hε) (measurable_const.prodMk ((measurable_gField α c).prodMk measurable_const))
  have hmy : ∀ t : ℝ, Measurable fun H : DistRd d => clkR (gmc α (gField α c H)) w t := fun t =>
    Measurable.comp (g := fun x : DistRd d × PathR d => clkE α x t) (f := fun H : DistRd d => ((gField α c H, w) : DistRd d × PathR d))
      (measurable_clkE_left α t) ((measurable_gField α c).prodMk measurable_const)
  have h1 := tendsto_lintegral_mul_of_sq_bound (P := normLGFLaw d) (X := fun k H => approxR (gmc α (gField α c H)) (dya k) w q - approxR (gmc α (gField α c H)) (dya k) w p)
    (Y := fun H => clkR (gmc α (gField α c H)) w q - clkR (gmc α (gField α c H)) w p)
    (fun k => (hmx _ (dya_pos k) q).sub (hmx _ (dya_pos k) p)) ((hmy q).sub (hmy p))
    (fun k H => by
      have := isLocallyFiniteMeasure_gmc α (gField α c H)
      exact sub_nonneg.2 (monotone_approxR (dya_pos k) w hpq))
    (by
      filter_upwards [hgood] with H hH
      have := isLocallyFiniteMeasure_gmc α (gField α c H)
      exact (hH.tendsto_at q).sub (hH.tendsto_at p))
    hC hsq (f := cylF f) (measurable_cylF f) (M := nndist f 0) (fun H => ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f _))
  have h2 := tendsto_rect_right hd2 α c f w hw
  have e : ∀ k : ℕ, ∫⁻ H, cylF f H * ENNReal.ofReal (approxR (gmc α (gField α c H)) (dya k) w q - approxR (gmc α (gField α c H)) (dya k) w p) ∂normLGFLaw d =
      ∫⁻ u in Ioc p q, ∫⁻ y, ENNReal.ofReal (mollTest (dya k) (w u) y) * gbOf α c (cylF f) y := fun k =>
    lintegral_approxR_sub hd hα hα0 hα1 c (measurable_cylF f) (dya_pos k) w hpq
  simp_rw [e] at h1
  exact tendsto_nhds_unique h1 h2

end Fixed

end Rerooting
end GMCTilings
