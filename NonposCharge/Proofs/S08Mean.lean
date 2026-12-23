import NonposCharge.Proofs.S08MeanLim

/-!
# Proposition 8.5 (`prop:conc`): `low_event_mean`

The graphs with rational endpoints are enumerated. For the first `κ+1` of them and an event of the first `N` coordinates of the noise the inequality is `finite_step`, with `V ≤ A (s+1) + A' n E[dl]` from
`exists_V_bound`. Then `N → ∞`, `κ → ∞`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d]

open Mean in
/-- **Proposition 8.5** (`prop:conc`). -/
theorem low_event_mean (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {Cpp : ℝ} (hC : IsFloorConst K Cpp) :
    ∃ C : ℝ, 0 < C ∧ ∀ η ∈ Ioc (0 : ℝ) (1 / 200), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (S : Setup K P) (M : MarkData d), M.Valid → (M.m : ℝ) ≤ S.sN ξ η M.n → M.lam ≤ S.sN ξ η M.n →
      ∀ E : Set Ω, MeasurableSet[noiseBlockSigma P S.W univ] E → 0 < P E →
        ∫ ω, S.gCap ξ η (expA ξ Cpp) M (S.levels ω) ∂P ≤
          (P E).toReal⁻¹ * ∫ ω in E, S.gBar ξ η (expA ξ Cpp) M (S.levels ω) ∂P +
            C * M.lam * √(Real.log (Real.exp 1 / (P E).toReal)) +
            C * √((S.sN ξ η M.n + 1) / (P E).toReal) := by
  obtain ⟨A, A', hA, hA', hV⟩ := exists_V_bound hd K hξ hq hC
  obtain ⟨C, hC0, hfin⟩ := finite_step K
  refine ⟨C + √A, by positivity, fun η hη {Ω _ P} S M hM hms hls E hE hPE => ?_⟩
  have hP := S.whiteNoise.isProbabilityMeasure
  set a := expA ξ Cpp
  set p := (P E).toReal with hp
  have hp0 : 0 < p := ENNReal.toReal_pos hPE.ne' (measure_ne_top _ _)
  have hl : 0 ≤ M.lam := zero_le_one.trans hM.one_le
  have hs := S.one_le_sN ξ η M.n
  have hEm : MeasurableSet E := hE.1
  obtain ⟨G, hG⟩ := countable_ratSegGraphs (d := d).exists_eq_range ⟨_, singleton_mem_ratSegGraphs⟩
  have hGs := cat_mem hG
  obtain ⟨φ, hφ, hφ1, hφp, hφE⟩ := approx_event S.whiteNoise hE
  set L := C * M.lam * √(Real.log (Real.exp 1 / p)) with hL
  set V : ℕ → ℝ := fun k => A * (S.sN ξ η M.n + 1) + A' * M.n * ∫ ω, dl S ξ η a M G k (lev S ω) ∂P with hVd
  -- the inequality for `g_κ`
  have step : ∀ k, ∫ ω, gC S ξ η a M (lev S ω) ∂P ≤ 1 / p * ∫ ω in E, gbk S ξ η a M G k (lev S ω) ∂P + L + √(V k / p) := fun k => by
    have hd0 : 0 ≤ ∫ ω, dl S ξ η a M G k (lev S ω) ∂P := integral_nonneg fun ω => dl_nonneg hξ hM hGs _
    have hdm := (measurable_dl (S := S) (η := η) (a := a) (k := k) hξ hM hGs).comp (measurable_lev S)
    have hdi : Integrable (fun ω => dl S ξ η a M G k (lev S ω)) P :=
      Integrable.of_bound hdm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (dl_nonneg hξ hM hGs _)]; exact dl_le_one _)
    have hA1 : 0 ≤ A * (S.sN ξ η M.n + 1) := by positivity
    have hA2 : 0 ≤ A' * (M.n : ℝ) := by positivity
    have hV0 : 0 ≤ V k := by positivity
    have hVk := hV η hη S M hM hms hls G k hGs
    rw [← ofReal_integral_eq_lintegral_ofReal hdi (ae_of_all _ fun ω => dl_nonneg hξ hM hGs _), ← ENNReal.ofReal_mul hA2, ← ENNReal.ofReal_add hA1 (by positivity)] at hVk
    have h1 : ∀ N, ∫ ω, gk S ξ η a M G k (lev S ω) ∂P ≤ 1 / p * ∫ ω, gbk S ξ η a M G k (lev S ω) * φ N (xi S.W (eb d N) ω) ∂P + L + √(V k / p) := fun N =>
      hfin S hξ hM hGs hV0 hVk (hφ N) (hφ1 N) (hφp N) hp0
    have h2 := event_limit P hEm ((measurable_gbk (S := S) (η := η) (a := a) (k := k) hξ hM hGs).comp (measurable_lev S)) (fun ω => abs_gbk_le hξ hM hGs _)
      (φ := fun N ω => φ N (xi S.W (eb d N) ω)) (fun N => (hφ N).comp (measurable_xi S.whiteNoise _)) (fun N ω => hφ1 N _) hφE
    refine le_trans ?_ (ge_of_tendsto' (((h2.const_mul (1 / p)).add_const L).add_const _) h1)
    refine integral_mono (Integrable.of_bound ((measurable_gC hξ hM).comp (measurable_lev S)).aestronglyMeasurable _ (ae_of_all _ fun ω => abs_gC_le hξ hM _))
      (Integrable.of_bound ((continuous_gk hξ hM hGs).measurable.comp (measurable_lev S)).aestronglyMeasurable _ (ae_of_all _ fun ω => abs_gk_le hξ hM hGs _)) fun ω => gC_le_gk hξ hM hGs _
  -- all the graphs
  have hVl : Tendsto V atTop (𝓝 (A * (S.sN ξ η M.n + 1))) := by
    have := ((tendsto_int_dl (S := S) (η := η) (a := a) hξ hM hG).const_mul (A' * M.n)).const_add (A * (S.sN ξ η M.n + 1))
    rwa [mul_zero, add_zero] at this
  have hlim := ge_of_tendsto' ((((tendsto_int_gbk hξ hM hG E).const_mul (1 / p)).add_const L).add (hVl.div_const p).sqrt) step
  have e1 : ∀ ω, gC S ξ η a M (lev S ω) = S.gCap ξ η a M (S.levels ω) := fun ω => by rw [gC, co_lev]
  have e2 : ∀ ω, gB S ξ η a M (lev S ω) = S.gBar ξ η a M (S.levels ω) := fun ω => by rw [gB, co_lev]
  simp only [e1, e2] at hlim
  refine hlim.trans ?_
  have e3 : √(A * (S.sN ξ η M.n + 1) / p) = √A * √((S.sN ξ η M.n + 1) / p) := by rw [mul_div_assoc, Real.sqrt_mul hA.le]
  have h3 : 0 ≤ √A * M.lam * √(Real.log (Real.exp 1 / p)) := by positivity
  have h4 : 0 ≤ C * √((S.sN ξ η M.n + 1) / p) := by positivity
  rw [e3, one_div, hL]
  linarith

end NonposCharge.Proofs
