import NonposCharge.Proofs.S08MeanFin

/-!
# Proposition 8.5 (`prop:conc`), part 21: the limits

`gC`, `gB` are `g`, `ḡ` on `Fld d`. If the graphs `G l` are all the graphs with rational endpoints, then `F_κ → F`, `dl → 0`, `g_κ → g`, `ḡ_κ → ḡ` as `κ → ∞`. `event_limit`: the passage from the first `N` coordinates to the noise.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs.Mean

variable {d : ℕ} {K : NoiseKernel d}
variable [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable (S : Setup K P) (ξ η : ℝ) (a : ℕ) (M : MarkData d) (G : ℕ → Set (Space d)) (k : ℕ)

/-- `g` -/
def gC (f : Fld d) : ℝ := S.gCap ξ η a M (co f)

/-- `ḡ` -/
def gB (f : Fld d) : ℝ := S.gBar ξ η a M (co f)

theorem gC_eq (f : Fld d) : gC S ξ η a M f = min (Real.log (mF S ξ η a M f / S.envC ξ η M.n)) (cap S ξ η M) := rfl

theorem gB_eq (f : Fld d) : gB S ξ η a M f = ∫ u, gC S ξ η a M (sh u f) ∂(uni d M.m) := rfl

variable {S ξ η a M G k}

theorem measurable_gC (hξ : 0 < ξ) (hM : M.Valid) : Measurable (gC S ξ η a M) := by
  have h : gC S ξ η a M = fun f => min (Real.log (mF S ξ η a M f / S.envC ξ η M.n)) (cap S ξ η M) := funext (gC_eq S ξ η a M)
  rw [h]
  exact ((measurable_mF hξ hM).div_const _).log.min measurable_const

theorem gC_nonneg (hξ : 0 < ξ) (hM : M.Valid) (f : Fld d) : 0 ≤ gC S ξ η a M f := by
  rw [gC_eq]
  refine le_min (Real.log_nonneg ?_) cap_pos.le
  rw [one_le_div (S.envC_pos hξ η M.n)]
  linarith [two_envC_le_mF (S := S) (η := η) (a := a) hξ hM f, S.envC_pos hξ η M.n]

theorem abs_gC_le (hξ : 0 < ξ) (hM : M.Valid) (f : Fld d) : |gC S ξ η a M f| ≤ cap S ξ η M := by
  rw [abs_of_nonneg (gC_nonneg hξ hM f), gC_eq]; exact min_le_right _ _

theorem gC_le_gk (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) (f : Fld d) : gC S ξ η a M f ≤ gk S ξ η a M G k f := by
  have hE := S.envC_pos hξ η M.n
  rw [gC_eq, gk]
  exact min_le_min_right _ (Real.log_le_log (div_pos (mF_pos hξ hM f) hE) (div_le_div_of_nonneg_right (mF_le_Fr hG f) hE.le))

section Limit

variable (hξ : 0 < ξ) (hM : M.Valid) (hG : ratSegGraphs d = range G)

omit [NeZero d] in
include hG in
theorem cat_mem (l : ℕ) : G l ∈ segGraphs d := ratSegGraphs_subset (hG ▸ mem_range_self l)

include hξ hM hG in
theorem tendsto_Fr (f : Fld d) : Tendsto (fun k => Fr S ξ η a M G k f) atTop (𝓝 (mF S ξ η a M f)) := by
  refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun k => hc.trans_le (mF_le_Fr (cat_mem hG) f), fun c hc => ?_⟩
  have hF := mF_pos hξ hM (S := S) (η := η) (a := a) f
  have h1 : (⨅ A ∈ ratSegGraphs d, S.markJ ξ η a M (co f) A) < ENNReal.ofReal c := by
    have h2 : S.markF ξ η a M (co f) = ⨅ A ∈ ratSegGraphs d, S.markJ ξ η a M (co f) A := markF_eq_rat S hξ η a M (zero_le_one.trans hM.one_le) fun j => (f j).continuous
    rw [← h2]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (markF_lt_top S ξ η a M _).ne).2 hc
  simp only [iInf_lt_iff] at h1
  obtain ⟨A, hA, h2⟩ := h1
  rw [hG] at hA
  obtain ⟨l, rfl⟩ := hA
  filter_upwards [eventually_ge_atTop l] with k hk
  exact (Fr_le f hk).trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt (Jr_ne_top f (cat_mem hG l))).1 h2)

include hξ hM hG in
theorem tendsto_dl (f : Fld d) : Tendsto (fun k => dl S ξ η a M G k f) atTop (𝓝 0) := by
  have hF := mF_pos hξ hM (S := S) (η := η) (a := a) f
  have h := (((tendsto_Fr hξ hM hG f (S := S) (η := η) (a := a)).div_const (mF S ξ η a M f)).sub_const 1).min (tendsto_const_nhds (x := (1 : ℝ)))
  rwa [div_self hF.ne', sub_self, min_eq_left zero_le_one] at h

include hξ hM hG in
theorem tendsto_gk (f : Fld d) : Tendsto (fun k => gk S ξ η a M G k f) atTop (𝓝 (gC S ξ η a M f)) := by
  have hF := mF_pos hξ hM (S := S) (η := η) (a := a) f
  exact (((tendsto_Fr hξ hM hG f).div_const _).log (div_pos hF (S.envC_pos hξ η M.n)).ne').min tendsto_const_nhds

include hξ hM hG in
theorem tendsto_gbk (f : Fld d) : Tendsto (fun k => gbk S ξ η a M G k f) atTop (𝓝 (gB S ξ η a M f)) := by
  rw [gB_eq]
  refine tendsto_integral_of_dominated_convergence (fun _ => cap S ξ η M) (fun k => ?_) (integrable_const _) (fun k => ae_of_all _ fun u => abs_gk_le hξ hM (cat_mem hG) _)
    (ae_of_all _ fun u => tendsto_gk hξ hM hG (sh u f))
  have h1 : Measurable fun u => sh u f := measurable_shp.comp (measurable_id.prodMk measurable_const)
  exact ((continuous_gk hξ hM (cat_mem hG)).measurable.comp h1).aestronglyMeasurable

include hξ hM hG in
theorem tendsto_int_dl [IsProbabilityMeasure P] : Tendsto (fun k => ∫ ω, dl S ξ η a M G k (lev S ω) ∂P) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := P) (F := fun k ω => dl S ξ η a M G k (lev S ω)) (f := fun _ => 0) (fun _ => 1)
    (fun k => ((measurable_dl hξ hM (cat_mem hG)).comp (measurable_lev S)).aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (dl_nonneg hξ hM (cat_mem hG) _)]; exact dl_le_one _) (ae_of_all _ fun ω => tendsto_dl hξ hM hG _)
  rwa [integral_zero] at h

include hξ hM hG in
theorem tendsto_int_gbk [IsProbabilityMeasure P] (E : Set Ω) :
    Tendsto (fun k => ∫ ω in E, gbk S ξ η a M G k (lev S ω) ∂P) atTop (𝓝 (∫ ω in E, gB S ξ η a M (lev S ω) ∂P)) :=
  tendsto_integral_of_dominated_convergence (fun _ => cap S ξ η M) (fun _ => ((measurable_gbk hξ hM (cat_mem hG)).comp (measurable_lev S)).aestronglyMeasurable) (integrable_const _)
    (fun _ => ae_of_all _ fun _ => abs_gbk_le hξ hM (cat_mem hG) _) (ae_of_all _ fun _ => tendsto_gbk hξ hM hG _)

end Limit

/-- The passage from functions of finitely many coordinates to an event. -/
theorem event_limit {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {E : Set X} (hE : MeasurableSet E) {g : X → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B)
    {φ : ℕ → X → ℝ} (hφ : ∀ N, Measurable (φ N)) (hφ1 : ∀ N x, φ N x ∈ Icc (0 : ℝ) 1) (h : Tendsto (fun N => ∫ x, |φ N x - E.indicator 1 x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ x, g x * φ N x ∂μ) atTop (𝓝 (∫ x in E, g x ∂μ)) := by
  have h1E : Measurable (E.indicator (1 : X → ℝ)) := measurable_one.indicator hE
  have hind : ∀ x, E.indicator (1 : X → ℝ) x ∈ Icc (0 : ℝ) 1 := fun x => by
    by_cases hx : x ∈ E
    · simp [hx]
    · simp [hx]
  have i1 : ∀ {ψ : X → ℝ}, Measurable ψ → (∀ x, ψ x ∈ Icc (0 : ℝ) 1) → Integrable (fun x => g x * ψ x) μ := fun {ψ} hψ hψ1 => by
    refine Integrable.of_bound (hg.mul hψ).aestronglyMeasurable B (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ1 x).1]
    exact (mul_le_mul (hB x) (hψ1 x).2 (hψ1 x).1 ((abs_nonneg _).trans (hB x))).trans_eq (mul_one _)
  have e1 : ∫ x in E, g x ∂μ = ∫ x, g x * E.indicator 1 x ∂μ := by
    rw [← integral_indicator hE]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ E
    · simp [hx]
    · simp [hx]
  have i2 : ∀ N, Integrable (fun x => |φ N x - E.indicator 1 x|) μ := fun N => by
    refine Integrable.of_bound ((hφ N).sub h1E).abs.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    have h2 := hφ1 N x
    have h3 := hind x
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  rw [e1, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) (by simpa using h.const_mul B)
  rw [← integral_sub (i1 (hφ N) (hφ1 N)) (i1 h1E hind), ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((i2 N).const_mul B) (ae_of_all _ fun x => ?_)
  rw [← mul_sub, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)

end NonposCharge.Proofs.Mean
