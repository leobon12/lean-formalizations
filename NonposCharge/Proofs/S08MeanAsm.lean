import NonposCharge.Proofs.S08MeanVar
import NonposCharge.Proofs.S08MeanSpl
import NonposCharge.Proofs.S08MeanCnd
import NonposCharge.Proofs.S08MeanDer

/-!
# Proposition 8.5 (`prop:conc`), part 19: the inequality for finitely many graphs and coordinates

`gbk f = ∫ g_κ(τ_u f) ϖ(du)`. `finite_step`: the inequality for `g_κ` and an event of the first `N` coordinates of the noise.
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

/-- `ḡ_κ` -/
def gbk (f : Fld d) : ℝ := ∫ u, gk S ξ η a M G k (sh u f) ∂(uni d M.m)

variable {S ξ η a M G k}

theorem abs_gk_le (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) (f : Fld d) : |gk S ξ η a M G k f| ≤ cap S ξ η M := by
  rw [abs_of_nonneg (gk_nonneg hξ hM hG f)]; exact gk_le_cap f

omit [NeZero d] in
theorem measurable_shp : Measurable fun p : Space d × Fld d => sh p.1 p.2 := continuous_sh.measurable

theorem measurable_gk_sh (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) : Measurable fun p : Space d × Fld d => gk S ξ η a M G k (sh p.1 p.2) :=
  (continuous_gk hξ hM hG).measurable.comp measurable_shp

theorem measurable_gbk (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) : Measurable (gbk S ξ η a M G k) :=
  (measurable_gk_sh hξ hM hG).stronglyMeasurable.integral_prod_left'.measurable

theorem abs_gbk_le (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) (f : Fld d) : |gbk S ξ η a M G k f| ≤ cap S ξ η M := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (cap S ξ η M)) (ae_of_all _ fun u => abs_gk_le hξ hM hG _)).trans ?_
  simp

theorem integral_param {X U F : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace F] (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure U) [IsProbabilityMeasure ν]
    {g : F → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ f, |g f| ≤ B) {s : U → F → F} (hs : Measurable fun p : U × F => s p.1 p.2) {l : X → F} (hl : Measurable l)
    (h : ∀ u, μ.map (fun x => s u (l x)) = μ.map l) : ∫ x, ∫ u, g (s u (l x)) ∂ν ∂μ = ∫ x, g (l x) ∂μ := by
  have h1 : Measurable fun p : X × U => g (s p.2 (l p.1)) := hg.comp (hs.comp (measurable_snd.prodMk (hl.comp measurable_fst)))
  have h2 : ∀ u, ∫ x, g (s u (l x)) ∂μ = ∫ x, g (l x) ∂μ := fun u => by
    have hu : Measurable fun x => s u (l x) := hs.comp (measurable_const.prodMk hl)
    rw [← integral_map (f := g) hu.aemeasurable hg.aestronglyMeasurable, h u, integral_map hl.aemeasurable hg.aestronglyMeasurable]
  rw [integral_integral_swap (f := fun x u => g (s u (l x)))]
  · simp [h2]
  · exact Integrable.of_bound h1.aestronglyMeasurable B (ae_of_all _ fun p => hB _)

/-- Stationarity: `E ḡ_κ = E g_κ`. -/
theorem integral_gbk (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) : ∫ ω, gbk S ξ η a M G k (lev S ω) ∂P = ∫ ω, gk S ξ η a M G k (lev S ω) ∂P := by
  have := S.whiteNoise.isProbabilityMeasure
  exact integral_param P (uni d M.m) (continuous_gk (S := S) (η := η) (a := a) (k := k) hξ hM hG).measurable (abs_gk_le hξ hM hG) measurable_shp (measurable_lev S) (map_sh S)

section Laws

variable {N : ℕ} {e : Fin N → WhiteNoiseIndex d}

theorem isProb_perp (S : Setup K P) (e : Fin N → WhiteNoiseIndex d) : IsProbabilityMeasure (P.map (perp S e)) := by
  have := S.whiteNoise.isProbabilityMeasure
  rw [isProbabilityMeasure_iff, Measure.map_apply (measurable_perp S e) .univ, preimage_univ, measure_univ]

theorem isProb_lev (S : Setup K P) : IsProbabilityMeasure (P.map (lev S)) := by
  have := S.whiteNoise.isProbabilityMeasure
  rw [isProbabilityMeasure_iff, Measure.map_apply (measurable_lev S) .univ, preimage_univ, measure_univ]

/-- the distribution of `(u, τ_u W)` -/
theorem law_sh (S : Setup K P) (he : Orthonormal ℝ e) (m : ℕ) :
    MeasurePreserving (fun p : GSpace N × (Fld d × Space d) => (p.2.2, sh p.2.2 (p.2.1 + kf K (Vb e p.1))))
      ((stdGaussian (GSpace N)).prod ((P.map (perp S e)).prod (uni d m))) ((uni d m).prod (P.map (lev S))) := by
  have := isProb_perp S e
  have := isProb_lev S
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : GSpace N × (Fld d × Space d) ≃ᵐ (GSpace N × Fld d) × Space d) _ _ :=
    (measurePreserving_prodAssoc (stdGaussian (GSpace N)) (P.map (perp S e)) (uni d m)).symm
  have h2 : MeasurePreserving (Prod.swap : (GSpace N × Fld d) × Space d → _) (((stdGaussian (GSpace N)).prod (P.map (perp S e))).prod (uni d m)) _ := Measure.measurePreserving_swap
  have hA := measurable_addV (K := K) e
  have hAm : Measurable fun p : GSpace N × Fld d => (p.1, p.2 + kf K (Vb e p.1)) := measurable_fst.prodMk hA
  have hsplit : ((stdGaussian (GSpace N)).prod (P.map (perp S e))).map (fun p => p.2 + kf K (Vb e p.1)) = P.map (lev S) := by
    have h := congrArg (Measure.map Prod.snd) (map_split S he)
    rw [Measure.map_map measurable_snd hAm, Measure.map_map measurable_snd ((measurable_xi S.whiteNoise e).prodMk (measurable_lev S))] at h
    exact h
  have h3 : MeasurePreserving (fun p : Space d × (GSpace N × Fld d) => (id p.1, sh p.1 (p.2.2 + kf K (Vb e p.2.1))))
      ((uni d m).prod ((stdGaussian (GSpace N)).prod (P.map (perp S e)))) ((uni d m).prod (P.map (lev S))) := by
    refine MeasurePreserving.skew_product (g := fun (u : Space d) (p : GSpace N × Fld d) => sh u (p.2 + kf K (Vb e p.1))) (MeasurePreserving.id _) (measurable_shp.comp (measurable_fst.prodMk (hA.comp measurable_snd))) (ae_of_all _ fun u => ?_)
    have hu : Measurable fun f : Fld d => sh u f := measurable_shp.comp (measurable_const.prodMk measurable_id)
    have e1 : (fun p : GSpace N × Fld d => sh u (p.2 + kf K (Vb e p.1))) = (fun f => sh u f) ∘ fun p => p.2 + kf K (Vb e p.1) := rfl
    change Measure.map (fun p : GSpace N × Fld d => sh u (p.2 + kf K (Vb e p.1))) _ = _
    rw [e1, ← Measure.map_map hu hA, hsplit, Measure.map_map hu (measurable_lev S)]
    exact map_sh S u
  exact h3.comp (h2.comp h1)

/-- the passage from the coordinates to the noise -/
theorem integral_split (S : Setup K P) (he : Orthonormal ℝ e) {H : Fld d → ℝ} (hH : Measurable H) {φ : GSpace N → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ f, |H f| ≤ B)
    (hφ1 : ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
    ∫ x, (∫ h, H (h + kf K (Vb e x)) ∂(P.map (perp S e))) * φ x ∂(stdGaussian (GSpace N)) = ∫ ω, H (lev S ω) * φ (xi S.W e ω) ∂P := by
  have := isProb_perp S e
  have hA := measurable_addV (K := K) e
  have hAm : Measurable fun p : GSpace N × Fld d => (p.1, p.2 + kf K (Vb e p.1)) := measurable_fst.prodMk hA
  have hF : Measurable fun p : GSpace N × Fld d => H p.2 * φ p.1 := (hH.comp measurable_snd).mul (hφ.comp measurable_fst)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h1 : Integrable (fun p : GSpace N × Fld d => H (p.2 + kf K (Vb e p.1)) * φ p.1) ((stdGaussian (GSpace N)).prod (P.map (perp S e))) := by
    refine Integrable.of_bound (hF.comp hAm).aestronglyMeasurable B (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ1 _).1]
    exact (mul_le_mul (hB _) (hφ1 _).2 (hφ1 _).1 hB0).trans_eq (mul_one _)
  have h2 := integral_map (μ := (stdGaussian (GSpace N)).prod (P.map (perp S e))) hAm.aemeasurable hF.aestronglyMeasurable
  rw [map_split S he, integral_map ((measurable_xi S.whiteNoise e).prodMk (measurable_lev S)).aemeasurable hF.aestronglyMeasurable] at h2
  rw [h2, integral_prod _ h1]
  exact integral_congr_ae (ae_of_all _ fun x => (integral_mul_const _ _).symm)

end Laws

end NonposCharge.Proofs.Mean
