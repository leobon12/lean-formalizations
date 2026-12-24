import StrongConfluence.PrpMain
import StrongConfluence.NoiCanon
import StrongConfluence.NrmMeas
import Mathlib.Probability.Kernel.CondDistrib

/-!
# The short cut, for every whole-space field, with the same law for all `(z,r)`

* `descend`: a random bound `Y(ω)` for a quantity of `g(ω)` can be replaced by `Z(g) = E[Y | g]`, which is a function of `g`; no event about the quantity has to be measurable.
* **`short_law`**: the short cut with `Y_{z,r} = Z(k_{z,r})`, `k_{z,r} = h(z + r·) - h_r(z)`, `Z` one measurable function on distributions. So the law of `Y_{z,r}` does not depend on `h`, `z`, `r` (`map_loc`).
* `short_field`: the same as existence of `Y`, for one shell.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric StrongConfluence.Noi StrongConfluence.Nrm
open NonposCharge hiding cbox_mono isCompact_cbox
open AllChargeCovariance hiding intDist
open scoped ENNReal

namespace StrongConfluence.Prp

/-- Jensen for powers, probability measures -/
theorem rpow_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) : (∫⁻ ω, f ω ∂μ) ^ p ≤ ∫⁻ ω, f ω ^ p ∂μ := by
  have h := eLpNorm'_le_eLpNorm'_of_exponent_le one_pos hp μ hf.aestronglyMeasurable
  simp only [eLpNorm', enorm_eq_self, ENNReal.rpow_one, div_one] at h
  have h1 := ENNReal.rpow_le_rpow h (by linarith : 0 ≤ p)
  rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by linarith), ENNReal.rpow_one] at h1

/-- **A random bound becomes a function of `g`.** -/
theorem descend {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {G E : Type*} [MeasurableSpace G] [MeasurableSpace E] (hE : MeasurableSet (diagonal E)) {g : Ω → G} (hg : Measurable g)
    {N : G → E} (hN : AEMeasurable N (μ.map g)) {Y : Ω → ℝ} (hY : Measurable Y) (hfin : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ ≠ ∞) {p : E → ℝ → Prop} (hmono : ∀ e y y', y ≤ y' → p e y → p e y')
    (h : ∀ᵐ ω ∂μ, p (N (g ω)) (Y ω)) : ∃ Z : G → ℝ, Measurable Z ∧ (∀ x, 0 ≤ Z x) ∧ (∀ s : ℝ, 1 ≤ s → ∫⁻ x, ENNReal.ofReal (Z x) ^ s ∂(μ.map g) ≤ ∫⁻ ω, ENNReal.ofReal (Y ω) ^ s ∂μ) ∧
      ∀ᵐ x ∂(μ.map g), p (N x) (Z x) := by
  have hprob : IsProbabilityMeasure (μ.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  obtain ⟨N', hN', hNe⟩ := hN
  set κ : Kernel G Ω := condDistrib id g μ with hκ
  have hcomp : (μ.map g) ⊗ₘ κ = μ.map fun ω => (g ω, ω) := compProd_map_condDistrib hg.aemeasurable aemeasurable_id
  have hgm : Measurable fun ω => (g ω, ω) := hg.prodMk measurable_id
  have hint : ∀ f : Ω → ℝ≥0∞, Measurable f → ∫⁻ x, ∫⁻ ω, f ω ∂(κ x) ∂(μ.map g) = ∫⁻ ω, f ω ∂μ := fun f hf => by
    have h1 := Measure.lintegral_compProd (μ := μ.map g) (κ := κ) (f := fun x : G × Ω => f x.2) (hf.comp measurable_snd)
    rw [hcomp] at h1
    exact h1.symm.trans (lintegral_map (f := fun x : G × Ω => f x.2) (hf.comp measurable_snd) hgm)
  have hYm := hY.ennreal_ofReal
  have hZm : Measurable fun x => ∫⁻ ω, ENNReal.ofReal (Y ω) ∂(κ x) := hYm.lintegral_kernel
  have hZfin : ∀ᵐ x ∂(μ.map g), ∫⁻ ω, ENNReal.ofReal (Y ω) ∂(κ x) < ∞ := ae_lt_top hZm (by rw [hint _ hYm]; exact hfin)
  refine ⟨fun x => (∫⁻ ω, ENNReal.ofReal (Y ω) ∂(κ x)).toReal, hZm.ennreal_toReal, fun _ => ENNReal.toReal_nonneg, fun s hs => ?_, ?_⟩
  · rw [← hint _ (hYm.pow_const s)]
    exact lintegral_mono fun x => (ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (by linarith)).trans (rpow_lintegral_le hYm hs)
  · have hset : MeasurableSet {x : G × Ω | N' x.1 = N' (g x.2)} := ((hN'.comp measurable_fst).prodMk ((hN'.comp hg).comp measurable_snd)) hE
    have a1 : ∀ᵐ x ∂((μ.map g) ⊗ₘ κ), N' x.1 = N' (g x.2) := by
      rw [hcomp]; exact (ae_map_iff hgm.aemeasurable hset).2 (ae_of_all _ fun _ => rfl)
    have hsnd : MeasurePreserving (Prod.snd : G × Ω → Ω) ((μ.map g) ⊗ₘ κ) μ := ⟨measurable_snd, by rw [hcomp, Measure.map_map measurable_snd hgm]; exact Measure.map_id⟩
    have a2 : ∀ᵐ x ∂((μ.map g) ⊗ₘ κ), p (N' (g x.2)) (Y x.2) := hsnd.quasiMeasurePreserving.ae (p := fun ω => p (N' (g ω)) (Y ω)) (by
      filter_upwards [h, ae_of_ae_map hg.aemeasurable hNe] with ω h1 h2; rwa [← h2])
    filter_upwards [Measure.ae_ae_of_ae_compProd (a1.and a2), hZfin, hNe] with x h1 h2 h3
    obtain ⟨ω, hω, hle⟩ := exists_notMem_null_le_lintegral (μ := κ x) hYm.aemeasurable (ae_iff.1 h1)
    obtain ⟨e1, e2⟩ := not_not.1 hω
    rw [h3, e1]
    refine hmono _ _ _ ?_ e2
    exact (ENNReal.ofReal_le_iff_le_toReal h2.ne).1 hle

theorem diagonal_metrics {d : ℕ} : MeasurableSet (diagonal (LSCMetric (Space d))) := by
  have h := Appendix.epigraph_topology (Space d × Space d)
  have := h.1
  have := h.2.1
  have := Nrm.secondCountable_metrics (d := d)
  have : T2Space (LSCMetric (Space d)) := LSCMetric.isEmbedding_toEpigraph.t2Space
  exact isClosed_diagonal.measurableSet

variable {d : ℕ} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-- **The short cut**: one function `Z` of the field for each `(a,δ)`; `Y_{z,r} = Z(k_{z,r})`. Constants depend on `b₀`, `η`, `p` (and `D`) only. -/
theorem short_law (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) (b₀ : ℝ) {η : ℝ} (hη : 0 < η) : ∃ C : ℝ → ℝ, (∀ p, 0 < C p) ∧ ∀ a δ : ℝ, 0 < a → 0 < δ → δ ≤ 1 → a + δ ≤ b₀ →
    ∃ Z : Dist (Space d) → ℝ, Measurable Z ∧ (∀ g, 0 ≤ Z g) ∧ (∀ p : ℝ, 1 ≤ p → ∫⁻ g, ENNReal.ofReal (Z g) ^ p ∂(law (rho0 d)) ≤ ENNReal.ofReal (C p * δ ^ (-C p))) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)), IsWholeSpaceField h P → ∀ (z : Space d) (r : ℝ), 0 < r →
        ∀ᵐ ω ∂P, Short (nrm ξ ρ D (h ω)).toExtMetric z r a (a + δ) η (ENNReal.ofReal (Nrm.unit ξ q (h ω) r z * Z (loc (h ω) r z))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨K, -⟩ := exists_kernel d
  obtain ⟨C, hC, H⟩ := short_cut_unit (ρ := ρ) K hd hξ hD b₀ hη
  refine ⟨C, hC, fun a δ ha hδ hδ1 hab => ?_⟩
  have hS := isWholeSpaceField (canon K)
  obtain ⟨Y, h1, h2, h3, h4⟩ := H (canon K) a δ ha hδ hδ1 hab
  have hg : Measurable fun ω => loc (field (canon K) ω) 1 0 := (measurable_loc 1 0).comp (Noi.measurable_field (canon K))
  have hlaw := map_loc (by omega : 1 ≤ d) hS one_pos (0 : Space d)
  have key : ∀ᵐ ω ∂(P₀ d), Short (nrm ξ ρ D (loc (field (canon K) ω) 1 0)).toExtMetric 0 1 a (a + δ) η (ENNReal.ofReal (Y ω)) := by
    filter_upwards [h4, (as_scaling (by omega) hD 0 one_pos).field (inv_scalingAt one_pos 0) (P₀ d) _ hS] with ω g1 g2
    have hu := unit_pos one_pos ξ q (field (canon K) ω) 0
    rw [ENNReal.ofReal_mul hu.le] at g1
    exact (short_scaling hu one_pos (fun u v => g2 u v) a (a + δ) η _).1 g1
  obtain ⟨Z, z1, z2, z3, z4⟩ := descend (p := fun (E : LSCMetric (Space d)) y => Short E.toExtMetric 0 1 a (a + δ) η (ENNReal.ofReal y)) (N := nrm ξ ρ D) diagonal_metrics hg (by rw [hlaw]; exact aemeasurable_nrm_law (by omega) hD _) h1
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by simpa using h3 1 zero_le_one)) (fun E y y' hy hE => hE.mono (ENNReal.ofReal_le_ofReal hy)) key
  rw [hlaw] at z3 z4
  refine ⟨Z, z1, z2, fun p hp => (z3 p hp).trans (h3 p (by linarith)), fun {Ω _} P _ h hh z r hr => ?_⟩
  have hm : Measurable fun ω => loc (h ω) r z := (measurable_loc r z).comp (Pin.field_iff.1 hh).measurable
  rw [← map_loc (by omega : 1 ≤ d) hh hr z] at z4
  filter_upwards [ae_of_ae_map hm.aemeasurable z4, (as_scaling (by omega) hD z hr).field (inv_scalingAt hr z) P h hh] with ω g1 g2
  have hu := unit_pos hr ξ q (h ω) z
  rw [ENNReal.ofReal_mul hu.le]
  exact (short_scaling hu hr (fun u v => g2 u v) a (a + δ) η _).2 g1

/-- The short cut: for every whole-space field and every shell `z + r·A(a,a+δ)` there is `Y` -/
theorem short_field (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) (b₀ : ℝ) {η : ℝ} (hη : 0 < η) : ∃ C : ℝ → ℝ, (∀ p, 0 < C p) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)), IsWholeSpaceField h P → ∀ (z : Space d) (r a δ : ℝ), 0 < r → 0 < a → 0 < δ → δ ≤ 1 → a + δ ≤ b₀ →
      ∃ Y : Ω → ℝ, Measurable Y ∧ (∀ ω, 0 ≤ Y ω) ∧ (∀ p : ℝ, 1 ≤ p → ∫⁻ ω, ENNReal.ofReal (Y ω) ^ p ∂P ≤ ENNReal.ofReal (C p * δ ^ (-C p))) ∧
        ∀ᵐ ω ∂P, Short (nrm ξ ρ D (h ω)).toExtMetric z r a (a + δ) η (ENNReal.ofReal (Nrm.unit ξ q (h ω) r z * Y ω)) := by
  obtain ⟨C, hC, H⟩ := short_law hd hξ hD b₀ hη
  refine ⟨C, hC, fun {Ω _} P _ h hh z r a δ hr ha hδ hδ1 hab => ?_⟩
  obtain ⟨Z, z1, z2, z3, z4⟩ := H a δ ha hδ hδ1 hab
  have hm : Measurable fun ω => loc (h ω) r z := (measurable_loc r z).comp (Pin.field_iff.1 hh).measurable
  refine ⟨fun ω => Z (loc (h ω) r z), z1.comp hm, fun _ => z2 _, fun p hp => ?_, z4 P h hh z r hr⟩
  have h1 := z3 p hp
  rwa [← map_loc (by omega : 1 ≤ d) hh hr z, lintegral_map (z1.ennreal_ofReal.pow_const p) hm] at h1

end StrongConfluence.Prp
