import GMCTilings.Cone.ConeLaw
import GMCTilings.Cone.FaithfulWeak

/-!
# Lemma 5.3(a) and (5.r): the level mixtures, abstractly (block F)

The second factor `(Y, L)` is the law of everything that scales: the spherical part, and the Brownian paths when they are carried. A *dilation law* is a probability `L` on `Y`
with a jointly measurable action `D r` of `r > 0` that preserves `L` for each `r`. The zoom at level `b` is `(S, y) ↦ (θ_{σ_b} S, D_{r_b(S)} y)`. Then:

* `map_zoom_prod`: `Law(zoom_b) = Q_b ⊗ L` (T4 Lemma 5.3(a), T2C.10(a));
* `levelMix_eq_prod`: the level average of these laws is `av_{a,N} ⊗ L`;
* `abs_levelMix_sub_le`: (5.r), (2C.c): in total variation on the whole space `C(ℝ,ℝ) × Y`, with the bound of (2.c).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace GMCTilings
namespace Rerooting

open Cone

variable {Y : Type*} [MeasurableSpace Y]

/-- `L` is a law on `Y`, invariant under each dilation `D r`, which is jointly measurable in `(r, y)`. -/
structure DilationLaw (L : Measure Y) (D : Ioi (0 : ℝ) → Y → Y) : Prop where
  prob : IsProbabilityMeasure L
  measurable : Measurable fun p : Ioi (0 : ℝ) × Y => D p.1 p.2
  invariant : ∀ r, L.map (D r) = L

/-- The zoom at level `b`: `(S, y) ↦ (θ_{σ_b} S, D_{r_b(S)} y)`. -/
noncomputable def zoom (κ b : ℝ) (D : Ioi (0 : ℝ) → Y → Y) (p : C(ℝ, ℝ) × Y) : C(ℝ, ℝ) × Y :=
  (recenterM κ (b, p.1), D (radiusOf κ b p.1) p.2)

variable {L : Measure Y} {D : Ioi (0 : ℝ) → Y → Y} {κ : ℝ}

theorem DilationLaw.measurable_apply (hL : DilationLaw L D) (r : Ioi (0 : ℝ)) : Measurable (D r) :=
  hL.measurable.comp measurable_prodMk_left

theorem measurable_radiusOf_uncurry (hκ : 0 < κ) : Measurable fun p : ℝ × C(ℝ, ℝ) => radiusOf κ p.1 p.2 :=
  (Real.measurable_exp.comp (measurable_fpM hκ).neg).subtype_mk

theorem measurable_zoom_uncurry (hL : DilationLaw L D) (hκ : 0 < κ) :
    Measurable fun q : ℝ × (C(ℝ, ℝ) × Y) => zoom κ q.1 D q.2 := by
  refine ((measurable_recenterM hκ).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk ?_
  exact hL.measurable.comp (((measurable_radiusOf_uncurry hκ).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))

theorem measurable_zoom (hL : DilationLaw L D) (hκ : 0 < κ) (b : ℝ) : Measurable (zoom κ b D) :=
  (measurable_zoom_uncurry hL hκ).comp measurable_prodMk_left

/-- The mass of the section of `E` at `S`. -/
noncomputable def sectionMass (L : Measure Y) (E : Set (C(ℝ, ℝ) × Y)) (S : C(ℝ, ℝ)) : ℝ≥0∞ := L (Prod.mk S ⁻¹' E)

theorem measurable_sectionMass [SFinite L] {E : Set (C(ℝ, ℝ) × Y)} (hE : MeasurableSet E) : Measurable (sectionMass L E) :=
  measurable_measure_prodMk_left hE

variable {P : Measure C(ℝ, ℝ)}

/-- Fubini at a level: the mass of `zoom_b⁻¹ E` is the integral of the section mass at `θ_{σ_b} S`. -/
theorem prod_preimage_zoom [SFinite P] (hL : DilationLaw L D) (hκ : 0 < κ) (b : ℝ) {E : Set (C(ℝ, ℝ) × Y)}
    (hE : MeasurableSet E) :
    (P.prod L) (zoom κ b D ⁻¹' E) = ∫⁻ S, sectionMass L E (recenterM κ (b, S)) ∂P := by
  have := hL.prob
  rw [Measure.prod_apply (measurable_zoom hL hκ b hE)]
  refine lintegral_congr fun S => ?_
  have hset : Prod.mk S ⁻¹' (zoom κ b D ⁻¹' E) = D (radiusOf κ b S) ⁻¹' (Prod.mk (recenterM κ (b, S)) ⁻¹' E) := rfl
  rw [hset, ← Measure.map_apply (hL.measurable_apply _) (measurable_prodMk_left hE), hL.invariant]
  rfl

/-- **Lemma 5.3(a), at a level**: `Law(θ_{σ_b} S, D_{r_b} y) = Q_b ⊗ L`. -/
theorem map_zoom_prod [IsProbabilityMeasure P] (hP : ∀ᵐ S ∂P, IsSublinear S) (hL : DilationLaw L D) (hκ : 0 < κ) (b : ℝ) :
    (P.prod L).map (zoom κ b D) = (levelLaw P κ b).prod L := by
  have := hL.prob
  have hm : Measurable fun S => recenterM κ (b, S) := (measurable_recenterM hκ).comp measurable_prodMk_left
  ext E hE
  have hsm : AEMeasurable (fun S => recenterM κ (b, S)) P := hm.aemeasurable
  have hprob : IsProbabilityMeasure (levelLaw P κ b) := by
    rw [levelLaw_eq_map hP]
    exact inferInstance
  rw [Measure.map_apply (measurable_zoom hL hκ b) hE, prod_preimage_zoom hL hκ b hE, Measure.prod_apply hE, levelLaw_eq_map hP,
    lintegral_map (measurable_measure_prodMk_left hE) hm]
  rfl

/-- The level mixture `N⁻¹ ∫_a^{a+N} Law(zoom_b) db`. -/
noncomputable def levelMix (P : Measure C(ℝ, ℝ)) (L : Measure Y) (κ : ℝ) (D : Ioi (0 : ℝ) → Y → Y) (a N : ℝ) :
    Measure (C(ℝ, ℝ) × Y) :=
  (ENNReal.ofReal N)⁻¹ • (volume.restrict (Ioc a (a + N))).bind fun b => (P.prod L).map (zoom κ b D)

theorem measurable_map_zoom [SFinite P] (hL : DilationLaw L D) (hκ : 0 < κ) :
    Measurable fun b : ℝ => (P.prod L).map (zoom κ b D) := by
  have := hL.prob
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  simp_rw [Measure.map_apply (measurable_zoom hL hκ _) hE]
  exact measurable_measure_prodMk_left (measurable_zoom_uncurry hL hκ hE)

theorem levelMix_apply [SFinite P] (hL : DilationLaw L D) (hκ : 0 < κ) (a N : ℝ) {E : Set (C(ℝ, ℝ) × Y)} (hE : MeasurableSet E) :
    levelMix P L κ D a N E = (ENNReal.ofReal N)⁻¹ * ∫⁻ b in Ioc a (a + N), (P.prod L) (zoom κ b D ⁻¹' E) := by
  rw [levelMix, Measure.smul_apply, smul_eq_mul, Measure.bind_apply hE (measurable_map_zoom hL hκ).aemeasurable]
  simp_rw [Measure.map_apply (measurable_zoom hL hκ _) hE]

theorem isProbabilityMeasure_levelLaw [IsProbabilityMeasure P] (hP : ∀ᵐ S ∂P, IsSublinear S) (hκ : 0 < κ) (b : ℝ) :
    IsProbabilityMeasure (levelLaw P κ b) := by
  rw [levelLaw_eq_map hP]
  exact inferInstance

/-- The level mixture is `av_{a,N} ⊗ L`. -/
theorem levelMix_eq_prod (hP : RecordLaw P κ) (hL : DilationLaw L D) (a N : ℝ) :
    levelMix P L κ D a N = (levelAvg P κ a N).prod L := by
  have := hP.prob
  have := hL.prob
  have hκ := hP.pos
  have hsub := hP.sublinear
  have hm : Measurable (levelLaw P κ) := measurable_levelLaw hκ hsub
  refine Measure.ext fun E hE => ?_
  rw [levelMix_apply hL hκ a N hE, Measure.prod_apply hE, levelAvg, lintegral_smul_measure, smul_eq_mul,
    Measure.lintegral_bind hm.aemeasurable (measurable_measure_prodMk_left hE).aemeasurable]
  congr 1
  refine lintegral_congr fun b => ?_
  have := isProbabilityMeasure_levelLaw hsub hκ b
  rw [← Measure.map_apply (measurable_zoom hL hκ b) hE, map_zoom_prod hsub hL hκ b, Measure.prod_apply hE]

/-- `av_{a,N}` is a probability. -/
theorem isProbabilityMeasure_levelAvg (hP : RecordLaw P κ) (a : ℝ) {N : ℝ} (hN : 0 < N) :
    IsProbabilityMeasure (levelAvg P κ a N) := by
  have := hP.prob
  refine ⟨?_⟩
  rw [levelAvg, Measure.smul_apply, smul_eq_mul, Measure.bind_apply MeasurableSet.univ
    (measurable_levelLaw hP.pos hP.sublinear).aemeasurable]
  have h1 : ∀ b, levelLaw P κ b univ = 1 := fun b => by
    have := isProbabilityMeasure_levelLaw hP.sublinear hP.pos b
    exact measure_univ
  simp_rw [h1]
  rw [lintegral_one, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc,
    show a + N - a = N by ring]
  exact ENNReal.inv_mul_cancel (by simpa using hN) ENNReal.ofReal_ne_top

/-- Total variation does not increase under the product with a fixed law: from `|μ(B) - ν(B)| ≤ δ` on `C(ℝ,ℝ)` to `|(μ ⊗ L)(E) - (ν ⊗ L)(E)| ≤ δ`. -/
theorem abs_prod_sub_le {μ ν : Measure C(ℝ, ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure L] {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ B, MeasurableSet B → |μ.real B - ν.real B| ≤ δ) {E : Set (C(ℝ, ℝ) × Y)} (hE : MeasurableSet E) :
    |(μ.prod L).real E - (ν.prod L).real E| ≤ δ := by
  have hf : Measurable fun S : C(ℝ, ℝ) => L.real (Prod.mk S ⁻¹' E) :=
    (measurable_measure_prodMk_left hE).ennreal_toReal
  have h0 : ∀ S : C(ℝ, ℝ), 0 ≤ L.real (Prod.mk S ⁻¹' E) := fun _ => measureReal_nonneg
  have h1 : ∀ S : C(ℝ, ℝ), L.real (Prod.mk S ⁻¹' E) ≤ 1 := fun _ => measureReal_le_one
  have hle : ∀ {μ ν : Measure C(ℝ, ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      (∀ B, MeasurableSet B → |μ.real B - ν.real B| ≤ δ) → (μ.prod L).real E ≤ (ν.prod L).real E + δ := by
    intro μ ν _ _ h
    have hB : ∀ B, MeasurableSet B → μ B ≤ ν B + ENNReal.ofReal δ := fun B hB => by
      have h2 := (abs_le.1 (h B hB)).2
      have h3 : μ.real B ≤ ν.real B + δ := by linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ B), ← ENNReal.ofReal_toReal (measure_ne_top ν B),
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg hδ]
      exact ENNReal.ofReal_le_ofReal h3
    have h4 := lintegral_ofReal_le_of_measure_le hf h0 h1 hB hδ
    have e : ∀ {m : Measure C(ℝ, ℝ)} [IsProbabilityMeasure m], ∫⁻ S, ENNReal.ofReal (L.real (Prod.mk S ⁻¹' E)) ∂m = m.prod L E := by
      intro m _
      rw [Measure.prod_apply hE]
      refine lintegral_congr fun S => ?_
      exact ENNReal.ofReal_toReal (measure_ne_top L _)
    rw [e, e, one_mul] at h4
    rw [measureReal_def, measureReal_def]
    have htop : ((ν.prod L) E + ENNReal.ofReal δ) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
    have := ENNReal.toReal_mono htop h4
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ] at this
  rw [abs_le]
  constructor
  · have := hle (μ := ν) (ν := μ) (fun B hB => by rw [abs_sub_comm]; exact h B hB)
    linarith
  · have := hle (μ := μ) (ν := ν) h
    linarith

/-- **(5.r), (2C.c)**: for all `a` and `N > 0`, in total variation on the whole space `C(ℝ,ℝ) × Y`, the level mixture is within the bound of (2.c) of `P^rec ⊗ L`. Images under any measurable
map that does not depend on the level are `E = T⁻¹ A`. -/
theorem abs_levelMix_sub_le (hP : RecordLaw P κ) (hL : DilationLaw L D) {cS : ℝ} (hc : ∀ T : ℝ, 0 ≤ T → ∫ S, |S T| ∂P ≤ √T + cS)
    (a : ℝ) {N : ℝ} (hN : 0 < N) {E : Set (C(ℝ, ℝ) × Y)} (hE : MeasurableSet E) :
    |(levelMix P L κ D a N).real E - ((palmLaw P κ).prod L).real E| ≤
      (|a| + (2 * ∫ S, drawdown κ S 0 ∂P + cS) + √(N / κ)) / N := by
  have := hL.prob
  have := isProbabilityMeasure_levelAvg hP a hN
  have := hP.isProbabilityMeasure_palmLaw
  have hc0 : 0 ≤ cS := by
    have h := hc 0 le_rfl
    have h' : 0 ≤ ∫ S, |S 0| ∂P := integral_nonneg fun _ => abs_nonneg _
    simpa using h'.trans h
  have hD : 0 ≤ ∫ S, drawdown κ S 0 ∂P := integral_nonneg_of_ae (by
    filter_upwards [hP.sublinear] with S hS using drawdown_nonneg hP.pos hS 0)
  have hδ : 0 ≤ (|a| + (2 * ∫ S, drawdown κ S 0 ∂P + cS) + √(N / κ)) / N := by positivity
  rw [levelMix_eq_prod hP hL]
  exact abs_prod_sub_le hδ (fun B hB => hP.abs_levelAvg_sub_palmLaw_le hc a hN hB) hE

end Rerooting
end GMCTilings
