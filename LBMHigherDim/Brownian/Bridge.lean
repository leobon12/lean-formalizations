import LBMHigherDim.Brownian.Reversal
import LBMHigherDim.Brownian.StrongMarkov

/-!
# Brownian bridges (blueprint L3, (Br0)–(Br4), Lemma L3.0a)

The bridge law `P_{x,y,t}` is the law of `Γ_{x,y,t}(W)` (prototype `bridge`, `bridgePath`).

* `measurable_bridgePath_uncurry`, `measurable_bridge`, `measurable_lintegral_bridge`: **(Br4)** (Borel kernel);
  `continuousOn_bridgePath`, `continuous_bridgePath_right`: continuity of `Γ` in `(x, y, t)`, `t > 0`;
* `bridge_map_revPath`: **(Br2)**, under `P_{x,y,t}` the reversed path has law `P_{y,x,t}` (through `W*`, `Reversal.lean`);
* `bridge_map_scalePath`: **(Br3)**, Brownian scaling of bridges;
* `bridgePath_apply_self`: the bridge is at `y` at time `t`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

@[simp] theorem bridgePath_apply (x y : Euc d) (t : ℝ≥0) (ω : BrownianPath d) (s : ℝ≥0) :
    bridgePath x y t ω s =
      x + (((min s t : ℝ≥0) : ℝ) / t) • (y - x) + ω (min s t) - (((min s t : ℝ≥0) : ℝ) / t) • ω t := rfl

/-- The bridge is at `y` at time `t` (and after). -/
theorem bridgePath_apply_of_le (x y : Euc d) {t : ℝ≥0} (ht : 0 < t) (ω : BrownianPath d) {s : ℝ≥0}
    (hts : t ≤ s) : bridgePath x y t ω s = y := by
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [bridgePath_apply, min_eq_right hts, div_self ht', one_smul]
  abel

theorem measurable_coeff (s : ℝ≥0) : Measurable fun t : ℝ≥0 => ((min s t : ℝ≥0) : ℝ) / (t : ℝ) :=
  (NNReal.continuous_coe.comp (continuous_const.min continuous_id)).measurable.div
    NNReal.continuous_coe.measurable

/-- **(Br4)**, joint measurability of `(x, y, t, W) ↦ Γ_{x,y,t}(W)`. -/
theorem measurable_bridgePath_uncurry :
    Measurable fun p : (Euc d × Euc d × ℝ≥0) × BrownianPath d => bridgePath p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  refine ContinuousMap.measurable_iff_eval.mpr fun s => ?_
  have heval : Measurable (fun q : BrownianPath d × ℝ≥0 => q.1 q.2) := by fun_prop
  have hc : Measurable fun p : (Euc d × Euc d × ℝ≥0) × BrownianPath d =>
      ((min s p.1.2.2 : ℝ≥0) : ℝ) / (p.1.2.2 : ℝ) :=
    (measurable_coeff s).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have ht : Measurable fun p : (Euc d × Euc d × ℝ≥0) × BrownianPath d => p.1.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hx : Measurable fun p : (Euc d × Euc d × ℝ≥0) × BrownianPath d => p.1.1 :=
    measurable_fst.comp measurable_fst
  have hy : Measurable fun p : (Euc d × Euc d × ℝ≥0) × BrownianPath d => p.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hw1 : Measurable fun p : (Euc d × Euc d × ℝ≥0) × BrownianPath d => p.2 (min s p.1.2.2) :=
    heval.comp (measurable_snd.prodMk (measurable_const.min ht))
  have hw2 : Measurable fun p : (Euc d × Euc d × ℝ≥0) × BrownianPath d => p.2 p.1.2.2 :=
    heval.comp (measurable_snd.prodMk ht)
  exact ((hx.add (hc.smul (hy.sub hx))).add hw1).sub (hc.smul hw2)

theorem measurable_bridgePath (x y : Euc d) (t : ℝ≥0) : Measurable (bridgePath x y t) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun s => ?_
  change Measurable fun w : BrownianPath d =>
    x + (((min s t : ℝ≥0) : ℝ) / t) • (y - x) + w (min s t) - (((min s t : ℝ≥0) : ℝ) / t) • w t
  exact (measurable_const.add (measurable_eval_path _)).sub
    ((continuous_const_smul (((min s t : ℝ≥0) : ℝ) / t)).measurable.comp (measurable_eval_path _))

instance isProbabilityMeasure_bridge (x y : Euc d) (t : ℝ≥0) : IsProbabilityMeasure (bridge x y t) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_bridgePath x y t).aemeasurable).mpr inferInstance

theorem lintegral_bridge (x y : Euc d) (t : ℝ≥0) {F : BrownianPath d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂(bridge x y t) = ∫⁻ w, F (bridgePath x y t w) ∂(euclideanWienerLaw d) :=
  lintegral_map hF (measurable_bridgePath x y t)

/-- **(Br4)**: `(x, y, t) ↦ P_{x,y,t}` is measurable. -/
theorem measurable_bridge : Measurable fun p : Euc d × Euc d × ℝ≥0 => bridge p.1 p.2.1 p.2.2 := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  convert measurable_measure_prodMk_left (ν := euclideanWienerLaw d) (measurable_bridgePath_uncurry hS) using 1
  funext p
  rw [bridge, Measure.map_apply (measurable_bridgePath _ _ _) hS]
  rfl

/-- **(Br4)**: `(x, y, t) ↦ E_{x,y,t}[Φ(t, ·)]` is Borel for every Borel `Φ ≥ 0` on `[0, ∞) × Ω`. -/
theorem measurable_lintegral_bridge {Φ : ℝ≥0 × BrownianPath d → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun p : Euc d × Euc d × ℝ≥0 => ∫⁻ ω, Φ (p.2.2, ω) ∂(bridge p.1 p.2.1 p.2.2) := by
  have h : Measurable fun q : (Euc d × Euc d × ℝ≥0) × BrownianPath d =>
      Φ (q.1.2.2, bridgePath q.1.1 q.1.2.1 q.1.2.2 q.2) :=
    hΦ.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_bridgePath_uncurry)
  convert h.lintegral_prod_right' (ν := euclideanWienerLaw d) using 1
  funext p
  exact lintegral_bridge _ _ _ (hΦ.comp (measurable_const.prodMk measurable_id))

theorem measurable_bridgePath_right_uncurry (x : Euc d) (t : ℝ≥0) :
    Measurable fun p : Euc d × BrownianPath d => bridgePath x p.1 t p.2 := by
  refine ContinuousMap.measurable_iff_eval.mpr fun s => ?_
  change Measurable fun p : Euc d × BrownianPath d =>
    x + (((min s t : ℝ≥0) : ℝ) / t) • (p.1 - x) + p.2 (min s t) - (((min s t : ℝ≥0) : ℝ) / t) • p.2 t
  exact ((measurable_const.add ((continuous_const_smul _).measurable.comp (measurable_fst.sub measurable_const))).add
    ((measurable_eval_path _).comp measurable_snd)).sub
    ((continuous_const_smul _).measurable.comp ((measurable_eval_path _).comp measurable_snd))
theorem measurable_lintegral_bridge_right (x : Euc d) (t : ℝ≥0) {F : BrownianPath d → ℝ≥0∞}
    (hF : Measurable F) : Measurable fun y => ∫⁻ ω, F ω ∂(bridge x y t) := by
  have h := hF.comp (measurable_bridgePath_right_uncurry x t)
  have h2 := h.lintegral_prod_right' (ν := euclideanWienerLaw d)
  convert h2 using 1
  funext y
  exact lintegral_bridge x y t hF

/-- Continuity of `(x, y, t) ↦ Γ_{x,y,t}(W)` on `{t > 0}` (the path part of (Br4)). -/
theorem continuousOn_bridgePath (w : BrownianPath d) :
    ContinuousOn (fun p : Euc d × Euc d × ℝ≥0 => bridgePath p.1 p.2.1 p.2.2 w) {p | 0 < p.2.2} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hpos : ∀ q : {p : Euc d × Euc d × ℝ≥0 // 0 < p.2.2} × ℝ≥0, ((q.1.1.2.2 : ℝ≥0) : ℝ) ≠ 0 :=
    fun q => by exact_mod_cast q.1.2.ne'
  have ht : Continuous fun q : {p : Euc d × Euc d × ℝ≥0 // 0 < p.2.2} × ℝ≥0 => q.1.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
  have hc : Continuous fun q : {p : Euc d × Euc d × ℝ≥0 // 0 < p.2.2} × ℝ≥0 =>
      ((min q.2 q.1.1.2.2 : ℝ≥0) : ℝ) / ((q.1.1.2.2 : ℝ≥0) : ℝ) :=
    (NNReal.continuous_coe.comp (continuous_snd.min ht)).div (NNReal.continuous_coe.comp ht) hpos
  have hx : Continuous fun q : {p : Euc d × Euc d × ℝ≥0 // 0 < p.2.2} × ℝ≥0 => q.1.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hy : Continuous fun q : {p : Euc d × Euc d × ℝ≥0 // 0 < p.2.2} × ℝ≥0 => q.1.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
  have hw1 : Continuous fun q : {p : Euc d × Euc d × ℝ≥0 // 0 < p.2.2} × ℝ≥0 => w (min q.2 q.1.1.2.2) :=
    w.continuous.comp (continuous_snd.min ht)
  have hw2 : Continuous fun q : {p : Euc d × Euc d × ℝ≥0 // 0 < p.2.2} × ℝ≥0 => w q.1.1.2.2 :=
    w.continuous.comp ht
  exact ((hx.add (hc.smul (hy.sub hx))).add hw1).sub (hc.smul hw2)

theorem continuous_bridgePath_right (x : Euc d) {t : ℝ≥0} (ht : 0 < t) (w : BrownianPath d) :
    Continuous fun y : Euc d => bridgePath x y t w := by
  have h := continuousOn_bridgePath (d := d) w
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hmem : ((x, y, t) : Euc d × Euc d × ℝ≥0) ∈ {p : Euc d × Euc d × ℝ≥0 | 0 < p.2.2} := ht
  have hopen : IsOpen {p : Euc d × Euc d × ℝ≥0 | 0 < p.2.2} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  exact ((h.continuousAt (hopen.mem_nhds hmem)).comp (f := fun y : Euc d => ((x, y, t) : Euc d × Euc d × ℝ≥0))
    (by fun_prop : Continuous fun y : Euc d => ((x, y, t) : Euc d × Euc d × ℝ≥0)).continuousAt)

/-- **(Br4)**, weak continuity: `(x, y, t) ↦ E_{x,y,t}[G]` is continuous on `{t > 0}` for bounded continuous `G`. -/
theorem continuousOn_integral_bridge (G : BrownianPath d →ᵇ ℝ) :
    ContinuousOn (fun p : Euc d × Euc d × ℝ≥0 => ∫ ω, G ω ∂(bridge p.1 p.2.1 p.2.2)) {p | 0 < p.2.2} := by
  have heq : (fun p : Euc d × Euc d × ℝ≥0 => ∫ ω, G ω ∂(bridge p.1 p.2.1 p.2.2)) =
      fun p => ∫ w, G (bridgePath p.1 p.2.1 p.2.2 w) ∂(euclideanWienerLaw d) := by
    funext p
    exact integral_map (measurable_bridgePath _ _ _).aemeasurable G.continuous.aestronglyMeasurable
  rw [heq, continuousOn_iff_continuous_domRestrict]
  have hpath : ∀ w : BrownianPath d, Continuous fun q : {p : Euc d × Euc d × ℝ≥0 // 0 < p.2.2} =>
      bridgePath q.1.1 q.1.2.1 q.1.2.2 w := fun w => by
    have h := continuousOn_bridgePath (d := d) w
    rw [continuousOn_iff_continuous_domRestrict] at h
    exact h
  have hmeas : ∀ q : {p : Euc d × Euc d × ℝ≥0 // 0 < p.2.2},
      AEStronglyMeasurable (fun w => G (bridgePath q.1.1 q.1.2.1 q.1.2.2 w)) (euclideanWienerLaw d) := fun q => by
    have h1 := G.continuous.measurable.comp (measurable_bridgePath q.1.1 q.1.2.1 q.1.2.2)
    exact h1.aestronglyMeasurable
  have hc : ∀ w : BrownianPath d, Continuous fun q : {p : Euc d × Euc d × ℝ≥0 // 0 < p.2.2} =>
      G (bridgePath q.1.1 q.1.2.1 q.1.2.2 w) := fun w => by
    have h1 := G.continuous.comp (hpath w)
    exact h1
  exact continuous_of_dominated (bound := fun _ => ‖G‖) hmeas
    (fun q => Eventually.of_forall fun w => G.norm_coe_le_norm _) (integrable_const _) (Eventually.of_forall hc)

/-! ### (Br2) reversal -/

theorem revPath_bridgePath (x y : Euc d) {t : ℝ≥0} (ht : 0 < t) {w : BrownianPath d} (hw : w 0 = 0) :
    revPath t (bridgePath x y t w) = bridgePath y x t (revExt t w) := by
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  refine ContinuousMap.ext fun s => ?_
  have hcoef : (((t - s : ℝ≥0) : ℝ) / t) = 1 - ((min s t : ℝ≥0) : ℝ) / t := by
    rcases le_total s t with h | h
    · rw [min_eq_left h, NNReal.coe_sub h]
      field_simp
    · rw [min_eq_right h, tsub_eq_zero_of_le h, div_self ht']
      simp
  simp only [revPath_apply, bridgePath_apply, revExt_apply, min_eq_left (tsub_le_self : t - s ≤ t),
    tsub_min_self, max_eq_right (min_le_right s t), tsub_self, max_self, hw]
  rw [hcoef]
  module

/-- **(Br2)** (Lemma L3.0a): under `P_{x,y,t}`, `ω̂^t` has law `P_{y,x,t}`. -/
theorem bridge_map_revPath (x y : Euc d) {t : ℝ≥0} (ht : 0 < t) :
    (bridge x y t).map (revPath t) = bridge y x t := by
  rw [bridge, Measure.map_map (measurable_revPath t) (measurable_bridgePath x y t)]
  have hae : (revPath t ∘ bridgePath x y t) =ᵐ[euclideanWienerLaw d] (bridgePath y x t ∘ revExt t) := by
    filter_upwards [ae_wiener_eval_zero] with w hw
    exact revPath_bridgePath x y ht hw
  rw [Measure.map_congr hae, ← Measure.map_map (measurable_bridgePath y x t) (measurable_revExt t),
    wiener_map_revExt]
  rfl

/-! ### (Br3) scaling -/

theorem scalePath_bridgePath (x y : Euc d) {t c : ℝ≥0} (ht : 0 < t) (hc : 0 < c) (w : BrownianPath d) :
    GMCTilings.scalePath 0 c (bridgePath x y t w) =
      bridgePath ((c : ℝ)⁻¹ • x) ((c : ℝ)⁻¹ • y) (t / c ^ 2) (scaledBrownianPath c w) := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  have hmin : ∀ s : ℝ≥0, c ^ 2 * min s (t / c ^ 2) = min (c ^ 2 * s) t := fun s => by
    rw [mul_min_of_nonneg _ _ (zero_le : (0 : ℝ≥0) ≤ c ^ 2), mul_div_cancel₀ _ hc2]
  have htc : c ^ 2 * (t / c ^ 2) = t := mul_div_cancel₀ _ hc2
  refine ContinuousMap.ext fun s => ?_
  have hcoef : (((min s (t / c ^ 2) : ℝ≥0) : ℝ) / ((t / c ^ 2 : ℝ≥0) : ℝ)) =
      ((min (c ^ 2 * s) t : ℝ≥0) : ℝ) / (t : ℝ) := by
    rw [← hmin s]
    have hc2' : ((c : ℝ)) ^ 2 ≠ 0 := by exact_mod_cast hc2
    push_cast
    field_simp
  simp only [GMCTilings.scalePath_apply, bridgePath_apply, scaledBrownianPath_apply, hcoef, hmin, htc,
    sub_zero]
  module

/-- **(Br3)**: for `c > 0`, under `P_{x,y,t}` the path `c⁻¹ B_{c²·}` has law `P_{x/c, y/c, t/c²}`. -/
theorem bridge_map_scalePath (x y : Euc d) {t c : ℝ≥0} (ht : 0 < t) (hc : 0 < c) :
    (bridge x y t).map (GMCTilings.scalePath 0 c) = bridge ((c : ℝ)⁻¹ • x) ((c : ℝ)⁻¹ • y) (t / c ^ 2) := by
  rw [bridge, Measure.map_map (measurable_scalePath 0 c) (measurable_bridgePath x y t)]
  have : GMCTilings.scalePath 0 c ∘ bridgePath x y t =
      bridgePath ((c : ℝ)⁻¹ • x) ((c : ℝ)⁻¹ • y) (t / c ^ 2) ∘ scaledBrownianPath c :=
    funext fun w => scalePath_bridgePath x y ht hc w
  rw [this, ← Measure.map_map (measurable_bridgePath _ _ _) (measurable_scaledBrownianPath c),
    standardBrownianLaw_map_scale (isStandardBrownianLaw_euclideanWienerLaw d) hc]
  rfl

end LBMHigherDim
