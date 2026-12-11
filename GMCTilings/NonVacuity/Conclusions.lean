import GMCTilings.NonVacuity.Theorem11Hyps
import GMCTilings.Clock.Anchors
import GMCTilings.Clock.JointMeasurable
import ParameterizedWalk.Path.PathSpaceTopology
import GMCTilings.Skorokhod.Metric

/-!
# Non-vacuity, part 3: the conclusions of `Theorem11Statement` are not trivially true (worker GST-NV2)

**(a) The distances are genuine.** The conclusions of `Theorem11Statement` measure `PathSpace.prokhorovDist` (PW's `d^Pr`, the
Lévy–Prokhorov extended distance for the local-uniform metric `ρ` on `C([0,∞), ℝ^d)`) and `levyProkhorovEDist` for the local `J1`
metric on `CadlagPath d` (`Prototype/Skorokhod.lean`). Both path spaces are Borel spaces of a pseudo-extended metric. For finite
measures on such a space the Lévy–Prokhorov distance is `0` exactly at equality (`levyProkhorovEDist_eq_zero_iff`); with Mathlib's
symmetry and triangle inequality it is an extended metric on finite measures. Every law in the statement is finite (a push-forward or
a `bind` of a probability measure, or `0`), so a vanishing distance forces equal laws: `prokhorovDist_eq_zero_iff`,
`levyProkhorovEDist_cadlag_eq_zero_iff`.

**(b) The limit laws are not degenerate.** For a cone with the parameters of Theorem 1.1, almost surely in the field
(`ae_limitLaw_nondegenerate`): `K ω = lbmLaw ν_{h ω}` is a probability measure, it is not the Dirac mass at any path, its path is a.s.
not constant (the LBM moves), and `(K ω).map toCadlag` is not a Dirac mass. Hence every Dirac law is at positive `d^Pr` and `J1`
distance from the limit (`ae_dist_dirac_pos`). The proof (`not_ae_lbmPath_eq`) uses only the a.s. full clock (`ae_isFullClock_cone'`),
the measurability of the LBM path (`measurable_lbmPath_gmc`) and the symmetry `W ↦ -W` of the Wiener law (`map_neg_euclideanWienerLaw`,
proved here from Mathlib's `IsBrownianReal.neg` and the uniqueness of a law on `C([0,∞), ℝ)` from its marginals).

Not proved here: that the walk laws of clauses (b)–(d) are themselves non-degenerate, and any positive lower bound on a distance that
does not involve a Dirac mass.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GMCTilings.NV

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

/-! ### (a) The Lévy–Prokhorov distance separates finite measures -/

section Metric

variable {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X] [BorelSpace X]

/-- On a Borel pseudo-extended-metric space, the Lévy–Prokhorov distance of two finite measures is `0` exactly when they are equal.
(Mathlib proves the forward direction for probability measures, inside the `MetricSpace` instance on `LevyProkhorov`.) -/
theorem levyProkhorovEDist_eq_zero_iff {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    levyProkhorovEDist μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h => ?_, fun h => h ▸ levyProkhorovEDist_self μ⟩
  have hcl : ∀ s : Set X, IsClosed s → μ s = ν s := fun s hs =>
    measure_eq_measure_of_levyProkhorovEDist_eq_zero_of_isClosed h hs ⟨1, one_pos, measure_ne_top _ _⟩
      ⟨1, one_pos, measure_ne_top _ _⟩
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed (fun s hs => hcl s hs) (hcl univ isClosed_univ)
  rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed]

/-- The Lévy–Prokhorov distance is an extended metric on finite measures: separation, symmetry and the triangle inequality. -/
theorem levyProkhorovEDist_isMetric :
    (∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν], levyProkhorovEDist μ ν = 0 ↔ μ = ν) ∧
    (∀ μ ν : Measure X, levyProkhorovEDist μ ν = levyProkhorovEDist ν μ) ∧
    (∀ μ ν κ : Measure X, levyProkhorovEDist μ κ ≤ levyProkhorovEDist μ ν + levyProkhorovEDist ν κ) :=
  ⟨fun _ _ _ _ => levyProkhorovEDist_eq_zero_iff, levyProkhorovEDist_comm, levyProkhorovEDist_triangle⟩

end Metric

variable {d : ℕ}

/-- **`d^Pr` on `C([0,∞), ℝ^d)` separates finite laws** (the distance of clauses (b), (c) of Theorem 1.1). -/
theorem prokhorovDist_eq_zero_iff {μ ν : Measure (PathSpace d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    PathSpace.prokhorovDist μ ν = 0 ↔ μ = ν :=
  levyProkhorovEDist_eq_zero_iff

/-- **The `J1` Lévy–Prokhorov distance separates finite laws** (the distance of clauses (d) of Theorem 1.1). -/
theorem levyProkhorovEDist_cadlag_eq_zero_iff {μ ν : Measure (CadlagPath d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    levyProkhorovEDist μ ν = 0 ↔ μ = ν :=
  levyProkhorovEDist_eq_zero_iff

/-! ### (b) Tools: the Wiener law is symmetric, and a coordinate is not a.s. small -/

section Wiener

/-- A law on `C([0,∞), ℝ)` is determined by its finite-dimensional marginals (the `ℝ≥0` analogue of `ext_continuousMap_law`). -/
theorem ext_continuousMap_nnreal_law {μ ν : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ I : Finset ℝ≥0, μ.map (fun f : C(ℝ≥0, ℝ) => I.restrict f) = ν.map (fun f : C(ℝ≥0, ℝ) => I.restrict f)) :
    μ = ν := by
  let c : C(ℝ≥0, ℝ) → (ℝ≥0 → ℝ) := fun f => f
  have hc : Measurable c := measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable
  have hmeas : (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ≥0, ℝ)) ≤
      MeasurableSpace.comap c MeasurableSpace.pi := by
    show borel C(ℝ≥0, ℝ) ≤ _
    rw [ContinuousMap.borel_eq_iSup_comap_eval]
    refine iSup_le fun t => ?_
    rw [← BorelSpace.measurable_eq (α := ℝ), ← measurable_iff_comap_le]
    exact (measurable_pi_apply t).comp (comap_measurable c)
  have : IsProbabilityMeasure (ν.map c) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have hmap : μ.map c = ν.map c := by
    refine IsProjectiveLimit.unique (P := fun I : Finset ℝ≥0 => (ν.map c).map I.restrict)
      (fun I => ?_) (fun _ => rfl)
    show (μ.map c).map I.restrict = (ν.map c).map I.restrict
    rw [Measure.map_map (Finset.measurable_restrict I) hc, Measure.map_map (Finset.measurable_restrict I) hc]
    exact h I
  ext s hs
  obtain ⟨t, ht, rfl⟩ := hmeas s hs
  rw [← Measure.map_apply hc ht, ← Measure.map_apply hc ht, hmap]

lemma measurable_neg_continuousMap : Measurable fun f : C(ℝ≥0, ℝ) => -f :=
  ContinuousMap.measurable_iff_eval.2 fun t => (continuous_eval_const t).measurable.neg

/-- The real Wiener law is invariant under `f ↦ -f`. -/
theorem map_neg_realWienerLaw : realWienerLaw.map (fun f : C(ℝ≥0, ℝ) => -f) = realWienerLaw := by
  have : IsProbabilityMeasure (realWienerLaw.map fun f : C(ℝ≥0, ℝ) => -f) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg_continuousMap.aemeasurable).2 inferInstance
  refine ext_continuousMap_nnreal_law fun I => ?_
  have hR : Measurable fun f : C(ℝ≥0, ℝ) => I.restrict (fun t => f t) :=
    measurable_pi_iff.2 fun t => (continuous_eval_const (t : ℝ≥0)).measurable
  rw [Measure.map_map hR measurable_neg_continuousMap]
  have h1 := (isBrownianReal_realWienerLaw.neg.hasLaw I).map_eq
  have h2 := (isBrownianReal_realWienerLaw.hasLaw I).map_eq
  exact h1.trans h2.symm

variable {d : ℕ}

lemma measurable_neg_brownianPath : Measurable fun w : BrownianPath d => -w :=
  ContinuousMap.measurable_iff_eval.2 fun t => (continuous_eval_const t).measurable.neg

/-- The Euclidean Wiener law is invariant under `w ↦ -w`. -/
theorem map_neg_euclideanWienerLaw : (euclideanWienerLaw d).map (fun w : BrownianPath d => -w) = euclideanWienerLaw d := by
  have hpi : (Measure.pi fun _ : Fin d => realWienerLaw).map (fun ω i => -(ω i)) = Measure.pi fun _ : Fin d => realWienerLaw := by
    have := Measure.pi_map_pi (μ := fun _ : Fin d => realWienerLaw) (f := fun _ (f : C(ℝ≥0, ℝ)) => -f)
      (fun _ => measurable_neg_continuousMap.aemeasurable)
    simp only [map_neg_realWienerLaw] at this
    exact this
  have hmc : Measurable fun ω : Fin d → C(ℝ≥0, ℝ) => fun i => -(ω i) :=
    measurable_pi_iff.2 fun i => measurable_neg_continuousMap.comp (measurable_pi_apply i)
  rw [euclideanWienerLaw, Measure.map_map measurable_neg_brownianPath measurable_assembleBrownianPath]
  have e : (fun w : BrownianPath d => -w) ∘ assembleBrownianPath =
      assembleBrownianPath ∘ fun ω : Fin d → C(ℝ≥0, ℝ) => fun i => -(ω i) := by
    funext ω
    ext t i
    simp
  rw [e, ← Measure.map_map measurable_assembleBrownianPath hmc, hpi]

/-- The negation preserves the Euclidean Wiener law. -/
theorem measurePreserving_neg_wiener :
    MeasurePreserving (fun w : BrownianPath d => -w) (euclideanWienerLaw d) (euclideanWienerLaw d) :=
  ⟨measurable_neg_brownianPath, map_neg_euclideanWienerLaw⟩

/-- The law of a coordinate at time `t`. -/
theorem map_coord_wiener (i : Fin d) (t : ℝ≥0) :
    (euclideanWienerLaw d).map (fun w : BrownianPath d => w t i) = gaussianReal 0 t :=
  ((isBrownianReal_euclideanWienerLaw i).hasLaw_eval t).map_eq

/-- A coordinate of the Wiener path at time `1` is not almost surely in `(-1, 1)`. -/
theorem wiener_coord_ge_one_pos (i : Fin d) : euclideanWienerLaw d {w | 1 ≤ |w 1 i|} ≠ 0 := by
  have hm : Measurable fun w : BrownianPath d => w 1 i :=
    (by fun_prop : Continuous fun w : BrownianPath d => w 1 i).measurable
  have hs : MeasurableSet {x : ℝ | 1 ≤ |x|} := measurableSet_le measurable_const measurable_abs
  have e : {w : BrownianPath d | 1 ≤ |w 1 i|} = (fun w : BrownianPath d => w 1 i) ⁻¹' {x : ℝ | 1 ≤ |x|} := rfl
  rw [e, ← Measure.map_apply hm hs, map_coord_wiener]
  intro h0
  have hv := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero h0
  have hsub : Set.Ici (1 : ℝ) ⊆ {x : ℝ | 1 ≤ |x|} := fun x hx => le_trans hx (le_abs_self x)
  have := measure_mono_null hsub hv
  simp at this

/-- A coordinate of the Wiener path at time `1` has no atom at `0`. -/
theorem wiener_coord_eq_zero (i : Fin d) : euclideanWienerLaw d {w | w 1 i = 0} = 0 := by
  have hm : Measurable fun w : BrownianPath d => w 1 i :=
    (by fun_prop : Continuous fun w : BrownianPath d => w 1 i).measurable
  have e : {w : BrownianPath d | w 1 i = 0} = (fun w : BrownianPath d => w 1 i) ⁻¹' {0} := rfl
  rw [e, ← Measure.map_apply hm (measurableSet_singleton 0), map_coord_wiener]
  have : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) := nullSingletonClass_gaussianReal one_ne_zero
  exact measure_singleton (0 : ℝ)

end Wiener

/-! ### (b) Hitting `±1` first is invariant under time changes -/

section Hit

/-- The path `x` reaches level `1` before level `-1`. -/
def UpFirst (x : ℝ≥0 → ℝ) : Prop := ∃ t, 1 ≤ x t ∧ ∀ s ≤ t, -1 < x s

/-- `UpFirst` does not see an increasing reparametrization of time. -/
theorem upFirst_comp_orderIso (x : ℝ≥0 → ℝ) (φ : ℝ≥0 ≃o ℝ≥0) : UpFirst (x ∘ φ) ↔ UpFirst x := by
  constructor
  · rintro ⟨t, h1, h2⟩
    refine ⟨φ t, h1, fun s hs => ?_⟩
    have := h2 (φ.symm s) (by rw [← φ.le_iff_le, φ.apply_symm_apply]; exact hs)
    simpa using this
  · rintro ⟨t, h1, h2⟩
    refine ⟨φ.symm t, by simpa using h1, fun s hs => h2 _ ?_⟩
    simpa using φ.monotone hs

/-- A path cannot reach `1` before `-1` and also `-1` before `1`. -/
theorem not_upFirst_and_neg {x : ℝ≥0 → ℝ} (h₁ : UpFirst x) (h₂ : UpFirst fun s => -x s) : False := by
  obtain ⟨t₁, a₁, b₁⟩ := h₁
  obtain ⟨t₂, a₂, b₂⟩ := h₂
  rcases le_total t₁ t₂ with h | h
  · have := b₂ t₁ h
    linarith
  · have := b₁ t₂ h
    linarith

/-- A continuous path that reaches neither `1` before `-1` nor `-1` before `1` stays in `(-1, 1)`. -/
theorem abs_lt_one_of_not_upFirst {x : ℝ≥0 → ℝ} (hx : Continuous x) (h₁ : ¬UpFirst x) (h₂ : ¬UpFirst fun s => -x s)
    (t : ℝ≥0) : |x t| < 1 := by
  by_contra hcon
  rw [not_lt] at hcon
  set S : Set ℝ≥0 := {s | 1 ≤ |x s|} with hS
  have hSc : IsClosed S := isClosed_le continuous_const (continuous_abs.comp hx)
  have hne : S.Nonempty := ⟨t, hcon⟩
  have hτ : sInf S ∈ S := hSc.csInf_mem hne (OrderBot.bddBelow S)
  have hlt : ∀ s < sInf S, |x s| < 1 := fun s hs => by
    by_contra h'
    rw [not_lt] at h'
    exact absurd (csInf_le (OrderBot.bddBelow S) h') (not_le.2 hs)
  rcases le_or_gt 1 (x (sInf S)) with hup | hup
  · refine h₁ ⟨sInf S, hup, fun s hs => ?_⟩
    rcases hs.lt_or_eq with hs | hs
    · exact (abs_lt.1 (hlt s hs)).1
    · rw [hs]; linarith
  · have hdown : x (sInf S) ≤ -1 := by
      have : 1 ≤ |x (sInf S)| := hτ
      rcases le_abs'.1 this with h | h
      · exact h
      · linarith
    refine h₂ ⟨sInf S, by linarith, fun s hs => ?_⟩
    rcases hs.lt_or_eq with hs | hs
    · have := (abs_lt.1 (hlt s hs)).2
      linarith
    · rw [hs]; linarith

end Hit

/-! ### (b) The limit law `K = lbmLaw ν_h` is not degenerate -/

section LBM

variable {d : ℕ}

/-- **Core.** If the clock is a.s. full, the LBM path is not a.s. equal to a fixed path. The argument: `X = W ∘ F⁻¹`, so "the first
coordinate reaches `1` before `-1`" is the same event for `X` and for `W`; if `X = g` a.s. this event would have probability `0` or `1`;
by the symmetry `W ↦ -W` it would then have the same probability as "reaches `-1` before `1`", which is disjoint from it. So both have
probability `0`, and the first coordinate of `W` would stay in `(-1, 1)` a.s., which is false at time `1`. -/
theorem not_ae_lbmPath_eq (hd : 1 ≤ d) {ν : Measure (Euc d)} (hF : ∀ᵐ w ∂euclideanWienerLaw d, IsFullClock (clock ν w))
    (g : PathSpace d) : ¬∀ᵐ w ∂euclideanWienerLaw d, lbmPath ν w = g := by
  intro hae
  set i : Fin d := ⟨0, hd⟩
  have key : ∀ᵐ w ∂euclideanWienerLaw d, (UpFirst (fun s => w s i) ↔ UpFirst (fun t => g.path t i)) := by
    filter_upwards [hae, hF] with w h1 h2
    have e : (fun t => g.path t i) = (fun s => w s i) ∘ h2.inv.symm := by
      funext t
      rw [← h1, lbmPath_path_apply h2]
      rfl
    rw [e, upFirst_comp_orderIso]
  have key' : ∀ᵐ w ∂euclideanWienerLaw d, (UpFirst (fun s => -w s i) ↔ UpFirst (fun t => g.path t i)) := by
    have := measurePreserving_neg_wiener.quasiMeasurePreserving.ae key
    filter_upwards [this] with w hw
    simpa using hw
  by_cases hg : UpFirst (fun t => g.path t i)
  · have hfalse : ∀ᵐ _w ∂euclideanWienerLaw d, False := by
      filter_upwards [key, key'] with w h1 h2
      exact not_upFirst_and_neg (h1.2 hg) (h2.2 hg)
    obtain ⟨_, h⟩ := hfalse.exists
    exact h
  · have hsmall : ∀ᵐ w ∂euclideanWienerLaw d, |w 1 i| < 1 := by
      filter_upwards [key, key'] with w h1 h2
      exact abs_lt_one_of_not_upFirst ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp w.continuous))
        (fun h => hg (h1.1 h)) (fun h => hg (h2.1 h)) 1
    apply wiener_coord_ge_one_pos (d := d) i
    rw [ae_iff] at hsmall
    simpa [not_lt] using hsmall

/-- **The LBM law is not a Dirac mass**, whenever the clock is a.s. full and the LBM path is measurable. -/
theorem lbmLaw_ne_dirac (hd : 1 ≤ d) {ν : Measure (Euc d)} (hX : Measurable (lbmPath ν))
    (hF : ∀ᵐ w ∂euclideanWienerLaw d, IsFullClock (clock ν w)) (g : PathSpace d) : lbmLaw ν ≠ Measure.dirac g := by
  intro hL
  refine not_ae_lbmPath_eq hd hF g ?_
  have hs : MeasurableSet ({g}ᶜ : Set (PathSpace d)) := (measurableSet_singleton g).compl
  have h0 : euclideanWienerLaw d (lbmPath ν ⁻¹' {g}ᶜ) = 0 := by
    rw [← Measure.map_apply hX hs]
    change lbmLaw ν _ = 0
    rw [hL, Measure.dirac_apply' g hs]
    simp
  rw [ae_iff]
  exact h0

/-- **Its `J1` image is not a Dirac mass either.** -/
theorem map_toCadlag_lbmLaw_ne_dirac (hd : 1 ≤ d) {ν : Measure (Euc d)} (hX : Measurable (lbmPath ν))
    (hF : ∀ᵐ w ∂euclideanWienerLaw d, IsFullClock (clock ν w)) (c : CadlagPath d) :
    (lbmLaw ν).map toCadlag ≠ Measure.dirac c := by
  intro hL
  have hT : Measurable (toCadlag : PathSpace d → CadlagPath d) := CadlagPath.continuous_toCadlag.measurable
  have hs : MeasurableSet ({c}ᶜ : Set (CadlagPath d)) := (measurableSet_singleton c).compl
  have h0 : euclideanWienerLaw d ((toCadlag ∘ lbmPath ν) ⁻¹' {c}ᶜ) = 0 := by
    rw [← Measure.map_apply (hT.comp hX) hs, ← Measure.map_map hT hX]
    change (lbmLaw ν).map toCadlag _ = 0
    rw [hL, Measure.dirac_apply' c hs]
    simp
  have hae : ∀ᵐ w ∂euclideanWienerLaw d, toCadlag (lbmPath ν w) = c := by
    rw [ae_iff]
    exact h0
  obtain ⟨w₀, hw₀⟩ := hae.exists
  refine not_ae_lbmPath_eq hd hF (lbmPath ν w₀) ?_
  filter_upwards [hae] with w hw
  have := hw.trans hw₀.symm
  apply PathSpace.ext
  ext t : 1
  exact congrArg (fun y : CadlagPath d => y.toFun t) this

/-- **The LBM moves**: a.s. its path is not constant (in particular, `lbmLaw ν` is not the Dirac mass at the path `0`). -/
theorem lbmLaw_const_eq_zero (hd : 1 ≤ d) {ν : Measure (Euc d)} (hX : Measurable (lbmPath ν))
    (hF : ∀ᵐ w ∂euclideanWienerLaw d, IsFullClock (clock ν w)) :
    lbmLaw ν {x : PathSpace d | ∀ t, x.path t = x.path 0} = 0 := by
  set i : Fin d := ⟨0, hd⟩
  have hC : MeasurableSet {x : PathSpace d | ∀ t, x.path t = x.path 0} := by
    have : {x : PathSpace d | ∀ t, x.path t = x.path 0} = ⋂ t, {x : PathSpace d | x.path t = x.path 0} := by
      ext x
      simp
    rw [this]
    exact (isClosed_iInter fun t => isClosed_eq (PathSpace.continuous_eval t) (PathSpace.continuous_eval 0)).measurableSet
  rw [lbmLaw, Measure.map_apply hX hC]
  refine measure_mono_null_ae ?_ (wiener_coord_eq_zero (d := d) i)
  have hzero : ∀ᵐ w ∂euclideanWienerLaw d, w 0 i = 0 := (isBrownianReal_euclideanWienerLaw i).eval_zero_ae_eq_zero
  filter_upwards [hF, hzero] with w hw1 hw0 hwC
  have hwC' : ∀ t, (lbmPath ν w).path t = (lbmPath ν w).path 0 := hwC
  have h1 := hwC' (hw1.inv 1)
  rw [lbmPath_path_apply hw1, lbmPath_path_apply hw1, OrderIso.symm_apply_apply] at h1
  have hφ0 : hw1.inv.symm 0 = 0 := by
    rw [OrderIso.symm_apply_eq, hw1.inv_apply, hw1.zero]
  rw [hφ0] at h1
  change w 1 i = 0
  rw [h1, hw0]

end LBM

/-! ### (b) On the cone: the limit `K ω = lbmLaw ν_{h ω}` of Theorem 1.1 -/

section Cone

variable {d : ℕ} {γ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- On the cone, a.s. in the field: the clock of `ν_h` is full from `0` for a.e. Wiener path, and the LBM path is measurable. -/
theorem ae_lbm_good (hγ : InRange d γ) (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∀ᵐ ω ∂P, Measurable (lbmPath (gmc (alpha d γ) (h ω))) ∧
      ∀ᵐ w ∂euclideanWienerLaw d, IsFullClock (clock (gmc (alpha d γ) (h ω)) w) := by
  filter_upwards [ae_isFullClock_cone' hγ H] with ω hω
  have hm : Measurable (lbmPath (gmc (alpha d γ) (h ω))) := by
    have hpair : Measurable fun w : BrownianPath d => ((h ω, w) : DistRd d × BrownianPath d) :=
      measurable_const.prodMk measurable_id
    have hc := Measurable.comp (g := fun p : DistRd d × BrownianPath d => lbmPath (gmc (alpha d γ) p.1) p.2)
      (measurable_lbmPath_gmc (alpha d γ)) hpair
    exact hc
  refine ⟨hm, ?_⟩
  filter_upwards [hω 0] with w hw
  rw [pathFrom_zero] at hw
  exact hw.2

/-- **The limit laws of Theorem 1.1 are not degenerate.** For a cone with the parameters of Theorem 1.1, almost surely in the field:
`K ω = lbmLaw ν_{h ω}` (the limit of clauses (b), (c)) is a probability measure, it is not the Dirac mass at any path, its path is a.s.
not constant (the LBM moves), and its `J1` image `(K ω).map toCadlag` (the limit of clauses (d)) is not a Dirac mass either. -/
theorem ae_limitLaw_nondegenerate (hγ : InRange d γ) (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∀ᵐ ω ∂P, IsProbabilityMeasure (lbmLaw (gmc (alpha d γ) (h ω))) ∧
      (∀ g : PathSpace d, lbmLaw (gmc (alpha d γ) (h ω)) ≠ Measure.dirac g) ∧
      lbmLaw (gmc (alpha d γ) (h ω)) {x : PathSpace d | ∀ t, x.path t = x.path 0} = 0 ∧
      (∀ c : CadlagPath d, (lbmLaw (gmc (alpha d γ) (h ω))).map toCadlag ≠ Measure.dirac c) := by
  have hd : 1 ≤ d := by have := hγ.three_le; omega
  filter_upwards [ae_lbm_good hγ H] with ω ⟨hX, hF⟩
  exact ⟨by unfold lbmLaw; infer_instance, lbmLaw_ne_dirac hd hX hF, lbmLaw_const_eq_zero hd hX hF,
    map_toCadlag_lbmLaw_ne_dirac hd hX hF⟩

/-- **A Dirac (frozen) walk law cannot satisfy the conclusions.** Almost surely in the field, every Dirac mass is at positive distance
from the limit, both for `d^Pr` (clauses (b), (c)) and for the `J1` Lévy–Prokhorov distance (clauses (d)). So a family of
deterministic-path laws does not converge to `K` in either sense, and the clauses (b)–(d) are not satisfied by degenerate laws. -/
theorem ae_dist_dirac_pos (hγ : InRange d γ) (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∀ᵐ ω ∂P, (∀ g : PathSpace d, PathSpace.prokhorovDist (Measure.dirac g) (lbmLaw (gmc (alpha d γ) (h ω))) ≠ 0) ∧
      (∀ c : CadlagPath d, levyProkhorovEDist (Measure.dirac c) ((lbmLaw (gmc (alpha d γ) (h ω))).map toCadlag) ≠ 0) := by
  filter_upwards [ae_limitLaw_nondegenerate hγ H] with ω ⟨hP, h1, _, h3⟩
  refine ⟨fun g hg => h1 g (prokhorovDist_eq_zero_iff.1 hg).symm, fun c hc => h3 c ?_⟩
  have : IsProbabilityMeasure ((lbmLaw (gmc (alpha d γ) (h ω))).map toCadlag) := inferInstance
  exact (levyProkhorovEDist_cadlag_eq_zero_iff.1 hc).symm

end Cone

end GMCTilings.NV
