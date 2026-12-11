import PositiveQMetric.Field.StationaryRealization
import HigherDimLFPP.Paths.Compare
import HigherDimLFPP.Paths.Measurable

/-!
# The stationary convolution field and the exact independent split (2.10)

SV-01.19; paper §2, display (2.10) and the definitions before it, text lines 370–389
(PDF p. 8). For real `0 ≤ k ≤ t`, `X_t = H_{0,∞} * ρ_{2^{-t}}`,
`X^f_{k,t} = H_{0,∞}^{<2^{-k}} * ρ_{2^{-t}}`, and

  `X_t = H_k * ρ_{2^{-t}} + X^f_{k,t}`, the two summands independent, and
  `X^f_{k,t}(2^{-k} · + z)` has the law of `X_{t-k}`.

The constructions are F-0's (`Field/Stationary*.lean`), on the given white noise and for
arbitrary admissible `K` and compact mollifier `ρ`. This module states the step in the
source's form, adds the sharp analogue, and the path-metric similarity with its Euclidean
length factor `2^{-k}`, including infinite distances, and the resulting law identity of
the induced constrained distances.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace PositiveQMetric.S01

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ} {F : Ω → Distribution d}

/-- SV-01.19, (2.10): on one common version, for every sample and every point, the stationary
field splits exactly into the terminally mollified coarse sharp field and the mollified fine
distribution below `2^{-k}`; the fine part realizes the literal fine convolution integral; the
two summands are independent as whole fields; and for every fixed `z` the rescaled fine part
has the law of `X_{t-k}` as a random continuous function. -/
theorem sv01_19_stationary_split (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F) (ρ : Mollifier d)
    (k t : ℝ≥0) (hkt : k ≤ t) {H : Space d → Ω → ℝ} (hH : IsSharpVersion P W K k H) :
    (∀ ω x, stationaryField ρ t (F ω) x =
      coarseMollification ρ t ⟨fun u => H u ω, hH.continuous ω⟩ x +
        stationaryField ρ t (fineBelow (F ω) ⟨fun u => H u ω, hH.continuous ω⟩) x) ∧
    (∀ x, (fun ω => stationaryField ρ t (fineBelow (F ω) ⟨fun u => H u ω, hH.continuous ω⟩) x)
      =ᵐ[P] convolutionIntegral W K (dyadicScale k) ρ (dyadicScale t) x) ∧
    IndepFun (fun ω x => coarseMollification ρ t ⟨fun u => H u ω, hH.continuous ω⟩ x)
      (fun ω x => stationaryField ρ t (fineBelow (F ω) ⟨fun u => H u ω, hH.continuous ω⟩) x) P ∧
    ∀ z : Space d,
      P.map (fun ω => (⟨fun x => stationaryField ρ t (fineBelow (F ω)
        ⟨fun u => H u ω, hH.continuous ω⟩) (z + (dyadicScale k).1 • x),
        (continuous_stationaryField ρ t _).comp
          (by fun_prop : Continuous fun x : Space d => z + (dyadicScale k).1 • x)⟩ :
            C(Space d, ℝ))) =
      P.map (fun ω => mollifiedField ρ (dyadicScale (t - k)) (F ω)) :=
  ⟨fun ω x => stationaryField_split ρ t (F ω) _ x,
    fun x => stationaryFine_ae_eq hW K hF ρ k t hH x,
    independent_stationary_split hW K hF ρ k t hH,
    fun z => stationaryFine_scaling_contField hW K hF ρ k t hkt z hH⟩

omit [NeZero d] in
/-- SV-01.19, sharp analogue: `H_t = H_k + H_{k,t}` almost surely at every point, `H_k` and
the band `H_{k,t}` are independent whole fields, and the rescaled band
`H_{k,t}(2^{-k} · + z)` has the joint law of `H_{t-k}`. -/
theorem sv01_19_sharp_split (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (k t : ℝ≥0) (hkt : k ≤ t) (z : Space d) :
    (∀ x, sharpIntegral W K t x =ᵐ[P] fun ω => sharpIntegral W K k x ω +
      bandIntegral W K (dyadicScale t) (dyadicScale k) x ω) ∧
    IndepFun (fun ω x => bandIntegral W K (dyadicScale t) (dyadicScale k) x ω)
      (fun ω x => sharpIntegral W K k x ω) P ∧
    P.map (fun ω (x : Space d) => bandIntegral W K (dyadicScale t) (dyadicScale k)
      (z + (dyadicScale k).1 • x) ω) =
      P.map (fun ω (x : Space d) => sharpIntegral W K (t - k) x ω) := by
  refine ⟨fun x => sharpIntegral_split hW K k t hkt x,
    independent_bandIntegrals hW K _ _ _ _ le_rfl, ?_⟩
  have h := bandIntegral_scaling hW K (dyadicScale k) z (I := Space d)
    (fun _ => dyadicScale (t - k)) (fun _ => ⟨1, zero_lt_one⟩) (fun x => x)
  have h1 : (⟨(dyadicScale k).1 * (dyadicScale (t - k)).1,
      mul_pos (dyadicScale k).2 (dyadicScale (t - k)).2⟩ : Scale) = dyadicScale t := by
    apply Subtype.ext
    simp only [dyadicScale, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [NNReal.coe_sub hkt]
    ring
  have h2 : (⟨(dyadicScale k).1 * 1, mul_pos (dyadicScale k).2 zero_lt_one⟩ : Scale) =
      dyadicScale k := Subtype.ext (mul_one _)
  simp only [h1, h2] at h
  exact h

omit [NeZero d] in
/-- Path-metric similarity with the Euclidean length factor, in the extended carrier (absent
paths give `∞` on both sides): for `r > 0`,
`D_{z + rV}(z + r x, z + r y; φ) = r · D_V(x, y; φ(z + r ·))`. -/
theorem weightedDistanceIn_similarity (ξ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ)
    (z : Space d) {r : ℝ} (hr : 0 < r) (V : Set (Space d)) (x y : Space d) :
    weightedDistanceIn ξ φ ((fun u => z + r • u) '' V) (z + r • x) (z + r • y) =
      ENNReal.ofReal r * weightedDistanceIn ξ (fun u => φ (z + r • u)) V x y := by
  let T : Space d → Space d := fun u => z + r • u
  let Tinv : Space d → Space d := fun w => r⁻¹ • (w - z)
  have hT : ContDiff ℝ 1 T := contDiff_const.add (contDiff_id.const_smul r)
  have hTinv : ContDiff ℝ 1 Tinv := (contDiff_id.sub contDiff_const).const_smul r⁻¹
  have hTT : ∀ w, T (Tinv w) = w := fun w => by
    simp only [T, Tinv, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hTT' : ∀ u, Tinv (T u) = u := fun u => by
    simp only [T, Tinv, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hpre : T ⁻¹' (T '' V) = V := preimage_image_eq V fun a b h => by
    rw [← hTT' a, h, hTT' b]
  have hφT : Continuous fun u => φ (z + r • u) := hφ.comp (by fun_prop)
  by_cases hj : HigherDimLFPP.PcwJoined V x y
  · have hj' : HigherDimLFPP.PcwJoined (T '' V) (T x) (T y) := by
      obtain ⟨γ, hγ, hγV⟩ := hj
      exact ⟨fun u => T (γ u), hγ.comp_contDiff hT, fun u hu => ⟨γ u, hγV hu, rfl⟩⟩
    rw [weightedDistanceIn_eq_ofReal ξ hφ hj', weightedDistanceIn_eq_ofReal ξ hφT hj,
      ← ENNReal.ofReal_mul hr.le]
    congr 1
    have h := HigherDimLFPP.lfppDistOn_sim_image (LinearIsometryEquiv.refl ℝ (Space d)) z hr ξ
      φ V x y
    simpa only [LinearIsometryEquiv.coe_refl, id_eq] using h
  · have hj' : ¬ HigherDimLFPP.PcwJoined (T '' V) (T x) (T y) := by
      rintro ⟨γ, hγ, hγV⟩
      apply hj
      have hp := hγ.comp_contDiff hTinv
      rw [hTT', hTT'] at hp
      refine ⟨fun u => Tinv (γ u), hp, fun u hu => ?_⟩
      have hmem : T (Tinv (γ u)) ∈ T '' V := by rw [hTT]; exact hγV hu
      rw [← hpre]
      exact hmem
    rw [weightedDistanceIn_eq_top ξ _ hj', weightedDistanceIn_eq_top ξ _ hj,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hr).ne']

omit [NeZero d] in
/-- Constrained path distance is a Borel function of the continuous field. -/
theorem measurable_weightedDistanceIn_contField (ξ : ℝ) {U : Set (Space d)} (hU : IsOpen U)
    (x y : Space d) : Measurable fun f : C(Space d, ℝ) => weightedDistanceIn ξ f U x y := by
  by_cases hjoin : HigherDimLFPP.PcwJoined U x y
  · have heq : (fun f : C(Space d, ℝ) => weightedDistanceIn ξ f U x y) =
        fun f : C(Space d, ℝ) => ENNReal.ofReal (HigherDimLFPP.lfppDistOn ξ (⇑f) U x y) := by
      funext f
      exact weightedDistanceIn_eq_ofReal ξ f.continuous hjoin
    rw [heq]
    exact (HigherDimLFPP.measurable_lfppDistOn (fun f : C(Space d, ℝ) => f.continuous)
      (fun x => (ContinuousMap.measurable_iff_eval.1 measurable_id) x) hU ξ x y).ennreal_ofReal
  · have heq : (fun f : C(Space d, ℝ) => weightedDistanceIn ξ f U x y) = fun _ => ∞ := by
      funext f
      exact weightedDistanceIn_eq_top ξ _ hjoin
    rw [heq]
    exact measurable_const

/-- SV-01.19, metric law identity: for every fixed `z`, open `U` and `x, y`, the rescaled fine
metric `2^{k} · D_{X^f_{k,t}}(z + 2^{-k}U; z + 2^{-k}x, z + 2^{-k}y)` has the law of
`D_{X_{t-k}}(U; x, y)`. -/
theorem sv01_19_fine_metric_law (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F) (ρ : Mollifier d) (ξ : ℝ)
    (k t : ℝ≥0) (hkt : k ≤ t) {H : Space d → Ω → ℝ} (hH : IsSharpVersion P W K k H)
    (z : Space d) {U : Set (Space d)} (hU : IsOpen U) (x y : Space d) :
    (∀ ω, weightedDistanceIn ξ
        (stationaryField ρ t (fineBelow (F ω) ⟨fun u => H u ω, hH.continuous ω⟩))
        ((fun u => z + (dyadicScale k).1 • u) '' U)
        (z + (dyadicScale k).1 • x) (z + (dyadicScale k).1 • y) =
      ENNReal.ofReal (dyadicScale k).1 * weightedDistanceIn ξ
        (fun u => stationaryField ρ t (fineBelow (F ω) ⟨fun u => H u ω, hH.continuous ω⟩)
          (z + (dyadicScale k).1 • u)) U x y) ∧
    P.map (fun ω => weightedDistanceIn ξ
        (fun u => stationaryField ρ t (fineBelow (F ω) ⟨fun u => H u ω, hH.continuous ω⟩)
          (z + (dyadicScale k).1 • u)) U x y) =
      P.map (fun ω => stationaryDistanceIn ξ ρ (t - k) (F ω) U x y) := by
  refine ⟨fun ω => weightedDistanceIn_similarity ξ (continuous_stationaryField ρ t _) z
    (dyadicScale k).2 U x y, ?_⟩
  have hlaw := (sv01_19_stationary_split hW K hF ρ k t hkt hH).2.2.2 z
  have hD := measurable_weightedDistanceIn_contField (d := d) ξ hU x y
  have hbelow : Measurable fun ω => fineBelow (F ω) ⟨fun u => H u ω, hH.continuous ω⟩ :=
    HigherDimLQGMetric.wns_measurable_sub_ofCont hF.measurable hH.continuous hH.measurable
  have hm1 : Measurable fun ω => (⟨fun x => stationaryField ρ t (fineBelow (F ω)
      ⟨fun u => H u ω, hH.continuous ω⟩) (z + (dyadicScale k).1 • x),
      (continuous_stationaryField ρ t _).comp
        (by fun_prop : Continuous fun x : Space d => z + (dyadicScale k).1 • x)⟩ :
          C(Space d, ℝ)) :=
    ContinuousMap.measurable_iff_eval.2 fun x => (HigherDimLQGMetric.measurable_distOn_apply
      (mollifierTest ρ (dyadicScale t) (z + (dyadicScale k).1 • x))).comp hbelow
  have hm2 : Measurable fun ω => mollifiedField ρ (dyadicScale (t - k)) (F ω) :=
    (measurable_mollifiedField ρ (dyadicScale (t - k))).comp hF.measurable
  have h := congrArg (fun μ : Measure (C(Space d, ℝ)) => μ.map
    (fun f : C(Space d, ℝ) => weightedDistanceIn ξ f U x y)) hlaw
  rw [Measure.map_map hD hm1, Measure.map_map hD hm2] at h
  exact h

#print axioms sv01_19_stationary_split
#print axioms sv01_19_sharp_split
#print axioms weightedDistanceIn_similarity
#print axioms measurable_weightedDistanceIn_contField
#print axioms sv01_19_fine_metric_law

end PositiveQMetric.S01
