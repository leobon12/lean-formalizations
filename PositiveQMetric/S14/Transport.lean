import PositiveQMetric.S14.DenseComparison
import PositiveQMetric.S14.InverseHolder
import PositiveQMetric.S14.B_Inputs

/-!
# Coordinate transport between `Space d` and `Fin d → ℝ` for §13.2

The §13.2 geometry of SV-14.1–9 and SV-14.18 is stated on `Fin d → ℝ` with
its sup norm (the blueprint's cubical tests); the source-facing metrics of
Assembly, §12 and §13.1–13.2 (`Space d`, Euclidean) live on the Euclidean
type. Pulling an extended metric back along the coordinate equivalence
`Fin d → ℝ ≃ Space d` changes nothing in its values. This file proves:

* the SV-14.18 conclusion transfers back to `Space d` metrics
  (`profileDenseComparisonInput_of_comapEquiv`);
* the compact inverse-Hölder output of SV-14.2 / SV-13.16 on `Space d` gives
  the germ hypothesis `GermInverseHolder` of SV-14.4/14.5/14.18 for the pulled
  back metric (sup norm ≤ Euclidean norm), so SV-14.2 is consumed by SV-14.18
  without a new input (`germInverseHolder_of_SV13_16`);
* lower semicontinuity transfers (`lowerSemicontinuous_comapEquiv`);
* SV-14.21's density input `StrongProfileDenseComparisonInput` follows from
  SV-14.18 applied to the pulled-back pairs (`strongProfileDense_of_density`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace PositiveQMetric

namespace ExtMetric

/-- Pull an extended metric back along an equivalence. -/
def comapEquiv {α β : Type*} (D : ExtMetric β) (e : α ≃ β) : ExtMetric α where
  dist p := D (e p.1, e p.2)
  isExtMetric := ⟨fun _ => D.isExtMetric.1 _,
    fun _ _ h => e.injective (D.isExtMetric.2.1 _ _ h),
    fun _ _ => D.isExtMetric.2.2.1 _ _, fun _ _ _ => D.isExtMetric.2.2.2 _ _ _⟩

@[simp] theorem comapEquiv_apply {α β : Type*} (D : ExtMetric β) (e : α ≃ β) (x y : α) :
    D.comapEquiv e (x, y) = D (e x, e y) := rfl

end ExtMetric

namespace S14

/-- The coordinate equivalence `Fin d → ℝ ≃ Space d`. -/
def coordEquiv (d : ℕ) : (Fin d → ℝ) ≃ Space d where
  toFun := WithLp.toLp 2
  invFun := WithLp.ofLp
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem continuous_coordEquiv (d : ℕ) : Continuous (coordEquiv d) :=
  PiLp.continuous_toLp 2 _

/-- The sup norm is at most the Euclidean norm. -/
theorem norm_le_norm_coordEquiv {d : ℕ} (v : Fin d → ℝ) : ‖v‖ ≤ ‖coordEquiv d v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  exact PiLp.norm_apply_le (coordEquiv d v) i

/-- The SV-14.18 conclusion transfers back along any equivalence. -/
theorem profileDenseComparisonInput_of_comapEquiv {Ω α β : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D E : Ω → ExtMetric β) (cD cE : ℝ → ℝ) (e : α ≃ β)
    (h : ProfileDenseComparisonInput μ (fun ω => (D ω).comapEquiv e)
      (fun ω => (E ω).comapEquiv e) cD cE) :
    ProfileDenseComparisonInput μ D E cD cE := by
  intro δ hδ hδ1
  obtain ⟨C, hC, hcomp⟩ := h δ hδ hδ1
  refine ⟨C, hC, fun R hR hS => ?_⟩
  filter_upwards [hcomp R hR hS] with ω hω x y
  simpa using hω (e.symm x) (e.symm y)

/-- Lower semicontinuity transfers along the coordinate homeomorphism. -/
theorem lowerSemicontinuous_comapEquiv {d : ℕ} (D : ExtMetric (Space d))
    (hD : LowerSemicontinuous D.dist) :
    LowerSemicontinuous (D.comapEquiv (coordEquiv d)).dist :=
  hD.comp ((continuous_coordEquiv d).prodMap (continuous_coordEquiv d))

/-- SV-14.2 / SV-13.16 consumed by SV-14.4–5: a compact inverse-Hölder bound
on `Space d` gives the germ inverse-Hölder hypothesis for the pulled-back
metric on `Fin d → ℝ`, with the same deterministic exponent. -/
theorem germInverseHolder_of_compact_bound {d : ℕ} (D : ExtMetric (Space d)) {α : ℝ}
    (hα : 0 < α)
    (hK : ∀ K : Set (Space d), IsCompact K → ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K,
      ENNReal.ofReal ‖x - y‖ ≤ ENNReal.ofReal C * D (x, y) ^ α) :
    GermInverseHolder (D.comapEquiv (coordEquiv d)) α := by
  intro x P
  set K : Set (Space d) := coordEquiv d '' (P.curve '' Icc 0 P.duration)
  have hKc : IsCompact K :=
    ((isCompact_Icc).image_of_continuousOn P.euclidean_continuous).image
      (continuous_coordEquiv d)
  obtain ⟨C, hC, hb⟩ := hK K hKc
  refine ⟨C, hC, fun t ht => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) P.duration := ⟨le_rfl, P.duration_pos.le⟩
  have hx : coordEquiv d x ∈ K := ⟨P.curve 0, ⟨0, h0, rfl⟩, by rw [P.start]⟩
  have hy : coordEquiv d (P.curve t) ∈ K := ⟨P.curve t, ⟨t, ht, rfl⟩, rfl⟩
  have hbound := hb _ hx _ hy
  have hfin : D (coordEquiv d x, coordEquiv d (P.curve t)) < ⊤ :=
    (P.metric_displacement_le ht).trans_lt ENNReal.ofReal_lt_top
  set m := D (coordEquiv d x, coordEquiv d (P.curve t)) with hm
  have hm' : m ^ α = ENNReal.ofReal (m.toReal ^ α) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα.le,
      ENNReal.ofReal_toReal hfin.ne]
  rw [hm', ← ENNReal.ofReal_mul hC.le] at hbound
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound
  have hsub : coordEquiv d x - coordEquiv d (P.curve t) = coordEquiv d (x - P.curve t) := rfl
  rw [hsub] at hreal
  calc ‖P.curve t - x‖ = ‖x - P.curve t‖ := norm_sub_rev _ _
    _ ≤ ‖coordEquiv d (x - P.curve t)‖ := norm_le_norm_coordEquiv _
    _ ≤ C * m.toReal ^ α := hreal
    _ = C * ((D.comapEquiv (coordEquiv d)) (x, P.curve t)).toReal ^ α := rfl

/-- The SV-13.16 contract (also the SV-14.2 conclusion `canonical_inverse_holder`)
gives, almost surely, the germ hypothesis of SV-14.18 with a deterministic
exponent. -/
theorem germInverseHolder_of_SV13_16 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → LSCMetric (Space d)) (h : S13.SV13_16Input P M) :
    ∃ α : ℝ, 0 < α ∧ ∀ᵐ ω ∂P,
      GermInverseHolder ((M ω).toExtMetric.comapEquiv (coordEquiv d)) α := by
  obtain ⟨α, hα, hae⟩ := h
  refine ⟨α, hα, ?_⟩
  filter_upwards [hae] with ω hω
  exact germInverseHolder_of_compact_bound (M ω).toExtMetric hα hω

/-- SV-14.18 for every strong competitor gives SV-14.21's density input:
`StrongProfileDenseComparisonInput` from the SV-14.18 hypotheses on the
pulled-back pairs. The hypotheses are exactly those of
`comparison_of_profile_small_on_dense_blocks`, for each strong `D`. -/
theorem strongProfileDense_of_density {Ω : Type} [MeasurableSpace Ω] (p : Assembly.Parameters)
    (μ : Measure Ω) (h : Ω → Distribution p.d) (E : Assembly.Rule p) (cE : ℝ → ℝ)
    (hd : 3 ≤ p.d)
    (hDS : ∀ D : Assembly.Rule p, Assembly.Strong p D →
      ∃ αD αE : ℝ, 0 < αD ∧ 0 < αE ∧
        (∀ᵐ ω ∂μ,
          LowerSemicontinuous ((E (h ω)).toExtMetric.comapEquiv (coordEquiv p.d)).dist ∧
          FiniteGeodesics ((D (h ω)).toExtMetric.comapEquiv (coordEquiv p.d)) ∧
          FiniteGeodesics ((E (h ω)).toExtMetric.comapEquiv (coordEquiv p.d)) ∧
          GermInverseHolder ((D (h ω)).toExtMetric.comapEquiv (coordEquiv p.d)) αD ∧
          GermInverseHolder ((E (h ω)).toExtMetric.comapEquiv (coordEquiv p.d)) αE) ∧
        AnnularMixedDensityInput μ
          (fun ω => (D (h ω)).toExtMetric.comapEquiv (coordEquiv p.d))
          (fun ω => (E (h ω)).toExtMetric.comapEquiv (coordEquiv p.d))
          (fun r => r ^ (p.ξ.1 * Assembly.Q p)) cE) :
    StrongProfileDenseComparisonInput p μ h E cE := by
  intro D hD
  obtain ⟨αD, αE, hαD, hαE, hgeom, hdens⟩ := hDS D hD
  exact profileDenseComparisonInput_of_comapEquiv μ _ _ _ _ (coordEquiv p.d)
    (comparison_of_profile_small_on_dense_blocks hd μ _ _ _ _ hαD hαE hgeom hdens)

end S14

end PositiveQMetric

#print axioms PositiveQMetric.S14.profileDenseComparisonInput_of_comapEquiv
#print axioms PositiveQMetric.S14.germInverseHolder_of_compact_bound
#print axioms PositiveQMetric.S14.germInverseHolder_of_SV13_16
#print axioms PositiveQMetric.S14.strongProfileDense_of_density
