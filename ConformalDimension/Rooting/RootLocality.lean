import ConformalDimension.Rooting.RootCutoff
import LBMHigherDim.DMS.Lateral.LGF
import HigherDimLQGMetric.Field.LGFPlusCont

/-!
# Locality with one version for a whole family of perturbations (packet PC4b, item 3)

The locality property (II) of a strong metric gives, for each field, a measurable version `F` with
`D_h(·,·;U) = F(h|_U)` a.s. The rooting argument needs ONE version `F` that serves both the normalized LGF `g` itself
(so that its null set is fixed and transfers to the rooted field) and the perturbed fields `g + ψ_x` for Lebesgue-a.e.
`x` (`ψ_x` the cut-off insertion). This is obtained by applying (II) on the product space `Θ × 𝒟'(ℝ^d)` to the
field `(θ, g) ↦ g + Ψ(θ)` (an LGF plus a random continuous function) and Fubini:

* `exists_locality_family`: any measurable `Ψ : Θ → C(ℝ^d, ℝ)` and probability `ν` on `Θ`;
* `exists_locality_cut`: `Θ = ℝ^d ⊕ Unit`, `ν = ½ (uniform on B(0, k+1)) + ½ δ`, `Ψ = cut-off insertion ⊔ 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Rooting

open HigherDimLQGMetric GMCTilings.Normalizer
open HigherDimLFPP (Rd)

variable {d : ℕ} {ξ Q : ℝ} {D : DistRd d → ContMetric d}

/-- The canonical normalized LGF (`id` on `(𝒟'(ℝ^d), normLGFLaw d)`) is an LGF plus a continuous function. -/
theorem isLGFPlusCont_normLGFLaw (hd : 2 ≤ d) :
    IsLGFPlusCont (id : DistRd d → DistRd d) (normLGFLaw d) :=
  (normLGFLaw_spec d hd).2.1.1.isLGFPlusCont

/-- **Locality along a measurable family of continuous perturbations, with one version `F`.** -/
theorem exists_locality_family (hd : 2 ≤ d) (hD : IsStrongExpMetric d ξ Q D)
    (U : TopologicalSpace.Opens (Rd d)) {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ)
    [IsProbabilityMeasure ν] (Ψ : Θ → C(Rd d, ℝ)) (hΨ : Measurable Ψ) :
    ∃ F : DistOn U → (Rd d → Rd d → ℝ≥0∞), Measurable F ∧ ∀ᵐ θ ∂ν, ∀ᵐ g ∂(normLGFLaw d),
      ∀ z ∈ U, ∀ w ∈ U, (D (addFun g (Ψ θ))).internal U z w =
        F (restrictTo U (addFun g (Ψ θ))) z w := by
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec d hd).1
  have hmap : (ν.prod (normLGFLaw d)).map Prod.snd = normLGFLaw d := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hLGF : IsWholeSpaceLGF (fun p : Θ × DistRd d => id p.2) (ν.prod (normLGFLaw d)) :=
    (normLGFLaw_spec d hd).2.1.1.comp_of_map_eq measurable_snd hmap
  have hH : IsLGFPlusCont (fun p : Θ × DistRd d => addFun (id p.2) (Ψ p.1))
      (ν.prod (normLGFLaw d)) :=
    hLGF.isLGFPlusCont.addFun (hΨ.comp measurable_fst)
  obtain ⟨F, hFm, hF⟩ := hD.locality (ν.prod (normLGFLaw d)) _ hH U
  exact ⟨F, hFm, Measure.ae_ae_of_ae_prod hF⟩

/-- The mixing measure `½ (uniform on B(0, k+1)) ∘ inl⁻¹ + ½ δ_{inr ()}` on `ℝ^d ⊕ Unit`. -/
def cutMix (d : ℕ) (k : ℕ) : Measure (Rd d ⊕ Unit) :=
  (2⁻¹ : ℝ≥0∞) • ((volume (Metric.ball (0 : Rd d) (k + 1)))⁻¹ •
      (volume.restrict (Metric.ball (0 : Rd d) (k + 1)))).map (Sum.inl (β := Unit)) +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (Sum.inr ())

theorem cutMix_ball_ne_zero (k : ℕ) : volume (Metric.ball (0 : Rd d) (k + 1)) ≠ 0 :=
  (Metric.measure_ball_pos volume (0 : Rd d) (by positivity)).ne'

theorem cutMix_ball_ne_top (k : ℕ) : volume (Metric.ball (0 : Rd d) (k + 1)) ≠ ∞ :=
  measure_ball_lt_top.ne

instance isProbabilityMeasure_cutMix (k : ℕ) : IsProbabilityMeasure (cutMix d k) := by
  constructor
  have h1 : ((volume (Metric.ball (0 : Rd d) (k + 1)))⁻¹ •
      (volume.restrict (Metric.ball (0 : Rd d) (k + 1)))).map (Sum.inl (β := Unit)) univ = 1 := by
    rw [Measure.map_apply measurable_inl MeasurableSet.univ, preimage_univ, Measure.smul_apply,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel (cutMix_ball_ne_zero k) (cutMix_ball_ne_top k)]
  simp only [cutMix, Measure.add_apply, Measure.smul_apply, h1, measure_univ, smul_eq_mul, mul_one,
    ENNReal.inv_two_add_inv_two]

/-- **One locality version for the field and its cut-off rooted perturbations** (`U` open, cut-off radius
`1/(n+1)`, roots in `B(0, k+1)`). -/
theorem exists_locality_cut (hd : 2 ≤ d) (hD : IsStrongExpMetric d ξ Q D)
    (U : TopologicalSpace.Opens (Rd d)) (γ : ℝ) (n k : ℕ) :
    ∃ F : DistOn U → (Rd d → Rd d → ℝ≥0∞), Measurable F ∧
      (∀ᵐ g ∂(normLGFLaw d), ∀ z ∈ U, ∀ w ∈ U, (D g).internal U z w = F (restrictTo U g) z w) ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Rd d) (k + 1))), ∀ᵐ g ∂(normLGFLaw d),
        ∀ z ∈ U, ∀ w ∈ U, (D (addFun g (cutInsCM hd γ n x))).internal U z w =
          F (restrictTo U (addFun g (cutInsCM hd γ n x))) z w := by
  set Ψ : Rd d ⊕ Unit → C(Rd d, ℝ) := Sum.elim (cutInsCM hd γ n) fun _ => 0 with hΨdef
  have hΨ : Measurable Ψ := (measurable_cutInsCM hd γ n).sumElim measurable_const
  obtain ⟨F, hFm, hF⟩ := exists_locality_family hd hD U (cutMix d k) Ψ hΨ
  refine ⟨F, hFm, ?_, ?_⟩
  · have h2 := (ae_add_measure_iff.1 hF).2
    rw [Measure.ae_ennreal_smul_measure_iff (by norm_num)] at h2
    by_contra hcon
    have hmem : Sum.inr () ∈ {θ : Rd d ⊕ Unit | ¬ ∀ᵐ g ∂(normLGFLaw d), ∀ z ∈ U, ∀ w ∈ U,
        (D (addFun g (Ψ θ))).internal U z w = F (restrictTo U (addFun g (Ψ θ))) z w} := by
      simp only [mem_ofPred_eq, hΨdef, Sum.elim_inr, addFun_zero]
      exact hcon
    have := ae_iff.1 h2
    rw [Measure.dirac_apply_of_mem hmem] at this
    exact one_ne_zero this
  · have h1 := (ae_add_measure_iff.1 hF).1
    rw [Measure.ae_ennreal_smul_measure_iff (by norm_num)] at h1
    have h1' := ae_of_ae_map measurable_inl.aemeasurable h1
    rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 (cutMix_ball_ne_top k))] at h1'
    simpa only [hΨdef, Sum.elim_inl] using h1'

end ConformalDimension.Rooting
