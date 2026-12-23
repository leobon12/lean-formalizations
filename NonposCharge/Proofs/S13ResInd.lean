import NonposCharge.Proofs.S13ResOrth
import NonposCharge.Proofs.S02Pin
import HigherDimLFPP.Field.FiniteRange
import HigherDimLQGMetric.Field.SphereBump

/-!
# Independence of `h_t - Ψ_t * h`, `t ≥ 0`, and `h` (Lemma 13.1(b))
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped RealInnerProductSpace NNReal

namespace NonposCharge.Proofs.S13Res

theorem comap_fam_le {d : ℕ} {α T : Type*} (f : α → T → C(Space d, ℝ)) :
    MeasurableSpace.comap f MeasurableSpace.pi ≤ MeasurableSpace.comap (fun a (p : T × Space d) => f a p.1 p.2) MeasurableSpace.pi := by
  let m : MeasurableSpace α := MeasurableSpace.comap (fun a (p : T × Space d) => f a p.1 p.2) MeasurableSpace.pi
  refine Measurable.comap_le (measurable_pi_iff.2 fun t => ContinuousMap.measurable_iff_eval.2 fun x => ?_)
  exact (measurable_pi_apply (t, x)).comp (comap_measurable fun a (p : T × Space d) => f a p.1 p.2)

theorem comap_dist_le {d : ℕ} {α : Type*} (f : α → Distribution d) :
    MeasurableSpace.comap f inferInstance ≤ MeasurableSpace.comap (fun a (φ : Test d) => f a φ) MeasurableSpace.pi := by
  let m : MeasurableSpace α := MeasurableSpace.comap (fun a (φ : Test d) => f a φ) MeasurableSpace.pi
  refine Measurable.comap_le (measurable_distOn_iff.2 fun φ => ?_)
  exact (measurable_pi_apply φ).comp (comap_measurable fun a (φ : Test d) => f a φ)

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {Ψ : ResidKernel K} {S : Setup K P} {Y : ℝ≥0 → Ω → C(Space d, ℝ)}

theorem resid_ae_eq (hd : 3 ≤ d) (hY : IsResidField S Ψ Y) (t : ℝ≥0) (x : Space d) :
    (fun ω => (S.ht t ω - Y t ω) x) =ᵐ[P] S.W (evec Ψ t x) := by
  obtain ⟨Y', hY', h⟩ := exists_isResidField Ψ hd S
  filter_upwards [residField_unique Ψ hY hY' t, (h t).2 x] with ω h1 h2
  rw [h1, h2]

/-- `φ - (∫φ) b_n`, where `b_n` is a mollified uniform measure on the unit sphere. -/
def sphTest (φ : Test d) (n : ℕ) : ZeroMeanTest d :=
  ⟨φ - (∫ x, φ x) • sphBump n 0 1, by
    have h : ∀ x : Space d, (φ - (∫ x, φ x) • sphBump n 0 1 : Test d) x = φ x - (∫ x, φ x) * sphBump n 0 1 x := fun x => rfl
    have hi : Integrable (φ : Space d → ℝ) := integrable_testOn φ
    have hi' : Integrable (sphBump n (0 : Space d) 1 : Space d → ℝ) := integrable_testOn _
    simp only [h]
    rw [integral_sub hi (hi'.const_mul _), integral_const_mul, integral_sphBump NeZero.one_le, mul_one, sub_self]⟩

theorem ae_tendsto_h (hd : 3 ≤ d) (S : Setup K P) : ∀ᵐ ω ∂P, ∀ φ : Test d, Tendsto (fun n => S.h ω (sphTest φ n).1) atTop (𝓝 (S.h ω φ)) := by
  filter_upwards [S.ae_sphereLimit hd] with ω h1 φ
  have h2 : ∀ n, S.h ω (sphTest φ n).1 = fineCoarseSum S.Hfine S.g ω φ - (∫ x, φ x) * sphereAvgSeq (fineCoarseSum S.Hfine S.g ω) 1 0 n := by
    intro n
    rw [h_apply, (sphTest φ n).2, mul_zero, sub_zero, sphereAvgSeq_eq_apply_sphBump, sphTest, map_sub, map_smul, smul_eq_mul]
  simp only [h2]
  rw [h_apply, mul_comm (S.sphereConst ω)]
  exact tendsto_const_nhds.sub (h1.const_mul _)

theorem indepFun_resid (hd : 3 ≤ d) (hY : IsResidField S Ψ Y) : IndepFun (fun ω (t : ℝ≥0) => S.ht t ω - Y t ω) S.h P := by
  have h1 : IndepFun (fun ω (p : ℝ≥0 × Space d) => (S.ht p.1 ω - Y p.1 ω) p.2) (fun ω (φ : ZeroMeanTest d) => S.h ω φ.1) P :=
    S.whiteNoise.indepFun_of_ae_eq (fun p : ℝ≥0 × Space d => evec Ψ p.1 p.2) (testNoiseVector K) (fun p φ => inner_evec_test Ψ p.1 p.2 φ)
      (fun p => resid_ae_eq hd hY p.1 p.2) (h_zeroMean_ae_eq S)
  let Φ : (ZeroMeanTest d → ℝ) → Test d → ℝ := fun a φ => limsup (fun n => a (sphTest φ n)) atTop
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun φ => Measurable.limsup fun n => measurable_pi_apply _
  have h2 : IndepFun (fun ω (p : ℝ≥0 × Space d) => (S.ht p.1 ω - Y p.1 ω) p.2) (fun ω (φ : Test d) => S.h ω φ) P := by
    refine (h1.comp measurable_id hΦ).congr (Eventually.of_forall fun ω => rfl) ?_
    filter_upwards [ae_tendsto_h hd S] with ω h
    funext φ
    exact (h φ).limsup_eq
  rw [IndepFun_iff_Indep] at h2 ⊢
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left h2 (comap_fam_le fun ω (t : ℝ≥0) => S.ht t ω - Y t ω)) (comap_dist_le S.h)

end NonposCharge.Proofs.S13Res
