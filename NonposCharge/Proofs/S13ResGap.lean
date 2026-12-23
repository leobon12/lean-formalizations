import NonposCharge.Proofs.S13ResZero
import NonposCharge.Proofs.S13ResDel
import NonposCharge.Proofs.S13ResInd

/-!
# Lemma 13.1(c), with `C₃ = 1`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped RealInnerProductSpace NNReal

namespace NonposCharge.Proofs.S13Res

theorem comap_single_le {d : ℕ} {α T : Type*} (f : α → T → C(Space d, ℝ)) (k : T) :
    MeasurableSpace.comap (fun a => f a k) inferInstance ≤ MeasurableSpace.comap (fun a (p : T × Space d) => f a p.1 p.2) MeasurableSpace.pi := by
  let m : MeasurableSpace α := MeasurableSpace.comap (fun a (p : T × Space d) => f a p.1 p.2) MeasurableSpace.pi
  refine Measurable.comap_le (ContinuousMap.measurable_iff_eval.2 fun x => ?_)
  exact (measurable_pi_apply (k, x)).comp (comap_measurable fun a (p : T × Space d) => f a p.1 p.2)

theorem isTailGap_one {d : ℕ} [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) : IsTailGap K 1 := by
  intro Ψ Ω _ P S Y hY t ht A hA
  have hmono : Monotone t := monotone_nat_of_le_succ fun n => le_self_add.trans (ht n)
  have hn : ∀ n : ℕ, (n : ℝ) ≤ t n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h : (t n : ℝ) + 1 ≤ t (n + 1) := by exact_mod_cast ht n
      push_cast; linarith
  have htop : Tendsto (fun m => (t m : ℝ)) atTop atTop := tendsto_atTop_mono hn tendsto_natCast_atTop_atTop
  refine zero_one S.whiteNoise (e := fun n x => evec Ψ (t n) x) (η := fun n x ω => (S.ht (t n) ω - Y (t n) ω) x) (fun n x => ?_)
    (fun n x => resid_ae_eq hd hY (t n) x) (fun n x => ?_) (fun m => ?_)
  · have h1 : Measurable fun ω => S.H 0 (t n) x ω + (S.g ω x - S.sphereConst ω) :=
      (S.measurable_H (t n).2 x).add ((S.coarse.measurable x).sub (measurable_sphereConst S))
    exact h1.sub (ContinuousMap.measurable_iff_eval.1 (hY.measurable (t n)) x)
  · refine ⟨fun m => √(del K (t n) (t m)), ?_, ?_⟩
    · have := ((tendsto_del Ψ (t n)).comp htop).sqrt
      rwa [Real.sqrt_zero] at this
    · filter_upwards [eventually_ge_atTop n] with m hm v hv
      refine abs_inner_le Ψ (NNReal.coe_le_coe.2 (hmono hm)) x (isLate_span Ψ (t m) ?_ hv ⟨_, ⟨⟨m, le_rfl⟩, 0⟩, rfl⟩)
      rintro _ ⟨p, rfl⟩
      exact ⟨t p.1.1, p.2, NNReal.coe_le_coe.2 (hmono p.1.2), rfl⟩
  · have h1 := MeasurableSpace.measurableSet_iInf.1 hA m
    have h2 : (⨆ (n : ℕ) (_ : m ≤ n), MeasurableSpace.comap (fun ω => S.ht (t n) ω - Y (t n) ω) inferInstance) ≤
        MeasurableSpace.comap (fun ω (p : {k // m ≤ k} × Space d) => (S.ht (t p.1.1) ω - Y (t p.1.1) ω) p.2) MeasurableSpace.pi :=
      iSup₂_le fun n hn => comap_single_le (fun ω (k : {k // m ≤ k}) => S.ht (t k.1) ω - Y (t k.1) ω) ⟨n, hn⟩
    exact h2 _ h1

end NonposCharge.Proofs.S13Res
