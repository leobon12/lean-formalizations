import ChargeContinuity.C8Law
import ChargeContinuity.C8Grad
import ChargeContinuity.C8Avg

/-!
# `StC8`, part 8: the inequality for the first `N` coordinates of the noise

`finite_step`: The averaging inequality for `G(x,(ω,v)) = g(state(x)(· + v))`, `Θ = Ω ×` translations. The bound `U` for the energy is the hypothesis `hU` (from `StC7`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace ChargeContinuity.C8
open Skel Skel.Sec3 NonposCharge NonposCharge.Proofs NonposCharge.Proofs.Mean

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- translations of the ball of radius `2^{-m}/(100d)` are short -/
theorem tru_mem (m : ℕ) : ∀ᵐ v ∂(tru d m), ‖v‖ ≤ 1 := by
  filter_upwards [ae_cond_mem (μ := (volume : Measure (Space d))) (Metric.isClosed_closedBall (x := (0 : Space d)) (ε := msh m / (100 * d))).measurableSet] with v hv
  refine (mem_closedBall_zero_iff.1 hv).trans ?_
  have h1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (NeZero.pos d)
  exact (div_le_one (by positivity)).2 ((msh_le_one m).trans (by linarith))

/-- a bounded measurable version -/
theorem exists_clip {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (hf : AEMeasurable f μ) {B : ℝ} (hB : ∀ x, |f x| ≤ B) : ∃ g : X → ℝ, Measurable g ∧ (∀ x, |g x| ≤ max B 0) ∧ f =ᵐ[μ] g := by
  refine ⟨fun x => max (-max B 0) (min (max B 0) (hf.mk f x)), measurable_const.max (measurable_const.min hf.measurable_mk),
    fun x => abs_le.2 ⟨le_max_left _ _, max_le (by linarith [le_max_right B 0]) (min_le_left _ _)⟩, ?_⟩
  filter_upwards [hf.ae_eq_mk] with x hx
  have h1 := abs_le.1 (hB x)
  have h2 := le_max_left B 0
  rw [← hx, min_eq_right (h1.2.trans h2), max_eq_right (by linarith)]

/-- **The inequality for finitely many coordinates.** -/
theorem finite_step (hN : StC1n d) (h1 : StC1 d) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ (K : NoiseKernel d) (χ pw : ℝ) (Q : Par d), 0 < Q.t → IsMetricAssignment K Q.t χ Q.D → IsBdyWeight (V3 d) Q.w pw (Pl3 d) → 1 ≤ Q.lam → 1 ≤ Q.cap →
    ∀ C₆ : ℝ, 0 < C₆ → Grad6 K Q C₆ → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ν : St d → Measure (Space d)), Measurable ν → (∀ x, ν x univ ≤ 1) → (∀ x, ν x (V3c d)ᶜ = 0) →
      (∀ᵐ x ∂(P.map (stX S)), (Q.g x < Q.cap → Q.IsLim x (ν x)) ∧ (Q.g x = Q.cap → ν x = 0)) → ∀ U : ℝ, 0 ≤ U →
      (∀ L : ℕ, ∫⁻ q : ℝ × Space d, hypInt ((tru d Q.m).prod (P.map (stX S))) (fun p => Mden K Q.t L p.1 (ν p.2) q) ≤ ENNReal.ofReal U) →
      ∀ {L N : ℕ} {e : Fin N → WhiteNoiseIndex d}, Orthonormal ℝ e → (∀ i, BandL L (e i)) → ∀ {φ : GSpace N → ℝ}, Measurable φ → (∀ x, φ x ∈ Icc (0 : ℝ) 1) → ∀ {p : ℝ}, ∫ ω, φ (xi S.W e ω) ∂P = p → 0 < p →
        ∫ ω, Q.g (stX S ω) ∂P ≤ 1 / p * ∫ ω, Q.gbar (stX S ω) * φ (xi S.W e ω) ∂P + C * (C₆ * Q.lam) * √(Real.log (Real.exp 1 / p)) + √(U / p) := by
  obtain ⟨C, hC, havg⟩ := avg_ae
  refine ⟨C, hC, fun K χ pw Q ht hA hw hl hcap C₆ hC₆ h6 {Ω _ P} S ν hν hν1 hνV hνl U hU0 hU {L N e} he heL {φ} hφ hφ1 {p} hp hp0 => ?_⟩
  have := S.whiteNoise.isProbabilityMeasure
  have := isProb_stX S
  have hl0 : 0 ≤ Q.lam := zero_le_one.trans hl
  obtain ⟨-, hm2, hmean⟩ := h1 hd K χ pw Q ht hA hw hl S
  have hst : ∀ v : Space d, (P.map (stX S)).map (shSt v) = P.map (stX S) := fun v => by
    rw [Measure.map_map ((hN K S).2.1 v).1 (measurable_stX S)]; exact ((hN K S).2.1 v).2
  have hgB : ∀ x, |Q.g x| ≤ Q.cap := fun x => by
    have h2 := Q.log_two_le_g hl0 (Real.log_two_lt_d9.le.trans (by linarith)) x
    rw [abs_of_nonneg ((Real.log_pos one_lt_two).le.trans h2)]; exact Q.g_le_cap hl0 x
  obtain ⟨H, hHm, hHB, hHg⟩ := exists_clip hm2 (fun p => hgB _)
  rw [max_eq_left (zero_le_one.trans hcap)] at hHB
  obtain ⟨Y, hYm, hYy, hYlaw⟩ := exists_version hN S he heL
  set γ := stdGaussian (GSpace N) with hγ
  have hξ := measurable_xi S.whiteNoise e
  have hYs : (γ.prod P).map Y = P.map (stX S) := by
    have h := congrArg (Measure.map Prod.snd) hYlaw
    rw [Measure.map_map measurable_snd (measurable_fst.prodMk hYm), Measure.map_map measurable_snd (hξ.prodMk (measurable_stX S))] at h
    exact h
  have hφp : ∫ x, φ x ∂γ = p := by
    rw [hγ, ← map_xi S he, integral_map hξ.aemeasurable hφ.aestronglyMeasurable, hp]
  -- the law of `(v, Y(· + v))`
  have hmp := mp_shift (γ.prod P) hYm hYs hst Q.m
  have hsecv : ∀ v : Space d, MeasurePreserving (fun z : GSpace N × Ω => shSt v (Y z)) (γ.prod P) (P.map (stX S)) := fun v => by
    have hv : Measurable (shSt v : St d → St d) := ((hN K S).2.1 v).1
    refine ⟨hv.comp hYm, ?_⟩
    change (γ.prod P).map (shSt v ∘ Y) = _
    rw [← Measure.map_map hv hYm, hYs, hst v]
  obtain ⟨R, hR⟩ := NonposCharge.exists_isKernelRadius K
  obtain ⟨B, hB0, hB⟩ := exists_bk_bound K L
  -- the density
  have hball : MeasurableSet {v : Space d | ‖v‖ ≤ 1} := measurableSet_le measurable_norm measurable_const
  obtain ⟨M, hM⟩ : ∃ M : GSpace N → Ω × Space d → ℝ × Space d → ℝ, M = fun x θ q => {v : Space d | ‖v‖ ≤ 1}.indicator (fun v => Mden K Q.t L v (ν (shSt v (Y (x, θ.1)))) q) θ.2 := ⟨_, rfl⟩
  have hMv : ∀ x ω v q, ‖v‖ ≤ 1 → M x (ω, v) q = Mden K Q.t L v (ν (shSt v (Y (x, ω)))) q := fun x ω v q hv => by
    rw [hM]; exact indicator_of_mem (show v ∈ {v : Space d | ‖v‖ ≤ 1} from hv) _
  have hMc : ∀ x θ q, M x θ q = 0 ∨ ‖θ.2‖ ≤ 1 := fun x θ q => by
    by_cases hv : ‖θ.2‖ ≤ 1
    · exact Or.inr hv
    · left; rw [hM]; exact indicator_of_notMem (show θ.2 ∉ {v : Space d | ‖v‖ ≤ 1} from hv) _
  have hsh : Measurable fun z : (GSpace N × (Ω × Space d)) × (ℝ × Space d) => ((z.1.2.2, shSt z.1.2.2 (Y (z.1.1, z.1.2.1))), z.2) := by
    have ha : Measurable fun z : (GSpace N × (Ω × Space d)) × (ℝ × Space d) => (z.1.1, z.1.2.1) := measurable_fst.fst.prodMk measurable_fst.snd.fst
    have hb : Measurable fun z : (GSpace N × (Ω × Space d)) × (ℝ × Space d) => z.1.2.2 := measurable_fst.snd.snd
    exact (hb.prodMk (measurable_shSt.comp (hb.prodMk (hYm.comp ha)))).prodMk measurable_snd
  have hMm : Measurable fun z : (GSpace N × (Ω × Space d)) × (ℝ × Space d) => M z.1.1 z.1.2 z.2 := by
    have h2 := ((measurable_Mden (K := K) hν hν1 Q.t L).comp hsh).indicator ((measurable_fst.snd.snd : Measurable fun z : (GSpace N × (Ω × Space d)) × (ℝ × Space d) => z.1.2.2) hball)
    rw [hM]; exact h2
  have hM0 : ∀ x θ q, 0 ≤ M x θ q := fun x θ q => by
    rcases hMc x θ q with h | h
    · rw [h]
    · rw [show θ = (θ.1, θ.2) from rfl, hMv _ _ _ _ h]; exact Mden_nonneg ht.le _ _ _ _
  have hMB : ∀ x θ q, M x θ q ≤ Q.t * B := fun x θ q => by
    rcases hMc x θ q with h | h
    · rw [h]; positivity
    · rw [show θ = (θ.1, θ.2) from rfl, hMv _ _ _ _ h]; exact Mden_le ht.le hB0 hB _ (hν1 _) _
  have hMs : ∀ x θ, ∀ q ∉ reg d L R, M x θ q = 0 := fun x θ q hq => by
    rcases hMc x θ q with h | h
    · exact h
    · rw [show θ = (θ.1, θ.2) from rfl, hMv _ _ _ _ h]; exact Mden_reg hR _ _ h (hνV _) hq
  have hyp : ∀ q, hypInt (γ.prod (P.prod (tru d Q.m))) (fun z : GSpace N × (Ω × Space d) => M z.1 z.2 q) = hypInt ((tru d Q.m).prod (P.map (stX S))) (fun z => Mden K Q.t L z.1 (ν z.2) q) := fun q => by
    have ha : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : GSpace N × (Ω × Space d) ≃ᵐ (GSpace N × Ω) × Space d) (γ.prod (P.prod (tru d Q.m))) ((γ.prod P).prod (tru d Q.m)) := (measurePreserving_prodAssoc γ P (tru d Q.m)).symm
    have hb := hmp.comp ha
    have hc : Measurable fun z : Space d × St d => Mden K Q.t L z.1 (ν z.2) q := (measurable_Mden (K := K) hν hν1 Q.t L).comp (measurable_id.prodMk measurable_const)
    rw [← hb.map_eq, hyp_map _ hb.measurable hc]
    have hv : ∀ᵐ z ∂(γ.prod (P.prod (tru d Q.m))), ‖z.2.2‖ ≤ 1 := Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (tru_mem Q.m))
    have hae : (fun z : GSpace N × (Ω × Space d) => M z.1 z.2 q) =ᵐ[γ.prod (P.prod (tru d Q.m))] _ := hv.mono fun z hz => hMv z.1 z.2.1 z.2.2 q hz
    simp only [hypInt, eLpNorm_congr_ae hae]
    rfl
  -- the function
  have hGm : Measurable (Function.uncurry fun (x : GSpace N) (θ : Ω × Space d) => H (θ.2, Y (x, θ.1))) :=
    hHm.comp (measurable_snd.snd.prodMk (hYm.comp (measurable_fst.prodMk measurable_snd.fst)))
  have hHv := Measure.ae_ae_of_ae_prod hHg
  have hψ : ∀ᵐ v ∂(tru d Q.m), ∀ᵐ ω ∂P, LipschitzWith (Q.t * √L + C₆ * Q.lam).toNNReal (fun x => Q.g (ys S e L v x ω)) ∧ (∀ x, |Q.g (ys S e L v x ω)| ≤ Q.cap) ∧
      (fun x => H (v, Y (x, ω))) =ᵐ[volume] fun x => Q.g (ys S e L v x ω) := by
    filter_upwards [hHv] with v hv
    have h2 : ∀ᵐ z ∂(γ.prod P), H (v, Y z) = Q.g (ys S e L v z.1 z.2) := by
      filter_upwards [ae_of_ae_map hYm.aemeasurable (hYs.symm ▸ hv), hYy] with z hz hzy
      rw [← hz, ys, hzy]
    have h3 := Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := P) (ν := γ)).quasiMeasurePreserving.ae h2)
    filter_upwards [lip_part h6 S he heL v, h3] with ω h4 h5
    exact ⟨h4, fun x => hgB _, (volume_ac_stdGaussian N).ae_le h5⟩
  have hgr : ∀ᵐ v ∂(tru d Q.m), ∀ᵐ z ∂(γ.prod P), ∀ (h : GSpace N) (δ : ℝ), HasDerivAt (fun s : ℝ => Q.g (ys S e L v (z.1 + s • h) z.2)) δ 0 →
      |δ - ∑ i, h i * ∫ q, M z.1 (z.2, v) q * e i q| ≤ C₆ * Q.lam * ‖h‖ := by
    filter_upwards [tru_mem Q.m] with v hv
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (grad_part h6 hC₆.le hl0 S he heL hv), hYy, (hsecv v).quasiMeasurePreserving.ae hνl] with z hz hzy hzν h δ hδ
    simp only [hMv _ _ _ _ hv]
    have hzy' : shSt v (Y (z.1, z.2)) = ys S e L v z.1 z.2 := by rw [ys, hzy]
    rw [hzy']
    rw [show shSt v (Y z) = ys S e L v z.1 z.2 from hzy'] at hzν
    exact hz z.1 _ (hν1 _) (hνV _) hzν.1 hzν.2 h δ hδ
  have key := havg P (tru d Q.m) volume hMm hM0 hMB (measurableSet_reg L R) (volume_reg L R) hMs he (G := fun x θ => H (θ.2, Y (x, θ.1))) hGm (fun _ _ => hHB _)
    (ψ₀ := fun θ x => Q.g (ys S e L θ.2 x θ.1)) hψ (Λ := C₆ * Q.lam) (by positivity) hgr hφ hφ1 hφp hp0 hU0 (by simp only [← hγ, hyp]; exact hU L)
  -- back to the noise
  have hbar : ∀ᵐ ω ∂P, ∫ v, H (v, stX S ω) ∂(tru d Q.m) = Q.gbar (stX S ω) := by
    have h2 := Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := P.map (stX S)) (ν := tru d Q.m)).quasiMeasurePreserving.ae hHg)
    filter_upwards [ae_of_ae_map (measurable_stX S).aemeasurable h2] with ω hω
    exact (integral_congr_ae hω).symm
  have hsplit : ∀ {φ : GSpace N → ℝ}, Measurable φ → (∀ x, φ x ∈ Icc (0 : ℝ) 1) → ∫ x, (∫ θ : Ω × Space d, H (θ.2, Y (x, θ.1)) ∂(P.prod (tru d Q.m))) * φ x ∂γ = ∫ ω, Q.gbar (stX S ω) * φ (xi S.W e ω) ∂P := fun {φ} hφ hφ1 => by
    rw [integral_split (measurable_stX S) hξ hYm hYlaw (tru d Q.m) hHm hHB hφ hφ1]
    refine integral_congr_ae (hbar.mono fun ω hω => ?_)
    simp only [hω]
  have h0 := hsplit (φ := fun _ => 1) measurable_const fun _ => ⟨zero_le_one, le_rfl⟩
  simp only [mul_one] at h0
  rw [h0, hmean, hsplit hφ hφ1] at key
  exact key

end ChargeContinuity.C8
