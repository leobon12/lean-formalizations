import ChargeContinuity.B3Open
import ChargeContinuity.A4Pin
import ChargeContinuity.A2xLoc

/-!
# `StB3`, part 5: "open" is a function of the noise near the site

`openSite_loc`: up to a null set the event "`(k,i)` is open" is an event of the noise of the scales `< 2^{-k}` within `(L₀ + 1 + c)2^{-k}` of the centre: the codes by `StA4`(a), the measures by the locality of the chaos.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist LSCOn IsKernelRadius)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B3
open Skel

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

theorem nearSigma_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (c : ℝ) {F F' : Set (Space d)} {r r' : ℝ} (hF : F ⊆ F') (hr : r ≤ r') : nearSigma S c F r ≤ nearSigma S c F' r' :=
  NonposCharge.Proofs.noiseBlockSigma_mono (Noi.region_mono le_rfl hF hr)

/-- the ball of a site at the other end of an edge is near the centre -/
theorem sball_nb_subset (k : ℕ) (i : Zd d) (e : Dir d) : sball (nb k i e).1 (nb k i e).2 ⊆ Metric.ball (sctr k i) ((L0 d + 1) * msh k) := by
  have hm := msh_pos k
  have hL := L0_ge d
  refine Metric.closedBall_subset_ball' ?_
  rw [dist_eq_norm]
  rcases e with _ | j
  · change msh (k + 1) / 32 + ‖sctr (k + 1) (child i) - sctr k i‖ < _
    have h1 : sctr (k + 1) (child i) - sctr k i = EuclideanSpace.single (0 : Fin d) (4 * msh k) := by
      ext a
      change 8 * msh (k + 1) * (((2 : ℤ) • i + e1 : Zd d) a : ℝ) - 8 * msh k * (i a : ℝ) = _
      have h2 : msh (k + 1) = msh k / 2 := by unfold msh; rw [pow_succ]; ring
      rw [h2, Pi.add_apply, Pi.smul_apply, e1, PiLp.single_apply, Pi.single_apply]
      split_ifs <;> push_cast [smul_eq_mul] <;> ring
    have h2 : msh (k + 1) = msh k / 2 := by unfold msh; rw [pow_succ]; ring
    rw [h1, PiLp.norm_single, Real.norm_of_nonneg (by positivity), h2]
    nlinarith
  · change msh k / 32 + ‖sctr k (i + j.1) - sctr k i‖ < _
    have h1 := norm_sctr_sub_le (k := k) (show LAdj i (i + j.1) from (isEdge_nb k i (some j)).elim (fun h => h.2) fun h => absurd h.1 (Nat.succ_ne_self k).symm)
    rw [norm_sub_rev] at h1
    nlinarith

omit [NeZero d] in
theorem sball_subset (k : ℕ) (i : Zd d) : sball k i ⊆ Metric.ball (sctr k i) ((L0 d + 1) * msh k) := by
  refine Metric.closedBall_subset_ball ?_
  nlinarith [msh_pos k, L0_ge d]

theorem nb_level (k : ℕ) (i : Zd d) (e : Dir d) : msh (nb k i e).1 ≤ msh k := by
  rcases e with _ | j
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
  · exact le_rfl

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {β : ℝ} {T : Set ℝ}

/-- the normalized chaos in a ball `sball k' i' ⊆ U`, `k' ≥ k` -/
theorem smeas_loc (S : Setup K P) (β : ℝ) {c : ℝ} (hc : IsKernelRadius K c) {k k' : ℕ} (hk : msh k' ≤ msh k) (i' : Zd d) {U : Opens (Space d)} (hU : sball k' i' ⊆ U) :
    ∃ N : Ω → Measure (Space d), Measurable[nearSigma S c U (msh k)] N ∧ (∀ ω, N ω univ ≤ 1) ∧ smeas S β k' i' =ᵐ[P] N := by
  obtain ⟨κ, h1, h2⟩ := A2x.main_loc K S β c hc k' (sball k' i') U (measurableSet_sball k' i') hU
  refine ⟨fun ω => (κ ω)[|sball k' i'], ?_, fun ω => cond_univ_le _ _, h2.mono fun ω h => ?_⟩
  · exact (@measurable_cond _ Ω _ (nearSigma S c U (msh k')) _ (measurableSet_sball k' i') κ h1).mono (nearSigma_mono S c Subset.rfl hk) le_rfl
  · change _ = (κ ω)[|sball k' i']
    rw [← h, cond_restrict]; rfl

/-- **"Open" is an event of the noise near the site.** -/
theorem openSite_loc (hD : IsFam K χ D) (h0 : 0 ≤ β) (h1 : β < √(2 * d)) (hT : T.Countable) (hT0 : ∀ t ∈ T, 0 < t) (R : ℝ) (S : Setup K P) {c : ℝ} (hc : IsKernelRadius K c) (k : ℕ) (i : Zd d) :
    Sep.Loc P (nearSigma S c (Metric.closedBall (sctr k i) ((L0 d + 1) * msh k)) (msh k)) {ω | OpenSite S χ D β T R k i ω} := by
  have := hT.to_subtype
  let U : Opens (Space d) := ⟨Metric.ball (sctr k i) ((L0 d + 1) * msh k), Metric.isOpen_ball⟩
  have hFU : (cF k i : Set (Space d)) ⊆ U := Metric.closedBall_subset_ball (by nlinarith [msh_pos k])
  obtain ⟨φ, hφ, hφe⟩ : LocF P (nearSigma S c U (msh k)) fun ω (t : T) => Lem.code (cF k i) (D t (Xk S k ω)).toExtMetric :=
    A4.LocF.pi fun t : T => A4.Xk_local (hD t (hT0 t t.2)) S hc k (isCompact_cF k i) hFU
  obtain ⟨N₀, hN₀, hN₀', hN₀e⟩ := smeas_loc S β hc le_rfl i (U := U) (sball_subset k i)
  choose N hN hN' hNe using fun e : Dir d => smeas_loc S β hc (nb_level k i e) (nb k i e).2 (U := U) (sball_nb_subset k i e)
  let G : Set (Ω × Space d × Space d) := {q | q.2 ∈ dearC (cF k i) (cst χ T k) (ENNReal.ofReal R) (φ q.1)}
  have hG : MeasurableSet[(nearSigma S c U (msh k)).prod inferInstance] G := @measurableSet_dearC d T Ω _ (nearSigma S c U (msh k)) _ _ _ φ hφ
  refine ⟨{ω | Opn (sball k i) (N₀ ω) (fun e => N e ω) {p | (ω, p) ∈ G}}, ?_, eventuallyEqSet_iff.2 ?_⟩
  · exact nearSigma_mono S c Metric.ball_subset_closedBall le_rfl _ (@measurableSet_opn (Space d) (Dir d) _ Ω (nearSigma S c U (msh k)) N₀ N G (sball k i) _ hN₀ hN₀' hN hN' hG (measurableSet_sball k i))
  · filter_upwards [hφe, hN₀e, ae_all_iff.2 hNe, ae_reg_Xk hD hT hT0 S k, ae_prob S h0 h1] with ω a1 a2 a3 a4 a5
    have h2 : dear S χ D T R k i ω = dearC (cF k i) (cst χ T k) (ENNReal.ofReal R) (φ ω) := dear_eq fun t x y => by
      have h3 : φ ω t = Lem.wcode (cF k i) (D t (Xk S k ω), 0) := by rw [← a1]; exact code_eq (a4 t)
      rw [h3]; exact wcode_values (isCompact_cF k i) (a4 t) x y
    change OpenSite S χ D β T R k i ω ↔ Opn _ _ _ _
    rw [openSite_iff a5, h2, a2, funext a3]
    exact Iff.rfl

end ChargeContinuity.B3
