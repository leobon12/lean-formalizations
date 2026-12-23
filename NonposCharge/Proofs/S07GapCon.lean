import NonposCharge.Proofs.S07Lip
import PositiveQMetric.Bridges.F0.CoordinateRealization
import PositiveQMetric.S06.Concentration

/-!
# Lemma 7.8 (`lem:nogap`), part 2: concentration of `log F`

`levels_concentration` is Theorem 2.3 (`inp:conc`) for a bounded measurable functional of the sequence `(H_j)_j`; the noise is realized in the coordinates of an
orthonormal basis. For `log F` the Lipschitz bound is that of Lemma 7.5(b), here for every sequence of fields, and `log F` is bounded because `U^𝗐 ≤ K̂`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric PositiveQMetric.Bridges HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs.S07Gap

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `x ↦ k_{0,j,x}` as a continuous map. -/
def kerC (K : NoiseKernel d) (j : ℕ) : C(Space d, WhiteNoiseIndex d) :=
  ⟨fun x => bandKer K 0 j x, HigherDimLFPP.Upper.continuous_bandVec K.2 (Real.rpow_pos_of_pos two_pos _) _⟩

/-- **Theorem 2.3** for a bounded functional of the fields `(H_j)_j`. -/
theorem levels_concentration (S : Setup K P) {Φ : (ℕ → C(Space d, ℝ)) → ℝ} (hm : Measurable Φ) {B : ℝ} (hB : ∀ f, |Φ f| ≤ B) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ (f f' : ℕ → C(Space d, ℝ)) (u : WhiteNoiseIndex d), (∀ j z, f j z - f' j z = ⟪u, bandKer K 0 j z⟫) → Φ f ≤ Φ f' + L * ‖u‖) :
    ∃ E : ℝ, ∀ t : ℝ, 0 ≤ t → P.real {ω | t < |Φ (fun j : ℕ => S.bandC 0 j ω) - E|} ≤ 2 * Real.exp (-t ^ 2 / (2 * L ^ 2)) := by
  have hW := S.whiteNoise
  have hv := orthonormal_coordBasis (d := d)
  have hF : ∀ (j : ℕ) z, (fun ω => S.bandC 0 j ω z) =ᵐ[P] S.W (kerC K j z) := fun j z => by
    refine Filter.EventuallyEq.trans (Eventually.of_forall fun ω => S.bandC_apply (Nat.cast_nonneg j) ω z) ?_
    exact (S.band_le (Nat.cast_nonneg j)).ae_eq z
  obtain ⟨hRm, hae, hcov⟩ := exists_coordinateRealization hW hv hasCoordExpansion_coordBasis (kerC K) (fun (j : ℕ) ω => S.bandC 0 j ω) hF
  set R : Coord → ℕ → C(Space d, ℝ) := fun y j => coordField (coordBasis d) (kerC K j) y with hR
  have hGm : Measurable fun y => Φ (R y) := hm.comp hRm
  have hGi : Integrable (fun y => Φ (R y)) stdP :=
    Integrable.of_bound hGm.aestronglyMeasurable B (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB _)
  have hsec : ∀ n : ℕ, ∀ᵐ y ∂stdP, LipschitzWith L.toNNReal fun x : EuclideanSpace ℝ (Fin n) => Φ (R (joinN n x.ofLp y)) := by
    intro n
    filter_upwards [hcov n] with y hy
    have key : ∀ x x' : EuclideanSpace ℝ (Fin n), Φ (R (joinN n x.ofLp y)) ≤ Φ (R (joinN n x'.ofLp y)) + L * dist x x' := fun x x' => by
      have h1 := s06_norm_coordShift hv n (x - x')
      rw [dist_eq_norm, ← h1]
      refine hL _ _ _ fun j z => ?_
      simp only [hR]
      rw [hy x.ofLp j, hy x'.ofLp j, WithLp.ofLp_sub, ← s06_coordShift_sub, real_inner_comm, inner_sub_right]
      simp only [ContinuousMap.add_apply, kernelPairing_apply]
      change _ = ⟪kerC K j z, _⟫ - ⟪kerC K j z, _⟫
      ring
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    rw [Real.coe_toNNReal _ hL0, Real.dist_eq, abs_le]
    have h1 := key x x'
    have h2 := key x' x
    rw [dist_comm] at h2
    constructor <;> linarith
  refine ⟨∫ ω, Φ (R fun k => S.W (coordBasis d k) ω) ∂P, fun t ht => ?_⟩
  have h := PositiveQMetric.Lit.whiteNoise_concentration hW hv hGm hGi hsec ht
  rw [Real.coe_toNNReal _ hL0] at h
  refine le_of_eq_of_le (measureReal_congr ?_) h
  filter_upwards [hae] with ω hω
  have h1 : (fun j : ℕ => S.bandC 0 j ω) = R fun k => S.W (coordBasis d k) ω := funext fun j => (hω j).symm
  change (t < |_ - _|) = (t < |_ - _|)
  rw [h1]

/-- Lemma 7.5(b) for `F`, for any two sequences of fields which differ by a Cameron-Martin shift. -/
theorem exists_markF_shift (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (η : ℝ) (a : ℕ) (M : MarkData d), 0 ≤ M.lam →
      ∀ (f f' : ℕ → Space d → ℝ) (u : WhiteNoiseIndex d), (∀ j z, f j z - f' j z = ⟪u, bandKer K 0 j z⟫) →
        S.markF ξ η a M f ≤ ENNReal.ofReal (Real.exp (C * (√M.n + M.lam) * ‖u‖)) * S.markF ξ η a M f' := by
  obtain ⟨C, hC, hsl⟩ := exists_sliceBound K
  refine ⟨max C ξ, lt_max_of_lt_left hC, fun {Ω _ P} S η a M hl f f' u h => markF_le_of_le S fun G hG => ?_⟩
  have hGm : MeasurableSet G := by
    obtain ⟨-, -, F, rfl⟩ := hG
    exact (F.isCompact_biUnion fun _ _ => isCompact_segment' _ _).measurableSet
  have hn := norm_nonneg u
  have hs := Real.sqrt_nonneg (M.n : ℝ)
  have hw : ∀ w : Target d M.m, M.lam * w.mark (alphaPar K ξ) (S.kHat ξ η M) f M.n G ≤
      M.lam * w.mark (alphaPar K ξ) (S.kHat ξ η M) f' M.n G + max C ξ * (√M.n + M.lam) * ‖u‖ := by
    intro w
    obtain ⟨B, hB, h1, h2⟩ := hsl w (M.n - M.m) u
    have h3 : w.mark (alphaPar K ξ) (S.kHat ξ η M) f M.n G ≤ w.mark (alphaPar K ξ) (S.kHat ξ η M) f' M.n G + C * ‖u‖ := by
      refine Target.mark_le_add w (kHat_nonneg S ξ η M) (by positivity) hB (fun τ x hx hxτ l hlN => ?_) h2
      convert h1 τ x hx.2 hxτ l hlN using 3
      have e1 := h (M.m + l) x
      have e2 := h M.m w.center
      simp only [windowKer, inner_sub_right]
      rw [← e1, ← e2]; ring
    have h4 := mul_le_mul_of_nonneg_left h3 hl
    have h5 : C * (M.lam * ‖u‖) ≤ max C ξ * ((√M.n + M.lam) * ‖u‖) :=
      mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_right (by linarith) hn) (by positivity) (by positivity)
    linarith
  refine markJ_le_of_le S hξ η a M ?_ (hw _) (hw _)
  refine (graphLen_le_of_abs_le hξ.le a hGm (M := √M.n * ‖u‖) fun x _ => ?_).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _)
  · rw [h, mul_comm]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ hn)
    rw [norm_bandKer K (Nat.cast_nonneg _), sub_zero]
    exact Real.sqrt_le_sqrt (mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.log_two_lt_d9.le.trans (by norm_num)))
  · rw [mul_assoc]
    exact mul_le_mul (le_max_right _ _) (mul_le_mul_of_nonneg_right (by linarith) hn) (by positivity) (by positivity)

/-- `F ≤ 2 𝒞_n e^{λK̂}`: take a graph which is a point. -/
theorem markF_le_const (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (η : ℝ) (a : ℕ) (M : MarkData d) (hM : 0 ≤ M.lam) (f : ℕ → Space d → ℝ) :
    S.markF ξ η a M f ≤ ENNReal.ofReal (2 * S.envC ξ η M.n * Real.exp (M.lam * S.kHat ξ η M)) := by
  have hC := S.envC_pos hξ η M.n
  have hw : ∀ (w : Target d M.m) (G : Set (Space d)), ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * w.mark (alphaPar K ξ) (S.kHat ξ η M) f M.n G)) ≤
      ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * S.kHat ξ η M)) := fun w G =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (w.mark_le _ (kHat_nonneg S ξ η M) _ _ _) hM)) hC.le)
  refine (iInf₂_le _ (ratSegGraphs_subset singleton_mem_ratSegGraphs)).trans ?_
  have h0 : ∀ x : Space d, graphLen ξ a (f M.n) {x} = 0 := fun x => by
    have := Measure.nullSingletonClass_hausdorff (Space d) one_pos
    rw [graphLen, Measure.restrict_singleton, measure_singleton]
    simp
  unfold Setup.markJ
  rw [h0, zero_add]
  refine (add_le_add (hw _ _) (hw _ _)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- **Concentration of `log F`** about a constant `E`, with a constant which does not depend on `η`, `n`, `m`, `λ` and the targets. -/
theorem exists_markF_concentration (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (η : ℝ) (a : ℕ) (M : MarkData d), 0 ≤ M.lam → M.m ≤ M.n →
      ∃ E : ℝ, ∀ t : ℝ, 0 ≤ t → P.real {ω | t < |Real.log (S.markF ξ η a M (S.levels ω)).toReal - E|} ≤
        2 * Real.exp (-t ^ 2 / (2 * (C * (√M.n + M.lam)) ^ 2)) := by
  obtain ⟨C, hC, hsh⟩ := exists_markF_shift K hξ
  refine ⟨C, hC, fun {Ω _ P} S η a M hl hmn => ?_⟩
  set Φ : (ℕ → C(Space d, ℝ)) → ℝ := fun f => Real.log (S.markF ξ η a M fun j => f j).toReal with hΦ
  have hCn := S.envC_pos hξ η M.n
  have hrat : ∀ f : ℕ → C(Space d, ℝ), S.markF ξ η a M (fun j => f j) = ⨅ G ∈ ratSegGraphs d, S.markJ ξ η a M (fun j => f j) G := fun f =>
    markF_eq_rat S hξ η a M hl fun j => (f j).continuous
  have hm : Measurable Φ := by
    refine Real.measurable_log.comp (ENNReal.measurable_toReal.comp ?_)
    simp only [hrat]
    exact Measurable.biInf _ countable_ratSegGraphs fun G hG => (continuous_markJ S hξ η a M hl hmn (ratSegGraphs_subset hG)).measurable
  have hlo : ∀ f : ℕ → C(Space d, ℝ), 2 * S.envC ξ η M.n ≤ (S.markF ξ η a M fun j => f j).toReal := fun f =>
    (ENNReal.ofReal_le_iff_le_toReal (markF_lt_top S ξ η a M _).ne).1 (le_markF S hξ η a M hl _)
  have hhi : ∀ f : ℕ → C(Space d, ℝ), (S.markF ξ η a M fun j => f j).toReal ≤ 2 * S.envC ξ η M.n * Real.exp (M.lam * S.kHat ξ η M) := fun f =>
    ENNReal.toReal_le_of_le_ofReal (by positivity) (markF_le_const S hξ η a M hl _)
  have hB : ∀ f, |Φ f| ≤ |Real.log (2 * S.envC ξ η M.n)| + |Real.log (2 * S.envC ξ η M.n * Real.exp (M.lam * S.kHat ξ η M))| := fun f => by
    have h1 := Real.log_le_log (by positivity) (hlo f)
    have h2 := Real.log_le_log (lt_of_lt_of_le (by positivity) (hlo f)) (hhi f)
    have h3 := neg_abs_le (Real.log (2 * S.envC ξ η M.n))
    have h4 := le_abs_self (Real.log (2 * S.envC ξ η M.n * Real.exp (M.lam * S.kHat ξ η M)))
    have h5 := abs_nonneg (Real.log (2 * S.envC ξ η M.n))
    have h6 := abs_nonneg (Real.log (2 * S.envC ξ η M.n * Real.exp (M.lam * S.kHat ξ η M)))
    exact abs_le.2 ⟨by simp only [hΦ]; linarith, by simp only [hΦ]; linarith⟩
  obtain ⟨E, hE⟩ := levels_concentration S hm hB (L := C * (√M.n + M.lam)) (by positivity) fun f f' u h => by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (markF_lt_top S ξ η a M _).ne) (hsh S η a M hl (fun j => f j) (fun j => f' j) u h)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
    have h2 := Real.log_le_log (lt_of_lt_of_le (by positivity) (hlo f)) h1
    rw [Real.log_mul (Real.exp_pos _).ne' (lt_of_lt_of_le (by positivity) (hlo f')).ne', Real.log_exp] at h2
    simp only [hΦ]; linarith
  refine ⟨E, fun t ht => ?_⟩
  have h1 : ∀ ω, (fun j : ℕ => (S.bandC 0 j ω : Space d → ℝ)) = S.levels ω := fun ω => by
    funext j x; exact S.bandC_apply (Nat.cast_nonneg j) ω x
  simpa only [hΦ, h1] using hE t ht

end NonposCharge.Proofs.S07Gap
