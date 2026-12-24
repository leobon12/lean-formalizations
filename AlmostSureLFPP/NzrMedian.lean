import AlmostSureLFPP.NzrShift
import AlmostSureLFPP.NzrMetric

/-!
# The medians of the limit, and `exists_normalizedBy`

For an LQG metric of the charge of page 1 and each allowed normalizer `N`:
* `ae_normalizer_lt_top`: `N(D_h) < ∞` almost surely. Shell: every charge, from the ball property (`ball_finite`). Square: the same property in a horizontal strip. Point pair: only for `q > 0`.
* `lowerMed_pos_metric`, `lowerMed_lt_top_metric`: `0 < Med N(D_h) < ∞`. `N(D_h)` itself is not shown to be measurable; it is at least `D_h(A,B)` for two disjoint compact sets, and this is.
* `exists_normalizedBy`: the theorem of `Proofs.lean`, from the two statements on the charge.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric NonposCharge AllChargeCovariance LQGMetric.MetricGeometry
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Nzr

variable {d : ℕ}

theorem intDist_anti (D : ExtMetric (Space d)) {U V : Set (Space d)} (h : U ⊆ V) (x y : Space d) : AllChargeCovariance.intDist D V x y ≤ AllChargeCovariance.intDist D U x y := internalEDist_anti (image_mono h) _ _

/-! ### Lower bound -/

/-- Every normalizer is at least the distance of two disjoint compact sets. -/
theorem setDist_le_normalizer (hd : 0 < d) {q : ℝ} {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer q N) : ∃ A B : Set (Space d), IsCompact A ∧ IsCompact B ∧ Disjoint A B ∧
    ∀ D : ExtMetric (Space d), setDist D A B ≤ N (AllChargeCovariance.intDist D) := by
  cases hN with
  | @shell _ a ha _ => exact ⟨cbox 0 a, lsph 0 (2 * a), isCompact_cbox 0 a, isCompact_lsph 0 _, disjoint_cbox_lsph (by linarith), fun D => iInf₂_mono fun x _ => iInf₂_mono fun y _ => AllChargeCovariance.Plane.le_intDist_self D univ x y⟩
  | @point _ hq =>
    refine ⟨{0}, {HigherDimLFPP.e₁ d}, isCompact_singleton, isCompact_singleton, disjoint_singleton.2 (HigherDimLFPP.e₁_ne_zero hd).symm, fun D => ?_⟩
    simp only [setDist, iInf_singleton]
    exact AllChargeCovariance.Plane.le_intDist_self D _ _ _
  | square =>
    refine ⟨ST.leftEdge, ST.rightEdge, ST.isCompact_leftEdge, ST.isCompact_rightEdge, Set.disjoint_left.2 fun z hz hz' => zero_ne_one (hz.1.symm.trans hz'.1), fun D => ?_⟩
    exact iInf₂_mono fun x _ => iInf₂_mono fun y _ => AllChargeCovariance.Plane.le_intDist_self D _ x y

/-! ### Finiteness -/

section AE
variable {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d)

/-- **The crossing of a shell is finite almost surely**, for every sign of the charge. -/
theorem ae_shell_lt_top (hd : 2 ≤ d) (hD : IsLQGMetric ψ q D) (hh : IsNormalizedLGF h P) {a : ℝ} (ha : 0 < a) : ∀ᵐ ω ∂P, shell a (AllChargeCovariance.intDist (D (h ω)).toExtMetric) < ∞ := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let z : Space d := EuclideanSpace.single i₀ (4 * a)
  have hz : dist (0 : Space d) z = 4 * a := by rw [dist_zero_left, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  have hdis : Disjoint (Metric.closedBall (0 : Space d) a) (Metric.closedBall z a) := Metric.closedBall_disjoint_closedBall (by rw [hz]; linarith)
  have hf : Continuous fun x : Space d => ‖WithLp.ofLp x‖ := (PiLp.continuous_ofLp 2 _).norm
  filter_upwards [ae_exists_balls P h hD hh (U := ⊤) (by simpa using (isConnected_univ (α := Space d))) ha ha (subset_univ _) (subset_univ _) hdis, ae_continuous_val P h hD hh] with ω ⟨x, hx, y, hy, hxy⟩ hc
  have h1 : ‖WithLp.ofLp x‖ ≤ a := by
    refine (pi_norm_le_iff_of_nonneg ha.le).2 fun i => (PiLp.norm_apply_le x i).trans ?_
    simpa using hx
  have h2 : 2 * a ≤ ‖WithLp.ofLp y‖ := by
    refine le_trans ?_ (norm_le_pi_norm (WithLp.ofLp y) i₀)
    have h3 : ‖(y - z) i₀‖ ≤ a := (PiLp.norm_apply_le (y - z) i₀).trans (by simpa [dist_eq_norm] using hy)
    have h4 : (y - z) i₀ = y i₀ - 4 * a := by simp [z]
    rw [h4, Real.norm_eq_abs, abs_le] at h3
    exact le_trans (by linarith [h3.1]) (le_abs_self _)
  obtain ⟨x', y', hx', hy', h5⟩ := exists_crossing hc hf (by linarith : a < 2 * a) h1 h2 hxy
  refine (iInf₂_le_of_le x' ((NonposCharge.Proofs.mem_cbox_zero_iff ha.le).2 hx'.le) (iInf₂_le y' ((NonposCharge.Proofs.mem_lsph_zero_iff (by positivity)).2 hy'))).trans_lt ?_
  exact (intDist_anti _ (subset_univ _) x' y').trans_lt h5

end AE

/-- The open strip `(-1,2) × (0,1)`. -/
def strip : Opens (Space 2) := ⟨{z | z 0 ∈ Ioo (-1 : ℝ) 2 ∧ z 1 ∈ Ioo (0 : ℝ) 1}, (isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))⟩

theorem isConnected_strip : IsConnected (strip : Set (Space 2)) := by
  have hc : Convex ℝ (strip : Set (Space 2)) := fun x hx y hy s t hs ht hst => by
    have h1 := convex_Ioo (-1 : ℝ) 2 hx.1 hy.1 hs ht hst
    have h2 := convex_Ioo (0 : ℝ) 1 hx.2 hy.2 hs ht hst
    exact ⟨by simpa using h1, by simpa using h2⟩
  refine hc.isConnected ⟨!₂[(0 : ℝ), 1 / 2], ?_, ?_⟩ <;> norm_num

/-- **The left-right crossing of the unit square is finite almost surely.** -/
theorem ae_square_lt_top {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2)
    (hD : IsLQGMetric ψ q D) (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, squareCrossing (AllChargeCovariance.intDist (D (h ω)).toExtMetric) < ∞ := by
  have hb : ∀ (s : ℝ) (x : Space 2), x ∈ Metric.closedBall (!₂[s, 1 / 2] : Space 2) (1 / 4) → |x 0 - s| ≤ 1 / 4 ∧ |x 1 - 1 / 2| ≤ 1 / 4 := fun s x hx => by
    have h1 : ∀ i, ‖(x - !₂[s, 1 / 2]) i‖ ≤ 1 / 4 := fun i => (PiLp.norm_apply_le _ i).trans (by simpa [dist_eq_norm] using hx)
    exact ⟨by simpa using h1 0, by simpa using h1 1⟩
  have hs : ∀ s : ℝ, s = -(1 / 2) ∨ s = 3 / 2 → Metric.closedBall (!₂[s, 1 / 2] : Space 2) (1 / 4) ⊆ strip := fun s hs x hx => by
    obtain ⟨h1, h2⟩ := hb s x hx
    rw [abs_le] at h1 h2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rcases hs with rfl | rfl <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hdis : Disjoint (Metric.closedBall (!₂[-(1 / 2 : ℝ), 1 / 2] : Space 2) (1 / 4)) (Metric.closedBall (!₂[(3 / 2 : ℝ), 1 / 2] : Space 2) (1 / 4)) := Set.disjoint_left.2 fun x hx hx' => by
    have h1 := (abs_le.1 (hb _ x hx).1).2
    have h2 := (abs_le.1 (hb _ x hx').1).1
    linarith
  filter_upwards [ae_exists_balls P h hD hh isConnected_strip (by norm_num) (by norm_num) (hs _ (.inl rfl)) (hs _ (.inr rfl)) hdis, ae_continuous_val P h hD hh] with ω ⟨x, hx, y, hy, hxy⟩ hc
  have h1 := (abs_le.1 (hb _ x hx).1).2
  have h2 := (abs_le.1 (hb _ y hy).1).1
  obtain ⟨x', y', hx', hy', h5⟩ := exists_crossing hc (f := fun z => z 0) (by fun_prop) (zero_lt_one' ℝ) (by linarith : x 0 ≤ 0) (by linarith : (1 : ℝ) ≤ y 0) hxy
  have hsub : (strip : Set (Space 2)) ∩ (fun z : Space 2 => z 0) ⁻¹' Icc 0 1 ⊆ {z | ∀ i, z i ∈ Icc (0 : ℝ) 1} := fun z hz i => by
    fin_cases i
    · exact hz.2
    · exact ⟨hz.1.2.1.le, hz.1.2.2.le⟩
  -- the end points are in the strip, since a path of finite length joins them there
  obtain ⟨γ, -⟩ := iInf_lt_iff.1 h5
  have hx2 : x' ∈ (strip : Set (Space 2)) := by obtain ⟨z, hz, he⟩ := γ.2 0; rw [γ.1.source] at he; exact (show z = x' from he) ▸ hz.1
  have hy2 : y' ∈ (strip : Set (Space 2)) := by obtain ⟨z, hz, he⟩ := γ.2 1; rw [γ.1.target] at he; exact (show z = y' from he) ▸ hz.1
  refine (iInf₂_le_of_le x' ⟨hx', hx2.2.1.le, hx2.2.2.le⟩ (iInf₂_le y' ⟨hy', hy2.2.1.le, hy2.2.2.le⟩)).trans_lt ?_
  exact (intDist_anti _ hsub x' y').trans_lt h5

theorem convex_obox (z : Space d) (r : ℝ) : Convex ℝ (obox z r) := fun x hx y hy s t hs ht hst i => by
  have h1 := convex_ball (z i) r (show x i ∈ Metric.ball (z i) r by simpa [Real.dist_eq] using hx i) (show y i ∈ Metric.ball (z i) r by simpa [Real.dist_eq] using hy i) hs ht hst
  simpa [Real.dist_eq] using h1

theorem zero_mem_obox : (0 : Space d) ∈ obox (0 : Space d) 2 := fun i => by norm_num
theorem e₁_mem_obox : HigherDimLFPP.e₁ d ∈ obox (0 : Space d) 2 := fun i => by
  simp only [HigherDimLFPP.e₁, PiLp.zero_apply, sub_zero]; split_ifs <;> norm_num

theorem isOpen_obox (z : Space d) (r : ℝ) : IsOpen (obox z r) := by
  have h : obox z r = ⋂ i, {x : Space d | |x i - z i| < r} := by ext x; simp [obox]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

/-! ### The medians -/

section Median
variable {ψ : ℝ} (h3 : ChargeEq d) (h2 : ChargePlane) (hd : 2 ≤ d) (hψ : 0 < ψ) (ϱ₀ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer (lfppCharge ψ ϱ₀ a₀) N)
  {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D)
include h3 h2 hd hψ ha₀ ha₀' hN hD

/-- **`N(D_h) < ∞` almost surely**, for each allowed normalizer. -/
theorem ae_normalizer_lt_top {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, N (AllChargeCovariance.intDist (D (h ω)).toExtMetric) < ∞ := by
  cases hN with
  | shell ha _ => exact ae_shell_lt_top P h hd hD hh ha
  | point hq =>
    exact ae_intDist_lt_top P h h3 h2 hψ ϱ₀ ha₀ ha₀' hq hD hh (U := ⟨obox 0 2, isOpen_obox 0 2⟩) ((convex_obox 0 2).isConnected ⟨0, zero_mem_obox⟩) zero_mem_obox e₁_mem_obox (HigherDimLFPP.e₁_ne_zero (by omega)).symm
  | square => exact ae_square_lt_top P h hD hh

/-- **`Med N(D_h) < ∞`.** -/
theorem lowerMed_lt_top_metric : lowerMed (normLGFLaw d) (fun g => N (AllChargeCovariance.intDist (D g).toExtMetric)) < ∞ := by
  obtain ⟨_, h1, -⟩ := HigherDimLQGMetric.normLGFLaw_spec d hd
  exact lowerMed_lt_top (ae_normalizer_lt_top h3 h2 hd hψ ϱ₀ ha₀ ha₀' hN hD (normLGFLaw d) id h1)

omit h3 h2 hψ ha₀ ha₀' in
/-- **`0 < Med N(D_h)`.** -/
theorem lowerMed_pos_metric : 0 < lowerMed (normLGFLaw d) (fun g => N (AllChargeCovariance.intDist (D g).toExtMetric)) := by
  obtain ⟨_, -, -⟩ := HigherDimLQGMetric.normLGFLaw_spec d hd
  obtain ⟨A, B, hA, hB, hAB, h⟩ := setDist_le_normalizer (by omega) hN
  refine lt_of_lt_of_le ?_ (ST.lowerMed_mono fun g => h (D g).toExtMetric)
  exact lowerMed_pos (measurable_setDist hD hA hB) (ae_of_all _ fun g => NonposCharge.Proofs.setDist_pos_of_disjoint (D g) hA hB hAB)

end Median

/-- **`exists_normalizedBy`**: for each normalizer `N` of the Corollary there is an LQG metric of charge `q` with `Med N(D_h) = 1`. -/
theorem exists_normalizedBy (h3 : ChargeEq d) (h2 : ChargePlane) (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ₀ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer (lfppCharge ψ ϱ₀ a₀) N) :
    ∃ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D ∧ IsNormalizedBy N D := by
  obtain ⟨D, hD⟩ : ∃ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D := by
    rcases hd.eq_or_lt with rfl | hd3
    · obtain ⟨D, hD, -⟩ := SupercriticalLQGUniqueness.exists_strongLQGMetric_lfppLimit ⟨ψ, hψ⟩ _ (h2 hψ ϱ₀ ha₀ ha₀').1
      exact ⟨_, .plane hψ hD⟩
    · obtain ⟨K⟩ := nonempty_noiseKernel (d := d) (by omega)
      rw [h3 hd3 hψ ϱ₀ ha₀ ha₀' K]
      obtain ⟨D, hD⟩ := AllChargeCovariance.ST.exists_isStrongMetric hd3 K hψ
      exact ⟨D, .higher hψ hd3 hD⟩
  obtain ⟨_, h1, -⟩ := HigherDimLQGMetric.normLGFLaw_spec d hd
  have hp := lowerMed_pos_metric hd ϱ₀ hN hD
  have ht := lowerMed_lt_top_metric h3 h2 hd hψ ϱ₀ ha₀ ha₀' hN hD
  set M := lowerMed (normLGFLaw d) (fun g => N (AllChargeCovariance.intDist (D g).toExtMetric)) with hM
  have hm : 0 < M.toReal := ENNReal.toReal_pos hp.ne' ht.ne
  obtain ⟨D', hD', H⟩ := exists_scaled hD (inv_pos.2 hm)
  refine ⟨D', hD', ?_⟩
  unfold IsNormalizedBy
  refine (lowerMed_normalizer_of_eq (P := normLGFLaw d) (g := id) hN (inv_pos.2 hm) (H (normLGFLaw d) id h1)).trans ?_
  change ENNReal.ofReal _ * M = 1
  rw [← ENNReal.ofReal_toReal ht.ne, ENNReal.toReal_ofReal hm.le, ← ENNReal.ofReal_mul (inv_pos.2 hm).le, inv_mul_cancel₀ hm.ne', ENNReal.ofReal_one]

end AlmostSureLFPP.Nzr
