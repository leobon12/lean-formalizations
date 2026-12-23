import NonposCharge.Defs.S15
import NonposCharge.Proofs.S14Ax

/-!
# Lemma 15.11 (`lem:cross`): positive and finite

`crossT_le_of_length` is the display `eq:crossball` for any length metric whose paths are Euclidean continuous: `D(C_a,S_b) ≤ D(x,y)` for `x ∈ C_a`, `y ∉ C_b`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem mem_cbox_zero_iff {x : Space d} {r : ℝ} (hr : 0 ≤ r) : x ∈ cbox (0 : Space d) r ↔ ‖WithLp.ofLp x‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  exact forall_congr' fun i => by simp

theorem mem_lsph_zero_iff {x : Space d} {r : ℝ} (hr : 0 < r) : x ∈ lsph (0 : Space d) r ↔ ‖WithLp.ofLp x‖ = r := by
  have h1 : x ∈ obox (0 : Space d) r ↔ ‖WithLp.ofLp x‖ < r := by
    rw [pi_norm_lt_iff hr]
    exact forall_congr' fun i => by simp
  rw [mem_lsph, mem_cbox_zero_iff hr.le, h1, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-- `eq:crossball`: a path from `C_a` to the complement of `C_b` meets `S_b`. -/
theorem crossT_le_of_length {D : ExtMetric (Space d)} (hD : D.IsLength) (hc : Continuous D.val) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {x y : Space d} (hx : x ∈ cbox (0 : Space d) a) (hy : y ∉ cbox (0 : Space d) b) : crossT D a b ≤ D (x, y) := by
  have hb := ha.trans hab
  rw [← hD x y, internalEDist]
  refine le_iInf fun γ => ?_
  set Q : ℝ → Space d := D.val ∘ γ.1.extend with hQd
  have hQ : Continuous Q := hc.comp γ.1.continuous_extend
  have hQ0 : Q 0 = x := by simp [hQd]
  have hQ1 : Q 1 = y := by simp [hQd]
  have hn : Continuous fun t => ‖WithLp.ofLp (Q t)‖ := ((PiLp.continuous_ofLp 2 _).comp hQ).norm
  have h0 : ‖WithLp.ofLp (Q 0)‖ ≤ b := by rw [hQ0]; exact ((mem_cbox_zero_iff ha.le).1 hx).trans hab.le
  have h1 : b ≤ ‖WithLp.ofLp (Q 1)‖ := by rw [hQ1]; exact (not_le.1 fun h => hy ((mem_cbox_zero_iff hb.le).2 h)).le
  obtain ⟨t, ht, hts⟩ := intermediate_value_Icc zero_le_one hn.continuousOn ⟨h0, h1⟩
  calc crossT D a b ≤ D (x, Q t) := iInf₂_le_of_le x hx (iInf₂_le (Q t) ((mem_lsph_zero_iff hb).2 hts))
    _ = edist (γ.1.extend 0) (γ.1.extend t) := congrArg (fun w => D (w, Q t)) hQ0.symm
    _ ≤ curveLength γ.1.extend 0 t := edist_le_curveLength _ ht.1
    _ ≤ curveLength γ.1.extend 0 1 := curveLength_mono _ le_rfl ht.2

/-- The distance of disjoint compact sets is positive. -/
theorem setDist_pos_of_disjoint (D : LSCMetric (Space d)) {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) :
    0 < setDist D A B := by
  rcases A.eq_empty_or_nonempty with rfl | hA'
  · simp [setDist]
  rcases B.eq_empty_or_nonempty with rfl | hB'
  · simp [setDist]
  obtain ⟨x, hx, y, hy, h⟩ := exists_setDist_eq D.lowerSemicontinuous hA hB hA' hB'
  rw [h, pos_iff_ne_zero]
  intro h0
  obtain rfl : x = y := (D.toExtMetric.eq_zero_iff x y).1 h0
  exact disjoint_left.1 hAB hx hy

/-- (A5s) in the whole space, for the pinned field on any probability space: two disjoint balls contain points at finite distance. -/
theorem ae_exists_finite [NeZero d] {K : NoiseKernel d} (hd : 3 ≤ d) {ξ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongExpMetric ξ q D)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) {z₁ z₂ : Space d} {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (hdis : Disjoint (Metric.closedBall z₁ r₁) (Metric.closedBall z₂ r₂)) :
    ∀ᵐ ω ∂P, ∃ x ∈ Metric.closedBall z₁ r₁, ∃ y ∈ Metric.closedBall z₂ r₂, D (S.hp pin ω) (x, y) < ∞ := by
  have := S.isProbabilityMeasure
  refine IsLGFPlusCont.of_type hd K (fun η => ∃ x ∈ Metric.closedBall z₁ r₁, ∃ y ∈ Metric.closedBall z₂ r₂, D η (x, y) < ∞) ?_ P (S.hp pin)
    (S.isLGFPlusCont_hp pin)
  intro Ω _ P _ η hη
  filter_upwards [hD.ball_finite P η hη ⊤ isConnected_univ z₁ z₂ r₁ r₂ h₁ h₂ (subset_univ _) (subset_univ _) hdis] with ω hω
  simp only [iInf_lt_iff] at hω
  obtain ⟨x, hx, y, hy, h⟩ := hω
  exact ⟨x, hx, y, hy, (edist_le_internalEDist _ ((D (η ω)).toExtMetric.pt x) ((D (η ω)).toExtMetric.pt y)).trans_lt h⟩

/-- **Lemma 15.11** (`lem:cross`). -/
theorem crossing_pos_finite [NeZero d] {K : NoiseKernel d} (hd : 3 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongExpMetric ξ q D)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) :
    (∀ a b : ℝ, 0 < a → a < b → ∀ᵐ ω ∂P, 0 < crossT (D (S.hp pin ω)) a b ∧ crossT (D (S.hp pin ω)) a b < ∞) ∧
    ∀ A B : Set (Space d), IsSolid A → IsSolid B → Disjoint A B → ∀ᵐ ω ∂P, 0 < setDist (D (S.hp pin ω)) A B ∧ setDist (D (S.hp pin ω)) A B < ∞ := by
  have := S.isProbabilityMeasure
  constructor
  · intro a b ha hab
    have hb := ha.trans hab
    let i₀ : Fin d := ⟨0, by omega⟩
    let z : Space d := EuclideanSpace.single i₀ (b + 2)
    have hB1 : Metric.closedBall (0 : Space d) a ⊆ cbox 0 a := fun x hx i => by
      have h := PiLp.norm_apply_le x i
      rw [mem_closedBall_zero_iff] at hx
      simpa using h.trans hx
    have hB2 : ∀ y ∈ Metric.closedBall z 1, y ∉ cbox (0 : Space d) b := fun y hy h => by
      have h1 := (PiLp.norm_apply_le (y - z) i₀).trans (mem_closedBall_iff_norm.1 hy)
      have h2 := h i₀
      simp only [PiLp.sub_apply, PiLp.zero_apply, sub_zero, Real.norm_eq_abs, z, PiLp.single_apply, ite_true] at h1 h2
      linarith [(abs_le.1 h1).1, (abs_le.1 h2).2]
    have hdis : Disjoint (Metric.closedBall (0 : Space d) a) (Metric.closedBall z 1) := disjoint_left.2 fun x hx hx' =>
      hB2 x hx' fun i => (hB1 hx i).trans hab.le
    have hreg : ∀ᵐ ω ∂P, IsLocallyRegular (D (S.hp pin ω)).toExtMetric :=
      IsLGFPlusCont.of_type hd K (fun η => IsLocallyRegular (D η).toExtMetric)
        (fun P _ η hη => axioms_locallyRegular hd hξ hD P η hη) P (S.hp pin) (S.isLGFPlusCont_hp pin)
    filter_upwards [ae_exists_finite hd hD S pin ha one_pos hdis, hreg] with ω ⟨x, hx, y, hy, hxy⟩ hr
    refine ⟨setDist_pos_of_disjoint _ (isCompact_cbox 0 a) (isCompact_lsph 0 b) (disjoint_left.2 fun x hx hx' => ?_), ?_⟩
    · have h1 := (mem_cbox_zero_iff ha.le).1 hx
      rw [(mem_lsph_zero_iff hb).1 hx'] at h1
      linarith
    · exact (crossT_le_of_length hr.isLength hr.continuous_val ha hab (hB1 hx) (hB2 y hy)).trans_lt hxy
  · intro A B hA hB hAB
    obtain ⟨z₁, hz₁⟩ := hA.2
    obtain ⟨z₂, hz₂⟩ := hB.2
    obtain ⟨r₁, h₁, hs₁⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hz₁)
    obtain ⟨r₂, h₂, hs₂⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hz₂)
    filter_upwards [ae_exists_finite hd hD S pin h₁ h₂ (hAB.mono hs₁ hs₂)] with ω ⟨x, hx, y, hy, hxy⟩
    exact ⟨setDist_pos_of_disjoint _ hA.1 hB.1 hAB, (iInf₂_le_of_le x (hs₁ hx) (iInf₂_le y (hs₂ hy))).trans_lt hxy⟩

end NonposCharge.Proofs
