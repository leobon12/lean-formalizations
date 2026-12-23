import NonposCharge.Proofs.S07LipLen
import NonposCharge.Proofs.S07LipMark
import NonposCharge.Defs.S07
import PositiveQMetric.S06.GraphPath

/-!
# Lemma 7.8 (`lem:nogap`), part 1: the graph of a cheap path

The image of a polygonal path in `C_2` is a graph in `𝔊`, and its length is at most the length of the path. So a cheap marked path gives an upper bound for `F`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP (segPath polygonPath concatPath)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S07Gap

variable {d : ℕ}

theorem image_concatPath {γ γ' : ℝ → Space d} (h : γ 1 = γ' 0) :
    concatPath γ γ' '' Icc 0 1 = γ '' Icc 0 1 ∪ γ' '' Icc 0 1 := by
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    by_cases h2 : u ≤ 1 / 2
    · exact Or.inl ⟨2 * u, ⟨by linarith [hu.1], by linarith⟩, by simp only [concatPath, ite_eq_left h2]⟩
    · exact Or.inr ⟨2 * u - 1, ⟨by linarith [not_le.1 h2], by linarith [hu.2]⟩, by simp only [concatPath, ite_eq_right h2]⟩
  · rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · refine ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      simp only [concatPath, ite_eq_left (show u / 2 ≤ 1 / 2 by linarith [hu.2])]
      congr 1; ring
    · rcases hu.1.eq_or_lt with rfl | h0
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        simp only [concatPath, ite_eq_left le_rfl]
        rw [← h]; norm_num
      · refine ⟨(u + 1) / 2, ⟨by linarith, by linarith [hu.2]⟩, ?_⟩
        simp only [concatPath, ite_eq_right (show ¬ (u + 1) / 2 ≤ 1 / 2 by linarith)]
        congr 1; ring

theorem segPath_eq (p q : Space d) : segPath p q = AffineMap.lineMap p q := by
  funext t; rw [AffineMap.lineMap_apply_module', segPath, add_comm]

theorem image_segPath (p q : Space d) : segPath p q '' Icc 0 1 = segment ℝ p q := by
  rw [segPath_eq, segment_eq_image_lineMap]

theorem phiW_eq_one (a : ℕ) {x : Space d} (hx : x ∈ cbox (0 : Space d) 2) : phiW a x = 1 := by
  have h : ‖WithLp.ofLp x‖ ≤ 2 := (pi_norm_le_iff_of_nonneg zero_le_two).2 fun i => by
    have := hx i
    rwa [PiLp.zero_apply, sub_zero] at this
  exact max_eq_left (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))

/-- The length of a segment in `C_2` as a graph is its length as a path. -/
theorem graphLen_segPath_le (ξ : ℝ) (a : ℕ) (f : Space d → ℝ) {p q : Space d} (h : MapsTo (segPath p q) (Icc 0 1) (cbox 0 2)) :
    graphLen ξ a f (segPath p q '' Icc 0 1) ≤ weightedLength ξ f (segPath p q) := by
  rw [image_segPath, graphLen_segment]
  unfold PositiveQMetric.weightedLength HigherDimLQGMetric.lfppLen
  refine setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [(HigherDimLFPP.hasDerivAt_segPath p q t).deriv, ← segPath_eq, dens, phiW_eq_one a (h ht), one_mul, dist_comm, dist_eq_norm]

theorem polygon_graph (ξ : ℝ) (a : ℕ) {f : Space d → ℝ} (hf : Continuous f) (N : ℕ) : ∀ p : ℕ → Space d,
    MapsTo (polygonPath p N) (Icc 0 1) (cbox 0 2) →
      (∃ F : Finset (Space d × Space d), polygonPath p N '' Icc 0 1 = ⋃ e ∈ F, segment ℝ e.1 e.2) ∧
      graphLen ξ a f (polygonPath p N '' Icc 0 1) ≤ weightedLength ξ f (polygonPath p N) := by
  classical
  induction N with
  | zero =>
    intro p h
    exact ⟨⟨{(p 0, p 0)}, by simp [polygonPath, image_segPath]⟩, graphLen_segPath_le ξ a f h⟩
  | succ N ih =>
    intro p h
    have hs := HigherDimLFPP.isPcwC1Path_segPath (p 0) (p 1)
    have hr := HigherDimLFPP.isPcwC1Path_polygonPath (fun i => p (i + 1)) N
    have himg : polygonPath p (N + 1) '' Icc 0 1 = segPath (p 0) (p 1) '' Icc 0 1 ∪ polygonPath (fun i => p (i + 1)) N '' Icc 0 1 :=
      image_concatPath (by rw [hs.target, hr.source])
    have h12 := mapsTo_iff_image_subset.1 h
    rw [himg, union_subset_iff] at h12
    obtain ⟨⟨F, hF⟩, hlen⟩ := ih _ (mapsTo_iff_image_subset.2 h12.2)
    refine ⟨⟨insert (p 0, p 1) F, ?_⟩, ?_⟩
    · rw [himg, hF, image_segPath, Finset.set_biUnion_insert]
    · rw [himg]
      refine (lintegral_union_le _ _ _).trans ?_
      rw [polygonPath, lfppLen_concatPath ξ hf hs hr]
      exact add_le_add (graphLen_segPath_le ξ a f (mapsTo_iff_image_subset.2 h12.1)) hlen

theorem cbox_two_subset : cbox (0 : Space d) 2 ⊆ obox 0 8 := fun x hx i => (hx i).trans_lt (by norm_num)

/-- The image of a polygonal path in `C_2`. -/
theorem image_mem_segGraphs (ξ : ℝ) (a : ℕ) {f : Space d → ℝ} (hf : Continuous f) {Q : ℝ → Space d} {x y : Space d} (hQ : IsPolygonal Q x y)
    (h2 : MapsTo Q (Icc 0 1) (cbox 0 2)) : Q '' Icc 0 1 ∈ segGraphs d ∧ graphLen ξ a f (Q '' Icc 0 1) ≤ weightedLength ξ f Q := by
  obtain ⟨N, p, -, -, rfl⟩ := hQ
  obtain ⟨hF, hlen⟩ := polygon_graph ξ a hf N p h2
  exact ⟨⟨(isConnected_Icc zero_le_one).image _ (HigherDimLFPP.isPcwC1Path_polygonPath p N).continuousOn, h2.image_subset.trans cbox_two_subset, hF⟩, hlen⟩

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- An outcome in the event of Proposition 7.6 has `F ≤ 5 𝒞_n e^{λεm}`, if `a_n ≤ 𝒞_n`. -/
theorem markF_le_of_cheap (S : Setup K P) {ξ η : ℝ} (hξ : 0 < ξ) (a : ℕ) (M : MarkData d) (hM : 0 ≤ M.lam) {ε : ℝ} (hε : 0 ≤ ε)
    (ha : S.a ξ M.n ≤ S.envC ξ η M.n) {ω : Ω} {Q : ℝ → Space d} {x y : Space d} (hQ : IsPolygonal Q x y) (h2 : MapsTo Q (Icc 0 1) (cbox 0 2))
    (hlen : weightedLength ξ (S.sharp M.n ω) Q ≤ ENNReal.ofReal (3 * S.a ξ M.n))
    (hU : ∀ w : Target d M.m, w = M.w₀ ∨ w = M.w₁ → ∀ u ∈ cbox (0 : Space d) ((2 : ℝ) ^ (-(M.m : ℝ)) / 16),
      w.mark (alphaPar K ξ) (M.m + S.sN ξ η M.n + 10) (shiftLevels u (S.levels ω)) M.n ((fun x => x - u) '' (Q '' Icc 0 1)) ≤ ε * M.m) :
    S.markF ξ η a M (S.levels ω) ≤ ENNReal.ofReal (5 * S.envC ξ η M.n * Real.exp (M.lam * ε * M.m)) := by
  obtain ⟨hG, hl⟩ := image_mem_segGraphs ξ a (S.sharp M.n ω).continuous hQ h2
  have hC := S.envC_pos hξ η M.n
  have he : 1 ≤ Real.exp (M.lam * ε * M.m) := Real.one_le_exp (by positivity)
  have hw : ∀ w : Target d M.m, w = M.w₀ ∨ w = M.w₁ →
      ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * w.mark (alphaPar K ξ) (S.kHat ξ η M) (S.levels ω) M.n (Q '' Icc 0 1))) ≤
        ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * ε * M.m)) := fun w hw => by
    have h1 := hU w hw 0 (fun i => by simp; positivity)
    have h3 : shiftLevels 0 (S.levels ω) = S.levels ω := by funext j z; simp [shiftLevels]
    simp only [sub_zero, image_id', h3] at h1
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hM
  refine (iInf₂_le _ hG).trans ((add_le_add (add_le_add (hl.trans hlen) (hw _ (Or.inl rfl))) (hw _ (Or.inr rfl))).trans ?_)
  rw [← ENNReal.ofReal_add (by have := S.a_pos hξ M.n; positivity) (by positivity), ← ENNReal.ofReal_add (by have := S.a_pos hξ M.n; positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left he hC.le
  linarith

end NonposCharge.Proofs.S07Gap
