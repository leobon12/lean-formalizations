import NonposCharge.Defs.S02

/-!
# Checks of the definitions for Section 2

Small proved statements which show that the notions of `Defs/S02.lean` are neither empty nor trivial. Nothing here is a result of the text.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd StepIn SAdj)
open HigherDimLFPP (e₁)
open scoped NNReal ENNReal RealInnerProductSpace Pointwise

namespace NonposCharge

variable {d : ℕ}

/-- Every kernel has an admissible `R_K`, and `R_K ≥ 1`. -/
theorem exists_isKernelRadius (K : NoiseKernel d) : ∃ R, IsKernelRadius K R := by
  obtain ⟨r, hr⟩ := K.2.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Space d)
  refine ⟨max 1 r, le_max_left _ _, fun v hv => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  have := mem_closedBall_zero_iff.1 (hr h)
  exact absurd (this.trans (le_max_right 1 r)) (not_le.2 hv)

theorem not_isKernelRadius_half (K : NoiseKernel d) : ¬ IsKernelRadius K (1 / 2) := fun h => by
  have := h.1; norm_num at this

/-- A noise box over a point, for a nonempty scale interval, is not empty; it is empty for an empty scale interval. -/
theorem noiseBox_nonempty (x : Space d) {ρ a b : ℝ} (hρ : 0 ≤ ρ) (hab : a < b) : (noiseBox {x} ρ a b).Nonempty :=
  ⟨(b, x + 0), ⟨⟨hab, le_rfl⟩, add_mem_add (mem_singleton x) (Metric.mem_closedBall_self hρ)⟩⟩

theorem noiseBox_self (U : Set (Space d)) (ρ a : ℝ) : noiseBox U ρ a a = ∅ := by simp [noiseBox]

/-- `φ ∘ O⁻¹` for the identity and for `O⁻¹`. -/
theorem testOrth_symm (O : Space d ≃ₗᵢ[ℝ] Space d) (φ : Test d) : testOrth O (testOrth O.symm φ) = φ := by
  ext x; simp

/-- For `k = 1` the event of Lemma 2.8 is the event `largeBadComponent` of the library, for which Theorem 2.7 is proved there. -/
theorem largeBadKComponent_one {Ω : Type*} (B : Zd d → Set Ω) (A : Finset (Zd d)) (L : ℝ) :
    largeBadKComponent 1 B A L = largeBadComponent B A L := by
  have hstep : ∀ ω, StepIn {w | ω ∈ B w} (KAdj 1) = StepIn {w | ω ∈ B w} (SAdj (d := d)) := fun ω => by
    funext x y; simp only [StepIn, kAdj_one]
  have hlist : ∀ (ω : Ω) (z u : Zd d), ω ∈ B z → (Relation.ReflTransGen (StepIn {w | ω ∈ B w} SAdj) z u ↔
      ∃ γ : List (Zd d), (z :: γ).IsChain SAdj ∧ (∀ w ∈ z :: γ, ω ∈ B w) ∧ u ∈ z :: γ) := fun ω z u hz => by
    constructor
    · intro h
      induction h with
      | refl => exact ⟨[], List.isChain_singleton z, by simpa using hz, by simp⟩
      | tail _ hbc _ =>
        rename_i b c hzb _
        obtain ⟨γ, hγ, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen (hzb.tail hbc)
        refine ⟨γ, hγ.imp fun a b h => h.2.2, fun w hw => ?_, hlast ▸ List.getLast_mem _⟩
        exact List.IsChain.induction (fun w => ω ∈ B w) _ hγ (fun a b hab _ => hab.2.1) (fun _ => hz) w hw
    · rintro ⟨γ, hγ, hB, hu⟩
      have hs : (z :: γ).IsChain (StepIn {w | ω ∈ B w} SAdj) :=
        hγ.imp_of_mem_imp fun a b ha hb hab => ⟨hB a ha, hB b hb, hab⟩
      exact List.IsChain.induction (fun w => Relation.ReflTransGen (StepIn {w | ω ∈ B w} SAdj) z w) _ hs
        (fun a b hab ha => ha.tail hab) (fun _ => Relation.ReflTransGen.refl) u hu
  ext ω
  simp only [largeBadKComponent, largeBadComponent, mem_ofPred_eq, hstep]
  constructor
  · rintro ⟨z, hzA, hz, u, v, hu, hv, i, hi⟩
    obtain ⟨γ, h1, h2, h3⟩ := (hlist ω z u hz).1 hu
    obtain ⟨δ, h4, h5, h6⟩ := (hlist ω z v hz).1 hv
    exact ⟨z, hzA, γ, δ, h1, h4, h2, h5, u, h3, v, h6, i, hi⟩
  · rintro ⟨z, hzA, γ, δ, h1, h4, h2, h5, u, h3, v, h6, i, hi⟩
    have hz : ω ∈ B z := h2 z (by simp)
    exact ⟨z, hzA, hz, u, v, (hlist ω z u hz).2 ⟨γ, h1, h2, h3⟩, (hlist ω z v hz).2 ⟨δ, h4, h5, h6⟩, i, hi⟩

/-- Polygonal paths are piecewise `C¹`, and the segment is one. -/
theorem IsPolygonal.isPcwC1Path {P : ℝ → Space d} {x y : Space d} (h : IsPolygonal P x y) :
    HigherDimLFPP.IsPcwC1Path P x y := by
  obtain ⟨N, p, rfl, rfl, rfl⟩ := h
  exact HigherDimLFPP.isPcwC1Path_polygonPath p N

theorem isPolygonal_ratPoly (x y : Space d) (q : HigherDimLFPP.RatPolyIdx d) :
    IsPolygonal (HigherDimLFPP.ratPoly x y q) x y :=
  ⟨q.1 + 1, HigherDimLFPP.ratVert x y q, HigherDimLFPP.ratVert_zero x y q, HigherDimLFPP.ratVert_last x y q, rfl⟩

/-- The identity path `s ↦ s e₁` has the arm `[1,2]` across `{1 ≤ |x|_∞ ≤ 2}`, and `[0,2]` is not an arm. -/
theorem isArm_smul_e₁ (hd : 0 < d) : IsArm (fun s : ℝ => s • e₁ d) 0 1 2 1 2 ∧ ¬ IsArm (fun s : ℝ => s • e₁ d) 0 1 2 0 2 := by
  have h0 : ∀ (s : ℝ) (i : Fin d), (s • e₁ d) i - (0 : Space d) i = if (i : ℕ) = 0 then s else 0 := fun s i => by
    simp [e₁]
  have hmem : ∀ s : ℝ, 0 < s → s • e₁ d ∈ lsph (0 : Space d) s := fun s hs => by
    refine ⟨fun i => ?_, fun h => ?_⟩
    · rw [h0]; split_ifs
      · rw [abs_of_pos hs]
      · simpa using hs.le
    · have := h ⟨0, hd⟩
      rw [h0, ite_eq_left rfl, abs_of_pos hs] at this
      exact lt_irrefl _ this
  refine ⟨⟨one_lt_two, fun t ht => ⟨fun i => ?_, fun h => ?_⟩, Or.inl ⟨hmem 1 one_pos, hmem 2 two_pos⟩⟩, fun h => ?_⟩
  · exact ((hmem t (one_pos.trans_le ht.1)).1 i).trans ht.2
  · exact (hmem t (one_pos.trans_le ht.1)).2 fun i => (h i).trans_le ht.1
  · refine (h.2.1 0 ⟨le_rfl, zero_le_two⟩).2 fun i => ?_
    rw [h0]; simp

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `‖c‖_u = c` for constants. -/
theorem momNorm_const [IsProbabilityMeasure P] {u : ℝ} (hu : 0 < u) (c : ℝ≥0∞) : momNorm P u (fun _ => c) = c := by
  rw [momNorm, lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul, mul_one_div_cancel hu.ne', ENNReal.rpow_one]

/-- The linear functional `W ↦ W(w)` is Lipschitz with constant `‖w‖`, and not with a smaller nonnegative constant. -/
theorem lipschitzInNoise_apply [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (w : WhiteNoiseIndex d) :
    LipschitzInNoise P (fun v ω => W w ω + ⟪v, w⟫) ‖w‖ ∧
      ∀ Λ, 0 ≤ Λ → Λ < ‖w‖ → ¬ LipschitzInNoise P (fun v ω => W w ω + ⟪v, w⟫) Λ := by
  refine ⟨⟨univ, MeasurableSet.univ, by simp, fun ω _ v v' => ?_⟩, fun Λ h00 hΛ h => ?_⟩
  · rw [add_sub_add_left_eq_sub, ← inner_sub_left, mul_comm]
    exact abs_real_inner_le_norm _ _
  · obtain ⟨Ω₀, -, h0, h1⟩ := h
    have hne : Ω₀.Nonempty := by
      rw [nonempty_iff_ne_empty]; rintro rfl; simp at h0
    obtain ⟨ω, hω⟩ := hne
    have h2 := h1 ω hω w 0
    simp only [inner_zero_left, add_zero, add_sub_cancel_left, sub_zero, real_inner_self_eq_norm_sq,
      abs_of_nonneg (sq_nonneg ‖w‖)] at h2
    nlinarith

end Probability

namespace Setup

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `H^0_{s,t} = H_{s,t}`; shifting by `v = k_{s,t,x}` changes the value at `x` by `(t-s) log 2`. -/
theorem shifted_zero (S : Setup K P) (s t : ℝ) (x : Space d) (ω : Ω) : S.shifted 0 s t x ω = S.H s t x ω := by
  rw [shifted, inner_zero_left, add_zero]

/-- `C_{s,t}(x,x) = (t-s) log 2`. -/
theorem bandCov_self (S : Setup K P) {s t : ℝ} (hst : s ≤ t) (x : Space d) :
    S.bandCov s t x x = (t - s) * Real.log 2 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [S.bandCov_eq_inner hst, real_inner_self_eq_norm_sq, HigherDimLFPP.norm_bandVec_sq K.2 (Real.rpow_pos_of_pos h2 _)
    (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hst)), ← Real.rpow_sub h2, Real.log_rpow h2]
  ring

theorem shifted_bandKer (S : Setup K P) {s t : ℝ} (hst : s ≤ t) (x : Space d) (ω : Ω) :
    S.shifted (bandKer K s t x) s t x ω = S.H s t x ω + (t - s) * Real.log 2 := by
  rw [shifted, ← S.bandCov_eq_inner hst, S.bandCov_self hst]

/-- `c_{z,j}(0) = 0`. -/
theorem coarseAt_zero (S : Setup K P) (z : Space d) (j : ℕ) (ω : Ω) : S.coarseAt z j 0 ω = 0 := by
  rw [coarseAt, smul_zero, add_zero, sub_self]

end Setup
end NonposCharge
