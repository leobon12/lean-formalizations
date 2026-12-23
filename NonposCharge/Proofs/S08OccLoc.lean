import NonposCharge.Proofs.S08OccBad
import NonposCharge.Proofs.S08OccExt
import NonposCharge.Proofs.S09DenInd

/-!
# Proposition 8.2 (`prop:occupation`), part 10: locality of the bad event
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal Pointwise

namespace NonposCharge.Proofs.Occ

variable {d : ℕ}

theorem mem_labelRegion_iff {b₀ : ℕ} {z : Space d} {j : ℕ} {p : ℝ × Space d} : p ∈ labelRegion b₀ z j ↔
    (0 < p.1 ∧ p.1 ≤ (2 : ℝ) ^ (-(j : ℝ) - b₀)) ∧ supD z p.2 < 17 * (2 : ℝ) ^ (-(j : ℝ)) ∧ (2 : ℝ) ^ (-(5 : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)) < supD z p.2 := by
  have h2 : ∀ x : ℝ, 0 < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  rw [labelRegion, mem_prod, mem_Ioc, Set.mem_sdiff, ← supD_lt_iff (by have := h2 (-(j : ℝ)); positivity), ← supD_le_iff (mul_pos (h2 _) (h2 _)).le, not_le]

/-- The regions at distances `≥ 12` of the scales are disjoint. -/
theorem disjoint_labels (b₀ : ℕ) (z : Space d) {j j' : ℕ} (h : j + 12 ≤ j') : Disjoint (labelRegion b₀ z j) (labelRegion b₀ z j') := by
  refine Set.disjoint_left.2 fun p hp hp' => ?_
  have h1 := (mem_labelRegion_iff.1 hp).2.2
  have h2 := (mem_labelRegion_iff.1 hp').2.1
  have h3 : (2 : ℝ) ^ (-(j' : ℝ)) ≤ (2 : ℝ) ^ (-(12 : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)) := by
    rw [← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : (j : ℝ) + 12 ≤ j' := by exact_mod_cast h
    linarith
  have h4 : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have e5 : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by rw [Real.rpow_neg two_pos.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have e12 : (2 : ℝ) ^ (-(12 : ℝ)) = 1 / 4096 := by rw [Real.rpow_neg two_pos.le, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  rw [e5] at h1
  rw [e12] at h3
  linarith

theorem supD_le_norm (z x : Space d) : supD z x ≤ ‖x - z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by simpa using abs_coord_le x z i

/-- The scaled noise box is in the region of the label. -/
theorem box_in_label (z : Space d) (j b₀ : ℕ) {W : ℝ} (hWb : W = (2 : ℝ) ^ (b₀ : ℝ)) {U : Set (Space d)} (hU : ∀ u ∈ U, 3 / 2 * W < supD 0 u ∧ supD 0 u < 7 / 2 * W)
    {q lo : ℝ} (hlo : 0 < lo) (hq : q ≤ W) (p : ℝ × Space d)
    (hp : ((2 : ℝ) ^ ((j + b₀ : ℕ) : ℝ) * p.1, (2 : ℝ) ^ ((j + b₀ : ℕ) : ℝ) • (p.2 - z)) ∈ noiseBox U q lo 1) : p ∈ labelRegion b₀ z j := by
  have h2 : ∀ x : ℝ, 0 < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  have hW : 0 < W := hWb ▸ h2 _
  set s := (2 : ℝ) ^ ((j + b₀ : ℕ) : ℝ) with hs
  have hs0 : 0 < s := h2 _
  have hsj : s * (2 : ℝ) ^ (-(j : ℝ)) = W := by rw [hs, hWb, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
  have hs1 : s * (2 : ℝ) ^ (-(j : ℝ) - b₀) = 1 := by
    rw [hs, ← Real.rpow_add two_pos, show ((j + b₀ : ℕ) : ℝ) + (-(j : ℝ) - b₀) = 0 by push_cast; ring, Real.rpow_zero]
  obtain ⟨⟨h3, h4⟩, u, hu, v, hv, huv⟩ := hp
  simp only at h3 h4 huv
  have h5 : s * supD z p.2 = supD 0 (s • (p.2 - z)) := by
    rw [supD_smul, abs_of_pos hs0]; congr 1; simp [supD]
  have h6 := abs_le.1 (show |supD 0 (s • (p.2 - z)) - supD 0 u| ≤ q by
    have h7 : |supD 0 (s • (p.2 - z)) - supD 0 u| ≤ supD u (s • (p.2 - z)) := by
      have := abs_norm_sub_norm_le (fun i => (s • (p.2 - z)) i - (0 : Space d) i) (fun i => u i - (0 : Space d) i)
      refine this.trans_eq ?_
      rw [supD]; congr 1; funext i; simp
    refine h7.trans ((supD_le_norm _ _).trans ?_)
    rw [← huv, add_sub_cancel_left]
    exact mem_closedBall_zero_iff.1 hv)
  have h7 := hU u hu
  rw [← h5] at h6
  refine mem_labelRegion_iff.2 ⟨⟨pos_of_mul_pos_right (hlo.trans h3) hs0.le, le_of_mul_le_mul_left (h4.trans_eq hs1.symm) hs0⟩,
    lt_of_mul_lt_mul_left (a := s) ?_ hs0.le, lt_of_mul_lt_mul_left (a := s) ?_ hs0.le⟩
  · rw [show s * (17 * (2 : ℝ) ^ (-(j : ℝ))) = 17 * (s * (2 : ℝ) ^ (-(j : ℝ))) by ring, hsj]; linarith [h6.2]
  · have e5 : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by rw [Real.rpow_neg two_pos.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [show s * ((2 : ℝ) ^ (-(5 : ℝ)) * (2 : ℝ) ^ (-(j : ℝ))) = 1 / 32 * (s * (2 : ℝ) ^ (-(j : ℝ))) by rw [e5]; ring, hsj]; linarith [h6.1]

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

theorem measurableSet_badA {Ω : Type*} {mY : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} {T S' : Setup K P} (X : MeshPoints S' ξ) {R : ℝ} (hR : IsKernelRadius K R) (z : Space d) {j b₀ : ℕ} {W : ℝ} (hWb : W = (2 : ℝ) ^ (b₀ : ℝ)) (hRW : R ≤ W)
    (hW' : S'.W = fun v => T.W (noiseSim ((j + b₀ : ℕ) : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) v)) (hY : ∀ k n, Measurable[mY] (X.unif k n))
    {D : DepthParam d} (hD : ∀ u ∈ D.geo.dom, 3 / 2 * W < supD 0 u ∧ supD 0 u < 7 / 2 * W) {C' : ℝ} (hC' : C' ≤ W) {M Λ : ℕ} {s₀ : ℝ}
    (hdep : MeasurableSet[noiseBlockSigma P S'.W (noiseBox D.geo.dom C' ((2 : ℝ) ^ (-((M : ℝ≥0) : ℝ))) 1) ⊔
              ⨆ (k : ℕ) (n : Zd d) (_ : vtx k n ∈ D.geo.dom + Metric.closedBall 0 C'), MeasurableSpace.comap (X.unif k n) inferInstance]
              {ω | X.depth D (M : ℝ≥0) ω ≤ Λ}) :
    MeasurableSet[noiseBlockSigma P T.W (labelRegion b₀ z j) ⊔ mY] (badA X D W M Λ s₀) := by
  have h2 : ∀ x : ℝ, 0 < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  have hle : ∀ {U : Set (Space d)} {q lo : ℝ}, (∀ u ∈ U, 3 / 2 * W < supD 0 u ∧ supD 0 u < 7 / 2 * W) → 0 < lo → q ≤ W →
      noiseBlockSigma P S'.W (noiseBox U q lo 1) ≤ noiseBlockSigma P T.W (labelRegion b₀ z j) := fun hU hlo hq => by
    rw [hW']
    exact noise_sim_le T.W _ z fun p hp => box_in_label z j b₀ hWb hU hlo hq p hp
  refine MeasurableSet.union (MeasurableSet.compl ?_) (MeasurableSet.compl ?_)
  · refine (sup_le_sup (hle hD (h2 _) hC') ?_ : _ ≤ noiseBlockSigma P T.W (labelRegion b₀ z j) ⊔ mY) _ hdep
    exact iSup_le fun k => iSup_le fun n => iSup_le fun _ => Measurable.comap_le (hY k n)
  · have e : {ω | ∀ l : ℕ, l ≤ Λ → ∀ v : Space d, 3 / 2 * W < supD 0 v → supD 0 v < 7 / 2 * W → |S'.H 0 l v ω| ≤ s₀} =
        ⋂ l : ℕ, {ω | ∀ v ∈ {v : Space d | l ≤ Λ ∧ 3 / 2 * W < supD 0 v ∧ supD 0 v < 7 / 2 * W}, |S'.H 0 l v ω| ≤ s₀} := by
      ext ω
      simp only [mem_iInter, mem_ofPred_eq]
      exact ⟨fun h l v hv => h l hv.1 v hv.2.1 hv.2.2, fun h l hl v h1 h2 => h l v ⟨hl, h1, h2⟩⟩
    rw [e]
    refine MeasurableSet.iInter fun l => S05Mta.measurableSet_forall_le _ _ _ (fun ω => (S'.continuous_H l.cast_nonneg ω).abs) fun v hv => ?_
    have h3 := S04Edg.measurable_H_loc S' hR (k := 0) (s := 0) (t := l) (z := v) (x := v) (ρ := 0) (q := R) le_rfl l.cast_nonneg (by simp) (by simp)
    rw [neg_zero, Real.rpow_zero] at h3
    have h4 : Measurable[noiseBlockSigma P T.W (labelRegion b₀ z j) ⊔ mY] (S'.H 0 l v) :=
      h3.mono ((hle (fun u hu => by rw [mem_singleton_iff.1 hu]; exact hv.2) (h2 _) hRW).trans le_sup_left) le_rfl
    exact _root_.continuous_abs.measurable.comp h4

theorem measurableSet_badB {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (T : Setup K P) (z : Space d) (j b b₀ : ℕ) (Λ₁ : ℝ) :
    MeasurableSet[⨆ (l : ℝ) (_ : 0 ≤ l) (x ∈ (annA : Set (Space d))), MeasurableSpace.comap
          (T.H ((j - b : ℕ) : ℝ) ((j : ℕ) + l) (z + (2 : ℝ) ^ (-((j : ℕ) : ℝ)) • x)) inferInstance] (badB T z j b b₀ Λ₁) := by
  have hle : ((j - b : ℕ) : ℝ) ≤ (j : ℕ) + (b₀ : ℝ) := by
    have h1 : ((j - b : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j b
    have : (0 : ℝ) ≤ b₀ := b₀.cast_nonneg
    linarith
  refine MeasurableSet.compl ?_
  have e : {ω | ∀ x : Space d, 1 ≤ supD 0 x → supD 0 x ≤ 4 → |T.H ((j - b : ℕ) : ℝ) ((j : ℕ) + (b₀ : ℝ)) (z + (2 : ℝ) ^ (-(j : ℝ)) • x) ω| ≤ Λ₁} =
      {ω | ∀ x ∈ {x : Space d | 1 ≤ supD 0 x ∧ supD 0 x ≤ 4}, |T.H ((j - b : ℕ) : ℝ) ((j : ℕ) + (b₀ : ℝ)) (z + (2 : ℝ) ^ (-(j : ℝ)) • x) ω| ≤ Λ₁} := by
    ext ω; exact ⟨fun h x hx => h x hx.1 hx.2, fun h x h1 h2 => h x ⟨h1, h2⟩⟩
  rw [e]
  refine S05Mta.measurableSet_forall_le _ _ _ (fun ω => ((T.continuous_H hle ω).comp (by fun_prop : Continuous fun x : Space d => z + (2 : ℝ) ^ (-(j : ℝ)) • x)).abs) fun x hx => ?_
  have hxA : x ∈ (annA : Set (Space d)) := ⟨(supD_le_iff (by norm_num)).1 (by linarith [hx.2]), fun h => by
    have := (supD_lt_iff (by norm_num)).2 h
    linarith [hx.1]⟩
  have h1 : Measurable[⨆ (l : ℝ) (_ : 0 ≤ l) (x ∈ (annA : Set (Space d))), MeasurableSpace.comap
      (T.H ((j - b : ℕ) : ℝ) ((j : ℕ) + l) (z + (2 : ℝ) ^ (-((j : ℕ) : ℝ)) • x)) inferInstance]
      (T.H ((j - b : ℕ) : ℝ) ((j : ℕ) + (b₀ : ℝ)) (z + (2 : ℝ) ^ (-(j : ℝ)) • x)) := by
    refine Measurable.mono (comap_measurable _) ?_ le_rfl
    exact le_iSup₂_of_le (b₀ : ℝ) b₀.cast_nonneg (le_iSup₂_of_le x hxA le_rfl)
  exact _root_.continuous_abs.measurable.comp h1

end NonposCharge.Proofs.Occ
