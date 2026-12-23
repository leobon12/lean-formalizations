import NonposCharge.Proofs.S08OccSeg
import NonposCharge.Proofs.S11FinC
import NonposCharge.Defs.S05

/-!
# Proposition 8.2 (`prop:occupation`), part 5: the geometry of Step 1

`geoA W`: the core is `{2W ≤ |x|_∞ ≤ 3W}`, the domain is `{3W/2 < |x|_∞ < 7W/2}`, `ϱ = 1/16`; here `W ≥ 1` (it is `2^{b₀}` in the text).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Occ

variable {d : ℕ}

theorem isConnected_domA (hd : 2 ≤ d) {W : ℝ} (hW : 1 ≤ W) : IsConnected {x : Space d | 3 / 2 * W < supD 0 x ∧ supD 0 x < 7 / 2 * W} := by
  have hsub : ∀ a b, 3 / 2 * W < a → b < 7 / 2 * W → a ≤ b → shell d a b ⊆ {x : Space d | 3 / 2 * W < supD 0 x ∧ supD 0 x < 7 / 2 * W} := fun a b ha hb hab x hx => by
    rw [mem_shell_S11Fin (by linarith) (by linarith)] at hx
    exact ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  refine ⟨(isConnected_shell_S11Fin hd (by linarith : 0 < 2 * W) (by linarith : 2 * W ≤ 3 * W)).nonempty.mono (hsub _ _ (by linarith) (by linarith) (by linarith)), ?_⟩
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have h1 : 3 / 2 * W < min (supD 0 x) (supD 0 y) := lt_min hx.1 hy.1
  have h2 : max (supD 0 x) (supD 0 y) < 7 / 2 * W := max_lt hx.2 hy.2
  have h0 : 0 < min (supD 0 x) (supD 0 y) := by linarith
  have h3 : min (supD 0 x) (supD 0 y) ≤ max (supD 0 x) (supD 0 y) := min_le_max
  refine ⟨shell d _ _, hsub _ _ h1 h2 h3, ?_, ?_, (isConnected_shell_S11Fin hd h0 h3).isPreconnected⟩
  · exact (mem_shell_S11Fin h0 (h0.le.trans h3)).2 ⟨min_le_left _ _, le_max_left _ _⟩
  · exact (mem_shell_S11Fin h0 (h0.le.trans h3)).2 ⟨min_le_right _ _, le_max_right _ _⟩

theorem exists_slot {W : ℝ} (t : ℝ) (ht : |t| ≤ 3 * W) : ∃ k : Fin 6, |t - ((k : ℝ) - 5 / 2) * W| ≤ W / 2 ∧ (2 * W ≤ |t| → k = 0 ∨ k = 5) := by
  have h := abs_le.1 ht
  rcases le_or_gt t (-(2 * W)) with h1 | h1
  · exact ⟨0, abs_le.2 ⟨by simp; linarith, by simp; linarith⟩, fun _ => Or.inl rfl⟩
  rcases le_or_gt (2 * W) t with h2 | h2
  · exact ⟨5, abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩, fun _ => Or.inr rfl⟩
  have h3 : ¬ 2 * W ≤ |t| := not_le.2 (abs_lt.2 ⟨h1, h2⟩)
  rcases le_or_gt t (-W) with h4 | h4
  · exact ⟨1, abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩, fun h => absurd h h3⟩
  rcases le_or_gt t 0 with h5 | h5
  · exact ⟨2, abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩, fun h => absurd h h3⟩
  rcases le_or_gt t W with h6 | h6
  · exact ⟨3, abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩, fun h => absurd h h3⟩
  · exact ⟨4, abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩, fun h => absurd h h3⟩

theorem shell_eq_cubes {W : ℝ} (hW : 0 < W) : ∃ F : Finset (Space d × ℝ), (∀ c ∈ F, 0 < c.2) ∧ shell d (2 * W) (3 * W) = ⋃ c ∈ F, cbox c.1 c.2 := by
  classical
  set F : Finset (Space d × ℝ) := ((Finset.univ : Finset (Fin d → Fin 6)).filter fun k => ∃ i, k i = 0 ∨ k i = 5).image
    fun k => (WithLp.toLp 2 fun i => (((k i : Fin 6) : ℝ) - 5 / 2) * W, W / 2) with hF
  refine ⟨F, fun c hc => ?_, Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun c hc x hx => ?_)⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
    exact half_pos hW
  · have h1 : ∀ i, |x i| ≤ 3 * W := fun i => by simpa using hx.1 i
    have h2 : ∃ i, 2 * W ≤ |x i| := by
      by_contra hcon
      push Not at hcon
      exact hx.2 fun i => by simpa using hcon i
    choose k hk hk' using fun i => exists_slot (x i) (h1 i)
    obtain ⟨i, hi⟩ := h2
    exact mem_iUnion₂.2 ⟨_, Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hk' i hi⟩, rfl⟩, fun i => hk i⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨-, i, hi⟩ := Finset.mem_filter.1 hk
    have h1 : ∀ i, |x i - (((k i : Fin 6) : ℝ) - 5 / 2) * W| ≤ W / 2 := fun i => hx i
    refine ⟨fun j => ?_, fun hcon => ?_⟩
    · have h2 := abs_le.1 (h1 j)
      have h3 : (((k j : Fin 6) : ℕ) : ℝ) ≤ 5 := by exact_mod_cast Nat.lt_succ_iff.1 (k j).2
      have h4 : (0 : ℝ) ≤ (((k j : Fin 6) : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [PiLp.zero_apply, sub_zero, abs_le]
      constructor <;> nlinarith
    · have h2 := abs_le.1 (h1 i)
      have h3 := abs_lt.1 (hcon i)
      rw [PiLp.zero_apply, sub_zero] at h3
      rcases hi with hi | hi <;> rw [hi] at h2 <;> norm_num at h2 <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- The geometry of Step 1. -/
def geoA (hd : 2 ≤ d) {W : ℝ} (hW : 1 ≤ W) : Geometry d where
  core := shell d (2 * W) (3 * W)
  dom := {x | 3 / 2 * W < supD 0 x ∧ supD 0 x < 7 / 2 * W}
  rad := 1 / 16
  isOpen_dom := (isOpen_lt continuous_const (continuous_supD 0)).inter (isOpen_lt (continuous_supD 0) continuous_const)
  isBounded_dom := (HigherDimLFPP.Osc.isCompact_box (0 : Space d) (7 / 2 * W)).isBounded.subset fun x hx => (supD_le_iff (by linarith)).1 hx.2.le
  isConnected_dom := isConnected_domA hd hW
  core_eq := shell_eq_cubes (by linarith)
  isConnected_core := isConnected_shell_S11Fin hd (by linarith) (by linarith)
  core_subset := fun x hx => by
    rw [mem_shell_S11Fin (by linarith) (by linarith)] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rad_pos := by norm_num
  rad_lt_one := by norm_num
  dist_core := fun x hx y hy => by
    by_contra hcon
    push Not at hcon
    rw [mem_shell_S11Fin (by linarith) (by linarith)] at hx
    have h1 := abs_le.1 (supD_lip (by omega) 0 x y (1 / 8) fun i => by
      have := hcon i
      rw [abs_sub_comm] at this
      linarith)
    exact hy ⟨by linarith [h1.1, h1.2, hx.1], by linarith [h1.1, h1.2, hx.2]⟩

/-- The last piece: a measurable section of a path across the shell, by the first hitting times. -/
theorem exists_section {φ : Space d → ℝ} (hφ : Continuous φ) (hlip : ∀ (u v : Space d) (r : ℝ), (∀ i, |u i - v i| ≤ r) → |φ u - φ v| ≤ r)
    {R : ℝ → Space d} (hR : ContinuousOn R (Icc 0 1)) {ϱ a b : ℝ} (hϱ : 0 ≤ ϱ) (hab : a ≤ b) (h0 : φ (R 0) ≤ a - ϱ) (h1 : b + ϱ ≤ φ (R 1)) :
    ∃ x : ℝ → Space d, IsSection φ R ϱ a b x := by
  set g : ℝ → ℝ := fun s => φ (R s) with hg
  have hgc : ContinuousOn g (Icc 0 1) := hφ.comp_continuousOn hR
  set A : ℝ → Set ℝ := fun τ => insert 1 (Icc 0 1 ∩ g ⁻¹' Ici τ) with hA
  have hAb : ∀ τ, BddBelow (A τ) := fun τ => ⟨0, by rintro s (rfl | hs); exacts [zero_le_one, hs.1.1]⟩
  have hAn : ∀ τ, (A τ).Nonempty := fun τ => ⟨1, mem_insert _ _⟩
  have hAc : ∀ τ, IsClosed (A τ) := fun τ => by
    change IsClosed (insert (1 : ℝ) (Icc 0 1 ∩ g ⁻¹' Ici τ))
    rw [insert_eq]
    exact isClosed_singleton.union (hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hmono : Monotone fun τ => sInf (A τ) := fun τ σ h =>
    csInf_le_csInf (hAb τ) (hAn σ) (insert_subset_insert fun s hs => ⟨hs.1, h.trans hs.2⟩)
  have hT : ∀ τ, sInf (A τ) ∈ Icc (0 : ℝ) 1 := fun τ => by
    rcases (hAc τ).csInf_mem (hAn τ) (hAb τ) with h | h
    · rw [h]; exact ⟨zero_le_one, le_rfl⟩
    · exact h.1
  refine ⟨fun τ => R (sInf (A τ)), ⟨hlip, hab, ?_, ?_, fun τ _ => ⟨_, hT τ, rfl⟩, fun τ hτ => ?_⟩⟩
  · intro τ hτ
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc zero_le_one hgc (show τ ∈ Icc (g 0) (g 1) from ⟨h0.trans hτ.1, hτ.2.trans h1⟩)
    exact ⟨R s, ⟨s, hs, rfl⟩, hs'⟩
  · have h2 : (fun τ => R (sInf (A τ))) = IccExtend zero_le_one ((Icc (0 : ℝ) 1).domRestrict R) ∘ fun τ => sInf (A τ) := by
      funext τ
      rw [Function.comp_apply, IccExtend_of_mem _ _ (hT τ)]
      rfl
    have h3 : Measurable fun τ => R (sInf (A τ)) := by
      rw [h2]
      exact (continuousOn_iff_continuous_domRestrict.1 hR).Icc_extend'.measurable.comp hmono.measurable
    exact h3.comp measurable_subtype_coe
  · have hτ1 : τ ≤ g 1 := by have := hτ.2; simp only [hg]; linarith
    have hτ0 : g 0 ≤ τ := by have := hτ.1; simp only [hg]; linarith
    have hmem : τ ≤ g (sInf (A τ)) := by
      rcases (hAc τ).csInf_mem (hAn τ) (hAb τ) with h | h
      · rw [h]; exact hτ1
      · exact h.2
    refine le_antisymm ?_ hmem
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc (hT τ).1 (hgc.mono (Icc_subset_Icc_right (hT τ).2)) (show τ ∈ Icc (g 0) (g (sInf (A τ))) from ⟨hτ0, hmem⟩)
    have h2 : sInf (A τ) ≤ s := csInf_le (hAb τ) (Or.inr ⟨⟨hs.1, hs.2.trans (hT τ).2⟩, hs'.ge⟩)
    rw [le_antisymm hs.2 h2] at hs'
    change τ < g _ at hcon
    linarith

end NonposCharge.Proofs.Occ
