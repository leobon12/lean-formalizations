import AlmostSureLFPP.SkelVocC
import NonposCharge.Proofs.S11BindMark
import PositiveQMetric.S18.VisitedUniverse

/-!
# J21, tools: crossings in the given order, and lengths over disjoint time intervals

`sup z x = |x - z|` (maximum norm) as a continuous function; `exists_crossing` the piece of a function from level `r₁` to level `r₂`, in this order; `sum_len_le` the lengths of one curve on disjoint time intervals add up to at most its length.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Ort
open Skel
variable {d : ℕ}

/-! ### The maximum norm -/

/-- `|x - z|` in the maximum norm -/
def sup (z x : Space d) : ℝ := ‖fun i => x i - z i‖

theorem mem_cbox_iff {z x : Space d} {r : ℝ} (hr : 0 ≤ r) : x ∈ cbox z r ↔ sup z x ≤ r := by
  rw [sup, pi_norm_le_iff_of_nonneg hr]; rfl

theorem mem_obox_iff {z x : Space d} {r : ℝ} (hr : 0 < r) : x ∈ obox z r ↔ sup z x < r := by
  rw [sup, pi_norm_lt_iff hr]; rfl

theorem mem_lsph_iff {z x : Space d} {r : ℝ} (hr : 0 < r) : x ∈ lsph z r ↔ sup z x = r :=
  ⟨fun h => le_antisymm ((mem_cbox_iff hr.le).1 h.1) (not_lt.1 fun h' => h.2 ((mem_obox_iff hr).2 h')),
    fun h => ⟨(mem_cbox_iff hr.le).2 h.le, fun h' => ((mem_obox_iff hr).1 h').ne h⟩⟩

theorem mem_shl_iff {z x : Space d} {r : ℝ} (hr : 0 < r) : x ∈ shl z r ↔ r ≤ sup z x ∧ sup z x ≤ 2 * r := by
  rw [shl, Set.mem_sdiff, mem_cbox_iff (by linarith), mem_obox_iff hr, not_lt, and_comm]

theorem mem_buf_iff {z x : Space d} {r : ℝ} (hr : 0 < r) : x ∈ buf z r ↔ 3 / 4 * r < sup z x ∧ sup z x < 9 / 4 * r := by
  rw [buf, Set.mem_sdiff, mem_cbox_iff (by linarith), mem_obox_iff (by linarith), not_le, and_comm]

theorem continuousOn_sup {P : ℝ → Space d} {S : Set ℝ} (hP : ContinuousOn P S) (z : Space d) : ContinuousOn (fun t => sup z (P t)) S :=
  (continuousOn_pi.2 fun i => ((PiLp.continuous_apply 2 _ i).comp_continuousOn hP).sub continuousOn_const).norm

/-- `|x-z|` is at most `|x-y| + |y-z|` -/
theorem sup_triangle (x y z : Space d) : sup z x ≤ sup y x + sup z y := by
  refine (norm_add_le (fun i => x i - y i) (fun i => y i - z i)).trans' (le_of_eq ?_)
  unfold sup; congr 1; funext i; simp

theorem sup_comm (x y : Space d) : sup x y = sup y x := by
  unfold sup; rw [← norm_neg]; congr 1; funext i; simp

/-! ### Crossings in the given order -/

theorem exists_crossing {g : ℝ → ℝ} {u v r₁ r₂ : ℝ} (hg : ContinuousOn g (Icc u v)) (huv : u ≤ v) (hr : r₁ < r₂) (h₁ : g u ≤ r₁) (h₂ : r₂ ≤ g v) :
    ∃ a b, u ≤ a ∧ a < b ∧ b ≤ v ∧ g a = r₁ ∧ g b = r₂ ∧ ∀ t ∈ Icc a b, r₁ ≤ g t ∧ g t ≤ r₂ := by
  -- `b` the first time at level `r₂`, `a` the last time before `b` at level `r₁`
  have hK : IsCompact (Icc u v ∩ g ⁻¹' Ici r₂) := isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨b, ⟨hb, hgb⟩, hbmin⟩ := hK.exists_isLeast ⟨v, ⟨huv, le_rfl⟩, h₂⟩
  have hg' : ContinuousOn g (Icc u b) := hg.mono (Icc_subset_Icc le_rfl hb.2)
  have hK' : IsCompact (Icc u b ∩ g ⁻¹' Iic r₁) := isCompact_Icc.of_isClosed_subset (hg'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨a, ⟨ha, hga⟩, hamax⟩ := hK'.exists_isGreatest ⟨u, ⟨le_rfl, hb.1⟩, h₁⟩
  simp only [mem_preimage, mem_Ici, mem_Iic] at hgb hga
  have hab : a < b := lt_of_le_of_ne ha.2 (by rintro rfl; linarith)
  have hsub : Icc a b ⊆ Icc u b := Icc_subset_Icc ha.1 le_rfl
  have hivt := intermediate_value_Icc hab.le (hg'.mono hsub)
  have k₁ : ∀ t ∈ Icc a b, g t ≤ r₁ → t = a := fun t ht h => le_antisymm (hamax ⟨hsub ht, h⟩) ht.1
  have k₂ : ∀ t ∈ Icc a b, r₂ ≤ g t → t = b := fun t ht h => le_antisymm ht.2 (hbmin ⟨⟨(hsub ht).1, ht.2.trans hb.2⟩, h⟩)
  have ga : g a = r₁ := by
    obtain ⟨c, hc, hgc⟩ := hivt ⟨hga, by linarith⟩
    rw [← k₁ c hc hgc.le, hgc]
  have gb : g b = r₂ := by
    obtain ⟨c, hc, hgc⟩ := hivt ⟨by linarith, hgb⟩
    rw [← k₂ c hc hgc.ge, hgc]
  refine ⟨a, b, ha.1, hab, hb.2, ga, gb, fun t ht => ⟨?_, ?_⟩⟩
  · by_contra h
    exact h (by rw [k₁ t ht (not_le.1 h).le, ga])
  · by_contra h
    exact h (by rw [k₂ t ht (not_le.1 h).le, gb])

/-- A curve of finite length from `Q_r(z)` to the outside of the interior of `Q_{2r}(z)` contains an arm of `A_r(z)`, run in the same direction. -/
theorem exists_arm {F : ExtMetric (Space d)} (hF : EucCont F) {P : ℝ → Space d} {a b r : ℝ} {z : Space d} (hr : 0 < r) (hP : F.IsCurve P a b) (hL : F.len P a b ≠ ∞)
    (h₁ : sup z (P a) ≤ r) (h₂ : 2 * r ≤ sup z (P b)) : ∃ s t, a ≤ s ∧ s < t ∧ t ≤ b ∧ IsArm F z r P s t := by
  obtain ⟨s, t, h1, h2, h3, h4, h5, h6⟩ := exists_crossing (continuousOn_sup (hF P a b hP hL) z) hP.1 (by linarith : r < 2 * r) h₁ h₂
  exact ⟨s, t, h1, h2, h3, ⟨⟨Bind.isCurve_sub hP h1 h2.le h3, ne_top_of_le_ne_top hL (Bind.len_mono F P h1 h3), fun u hu => (mem_shl_iff hr).2 (h6 u hu)⟩,
    (mem_lsph_iff hr).2 h4, (mem_lsph_iff (by linarith)).2 h5⟩⟩

/-! ### Lengths -/

/-- the lengths of a curve on finitely many disjoint time intervals add up to at most its length -/
theorem sum_len_le {ι : Type*} (I : Finset ι) (F : ExtMetric (Space d)) {P : ℝ → Space d} {a b : ℝ} (hL : F.len P a b ≠ ∞) (s t : ι → ℝ)
    (h : ∀ i ∈ I, a ≤ s i ∧ s i ≤ t i ∧ t i ≤ b) (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Icc (s i) (t i)) (Icc (s j) (t j))) :
    ∑ i ∈ I, F.len P (s i) (t i) ≤ F.len P a b := by
  set L : ℝ → ℝ := fun u => (F.len P a u).toReal
  have fin : ∀ u v, a ≤ u → v ≤ b → F.len P u v ≠ ∞ := fun u v h1 h2 => ne_top_of_le_ne_top hL (Bind.len_mono F P h1 h2)
  have hadd : ∀ u v, a ≤ u → u ≤ v → v ≤ b → (F.len P u v).toReal = L v - L u := fun u v h1 h2 h3 => by
    simp only [L]
    rw [← F.len_add P h1 h2, ENNReal.toReal_add (fin _ _ le_rfl (h2.trans h3)) (fin _ _ h1 h3)]; ring
  have hmono : ∀ u v, u ≤ v → v ≤ b → L u ≤ L v := fun u v h1 h2 => ENNReal.toReal_mono (fin _ _ le_rfl h2) (Bind.len_mono F P le_rfl h1)
  have key := sum_length_disjoint_Ioo_le I (fun i => L (s i)) (fun i => L (t i)) (L := (F.len P a b).toReal)
    (fun i hi => hmono _ _ (h i hi).2.1 (h i hi).2.2)
    (fun i hi => ⟨ENNReal.toReal_nonneg, hmono _ _ (h i hi).2.2 le_rfl⟩)
    (fun i hi j hj hij => disjoint_left.2 fun x hx hy => by
      have h1 : s i < t j := by
        by_contra h'; exact absurd (hmono _ _ (not_lt.1 h') ((h i hi).2.1.trans (h i hi).2.2)) (not_le.2 (hx.1.trans hy.2))
      have h2 : s j < t i := by
        by_contra h'; exact absurd (hmono _ _ (not_lt.1 h') ((h j hj).2.1.trans (h j hj).2.2)) (not_le.2 (hy.1.trans hx.2))
      exact (hd i hi j hj hij).notMem_of_mem_left (a := max (s i) (s j)) ⟨le_max_left _ _, max_le (h i hi).2.1 h2.le⟩ ⟨le_max_right _ _, max_le h1.le (h j hj).2.1⟩)
    ENNReal.toReal_nonneg
  rw [← ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.2 fun i hi => fin _ _ (h i hi).1 (h i hi).2.2) hL, ENNReal.toReal_sum fun i hi => fin _ _ (h i hi).1 (h i hi).2.2]
  exact (Finset.sum_congr rfl fun i hi => hadd _ _ (h i hi).1 (h i hi).2.1 (h i hi).2.2).trans_le key

/-- a piece between two different points has positive length -/
theorem len_pos (F : ExtMetric (Space d)) {P : ℝ → Space d} {s t : ℝ} (hst : s ≤ t) (h : P s ≠ P t) : 0 < F.len P s t :=
  (pos_iff_ne_zero.2 fun h0 => h ((F.eq_zero_iff _ _).1 h0)).trans_le (F.le_len P hst)

end AlmostSureLFPP.Ort
