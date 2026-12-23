import NonposCharge.Proofs.S11BindSteps
import NonposCharge.Proofs.S11BindConst

/-!
# `prop:binding`, `Step12`: the chain of slabs on one side of a mark (Step 8 of the text)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Bind

variable {d : ℕ}

/-! ### First and last times of a real function -/

theorem first_ge {g : ℝ → ℝ} {a b z : ℝ} (hg : ContinuousOn g (Icc a b)) (hab : a ≤ b) (ha : g a < z) (hb : z ≤ g b) :
    ∃ s ∈ Icc a b, g s = z ∧ ∀ t ∈ Ico a s, g t < z := by
  have hK : IsCompact (Icc a b ∩ g ⁻¹' Ici z) := isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨s, hs⟩ := hK.exists_isLeast ⟨b, right_mem_Icc.2 hab, hb⟩
  have hlt : ∀ t ∈ Ico a s, g t < z := fun t ht => not_le.1 fun h => absurd (hs.2 ⟨⟨ht.1, ht.2.le.trans hs.1.1.2⟩, h⟩) (not_le.2 ht.2)
  refine ⟨s, hs.1.1, le_antisymm (not_lt.1 fun h => ?_) hs.1.2, hlt⟩
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hs.1.1.1 (hg.mono (Icc_subset_Icc le_rfl hs.1.1.2)) ⟨ha.le, h.le⟩
  have hts : t ≠ s := fun h' => by rw [h'] at hgt; exact h.ne' hgt
  exact (hlt t ⟨ht.1, lt_of_le_of_ne ht.2 hts⟩).ne hgt

theorem last_le {g : ℝ → ℝ} {a b z : ℝ} (hg : ContinuousOn g (Icc a b)) (hab : a ≤ b) (ha : g a ≤ z) (hb : z < g b) :
    ∃ s ∈ Icc a b, g s = z ∧ ∀ t ∈ Ioc s b, z < g t := by
  have hK : IsCompact (Icc a b ∩ g ⁻¹' Iic z) := isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨s, hs⟩ := hK.exists_isGreatest ⟨a, left_mem_Icc.2 hab, ha⟩
  have hlt : ∀ t ∈ Ioc s b, z < g t := fun t ht => not_le.1 fun h => absurd (hs.2 ⟨⟨hs.1.1.1.trans ht.1.le, ht.2⟩, h⟩) (not_le.2 ht.1)
  refine ⟨s, hs.1.1, le_antisymm hs.1.2 (not_lt.1 fun h => ?_), hlt⟩
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hs.1.1.2 (hg.mono (Icc_subset_Icc hs.1.1.1 le_rfl)) ⟨h.le, hb.le⟩
  have hts : t ≠ s := fun h' => by rw [h'] at hgt; exact h.ne hgt
  exact (hlt t ⟨lt_of_le_of_ne ht.1 hts.symm, ht.2⟩).ne' hgt

/-! ### The growth argument -/

/-- (11.14) and (11.15): one of the `R` slabs is crossed in a time which is small with respect to the remaining time. -/
theorem exists_good_slab {b u : ℕ → ℝ} {R : ℕ} {β B A₂ ε₁ ε' : ℝ} (hB : 0 < B) (hε₁ : 0 < ε₁) (hε' : 0 < ε') (hbβ : ∀ l ≤ R, b l ≤ β)
    (hbu : ∀ l < R, b l ≤ u l) (hA : β - b 0 + B ≤ A₂) (hgr : A₂ < (ε' / ε₁) ^ R * B) :
    ∃ l < R, ε₁ * (b (l + 1) - u l) ≤ ε' * (β - b (l + 1) + B) := by
  by_contra! h
  have key : ∀ k ≤ R, (ε' / ε₁) ^ k * B ≤ β - b (R - k) + B := by
    intro k
    induction k with
    | zero => intro _; simpa using hbβ R le_rfl
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : R - (k + 1) + 1 = R - k := by omega
      have h3 := h (R - (k + 1)) (by omega)
      have h4 := hbu (R - (k + 1)) (by omega)
      rw [h2] at h3
      have h5 : ε' / ε₁ * (β - b (R - k) + B) < b (R - k) - u (R - (k + 1)) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hε₁]; linarith
      have h6 : (0 : ℝ) < ε' / ε₁ := div_pos hε' hε₁
      have h7 := mul_le_mul_of_nonneg_left h1 h6.le
      have h8 := hbβ (R - k) (by omega)
      rw [pow_succ', mul_assoc]; linarith
  have := key R le_rfl
  rw [Nat.sub_self] at this
  linarith

/-! ### Geometry near the middle segment -/

/-- the nearest point `p(x)` on `m` -/
def Conn.proj (c : Conn d) (x : Space d) : Space d := c.pt (max 0 (min (c.zeta x) c.len))

theorem abs_sub_eq_zeta (c : Conn d) (hs : c.sg = 1 ∨ c.sg = -1) (x y : Space d) : |x c.i₀ - y c.i₀| = |c.zeta x - c.zeta y| := by
  have h : c.zeta x - c.zeta y = c.sg * (x c.i₀ - y c.i₀) := by unfold Conn.zeta; ring
  rw [h, abs_mul]
  rcases hs with h | h <;> rw [h] <;> simp

theorem pt_ne (c : Conn d) (t : ℝ) {i : Fin d} (hi : i ≠ c.i₀) : c.pt t i = c.v i := by simp [Conn.pt, hi]

/-- `x` is near `pt t` if its transversal coordinates are near those of `v` and `ζ(x)` is near `t`. -/
theorem mem_cbox_pt (c : Conn d) (hs : c.sg = 1 ∨ c.sg = -1) {x : Space d} {t r : ℝ} (h : ∀ i, i ≠ c.i₀ → |x i - c.v i| ≤ r) (ht : |c.zeta x - t| ≤ r) :
    x ∈ cbox (c.pt t) r := fun i => by
  by_cases hi : i = c.i₀
  · subst hi; rwa [abs_sub_eq_zeta c hs, c.zeta_pt hs]
  · rw [pt_ne c t hi]; exact h i hi

theorem proj_mem (c : Conn d) (hs : c.sg = 1 ∨ c.sg = -1) (hL : 0 < c.len) (x : Space d) : c.proj x ∈ c.mid :=
  c.pt_mem_seg hs ⟨le_max_left _ _, max_le hL.le (min_le_right _ _)⟩

theorem trans_le_of_mem {c : Conn d} {α β r : ℝ} {x : Space d} (h : x ∈ supNhd (c.seg α β) r) {i : Fin d} (hi : i ≠ c.i₀) : |x i - c.v i| ≤ r := by
  obtain ⟨y, hy, hxy⟩ := h
  rw [← hy.1 i hi]; exact hxy i

theorem mem_cbox_proj (c : Conn d) (hs : c.sg = 1 ∨ c.sg = -1) {x : Space d} {r : ℝ} (h : x ∈ supNhd c.mid r) : x ∈ cbox (c.proj x) r := by
  refine mem_cbox_pt c hs (fun i hi => trans_le_of_mem h hi) ?_
  obtain ⟨y, hy, hxy⟩ := h
  have h1 := hxy c.i₀
  rw [abs_sub_eq_zeta c hs] at h1
  obtain ⟨h2, h3⟩ := hy.2
  have h4 := abs_le.1 h1
  refine abs_le.2 ⟨?_, ?_⟩
  · have := max_le (a := 0) (b := min (c.zeta x) c.len) (c := c.zeta x + r) (by linarith) ((min_le_left _ _).trans (by linarith [(abs_nonneg _).trans h1])); linarith
  · rcases le_total (c.zeta x) c.len with h5 | h5
    · have := le_max_right 0 (min (c.zeta x) c.len); rw [min_eq_left h5] at this ⊢; linarith [(abs_nonneg _).trans h1]
    · have := le_max_right 0 (min (c.zeta x) c.len); rw [min_eq_right h5] at this ⊢; linarith

variable {h : ℝ} {R : ℕ} {c : Conn d} {A J O : Set (Space d)}

/-- A point near `m` and near the part before `c` has `ζ < 4h`. -/
theorem zeta_lt (hg : SideGeom h R c A J O) (hs : c.sg = 1 ∨ c.sg = -1) (hL : 0 < c.len) (hh : 0 < h) {x : Space d} {r r' : ℝ} (hx : x ∈ supNhd c.mid r)
    (hx' : x ∈ supNhd A r') (hr : r + r' < 4 * h) : c.zeta x < 4 * h := by
  obtain ⟨q, hq, hxq⟩ := hx'
  have h1 := cbox_trans (cbox_symm hxq) (mem_cbox_proj c hs hx)
  have h2 := hg.mA _ (proj_mem c hs hL x) q hq (cbox_subset_obox (by linarith) h1)
  rw [Conn.proj, c.zeta_pt hs] at h2
  have h3 := (le_max_right 0 (min (c.zeta x) c.len)).trans_lt h2
  rcases min_lt_iff.1 h3 with h4 | h4
  · exact h4
  · have h5 : (0 : ℝ) ≤ R * h := by positivity
    linarith [hg.long]

/-- A point near `m` and near `K''` has `ζ > L - 4h`. -/
theorem lt_zeta (hg : SideGeom h R c A J O) (hs : c.sg = 1 ∨ c.sg = -1) (hL : 0 < c.len) (hh : 0 < h) {x : Space d} {r r' : ℝ} (hx : x ∈ supNhd c.mid r)
    (hx' : x ∈ supNhd c.inner r') (hr : r + r' < 4 * h) : c.len - 4 * h < c.zeta x := by
  obtain ⟨q, hq, hxq⟩ := hx'
  have h1 := cbox_trans (cbox_symm hxq) (mem_cbox_proj c hs hx)
  have h2 := hg.mK _ (proj_mem c hs hL x) q hq (cbox_subset_obox (by linarith) h1)
  rw [Conn.proj, c.zeta_pt hs] at h2
  have h5 : (0 : ℝ) ≤ R * h := by positivity
  rcases lt_max_iff.1 h2 with h4 | h4
  · linarith [hg.long]
  · exact h4.trans_le (min_le_left _ _)

theorem not_near_J (hg : SideGeom h R c A J O) (hs : c.sg = 1 ∨ c.sg = -1) (hL : 0 < c.len) {x : Space d} {r r' : ℝ} (hx : x ∈ supNhd c.mid r)
    (hx' : x ∈ supNhd J r') (hr : r + r' ≤ 4 * h) : False := by
  obtain ⟨q, hq, hxq⟩ := hx'
  exact hg.mJ _ (proj_mem c hs hL x) q hq (cbox_le (cbox_trans (cbox_symm hxq) (mem_cbox_proj c hs hx)) (by linarith))

/-! ### One slab -/

/-- The bump vanishes at the points of a slab which are not near `m`. -/
theorem zero_in_slab {ξ : ℝ} {f : Space d → ℝ} {K₀ J₀ : Set (Space d)} {hw ρ ρ₁ lam mu : ℝ} (hg : SideGeom h R c A J O) (hs : c.sg = 1 ∨ c.sg = -1) (hL : 0 < c.len)
    (hh : 0 < h) (hwt : IsWeight ξ f lam mu ρ K₀ J₀) (hcov : ∀ q ∈ K₀ ∪ J₀, q ∈ supNhd (A ∪ c.mid ∪ c.inner) h ∨ q ∈ J ∨ q ∈ supNhd O h)
    (hwh : hw ≤ h / 2) (hρ : 0 < ρ) (hρ₁ : ρ < ρ₁) (hρh : ρ ≤ h / 2) {l : ℕ} (hl : l < R) {x : Space d} (h1 : |c.zeta x - (5 + l) * h| ≤ h / 2)
    (h2 : ∀ i, i ≠ c.i₀ → |x i - c.v i| ≤ h + hw) (h3 : ∃ i, i ≠ c.i₀ ∧ h + ρ₁ ≤ |x i - c.v i|) : f x = 0 := by
  by_contra hfx
  obtain ⟨q, hq, hxq⟩ := hwt.supp (subset_tsupport f hfx)
  have hlR : ((l : ℝ) + 1) ≤ R := by exact_mod_cast hl
  have h1' := abs_le.1 h1
  have hlh : (0 : ℝ) ≤ l * h := by positivity
  have hlR' : ((l : ℝ) + 1) * h ≤ R * h := mul_le_mul_of_nonneg_right hlR hh.le
  have hlong := hg.long
  have hz0 : 4 * h < c.zeta x := by linarith [h1'.1]
  have hz1 : c.zeta x < c.len - 4 * h := by linarith [h1'.2]
  have hhw : 0 ≤ h + hw := by obtain ⟨i, hi, -⟩ := h3; exact (abs_nonneg _).trans (h2 i hi)
  have hxm : x ∈ supNhd c.mid (h + hw) := ⟨c.pt (c.zeta x), c.pt_mem_seg hs ⟨by linarith, by linarith⟩, mem_cbox_pt c hs h2 (by simpa using hhw)⟩
  rcases hcov q hq with h4 | h4 | h4
  · rw [supNhd_union, supNhd_union] at h4
    rcases h4 with (h4 | h4) | h4
    · have := zeta_lt hg hs hL hh hxm (supNhd_near hxq h4 (le_refl (ρ + h))) (by linarith); linarith
    · obtain ⟨i, hi, h5⟩ := h3
      have := trans_le_of_mem (supNhd_near hxq h4 (le_refl (ρ + h))) hi; linarith
    · have := lt_zeta hg hs hL hh hxm (supNhd_near hxq h4 (le_refl (ρ + h))) (by linarith); linarith
  · exact not_near_J hg hs hL hxm ⟨q, h4, hxq⟩ (by linarith)
  · refine Set.disjoint_left.1 hg.other ?_ (supNhd_near hxq h4 (by linarith))
    exact supNhd_mono (fun y hy => Or.inl (Or.inr hy)) (by linarith) hxm

theorem continuous_zeta (c : Conn d) : Continuous c.zeta := by
  unfold Conn.zeta
  exact continuous_const.mul ((PiLp.continuous_apply 2 _ c.i₀).sub continuous_const)

/-- The part of the path between `A` and `K''` along `m`. -/
theorem exists_passage {hw : ℝ} {K₀ J₀ : Set (Space d)} (hg : SideGeom h R c A J O) (hs : c.sg = 1 ∨ c.sg = -1) (hL : 0 < c.len) (hh : 0 < h)
    (hA : IsCompact A) (hJ : IsCompact J) (hO : IsCompact O) (hK : IsCompact c.inner) (hm : IsCompact c.mid)
    (hcov : ∀ q ∈ K₀ ∪ J₀, q ∈ supNhd (A ∪ c.mid ∪ c.inner) h ∨ q ∈ J ∨ q ∈ supNhd O h) (hw0 : 0 < hw) (hwh : hw ≤ h / 2) {P : ℝ → Space d} {α β : ℝ} (hαβ : α ≤ β)
    (hP : ContinuousOn P (Icc α β)) (hZ : MapsTo P (Icc α β) (supNhd (K₀ ∪ J₀) hw)) (h1 : P α ∈ supNhd A (2 * h)) (h2 : P β ∈ supNhd J (2 * h)) :
    ∃ s t : ℝ, α ≤ s ∧ s < t ∧ t ≤ β ∧ MapsTo P (Icc s t) (supNhd c.mid (h + hw)) ∧ c.zeta (P s) < 4 * h ∧ c.len - 4 * h < c.zeta (P t) := by
  have hTc : IsClosed (supNhd c.inner (2 * h) ∪ supNhd J (2 * h) ∪ supNhd O (2 * h)) :=
    (((isCompact_supNhd hK _).union (isCompact_supNhd hJ _)).union (isCompact_supNhd hO _)).isClosed
  obtain ⟨t, ht, htT, hbef⟩ := exists_first hP hTc ⟨β, right_mem_Icc.2 hαβ, Or.inl (Or.inr h2)⟩
  obtain ⟨s, hs', hsA, haft⟩ := exists_last (hP.mono (Icc_subset_Icc le_rfl ht.2)) (isCompact_supNhd hA (2 * h)).isClosed ⟨α, left_mem_Icc.2 ht.1, h1⟩
  have hAO : ∀ x ∈ supNhd A (2 * h), x ∈ supNhd c.inner (2 * h) ∪ supNhd J (2 * h) ∪ supNhd O (2 * h) → False := by
    rintro x hx ((h' | h') | h')
    exacts [Set.disjoint_left.1 hg.AK hx h', Set.disjoint_left.1 hg.AJ hx h',
      Set.disjoint_left.1 hg.other (supNhd_mono (fun y hy => Or.inl (Or.inl hy)) le_rfl hx) h']
  have hst : s < t := lt_of_le_of_ne hs'.2 fun h' => hAO _ hsA (h' ▸ htT)
  have hsub : Icc s t ⊆ Icc α β := Icc_subset_Icc hs'.1 ht.2
  have hmid : MapsTo P (Icc s t) (supNhd c.mid (h + hw)) := by
    refine mapsTo_Icc_of_Ioo hst (hP.mono hsub) (isCompact_supNhd hm _).isClosed fun u hu => ?_
    obtain ⟨q, hq, hxq⟩ := hZ (hsub ⟨hu.1.le, hu.2.le⟩)
    have hn1 := haft u ⟨hu.1, hu.2.le⟩
    have hn2 := hbef u ⟨hs'.1.trans hu.1.le, hu.2⟩
    rcases hcov q hq with h4 | h4 | h4
    · rw [supNhd_union, supNhd_union] at h4
      rcases h4 with (h4 | h4) | h4
      · exact absurd (supNhd_near hxq h4 (by linarith)) hn1
      · exact supNhd_near hxq h4 (by linarith)
      · exact absurd (Or.inl (Or.inl (supNhd_near hxq h4 (by linarith)))) hn2
    · exact absurd (Or.inl (Or.inr ⟨q, h4, cbox_le hxq (by linarith)⟩)) hn2
    · exact absurd (Or.inr (supNhd_near hxq h4 (by linarith))) hn2
  refine ⟨s, t, hs'.1, hst, ht.2, hmid, zeta_lt hg hs hL hh (hmid (left_mem_Icc.2 hst.le)) hsA (by linarith), ?_⟩
  have h3 := hmid (right_mem_Icc.2 hst.le)
  rcases htT with (h4 | h4) | h4
  · exact lt_zeta hg hs hL hh h3 h4 (by linarith)
  · exact (not_near_J hg hs hL h3 h4 (by linarith)).elim
  · exact (Set.disjoint_left.1 hg.other (supNhd_mono (fun y hy => Or.inl (Or.inr hy)) (by linarith) h3) h4).elim

theorem step12 : Step12 := by
  intro d hd ξ f D E hD hE c A J O K₀ J₀ Θ R h hw ρ ρ₁ lam mu a₀ ε₁ ε' B A₂ y hs hL hA hJ hO hK hh hh8 hg hwt hcov hmK hmr hw0 hwh hρ hρ₁ hρh hsl hy hB ha₀ hε₁ hε' hgr
    P α β hU hZ h1 h2 hAA
  have hf := hwt.bump
  have hm : IsCompact c.mid := (isCompact_cbox (0 : Space d) 6.5).of_isClosed_subset (c.isClosed_seg _ _) fun x hx => (hmr hx).1
  obtain ⟨s, t, hαs, hst, htβ, hmid, hz0, hz1⟩ := exists_passage hg hs hL hh hA hJ hO hK hm hcov hw0 hwh hU.curve.1 (hU.continuousOn hD) hZ h1 h2
  have hgc : ContinuousOn (fun u => c.zeta (P u)) (Icc s t) := (continuous_zeta c).comp_continuousOn ((hU.continuousOn hD).mono (Icc_subset_Icc hαs htβ))
  have hlong := hg.long
  -- the levels
  have hlev : ∀ l : ℕ, l ≤ R → 4 * h < (4.5 + l) * h ∧ (4.5 + l) * h ≤ c.len - 4 * h := fun l hl => by
    have h3 : (l : ℝ) * h ≤ R * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hh.le
    have h4 : (0 : ℝ) ≤ l * h := by positivity
    constructor <;> linarith
  have hb : ∀ l : ℕ, ∃ b, l ≤ R → b ∈ Icc s t ∧ c.zeta (P b) = (4.5 + l) * h ∧ ∀ u ∈ Ico s b, c.zeta (P u) < (4.5 + l) * h := fun l => by
    by_cases hl : l ≤ R
    · obtain ⟨b, hb⟩ := first_ge hgc hst.le (hz0.trans (hlev l hl).1) ((hlev l hl).2.trans hz1.le)
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h' => absurd h' hl⟩
  choose b hb using hb
  have hstep : ∀ l : ℕ, (4.5 + ((l + 1 : ℕ) : ℝ)) * h = (4.5 + l) * h + h := fun l => by push_cast; ring
  have hu : ∀ l : ℕ, ∃ u, l < R → u ∈ Icc (b l) (b (l + 1)) ∧ c.zeta (P u) = (4.5 + l) * h ∧ ∀ v ∈ Ioc u (b (l + 1)), (4.5 + l) * h < c.zeta (P v) := fun l => by
    by_cases hl : l < R
    · obtain ⟨g1, g2, g3⟩ := hb l hl.le
      obtain ⟨g4, g5, g6⟩ := hb (l + 1) hl
      have hle : b l ≤ b (l + 1) := not_lt.1 fun h' => by
        have := g3 _ ⟨g4.1, h'⟩; rw [g5, hstep] at this; linarith
      obtain ⟨u, hu⟩ := last_le (z := (4.5 + l) * h) (hgc.mono (Icc_subset_Icc g1.1 g4.2)) hle g2.le (by rw [g5, hstep]; linarith)
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h' => absurd h' hl⟩
  choose u hu using hu
  obtain ⟨l, hl, hgood⟩ := exists_good_slab (b := b) (u := u) (β := β) hB hε₁ hε' (fun l hl => (hb l hl).1.2.trans htβ) (fun l hl => (hu l hl).1.1)
    (by linarith [(hb 0 (Nat.zero_le R)).1.1]) hgr
  obtain ⟨g1, g2, g3⟩ := hu l hl
  obtain ⟨k1, k2, k3⟩ := hb (l + 1) hl
  have hsub : ∀ v ∈ Icc (u l) (b (l + 1)), v ∈ Icc s t := fun v hv => ⟨(hb l hl.le).1.1.trans (g1.1.trans hv.1), hv.2.trans k1.2⟩
  have hin : ∀ v ∈ Icc (u l) (b (l + 1)), |c.zeta (P v) - (5 + l) * h| ≤ h / 2 := fun v hv => by
    have h3 : (4.5 + l) * h ≤ c.zeta (P v) := by
      rcases hv.1.eq_or_lt with h' | h'
      · rw [← h', g2]
      · exact (g3 v ⟨h', hv.2⟩).le
    have h4 : c.zeta (P v) ≤ (4.5 + l) * h + h := by
      rw [← hstep]
      rcases hv.2.eq_or_lt with h' | h'
      · rw [h', k2]
      · exact (k3 v ⟨(hsub v hv).1, h'⟩).le
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hvm : c.pt ((5 + l) * h) ∈ c.mid := by
    have h3 := hlev l hl.le; have h4 := hlev (l + 1) hl
    rw [hstep] at h4
    exact c.pt_mem_seg hs ⟨by linarith, by linarith⟩
  have hv0 : ∀ x : Space d, |x c.i₀ - c.pt ((5 + l) * h) c.i₀| = |c.zeta x - (5 + l) * h| := fun x => by rw [abs_sub_eq_zeta c hs, c.zeta_pt hs]
  obtain ⟨σ, hσ, hE'⟩ := hsl (c.pt ((5 + l) * h)) (fun x hx => IsSkel.shell_near hx (hmr hvm) (by linarith) (by linarith)) c.i₀
    (fun x hx => hwt.on_core x (hmK ⟨_, hvm, hx⟩))
    (fun x hx1 hx2 ⟨i, hi, hx3⟩ => by
      rw [hv0] at hx1
      refine zero_in_slab hg hs hL hh hwt hcov hwh hρ hρ₁ hρh hl hx1 (fun i hi => ?_) ⟨i, hi, ?_⟩
      · have := hx2 i hi; rwa [pt_ne c _ hi] at this
      · rwa [pt_ne c _ hi] at hx3)
    P (u l) (b (l + 1)) (hU.sub (hαs.trans (hsub _ (left_mem_Icc.2 g1.2)).1) g1.2 ((hsub _ (right_mem_Icc.2 g1.2)).2.trans htβ))
    (fun v hv => ⟨by rw [hv0]; exact hin v hv, fun i hi => by rw [pt_ne c _ hi]; exact trans_le_of_mem (hmid (hsub v hv)) hi⟩)
    (by
      have e1 : c.sg * (P (u l) c.i₀ - c.v c.i₀) = (4.5 + l) * h := g2
      have e2 : c.sg * (P (b (l + 1)) c.i₀ - c.v c.i₀) = (4.5 + l) * h + h := by rw [← hstep]; exact k2
      have e3 : c.pt ((5 + l) * h) c.i₀ = c.v c.i₀ + c.sg * ((5 + l) * h) := by simp [Conn.pt]
      rw [e3]
      rcases hs with h' | h' <;> rw [h'] at e1 e2 ⊢
      · left; constructor <;> linarith
      · right; constructor <;> linarith)
    (y l) (hy l hl).1 (hy l hl).2
  refine ⟨l, hl, σ, ⟨hαs.trans (hsub σ hσ).1, (hsub σ hσ).2.trans htβ⟩, (intDist_anti _ (fun x hx => IsSkel.shell_near hx (hmr hvm) (by linarith) (by linarith)) _ _).trans
    (hE'.trans (ENNReal.ofReal_le_ofReal ?_))⟩
  have := mul_le_mul_of_nonneg_left (show β - b (l + 1) + B ≤ β - σ + B by linarith [hσ.2]) hε'.le
  linarith

end NonposCharge.Proofs.Bind
