import NonposCharge.Proofs.S11BindBasic

/-!
# `prop:binding`, tools: geometry of the skeleton

Order of the times `r_i^±`, compactness, position in the shell, and the decomposition of the network at a cell.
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

/-! ### Connectors -/

namespace Conn

theorem isClosed_seg (c : Conn d) (α β : ℝ) : IsClosed (c.seg α β) := by
  have h : c.seg α β = (⋂ i, ⋂ (_ : i ≠ c.i₀), {x : Space d | x i = c.v i}) ∩ c.zeta ⁻¹' Icc α β := by
    ext x; simp [seg]
  have hc : ∀ i, Continuous fun x : Space d => x i := fun i => PiLp.continuous_apply 2 _ i
  rw [h]
  refine (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (hc i) continuous_const).inter (isClosed_Icc.preimage ?_)
  unfold zeta
  exact continuous_const.mul ((hc _).sub continuous_const)

theorem all_eq (c : Conn d) (hL : 0 < c.len) : c.all = c.outer ∪ c.mid ∪ c.inner := by
  ext x
  simp only [all, outer, mid, inner, seg, mem_union, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro (⟨h1, h2, h3⟩ | h)
    · rcases le_total (c.zeta x) 0 with h | h
      · exact Or.inl (Or.inl ⟨h1, h2, h⟩)
      rcases le_total (c.zeta x) c.len with h' | h'
      · exact Or.inl (Or.inr ⟨h1, h, h'⟩)
      · exact Or.inr (Or.inl ⟨h1, h', h3⟩)
    · exact Or.inr (Or.inr h)
  · rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2, h3⟩ | h))
    exacts [Or.inl ⟨h1, h2, by linarith⟩, Or.inl ⟨h1, by linarith, by linarith⟩, Or.inl ⟨h1, by linarith, h3⟩, Or.inr h]

end Conn

namespace IsConn

variable {c : Conn d} {Q B : Set (Space d)} {p : Space d}

theorem outer_sub (h : IsConn c Q p B) : c.outer ⊆ c.all := by rw [c.all_eq h.len_pos]; exact fun x hx => Or.inl (Or.inl hx)
theorem mid_sub (h : IsConn c Q p B) : c.mid ⊆ c.all := by rw [c.all_eq h.len_pos]; exact fun x hx => Or.inl (Or.inr hx)
theorem inner_sub (h : IsConn c Q p B) : c.inner ⊆ c.all := by rw [c.all_eq h.len_pos]; exact fun x hx => Or.inr hx

theorem start_mem (h : IsConn c Q p B) : p ∈ c.outer := ⟨h.start.1, h.start.2.1, h.start.2.2.trans (by linarith [h.len_pos])⟩

theorem isCompact_seg (h : IsConn c Q p B) (hQ : IsCompact Q) {α β : ℝ} (h1 : -c.len ≤ α) (h2 : β ≤ 2 * c.len) : IsCompact (c.seg α β) :=
  hQ.of_isClosed_subset (c.isClosed_seg α β) fun _ hx => h.sub (Or.inl ⟨hx.1, h1.trans hx.2.1, hx.2.2.trans h2⟩)

theorem isCompact_outer (h : IsConn c Q p B) (hQ : IsCompact Q) : IsCompact c.outer :=
  h.isCompact_seg hQ le_rfl (by linarith [h.len_pos])
theorem isCompact_mid (h : IsConn c Q p B) (hQ : IsCompact Q) : IsCompact c.mid :=
  h.isCompact_seg hQ (by linarith [h.len_pos]) (by linarith [h.len_pos])
theorem isCompact_inner (h : IsConn c Q p B) (hQ : IsCompact Q) : IsCompact c.inner :=
  (h.isCompact_seg hQ (by linarith [h.len_pos]) le_rfl).union h.compact
theorem isCompact_all (h : IsConn c Q p B) (hQ : IsCompact Q) : IsCompact c.all := (h.isCompact_seg hQ le_rfl le_rfl).union h.compact

end IsConn

/-! ### Order of the times -/

namespace IsCells

variable {S : Skel d}

theorem n_pos (h : IsCells S) : (0 : ℝ) < S.n := by have := h.two_le; exact_mod_cast (by omega : 0 < S.n)

theorem step_pos (h : IsCells S) : 0 < S.lN / S.n := div_pos h.lN_pos h.n_pos

theorem width_eq (S : Skel d) : S.lN / (8 * S.n) = S.lN / S.n / 8 := by rw [mul_comm, div_mul_eq_div_div]

theorem rp_le (h : IsCells S) {k : ℕ} (hk : k < S.n) : S.r k ≤ S.rp k ∧ S.rp k ≤ S.r k + S.lN / S.n / 8 := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · rw [h.rp_zero]; simp only [Skel.r, Nat.cast_zero, zero_mul, le_refl, zero_add, true_and]; linarith [h.step_pos]
  · have hk' : k ∈ Finset.Ioo 0 S.n := Finset.mem_Ioo.2 ⟨h0, hk⟩
    have h1 := h.width k hk'; rw [width_eq] at h1
    exact ⟨(h.lt_rp k hk').le, by linarith [h.rm_lt k hk']⟩

theorem le_rm (h : IsCells S) {k : ℕ} (h0 : 0 < k) (hk : k ≤ S.n) : S.rm k ≤ S.r k ∧ S.r k - S.lN / S.n / 8 ≤ S.rm k := by
  rcases hk.eq_or_lt with rfl | hk
  · have := h.n_pos
    have h1 : S.r S.n = S.lN := by unfold Skel.r; field_simp
    rw [h.rm_last, h1]; exact ⟨le_rfl, by linarith [h.step_pos]⟩
  · have hk' : k ∈ Finset.Ioo 0 S.n := Finset.mem_Ioo.2 ⟨h0, hk⟩
    have h1 := h.width k hk'; rw [width_eq] at h1
    exact ⟨(h.rm_lt k hk').le, by linarith [h.lt_rp k hk']⟩

theorem r_add_le (h : IsCells S) {k i : ℕ} (hki : k < i) : S.r k + S.lN / S.n ≤ S.r i := by
  have h1 : ((k : ℝ) + 1) ≤ i := by exact_mod_cast hki
  have h2 := mul_le_mul_of_nonneg_right h1 h.step_pos.le
  unfold Skel.r; linarith

theorem rp_lt_rm (h : IsCells S) {k i : ℕ} (hki : k < i) (hi : i ≤ S.n) : S.rp k < S.rm i := by
  linarith [(h.rp_le (hki.trans_le hi)).2, (h.le_rm (Nat.zero_lt_of_lt hki) hi).2, h.r_add_le hki, h.step_pos]

theorem rm_pos (h : IsCells S) {i : ℕ} (h0 : 0 < i) (hi : i ≤ S.n) : 0 < S.rm i := by
  have := h.rp_lt_rm h0 hi; rwa [h.rp_zero] at this

theorem rp_lt (h : IsCells S) {k : ℕ} (hk : k < S.n) : S.rp k < S.lN := by
  have := h.rp_lt_rm hk le_rfl; rwa [h.rm_last] at this

theorem rm_mono (h : IsCells S) {k i : ℕ} (h0 : 0 < k) (hki : k ≤ i) (hi : i ≤ S.n) : S.rm k ≤ S.rm i := by
  rcases hki.eq_or_lt with rfl | hki
  · exact le_rfl
  · linarith [h.rp_lt_rm hki hi, (h.rp_le (hki.trans_le hi)).1, (h.le_rm h0 (hki.le.trans hi)).1]

theorem rp_mono (h : IsCells S) {k i : ℕ} (hki : k ≤ i) (hi : i < S.n) : S.rp k ≤ S.rp i := by
  rcases hki.eq_or_lt with rfl | hki
  · exact le_rfl
  · linarith [h.rp_lt_rm hki hi.le, (h.rp_le hi).1, (h.le_rm (Nat.zero_lt_of_lt hki) hi.le).1]

theorem rp_nonneg (h : IsCells S) {k : ℕ} (hk : k < S.n) : 0 ≤ S.rp k := by
  have := h.rp_mono (Nat.zero_le k) hk; rwa [h.rp_zero] at this

theorem rm_le (h : IsCells S) {i : ℕ} (h0 : 0 < i) (hi : i ≤ S.n) : S.rm i ≤ S.lN := by
  have := h.rm_mono h0 hi le_rfl; rwa [h.rm_last] at this

theorem r_mem (h : IsCells S) {i : ℕ} (hi : i ≤ S.n) : S.r i ∈ Icc 0 S.lN := by
  have h1 : (i : ℝ) ≤ S.n := by exact_mod_cast hi
  have h2 := mul_le_mul_of_nonneg_right h1 h.step_pos.le
  have h3 : (S.n : ℝ) * (S.lN / S.n) = S.lN := by have := h.n_pos; field_simp
  exact ⟨mul_nonneg (Nat.cast_nonneg _) h.step_pos.le, by unfold Skel.r; linarith⟩

theorem arc_sub (h : IsCells S) {k : ℕ} (hk : k < S.n) : Icc (S.rp k) (S.rm (k + 1)) ⊆ Icc 0 S.lN :=
  Icc_subset_Icc (h.rp_nonneg hk) (h.rm_le (Nat.succ_pos k) hk)

theorem isCompact_image (h : IsCells S) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ S.lN) : IsCompact (S.N '' Icc s t) :=
  isCompact_Icc.image_of_continuousOn (h.cont.mono (Icc_subset_Icc hs ht))

end IsCells

/-! ### Compactness -/

namespace IsSkel

variable {D E : ExtMetric (Space d)} {S : Skel d}

theorem isCompact_cell (S : Skel d) (i : ℕ) : IsCompact (S.cell i) := isCompact_cbox _ _

theorem isCompact_mark (h : IsSkel D E S) {i : ℕ} (hi : i ∈ Finset.Ioo 0 S.n) : IsCompact (S.mark i) :=
  isCompact_Icc.image_of_continuousOn (h.fill i hi).cont

theorem isCompact_left (h : IsSkel D E S) {i : ℕ} (hi : i ∈ Finset.Ioo 0 S.n) : IsCompact (S.left i) :=
  ((h.cells.isCompact_image le_rfl (h.cells.rm_le (Finset.mem_Ioo.1 hi).1 (Finset.mem_Ioo.1 hi).2.le)).union
    (Finset.isCompact_biUnion _ fun _ _ => isCompact_cbox _ _)).union ((h.fill i hi).conn₁.isCompact_outer (isCompact_cbox _ _))

theorem isCompact_right (h : IsSkel D E S) {i : ℕ} (hi : i ∈ Finset.Ioo 0 S.n) : IsCompact (S.right i) :=
  ((h.cells.isCompact_image (h.cells.rp_nonneg (Finset.mem_Ioo.1 hi).2) le_rfl).union
    (Finset.isCompact_biUnion _ fun _ _ => isCompact_cbox _ _)).union ((h.fill i hi).conn₂.isCompact_outer (isCompact_cbox _ _))

theorem isCompact_leftP (h : IsSkel D E S) {i : ℕ} (hi : i ∈ Finset.Ioo 0 S.n) : IsCompact (S.leftP i) :=
  ((h.isCompact_left hi).union ((h.fill i hi).conn₁.isCompact_mid (isCompact_cbox _ _))).union
    ((h.fill i hi).conn₁.isCompact_inner (isCompact_cbox _ _))

theorem isCompact_rightP (h : IsSkel D E S) {i : ℕ} (hi : i ∈ Finset.Ioo 0 S.n) : IsCompact (S.rightP i) :=
  ((h.isCompact_right hi).union ((h.fill i hi).conn₂.isCompact_mid (isCompact_cbox _ _))).union
    ((h.fill i hi).conn₂.isCompact_inner (isCompact_cbox _ _))

theorem isCompact_marks (h : IsSkel D E S) : IsCompact S.marks := Finset.isCompact_biUnion _ fun _ hi => h.isCompact_mark hi

theorem isCompact_core (h : IsSkel D E S) (r : ℝ) : IsCompact (S.core r) :=
  (Finset.isCompact_biUnion _ fun k hk => h.cells.isCompact_image (h.cells.rp_nonneg (Finset.mem_range.1 hk))
    (h.cells.rm_le (Nat.succ_pos k) (Finset.mem_range.1 hk))).union (Finset.isCompact_biUnion _ fun i hi =>
      (isCompact_supNhd ((h.fill i hi).conn₁.isCompact_all (isCompact_cbox _ _)) r).union
        (isCompact_supNhd ((h.fill i hi).conn₂.isCompact_all (isCompact_cbox _ _)) r))

/-! ### Position in the shell -/

theorem shell_near {x y : Space d} {r a b a' b' : ℝ} (h : x ∈ cbox y r) (hy : y ∈ cbox (0 : Space d) a \ obox 0 b) (ha : a + r ≤ a') (hb : b' + r ≤ b) :
    x ∈ cbox (0 : Space d) a' \ obox 0 b' :=
  ⟨cbox_le (cbox_trans h hy.1) (by linarith), notMem_obox_of_near h hy.2 hb⟩

theorem cell_shell (h : IsCells S) {i : ℕ} (hi : i ≤ S.n) : S.cell i ⊆ cbox (0 : Space d) 6.0625 \ obox 0 4.9375 := fun _ hx =>
  shell_near (cbox_le hx h.rho_le) (h.maps (h.r_mem hi)) (by norm_num) (by norm_num)

theorem mark_sub_cell (h : IsSkel D E S) {i : ℕ} (hi : i ∈ Finset.Ioo 0 S.n) : S.mark i ⊆ S.cell i :=
  fun _ hx => HigherDimLFPP.DGZ.obox_subset_cbox _ _ ((h.fill i hi).maps hx)

theorem network_shell (h : IsSkel D E S) {r : ℝ} (hr : r ≤ S.ϱ) : S.core r ∪ S.marks ⊆ cbox (0 : Space d) 6.125 \ obox 0 4.875 := by
  have hN : ∀ s ∈ Icc 0 S.lN, S.N s ∈ cbox (0 : Space d) 6.125 \ obox 0 4.875 := fun s hs =>
    ⟨cbox_le (h.cells.maps hs).1 (by norm_num), fun h' => (h.cells.maps hs).2 (obox_mono (by norm_num) h')⟩
  have hc : ∀ i ∈ Finset.Ioo 0 S.n, supNhd (S.cell i) r ⊆ cbox (0 : Space d) 6.125 \ obox 0 4.875 := fun i hi x ⟨y, hy, hxy⟩ =>
    shell_near (cbox_le hxy (hr.trans h.cells.rho_le)) (cell_shell h.cells (Finset.mem_Ioo.1 hi).2.le hy) (by norm_num) (by norm_num)
  rintro x ((hx | hx) | hx)
  · obtain ⟨k, hk, s, hs, rfl⟩ := mem_iUnion₂.1 hx
    exact hN s (h.cells.arc_sub (Finset.mem_range.1 hk) hs)
  · obtain ⟨i, hi, hx | hx⟩ := mem_iUnion₂.1 hx
    exacts [hc i hi (supNhd_mono (h.fill i hi).conn₁.sub le_rfl hx), hc i hi (supNhd_mono (h.fill i hi).conn₂.sub le_rfl hx)]
  · obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
    have h1 := cell_shell h.cells (Finset.mem_Ioo.1 hi).2.le (h.mark_sub_cell hi hx)
    exact ⟨cbox_le h1.1 (by norm_num), fun h' => h1.2 (obox_mono (by norm_num) h')⟩

/-! ### The network at a cell -/

theorem cell_sub_left {S : Skel d} {i k : ℕ} (h0 : 0 < k) (hk : k < i) : S.cell k ⊆ S.left i := fun _ hx =>
  Or.inl (Or.inr (mem_iUnion₂.2 ⟨k, Finset.mem_Ioo.2 ⟨h0, hk⟩, hx⟩))

theorem cell_sub_right {S : Skel d} {i k : ℕ} (hk : i < k) (hn : k < S.n) : S.cell k ⊆ S.right i := fun _ hx =>
  Or.inl (Or.inr (mem_iUnion₂.2 ⟨k, Finset.mem_Ioo.2 ⟨hk, hn⟩, hx⟩))

theorem left_sub (S : Skel d) (i : ℕ) : S.left i ⊆ S.leftP i := fun _ hx => Or.inl (Or.inl hx)
theorem right_sub (S : Skel d) (i : ℕ) : S.right i ⊆ S.rightP i := fun _ hx => Or.inl (Or.inl hx)

theorem all₁_sub (h : IsSkel D E S) {i : ℕ} (hi : i ∈ Finset.Ioo 0 S.n) : (S.c₁ i).all ⊆ S.leftP i := by
  rw [Conn.all_eq _ (h.fill i hi).conn₁.len_pos]
  rintro x ((hx | hx) | hx)
  exacts [Or.inl (Or.inl (Or.inr hx)), Or.inl (Or.inr hx), Or.inr hx]

theorem all₂_sub (h : IsSkel D E S) {i : ℕ} (hi : i ∈ Finset.Ioo 0 S.n) : (S.c₂ i).all ⊆ S.rightP i := by
  rw [Conn.all_eq _ (h.fill i hi).conn₂.len_pos]
  rintro x ((hx | hx) | hx)
  exacts [Or.inl (Or.inl (Or.inr hx)), Or.inl (Or.inr hx), Or.inr hx]

theorem arc_side (h : IsCells S) {i k : ℕ} (hi : i ∈ Finset.Ioo 0 S.n) (hk : k < S.n) :
    (k < i → S.arc k ⊆ S.left i) ∧ (i ≤ k → S.arc k ⊆ S.right i) := by
  obtain ⟨h0, hn⟩ := Finset.mem_Ioo.1 hi
  constructor
  · rintro hki _ ⟨s, hs, rfl⟩
    exact Or.inl (Or.inl ⟨s, ⟨(h.rp_nonneg hk).trans hs.1, hs.2.trans (h.rm_mono (Nat.succ_pos k) hki hn.le)⟩, rfl⟩)
  · rintro hki _ ⟨s, hs, rfl⟩
    exact Or.inl (Or.inl ⟨s, ⟨(h.rp_mono hki hk).trans hs.1, hs.2.trans (h.rm_le (Nat.succ_pos k) hk)⟩, rfl⟩)

/-- Every point of the network is near the part before the mark `i`, on the mark, or near the part after it. -/
theorem cover (h : IsSkel D E S) {i : ℕ} (hi : i ∈ Finset.Ioo 0 S.n) {r : ℝ} (hr : 0 ≤ r) {q : Space d} (hq : q ∈ S.core r ∪ S.marks) :
    q ∈ supNhd (S.leftP i) r ∨ q ∈ S.mark i ∨ q ∈ supNhd (S.rightP i) r := by
  have hside : ∀ k ∈ Finset.Ioo 0 S.n, k ≠ i → ∀ x ∈ supNhd (S.cell k) r, x ∈ supNhd (S.leftP i) r ∨ x ∈ S.mark i ∨ x ∈ supNhd (S.rightP i) r := by
    intro k hk hki x hx
    rcases lt_or_gt_of_ne hki with hlt | hlt
    · exact Or.inl (supNhd_mono ((cell_sub_left (Finset.mem_Ioo.1 hk).1 hlt).trans (left_sub S i)) le_rfl hx)
    · exact Or.inr (Or.inr (supNhd_mono ((cell_sub_right hlt (Finset.mem_Ioo.1 hk).2).trans (right_sub S i)) le_rfl hx))
  rcases hq with (hq | hq) | hq
  · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 hq
    have h1 := arc_side h.cells hi (Finset.mem_range.1 hk)
    rcases lt_or_ge k i with hki | hki
    · exact Or.inl (mem_supNhd_self hr (left_sub S i (h1.1 hki hx)))
    · exact Or.inr (Or.inr (mem_supNhd_self hr (right_sub S i (h1.2 hki hx))))
  · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 hq
    by_cases hki : k = i
    · subst hki
      rcases hx with hx | hx
      exacts [Or.inl (supNhd_mono (h.all₁_sub hk) le_rfl hx), Or.inr (Or.inr (supNhd_mono (h.all₂_sub hk) le_rfl hx))]
    · exact hside k hk hki q (hx.elim (fun hx => supNhd_mono (h.fill k hk).conn₁.sub le_rfl hx) fun hx => supNhd_mono (h.fill k hk).conn₂.sub le_rfl hx)
  · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 hq
    by_cases hki : k = i
    · subst hki; exact Or.inr (Or.inl hx)
    · exact hside k hk hki q (mem_supNhd_self hr (h.mark_sub_cell hk hx))

end IsSkel

end NonposCharge.Proofs.Bind
