import NonposCharge.Proofs.S11BindSteps
import NonposCharge.Proofs.S11BindGeom

/-!
# `prop:binding`: Step 4 (i), all small tube radii are admissible (`Step04`)
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox isOpen_obox isClosed_cbox)
open HigherDimLQGMetric.DGZ

namespace NonposCharge.Proofs.Bind

variable {d : ℕ}

theorem infDist_le_of_supNhd {T : Set (Space d)} {x : Space d} {r : ℝ} (h : x ∈ supNhd T r) : Metric.infDist x T ≤ Real.sqrt d * r := by
  obtain ⟨y, hy, hxy⟩ := h
  exact (Metric.infDist_le_dist_of_mem hy).trans (by rw [dist_eq_norm]; exact norm_sub_le_of_forall_abs_le hxy)

/-- Neighborhoods of two compact sets meet only near the intersection. -/
theorem eventually_inter {A B U : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (hU : IsOpen U) (h : A ∩ B ⊆ U) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), supNhd A (k * h) ∩ supNhd B (k * h) ⊆ U := by
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ (supNhd A k ∩ supNhd B k) \ U, m ≤ Metric.infDist x A + Metric.infDist x B := by
    have hC : IsCompact ((supNhd A k ∩ supNhd B k) \ U) := ((isCompact_supNhd hA k).inter (isCompact_supNhd hB k)).diff hU
    rcases ((supNhd A k ∩ supNhd B k) \ U).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun x hx => absurd hx (h0 ▸ notMem_empty x)⟩
    obtain ⟨x, hx, hmin⟩ := hC.exists_isMinOn h0 ((Metric.continuous_infDist_pt A).add (Metric.continuous_infDist_pt B)).continuousOn
    refine ⟨_, ?_, fun y hy => hmin hy⟩
    refine lt_of_le_of_ne (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg) fun h' => hx.2 (h ?_)
    change 0 = Metric.infDist x A + Metric.infDist x B at h'
    have h1 := Metric.infDist_nonneg (x := x) (s := A)
    have h2 := Metric.infDist_nonneg (x := x) (s := B)
    obtain ⟨a, ha, _⟩ := hx.1.1
    obtain ⟨b, hb, _⟩ := hx.1.2
    exact ⟨(hA.isClosed.mem_iff_infDist_zero ⟨a, ha⟩).2 (by linarith), (hB.isClosed.mem_iff_infDist_zero ⟨b, hb⟩).2 (by linarith)⟩
  have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hδ : 0 < min 1 (m / (2 * k * (Real.sqrt d + 1))) := lt_min one_pos (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht x hx
  by_contra hxU
  have ht1 : t < 1 := ht.2.trans_le (min_le_left _ _)
  have ht2 : t < m / (2 * k * (Real.sqrt d + 1)) := ht.2.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at ht2
  have h1 := hmin x ⟨⟨supNhd_mono subset_rfl (by nlinarith) hx.1, supNhd_mono subset_rfl (by nlinarith) hx.2⟩, hxU⟩
  have h2 := infDist_le_of_supNhd hx.1
  have h3 := infDist_le_of_supNhd hx.2
  have h4 : 0 < k * t := mul_pos hk ht.1
  linarith

theorem eventually_disj {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (h : Disjoint A B) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), Disjoint (supNhd A (k * h)) (supNhd B (k * h)) :=
  (eventually_inter hA hB isOpen_empty h.inter_eq.subset hk).mono fun _ h => Set.disjoint_iff.2 h

theorem Conn.zeta_near (c : Conn d) (hs : c.sg = 1 ∨ c.sg = -1) {p q : Space d} {r : ℝ} (h : q ∈ obox p r) : |c.zeta q - c.zeta p| < r := by
  have e : c.zeta q - c.zeta p = c.sg * (q c.i₀ - p c.i₀) := by unfold Conn.zeta; ring
  rw [e]
  have h1 : |q c.i₀ - p c.i₀| < r := h c.i₀
  rcases hs with h' | h' <;> rw [h']
  · rwa [one_mul]
  · rwa [neg_one_mul, abs_neg]

/-- One side of a mark: `A'` is the part of the network before the cell. -/
theorem eventually_side {c : Conn d} {Q B A' J O : Set (Space d)} {p : Space d} (hc : IsConn c Q p B) (hQ : IsCompact Q) (hA' : IsCompact A')
    (hJ : IsCompact J) (hO : IsCompact O) (h1 : ∀ x ∈ A', x ∈ Q → x = p) (h2 : Disjoint A' J) (h3 : Disjoint (c.seg (-c.len) (2 * c.len)) J)
    (h4 : Disjoint (A' ∪ c.all) O) (R : ℕ) : ∀ᶠ h in 𝓝[>] (0 : ℝ), SideGeom h R c (A' ∪ c.outer) J O := by
  have hL := hc.len_pos
  have hp : c.zeta p = -c.len := le_antisymm hc.start.2.2 hc.start.2.1
  have hseg : ∀ {α β : ℝ}, -c.len ≤ α → β ≤ 2 * c.len → c.seg α β ⊆ c.seg (-c.len) (2 * c.len) := fun h h' x hx => ⟨hx.1, h.trans hx.2.1, hx.2.2.trans h'⟩
  have ho := hc.isCompact_outer hQ
  have hm := hc.isCompact_mid hQ
  have hi := hc.isCompact_inner hQ
  have hAin : ∀ x ∈ A', x ∈ c.all → c.zeta x = -c.len := fun x hx hx' => by rw [h1 x hx (hc.sub hx'), hp]
  have hinner : ∀ x ∈ c.inner, x ∈ c.seg (-c.len) (2 * c.len) → c.len ≤ c.zeta x := by
    rintro x (hx | hx) hx'
    exacts [hx.2.1, by linarith [hc.sep x hx hx']]
  have k1 : Disjoint (A' ∪ c.outer) c.inner := Set.disjoint_left.2 <| by
    rintro x (hx | hx) hx'
    · have := hAin x hx (hc.inner_sub hx')
      rcases hx' with h | h
      · linarith [h.2.1]
      · have hp' : p ∈ c.rest := h1 x hx (hc.sub (Or.inr h)) ▸ h
        have := hc.sep p hp' (hseg le_rfl (by linarith) hc.start)
        linarith
    · have := hinner x hx' (hseg le_rfl (by linarith) hx)
      linarith [hx.2.2]
  have k2 : Disjoint (A' ∪ c.outer) J := Set.disjoint_union_left.2 ⟨h2, h3.mono_left (hseg le_rfl (by linarith))⟩
  have k3 : Disjoint c.mid J := h3.mono_left (hseg (by linarith) (by linarith))
  have k4 : Disjoint c.mid A' := Set.disjoint_left.2 fun x hx hx' => by linarith [hAin x hx' (hc.mid_sub hx), hx.2.1]
  have k5 : Disjoint c.mid c.rest := Set.disjoint_left.2 fun x hx hx' => by linarith [hc.sep x hx' (hseg (by linarith) (by linarith) hx), hx.2.2]
  have k6 : Disjoint (A' ∪ c.outer ∪ c.mid ∪ c.inner) O := h4.mono_left <| by
    rintro x (((hx | hx) | hx) | hx)
    exacts [Or.inl hx, Or.inr (hc.outer_sub hx), Or.inr (hc.mid_sub hx), Or.inr (hc.inner_sub hx)]
  have hδ : 0 < c.len / (R + 12) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ, eventually_disj (hA'.union ho) hi k1 two_pos, eventually_disj (hA'.union ho) hJ k2 two_pos,
    eventually_disj hm hJ k3 four_pos, eventually_disj hm hA' k4 four_pos, eventually_disj hm hc.compact k5 four_pos,
    eventually_disj (((hA'.union ho).union hm).union hi) hO k6 two_pos] with h g0 g1 g2 g3 g4 g5 g6
  have hh : 0 < h := g0.1
  have hself : ∀ {T : Set (Space d)} {x : Space d}, x ∈ T → x ∈ supNhd T (4 * h) := fun hx => mem_supNhd_self (by linarith) hx
  refine ⟨?_, g1, g2, fun p hp q hq hqp => Set.disjoint_left.1 g3 ⟨p, hp, hqp⟩ (hself hq), fun p hp q hq hqp => ?_, fun p hp q hq hqp => ?_, g6⟩
  · have := g0.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
  · rcases hq with hq | hq
    · exact (Set.disjoint_left.1 g4 ⟨p, hp, HigherDimLFPP.DGZ.obox_subset_cbox _ _ hqp⟩ (hself hq)).elim
    · linarith [(abs_lt.1 (c.zeta_near hc.sg hqp)).1, hq.2.2]
  · rcases hq with hq | hq
    · linarith [(abs_lt.1 (c.zeta_near hc.sg hqp)).2, hq.2.1]
    · exact (Set.disjoint_left.1 g5 ⟨p, hp, HigherDimLFPP.DGZ.obox_subset_cbox _ _ hqp⟩ (hself hq)).elim

/-! ### The position of the parts of the network -/

theorem cells_disj {S : Skel d} (h : IsCells S) {i : ℕ} (hi : i ∈ Finset.Ioo 0 S.n) {T : Finset ℕ} (hT : T ⊆ Finset.Ioo 0 S.n) (hiT : i ∉ T) {x : Space d}
    (hx : x ∈ ⋃ k ∈ T, S.cell k) : x ∉ S.cell i := by
  obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 hx
  exact Set.disjoint_left.1 (h.disj k (hT hk) i hi fun h' => hiT (h' ▸ hk)) hx

theorem step04 : Step04 := by
  intro d hd D E S hS R
  have hC := hS.cells
  have hall : ∀ i ∈ Finset.Ioo 0 S.n, ∀ᶠ h in 𝓝[>] (0 : ℝ), SideGeom h R (S.c₁ i) (S.left i) (S.mark i) (S.rightP i) ∧
      SideGeom h R (S.c₂ i) (S.right i) (S.mark i) (S.leftP i) ∧ supNhd (S.mark i) (2 * h) ∩ supNhd (S.leftP i) (2 * h) ⊆ cbox (S.J i (S.a i)) (S.κ i) ∧
      supNhd (S.mark i) (2 * h) ∩ supNhd (S.rightP i) (2 * h) ⊆ cbox (S.J i (S.b i)) (S.κ i) ∧ supNhd (S.mark i) (2 * h) ⊆ (S.F i : Set (Space d)) := by
    intro i hi
    obtain ⟨hi0, hin⟩ := Finset.mem_Ioo.1 hi
    have hF := hS.fill i hi
    have hQ : IsCompact (S.cell i) := isCompact_cbox _ _
    have hrr : S.rm i < S.rp i := (hC.rm_lt i hi).trans (hC.lt_rp i hi)
    have hrm0 : 0 < S.rm i := hC.rm_pos hi0 hin.le
    have hrpl : S.rp i < S.lN := hC.rp_lt hin
    have t1 : Finset.Ioo 0 i ⊆ Finset.Ioo 0 S.n := Finset.Ioo_subset_Ioo_right hin.le
    have t2 : Finset.Ioo i S.n ⊆ Finset.Ioo 0 S.n := Finset.Ioo_subset_Ioo_left hi0.le
    -- the arc in the cells
    have a1 : ∀ x ∈ S.N '' Icc 0 (S.rm i) ∪ ⋃ k ∈ Finset.Ioo 0 i, S.cell k, x ∈ S.cell i → x = S.N (S.rm i) := by
      rintro x (⟨s, hs, rfl⟩ | hx) hx'
      · rw [le_antisymm hs.2 (hC.time i hi s ⟨hs.1, by linarith [hs.2]⟩ hx').1]
      · exact (cells_disj hC hi t1 (by simp) hx hx').elim
    have a2 : ∀ x ∈ S.N '' Icc (S.rp i) S.lN ∪ ⋃ k ∈ Finset.Ioo i S.n, S.cell k, x ∈ S.cell i → x = S.N (S.rp i) := by
      rintro x (⟨s, hs, rfl⟩ | hx) hx'
      · rw [le_antisymm (hC.time i hi s ⟨by linarith [hs.1], hs.2⟩ hx').2 hs.1]
      · exact (cells_disj hC hi t2 (by simp) hx hx').elim
    have b1 : Disjoint (S.N '' Icc 0 (S.rm i) ∪ ⋃ k ∈ Finset.Ioo 0 i, S.cell k) (S.mark i) := Set.disjoint_left.2 fun x hx hx' =>
      (hC.rm_bd i hi).2 (a1 x hx (hS.mark_sub_cell hi hx') ▸ hF.maps hx')
    have b2 : Disjoint (S.N '' Icc (S.rp i) S.lN ∪ ⋃ k ∈ Finset.Ioo i S.n, S.cell k) (S.mark i) := Set.disjoint_left.2 fun x hx hx' =>
      (hC.rp_bd i hi).2 (a2 x hx (hS.mark_sub_cell hi hx') ▸ hF.maps hx')
    have p1 : S.N (S.rm i) ∈ (S.c₁ i).all := hF.conn₁.outer_sub hF.conn₁.start_mem
    have p2 : S.N (S.rp i) ∈ (S.c₂ i).all := hF.conn₂.outer_sub hF.conn₂.start_mem
    have hLR : Disjoint ((S.N '' Icc 0 (S.rm i) ∪ ⋃ k ∈ Finset.Ioo 0 i, S.cell k) ∪ (S.c₁ i).all)
        ((S.N '' Icc (S.rp i) S.lN ∪ ⋃ k ∈ Finset.Ioo i S.n, S.cell k) ∪ (S.c₂ i).all) := Set.disjoint_left.2 <| by
      rintro x (hx | hx) (hy | hy)
      · rcases hx with ⟨s, hs, rfl⟩ | hx <;> rcases hy with ⟨t, ht, hst⟩ | hy
        · have := hC.inj ⟨by linarith [ht.1], ht.2⟩ ⟨hs.1, by linarith [hs.2]⟩ hst
          linarith [hs.2, ht.1]
        · obtain ⟨k, hk, hy⟩ := mem_iUnion₂.1 hy
          have h1 := (hC.time k (t2 hk) s ⟨hs.1, by linarith [hs.2]⟩ hy).1
          linarith [hs.2, hC.rp_lt_rm (Finset.mem_Ioo.1 hk).1 (Finset.mem_Ioo.1 hk).2.le]
        · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 hx
          rw [← hst] at hx
          have h1 := (hC.time k (t1 hk) t ⟨by linarith [ht.1], ht.2⟩ hx).2
          linarith [ht.1, hC.rp_lt_rm (Finset.mem_Ioo.1 hk).2 hin.le]
        · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 hx
          exact cells_disj hC (t1 hk) t2 (by have := (Finset.mem_Ioo.1 hk).2; simp; omega) hy hx
      · exact Set.disjoint_left.1 hF.disj p1 (a1 x hx (hF.conn₂.sub hy) ▸ hy)
      · exact Set.disjoint_left.1 hF.disj (a2 x hy (hF.conn₁.sub hx) ▸ hx) p2
      · exact Set.disjoint_left.1 hF.disj hx hy
    have eL : S.leftP i = (S.N '' Icc 0 (S.rm i) ∪ ⋃ k ∈ Finset.Ioo 0 i, S.cell k) ∪ (S.c₁ i).all := by
      rw [Conn.all_eq _ hF.conn₁.len_pos]; simp only [Skel.leftP, Skel.left, union_assoc]
    have eR : S.rightP i = (S.N '' Icc (S.rp i) S.lN ∪ ⋃ k ∈ Finset.Ioo i S.n, S.cell k) ∪ (S.c₂ i).all := by
      rw [Conn.all_eq _ hF.conn₂.len_pos]; simp only [Skel.rightP, Skel.right, union_assoc]
    have c1 : IsCompact (S.N '' Icc 0 (S.rm i) ∪ ⋃ k ∈ Finset.Ioo 0 i, S.cell k) :=
      (hC.isCompact_image le_rfl (hrr.le.trans hrpl.le)).union (Finset.isCompact_biUnion _ fun _ _ => isCompact_cbox _ _)
    have c2 : IsCompact (S.N '' Icc (S.rp i) S.lN ∪ ⋃ k ∈ Finset.Ioo i S.n, S.cell k) :=
      (hC.isCompact_image (hrm0.le.trans hrr.le) le_rfl).union (Finset.isCompact_biUnion _ fun _ _ => isCompact_cbox _ _)
    have hmk := hS.isCompact_mark hi
    have hbox : ∀ x : Space d, cbox x (S.κ i / 2) ⊆ obox x (S.κ i) := fun x => cbox_subset_obox (by linarith [hF.kappa])
    have m1 : S.mark i ∩ S.leftP i ⊆ obox (S.J i (S.a i)) (S.κ i) := by
      rw [eL]; rintro x ⟨hx, hx' | hx'⟩
      exacts [(Set.disjoint_left.1 b1 hx' hx).elim, hbox _ (hF.mark₁ x hx' hx)]
    have m2 : S.mark i ∩ S.rightP i ⊆ obox (S.J i (S.b i)) (S.κ i) := by
      rw [eR]; rintro x ⟨hx, hx' | hx'⟩
      exacts [(Set.disjoint_left.1 b2 hx' hx).elim, hbox _ (hF.mark₂ x hx' hx)]
    filter_upwards [eventually_side hF.conn₁ hQ c1 hmk (hS.isCompact_rightP hi) a1 b1 hF.line₁ (eR ▸ hLR) R,
      eventually_side hF.conn₂ hQ c2 hmk (hS.isCompact_leftP hi) a2 b2 hF.line₂ (eL ▸ hLR.symm) R,
      eventually_inter hmk (hS.isCompact_leftP hi) (isOpen_obox _ _) m1 two_pos, eventually_inter hmk (hS.isCompact_rightP hi) (isOpen_obox _ _) m2 two_pos,
      eventually_inter hmk hmk isOpen_interior (inter_subset_left.trans hF.inF) two_pos] with h g1 g2 g3 g4 g5
    exact ⟨g1, g2, g3.trans (HigherDimLFPP.DGZ.obox_subset_cbox _ _), g4.trans (HigherDimLFPP.DGZ.obox_subset_cbox _ _),
      fun x hx => interior_subset (g5 ⟨hx, hx⟩)⟩
  have hpos : 0 < min (1 / 8) S.ϱ := lt_min (by norm_num) hC.rho_pos
  filter_upwards [Ioo_mem_nhdsGT hpos, (Finset.eventually_all _).2 hall] with h g0 g
  exact ⟨g0.1, g0.2.trans_le (min_le_left _ _), g0.2.le.trans (min_le_right _ _), fun i hi => (g i hi).1, fun i hi => (g i hi).2.1, fun i hi => (g i hi).2.2.1,
    fun i hi => (g i hi).2.2.2.1, fun i hi => (g i hi).2.2.2.2⟩

end NonposCharge.Proofs.Bind
