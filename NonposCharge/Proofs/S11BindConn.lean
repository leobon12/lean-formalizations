import NonposCharge.Proofs.S11BindSteps
import NonposCharge.Proofs.S11BindThin
import NonposCharge.Proofs.S11BindConst

/-!
# `prop:binding`: Step 3, the two connectors in a cell (`Step03`)
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox isOpen_obox isClosed_cbox convex_obox)
open HigherDimLQGMetric.DGZ

namespace NonposCharge.Proofs.Bind

variable {d : ℕ}

theorem convex_cube (z : Space d) (r : ℝ) : Convex ℝ (cbox z r) := by
  intro x hx y hy a b ha hb hab i
  have e : (a • x + b • y) i - z i = a * (x i - z i) + b * (y i - z i) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (z i) * hab
  have e2 : r = a * r + b * r := by rw [← add_mul, hab, one_mul]
  rw [e, e2]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · rw [abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left (hx i) ha
  · rw [abs_of_nonneg hb]; exact mul_le_mul_of_nonneg_left (hy i) hb

theorem Conn.continuous_pt (c : Conn d) : Continuous c.pt := by
  unfold Conn.pt
  refine continuous_const.add ?_
  have h : (fun t : ℝ => (EuclideanSpace.single c.i₀ (c.sg * t) : Space d)) = fun t => (c.sg * t) • (EuclideanSpace.single c.i₀ (1 : ℝ) : Space d) := by
    ext t j; by_cases hj : j = c.i₀ <;> simp [hj]
  rw [h]
  fun_prop

theorem Conn.seg_eq_image (c : Conn d) (hs : c.sg = 1 ∨ c.sg = -1) (α β : ℝ) : c.seg α β = c.pt '' Icc α β := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨c.zeta x, h2, PiLp.ext fun i => ?_⟩
    by_cases hi : i = c.i₀
    · subst hi
      have : c.sg * (c.sg * (x c.i₀ - c.v c.i₀)) = x c.i₀ - c.v c.i₀ := by rcases hs with h | h <;> rw [h] <;> ring
      simp [Conn.pt, Conn.zeta, this]
    · simp [Conn.pt, hi, h1 i hi]
  · rintro ⟨t, ht, rfl⟩
    exact c.pt_mem_seg hs ht

theorem Conn.pt_inj (c : Conn d) (hs : c.sg = 1 ∨ c.sg = -1) : Function.Injective c.pt := fun s t h => by
  rw [← c.zeta_pt hs s, ← c.zeta_pt hs t, h]

theorem Conn.thin_seg (c : Conn d) (hs : c.sg = 1 ∨ c.sg = -1) (α β : ℝ) : Thin (c.seg α β) := by
  rw [c.seg_eq_image hs]; exact Thin.of_arc c.continuous_pt.continuousOn (c.pt_inj hs).injOn

theorem Conn.isConnected_seg (c : Conn d) (hs : c.sg = 1 ∨ c.sg = -1) {α β : ℝ} (h : α ≤ β) : IsConnected (c.seg α β) := by
  rw [c.seg_eq_image hs]; exact (isConnected_Icc h).image _ c.continuous_pt.continuousOn

/-- The beginning of a connector at a boundary point `p` of the cell: a segment along an axis, then the segment to a point `m` in the open cell. -/
structure Start (z : Space d) (ϱ δ : ℝ) (p : Space d) (c : Conn d) (m : Space d) : Prop where
  sg : c.sg = 1 ∨ c.sg = -1
  len : 0 < c.len
  start : p ∈ c.seg (-c.len) (-c.len)
  m_mem : m ∈ obox z ϱ
  m_zeta : 2 * c.len < c.zeta m
  tail : ∀ x ∈ segment ℝ (c.pt (2 * c.len)) m, 2 * c.len ≤ c.zeta x
  sub : c.seg (-c.len) (2 * c.len) ∪ segment ℝ (c.pt (2 * c.len)) m ⊆ cbox z ϱ
  near : c.seg (-c.len) (2 * c.len) ∪ segment ℝ (c.pt (2 * c.len)) m ⊆ cbox p δ

theorem exists_start {z p : Space d} {ϱ δ : ℝ} (hϱ : 0 < ϱ) (hδ : 0 < δ) (hp : p ∈ lsph z ϱ) : ∃ (c : Conn d) (m : Space d), Start z ϱ δ p c m := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, ϱ ≤ |p i - z i| := by
    by_contra h'; push Not at h'; exact hp.2 h'
  have hi₀' : |p i₀ - z i₀| = ϱ := le_antisymm (hp.1 i₀) hi₀
  obtain ⟨s, hs, hsz⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ z i₀ = p i₀ + s * ϱ := by
    rcases abs_cases (p i₀ - z i₀) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsa : ∀ u : ℝ, |s * u| = |u| := fun u => by rcases hs with rfl | rfl <;> simp
  set len := min (ϱ / 6) (δ / 6) with hlen
  have hl0 : 0 < len := lt_min (by linarith) (by linarith)
  have hl1 : len ≤ ϱ / 6 := min_le_left _ _
  have hl2 : len ≤ δ / 6 := min_le_right _ _
  set τ := min (1 / 2) (δ / (2 * ϱ)) with hτ
  have hτ0 : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ1 : τ ≤ 1 / 2 := min_le_left _ _
  have hτ2 : τ * ϱ ≤ δ / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (δ / (2 * ϱ))) hϱ.le
    have e : δ / (2 * ϱ) * ϱ = δ / 2 := by field_simp
    linarith
  set c : Conn d := ⟨p + EuclideanSpace.single i₀ (s * len), i₀, s, len, ∅⟩ with hc
  set q := c.pt (2 * len) with hq
  have hpt : ∀ t, ∀ i, c.pt t i = if i = i₀ then p i₀ + s * (len + t) else p i := fun t i => by
    by_cases hi : i = i₀
    · subst hi; simp [Conn.pt, hc]; ring
    · simp [Conn.pt, hc, hi]
  have hzeta : ∀ x : Space d, c.zeta x = s * (x i₀ - p i₀) - len := fun x => by
    have : c.zeta x = s * (x i₀ - (p i₀ + s * len)) := by simp [Conn.zeta, hc]
    rw [this]; linear_combination (-len) * hss
  have hptz : ∀ t ∈ Icc (-len) (2 * len), c.pt t ∈ cbox z ϱ ∩ cbox p (δ / 2) := fun t ht => by
    have h0 : 0 ≤ len + t := by linarith [ht.1]
    have h3 : len + t ≤ 3 * len := by linarith [ht.2]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [hpt]; split_ifs with hi
      · rw [hi]
        have e : p i₀ + s * (len + t) - z i₀ = s * (len + t - ϱ) := by rw [hsz]; ring
        rw [e, hsa, abs_le]; constructor <;> linarith
      · exact hp.1 i
    · rw [hpt]; split_ifs with hi
      · rw [hi, add_sub_cancel_left, hsa, abs_of_nonneg h0]; linarith
      · simp; linarith
  have hqm := hptz (2 * len) ⟨by linarith, le_rfl⟩
  set m := AffineMap.lineMap q z τ with hm
  have hline : ∀ u : ℝ, ∀ i, (AffineMap.lineMap q z u : Space d) i = q i + u * (z i - q i) := fun u i => by
    simp [AffineMap.lineMap_apply, add_comm]
  have hseg : ∀ x ∈ segment ℝ q m, ∃ u ∈ Icc 0 τ, x = AffineMap.lineMap q z u := by
    intro x hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    refine ⟨v * τ, ⟨mul_nonneg hv.1 hτ0.le, by have := mul_le_mul_of_nonneg_right hv.2 hτ0.le; linarith⟩, PiLp.ext fun i => ?_⟩
    have e : (AffineMap.lineMap q m v : Space d) i = q i + v * (m i - q i) := by simp [AffineMap.lineMap_apply, add_comm]
    rw [e, hline, hline]; ring
  have hqi : q i₀ = p i₀ + s * (3 * len) := by rw [hq, hpt, ite_eq_left rfl]; ring
  have hzl : ∀ u : ℝ, c.zeta (AffineMap.lineMap q z u) = 2 * len + u * (ϱ - 3 * len) := fun u => by
    rw [hzeta, hline, hqi, hsz]; linear_combination (3 * len + u * (ϱ - 3 * len)) * hss
  have hzp : 0 < ϱ - 3 * len := by linarith
  have hlz : ∀ u ∈ Icc 0 τ, ∀ i, |(AffineMap.lineMap q z u : Space d) i - z i| ≤ (1 - u) * ϱ := fun u hu i => by
    have e : (AffineMap.lineMap q z u : Space d) i - z i = (1 - u) * (q i - z i) := by rw [hline]; ring
    rw [e, abs_mul, abs_of_nonneg (by linarith [hu.2])]
    exact mul_le_mul_of_nonneg_left (hqm.1 i) (by linarith [hu.2])
  refine ⟨c, m, hs, hl0, ?_, fun i => (hlz τ ⟨hτ0.le, le_rfl⟩ i).trans_lt (by linarith [mul_pos hτ0 hϱ]), ?_, ?_, ?_, ?_⟩
  · exact ⟨fun i hi => by have : i ≠ i₀ := hi; simp [hc, this], by rw [hzeta]; simp [hc]⟩
  · rw [hm, hzl]; have := mul_pos hτ0 hzp; change 2 * len < _; linarith
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := hseg x hx
    rw [hzl]; have := mul_nonneg hu.1 hzp.le; change 2 * len ≤ _; linarith
  · rintro x (hx | hx)
    · rw [c.seg_eq_image hs] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact (hptz t ht).1
    · obtain ⟨u, hu, rfl⟩ := hseg x hx
      exact fun i => (hlz u hu i).trans (by linarith [mul_nonneg hu.1 hϱ.le])
  · rintro x (hx | hx)
    · rw [c.seg_eq_image hs] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact cbox_le (hptz t ht).2 (by linarith)
    · obtain ⟨u, hu, rfl⟩ := hseg x hx
      refine cbox_le (cbox_trans (r := δ / 2) (fun i => ?_) hqm.2) (by linarith)
      have e : (AffineMap.lineMap q z u : Space d) i - q i = u * (z i - q i) := by rw [hline]; ring
      rw [e, abs_mul, abs_of_nonneg hu.1, abs_sub_comm]
      exact ((mul_le_mul_of_nonneg_left (hqm.1 i) hu.1).trans (mul_le_mul_of_nonneg_right hu.2 hϱ.le)).trans hτ2

/-- the connector with the rest `R` -/
def Conn.withRest (c : Conn d) (R : Set (Space d)) : Conn d := { c with rest := R }

/-- The end of a connector: a finite union of segments from `m` to the small cube at `w`, which avoids the finite union of arcs `Th` and the cube at `w'`. -/
theorem exists_end (hd : 3 ≤ d) {z p m w w' : Space d} {ϱ δ r : ℝ} {c : Conn d} (hc : Start z ϱ δ p c m) (hr : 0 < r) (hw : cbox w r ⊆ obox z ϱ)
    (hw' : cbox w' r ⊆ obox z ϱ) (hww : Disjoint (cbox w r) (cbox w' r)) {Th : Set (Space d)} (hTh : Thin Th)
    (hseg : c.seg (-c.len) (2 * c.len) ⊆ Th) (hm : m ∉ Th) (hmw : m ∉ cbox w' (r / 2)) (hsw : Disjoint (c.seg (-c.len) (2 * c.len)) (cbox w (r / 2))) :
    ∃ K : Set (Space d), Thin K ∧ Disjoint K Th ∧ Disjoint K (cbox w' (r / 2)) ∧
      IsConn (c.withRest (segment ℝ (c.pt (2 * c.len)) m ∪ K ∪ cbox w (r / 2))) (cbox z ϱ) p (cbox w (r / 2)) := by
  have hO : IsOpen (obox z ϱ \ cbox w' (r / 2)) := (isOpen_obox _ _).sdiff (isClosed_cbox _ _)
  have hOc : IsConnected (obox z ϱ \ cbox w' (r / 2)) := isConnected_obox_sdiff hd (by linarith) (by linarith : r / 2 < r) hw'
  obtain ⟨hWc, hWo⟩ := hTh.sdiff hd hO hOc
  obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := hTh.exists_notMem hd (hO.inter (isOpen_obox w (r / 2)))
    ⟨w, ⟨hw (self_mem_cbox w hr.le), fun h' => Set.disjoint_left.1 hww (self_mem_cbox w hr.le) (cbox_le h' (by linarith))⟩, fun i => by simpa using by linarith⟩
  obtain ⟨K, hK, hKc, hKW, hmK, htK⟩ := exists_thin_join hWo hWc.isPreconnected (x := m) (y := t) ⟨⟨hc.m_mem, hmw⟩, hm⟩ ⟨ht1, ht3⟩
  have hKT : Disjoint K Th := Set.disjoint_left.2 fun x hx => (hKW hx).2
  refine ⟨K, hK, hKT, Set.disjoint_left.2 fun x hx => (hKW hx).1.2, hc.sg, hc.len, hc.start, ?_, ?_, ?_, ?_, fun x hx => Or.inr hx⟩
  · exact (((Thin.segment _ _).isCompact).union hK.isCompact).union (isCompact_cbox _ _)
  · rintro x ((hx | hx) | hx) hx'
    · exact hc.tail x hx
    · exact (Set.disjoint_left.1 hKT hx (hseg hx')).elim
    · exact (Set.disjoint_left.1 hsw hx' hx).elim
  · have h1 : IsConnected (c.seg (-c.len) (2 * c.len)) := c.isConnected_seg hc.sg (by linarith [hc.len])
    have h2 : IsConnected (segment ℝ (c.pt (2 * c.len)) m) := (convex_segment _ _).isConnected ⟨m, right_mem_segment ℝ _ _⟩
    have h3 : IsConnected (cbox w (r / 2)) := (convex_cube _ _).isConnected ⟨w, self_mem_cbox w (by linarith)⟩
    refine h1.union ⟨c.pt (2 * c.len), c.pt_mem_seg hc.sg ⟨by have := hc.len; change -c.len ≤ _; linarith, le_rfl⟩, Or.inl (Or.inl (left_mem_segment ℝ _ _))⟩ ?_
    exact (h2.union ⟨m, right_mem_segment ℝ _ _, hmK⟩ hKc).union ⟨t, Or.inr htK, HigherDimLFPP.DGZ.obox_subset_cbox _ _ ht2⟩ h3
  · rintro x (hx | (hx | hx) | hx)
    · exact hc.sub (Or.inl hx)
    · exact hc.sub (Or.inr hx)
    · exact HigherDimLFPP.DGZ.obox_subset_cbox _ _ (hKW hx).1.1
    · exact HigherDimLFPP.DGZ.obox_subset_cbox _ _ (hw (cbox_le hx (by linarith)))

theorem exists_cbox_disj {C : Set (Space d)} (hC : IsClosed C) {p : Space d} (hp : p ∉ C) : ∃ δ : ℝ, 0 < δ ∧ Disjoint (cbox p δ) C := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hC.isOpen_compl p hp
  refine ⟨ε / (2 * (d + 1)), by positivity, Set.disjoint_left.2 fun x hx => hb ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have h1 := norm_sub_le_of_forall_abs_le (x := x) (y := p) hx
  have h2 : Real.sqrt d ≤ d + 1 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]⟩
  have h3 : (d + 1 : ℝ) * (ε / (2 * (d + 1))) = ε / 2 := by field_simp
  have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ ε / (2 * (d + 1 : ℝ)) by positivity)
  linarith

theorem step03 : Step03 := by
  intro d hd z ϱ hϱ p₁ hp₁ p₂ hp₂ hpp J a b r hab hJc hJi hJm hr hdis hw₁ hw₂
  set Ja := J '' Icc a b with hJa
  have hJT : Thin Ja := Thin.of_arc hJc hJi
  have hClosed : IsClosed (Ja ∪ cbox (J a) r ∪ cbox (J b) r) := (hJT.isCompact.isClosed.union (isClosed_cbox _ _)).union (isClosed_cbox _ _)
  have hCsub : Ja ∪ cbox (J a) r ∪ cbox (J b) r ⊆ obox z ϱ := union_subset (union_subset (image_subset_iff.2 hJm) hw₁) hw₂
  obtain ⟨δ₁, hδ₁, hd₁⟩ := exists_cbox_disj hClosed fun h => hp₁.2 (hCsub h)
  obtain ⟨δ₂, hδ₂, hd₂⟩ := exists_cbox_disj hClosed fun h => hp₂.2 (hCsub h)
  obtain ⟨δ₃, hδ₃, hd₃⟩ := exists_notMem_obox hpp
  set δ := min (min δ₁ δ₂) (δ₃ / 3) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by linarith)
  have k1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : δ ≤ δ₃ / 3 := min_le_right _ _
  obtain ⟨c₁, m₁, hc₁⟩ := exists_start hϱ hδ hp₁
  obtain ⟨c₂, m₂, hc₂⟩ := exists_start hϱ hδ hp₂
  set s₁ := c₁.seg (-c₁.len) (2 * c₁.len) with hs₁
  set s₂ := c₂.seg (-c₂.len) (2 * c₂.len) with hs₂
  set t₁ := segment ℝ (c₁.pt (2 * c₁.len)) m₁ with ht₁
  set t₂ := segment ℝ (c₂.pt (2 * c₂.len)) m₂ with ht₂
  have f1 : ∀ x ∈ s₁ ∪ t₁, x ∉ Ja ∧ x ∉ cbox (J a) (r / 2) ∧ x ∉ cbox (J b) (r / 2) := fun x hx => by
    have h1 := Set.disjoint_left.1 hd₁ (cbox_le (hc₁.near hx) k1)
    exact ⟨fun h => h1 (Or.inl (Or.inl h)), fun h => h1 (Or.inl (Or.inr (cbox_le h (by linarith)))), fun h => h1 (Or.inr (cbox_le h (by linarith)))⟩
  have f2 : ∀ x ∈ s₂ ∪ t₂, x ∉ Ja ∧ x ∉ cbox (J a) (r / 2) ∧ x ∉ cbox (J b) (r / 2) := fun x hx => by
    have h1 := Set.disjoint_left.1 hd₂ (cbox_le (hc₂.near hx) k2)
    exact ⟨fun h => h1 (Or.inl (Or.inl h)), fun h => h1 (Or.inl (Or.inr (cbox_le h (by linarith)))), fun h => h1 (Or.inr (cbox_le h (by linarith)))⟩
  have f3 : ∀ x ∈ s₁ ∪ t₁, x ∉ s₂ ∪ t₂ := fun x hx hx' =>
    hd₃ (cbox_subset_obox (by linarith : δ + δ < δ₃) (cbox_trans (cbox_symm (hc₂.near hx')) (hc₁.near hx)))
  have m1 : m₁ ∈ t₁ := right_mem_segment ℝ _ _
  have m2 : m₂ ∈ t₂ := right_mem_segment ℝ _ _
  have n1 : m₁ ∉ s₁ := fun h => absurd h.2.2 (not_le.2 hc₁.m_zeta)
  have n2 : m₂ ∉ s₂ := fun h => absurd h.2.2 (not_le.2 hc₂.m_zeta)
  have ths₁ : Thin s₁ := c₁.thin_seg hc₁.sg _ _
  have ths₂ : Thin s₂ := c₂.thin_seg hc₂.sg _ _
  obtain ⟨K₁, hK₁, g1, g2, hC₁⟩ := exists_end hd hc₁ hr hw₁ hw₂ hdis (Th := Ja ∪ s₁ ∪ (s₂ ∪ t₂)) ((hJT.union ths₁).union (ths₂.union (Thin.segment _ _)))
    (fun x hx => Or.inl (Or.inr hx)) (by
      rintro ((h | h) | h)
      exacts [(f1 _ (Or.inr m1)).1 h, n1 h, f3 _ (Or.inr m1) h]) (f1 _ (Or.inr m1)).2.2 (Set.disjoint_left.2 fun x hx => (f1 x (Or.inl hx)).2.1)
  have g1' := Set.disjoint_left.1 g1
  obtain ⟨K₂, hK₂, g3, g4, hC₂⟩ := exists_end hd hc₂ hr hw₂ hw₁ hdis.symm (Th := Ja ∪ s₂ ∪ (s₁ ∪ t₁ ∪ K₁)) ((hJT.union ths₂).union ((ths₁.union (Thin.segment _ _)).union hK₁))
    (fun x hx => Or.inl (Or.inr hx)) (by
      rintro ((h | h) | h | h)
      exacts [(f2 _ (Or.inr m2)).1 h, n2 h, f3 _ h (Or.inr m2), g1' h (Or.inr (Or.inr m2))]) (f2 _ (Or.inr m2)).2.1
      (Set.disjoint_left.2 fun x hx => (f2 x (Or.inl hx)).2.2)
  have g3' := Set.disjoint_left.1 g3
  refine ⟨_, _, hC₁, hC₂, ?_, ?_, Set.disjoint_left.2 fun x hx => (f1 x (Or.inl hx)).1, Set.disjoint_left.2 fun x hx => (f2 x (Or.inl hx)).1, ?_⟩
  · rintro x (hx | (hx | hx) | hx) hxJ
    exacts [((f1 x (Or.inl hx)).1 hxJ).elim, ((f1 x (Or.inr hx)).1 hxJ).elim, (g1' hx (Or.inl (Or.inl hxJ))).elim, hx]
  · rintro x (hx | (hx | hx) | hx) hxJ
    exacts [((f2 x (Or.inl hx)).1 hxJ).elim, ((f2 x (Or.inr hx)).1 hxJ).elim, (g3' hx (Or.inl (Or.inl hxJ))).elim, hx]
  · refine Set.disjoint_left.2 ?_
    have hb : ∀ x ∈ cbox (J a) (r / 2), x ∉ cbox (J b) (r / 2) := fun x h h' =>
      Set.disjoint_left.1 hdis (cbox_le h (by linarith)) (cbox_le h' (by linarith))
    rintro x (hx | (hx | hx) | hx) (hy | (hy | hy) | hy)
    exacts [f3 x (Or.inl hx) (Or.inl hy), f3 x (Or.inl hx) (Or.inr hy), g3' hy (Or.inr (Or.inl (Or.inl hx))), (f1 x (Or.inl hx)).2.2 hy,
      f3 x (Or.inr hx) (Or.inl hy), f3 x (Or.inr hx) (Or.inr hy), g3' hy (Or.inr (Or.inl (Or.inr hx))), (f1 x (Or.inr hx)).2.2 hy,
      g1' hx (Or.inr (Or.inl hy)), g1' hx (Or.inr (Or.inr hy)), g3' hy (Or.inr (Or.inr hx)), Set.disjoint_left.1 g2 hx hy,
      (f2 x (Or.inl hy)).2.1 hx, (f2 x (Or.inr hy)).2.1 hx, Set.disjoint_left.1 g4 hy hx, hb x hx hy]

end NonposCharge.Proofs.Bind
