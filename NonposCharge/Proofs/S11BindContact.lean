import NonposCharge.Proofs.S11BindSteps
import NonposCharge.Proofs.S11BindGeom

/-!
# `prop:binding`: exit times, contact with the network (`Step10`), a path which crosses no cell (`Step14`)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox isOpen_obox isClosed_cbox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Bind

variable {d : ℕ}

/-! ### Exit times -/

theorem exists_exit {P : ℝ → Space d} {a b : ℝ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)) {x : Space d} {ϱ : ℝ} (ha : P a ∈ cbox x ϱ)
    (hb : P b ∉ obox x ϱ) : ∃ t ∈ Icc a b, MapsTo P (Icc a t) (cbox x ϱ) ∧ P t ∈ lsph x ϱ := by
  obtain ⟨t, ht, h1, h2⟩ := exists_first hP (isOpen_obox x ϱ).isClosed_compl ⟨b, right_mem_Icc.2 hab, hb⟩
  have h3 : MapsTo P (Icc a t) (cbox x ϱ) := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, Icc_self]; rintro s rfl; exact ha
    · exact mapsTo_Icc_of_Ioo h (hP.mono (Icc_subset_Icc le_rfl ht.2)) (isClosed_cbox _ _) fun s hs =>
        HigherDimLFPP.DGZ.obox_subset_cbox _ _ (not_not.1 (h2 s ⟨hs.1.le, hs.2⟩))
  exact ⟨t, ht, h3, h3 (right_mem_Icc.2 ht.1), h1⟩

theorem exists_exit_rev {P : ℝ → Space d} {a b : ℝ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)) {x : Space d} {ϱ : ℝ} (hb : P b ∈ cbox x ϱ)
    (ha : P a ∉ obox x ϱ) : ∃ t ∈ Icc a b, MapsTo P (Icc t b) (cbox x ϱ) ∧ P t ∈ lsph x ϱ := by
  obtain ⟨t, ht, h1, h2⟩ := exists_last hP (isOpen_obox x ϱ).isClosed_compl ⟨a, left_mem_Icc.2 hab, ha⟩
  have h3 : MapsTo P (Icc t b) (cbox x ϱ) := by
    rcases ht.2.eq_or_lt with h | h
    · rw [h, Icc_self]; rintro s rfl; exact hb
    · exact mapsTo_Icc_of_Ioo h (hP.mono (Icc_subset_Icc ht.1 le_rfl)) (isClosed_cbox _ _) fun s hs =>
        HigherDimLFPP.DGZ.obox_subset_cbox _ _ (not_not.1 (h2 s ⟨hs.1, hs.2.le⟩))
  exact ⟨t, ht, h3, h3 (left_mem_Icc.2 ht.2), h1⟩

/-- The piece of a path in a cube, if one endpoint is not in the open cube. -/
theorem exists_piece {P : ℝ → Space d} {a b s : ℝ} (hP : ContinuousOn P (Icc a b)) (hs : s ∈ Icc a b) {x : Space d} {ϱ : ℝ} (h : P s ∈ cbox x ϱ)
    (hout : P a ∉ obox x ϱ ∨ P b ∉ obox x ϱ) :
    ∃ u v : ℝ, a ≤ u ∧ u ≤ s ∧ s ≤ v ∧ v ≤ b ∧ MapsTo P (Icc u v) (cbox x ϱ) ∧ ∃ t ∈ Icc u v, P t ∈ lsph x ϱ := by
  rcases hout with h' | h'
  · obtain ⟨t, ht, h1, h2⟩ := exists_exit_rev hs.1 (hP.mono (Icc_subset_Icc le_rfl hs.2)) h h'
    exact ⟨t, s, ht.1, ht.2, le_rfl, hs.2, h1, t, left_mem_Icc.2 ht.2, h2⟩
  · obtain ⟨t, ht, h1, h2⟩ := exists_exit hs.2 (hP.mono (Icc_subset_Icc hs.1 le_rfl)) h h'
    exact ⟨s, t, hs.1, le_rfl, ht.1, ht.2, h1, t, right_mem_Icc.2 ht.1, h2⟩

theorem out_of_far {x y z : Space d} {ϱ : ℝ} (h : z ∉ obox y (2 * ϱ)) : y ∉ obox x ϱ ∨ z ∉ obox x ϱ := by
  by_contra h'
  push Not at h'
  refine h fun i => ?_
  have h1 := h'.1 i; have h2 := h'.2 i
  calc |z i - y i| = |(z i - x i) + (x i - y i)| := by ring_nf
    _ < 2 * ϱ := (abs_add_le _ _).trans_lt (by rw [abs_sub_comm (x i)]; linarith)

theorem two_pow_succ (J : ℕ) : (2 : ℝ) ^ (5 - (J : ℝ)) = 2 * (2 : ℝ) ^ (4 - (J : ℝ)) := by
  rw [show (5 : ℝ) - J = 1 + (4 - J) by ring, Real.rpow_add two_pos, Real.rpow_one]

theorem step10 : Step10 := by
  intro d hd D E hD hE S hS AP Etot A₂ C₅ hC₅ hA₂ hEt hNc hNl hAP hJl R h hT J Θ hJ hcC hcD h5 harc hmk x₀ hx₀ Q a b hQ hQl hQm hQ1 hQ2
  have hC := hS.cells
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hCJ : 0 ≤ C₅ / J := (div_pos hC₅ hJ0).le
  have hh := hT.pos; have hh8 := hT.lt
  rw [two_pow_succ] at h5
  have hϱ : (0 : ℝ) < (2 : ℝ) ^ (4 - (J : ℝ)) := by positivity
  have hρ : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * (J : ℝ))) := by positivity
  have hsh := hS.network_shell hT.le hx₀
  have hsub : cbox x₀ ((2 : ℝ) ^ (4 - (J : ℝ))) ⊆ (ringR : Set (Space d)) := fun x hx =>
    IsSkel.shell_near hx hsh (by linarith) (by linarith)
  have hx11 : x₀ ∈ cbox (0 : Space d) 11 := cbox_le hsh.1 (by norm_num)
  have hQfin : D.len Q a b < ∞ := hQl.trans_lt ENNReal.ofReal_lt_top
  have hmono : ∀ {x : ℝ≥0∞} {t : ℝ}, x ≤ ENNReal.ofReal t → 0 ≤ t → t ≤ A₂ + AP + Etot → ENNReal.ofReal (C₅ / J) * x ≤ ENNReal.ofReal (C₅ / J * (A₂ + AP + Etot)) := by
    intro x t h1 h2 h3
    rw [ENNReal.ofReal_mul hCJ]
    exact mul_le_mul' le_rfl (h1.trans (ENNReal.ofReal_le_ofReal h3))
  -- a connector
  have hconn : ∀ i ∈ Finset.Ioo 0 S.n, ∀ K : Set (Space d), K ⊆ S.cell i → (∀ x ∈ Θ, (∃ y ∈ K, x ∈ obox y h) → x ∈ netPts S h Θ) → x₀ ∈ supNhd K h →
      ∃ s ∈ Icc a b, ∃ ν ∈ netPts S h Θ, intDist E ringR (Q s) ν ≤ ENNReal.ofReal (C₅ / J * (A₂ + AP + Etot)) := by
    rintro i hi K hK hKN ⟨y, hy, hxy⟩
    have h1 := IsSkel.cell_shell hC (Finset.mem_Ioo.1 hi).2.le (hK hy)
    obtain ⟨s, hs, y', hy', hle⟩ := hcC y h (cbox_sub_cbox h1.1 (by linarith)) (by rw [two_pow_succ]; exact h5) x₀ hxy Q a b hQ hQfin hQm hQ1 hQ2
    exact ⟨s, hs, y', hKN y' hy'.1 ⟨y, hy, hy'.2⟩, (intDist_anti _ hsub _ _).trans (hle.trans (hmono hQl hA₂ (by linarith)))⟩
  -- an arc
  have harcs : ∀ X' : ExtMetric (Space d), X' = D ∨ X' = E → IsLocallyRegular X' → ∀ (P : ℝ → Space d) (α β s₀ B : ℝ), X'.IsCurve P α β →
      X'.len P α β ≤ ENNReal.ofReal B → 0 ≤ B → B ≤ AP + Etot → s₀ ∈ Icc α β → P s₀ = x₀ → P β ∉ obox (P α) ((2 : ℝ) ^ (5 - (J : ℝ))) →
      (∀ s ∈ Icc α β, P s ∈ netPts S h Θ) → ∃ s ∈ Icc a b, ∃ ν ∈ netPts S h Θ, intDist E ringR (Q s) ν ≤ ENNReal.ofReal (C₅ / J * (A₂ + AP + Etot)) := by
    intro X' hX hX' P α β s₀ B hP hPl hB hB' hs₀ hPs hfar hnet
    rw [two_pow_succ] at hfar
    obtain ⟨u, v, h1, h2, h3, h4, hm, hsph⟩ := exists_piece (x := x₀) (ϱ := (2 : ℝ) ^ (4 - (J : ℝ))) (isCurve_continuousOn hX' hP) hs₀
      (hPs ▸ self_mem_cbox _ hϱ.le) (out_of_far hfar)
    have hl : X'.len P u v ≤ ENNReal.ofReal B := (len_mono X' P h1 h4).trans hPl
    obtain ⟨s, hs, s', hs', hle⟩ := hcD x₀ hx11 X' hX Q P a b u v hQ (isCurve_sub hP h1 (h2.trans h3) h4) hQfin (hl.trans_lt ENNReal.ofReal_lt_top) hQm hm hQ1 hQ2
      ⟨s₀, ⟨h2, h3⟩, hPs ▸ self_mem_cbox _ hρ⟩ hsph
    refine ⟨s, hs, P s', hnet s' ⟨h1.trans hs'.1, hs'.2.trans h4⟩, (intDist_anti _ hsub _ _).trans (hle.trans (hmono (t := A₂ + B) ?_ (by linarith) (by linarith)))⟩
    rw [ENNReal.ofReal_add hA₂ hB]
    exact add_le_add hQl hl
  rcases hx₀ with (hx | hx) | hx
  · obtain ⟨k, hk, s₀, hs₀, hs₀x⟩ := mem_iUnion₂.1 hx
    have hk' := Finset.mem_range.1 hk
    have hsb := hC.arc_sub hk'
    exact harcs D (Or.inl rfl) hD S.N (S.rp k) (S.rm (k + 1)) s₀ AP
      (isCurve_sub hNc (hC.rp_nonneg hk') (hs₀.1.trans hs₀.2) (hC.rm_le (Nat.succ_pos k) hk'))
      ((len_mono D S.N (hC.rp_nonneg hk') (hC.rm_le (Nat.succ_pos k) hk')).trans hNl) hAP (by linarith) hs₀ hs₀x (harc k hk')
      fun s hs => Or.inl (Or.inl (mem_iUnion₂.2 ⟨k, hk, s, hs, rfl⟩))
  · obtain ⟨i, hi, hx | hx⟩ := mem_iUnion₂.1 hx
    · exact hconn i hi _ (hS.fill i hi).conn₁.sub (fun x hx h' => Or.inr ⟨hx, i, hi, Or.inl h'⟩) hx
    · exact hconn i hi _ (hS.fill i hi).conn₂.sub (fun x hx h' => Or.inr ⟨hx, i, hi, Or.inr h'⟩) hx
  · obtain ⟨i, hi, s₀, hs₀, hs₀x⟩ := mem_iUnion₂.1 hx
    exact harcs E (Or.inr rfl) hE (S.J i) (S.a i) (S.b i) s₀ Etot (hS.fill i hi).curve (hJl i hi) hEt (by linarith) hs₀ hs₀x (hmk i hi)
      fun s hs => Or.inl (Or.inr (mem_iUnion₂.2 ⟨i, hi, s, hs, rfl⟩))

/-! ### A path which crosses no cell -/

/-- The position `p` of a point near the network: `2k+1` for the arc `k`, `2i` for the cell `i`. -/
theorem exists_pos_index {D E : ExtMetric (Space d)} {S : Skel d} (hS : IsSkel D E S) {R : ℕ} {h ρ : ℝ} (hT : IsTube S R h) (_hρ : 0 ≤ ρ) (hρh : ρ ≤ h)
    {x : Space d} (hx : x ∈ supNhd (S.core h ∪ S.marks) ρ) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ 2 * S.n - 1 ∧ (∃ r ∈ Icc 0 S.lN, x ∈ cbox (S.N r) (2 * S.ϱ + ρ) ∧ ((p : ℝ) - 1) / 2 * (S.lN / S.n) ≤ r ∧ r ≤ ((p : ℝ) + 1) / 2 * (S.lN / S.n)) ∧
      ∀ j ∈ Finset.Ioo 0 S.n, (p < 2 * j → x ∈ supNhd (S.left j) (2 * h)) ∧ (2 * j < p → x ∈ supNhd (S.right j) (2 * h)) := by
  have hC := hS.cells
  have hh := hT.pos
  have hstep := hC.step_pos
  have hϱ := hC.rho_pos
  obtain ⟨q, hq, hxq⟩ := hx
  have hcell : ∀ i ∈ Finset.Ioo 0 S.n, q ∈ supNhd (S.cell i) h → ∃ p : ℕ, 1 ≤ p ∧ p ≤ 2 * S.n - 1 ∧ (∃ r ∈ Icc 0 S.lN, x ∈ cbox (S.N r) (2 * S.ϱ + ρ) ∧
      ((p : ℝ) - 1) / 2 * (S.lN / S.n) ≤ r ∧ r ≤ ((p : ℝ) + 1) / 2 * (S.lN / S.n)) ∧
      ∀ j ∈ Finset.Ioo 0 S.n, (p < 2 * j → x ∈ supNhd (S.left j) (2 * h)) ∧ (2 * j < p → x ∈ supNhd (S.right j) (2 * h)) := by
    intro i hi hqi
    obtain ⟨h0, hn⟩ := Finset.mem_Ioo.1 hi
    have hx' : x ∈ supNhd (S.cell i) (2 * h) := supNhd_near hxq hqi (by linarith)
    refine ⟨2 * i, by omega, by omega, ⟨S.r i, hC.r_mem hn.le, ?_, ?_, ?_⟩, fun j hj => ⟨fun hij => ?_, fun hij => ?_⟩⟩
    · obtain ⟨y, hy, hqy⟩ := hqi
      exact cbox_le (cbox_trans hxq (cbox_trans hqy hy)) (by linarith [hT.le])
    · unfold Skel.r; push_cast; linarith
    · unfold Skel.r; push_cast; linarith
    · exact supNhd_mono (IsSkel.cell_sub_left h0 (by omega)) le_rfl hx'
    · exact supNhd_mono (IsSkel.cell_sub_right (by omega) hn) le_rfl hx'
  rcases hq with (hq | hq) | hq
  · obtain ⟨k, hk, hqk⟩ := mem_iUnion₂.1 hq
    have hk' := Finset.mem_range.1 hk
    have hx' : x ∈ supNhd (S.arc k) (2 * h) := ⟨q, hqk, cbox_le hxq (by linarith)⟩
    obtain ⟨s, hs, rfl⟩ := hqk
    refine ⟨2 * k + 1, by omega, by omega, ⟨s, hC.arc_sub hk' hs, cbox_le hxq (by linarith), ?_, ?_⟩, fun j hj => ⟨fun hij => ?_, fun hij => ?_⟩⟩
    · have h1 := (hC.rp_le hk').1.trans hs.1
      unfold Skel.r at h1; push_cast; linarith
    · have h1 := hs.2.trans (hC.le_rm (Nat.succ_pos k) hk').1
      unfold Skel.r at h1; push_cast at h1 ⊢; linarith
    · exact supNhd_mono ((IsSkel.arc_side hC hj hk').1 (by omega)) le_rfl hx'
    · exact supNhd_mono ((IsSkel.arc_side hC hj hk').2 (by omega)) le_rfl hx'
  · obtain ⟨i, hi, hq | hq⟩ := mem_iUnion₂.1 hq
    exacts [hcell i hi (supNhd_mono (hS.fill i hi).conn₁.sub le_rfl hq), hcell i hi (supNhd_mono (hS.fill i hi).conn₂.sub le_rfl hq)]
  · obtain ⟨i, hi, hq⟩ := mem_iUnion₂.1 hq
    exact hcell i hi (mem_supNhd_self hh.le (hS.mark_sub_cell hi hq))

theorem step14 : Step14 := by
  intro d D E S hS R h ρ η hT hρ hρh hη x hx x' hx'
  have hstep := hS.cells.step_pos
  obtain ⟨p, hp1, hpn, ⟨r, hr, hxr, h1, h2⟩, hside⟩ := exists_pos_index hS hT hρ hρh hx
  obtain ⟨p', hp1', hpn', ⟨r', hr', hxr', h1', h2'⟩, hside'⟩ := exists_pos_index hS hT hρ hρh hx'
  by_cases h3 : p + 3 ≤ p'
  · have hj : p / 2 + 1 ∈ Finset.Ioo 0 S.n := Finset.mem_Ioo.2 ⟨by omega, by omega⟩
    exact Or.inl ⟨_, hj, Or.inl ⟨(hside _ hj).1 (by omega), (hside' _ hj).2 (by omega)⟩⟩
  by_cases h4 : p' + 3 ≤ p
  · have hj : p' / 2 + 1 ∈ Finset.Ioo 0 S.n := Finset.mem_Ioo.2 ⟨by omega, by omega⟩
    exact Or.inl ⟨_, hj, Or.inr ⟨(hside' _ hj).1 (by omega), (hside _ hj).2 (by omega)⟩⟩
  refine Or.inr ⟨r, hr, r', hr', ?_, hxr, hxr'⟩
  have e1 : (p : ℝ) ≤ p' + 2 := by exact_mod_cast (by omega : p ≤ p' + 2)
  have e2 : (p' : ℝ) ≤ p + 2 := by exact_mod_cast (by omega : p' ≤ p + 2)
  have e3 := mul_le_mul_of_nonneg_right e1 hstep.le
  have e4 := mul_le_mul_of_nonneg_right e2 hstep.le
  exact abs_le.2 ⟨by linarith, by linarith⟩

end NonposCharge.Proofs.Bind
