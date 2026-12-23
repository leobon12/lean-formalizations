import NonposCharge.Proofs.S11BindSteps
import NonposCharge.Proofs.S11BindGeom

/-!
# `prop:binding`, assembly, part 1: the case distinction of Steps 6 to 9

`binding_cases`: when all choices of Step 4 are made, the bump is binding.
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

/-- The two alternatives of `IsBinding`, with a smaller constant in place of `c` and a larger one in place of `b`. -/
theorem act_of {ξ : ℝ} {f : Space d → ℝ} {E : ExtMetric (Space d)} {P : ℝ → Space d} {T c b c' b' s₁ s₂ : ℝ} (h0 : 0 ≤ s₁) (h1 : s₁ < s₂) (h2 : s₂ ≤ T)
    (hP₁ : P s₁ ∈ ringR) (hP₂ : P s₂ ∈ ringR) (hE : intDist (discMet ξ f E) ringR (P s₁) (P s₂) ≤ ENNReal.ofReal (c' * (s₂ - s₁)))
    (hv : ENNReal.ofReal b' ≤ volume {s | s ∈ Icc s₁ s₂ ∧ P s ∈ ringR}) (hc : c' ≤ c) (hb : b ≤ b') :
    ∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ T ∧ P s₁ ∈ ringR ∧ P s₂ ∈ ringR ∧
      intDist (discMet ξ f E) ringR (P s₁) (P s₂) ≤ ENNReal.ofReal (c * (s₂ - s₁)) ∧
      ENNReal.ofReal b ≤ volume {s | s ∈ Icc s₁ s₂ ∧ P s ∈ ringR} :=
  ⟨s₁, s₂, h0, h1, h2, hP₁, hP₂, hE.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc (by linarith))),
    (ENNReal.ofReal_le_ofReal hb).trans hv⟩

theorem binding_cases (s9 : Step09) (s11 : Step11) (s13 : Step13) (s14 : Step14) (s15 : Step15) (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) (hle : ∀ p, E p ≤ D p) {S : Skel d} (hS : IsSkel D E S)
    {R : ℕ} {h : ℝ} (ht : IsTube S R h) {f : Space d → ℝ} {lam mu ρ : ℝ} (hwt : IsWeight ξ f lam mu ρ (S.core h) S.marks)
    {As b₁ : ℝ} (hAs : 1 ≤ As)
    (hrest : ∀ (P : ℝ → Space d) (T : ℝ), IsAdmissible ξ f D P T → ∀ τm τp : ℝ, IsLeast {s | s ∈ Icc 0 T ∧ P s ∈ cbox 0 6.5} τm →
      IsGreatest {s | s ∈ Icc 0 T ∧ P s ∈ cbox 0 6.5} τp → ∃ σm ∈ Icc 0 τm, ∃ σp ∈ Icc τp T, P σm ∈ cbox 0 8 \ obox 0 7 ∧ P σp ∈ cbox 0 8 \ obox 0 7 ∧
        intDist E (cbox 0 8 \ obox 0 6.9) (P σm) (P σp) ≤ ENNReal.ofReal (1 / 4 * (σp - σm) + As) ∧
        ENNReal.ofReal b₁ ≤ volume {s | s ∈ Icc σm τm ∧ P s ∈ cbox 0 7 \ obox 0 6.5} ∧
        ENNReal.ofReal b₁ ≤ volume {s | s ∈ Icc τp σp ∧ P s ∈ cbox 0 7 \ obox 0 6.5})
    -- the arc and the scale `J₁`
    {AP η C₅ : ℝ} {J₁ : ℕ} (hN : InLevelClass D AP S.lN S.N) (hNl : IsLengthParam D S.N S.lN) (hC₅ : 0 < C₅) (hη : 0 < η) (hJ₁ : 1 ≤ J₁)
    (hJ₁' : (2 : ℝ) ^ (4 - (J₁ : ℝ)) ≤ 1 / 8) (hcD : ContactD C₅ J₁ D E) (hcη : C₅ / J₁ * (4 * As + AP) ≤ η)
    (hmod : ∀ r ∈ Icc 0 S.lN, ∀ r' ∈ Icc 0 S.lN, S.N r' ∈ cbox (S.N r) ((2 : ℝ) ^ (4 - (J₁ : ℝ))) → |r - r'| ≤ η)
    (hstep : S.lN / S.n ≤ η) (hϱJ : 2 * S.ϱ + ρ ≤ (2 : ℝ) ^ (-(2 * (J₁ : ℝ))))
    -- the wall
    {hw ϱ₂ ρ₂ w : ℝ} (hϱ₂ : 0 < ϱ₂) (h4 : 4 * ϱ₂ ≤ hw) (hw8 : hw ≤ h / 2) (hρ : 0 < ρ) (hρ₂ : ρ ≤ ρ₂) (hρ₂' : ρ₂ < ϱ₂) (hρh : ρ ≤ h) (hw0 : 0 < w)
    (hesc : ∀ x ∈ cbox (0 : Space d) 12, ∀ y, y ∉ obox x (hw / 2) → ENNReal.ofReal w ≤ D (x, y))
    {Net : Set (Space d)}
    (hcon : ∀ x₀ ∈ S.core h ∪ S.marks, ∀ (Q : ℝ → Space d) (a b : ℝ), D.IsCurve Q a b → D.len Q a b ≤ ENNReal.ofReal (4 * As) →
      MapsTo Q (Icc a b) (cbox x₀ ϱ₂) → (∃ s ∈ Icc a b, Q s ∈ cbox x₀ ρ₂) → (∃ s ∈ Icc a b, Q s ∈ lsph x₀ ϱ₂) →
      ∃ s ∈ Icc a b, ∃ ν ∈ Net, intDist E ringR (Q s) ν ≤ ENNReal.ofReal (w / 16))
    (hnet : ∀ ν ∈ Net, ∀ ν' ∈ Net, intDist (discMet ξ f E) ringR ν ν' ≤ ENNReal.ofReal (w / 8))
    -- the marks
    {e : ℕ → ℝ} {a₀ : ℝ} {y₁ y₂ : ℕ → ℕ → Space d} (hmu : 0 < mu) (ha₀ : 0 ≤ a₀)
    (he : ∀ i ∈ Finset.Ioo 0 S.n, 0 < e i ∧ E.len (S.J i) (S.a i) (S.b i) = ENNReal.ofReal (e i))
    (hA₁ : ∀ i ∈ Finset.Ioo 0 S.n, Approach ξ f D E (supNhd (S.core h ∪ S.marks) hw) (supNhd (S.left i) (2 * h)) (supNhd (S.mark i) (2 * h)) (y₁ i) R
      (mu * e i) (4 * As) a₀ (S.cm i / 32))
    (hA₂ : ∀ i ∈ Finset.Ioo 0 S.n, Approach ξ f D E (supNhd (S.core h ∪ S.marks) hw) (supNhd (S.right i) (2 * h)) (supNhd (S.mark i) (2 * h)) (y₂ i) R
      (mu * e i) (4 * As) a₀ (S.cm i / 32))
    (hy : ∀ i ∈ Finset.Ioo 0 S.n, ∀ l < R, ∀ l' < R, intDist (discMet ξ f E) ringR (y₁ i l) (y₂ i l') ≤ ENNReal.ofReal (a₀ + mu * e i))
    (h3 : ∀ i ∈ Finset.Ioo 0 S.n, 3 * a₀ ≤ S.cm i * (mu * e i))
    -- the final constants
    {c b ε : ℝ} (hc : c < 1) (hc2 : 1 / 2 ≤ c) (hci : ∀ i ∈ Finset.Ioo 0 S.n, (1 + S.cm i) / (1 + 2 * S.cm i) + S.cm i / 16 ≤ c)
    (hb : 0 < b) (hb₁ : b ≤ b₁) (hbw : b ≤ w) (hbe : ∀ i ∈ Finset.Ioo 0 S.n, b ≤ mu * e i) (hε : 6 * η ≤ ε) : IsBinding ξ f c b ε D E := by
  have hf := hwt.bump
  have hh := ht.pos
  have hhϱ := ht.le
  have hϱ16 := hS.cells.rho_le
  have hZ₀c : IsCompact (S.core h ∪ S.marks) := (hS.isCompact_core h).union hS.isCompact_marks
  have hsh := hS.network_shell hhϱ
  have hsupp : ∀ x ∈ tsupport f, x ∈ cbox (0 : Space d) 6.5 := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := hwt.supp hx
    exact cbox_le (cbox_trans hxy (hsh hy).1) (by linarith)
  have hZR : supNhd (S.core h ∪ S.marks) hw ⊆ (ringR : Set (Space d)) := fun x ⟨y, hy, hxy⟩ =>
    IsSkel.shell_near hxy (hsh hy) (by linarith) (by linarith)
  refine ⟨⟨by linarith, hc⟩, hb, by linarith, hf, fun P T hP tm tp htm htp => ?_⟩
  have htmp : tm ≤ tp := htp.2 htm.1
  have hP0 : ContinuousOn P (Icc 0 T) := hP.continuousOn
  obtain ⟨τm, hτm, hτm', hτm''⟩ := exists_first hP0 (isCompact_cbox (0 : Space d) 6.5).isClosed ⟨tm, htm.1.1, hsupp _ htm.1.2⟩
  obtain ⟨τp, hτp, hτp', hτp''⟩ := exists_last hP0 (isCompact_cbox (0 : Space d) 6.5).isClosed ⟨tm, htm.1.1, hsupp _ htm.1.2⟩
  have hτl : IsLeast {s | s ∈ Icc 0 T ∧ P s ∈ cbox 0 6.5} τm := ⟨⟨hτm, hτm'⟩, fun s hs => not_lt.1 fun h' => hτm'' s ⟨hs.1.1, h'⟩ hs.2⟩
  have hτg : IsGreatest {s | s ∈ Icc 0 T ∧ P s ∈ cbox 0 6.5} τp := ⟨⟨hτp, hτp'⟩, fun s hs => not_lt.1 fun h' => hτp'' s ⟨h', hs.1.2⟩ hs.2⟩
  have hτtm : τm ≤ tm := hτl.2 ⟨htm.1.1, hsupp _ htm.1.2⟩
  have hτtp : tp ≤ τp := hτg.2 ⟨htp.1.1, hsupp _ htp.1.2⟩
  obtain ⟨σm, hσm, σp, hσp, hPm, hPp, hEσ, hv, -⟩ := hrest P T hP τm τp hτl hτg
  have hσmp : σm ≤ σp := hσm.2.trans (hτtm.trans (htmp.trans (hτtp.trans hσp.1)))
  -- long excursions
  by_cases hlong : 4 * As < σp - σm
  · obtain ⟨g1, g2, g3, g4, g5⟩ := s9 ξ f E P As b₁ τm τp σm σp hf hE (by linarith) (hτtm.trans (htmp.trans hτtp)) hσm.2 hσp.1 hPm hPp hEσ hv hlong
    exact Or.inl (act_of hσm.1 g1 hσp.2 g2 g3 g4 g5 hc2 hb₁)
  rw [not_lt] at hlong
  have hcap : tp - tm ≤ 4 * As := by linarith [hσm.2, hσp.1]
  -- Case 1
  by_cases hwall : ∃ t ∈ Icc tm tp, P t ∉ supNhd (S.core h ∪ S.marks) hw
  · obtain ⟨t, ht', htZ⟩ := hwall
    have hZs : S.core h ∪ S.marks ⊆ cbox (0 : Space d) 6.5 \ obox 0 4.5 := fun x hx =>
      ⟨cbox_le (hsh hx).1 (by norm_num), fun h' => (hsh hx).2 (obox_mono (by norm_num) h')⟩
    obtain ⟨s₁, s₂, g1, g2, g3, g4, g5, g6, g7⟩ := s11 hd ξ f D E hξ hD hE hf (S.core h ∪ S.marks) Net hw ϱ₂ ρ₂ ρ w (4 * As) hZ₀c hZs hϱ₂ h4
      (by linarith) hρ.le hρ₂ hρ₂' hw0 hwt.supp hesc hcon hnet P T tm tp t hP htm.1.1.1 htp.1.1.2 hcap htm.1.2 htp.1.2 ht' htZ
    exact Or.inl (act_of (htm.1.1.1.trans g1) g2 (g3.trans htp.1.1.2) g4 g5 g6 g7 (by linarith) hbw)
  push Not at hwall
  have hPZ : MapsTo P (Icc tm tp) (supNhd (S.core h ∪ S.marks) hw) := hwall
  have hU : UnitPath ξ f D P tm tp := unitPath_of_admissible hP htm.1.1.1 htmp htp.1.1.2 (hPZ.mono_right (hZR.trans ringR_sub))
  rcases s14 D E S hS R h ρ η ht hρ.le hρh hstep _ (hwt.supp htm.1.2) _ (hwt.supp htp.1.2) with ⟨i, hi, hcross⟩ | ⟨r, hr, r', hr', hrr, hxr, hxr'⟩
  · -- Case 2
    have hF := hS.fill i hi
    have hside := ht.side₁ i hi
    have key : ∀ Q : ℝ → Space d, UnitPath ξ f D Q tm tp → MapsTo Q (Icc tm tp) (supNhd (S.core h ∪ S.marks) hw) → Q tm ∈ supNhd (S.left i) (2 * h) →
        Q tp ∈ supNhd (S.right i) (2 * h) → ∃ s₁ s₂ : ℝ, tm ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ tp ∧ mu * e i ≤ s₂ - s₁ ∧
          intDist (discMet ξ f E) ringR (Q s₁) (Q s₂) ≤ ENNReal.ofReal (((1 + S.cm i) / (1 + 2 * S.cm i) + S.cm i / 16) * (s₂ - s₁)) := by
      intro Q hQ hQZ hQ1 hQ2
      refine s13 hd ξ f D E hξ hD hE hf (supNhd (S.core h ∪ S.marks) hw) (supNhd (S.left i) (2 * h)) (supNhd (S.right i) (2 * h)) (supNhd (S.leftP i) (2 * h))
        (supNhd (S.rightP i) (2 * h)) (supNhd (S.mark i) (2 * h)) _ _ (S.F i) (y₁ i) (y₂ i) R mu (e i) (S.cm i) (4 * As) a₀ hmu (he i hi).1 hF.cm_mem ha₀
        (isCompact_supNhd (hS.isCompact_leftP hi) _).isClosed (isCompact_supNhd (hS.isCompact_rightP hi) _).isClosed
        (isCompact_supNhd (hS.isCompact_mark hi) _).isClosed hside.other (supNhd_mono (IsSkel.left_sub S i) le_rfl) (supNhd_mono (IsSkel.right_sub S i) le_rfl)
        ?_ (ht.mark₁ i hi) (ht.mark₂ i hi) (ht.inF i hi) ?_ ?_ (hA₁ i hi) (hA₂ i hi) (hy i hi) (h3 i hi) Q tm tp hQ hQZ hQ1 hQ2 hcap
      · rintro x ⟨y, hy, hxy⟩
        rcases hS.cover hi hh.le hy with h1 | h1 | h1
        · exact Or.inl (Or.inl (supNhd_near hxy h1 (by linarith)))
        · exact Or.inr ⟨y, h1, cbox_le hxy (by linarith)⟩
        · exact Or.inl (Or.inr (supNhd_near hxy h1 (by linarith)))
      · intro x _ hx1 hx2
        refine hwt.off_core x fun ⟨y, hy, hxy⟩ => ?_
        rcases hS.cover hi hh.le (Or.inl hy) with h1 | h1 | h1
        · exact hx1 (supNhd_near hxy h1 (by linarith))
        · -- a point of the core on the mark is in one of the two small cubes, so in one of the connectors
          rcases hy with hy | hy
          · obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hy
            have h2 := IsSkel.arc_side hS.cells hi (Finset.mem_range.1 hk)
            rcases lt_or_ge k i with hki | hki
            · exact hx1 ⟨y, IsSkel.left_sub S i (h2.1 hki hyk), cbox_le hxy (by linarith)⟩
            · exact hx2 ⟨y, IsSkel.right_sub S i (h2.2 hki hyk), cbox_le hxy (by linarith)⟩
          · obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hy
            have hk1 := hS.fill k hk
            rcases lt_trichotomy k i with hki | rfl | hki
            · refine hx1 (supNhd_near (r := h) hxy ?_ (by linarith))
              have h2 := (IsSkel.cell_sub_left (S := S) (Finset.mem_Ioo.1 hk).1 hki).trans (IsSkel.left_sub S i)
              exact hyk.elim (supNhd_mono (hk1.conn₁.sub.trans h2) le_rfl ·) (supNhd_mono (hk1.conn₂.sub.trans h2) le_rfl ·)
            · exact hyk.elim (fun hyk => hx1 (supNhd_near hxy (supNhd_mono (hS.all₁_sub hk) le_rfl hyk) (by linarith)))
                fun hyk => hx2 (supNhd_near hxy (supNhd_mono (hS.all₂_sub hk) le_rfl hyk) (by linarith))
            · refine hx2 (supNhd_near (r := h) hxy ?_ (by linarith))
              have h2 := (IsSkel.cell_sub_right (S := S) hki (Finset.mem_Ioo.1 hk).2).trans (IsSkel.right_sub S i)
              exact hyk.elim (supNhd_mono (hk1.conn₁.sub.trans h2) le_rfl ·) (supNhd_mono (hk1.conn₂.sub.trans h2) le_rfl ·)
        · exact hx2 (supNhd_near hxy h1 (by linarith))
      · have h1 := hF.gap
        rwa [(he i hi).2, ← ENNReal.ofReal_mul (by linarith [hF.cm_mem.1])] at h1
    have hvol : ∀ s₁ s₂ : ℝ, tm ≤ s₁ → s₂ ≤ tp → ENNReal.ofReal (s₂ - s₁) ≤ volume {s | s ∈ Icc s₁ s₂ ∧ P s ∈ ringR} := fun s₁ s₂ h1 h2 => by
      rw [← Real.volume_Icc]
      exact measure_mono fun s hs => ⟨hs, hZR (hPZ ⟨h1.trans hs.1, hs.2.trans h2⟩)⟩
    have hmem : ∀ s, tm ≤ s → s ≤ tp → P s ∈ ringR := fun s h1 h2 => hZR (hPZ ⟨h1, h2⟩)
    left
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨s₁, s₂, g1, g2, g3, g4, g5⟩ := key P hU hPZ h1 h2
      exact act_of (htm.1.1.1.trans g1) g2 (g3.trans htp.1.1.2) (hmem _ g1 (g2.le.trans g3)) (hmem _ (g1.trans g2.le) g3) g5 (hvol _ _ g1 g3) (hci i hi)
        ((hbe i hi).trans g4)
    · obtain ⟨s₁, s₂, g1, g2, g3, g4, g5⟩ := key (fun s => P (tm + tp - s)) hU.reverse
        (fun s hs => hPZ ⟨by linarith [hs.2], by linarith [hs.1]⟩) (by simpa using h1) (by simpa using h2)
      have e1 : tm + tp - s₁ - (tm + tp - s₂) = s₂ - s₁ := by ring
      refine act_of (s₁ := tm + tp - s₂) (s₂ := tm + tp - s₁) (by linarith [htm.1.1.1]) (by linarith) (by linarith [htp.1.1.2])
        (hmem _ (by linarith) (by linarith)) (hmem _ (by linarith) (by linarith)) ?_ (hvol _ _ (by linarith) (by linarith)) (hci i hi) ((hbe i hi).trans (g4.trans e1.ge))
      rw [intDist_comm, e1]; exact g5
  · -- Case 3
    right
    have h7 : ∀ {x : Space d}, x ∈ cbox (0 : Space d) 8 \ obox 0 7 → x ∉ obox (0 : Space d) 7 := fun h => h.2
    obtain ⟨s₁, s₂, g1, g2, g3, g4, g5, g6, g7⟩ := s15 hd ξ f D E hξ hD hE hle hf S.N S.lN AP (4 * As) η C₅ J₁ hN hNl hC₅ hJ₁ (by linarith) hη hJ₁' hcD hcη hmod
      P T σm σp tm tp r r' hP hσm.1 (hσm.2.trans hτtm) htmp (hτtp.trans hσp.1) hσp.2 hlong (h7 hPm) (h7 hPp)
      (fun s hs => image_eq_zero_of_notMem_tsupport fun h' => absurd (htm.2 ⟨⟨hσm.1.trans hs.1, hs.2.le.trans htm.1.1.2⟩, h'⟩) (not_le.2 hs.2))
      (fun s hs => image_eq_zero_of_notMem_tsupport fun h' => absurd (htp.2 ⟨⟨htp.1.1.1.trans hs.1.le, hs.2.trans hσp.2⟩, h'⟩) (not_le.2 hs.1))
      hr hr' hrr (cbox_le hxr hϱJ) (cbox_le hxr' hϱJ)
    exact ⟨s₁, s₂, hσm.1.trans g1, g2, g3, g4.trans hσp.2, g5, g6, g7.trans (ENNReal.ofReal_le_ofReal hε)⟩

end NonposCharge.Proofs.Bind
