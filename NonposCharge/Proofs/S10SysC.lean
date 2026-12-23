import NonposCharge.Proofs.S10SysB
import NonposCharge.Proofs.S09ApxUp
import NonposCharge.Proofs.S11FinC
import NonposCharge.Proofs.S11BindBasic

/-!
# Corollary 10.3 (`cor:certsystem`), part 3: `goodSet` is the set of certified data

`mem_goodSet_iff`: for locally regular `D`, `E` and `Λ ≥ 10`, `(η,D,E)` is `Λ`-certified if and only if its data are in `goodSet`. `cert_weyl`: stability under a common change of the levels and the metrics.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Sys

variable {d : ℕ}

theorem isConnected_annA (hd : 2 ≤ d) : IsConnected (annA : Set (Space d)) :=
  isConnected_shell_S11Fin hd (by norm_num) (by norm_num)

theorem isCompact_cbox (x : Space d) (r : ℝ) : IsCompact (cbox x r) := HigherDimLFPP.Osc.isCompact_box x r

theorem isConnected_cbox (x : Space d) {r : ℝ} (hr : 0 ≤ r) : IsConnected (cbox x r) :=
  (convex_cbox x r).isConnected ⟨x, fun i => by simpa using hr⟩

/-- For `j ≥ 10`: `2^{5-j} ≤ 2^{-j/2}`. -/
theorem pow_five_le {j : ℕ} (hj : 10 ≤ j) : (2 : ℝ) ^ (5 - (j : ℝ)) ≤ (2 : ℝ) ^ (-(j : ℝ) / 2) := by
  have h : (10 : ℝ) ≤ j := by exact_mod_cast hj
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

theorem pow_half_le {l j : ℕ} (h : l ≤ j) : (2 : ℝ) ^ (-(j : ℝ) / 2) ≤ (2 : ℝ) ^ (-(l : ℝ) / 2) := by
  have h : (l : ℝ) ≤ j := by exact_mod_cast h
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

theorem mem_goodSet_iff (hd : 2 ≤ d) {ξ q : ℝ} {L : ℕ} (hL : 10 ≤ L) {η : ℕ → Space d → ℝ} {D E : ExtMetric (Space d)}
    (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) {e : ℕ → CA d} (he : ∀ (i : ℕ) (x : TA d), e i x = η i x) :
    (e, famU D, famU E) ∈ goodSet ξ q L ↔ Certified ξ q L ⊤ η D E := by
  classical
  have p2 : ∀ x : ℝ, (0 : ℝ) < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos two_pos _
  have hu : ∀ (l : ℕ) (x : TA d), uFun ξ q (lv e) l x = uFun ξ q η l x := fun l x => by rw [uFun, uFun, lv_coe, he]
  have hg : ∀ (l : ℕ) (x : TA d), gFun ξ q (lv e) ⊤ l x = gFun ξ q η ⊤ l x := fun l x => by simp only [gFun, lv_coe, he]
  have hbd : ∀ (l : ℕ) (t : AA d), bd ξ q L l e t = ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + L * (gFun ξ q η ⊤ l t.1 + gFun ξ q η ⊤ l t.2) := fun l t => by
    rw [bd, hg, hg]
  have hA : ∀ X : ExtMetric (Space d), IsLocallyRegular X → ∀ x y : Space d, outD (famU X) annA x y = intDist X annA x y := fun X hX =>
    outD_famU hX Cor.isCompact_annA (isConnected_annA hd) annA_sub_annU
  have hTo : ∀ (l : ℕ) (T : Set (Space d)), Adm l T → IsClosed T → ∀ x y, outD (famU E) (supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2))) x y =
      intDist E (supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2))) x y := fun l T hT hTc => by
    have h1 : T ⊆ annA := (subset_supNhd T (p2 _).le).trans hT.2
    exact outD_famU hE (Bind.isCompact_supNhd (Cor.isCompact_annA.of_isClosed_subset hTc h1) _) (Apx.isConnected_supNhd hT.1 (p2 _).le) (hT.2.trans annA_sub_annU)
  have hC1 : ∀ i : ℕ, e i ∈ Metric.closedBall (0 : CA d) (L * i) ↔ ∀ x ∈ (annA : Set (Space d)), |η i x| ≤ L * i := fun i => by
    rw [mem_closedBall_zero_iff, ContinuousMap.norm_le _ (by positivity)]
    exact ⟨fun h x hx => by simpa [he] using h ⟨x, hx⟩, fun h x => by simpa [he] using h x x.2⟩
  -- (C4)
  have hC4 : ∀ l j : ℕ, L ≤ l → l ≤ j → ∀ (r : ℝ) (v : Space d), (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ r → cbox v (r + (2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ annA →
      ∀ (x y : TA d), (x : Space d) ∈ cbox v r → (y : Space d) ∈ cbox v r →
      ∀ s : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞, (C4 j (famU E) ((r, v), (x, y)) s ↔ ∃ x' ∈ cbox v r, ∃ y' ∈ cbox v r,
        intDist E (cbox x ((2 : ℝ) ^ (-(j : ℝ) / 2))) x x' ≤ s.1 ∧ intDist E (cbox y ((2 : ℝ) ^ (-(j : ℝ) / 2))) y y' ≤ s.2.1 ∧
        intDist E (cbox v (r - (2 : ℝ) ^ (5 - (j : ℝ)))) x' y' ≤ s.2.2) := by
    intro l j hl hlj r v hr hv x y hx hy s
    have hrA : cbox v r ⊆ annA := (cbox_mono v (by linarith [p2 (-(l : ℝ) / 2)])).trans hv
    have hsm : ∀ w : Space d, w ∈ cbox v r → cbox w ((2 : ℝ) ^ (-(j : ℝ) / 2)) ⊆ annA := fun w hw u hu => hv fun i => by
      have h1 := hu i
      have h2 := hw i
      have h3 := pow_half_le hlj
      have h4 := abs_sub_le (u i) (w i) (v i)
      linarith
    have o1 : ∀ w : Space d, w ∈ cbox v r → ∀ a b, outD (famU E) (cbox w ((2 : ℝ) ^ (-(j : ℝ) / 2))) a b = intDist E (cbox w ((2 : ℝ) ^ (-(j : ℝ) / 2))) a b :=
      fun w hw => outD_famU hE (isCompact_cbox _ _) (isConnected_cbox _ (p2 _).le) ((hsm w hw).trans annA_sub_annU)
    have hr0 : 0 ≤ r - (2 : ℝ) ^ (5 - (j : ℝ)) := by
      have h1 := pow_five_le (hL.trans (hl.trans hlj))
      have h2 := pow_half_le hlj
      linarith
    have o2 : ∀ a b, outD (famU E) (cbox v (r - (2 : ℝ) ^ (5 - (j : ℝ)))) a b = intDist E (cbox v (r - (2 : ℝ) ^ (5 - (j : ℝ)))) a b :=
      outD_famU hE (isCompact_cbox _ _) (isConnected_cbox _ hr0) (((cbox_mono v (by linarith [p2 (5 - (j : ℝ))])).trans hrA).trans annA_sub_annU)
    simp only [C4, o1 x hx, o1 y hy, o2]
    exact ⟨fun ⟨w, h1, h2, h3⟩ => ⟨w.1, h1, w.2, h2, h3⟩, fun ⟨x', h1, y', h2, h3⟩ => ⟨(⟨x', hrA h1⟩, ⟨y', hrA h2⟩), h1, h2, h3⟩⟩
  -- (C5)
  have hC5 : ∀ (l : ℕ) (T : Set (Space d)), Adm l T → IsClosed T → ∀ t : AA d, outSet (famU E) (supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2))) ((2 : ℝ) ^ (-(l : ℝ) / 2)) t =
      intSetDist E (supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2))) (cbox t.1 ((2 : ℝ) ^ (-(l : ℝ) / 2))) (cbox t.2 ((2 : ℝ) ^ (-(l : ℝ) / 2))) := by
    intro l T hT hTc t
    apply le_antisymm
    · refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
      by_cases h : intDist E (supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2))) x y < ∞
      · obtain ⟨h1, h2⟩ := mem_of_intDist_lt h
        refine (iInf_le _ ((⟨x, hT.2 h1⟩, ⟨y, hT.2 h2⟩) : AA d)).trans ?_
        rw [ite_eq_left ⟨hx, hy⟩]
        exact (hTo l T hT hTc _ _).le
      · rw [not_lt_top_iff.1 h]; exact le_top
    · refine le_iInf fun w => ?_
      split_ifs with h
      · rw [hTo l T hT hTc]
        exact (iInf₂_le (w.1 : Space d) h.1).trans (iInf₂_le (w.2 : Space d) h.2)
      · exact le_top
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨by omega, fun i hi => (hC1 i).1 (h1 i hi), fun l hl _ X hX x hx y hy hxy => ?_, fun l hl _ T hT hTc hTA x hx y hy => ?_,
      fun l j hl hlj _ r v hr hv x hx y hy => ?_, fun l hl _ T hT hTc hTA x hx y hy => ?_⟩
    · have h := h2 l hl (⟨x, hx⟩, ⟨y, hy⟩) hxy
      simp only [hA D hD, hA E hE] at h
      rw [hu l ⟨x, hx⟩] at h
      rcases hX with rfl | rfl
      · exact h.1
      · exact h.2
    · obtain ⟨F, rfl⟩ := hT
      have hTs := (subset_supNhd (⋃ v ∈ F, gridCube (l : ℝ) v) (p2 (-(l : ℝ) / 2)).le).trans hTA
      have h := h3 l F ⟨hl, hTc, hTA⟩ (⟨x, hTs hx⟩, ⟨y, hTs hy⟩) hx hy
      rw [hbd] at h
      exact (hTo l _ ⟨hTc, hTA⟩ (isClosed_cu l F) x y).symm.trans_le h
    · have hrA : cbox v r ⊆ annA := (cbox_mono v (by linarith [p2 (-(l : ℝ) / 2)])).trans hv
      have h := h4 l j ⟨hl, hlj⟩ ((r, v), (⟨x, hrA hx⟩, ⟨y, hrA hy⟩)) hr hv hx hy
      have h' := (hC4 l j hl hlj r v hr hv ⟨x, hrA hx⟩ ⟨y, hrA hy⟩ hx hy _).1 h
      simp only [hbd] at h'
      rw [hg j ⟨x, hrA hx⟩, hg j ⟨y, hrA hy⟩] at h'
      exact h'
    · obtain ⟨F, rfl⟩ := hT
      have hTs := (subset_supNhd (⋃ v ∈ F, gridCube (l : ℝ) v) (p2 (-(l : ℝ) / 2)).le).trans hTA
      have h := h5 l F ⟨hl, hTc, hTA⟩ (⟨x, hTs hx⟩, ⟨y, hTs hy⟩) hx hy
      exact (hC5 l _ ⟨hTc, hTA⟩ (isClosed_cu l F) (⟨x, hTs hx⟩, ⟨y, hTs hy⟩)).symm.trans_le h
  · intro h
    refine ⟨fun i hi => (hC1 i).2 (h.bound i hi), fun l hl t ht => ?_, fun l F hF t h1 h2 => ?_, fun l j hlj t hr hv h1 h2 => ?_, fun l F hF t h1 h2 => ?_⟩
    · simp only [hA D hD, hA E hE]
      rw [hu l t.1]
      exact ⟨h.lower l hl le_top D (Or.inl rfl) _ t.1.2 _ t.2.2 ht, h.lower l hl le_top E (Or.inr rfl) _ t.1.2 _ t.2.2 ht⟩
    · rw [hbd]
      exact (hTo l _ hF.2 (isClosed_cu l F) _ _).trans_le (h.connect l hF.1 le_top _ ⟨F, rfl⟩ hF.2.1 hF.2.2 _ h1 _ h2)
    · obtain ⟨⟨r, v⟩, x, y⟩ := t
      refine (hC4 l j hlj.1 hlj.2 r v hr hv x y h1 h2 _).2 ?_
      simp only [hbd]
      rw [hg j x, hg j y]
      exact h.cubes l j hlj.1 hlj.2 le_top r v hr hv _ h1 _ h2
    · exact (hC5 l _ hF.2 (isClosed_cu l F) t).trans_le (h.coarse l hF.1 le_top _ ⟨F, rfl⟩ hF.2.1 hF.2.2 _ h1 _ h2)

/-- The new `Λ` for a change by at most `M`. -/
def lam (ξ M : ℝ) (L : ℕ) : ℕ := Cor.lvl ξ (2 * M) (Cor.lvl ξ M L)

theorem le_lam {ξ M : ℝ} (hξ : 0 < ξ) (hM : 0 ≤ M) (L : ℕ) : L ≤ lam ξ M L := by
  have h1 := Cor.add_le_lvl hξ hM L
  have h2 := Cor.add_le_lvl hξ (mul_nonneg two_pos.le hM) (Cor.lvl ξ M L)
  exact Nat.cast_le (α := ℝ) |>.1 (by rw [lam]; linarith)

/-- The metrics get the weight `e^{ξg}` with `|g| ≤ M` on `𝐀`, and the levels are changed by at most `M` on `𝐀`. -/
theorem cert_weyl {ξ q M : ℝ} {L : ℕ} (hξ : 0 < ξ) (hM : 0 ≤ M) {η η' : ℕ → Space d → ℝ} {D E : ExtMetric (Space d)}
    (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) {g : Space d → ℝ} (hgc : Continuous g) (hg : ∀ x ∈ annA, |g x| ≤ M)
    (hη : ∀ i : ℕ, ∀ x ∈ annA, |η' i x - η i x| ≤ M) (h : Certified ξ q L ⊤ η D E) :
    Certified ξ q (lam ξ M L) ⊤ η' (weylMet D fun x => Real.exp (ξ * g x)) (weylMet E fun x => Real.exp (ξ * g x)) := by
  have hone : (1 : ℝ) ∈ Icc (1 : ℝ)⁻¹ 1 := by simp
  have h1 := certified_shift (L' := Cor.lvl ξ M L) (g := g) hξ le_rfl hM (Cor.le_lvl ξ M L) hD hE hgc hone hone hg h
  simp only [one_mul] at h1
  have h2 := Cor.add_le_lvl hξ hM L
  have h3 := Cor.add_le_lvl hξ (mul_nonneg two_pos.le hM) (Cor.lvl ξ M L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast h.one_le
  refine Cor.certified_perturb hξ (mul_nonneg two_pos.le hM) (Cor.le_lvl _ _ _) (fun i hi x hx => ?_) (fun i hi x hx => ?_) h1
  · have hLi : (L : ℝ) ≤ i := (by linarith : (L : ℝ) ≤ Cor.lvl ξ (2 * M) (Cor.lvl ξ M L)).trans (Nat.cast_le.2 hi)
    have h4 := h.bound i (Nat.cast_le.1 hLi) x hx
    have h5 := hη i x hx
    have h6 : |η' i x| ≤ L * i + M := by
      have := abs_add_le (η' i x - η i x) (η i x)
      rw [sub_add_cancel] at this
      linarith
    refine h6.trans ?_
    calc (L : ℝ) * i + M ≤ (L + M) * i := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [lam]; linarith) (Nat.cast_nonneg i)
  · rw [show η' i x - (η i x + g x) = (η' i x - η i x) - g x by ring]
    exact (abs_sub _ _).trans (by linarith [hη i x hx, hg x hx])

end NonposCharge.Proofs.Sys
