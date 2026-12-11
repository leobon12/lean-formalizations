import PositiveQMetric.S08.ChainBound
import PositiveQMetric.S08.LowerCharge
import PositiveQMetric.S08.Records
import PositiveQMetric.S08.BandGeometry
import HigherDimLQGMetric.DGZ.Functionals

/-!
# SV-08.5–SV-08.6: cell-indexed upper and lower charges on the success event

Proposition 8.2, proof, paper text lines 1702–1708 (PDF p. 31), corrected blueprint SV-08.5–SV-08.6.

For a level `ℓ` and a cell `z` (corner `c = 2^{-ℓ} z`), with a continuous field `G` (the sharp field
`H_ℓ` at nonterminal levels and the terminal field `X_N` at `ℓ = N`):
* the **upper charge** `U = C_ch (1+ℓ)^{2d} 2^{-ℓ} b_ℓ e^{ξ sup_{c + [-ρ_up,ρ_up]^d} G}`, `ρ_up = (A(1+ℓ)²+1)2^{-ℓ}`
  (it dominates the one-sided chain cost of every point of the cell, `s08_chain_le_charges`);
* the **lower charge** `l = e^{ξ inf_{c + [-ρ_lo,ρ_lo]^d} G} · thr`, `ρ_lo = (2R_in+R_ρ)2^{-ℓ}`, with
  `thr = 2^{-ℓ} C_{N-ℓ} e^{-εℓ}` (fine shell record) or `thr = R_in 2^{-N}` (terminal width); every
  completed crossing of the shell `(R_in 2^{-ℓ}, 2R_in 2^{-ℓ})` about `c` has length at least `l`
  (`s08_lower_nonterminal`, `s08_lower_terminal`).
The centre value cancels in `U/l`, leaving `e^{ξ osc}` with the oscillation of `G` on the two cubes,
which the oscillation record bounds by `e^{ξδℓ}` (`s08_charge_ratio`).
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- Radius of the upper-charge cube. -/
def upCubeR (A : ℝ) (ℓ : ℕ) : ℝ := (A * (1 + (ℓ : ℝ)) ^ 2 + 1) * rscale ℓ

/-- Radius of the lower-charge cube (the shell plus the mollifier buffer). -/
def lowCubeR (Rin Rρ : ℝ) (ℓ : ℕ) : ℝ := (2 * Rin + Rρ) * rscale ℓ

/-- The upper charge of a level-`ℓ` cell. -/
def s08U (ξ Cch : ℝ) (G : C(Space d, ℝ)) (bℓ A : ℝ) (ℓ : ℕ) (z : Zd d) : ℝ :=
  Cch * (1 + (ℓ : ℝ)) ^ (2 * d) * rscale ℓ * bℓ *
    Real.exp (ξ * sSup (G '' cbox (latPt (rscale ℓ) z) (upCubeR A ℓ)))

/-- The lower charge of a level-`ℓ` cell. -/
def s08L (ξ : ℝ) (G : C(Space d, ℝ)) (thr Rin Rρ : ℝ) (ℓ : ℕ) (z : Zd d) : ℝ :=
  Real.exp (ξ * sInf (G '' cbox (latPt (rscale ℓ) z) (lowCubeR Rin Rρ ℓ))) * thr

theorem cbox_nonempty' {c : Space d} {r : ℝ} (hr : 0 ≤ r) : (cbox c r).Nonempty :=
  ⟨c, fun i => by simpa using hr⟩

/-- **Centre cancellation.** If `G` oscillates by at most `δℓ` on the union of the two cubes, then
`U ≤ C_ch (1+ℓ)^{2d} 2^{-ℓ} b_ℓ / thr · e^{ξδℓ} · l`. -/
theorem s08_charge_ratio {ξ Cch bℓ A thr Rin Rρ δ : ℝ} (hξ : 0 ≤ ξ) (hCch : 0 ≤ Cch)
    (hb : 0 ≤ bℓ) (hA : 0 ≤ A) (hthr : 0 < thr) (hRin : 0 ≤ Rin) (hRρ : 0 ≤ Rρ)
    (G : C(Space d, ℝ)) (ℓ : ℕ) (z : Zd d)
    (hosc : ∀ x ∈ cbox (latPt (rscale ℓ) z) (upCubeR A ℓ),
      ∀ y ∈ cbox (latPt (rscale ℓ) z) (lowCubeR Rin Rρ ℓ), G x - G y ≤ δ * ℓ) :
    s08U ξ Cch G bℓ A ℓ z ≤
      (Cch * (1 + (ℓ : ℝ)) ^ (2 * d) * rscale ℓ * bℓ / thr * Real.exp (ξ * (δ * ℓ))) *
        s08L ξ G thr Rin Rρ ℓ z := by
  have hs := rscale_pos ℓ
  have hup : IsCompact (G '' cbox (latPt (rscale ℓ) z) (upCubeR A ℓ)) :=
    (isCompact_cbox _ _).image G.continuous
  have hlo : IsCompact (G '' cbox (latPt (rscale ℓ) z) (lowCubeR Rin Rρ ℓ)) :=
    (isCompact_cbox _ _).image G.continuous
  have hupne : (cbox (latPt (rscale ℓ) z) (upCubeR A ℓ)).Nonempty :=
    cbox_nonempty' (by unfold upCubeR; positivity)
  have hlone : (cbox (latPt (rscale ℓ) z) (lowCubeR Rin Rρ ℓ)).Nonempty :=
    cbox_nonempty' (by unfold lowCubeR; positivity)
  obtain ⟨M1, hM1⟩ := hup.exists_isGreatest (hupne.image G)
  obtain ⟨x, hx, hxM⟩ := hM1.1
  obtain ⟨M2, hM2⟩ := hlo.exists_isLeast (hlone.image G)
  obtain ⟨y, hy, hyM⟩ := hM2.1
  have hsup : sSup (G '' cbox (latPt (rscale ℓ) z) (upCubeR A ℓ)) = G x := by
    rw [hxM]; exact hM1.csSup_eq
  have hinf : sInf (G '' cbox (latPt (rscale ℓ) z) (lowCubeR Rin Rρ ℓ)) = G y := by
    rw [hyM]; exact hM2.csInf_eq
  unfold s08U s08L
  rw [hsup, hinf]
  have hdiff := hosc x hx y hy
  have hexp : Real.exp (ξ * G x) ≤ Real.exp (ξ * (δ * ℓ)) * Real.exp (ξ * G y) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hpre : 0 ≤ Cch * (1 + (ℓ : ℝ)) ^ (2 * d) * rscale ℓ * bℓ := by positivity
  calc Cch * (1 + (ℓ : ℝ)) ^ (2 * d) * rscale ℓ * bℓ * Real.exp (ξ * G x)
      ≤ Cch * (1 + (ℓ : ℝ)) ^ (2 * d) * rscale ℓ * bℓ *
        (Real.exp (ξ * (δ * ℓ)) * Real.exp (ξ * G y)) := mul_le_mul_of_nonneg_left hexp hpre
    _ = _ := by field_simp

/-- **Nonterminal lower charge on the records.** On the regular split, if the fine shell crossing
around the cell corner is at least `thr`, every sub-arc from the inner cube to outside the open outer
cube has `D`-length at least `s08L ξ H_ℓ thr`. -/
theorem s08_lower_nonterminal (ρ : Mollifier d) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) (D : ExtMetric (Space d)) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {ℓ N : ℕ} (hℓN : ℓ ≤ N) (φ F Hℓ : C(Space d, ℝ))
    (hsplit : ∀ x, φ x = mollify ρ (dyadicScale N) (HigherDimLQGMetric.ofCont Hℓ) x + F x)
    (hDlow : ∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ φ x y) ≤ D (x, y))
    {Rin : ℕ} (hRin : 0 < Rin) (z : Zd d) {thr : ℝ}
    (hrec : thr ≤ acrossDist ξ F (latPt (rscale ℓ) z) (2 * Rin * rscale ℓ) (Rin * rscale ℓ))
    {P : ℝ → Space d} {u t : ℝ} (hut : u ≤ t)
    (hu : P u ∈ cbox (latPt (rscale ℓ) z) (Rin * rscale ℓ))
    (ht : P t ∉ obox (latPt (rscale ℓ) z) (2 * Rin * rscale ℓ)) :
    ENNReal.ofReal (s08L ξ Hℓ thr Rin Rρ ℓ z) ≤ D.len P u t := by
  have hs := rscale_pos ℓ
  have hR : (0 : ℝ) < Rin := Nat.cast_pos.mpr hRin
  set c := latPt (rscale ℓ) z
  set T := cbox c (lowCubeR Rin Rρ ℓ)
  have hT : IsCompact T := isCompact_cbox _ _
  have hbuf : edgeMollifierBuffer ρ N (cbox c (2 * Rin * rscale ℓ)) ⊆ T := by
    intro y hy
    simp only [edgeMollifierBuffer, mem_iUnion] at hy
    obtain ⟨w, hw, hyw⟩ := hy
    have h1 := mollifierTest_tsupport_subset ρ hρ N w hyw
    have hsN : rscale N ≤ rscale ℓ := rscale_le_of_le hℓN
    intro i
    have a1 := h1 i
    have a2 := hw i
    have := abs_sub_le (y i) (w i) (c i)
    unfold lowCubeR
    nlinarith [mul_le_mul_of_nonneg_left hsN hRρ]
  have hkey := s08_lower_charge D hξ φ.continuous F.continuous hDlow
    (κ := sInf (Hℓ '' T)) (r₂ := Rin * rscale ℓ) (r₁ := 2 * Rin * rscale ℓ)
    (by nlinarith) (fun w hw => by
      rw [hsplit w]
      have := coarse_convolution_ge ρ N Hℓ hT hbuf hw.1
      linarith) hut hu ht
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hkey
  unfold s08L
  exact mul_le_mul_of_nonneg_left hrec (Real.exp_pos _).le

/-- **Terminal lower charge.** Every crossing of the terminal shell has `D`-length at least
`s08L ξ X_N (R_in 2^{-N})`. -/
theorem s08_lower_terminal (hd : 0 < d) {Rρ : ℝ} (hRρ : 0 ≤ Rρ) (D : ExtMetric (Space d))
    {ξ : ℝ} (hξ : 0 ≤ ξ) (φ : C(Space d, ℝ))
    (hDlow : ∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ φ x y) ≤ D (x, y))
    {Rin : ℕ} (hRin : 0 < Rin) (N : ℕ) (z : Zd d) {P : ℝ → Space d} {u t : ℝ} (hut : u ≤ t)
    (hu : P u ∈ cbox (latPt (rscale N) z) (Rin * rscale N))
    (ht : P t ∉ obox (latPt (rscale N) z) (2 * Rin * rscale N)) :
    ENNReal.ofReal (s08L ξ φ (Rin * rscale N) Rin Rρ N z) ≤ D.len P u t := by
  have hs := rscale_pos N
  have hR : (0 : ℝ) < Rin := Nat.cast_pos.mpr hRin
  set c := latPt (rscale N) z
  set T := cbox c (lowCubeR Rin Rρ N)
  have hT : IsCompact T := isCompact_cbox _ _
  have hkey := s08_terminal_lower_charge hd D φ.continuous hDlow
    (m := ξ * sInf (φ '' T)) (r₂ := Rin * rscale N) (r₁ := 2 * Rin * rscale N)
    (by positivity) (by nlinarith) (fun w hw => by
      have hwT : w ∈ T := by
        intro i
        have := hw.1 i
        unfold lowCubeR
        nlinarith
      exact mul_le_mul_of_nonneg_left
        (csInf_le (hT.image φ.continuous).bddBelow (mem_image_of_mem _ hwT)) hξ) hut hu ht
  refine le_trans (le_of_eq ?_) hkey
  unfold s08L
  congr 1
  ring

/-- The one-sided chain budget at `x` is at most the sum of the cell charges along `x`'s cells. -/
theorem s08_chain_le_charges {ξ : ℝ} (hξ : 0 ≤ ξ) (Cch : ℝ) (hCch : 0 ≤ Cch)
    (H X : ℕ → C(Space d, ℝ)) (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k) {A : ℝ} (hA : 0 ≤ A)
    (r n : ℕ) (x : Space d) :
    Cch * s08ChainBudget ξ H X b A {x} r n ≤
      (∑ j ∈ Finset.Ico (r + 1) n, s08U ξ Cch (H j) (b (n - j)) A j (armCellIndex j x)) +
        s08U ξ Cch (X n) 1 A n (armCellIndex n x) := by
  have hsup : ∀ (G : C(Space d, ℝ)) (j : ℕ), tubeSup G A j {x} ≤
      sSup (G '' cbox (latPt (rscale j) (armCellIndex j x)) (upCubeR A j)) := by
    intro G j
    unfold tubeSup
    apply csSup_le_csSup ((isCompact_cbox _ _).image G.continuous).bddAbove
      (show (G '' tube A j {x}).Nonempty from ⟨G x, x, subset_tube A hA j {x} rfl, rfl⟩)
    apply image_mono
    intro y hy
    have h1 := s08_tube_singleton_subset_cbox A j x hy
    have hcell := mem_armDyadicCell_index j x
    intro i
    have a1 := h1 i
    have a2 : |x i - latPt (rscale j) (armCellIndex j x) i| ≤ rscale j := by
      rw [HigherDimLFPP.DGZ.latPt_apply, abs_le]
      have := hcell i
      change rscale j * (armCellIndex j x i : ℝ) ≤ x.ofLp i ∧
        x.ofLp i < rscale j * ((armCellIndex j x i : ℝ) + 1) at this
      constructor <;> nlinarith [this.1, this.2]
    have := abs_sub_le (y i) (x i) (latPt (rscale j) (armCellIndex j x) i)
    unfold upCubeR
    nlinarith
  unfold s08ChainBudget
  rw [mul_add, Finset.mul_sum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j _
    unfold s08U
    have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsup (H j) j) hξ)
    have hp : 0 ≤ Cch * (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) := by
      have := rscale_pos j; have := hb (n - j); positivity
    calc Cch * ((1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
          Real.exp (ξ * tubeSup (H j) A j {x}))
        = Cch * (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
          Real.exp (ξ * tubeSup (H j) A j {x}) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hp
  · unfold s08U
    have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsup (X n) n) hξ)
    have hp : 0 ≤ Cch * (1 + (n : ℝ)) ^ (2 * d) * rscale n * 1 := by
      have := rscale_pos n; positivity
    calc Cch * ((1 + (n : ℝ)) ^ (2 * d) * rscale n * Real.exp (ξ * tubeSup (X n) A n {x}))
        = Cch * (1 + (n : ℝ)) ^ (2 * d) * rscale n * 1 *
          Real.exp (ξ * tubeSup (X n) A n {x}) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hp

end PositiveQMetric

#print axioms PositiveQMetric.s08_charge_ratio
#print axioms PositiveQMetric.s08_lower_nonterminal
#print axioms PositiveQMetric.s08_lower_terminal
#print axioms PositiveQMetric.s08_chain_le_charges
