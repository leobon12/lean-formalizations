import PositiveQMetric.S09.R7AsmCell
import PositiveQMetric.S09.R7AsmMom
import PositiveQMetric.S09.R7Interface

/-!
# Round 7 (item 4): the per-cell residual on the cube, and the corrected field 1

* `s09_convCellResidualCube_holds`: `S09ConvCellResidualCube p` with the routine choices of item 4:
  `Mb = ⌈1 + R_K + R_ρ⌉`, `Sbox = 7/2 + R_K + R_ρ`, shell radii `ρi = 1 + R_K + R_ρ < ρo = 2 + R_K + R_ρ`,
  `Rosc = max (ρo + R_ρ) (r₁(d) + S(d) + 1 + R_ρ)`, `Rs0 = B + 2`, `Rs = Rb = r₁(d) + S(d)`,
  `C₀` with `2^{C₀} > 2ρo/c_I + 2Rb/c_I + 32 S(d+1)`, `Dδ = (2Rb + 1)/c_I`; the stage/centre selection
  of `r7_select` at every cell; the budgets `r7Yb`, the coefficients `r7Pc` and `M = max Pc`; the residual
  from `r7_cell_residual`, the moments from `r7_Yb_moments` and `r7_Pc_moments`.
* `s09_convBernsteinCube_holds`: **the corrected field 1** `S09ConvBernsteinInputsCube p`, unconditionally.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP (Osc.box)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- A target window is at most half the target's half-side. -/
theorem r7_window_le_halfSide {d : ℕ} (T : NetworkGeometry d) (i : Fin 2) :
    T.right i - T.left i ≤ T.halfSide i / 2 := by
  have h1 := T.left_buffer i
  have h2 := T.right_buffer i
  rw [abs_le] at h1 h2
  linarith [h1.1, h2.2]

set_option maxHeartbeats 1000000 in
/-- **Item 4's per-cell residual holds** (with every routine choice made). -/
theorem s09_convCellResidualCube_holds (p : Parameters) : S09ConvCellResidualCube p := by
  classical
  have hNZ : NeZero p.d := ⟨by have := p.dimension; omega⟩
  intro hQ K R hR Ω _ P W hW Fd Hs hF hH pm p₀ hpm hpm8 hpmQ hp₀ hp₀2 RK Rρ θ hK hRK hRρ hρ
    hθ1 hθ hsmall hpSmall η hη α hα hαQ hηβ CW cI InFamily hCW hcI hfam
  have hP := hW.isProbabilityMeasure
  have hQa : annularQ K p.ξ.1 = Q p := s10b2_annularQIdentification p K hQ
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hp₁ : p₀ < 1 := by linarith
  have hα0 : 0 ≤ α := le_trans (le_max_left _ _) hα.le
  have hpξ : 2 * pm * p.ξ.1 ^ 2 < p.ξ.1 * annularQ K p.ξ.1 := by
    rw [hQa]
    have h1 : p.ξ.1 * (8 * pm * p.ξ.1) < p.ξ.1 * Q p := mul_lt_mul_of_pos_left hpmQ hξ
    have h2 : 0 < pm * p.ξ.1 ^ 2 := by positivity
    nlinarith
  have hγ : 0 < 1 + p.ξ.1 * α - p.ξ.1 * annularQ K p.ξ.1 - 3 * η := by
    rw [hQa]; linarith
  obtain ⟨L₀, Cg, cg, Cm, cm, Yg, Ym, Mdep, C0, hL₀, hCg, hcg, hCm, hcm, hYgm, hYmm, hmomg, hmomm,
    hC0, hZm, hZmom, hmain⟩ :=
    r7_cell_residual p.dimension K p.ρ hK hRK hRρ hρ hξ hpm hpm8 hpξ hR hη hp₀ hp₁ hθ1 hθ hpSmall
      hsmall hα0 hγ
  obtain ⟨hB0, hS00, hSmono, hS0, hr0one, hr01, -, -, -, -, hRbt, -, -, hSd1⟩ :=
    r7_templates (d := p.d) hRK hRρ
  -- the routine constants
  set Mb : ℕ := ⌈1 + RK + Rρ⌉₊ with hMb_def
  have hMb : 1 + RK + Rρ ≤ (Mb : ℝ) := Nat.le_ceil _
  set Sbox : ℝ := 7 / 2 + RK + Rρ with hSbox_def
  have hSbox3 : 3 ≤ Sbox := by rw [hSbox_def]; linarith
  set ρi : ℝ := 1 + RK + Rρ with hρi_def
  set ρo : ℝ := 2 + RK + Rρ with hρo_def
  set Rb : ℝ := r7r1 RK Rρ p.d + r7S RK Rρ p.d with hRb_def
  have hRb0 : 0 ≤ Rb := by
    have := hr0one p.d; have := hr01 p.d; have := hS0 p.d; rw [hRb_def]; linarith
  set Rosc : ℝ := max (ρo + Rρ) (Rb + 1 + Rρ) with hRosc_def
  have hRosc0 : 0 ≤ Rosc := le_trans (by rw [hρo_def]; linarith) (le_max_left _ _)
  set Rs0 : ℝ := r7B RK Rρ + 2 with hRs0_def
  set Dδ : ℝ := (2 * Rb + 1) / cI with hDδ_def
  have hDδ : 0 < Dδ := div_pos (by linarith) hcI
  have hDδb : 2 * Rb ≤ Dδ * cI := by
    rw [hDδ_def, div_mul_cancel₀ _ hcI.ne']; linarith
  set Sd1 : ℝ := r7S RK Rρ (p.d + 1) with hSd1_def
  have hSd10 : 0 ≤ Sd1 := hS0 (p.d + 1)
  obtain ⟨C₀, hC₀⟩ := pow_unbounded_of_one_lt (2 * ρo / cI + 2 * Rb / cI + 32 * Sd1)
    (by norm_num : (1 : ℝ) < 2)
  have hρo0 : 0 ≤ 2 * ρo / cI := div_nonneg (by rw [hρo_def]; linarith) hcI.le
  have hRbc0 : 0 ≤ 2 * Rb / cI := div_nonneg (by linarith) hcI.le
  have hC₀ρ : 2 * ρo ≤ cI * (2 : ℝ) ^ C₀ := by
    have : 2 * ρo / cI ≤ (2 : ℝ) ^ C₀ := by linarith
    rw [div_le_iff₀ hcI] at this; linarith
  have hC₀b : 2 * Rb ≤ cI * (2 : ℝ) ^ C₀ := by
    have : 2 * Rb / cI ≤ (2 : ℝ) ^ C₀ := by linarith
    rw [div_le_iff₀ hcI] at this; linarith
  have hC₀s : 32 * Sd1 ≤ (2 : ℝ) ^ C₀ := by linarith
  -- the moments
  obtain ⟨CYf, hCYf0, hCYf⟩ := r7_Yb_moments hL₀ hYgm hYmm hmomg hmomm
  obtain ⟨Aco, hAco, hPcm⟩ := r7_Pc_moments K p.ρ RK Rρ hξ pm hR η hp₀ hp₁ hC0 hZm hZmom hL₀ hYmm
    hmomm Mb (Sbox := Sbox) (Rosc := Rosc) (by linarith) hRosc0
  refine ⟨Mb, Sbox, Rosc, ρi, ρo, C₀, L₀, Rs0, Rb, Rb, 3 * Cg + 6 * Cm, min cg cm, p.ξ.1⁻¹, Aco, Dδ,
    CYf, hMb, le_rfl, by rw [hρi_def, hρo_def]; linarith, le_max_left _ _,
    by rw [hρi_def]; linarith, hL₀, hC₀ρ, by positivity, lt_min hcg hcm, hRb0, inv_pos.mpr hξ, hAco,
    hDδ, hDδb, hCYf0, ?_⟩
  intro n m T lam Kc L hT hmn hK₀ hKn hL
  obtain ⟨hamb, hG1, hG2, -, hint⟩ := hfam m T hT
  have hmK : m ≤ Kc := le_trans (Nat.le_add_right m C₀) hK₀
  have hrK : (dyadicScale (Kc : ℝ≥0)).1 = rscale Kc := dyadicScale_nat Kc
  have hrpos : 0 < (dyadicScale (Kc : ℝ≥0)).1 := by rw [hrK]; exact rscale_pos Kc
  have hint' : ∀ i, cI * rscale m ≤ T.right i - T.left i := fun i => by
    rw [← two_rpow_neg_nat]; exact hint i
  -- the scale conditions
  have hlongb : ∀ i, 2 * ((dyadicScale (Kc : ℝ≥0)).1 * Rb) ≤ T.right i - T.left i := by
    intro i
    rw [hrK]
    exact r7_long hRb0 hC₀b hK₀ (hint' i)
  have hpen : ∀ i, 2 * ((dyadicScale (Kc : ℝ≥0)).1 * Rb) ≤
      (Dδ * (2 : ℝ) ^ ((m : ℝ) - Kc)) * (T.right i - T.left i) := by
    intro i
    have h1 := hint' i
    have hpos : 0 ≤ Dδ * (2 : ℝ) ^ ((m : ℝ) - Kc) := by positivity
    calc 2 * ((dyadicScale (Kc : ℝ≥0)).1 * Rb) = (2 * Rb) * rscale Kc := by rw [hrK]; ring
      _ ≤ (Dδ * cI) * rscale Kc := mul_le_mul_of_nonneg_right hDδb (rscale_pos Kc).le
      _ = (Dδ * (2 : ℝ) ^ ((m : ℝ) - Kc)) * (cI * rscale m) := by
          rw [← two_rpow_sub_mul m Kc, two_rpow_neg_nat]; ring
      _ ≤ (Dδ * (2 : ℝ) ^ ((m : ℝ) - Kc)) * (T.right i - T.left i) :=
          mul_le_mul_of_nonneg_left h1 hpos
  have hsm : (dyadicScale (Kc : ℝ≥0)).1 * r7S RK Rρ (p.d + 1) ≤ 1 / 32 := by
    rw [hrK]
    have h1 : rscale Kc ≤ rscale C₀ := rscale_anti (le_trans (Nat.le_add_left C₀ m) hK₀)
    have h2 : rscale C₀ * (2 : ℝ) ^ C₀ = 1 := rscale_mul_two_pow C₀
    have h3 := (rscale_pos C₀).le
    calc rscale Kc * Sd1 ≤ rscale C₀ * Sd1 := mul_le_mul_of_nonneg_right h1 hSd10
      _ ≤ rscale C₀ * ((2 : ℝ) ^ C₀ / 32) := mul_le_mul_of_nonneg_left (by linarith) h3
      _ = 1 / 32 := by rw [← mul_div_assoc, h2]
  have hside : ∀ i, (dyadicScale (Kc : ℝ≥0)).1 * r7S RK Rρ (p.d + 1) < 2 * T.halfSide i := by
    intro i
    have h1 := hlongb i
    have h2 := r7_window_le_halfSide T i
    have h3 := T.halfSide_pos i
    have h4 : (dyadicScale (Kc : ℝ≥0)).1 * r7S RK Rρ (p.d + 1) ≤
        2 * ((dyadicScale (Kc : ℝ≥0)).1 * Rb) := by
      have := mul_le_mul_of_nonneg_left hSd1 hrpos.le
      rw [hRb_def]; linarith
    linarith
  -- the selection
  have hsel : ∀ c : Space p.d, ∃ (k : ℕ) (v : Space p.d),
      c ∈ openBox (fun _ => -2 - (dyadicScale (Kc : ℝ≥0)).1 * r7S RK Rρ 0)
        (fun _ => 2 + (dyadicScale (Kc : ℝ≥0)).1 * r7S RK Rρ 0) →
      R7SelSpec T (dyadicScale (Kc : ℝ≥0)).1 (r7S RK Rρ) c k v := by
    intro c
    by_cases hc : c ∈ openBox (fun _ => -2 - (dyadicScale (Kc : ℝ≥0)).1 * r7S RK Rρ 0)
        (fun _ => 2 + (dyadicScale (Kc : ℝ≥0)).1 * r7S RK Rρ 0)
    · obtain ⟨k, v, h⟩ := r7SelSpec_of_select T hrpos (r7S RK Rρ) hS00 hSmono hsm hG1 hG2 hside c hc
      exact ⟨k, v, fun _ => h⟩
    · exact ⟨0, c, fun h => absurd h hc⟩
  choose kc vcc hkv using hsel
  set vc : {z : Fin p.d → ℤ // z ∈ fineBlockBox p.d Kc Mb} → Space p.d :=
    fun z => vcc (cellCenter Kc z.1) with hvc
  set kz : {z : Fin p.d → ℤ // z ∈ fineBlockBox p.d Kc Mb} → Fin (p.d + 1) :=
    fun z => ⟨min (kc (cellCenter Kc z.1)) p.d, Nat.lt_succ_of_le (min_le_right _ _)⟩ with hkz
  have hspec : ∀ z : {z : Fin p.d → ℤ // z ∈ fineBlockBox p.d Kc Mb},
      cellCenter Kc z.1 ∈ openBox (fun _ => -2 - (dyadicScale (Kc : ℝ≥0)).1 * r7S RK Rρ 0)
        (fun _ => 2 + (dyadicScale (Kc : ℝ≥0)).1 * r7S RK Rρ 0) →
      R7SelSpec T (dyadicScale (Kc : ℝ≥0)).1 (r7S RK Rρ) (cellCenter Kc z.1) (kz z) (vc z) := by
    intro z hz
    have h := hkv _ hz
    have e : min (kc (cellCenter Kc z.1)) p.d = kc (cellCenter Kc z.1) := min_eq_left h.1
    show R7SelSpec T _ (r7S RK Rρ) (cellCenter Kc z.1) (min (kc (cellCenter Kc z.1)) p.d)
      (vcc (cellCenter Kc z.1))
    rw [e]; exact h
  -- the residual
  have hRosc' : ∀ t : ℕ, t ≤ p.d → r7r1 RK Rρ t + (1 + r7S RK Rρ t) + Rρ ≤ Rosc := by
    intro t ht
    have := hRbt t ht
    exact le_trans (by rw [hRb_def]; linarith) (le_max_right _ _)
  have hres := hmain Kc Mb n L m hmK hKn hL Sbox Rosc Rs0 Rb Rb (Dδ * (2 : ℝ) ^ ((m : ℝ) - Kc))
    hSbox3 hRosc' le_rfl hRbt hRbt (by positivity) hsm T hamb
    (fun i x hx j => le_trans (hG1 i hx j) (by norm_num)) hlongb hpen vc kz hspec
    (s10b2Scale (s10b2C P p.ρ Fd p.ξ.1 (Q p) η R p₀) n) lam
  -- the coefficient moments
  set Rr : ℝ := recordRatio (s10b2A P p.ρ Fd p.ξ.1 pm) (s10b2C P p.ρ Fd p.ξ.1 (Q p) η R p₀) n
    with hRr_def
  have hRr1 : 1 ≤ Rr := one_le_recordRatio _ _ n
  have hRR : refRR K p.ρ p.ξ.1 pm R η p₀ (n - Kc) ≤ Rr := by
    have h := refRR_sub_le_actual hW K hF p.ρ p.ξ.1 pm R η p₀ n Kc
    rw [hQa] at h
    exact h
  have hRR1 : 1 ≤ refRR K p.ρ p.ξ.1 pm R η p₀ (n - Kc) := by
    unfold refRR; exact one_le_recordRatio _ _ _
  have hlog0 : 0 ≤ Real.log Rr := Real.log_nonneg hRr1
  have hs0 : 0 ≤ 1 + Real.log Rr := by linarith
  have hsr : Real.posLog (refRR K p.ρ p.ξ.1 pm R η p₀ (n - Kc)) ≤ 1 + Real.log Rr := by
    have hl : Real.log (refRR K p.ρ p.ξ.1 pm R η p₀ (n - Kc)) ≤ Real.log Rr :=
      Real.log_le_log (by linarith) hRR
    unfold Real.posLog
    exact max_le (by linarith) (by linarith)
  obtain ⟨hPm, hP1, hM2i, hM2⟩ := hPcm Kc n L hKn hL vc kz (1 + Real.log Rr) hs0 hsr
  set Pc := r7Pc K p.ρ RK Rρ Mdep C0 p.ξ.1 p.ξ.1 pm R η p₀ Kc Mb n (Ym (n - Kc) L) Sbox Rosc 2 vc kz
    with hPc_def
  set M : Coord × CopySpace (fun _ : CellIdx p.d Kc Mb => Coord) → ℝ := fun q =>
    Finset.univ.sup' Finset.univ_nonempty (fun x : Fin 2 × CellIdx p.d Kc Mb => Pc x.1 x.2 q)
    with hM_def
  have hPM : ∀ q i S, Pc i S q ≤ M q := fun q i S =>
    Finset.le_sup' (fun x : Fin 2 × CellIdx p.d Kc Mb => Pc x.1 x.2 q) (Finset.mem_univ (i, S))
  have hM1 : ∀ q, 1 ≤ M q := fun q => le_trans (hP1 q 0 none) (hPM q 0 none)
  have hMm : Measurable M := by
    have h := Finset.measurable_sup' (Finset.univ_nonempty (α := Fin 2 × CellIdx p.d Kc Mb))
      (f := fun x : Fin 2 × CellIdx p.d Kc Mb => Pc x.1 x.2) (fun x _ => hPm x.1 x.2)
    convert h using 1
    ext q
    rw [Finset.sup'_apply]
  have hMi : Integrable M (stdP.prod (copyLaw (fun _ : CellIdx p.d Kc Mb => stdP))) := by
    refine hM2i.mono' hMm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    have h1 := hM1 q
    rw [Real.norm_of_nonneg (by linarith)]
    nlinarith
  refine ⟨r7Yb Kc Mb (Yg (n - Kc) L) (Ym (n - Kc) L) vc, Pc, M, fun z => ?_,
    fun q hq z => hCYf q hq Kc Mb (n - Kc) L vc z hL, hPm, hMm, hP1, hPM, hMi, hM2i, hM2, hres⟩
  exact ((measurable_cellBudget Kc Mb (vc z) (hYgm _ _)).add
    ((measurable_cellBudget Kc Mb (vc z) (hYmm _ _)).const_mul 2)).add measurable_const

/-- **The corrected field 1** (Proposition 9.3 / (9.8) on the cube, item 4's assembly): proved. -/
theorem s09_convBernsteinCube_holds (p : Parameters) : S09ConvBernsteinInputsCube p :=
  s09_convBernsteinCube_of_residual p (s09_convCellResidualCube_holds p)

end PositiveQMetric

#print axioms PositiveQMetric.s09_convCellResidualCube_holds
#print axioms PositiveQMetric.s09_convBernsteinCube_holds
