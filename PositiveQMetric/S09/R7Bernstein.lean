import PositiveQMetric.S09.R7Residual
import PositiveQMetric.S09.BridgedConvLaw
import PositiveQMetric.S09.T092iiMoments
import PositiveQMetric.S10.B2_Vanishing
import PositiveQMetric.S19.InternalConvergence

/-!
# Round 7 (item 4): (9.8) for the convolution objective on cube families, from the per-cell residual

`network_bernstein_conv_of_residual`: §10's `S10B2NetworkBernsteinInput` for the convolution objective
(`H = srcH Hs`, `X = srcX ρ Fd`, `Cs = s10b2Scale C`, `Rr = recordRatio A C` with §8's `A = s08SrcA`,
`C = s08SrcC`) on every family whose ambient is the reference cube `HigherDimLFPP.cube d`, given the
per-cell residual `S09ConvCellResidual` for every admissible `(n, m, T, λ, K, L)`. All routine choices of
item 4 are made here: the working box `Sbox` and the block box `Mb` (every cell that can be active has its
centre in `Osc.box 0 Sbox`; the outer cell is never active), the shell radii `ρi < ρo` with `Rosc ≥ ρo + Rρ`,
`pt K (some z) = cellCenter K z`, `2^{1-K}ρo ≤ c_I 2^{-m}` from `K ≥ m + C₀`, the scale relations
(`refB_div_env_le_actual`, `refB_sub_div_C_le`, `refRR_sub_le_actual`), the moment order `q₀`, and the
constants of `network_bernstein_conv_cellActiveSel`.
-/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP (Osc.box)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- The cell points used for the Gaussian truncation: the cell centres (`0` at the outer cell). -/
def r7pt (Mb : ℕ) : (K : ℕ) → CellIdx d K Mb → Space d := fun K S =>
  match S with
  | none => 0
  | some z => cellCenter K z.1

omit [NeZero d] in
theorem two_rpow_neg_nat (m : ℕ) : (2 : ℝ) ^ (-(m : ℝ)) = rscale m := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, rscale, inv_pow]

omit [NeZero d] in
theorem two_rpow_sub_mul (m K : ℕ) :
    (2 : ℝ) ^ ((m : ℝ) - K) * (2 : ℝ) ^ (-(m : ℝ)) = rscale K := by
  rw [← Real.rpow_add (by norm_num), show (m : ℝ) - K + -(m : ℝ) = -(K : ℝ) by ring,
    two_rpow_neg_nat]

omit [NeZero d] in
theorem rscale_add (a b : ℕ) : rscale (a + b) = rscale a * rscale b := by
  unfold rscale; rw [pow_add]

omit [NeZero d] in
theorem rscale_anti {a b : ℕ} (h : a ≤ b) : rscale b ≤ rscale a := by
  unfold rscale
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

omit [NeZero d] in
theorem r7_obox_two_subset {Mb : ℕ} {RK Rρ a : ℝ} (hMb : 1 + RK + Rρ ≤ Mb) (ha : a ≤ Rρ) :
    obox (0 : Space d) 2 ⊆ obox (0 : Space d) ((Mb : ℝ) + 1 - RK - a) := by
  intro x hx j
  have h1 := hx j
  have h2 : (2 : ℝ) ≤ (Mb : ℝ) + 1 - RK - a := by linarith
  exact lt_of_lt_of_le h1 h2

omit [NeZero d] in
theorem r7_out_inactive {K Mb n : ℕ} {RK Rρ Sbox : ℝ} (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hSbox : 7 / 2 + RK + Rρ ≤ Sbox) (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb})
    (hz : cellCenter K z.1 ∉ Osc.box (0 : Space d) Sbox) :
    obox (0 : Space d) 2 ⊆ convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z) := by
  intro x hx
  by_contra hxf
  have hrK1 : rscale K ≤ 1 := rscale_le_one K
  have hrn1 : (dyadicScale (n : ℝ≥0)).1 ≤ 1 := by rw [dyadicScale_nat]; exact rscale_le_one n
  have hrn0 : 0 ≤ (dyadicScale (n : ℝ≥0)).1 := (dyadicScale (n : ℝ≥0)).2.le
  have hrK0 : 0 ≤ rscale K := (rscale_pos K).le
  have hlt : rscale K * (1 / 2 + RK) + (dyadicScale (n : ℝ≥0)).1 * Rρ < 3 / 2 + RK + Rρ := by
    have e1 : rscale K * (1 / 2 + RK) ≤ 1 / 2 + RK := by
      have := mul_le_mul_of_nonneg_right hrK1 (by linarith : (0 : ℝ) ≤ 1 / 2 + RK)
      linarith
    have e2 : (dyadicScale (n : ℝ≥0)).1 * Rρ ≤ Rρ := by
      have := mul_le_mul_of_nonneg_right hrn1 hRρ
      linarith
    linarith
  have hsub := convFree_compl_subset_obox (K := K) (Mb := Mb) (Rk := RK)
    (a := (dyadicScale (n : ℝ≥0)).1 * Rρ) hRK z hlt
  have hxo := hsub hxf
  apply hz
  intro j
  have h1 := hx j
  have h2 := hxo j
  have h1' : |x j| < 2 := by simpa using h1
  rw [abs_lt] at h1' h2
  show |cellCenter K z.1 j - (0 : Space d) j| ≤ Sbox
  have h0 : (0 : Space d) j = 0 := rfl
  rw [h0, sub_zero, abs_le]
  constructor <;> linarith

omit [NeZero d] in
theorem r7_long {m K C₀ : ℕ} {ρo cI len : ℝ} (hρo : 0 ≤ ρo) (hC₀ : 2 * ρo ≤ cI * (2 : ℝ) ^ C₀)
    (hK₀ : m + C₀ ≤ K) (h1 : cI * rscale m ≤ len) :
    2 * (rscale K * ρo) ≤ len := by
  have hK' : rscale K ≤ rscale m * rscale C₀ := by
    rw [← rscale_add]; exact rscale_anti hK₀
  have h2 : rscale C₀ * (2 : ℝ) ^ C₀ = 1 := by unfold rscale; rw [← mul_pow]; norm_num
  have hr0 := (rscale_pos C₀).le
  have hC₀' : 2 * ρo * rscale C₀ ≤ cI := by
    calc 2 * ρo * rscale C₀ ≤ cI * (2 : ℝ) ^ C₀ * rscale C₀ := mul_le_mul_of_nonneg_right hC₀ hr0
      _ = cI := by rw [mul_assoc, mul_comm ((2 : ℝ) ^ C₀), h2, mul_one]
  calc 2 * (rscale K * ρo) = 2 * ρo * rscale K := by ring
    _ ≤ 2 * ρo * (rscale m * rscale C₀) := mul_le_mul_of_nonneg_left hK' (by positivity)
    _ = (2 * ρo * rscale C₀) * rscale m := by ring
    _ ≤ cI * rscale m := mul_le_mul_of_nonneg_right hC₀' (rscale_pos m).le
    _ ≤ len := h1

/-- **(9.8) for the convolution objective on cube families, from the per-cell residual.** -/
theorem network_bernstein_conv_of_residual (hd : 3 ≤ d) (Kn : NoiseKernel d) (ρ : Mollifier d)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → Kn.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ) (hQ : 0 < annularQ Kn ξ)
    (p : ℝ) {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {α CW cI : ℝ} (hCW : 0 ≤ CW) (hcI : 0 < cI) (InFamily : ℕ → NetworkGeometry d → Prop)
    (hfam : ∀ m T, InFamily m T → T.ambient = HigherDimLFPP.cube d ∧
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W Kn ⟨1, zero_lt_one⟩ Fd)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W Kn k (Hs k))
    (Mb : ℕ) (hMb : 1 + RK + Rρ ≤ Mb) {Sbox Rosc ρi ρo : ℝ} (hSbox : 7 / 2 + RK + Rρ ≤ Sbox)
    (hρio : ρi < ρo) (hRosc : ρo + Rρ ≤ Rosc) (hinner : 1 / 2 + RK + Rρ < ρi)
    (C₀ L₀ : ℕ) (hL₀ : 1 ≤ L₀) (hC₀ : 2 * ρo ≤ cI * (2 : ℝ) ^ C₀)
    {Rs0 Rs Rb Ccoef c Cent Aco Dδ : ℝ} (hCcoef : 0 ≤ Ccoef) (hc : 0 < c) (hRb : 0 ≤ Rb)
    (hCent : 0 < Cent) (hAco : 1 ≤ Aco) (hDδ : 0 < Dδ) (hDδb : 2 * Rb ≤ Dδ * cI)
    (CYf : ℝ → ℝ) (hCYf : ∀ q, 0 ≤ CYf q)
    (hres : ∀ (n m : ℕ) (T : NetworkGeometry d) (lam : NetworkPenaltyParameter) (K L : ℕ),
      InFamily m T → m ≤ n → m + C₀ ≤ K → K ≤ n → L₀ ≤ L →
      ∃ (Yb : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} →
          CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ≥0∞)
        (Pc : Fin 2 → CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ)
        (M : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ),
        (∀ z, Measurable (Yb z)) ∧
        (∀ q : ℝ, 1 < q → ∀ z, ∫⁻ ω, Yb z ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
          ENNReal.ofReal (Real.exp (CYf q * L))) ∧
        (∀ i S, Measurable (Pc i S)) ∧ Measurable M ∧ (∀ p i S, 1 ≤ Pc i S p) ∧
        (∀ p i S, Pc i S p ≤ M p) ∧
        Integrable M (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) ∧
        Integrable (fun p => M p ^ 2) (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) ∧
        (∫ p, M p ^ 2 ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP)))) ≤
          (Aco * ((K : ℝ) + (1 + Real.log (recordRatio (s08SrcA P ξ p ρ Fd)
            (s08SrcC P ξ (annularQ Kn ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) n)) + L + 1)) ^ 2 ∧
        S09ConvCellResidual Kn ρ Mb n K T ξ α
          (s10b2Scale (s08SrcC P ξ (annularQ Kn ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) n) lam m L RK Rρ
          0 Sbox Rosc Rs0 Rs Rb Ccoef c (refRR Kn ρ ξ p R η₇ p₀ (n - K))
          (refB Kn ρ ξ p R η₇ p₀ (n - K)) Cent (Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) Yb Pc) :
    S10B2NetworkBernsteinInput P ξ α (srcH Hs (fun k => (hH k).continuous)) (srcX ρ Fd)
      (s10b2Scale (s08SrcC P ξ (annularQ Kn ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd))
      (recordRatio (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ Kn ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd))
      InFamily := by
  classical
  set Cenv := s08SrcC P ξ (annularQ Kn ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd with hCenv
  set Rr := recordRatio (s08SrcA P ξ p ρ Fd) Cenv with hRr_def
  set Cs := s10b2Scale Cenv with hCs_def
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hp0 : 0 < ENNReal.ofReal p₀ := ENNReal.ofReal_pos.mpr hp₀
  have hp1 : ENNReal.ofReal p₀ < 1 := ENNReal.ofReal_lt_one.mpr hp₁
  have hCpos : ∀ N, 0 < Cenv N := fun N =>
    crossingEnvelope_pos (s08SrcQuantile_pos hF ρ hRpos hp0 hp1) _ N
  have hCsv : ∀ N, (Cs N).val = Cenv N := fun N => by
    rw [hCs_def, s10b2Scale_eq (hCpos N)]
  have hRr1 : ∀ n, 1 ≤ Rr n := fun n => one_le_recordRatio _ _ n
  -- the scale relations
  set δ : ℝ := ξ * annularQ Kn ξ / 2 with hδ_def
  have hδ : 0 < δ := by positivity
  obtain ⟨Kr, hKr, hbC⟩ := refB_sub_div_C_le hd hW Kn hF ρ hH hK hRK hRρ hρ hξ p hR hη₇ hp₀ hp₁
    hθ1 hθ hpSmall hδ
  -- the moment order
  set gc : ℝ := (d : ℝ) * Real.log 2 with hgc_def
  have hgc0 : 0 < gc := by
    have : (0 : ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d))
    exact mul_pos this (Real.log_pos (by norm_num))
  set aT : ℝ := ξ * annularQ Kn ξ - δ with haT_def
  have haT : 0 < aT := by rw [haT_def, hδ_def]; linarith [mul_pos hξ hQ]
  have hrate := gaussianTruncationRate_pos haT hξ
  set qo : ℕ := ⌈4 * gc / gaussianTruncationRate aT ξ⌉₊ + 1 with hqo_def
  have hqo1 : 1 ≤ qo := by omega
  have hqrate : gc / (qo : ℝ) ≤ gaussianTruncationRate aT ξ / 4 := by
    have hq0 : (0 : ℝ) < qo := by exact_mod_cast (show 0 < qo by omega)
    have hceil : 4 * gc / gaussianTruncationRate aT ξ ≤ (qo : ℝ) := by
      rw [hqo_def]; push_cast
      linarith [Nat.le_ceil (4 * gc / gaussianTruncationRate aT ξ)]
    rw [div_le_iff₀ hq0]
    rw [div_le_iff₀ hrate] at hceil
    linarith
  -- the crossing moments of `Fx`
  have hρvan : ∀ v : Space d, Rρ + 1 ≤ ‖v‖ → ρ.1 v = 0 := by
    intro v hv
    by_contra hne
    have hmem : v ∈ tsupport ρ.1 := subset_tsupport _ hne
    have := hρ hmem
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  set Mbx : ℕ := ⌈ρo⌉₊ + 1 with hMbx
  have hMbx1 : 1 ≤ Mbx := by omega
  have hρi0 : 0 ≤ ρi := by linarith
  have hboxA : cbox (0 : Space d) ρo ⊆ obox (0 : Space d) Mbx := by
    intro x hx i
    have h1 := hx i
    have h2 : ρo < (Mbx : ℝ) := by
      rw [hMbx]; push_cast; linarith [Nat.le_ceil ρo]
    linarith
  obtain ⟨Mmom, hMmom, hZ⟩ := cellZconv_moment Kn ρ hRK hK (by linarith : (0 : ℝ) ≤ Rρ + 1) hρvan
    hξ hR hp₀ hp₁ hθ1 hθ hsmall hMbx1 0 hρi0 hρio hboxA (1 - ξ * annularQ Kn ξ) η₇
    (s := ((4 * qo : ℕ) : ℝ)) (by positivity)
  set Cq := CYf ((4 * qo : ℕ) : ℝ) with hCq_def
  set Eexp := Cq / 2 + Real.log (Real.sqrt ((2 : ℝ) ^ (4 * qo) * (1 + Mmom))) with hEexp_def
  have hEexp0 : 0 ≤ Eexp := by
    have hA1 : 1 ≤ Real.sqrt ((2 : ℝ) ^ (4 * qo) * (1 + Mmom)) := by
      rw [Real.one_le_sqrt]
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (2 : ℝ) ^ (4 * qo) * (1 + Mmom) :=
          mul_le_mul (one_le_pow₀ (by norm_num)) (by linarith) zero_le_one (by positivity)
    have := Real.log_nonneg hA1
    have := hCYf ((4 * qo : ℕ) : ℝ)
    rw [hEexp_def]; positivity
  -- the remaining constants
  set k : ℝ := max (max 1 (Kr / 2)) ((((⌈2 * ρo⌉₊ + 1) ^ d : ℕ)) : ℝ) with hk_def
  have hk0 : 0 ≤ k := le_trans zero_le_one (le_trans (le_max_left _ _) (le_max_left _ _))
  set Θ : ℝ := Ccoef * (((⌈2 * Rs⌉₊ + 1) ^ d : ℕ) : ℝ) with hΘ_def
  have hΘ0 : 0 ≤ Θ := mul_nonneg hCcoef (Nat.cast_nonneg _)
  set Bx : ℝ := (((⌈2 * Rb⌉₊ + 1) ^ d : ℕ) : ℝ) with hBx_def
  have hBx0 : 0 < Bx := by rw [hBx_def]; exact_mod_cast pow_pos (Nat.succ_pos _) d
  set N : ℝ := 1 + (2 * Mb + 3 : ℝ) ^ d with hN_def
  have hN0 : 0 ≤ N := by positivity
  have hSbox0 : 0 ≤ Sbox := by linarith
  have hRosc0 : 0 ≤ Rosc := by linarith
  refine network_bernstein_conv_cellActiveSel (C := 3 * ξ) (aT := aT) (k := k) (N := N) (gc := gc)
    (Eexp := Eexp) (Θ := Θ) (carm := c) (Dδ := Dδ) (Bx := Bx) (Cent := Cent) (Aco := Aco) (qo := qo)
    Kn ρ Mb hCW hcI Cs Rr hRr1 InFamily
    (fun m T hT => ⟨(hfam m T hT).2.1, (hfam m T hT).2.2⟩) hW hF hH (fun _ _ => 0) hSbox0 hRosc0
    (r7pt Mb) hK hRρ hρ C₀ L₀ (by positivity) haT hξ hqo1 hN0 hk0 hqrate hc hΘ0 hDδ hBx0 hAco
    hEexp0 hCent le_rfl le_rfl ?_
  intro n m T lam K L hT hmn hK₀ hKn hL
  obtain ⟨hamb, -, hint⟩ := hfam m T hT
  obtain ⟨Yb, Pc, M, hYbm, hYmom, hPm, hMm, hP1, hPM, hMi, hM2i, hM2, hres'⟩ :=
    hres n m T lam K L hT hmn hK₀ hKn hL
  have hL1 : 1 ≤ L := le_trans hL₀ hL
  have hmK : m ≤ K := le_trans (Nat.le_add_right m C₀) hK₀
  have hrK : (dyadicScale (K : ℝ≥0)).1 = rscale K := dyadicScale_nat K
  have hrK1 : rscale K ≤ 1 := rscale_le_one K
  have hrn1 : (dyadicScale (n : ℝ≥0)).1 ≤ 1 := by rw [dyadicScale_nat]; exact rscale_le_one n
  have hrn0 : 0 ≤ (dyadicScale (n : ℝ≥0)).1 := (dyadicScale (n : ℝ≥0)).2.le
  have hint' : ∀ i, cI * rscale m ≤ T.right i - T.left i := fun i => by
    rw [← two_rpow_neg_nat]; exact hint i
  have hcube : HigherDimLFPP.cube d = obox (0 : Space d) 2 := s19_cube_eq_obox d
  refine blockDataActiveSel_of_residual Kn ρ hRK hρ hRρ hKn hL1 T hξ (Cs n) lam 0 hρio hRosc hinner
    hp₀ hp₁ hR (1 - ξ * annularQ Kn ξ) η₇ (bB := refB Kn ρ ξ p R η₇ p₀ (n - K)) (Rn := Rr n)
    (Kr := Kr) (Q := annularQ Kn ξ) (δ := δ)
    (t092ii_refB_pos Kn ρ p hR η₇ hp₀ hp₁ (n - K)).le hKr (le_trans zero_le_one (hRr1 n))
    (refB_div_env_le_actual hW Kn hF ρ ξ p hR η₇ hp₀ hp₁ n K) ?_ (by linarith)
    (le_max_left _ _) (le_max_right _ _) hCcoef (by unfold refRR; exact le_trans zero_le_one (one_le_recordRatio _ _ _))
    (refRR_sub_le_actual hW Kn hF ρ ξ p R η₇ p₀ n K) le_rfl hRb hCent.le ?_ le_rfl ?_ hYbm
    (hCYf _) hMmom.le (fun z => hYmom _ (by
      have : (4 : ℝ) ≤ ((4 * qo : ℕ) : ℝ) := by
        have : 4 ≤ 4 * qo := by omega
        exact_mod_cast this
      linarith) z)
    (fun z => (hZ K Mb n hKn _).1) (fun z => (hZ K Mb n hKn _).2) le_rfl hPm hMm hP1 hPM hMi hM2i
    hM2 ?_ ?_ hres' (r7pt Mb K) (fun z => rfl)
  · -- `refB / C_n`
    rw [hCsv n]; exact hbC n K hKn
  · -- the penalty box
    intro i
    have h1 := hint' i
    have hpos : 0 ≤ Dδ * (2 : ℝ) ^ ((m : ℝ) - K) := by positivity
    calc 2 * ((dyadicScale (K : ℝ≥0)).1 * Rb) = (2 * Rb) * rscale K := by rw [hrK]; ring
      _ ≤ (Dδ * cI) * rscale K := mul_le_mul_of_nonneg_right hDδb (rscale_pos K).le
      _ = (Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) * (cI * rscale m) := by
          rw [← two_rpow_sub_mul m K, two_rpow_neg_nat]; ring
      _ ≤ (Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) * (T.right i - T.left i) :=
          mul_le_mul_of_nonneg_left h1 hpos
  · -- the long intervals
    intro i
    rw [hrK]
    exact r7_long (le_of_lt (lt_of_le_of_lt (by positivity) (lt_trans hinner hρio))) hC₀ hK₀ (hint' i)
  · -- the outer cell
    rw [hamb, hcube]
    exact r7_obox_two_subset hMb (by nlinarith)
  · -- cells outside the working box are never active
    intro z hz
    rw [hamb, hcube]
    exact r7_out_inactive hRK hRρ hSbox z hz

end PositiveQMetric

#print axioms PositiveQMetric.network_bernstein_conv_of_residual
