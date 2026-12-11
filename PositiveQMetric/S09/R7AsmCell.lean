import PositiveQMetric.S09.R7AsmDefs

/-!
# Round 7 (item 4): the per-cell residual from §8's nets and T09-2ii's penalty section

`r7_cell_residual`: from §8's hypotheses (as in `conv_active_increment_s08_face_unif_opt`) and T09-2ii's
(`t092ii_penalty_section`, `δ = 3η₇`, `c = ξ`, the templates of `r7_templates`), one set of constants and
budget variables such that, for every box size and every family member with the cube as ambient and
targets in `cbox 0 (3/2)` long enough, for **any** selection `(vc, kz)` satisfying `R7SelSpec` at the cells
near the cube, the per-cell residual `S09ConvCellResidual` holds with `Yb = r7Yb …` and `Pc = r7Pc …`.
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

set_option maxHeartbeats 4000000 in
/-- **The per-cell residual of item 4** (see the module docstring). -/
theorem r7_cell_residual (hd : 3 ≤ d) (Kn : NoiseKernel d) (ρ : Mollifier d)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → Kn.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ Kn ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {α : ℝ} (hα : 0 ≤ α) (hγ : 0 < 1 + ξ * α - ξ * annularQ Kn ξ - 3 * η₇) :
    ∃ (L₀ : ℕ) (Cg cg Cm cm : ℝ) (Yg Ym : ℕ → ℕ → Coord → ℝ≥0∞)
      (Mdep : Fin (d + 1) → ℕ → Coord → ℕ) (C0 : Fin (d + 1) → ℝ),
      1 ≤ L₀ ∧ 0 < Cg ∧ 0 < cg ∧ 0 < Cm ∧ 0 < cm ∧
      (∀ N L, Measurable (Yg N L)) ∧ (∀ N L, Measurable (Ym N L)) ∧
      (∀ q : ℝ, 1 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ (K Mb N L : ℕ) (z : Space d), L₀ ≤ L →
        ∫⁻ ω, cellBudget K Mb z (Yg N L) ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
          ENNReal.ofReal (Real.exp (Cq * L))) ∧
      (∀ q : ℝ, 1 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ (K Mb N L : ℕ) (z : Space d), L₀ ≤ L →
        ∫⁻ ω, cellBudget K Mb z (Ym N L) ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
          ENNReal.ofReal (Real.exp (Cq * L))) ∧
      (∀ t, 1 ≤ C0 t) ∧
      (∀ t N, Measurable (t092iiRefZ Kn (Mdep t) (r7r1 RK Rρ t + (1 + r7S RK Rρ t)) N)) ∧
      (∀ t, ∀ q : ℝ, 0 < q → ∃ Dq : ℝ, 0 ≤ Dq ∧ ∀ N : ℕ,
        Integrable (fun y => Real.exp (q * t092iiRefZ Kn (Mdep t)
          (r7r1 RK Rρ t + (1 + r7S RK Rρ t)) N y)) stdP ∧
        (∫ y, Real.exp (q * t092iiRefZ Kn (Mdep t) (r7r1 RK Rρ t + (1 + r7S RK Rρ t)) N y)
          ∂stdP) ≤ Dq) ∧
      ∀ (K Mb n L m : ℕ), m ≤ K → K ≤ n → L₀ ≤ L →
      ∀ (Sbox Rosc Rs0 Rs Rb D : ℝ), 3 ≤ Sbox →
        (∀ t : ℕ, t ≤ d → r7r1 RK Rρ t + (1 + r7S RK Rρ t) + Rρ ≤ Rosc) →
        Rs0 ≤ r7B RK Rρ + 2 → (∀ t : ℕ, t ≤ d → r7r1 RK Rρ t + r7S RK Rρ t ≤ Rs) →
        (∀ t : ℕ, t ≤ d → r7r1 RK Rρ t + r7S RK Rρ t ≤ Rb) → 0 < D →
        (dyadicScale (K : ℝ≥0)).1 * r7S RK Rρ (d + 1) ≤ 1 / 32 →
      ∀ (T : NetworkGeometry d), T.ambient = HigherDimLFPP.cube d →
        (∀ i, T.target i ⊆ cbox (0 : Space d) 2) →
        (∀ i, 2 * ((dyadicScale (K : ℝ≥0)).1 * Rb) ≤ T.right i - T.left i) →
        (∀ i, 2 * ((dyadicScale (K : ℝ≥0)).1 * Rb) ≤ D * (T.right i - T.left i)) →
      ∀ (vc : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Space d)
        (kz : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Fin (d + 1)),
        (∀ z, cellCenter K z.1 ∈ openBox (fun _ => -2 - (dyadicScale (K : ℝ≥0)).1 * r7S RK Rρ 0)
            (fun _ => 2 + (dyadicScale (K : ℝ≥0)).1 * r7S RK Rρ 0) →
          R7SelSpec T (dyadicScale (K : ℝ≥0)).1 (r7S RK Rρ) (cellCenter K z.1) (kz z) (vc z)) →
      ∀ (Cs : Scale) (lam : NetworkPenaltyParameter),
        S09ConvCellResidual Kn ρ Mb n K T ξ α Cs lam m L RK Rρ 0 Sbox Rosc Rs0 Rs Rb
          (3 * Cg + 6 * Cm) (min cg cm) (refRR Kn ρ ξ p R η₇ p₀ (n - K))
          (refB Kn ρ ξ p R η₇ p₀ (n - K)) ξ⁻¹ D
          (r7Yb K Mb (Yg (n - K) L) (Ym (n - K) L) vc)
          (r7Pc Kn ρ RK Rρ Mdep C0 ξ ξ p R η₇ p₀ K Mb n (Ym (n - K) L) Sbox Rosc 2 vc kz) := by
  classical
  obtain ⟨hB0, hS00, hSmono, hS0, hr0one, hr01, hlink, hbig, hbig2, hRs0', hRbt, hRb1, hRbS, -⟩ :=
    r7_templates (d := d) hRK hRρ
  -- the graph increment, uniform over the templates
  obtain ⟨L₁, Cg, cg, hL₁, hCg, hcg, Yg, hYgm, hmomg, hmain⟩ :=
    conv_active_increment_s08_face_unif_opt hd Kn ρ hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1 hθ
      hpSmall hsmall (fun t : Fin (d + 1) => r7r0 RK Rρ t) (fun t : Fin (d + 1) => r7r1 RK Rρ t)
      (fun _ => (1 : ℝ)) (fun t : Fin (d + 1) => r7S RK Rρ t) (fun t => by linarith [hr0one t])
      (fun t => hr01 t) (fun _ => one_pos) (fun t => hr0one t) one_pos (fun t => hbig t)
  -- the mark nets
  obtain ⟨L₂, Cm, cm, hL₂, hCm, hcm, Ym, hYmm, hmomm, hnets⟩ :=
    s08_cell_nets_orth_unif_win hd Kn ρ hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1 hθ hpSmall hsmall
      (fun t : Fin (d + 1) => r7r0 RK Rρ t) (fun t : Fin (d + 1) => r7r1 RK Rρ t)
      (fun _ => (1 : ℝ)) (fun t => by linarith [hr0one t]) (fun t => hr01 t) (fun _ => one_pos)
      (fun t => hr0one t)
  -- T09-2ii at every template
  have hρpt : ∀ v : Space d, Rρ + 1 ≤ ‖v‖ → ρ.1 v = 0 := by
    intro v hv
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hρ hmem
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  have hT2 := fun t : Fin (d + 1) => t092ii_penalty_section Kn ρ hRK hK (Rρ := Rρ + 1)
    (by linarith) hρpt hRρ hρ hξ hR hp₀ hp₁ hθ1 hθ hsmall (r₀ := r7r0 RK Rρ t) (r₁ := r7r1 RK Rρ t)
    (η := 1 + r7S RK Rρ t) (by linarith [hr0one t, hr01 t]) (by linarith [hS0 t]) (hbig2 t)
    (delta := 3 * η₇) (alpha := α) (η₇ := η₇) (c := ξ) (by linarith) hα hγ hη₇ (by linarith) hξ le_rfl
  choose Mdep C0 hC0 hZm hZmom hT2main using hT2
  refine ⟨max L₁ L₂, Cg, cg, Cm, cm, Yg, Ym, Mdep, C0, le_trans hL₁ (le_max_left _ _), hCg, hcg,
    hCm, hcm, hYgm, hYmm, fun q hq => ?_, fun q hq => ?_, hC0, fun t N => hZm t N, hZmom, ?_⟩
  · obtain ⟨Cq, hCq, h⟩ := hmomg q hq
    exact ⟨Cq, hCq, fun K Mb N L z hL => h K Mb N L z (le_trans (le_max_left _ _) hL)⟩
  · obtain ⟨Cq, hCq, h⟩ := hmomm q hq
    exact ⟨Cq, hCq, fun K Mb N L z hL => h K Mb N L z (le_trans (le_max_right _ _) hL)⟩
  intro K Mb n L m hmK hKn hL Sbox Rosc Rs0 Rs Rb D hSbox hRosc hRs0 hRs hRb hD hsm T hamb htarg
    hlong hDlong vc kz hsel Cs lam
  set r := (dyadicScale (K : ℝ≥0)).1 with hrdef
  have hr0 : 0 < r := (dyadicScale (K : ℝ≥0)).2
  have hrK : r = rscale K := dyadicScale_nat K
  have hRosc' : ∀ t : Fin (d + 1), r7r1 RK Rρ t + 1 + Rρ ≤ Rosc := fun t => by
    have := hRosc t (Nat.lt_succ_iff.mp t.2); linarith [hS0 t]
  have hA1 := hmain K Mb n L m hmK hKn (le_trans (le_max_left _ _) hL) 0 Sbox Rosc hRosc' vc
  have hA2 := hnets K Mb n L hKn (le_trans (le_max_right _ _) hL) vc
  have hA3 := ae_all_iff.2 (fun t : Fin (d + 1) => hT2main t K Mb n m hmK hKn)
  obtain ⟨C2g, -, hm2g⟩ := hmomg 2 one_lt_two
  obtain ⟨C2m, -, hm2m⟩ := hmomm 2 one_lt_two
  have hA4 := r7_budget_ae_ne_top K Mb (hYgm (n - K) L) two_pos (fun z => ne_top_of_le_ne_top
    ENNReal.ofReal_ne_top (hm2g K Mb (n - K) L z (le_trans (le_max_left _ _) hL))) vc
  have hA5 := r7_budget_ae_ne_top K Mb (hYmm (n - K) L) two_pos (fun z => ne_top_of_le_ne_top
    ENNReal.ofReal_ne_top (hm2m K Mb (n - K) L z (le_trans (le_max_right _ _) hL))) vc
  unfold S09ConvCellResidual
  filter_upwards [hA1, hA2, hA3, hA4, hA5] with q hq1 hq2 hq3 hq4 hq5
  intro z hzbox ε G hε hε2 hnear hact
  have hgood := hq1.1
  have eOld : convOldFields Kn ρ Mb n K q = convOld Kn ρ Mb n K q := convOldFields_eq_convOld hgood
  have eNew : convRcR Kn ρ Mb n K (q.1, blockMerge (cellEnum d K Mb)
      (Function.update (fun j => copyZ j q.2) (some z) (copyZ' (some z) q.2))) =
      convNew Kn ρ Mb n K (some z) q := convRcR_update_eq_convNew hgood (some z)
  have eOld' : convRcR Kn ρ Mb n K (q.1, blockMerge (cellEnum d K Mb) (fun j => copyZ j q.2)) =
      convOld Kn ρ Mb n K q := eOld
  rw [eOld] at hnear
  have e2 : (convOldFields Kn ρ Mb n K q).2 = (convOld Kn ρ Mb n K q).2 := congrArg Prod.snd eOld
  -- the cell is near the cube
  have hS0B : r7S RK Rρ 0 = r7B RK Rρ := by simp [r7S]
  have hc : cellCenter K z.1 ∈ openBox (fun _ => -2 - r * r7S RK Rρ 0)
      (fun _ => 2 + r * r7S RK Rρ 0) := by
    by_contra hfar
    apply hact
    have hS0' : 1 / 2 + RK + Rρ < r7S RK Rρ 0 := by rw [hS0B]; unfold r7B; linarith
    have := r7_far_cell_free (Mb := Mb) hKn hRK hRρ hS0' z (by rwa [← hrK])
    rw [← hamb] at this
    exact G.graph_subset.trans this
  obtain ⟨-, hvc, clG, sgG, hsgG, hbandG, hallG, hmsel⟩ := hsel z hc
  have hkd : ((kz z : ℕ)) ≤ d := Nat.lt_succ_iff.mp (kz z).2
  have hSk : r * r7S RK Rρ (kz z) ≤ 1 / 32 :=
    le_trans (mul_le_mul_of_nonneg_left (hSmono (by omega)) hr0.le) hsm
  have hS0k : r * r7S RK Rρ 0 ≤ 1 / 32 :=
    le_trans (mul_le_mul_of_nonneg_left (hSmono (by omega)) hr0.le) hsm
  have hrSk0 : 0 ≤ r * r7S RK Rρ (kz z) := mul_nonneg hr0.le (hS0 _)
  -- boxes
  have hc_box : cellCenter K z.1 ∈ Osc.box (0 : Space d) Sbox := by
    intro j
    have h := hc j
    simp only at h
    have h0 : (0 : Space d) j = 0 := rfl
    rw [h0, sub_zero, abs_le]
    constructor <;> linarith [h.1, h.2]
  have hv_box : vc z ∈ Osc.box (0 : Space d) Sbox := by
    intro j
    have h := hc j
    simp only at h
    have h1 := hvc j
    rw [abs_le] at h1
    have h0 : (0 : Space d) j = 0 := rfl
    rw [h0, sub_zero, abs_le]
    constructor <;> linarith [h.1, h.2, h1.1, h1.2]
  -- oscillations
  set Gq := coarseBufferOsc (cellCoarseField Kn K Mb) 0 Sbox Rosc K q.1 with hGq
  set Xv := cellCoarseField Kn K Mb (vc z) q.1 with hXv
  set Xc := cellCoarseField Kn K Mb (cellCenter K z.1) q.1 with hXc
  have hG0 : 0 ≤ Gq := coarseBufferOsc_nonneg _ _ _ _ _ _
  have hoscv := cell_coarse_osc_le (Mb := Mb) Kn ρ hρ hRρ hKn 0 (r₁ := r7r1 RK Rρ (kz z)) (η := 1)
    (hRosc' (kz z)) (by linarith [hr0one (kz z), hr01 (kz z)]) hv_box q.1
  have hoscc := cell_coarse_osc_le (Mb := Mb) Kn ρ hρ hRρ hKn 0 (r₁ := r7r1 RK Rρ (kz z))
    (η := 1 + r7S RK Rρ (kz z)) (hRosc _ hkd) (by linarith [hr0one (kz z), hr01 (kz z), hS0 (kz z)])
    hc_box q.1
  have hXvc : |Xv - Xc| ≤ Gq := by
    have hcont : ∀ h' : Coord, Continuous fun x => cellCoarseField Kn K Mb x h' := fun h' =>
      (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (h', 0))).continuous
    have hr2 : r = (2 : ℝ) ^ (-(K : ℝ)) := by rw [hrdef, dyadicScale_natCast_val]; rfl
    have hSR : r7S RK Rρ (kz z) ≤ Rosc := by
      have := hRosc _ hkd; linarith [hr0one (kz z), hr01 (kz z)]
    refine abs_sub_le_coarseBufferOsc (cellCoarseField Kn K Mb) hcont 0 K q.1 hc_box ?_ ?_
    · intro j
      rw [← hr2]
      exact (hvc j).trans (by nlinarith)
    · intro j
      rw [← hr2, sub_self, abs_zero]
      have : 0 ≤ Rosc := le_trans (hS0 _) hSR
      positivity
  -- lengths
  have hr1Rb : r7r1 RK Rρ (kz z) ≤ Rb := by have := hRb _ hkd; linarith [hS0 (kz z)]
  have hrr1 : r * r7r1 RK Rρ (kz z) ≤ r * Rb := mul_le_mul_of_nonneg_left hr1Rb hr0.le
  have hr1pos : 0 < r * r7r1 RK Rρ (kz z) := mul_pos hr0 (by linarith [hr0one (kz z), hr01 (kz z)])
  have hlen1 : ∀ i, 2 * (r * r7r1 RK Rρ (kz z)) ≤ T.right i - T.left i := fun i =>
    le_trans (by linarith) (hlong i)
  have hDlen1 : ∀ i, 2 * (r * r7r1 RK Rρ (kz z)) ≤ D * (T.right i - T.left i) := fun i =>
    le_trans (by linarith) (hDlong i)
  have hρw : ∀ i, r * r7r1 RK Rρ (kz z) ≤ 3 / 4 * T.halfSide i := by
    intro i
    have h1 := abs_le.mp (T.left_buffer i)
    have h2 := abs_le.mp (T.right_buffer i)
    have h3 := hlen1 i
    have h4 := T.halfSide_pos i
    linarith [h1.1, h1.2, h2.1, h2.2]
  -- the old minimizing sections
  set fo : Fin 2 → Space d → ℝ := fun i x =>
    (s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α).val x with hfo
  set fn : Fin 2 → Space d → ℝ := fun i x =>
    (s06_fieldBarrier (convNew Kn ρ Mb n K (some z) q).1 m n (T.center i) α).val x with hfn
  set xs : Fin 2 → ℝ → Space d := fun i => r7xs (G.mark i) (T.coordinate i) (fo i) with hxs
  set Eset : Fin 2 → Set ℝ := fun i => {t | t ∈ Icc (T.left i) (T.right i) ∧
    xs i t ∈ obox (vc z) (r * r7r1 RK Rρ (kz z))} with hEset
  have hcov : ∀ i, ∀ t ∈ Icc (T.left i) (T.right i), ∃ y ∈ (G.mark i).trace, y (T.coordinate i) = t :=
    fun i t ht => by obtain ⟨y, hy, hyt⟩ := G.covers i ht; exact ⟨y, hy, hyt⟩
  have hrefB : 0 < refB Kn ρ ξ p R η₇ p₀ (n - K) := t092ii_refB_pos Kn ρ p hR η₇ hp₀ hp₁ (n - K)
  have hPc1 : ∀ i, 1 ≤ r7Pc Kn ρ RK Rρ Mdep C0 ξ ξ p R η₇ p₀ K Mb n (Ym (n - K) L) Sbox Rosc 2 vc kz
      i (some z) q := by
    intro i
    simp only [r7Pc]
    have h1 := hC0 (kz z)
    have h2 := Real.posLog_nonneg (x := refB Kn ρ ξ p R η₇ p₀ (n - K) *
      (cellBudget K Mb (vc z) (Ym (n - K) L) q.2).toReal / t092iiEnv Kn ρ ξ p₀ R η₇ (n - K))
    have h3 := t092iiRefZ_nonneg Kn (Mdep (kz z)) (r7r1 RK Rρ (kz z) + (1 + r7S RK Rρ (kz z))) (n - K)
      (cellPoint K Mb (cellCenter K z.1) q)
    have h4 := t092ii_depthSupMax_nonneg (t092iiOldH Kn K Mb) 0 2 n K q
    have h5 : 0 ≤ 2 * ξ * (2 * Gq) := by positivity
    have h6 : 1 ≤ C0 (kz z) + ξ + 3 := by linarith
    have h7 : 1 ≤ 1 + Real.posLog (refB Kn ρ ξ p R η₇ p₀ (n - K) *
      (cellBudget K Mb (vc z) (Ym (n - K) L) q.2).toReal / t092iiEnv Kn ρ ξ p₀ R η₇ (n - K)) +
        t092iiRefZ Kn (Mdep (kz z)) (r7r1 RK Rρ (kz z) + (1 + r7S RK Rρ (kz z))) (n - K)
          (cellPoint K Mb (cellCenter K z.1) q) +
        (2 * ξ * (2 * Gq) + 2 * depthSupMax (t092iiOldH Kn K Mb) 0 2 n K q) := by linarith
    nlinarith
  -- the per-mark data
  have hmd : ∀ i : Fin 2, ∃ (A' : Set (Space d)) (K' : PolygonalTrace (Space d)) (B : ℝ≥0∞)
      (Zc : ℝ → ℝ) (Aa : ℝ) (J : Set ℝ), B ≠ ⊤ ∧
      ((G.mark i).trace ∩ obox (vc z) (r * r7r0 RK Rρ (kz z)) = ∅ ∨
        (SurgeryOut (G.mark i) (vc z) (r * r7r0 RK Rρ (kz z)) (r * r7r1 RK Rρ (kz z)) A' K'.trace
            (fun y => ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)) B ∧
          A' ⊆ T.target i ∧
          Disjoint A' (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ ∧
          Ioo (vc z (T.coordinate i) - r * r7r1 RK Rρ (kz z))
              (vc z (T.coordinate i) + r * r7r1 RK Rρ (kz z)) ∩ Icc (T.left i) (T.right i) ⊆
            T.coord i '' K'.trace)) ∧
      (Eset i = ∅ ∨ MarkPenData T i (Eset i) J D Zc Aa ξ K'.trace (fn i)) ∧
      B ≤ ENNReal.ofReal (3 * Cm * refRR Kn ρ ξ p R η₇ p₀ (n - K) * Real.exp (-(cm * Real.log 2) * L)) *
          ENNReal.ofReal (Real.exp (ξ * (Xv + Gq))) * (ENNReal.ofReal (Real.exp (ξ * (Xv - Gq))))⁻¹ *
          (∫⁻ y in G.graph.trace ∩ (cbox (vc z) (r * r7r1 RK Rρ (kz z)) \
              obox (vc z) (r * r7r0 RK Rρ (kz z))),
            ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)
              ∂(Measure.hausdorffMeasure 1)) +
        ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (Xv + Gq))) *
          (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ (n - K)) * cellBudget K Mb (vc z) (Ym (n - K) L) q.2)) +
        ENNReal.ofReal (r * Real.exp (ξ * (Xv + Gq)) * refB Kn ρ ξ p R η₇ p₀ (n - K) / 3) ∧
      1 ≤ Aa ∧
      1 + Real.log Aa ≤ r7Pc Kn ρ RK Rρ Mdep C0 ξ ξ p R η₇ p₀ K Mb n (Ym (n - K) L) Sbox Rosc 2 vc kz
        i (some z) q := by
    intro i
    have hSk1 : r * r7r1 RK Rρ (kz z) ≤ r * r7S RK Rρ ((kz z : ℕ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [hlink (kz z)]) hr0.le
    have hSk0 : r * r7r0 RK Rρ (kz z) ≤ r * r7S RK Rρ ((kz z : ℕ) + 1) :=
      le_trans (mul_le_mul_of_nonneg_left (hr01 (kz z)).le hr0.le) hSk1
    rcases hmsel i with hfar | ⟨clM, sgM, hsgM, hbandM, hallM, hvM, hfaceM⟩
    · -- the target is far: the mark is untouched
      refine ⟨∅, T.straightMark i, 0, fun _ => 0, 1, ∅, ENNReal.zero_ne_top, Or.inl ?_, Or.inl ?_,
        zero_le, le_rfl, ?_⟩
      · apply eq_empty_of_subset_empty
        intro y hy
        have hy' : y ∈ T.target i ∩ obox (vc z) (r * r7S RK Rρ ((kz z : ℕ) + 1)) :=
          ⟨G.mark_subset_target i hy.1, fun j => lt_of_lt_of_le (hy.2 j) hSk0⟩
        rw [hfar] at hy'
        exact hy'
      · apply eq_empty_of_subset_empty
        rintro t ⟨ht, hxt⟩
        have hmem := (r7xs_spec (G.mark i) (T.coordinate i) (fo i) (hcov i t ht)).1
        have hy' : xs i t ∈ T.target i ∩ obox (vc z) (r * r7S RK Rρ ((kz z : ℕ) + 1)) :=
          ⟨G.mark_subset_target i hmem, fun j => lt_of_lt_of_le (hxt j) hSk1⟩
        rw [hfar] at hy'
        exact hy'
      · rw [Real.log_one, add_zero]; exact hPc1 i
    · -- the mark net at the moved centre
      obtain ⟨core, hnetA, hmassA, hwinA⟩ := hq2.2 (kz z) clM (fun j => decide (sgM j = 1))
        (T.coordinate i) z Xv Gq hoscv
      rw [s08Orthant_sgOf hsgM] at hnetA
      beta_reduce at hnetA hmassA hwinA
      have hnetA' := hnetA
      rw [e2] at hnetA'
      have hU : (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ ⊆
          obox (vc z) (r * (r7r0 RK Rρ (kz z) - 1)) := by
        have := r7_free_compl_subset (Mb := Mb) hKn hRK hRρ z (s := r7S RK Rρ (kz z)) (v := vc z)
          (a := r7r0 RK Rρ (kz z) - 1) (by rw [← hrK]; exact hvc) (by linarith [hbig (kz z)])
        rwa [← hrK] at this
      have hwin : Ioo (vc z (T.coordinate i) - r * r7r1 RK Rρ (kz z))
            (vc z (T.coordinate i) + r * r7r1 RK Rρ (kz z)) ∩ Icc (T.left i) (T.right i) ⊆
          T.coord i '' core.trace := by
        by_cases hj : T.coordinate i ∈ clM
        · rw [window_inter_interval_empty T i (hfaceM _ hj) (hρw i)]
          exact empty_subset _
        · exact inter_subset_left.trans (hwinA hj)
      have hsub_band : blockHomothety (vc z) r '' ((fun x => vc z + x) ''
          (s08Band (r7r0 RK Rρ (kz z) - 1) (r7r1 RK Rρ (kz z) + 1) ∩ s08Orthant clM sgM)) ⊆
          T.target i := by
        refine subset_trans (image_mono (image_mono ?_)) (hbandM (r7r0 RK Rρ (kz z) - 1))
        exact fun x hx => ⟨⟨fun j => lt_of_lt_of_le (hx.1.1 j) (by linarith [hlink (kz z)]),
          hx.1.2⟩, hx.2⟩
      obtain ⟨hS, hAT, hAU, hwin', hBle⟩ :=
        mark_surgery_target G i hr0 (hr01 (kz z)) hnetA' hallM hsub_band hU hwin
      have hinvfin : (ENNReal.ofReal (Real.exp (ξ * (Xv - Gq))))⁻¹ ≠ ⊤ :=
        ENNReal.inv_ne_top.2 (by simpa using Real.exp_pos (ξ * (Xv - Gq)))
      have hmb : ∫⁻ x in (G.mark i).trace ∩ (cbox (vc z) (r * r7r1 RK Rρ (kz z)) \
            obox (vc z) (r * r7r0 RK Rρ (kz z))),
          ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val x)
            ∂(Measure.hausdorffMeasure 1) ≠ ⊤ :=
        ne_top_of_le_ne_top (G.density_mass_lt_top (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)).ne
          (lintegral_mono_set (inter_subset_left.trans (G.mark_subset_graph i)))
      by_cases hj : T.coordinate i ∈ clM
      · -- the window misses `[left, right]`: no affected levels
        refine ⟨_, core, _, fun _ => 0, 1, ∅, ?_, Or.inr ⟨hS, hAT, hAU, hwin'⟩, Or.inl ?_,
          hBle.trans le_self_add, le_rfl, ?_⟩
        · exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
            ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hinvfin) hmb, ENNReal.mul_ne_top
            ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
              ENNReal.ofReal_ne_top (hq5 z)))⟩
        · apply eq_empty_of_subset_empty
          rintro t ⟨ht, hxt⟩
          have hcoord := (r7xs_spec (G.mark i) (T.coordinate i) (fo i) (hcov i t ht)).2
          have h1 : |r7xs (G.mark i) (T.coordinate i) (fo i) t (T.coordinate i) -
              vc z (T.coordinate i)| < r * r7r1 RK Rρ (kz z) := hxt (T.coordinate i)
          rw [hcoord, abs_lt] at h1
          have hemp := window_inter_interval_empty T i (hfaceM _ hj) (hρw i)
          have hmem : t ∈ Ioo (vc z (T.coordinate i) - r * r7r1 RK Rρ (kz z))
              (vc z (T.coordinate i) + r * r7r1 RK Rρ (kz z)) ∩ Icc (T.left i) (T.right i) :=
            ⟨⟨by linarith, by linarith⟩, ht⟩
          rw [hemp] at hmem
          exact hmem
        · rw [Real.log_one, add_zero]; exact hPc1 i
      · -- T09-2ii's section at the cell centre (`v_j = c_j`)
        have hvj : vc z (T.coordinate i) = cellCenter K z.1 (T.coordinate i) := hvM _ hj
        have hwinc : Ioo (cellCenter K z.1 (T.coordinate i) - r * r7r1 RK Rρ (kz z))
            (cellCenter K z.1 (T.coordinate i) + r * r7r1 RK Rρ (kz z)) ⊆
            (fun x : Space d => x (T.coordinate i)) '' core.trace := by
          rw [← hvj]; exact hwinA hj
        have hcore_band : core.trace ⊆ blockHomothety (cellCenter K z.1) r ''
            ((fun x => cellCenter K z.1 + x) '' s08Band (r7r0 RK Rρ (kz z) - (1 + r7S RK Rρ (kz z)))
              (r7r1 RK Rρ (kz z) + (1 + r7S RK Rρ (kz z)))) := by
          have h2 := r7_band_shift (X := s08Orthant clM sgM) (a := r7r0 RK Rρ (kz z) - 1)
            (b := r7r1 RK Rρ (kz z) + 1) hr0 hvc
          have e1 : r7r0 RK Rρ (kz z) - 1 - r7S RK Rρ (kz z) =
              r7r0 RK Rρ (kz z) - (1 + r7S RK Rρ (kz z)) := by ring
          have e2' : r7r1 RK Rρ (kz z) + 1 + r7S RK Rρ (kz z) =
              r7r1 RK Rρ (kz z) + (1 + r7S RK Rρ (kz z)) := by ring
          rw [e1, e2'] at h2
          exact hnetA.2.1.trans h2
        have hcore_box : core.trace ⊆ Osc.box (0 : Space d) 2 := by
          intro y hy j
          have h3 : |y j - (0 : Space d) j| ≤ 2 := htarg i (hAT (hnetA'.2.1 hy)) j
          show |y j - (0 : Space d) j| ≤ 2
          linarith
        have hc₀ : T.center i ∈ Osc.box (0 : Space d) 2 := by
          have hmemT : T.center i ∈ T.target i := fun j' => by
            rw [sub_self, abs_zero]; exact (T.halfSide_pos i).le
          intro j
          have h3 : |T.center i j - (0 : Space d) j| ≤ 2 := htarg i hmemT j
          show |T.center i j - (0 : Space d) j| ≤ 2
          linarith
        have hosc2 : ∀ u ∈ cbox (0 : Space d) (r7r1 RK Rρ (kz z) + (1 + r7S RK Rρ (kz z))),
            |coarseMollification ρ (n : ℝ≥0)
                (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (q.1, 0)))
                (cellCenter K z.1 + (dyadicScale (K : ℝ≥0)).1 • u) - Xv| ≤ 2 * Gq := by
          intro u hu
          have h1 : |coarseMollification ρ (n : ℝ≥0)
                (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (q.1, 0)))
                (cellCenter K z.1 + (dyadicScale (K : ℝ≥0)).1 • u) - Xc| ≤ Gq := hoscc u hu
          have h2 := abs_sub_le (coarseMollification ρ (n : ℝ≥0)
                (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (q.1, 0)))
                (cellCenter K z.1 + (dyadicScale (K : ℝ≥0)).1 • u)) Xc Xv
          rw [abs_sub_comm Xc Xv] at h2
          linarith
        have hmass2 : core.mass (fun x => ENNReal.ofReal
              ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K q).2).val x)) ≤
            ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
              (ENNReal.ofReal (Real.exp (ξ * (Xv + 2 * Gq))) *
                ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ (n - K) *
                  (cellBudget K Mb (vc z) (Ym (n - K) L) q.2).toReal)) := by
          refine hmassA.trans ?_
          rw [ENNReal.ofReal_mul hrefB.le, ENNReal.ofReal_toReal (hq5 z)]
          gcongr
          linarith
        obtain ⟨h1A, hlogA, sec, hsec, htailA⟩ := (hq3 (kz z)).2 z (T.center i) 2 (T.coordinate i) Xv
          (2 * Gq) (refB Kn ρ ξ p R η₇ p₀ (n - K) * (cellBudget K Mb (vc z) (Ym (n - K) L) q.2).toReal)
          core hc₀ hcore_box (by positivity) (by positivity) hosc2 hnetA.1.isPreconnected hcore_band
          hwinc hmass2
        have hfn_cont : Continuous (fn i) :=
          (s06_fieldBarrier (convNew Kn ρ Mb n K (some z) q).1 m n (T.center i) α).val.continuous
        have hfn0 : ∀ x, 0 ≤ fn i x := fun x =>
          (s06_fieldBarrier (convNew Kn ρ Mb n K (some z) q).1 m n (T.center i) α).property x
        obtain ⟨hZcm, hZc0, hZtail, hZcross⟩ := penalty_data_section core (T.coordinate i) hfn_cont hfn0
          measure_Ioo_lt_top hwinc hsec htailA
        refine ⟨_, core, _, _, _, Ioo (cellCenter K z.1 (T.coordinate i) - r * r7r1 RK Rρ (kz z))
            (cellCenter K z.1 (T.coordinate i) + r * r7r1 RK Rρ (kz z)), ?_,
          Or.inr ⟨hS, hAT, hAU, hwin'⟩, Or.inr ⟨?_, measurableSet_Ioo, measure_Ioo_lt_top, ?_, ?_, hZcm,
            hZc0, h1A, hZtail, hZcross⟩, hBle.trans le_self_add, h1A, hlogA⟩
        · exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
            ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hinvfin) hmb, ENNReal.mul_ne_top
            ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
              ENNReal.ofReal_ne_top (hq5 z)))⟩
        · rintro t ⟨ht, hxt⟩
          have hcoord := (r7xs_spec (G.mark i) (T.coordinate i) (fo i) (hcov i t ht)).2
          have h1 : |r7xs (G.mark i) (T.coordinate i) (fo i) t (T.coordinate i) -
              vc z (T.coordinate i)| < r * r7r1 RK Rρ (kz z) := hxt (T.coordinate i)
          rw [hcoord, hvj, abs_lt] at h1
          exact ⟨by linarith, by linarith⟩
        · rw [Real.volume_real_Ioo_of_le (by linarith)]; linarith
        · rw [Real.volume_real_Ioo_of_le (by linarith)]; linarith [hDlen1 i]
  choose A' K' B Zc Aa J hmd' using hmd
  have hrefB : 0 < refB Kn ρ ξ p R η₇ p₀ (n - K) := t092ii_refB_pos Kn ρ p hR η₇ hp₀ hp₁ (n - K)
  have hδ₀ : 0 < r * Real.exp (ξ * (Xv + Gq)) * refB Kn ρ ξ p R η₇ p₀ (n - K) / 3 := by positivity
  have hA : blockHomothety (vc z) r '' ((fun x => vc z + x) ''
      (s08Band (r7r0 RK Rρ (kz z) - 1 - 1) (r7r1 RK Rρ (kz z) + 1 + 1) ∩ s08OrthantInt clG sgG)) ⊆
      T.ambient := by
    rw [hamb, cube_eq_openBox]
    refine subset_trans (image_mono (image_mono ?_)) (hbandG (r7r0 RK Rρ (kz z) - 1 - 1))
    exact fun x hx => ⟨⟨fun j => lt_of_lt_of_le (hx.1.1 j) (hlink (kz z)), hx.1.2⟩, hx.2⟩
  have hAO : T.ambient ∩ cbox (vc z) (r * r7r1 RK Rρ (kz z)) ⊆
      blockHomothety (vc z) r '' ((fun x => vc z + x) '' s08OrthantInt clG sgG) := by
    intro x hx
    have hx1 := hx.1
    rw [hamb, cube_eq_openBox] at hx1
    exact hallG hx1
  have hN : ∀ i, volume ((G.mark i).flatLevels (T.coordinate i)) = 0 := fun i =>
    ((G.mark i).flatLevels_finite _).measure_zero _
  have hx : ∀ i, ∀ t ∈ Icc (T.left i) (T.right i), t ∉ (G.mark i).flatLevels (T.coordinate i) →
      xs i t ∈ (G.mark i).trace ∧ T.coord i (xs i t) = t ∧
        ∀ y ∈ (G.mark i).trace, T.coord i y = t → fo i (xs i t) ≤ fo i y := fun i t ht hfl =>
    ⟨(r7xs_spec _ _ _ (hcov i t ht)).1, (r7xs_spec _ _ _ (hcov i t ht)).2,
      r7xs_min _ _ _ (hcov i t ht) hfl⟩
  have hEm : ∀ i, MeasurableSet (Eset i) := fun i =>
    measurableSet_r7E (G.mark i) (T.coordinate i)
      (s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α).val.continuous.measurable
      (G.covers i) (HigherDimLFPP.DGZ.isOpen_obox _ _).measurableSet
  obtain ⟨dpen, hdpen, hinc⟩ := hq1.2 (kz z) clG sgG hsgG z hv_box hvc T α Cs lam hε.le G hnear hA
    hAO hδ₀ A' K' B (fun i => (hmd' i).1) (fun i => (hmd' i).2.1) hlen1 xs
    (fun i => (G.mark i).flatLevels (T.coordinate i)) hN hx Eset J (fun i => rfl) hEm hD Zc Aa hξ
    (fun i => (hmd' i).2.2.1)
  have hRbpos : 0 ≤ Rb := le_trans (by linarith [hr0one (kz z), hr01 (kz z), hS0 (kz z)]) hr1Rb
  refine ⟨dpen, fun i => ⟨(hdpen i).1, ?_⟩, ?_⟩
  · obtain ⟨hd0, hzero, hpos, hxδ⟩ := hdpen i
    have hlenpos : 0 < T.right i - T.left i := sub_pos.mpr (T.interval_pos i)
    have hbar : r7Bar Kn ρ Mb n K m T α i q = fo i := by
      funext x
      simp only [r7Bar, hfo, eOld]
    have hOO : obox (vc z) (r * r7r1 RK Rρ (kz z)) ⊆ obox (cellCenter K z.1) (r * Rb) := by
      intro y hy j
      have h1 := hy j
      have h2 := hvc j
      have h3 := abs_sub_le (y j) (vc z j) (cellCenter K z.1 j)
      have h4 : r * r7r1 RK Rρ (kz z) + r * r7S RK Rρ (kz z) ≤ r * Rb := by
        have := hRb _ hkd
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left this hr0.le
      linarith
    have hfrac_le : volume.real (Eset i) / (T.right i - T.left i) ≤
        r7Frac Kn ρ Mb n K m T α G Rb i z q := by
      unfold r7Frac
      rw [hbar]
      exact div_le_div_of_nonneg_right
        (volume_r7E_le (G.mark i) (T.coordinate i) (fo i) (G.covers i) hOO) hlenpos.le
    have hfrac_D : r7Frac Kn ρ Mb n K m T α G Rb i z q ≤ D := by
      unfold r7Frac
      rw [div_le_iff₀ hlenpos]
      refine le_trans ?_ (hDlong i)
      have hsub : {t | t ∈ Icc (T.left i) (T.right i) ∧ (G.mark i).minSection (T.coordinate i)
          (r7Bar Kn ρ Mb n K m T α i q) t ∈ obox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * Rb)} ⊆
          Ioo (cellCenter K z.1 (T.coordinate i) - r * Rb) (cellCenter K z.1 (T.coordinate i) + r * Rb) := by
        rintro t ⟨ht, hmem⟩
        have hc := ((G.mark i).minSection_spec (T.coordinate i) (r7Bar Kn ρ Mb n K m T α i q)
          (G.covers i)).1 t ht
        have h1 : |(G.mark i).minSection (T.coordinate i) (r7Bar Kn ρ Mb n K m T α i q) t
            (T.coordinate i) - cellCenter K z.1 (T.coordinate i)| < r * Rb := hmem (T.coordinate i)
        rw [hc, abs_lt] at h1
        exact ⟨by linarith, by linarith⟩
      have hrRb : 0 ≤ r * Rb := mul_nonneg hr0.le hRbpos
      calc _ ≤ volume.real (Ioo (cellCenter K z.1 (T.coordinate i) - r * Rb)
            (cellCenter K z.1 (T.coordinate i) + r * Rb)) := measureReal_mono hsub measure_Ioo_lt_top.ne
        _ = 2 * (r * Rb) := by rw [Real.volume_real_Ioo_of_le (by linarith)]; ring
    exact r7_dpen_le_ddMaj hξ le_rfl (hmd' i).2.2.2.2.1 (hmd' i).2.2.2.2.2 (hPc1 i)
      (div_nonneg measureReal_nonneg hlenpos.le) hfrac_le hfrac_D le_rfl hzero hpos hxδ
  · rw [eNew, eOld', eOld]
    refine hinc.trans ?_
    have hF := networkF_pos T (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)
      (fun i => s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α) Cs lam
    have hband_le : (∫⁻ y in G.graph.trace ∩ (cbox (vc z) (r * r7r1 RK Rρ (kz z)) \
          obox (vc z) (r * r7r0 RK Rρ (kz z))),
        ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)
          ∂(Measure.hausdorffMeasure 1)) ≤
        ∫⁻ y in G.graph.trace ∩ (cbox (cellCenter K z.1) (r * Rs) \ obox (cellCenter K z.1) (r * Rs0)),
          ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)
            ∂(Measure.hausdorffMeasure 1) := by
      apply lintegral_mono_set
      rintro y ⟨hyG, hyc, hyo⟩
      refine ⟨hyG, fun j => ?_, fun hyo' => hyo (fun j => ?_)⟩
      · have h1 : |y j - vc z j| ≤ r * r7r1 RK Rρ (kz z) := hyc j
        have h2 := hvc j
        have h3 := abs_sub_le (y j) (vc z j) (cellCenter K z.1 j)
        have h4 : r * r7r1 RK Rρ (kz z) + r * r7S RK Rρ (kz z) ≤ r * Rs := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hRs _ hkd) hr0.le
        show |y j - cellCenter K z.1 j| ≤ r * Rs
        linarith
      · have h1 : |y j - cellCenter K z.1 j| < r * Rs0 := hyo' j
        have h2 := hvc j
        have h3 := abs_sub_le (y j) (cellCenter K z.1 j) (vc z j)
        rw [abs_sub_comm (cellCenter K z.1 j) (vc z j)] at h3
        have h4 : r * Rs0 + r * r7S RK Rρ (kz z) ≤ r * r7r0 RK Rρ (kz z) := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (by linarith [hRs0' (kz z)]) hr0.le
        show |y j - vc z j| < r * r7r0 RK Rρ (kz z)
        linarith
    have hbandc_fin : (∫⁻ y in G.graph.trace ∩ (cbox (cellCenter K z.1) (r * Rs) \
        obox (cellCenter K z.1) (r * Rs0)),
          ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)
            ∂(Measure.hausdorffMeasure 1)) ≠ ⊤ :=
      ne_top_of_le_ne_top (G.density_mass_lt_top (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)).ne
        (lintegral_mono_set inter_subset_left)
    have hXle : Xv ≤ Xc + Gq := by have := (abs_le.mp hXvc).2; linarith
    have hrr0 : 0 ≤ refRR Kn ρ ξ p R η₇ p₀ (n - K) := (recordRatio_pos _ _ _).le
    have hconv := r7_rhs_convert (L := (L : ℝ)) (c := min cg cm) hξ hr0 hrefB hrr0 hCg.le hCm.le
      (Nat.cast_nonneg L) (min_le_left _ _) (min_le_right _ _) hXle hband_le hbandc_fin (hq4 z) (hq5 z)
      (B0 := B 0) (B1 := B 1) (by
        intro B' hB'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB'
        rcases hB' with rfl | rfl
        exacts [(hmd' 0).2.2.2.1, (hmd' 1).2.2.2.1])
    gcongr ?_ + _ + _
    apply Real.log_le_log (by positivity)
    gcongr
    exact hconv

end PositiveQMetric

#print axioms PositiveQMetric.r7_cell_residual
