import PositiveQMetric.S09.BridgedConvIncrement

/-!
# The `u` clauses of `S09ConvBlockDataActiveSel` in their final form (bridged)

`u_sel_bound`: the two branches of `u_S` — the local one `u ≤ e^{2ξG}(b/𝓔)Y Z` with `b/𝓔 ≤ R`
(`refB_div_env_le_actual`) and the global one `u ≤ core/F ≤ core/(2C_n)` with
`b/C_n ≤ K_r 2^{(1−ξQ+δ)K} R` (`refB_sub_div_C_le`) — give
`u ≤ (max 1 (K_r/2) R Fx) (e^{CG} min 1 (2^{-(ξQ−δ)K} e^{ξX}))` with `Fx = Y(1+Z)` (`cellFx`).
`u_sum_sel_bound`: the sum clause `Σ_S u_S ≤ N_d R max Fx e^{CG}`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

theorem dyadic_mul_pow2 (K : ℕ) (a δ : ℝ) :
    (dyadicScale (K : ℝ≥0)).1 * pow2 ((1 - a + δ) * K) = (2 : ℝ) ^ (-(a - δ) * (K : ℝ)) := by
  rw [dyadicScale_natCast_val, cutoffScale, pow2, ← Real.rpow_add (by norm_num)]
  congr 1
  ring

/-- **Both branches of `u_S` in the `min` form.** -/
theorem u_sel_bound {u F Cn b env Kr R ξ G X Y Z Q δ C : ℝ} {K : ℕ}
    (hξ : 0 ≤ ξ) (hG : 0 ≤ G) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hb : 0 ≤ b) (hCn : 0 < Cn)
    (hKr : 0 < Kr) (hR : 0 ≤ R) (hCξ : 2 * ξ ≤ C) (hF : 2 * Cn ≤ F)
    (hle : u ≤ ((dyadicScale (K : ℝ≥0)).1 * (Real.exp (ξ * (X + G)) * (b * Y))) / F)
    (hloc : u ≤ Real.exp (2 * ξ * G) * (b / env) * Y * Z)
    (hbenv : b / env ≤ R)
    (hbC : b / Cn ≤ Kr * pow2 ((1 - ξ * Q + δ) * K) * R) :
    u ≤ (max 1 (Kr / 2) * R * (Y * (1 + Z))) *
      (Real.exp (C * G) * min 1 ((2 : ℝ) ^ (-(ξ * Q - δ) * (K : ℝ)) * Real.exp (ξ * X))) := by
  set s := (dyadicScale (K : ℝ≥0)).1 with hs
  have hs0 : 0 < s := (dyadicScale (K : ℝ≥0)).2
  have hYZ : 0 ≤ Y * Z := mul_nonneg hY hZ
  have hloc' : u ≤ Real.exp (2 * ξ * G) * R * (Y * Z) := by
    refine hloc.trans ?_
    have h1 : Real.exp (2 * ξ * G) * (b / env) ≤ Real.exp (2 * ξ * G) * R :=
      mul_le_mul_of_nonneg_left hbenv (Real.exp_pos _).le
    calc Real.exp (2 * ξ * G) * (b / env) * Y * Z = Real.exp (2 * ξ * G) * (b / env) * (Y * Z) := by
          ring
      _ ≤ Real.exp (2 * ξ * G) * R * (Y * Z) := mul_le_mul_of_nonneg_right h1 hYZ
  have hcore0 : 0 ≤ s * (Real.exp (ξ * (X + G)) * (b * Y)) := by positivity
  have hglob : u ≤ Real.exp (ξ * G) * (Kr / 2 * R * (2 : ℝ) ^ (-(ξ * Q - δ) * (K : ℝ))) *
      Real.exp (ξ * X) * Y := by
    refine hle.trans ?_
    have h2C : 0 < 2 * Cn := by linarith
    have hstep1 : s * (Real.exp (ξ * (X + G)) * (b * Y)) / F ≤
        s * (Real.exp (ξ * (X + G)) * (b * Y)) / (2 * Cn) :=
      div_le_div_of_nonneg_left hcore0 h2C hF
    have hexp : Real.exp (ξ * (X + G)) = Real.exp (ξ * X) * Real.exp (ξ * G) := by
      rw [← Real.exp_add]; ring_nf
    have heq : s * (Real.exp (ξ * (X + G)) * (b * Y)) / (2 * Cn) =
        (s * Real.exp (ξ * X) * Real.exp (ξ * G) * Y / 2) * (b / Cn) := by
      rw [hexp]; field_simp
    have hA0 : 0 ≤ s * Real.exp (ξ * X) * Real.exp (ξ * G) * Y / 2 := by positivity
    have hstep2 := mul_le_mul_of_nonneg_left hbC hA0
    have heq2 : (s * Real.exp (ξ * X) * Real.exp (ξ * G) * Y / 2) *
        (Kr * pow2 ((1 - ξ * Q + δ) * K) * R) =
        Real.exp (ξ * G) * (Kr / 2 * R * (s * pow2 ((1 - ξ * Q + δ) * K))) *
          Real.exp (ξ * X) * Y := by ring
    rw [hs, dyadic_mul_pow2] at heq2
    rw [← hs] at heq2
    calc s * (Real.exp (ξ * (X + G)) * (b * Y)) / F
        ≤ s * (Real.exp (ξ * (X + G)) * (b * Y)) / (2 * Cn) := hstep1
      _ = (s * Real.exp (ξ * X) * Real.exp (ξ * G) * Y / 2) * (b / Cn) := heq
      _ ≤ _ := hstep2
      _ = _ := heq2
  have hFxZ : Y * Z ≤ Y * (1 + Z) := by nlinarith
  have hFx1 : Y ≤ Y * (1 + Z) := by nlinarith
  exact u_min_combine hξ hG hR hY hZ hCξ (by positivity) hFxZ hFx1 hloc' hglob

/-- **The sum clause** in the block-data form. -/
theorem u_sum_sel_bound {su Nd ξ G b env R Fm C : ℝ} (hNd : 0 ≤ Nd) (hG : 0 ≤ G) (hCξ : 2 * ξ ≤ C)
    (hFm : 0 ≤ Fm) (hbenv : b / env ≤ R) (hb : 0 ≤ b / env)
    (hsum : su ≤ Nd * (Real.exp (2 * ξ * G) * (b / env) * Fm)) :
    su ≤ Nd * R * Fm * Real.exp (C * G) := by
  refine hsum.trans ?_
  have he : Real.exp (2 * ξ * G) ≤ Real.exp (C * G) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCξ hG)
  have h1 : Real.exp (2 * ξ * G) * (b / env) ≤ Real.exp (C * G) * R :=
    mul_le_mul he hbenv hb (Real.exp_pos _).le
  calc Nd * (Real.exp (2 * ξ * G) * (b / env) * Fm) ≤ Nd * (Real.exp (C * G) * R * Fm) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hFm) hNd
    _ = Nd * R * Fm * Real.exp (C * G) := by ring

end PositiveQMetric

namespace PositiveQMetric

open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges

theorem coarseBufferOsc_nonneg {d : ℕ} {Ω : Type*} (H : Space d → Ω → ℝ) (x₀ : Space d) (S R : ℝ)
    (K : ℕ) (ω : Ω) : 0 ≤ coarseBufferOsc H x₀ S R K ω :=
  Real.iSup_nonneg fun _ => abs_nonneg _

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem convCoreTerm_eq (Kn : NoiseKernel d) (K Mb : ℕ) (x₀ : Space d) (Sbox Rosc ξ : ℝ) {b : ℝ}
    (hb : 0 ≤ b)
    (Yb : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ≥0∞)
    (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb})
    (p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) :
    convCoreTerm Kn K Mb x₀ Sbox Rosc ξ b Yb z p =
      (dyadicScale (K : ℝ≥0)).1 * (Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) p.1 +
        coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K p.1)) * (b * (Yb z p.2).toReal)) := by
  unfold convCoreTerm
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (dyadicScale (K : ℝ≥0)).2.le, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal hb]

/-- **The `u` clauses of `S09ConvBlockDataActiveSel` for the `u` of `conv_u_clauses`** (with
`Fx = cellFx`, `k = max 1 (K_r/2)`, `a_T = ξQ − δ`, `C ≥ 2ξ`). -/
theorem conv_u_sel (Kn : NoiseKernel d) (ρ : Mollifier d) {K Mb n : ℕ} (x₀ : Space d)
    (Sbox Rosc : ℝ) {ξ p₀ : ℝ} {R : ℕ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (hR : 0 < R)
    (chiA eta ρo ρi : ℝ)
    (F : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ) {Cn b Kr Rn C Q δ : ℝ}
    (hξ : 0 ≤ ξ) (hb : 0 ≤ b) (hCn : 0 < Cn) (hKr : 0 < Kr) (hRn : 0 ≤ Rn) (hCξ : 2 * ξ ≤ C)
    (hF : ∀ p, 2 * Cn ≤ F p)
    (Yb : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ≥0∞)
    (hbenv : b / crossingEnvelope (lowCrossingQuantile stdP (convField ρ (refFine Kn)) ξ p₀ R)
      (chiA - eta) (n - K) ≤ Rn)
    (hbC : b / Cn ≤ Kr * pow2 ((1 - ξ * Q + δ) * K) * Rn)
    (u : CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ)
    (hu_none : ∀ p, u none p = 0)
    (hu_le : ∀ z p, u (some z) p ≤ convCoreTerm Kn K Mb x₀ Sbox Rosc ξ b Yb z p / F p)
    (hu_loc : ∀ z p, u (some z) p ≤
      Real.exp (2 * ξ * coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K p.1) *
        (b / crossingEnvelope (lowCrossingQuantile stdP (convField ρ (refFine Kn)) ξ p₀ R)
          (chiA - eta) (n - K)) * (Yb z p.2).toReal *
        cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi K Mb n (cellCenter K z.1) p.2)
    (pt : CellIdx d K Mb → Space d) (hpt : ∀ z, pt (some z) = cellCenter K z.1) :
    ∀ S h ω, u S (h, ω) ≤ (max 1 (Kr / 2) * Rn * cellFx Kn ρ ξ p₀ R chiA eta ρo ρi K Mb n Yb S ω) *
      (Real.exp (C * coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K h) *
        min 1 ((2 : ℝ) ^ (-(ξ * Q - δ) * (K : ℝ)) *
          Real.exp (ξ * cellCoarseField Kn K Mb (pt S) h))) := by
  rintro (_ | z) h ω
  · rw [hu_none, cellFx_none]; simp
  · rw [cellFx_some, hpt]
    have hle := hu_le z (h, ω)
    rw [convCoreTerm_eq Kn K Mb x₀ Sbox Rosc ξ hb Yb z (h, ω)] at hle
    exact u_sel_bound (G := coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K h)
      (X := cellCoarseField Kn K Mb (cellCenter K z.1) h) hξ
      (coarseBufferOsc_nonneg _ _ _ _ _ _) ENNReal.toReal_nonneg
      (cellZconv_nonneg Kn ρ hp₀ hp₁ hR chiA eta 0 ρo ρi K Mb n _ ω) hb hCn hKr hRn hCξ (hF _) hle
      (hu_loc z (h, ω)) hbenv hbC

end PositiveQMetric

#print axioms PositiveQMetric.u_sel_bound
#print axioms PositiveQMetric.u_sum_sel_bound
#print axioms PositiveQMetric.conv_u_sel
