import LBMHigherDim.GMC.L1Phase.EnginePair
import LBMHigherDim.GMC.Ident.Kernel2

/-!
# The good-points engine: the limit of `E[J^A J^B]` (packet LBM-GMC1; blueprint L1, Theorem L1.7 step 3)

`GoodPairHyp`: the covariance hypotheses ((A1)–(A4) of the blueprint, two scales) for a pair of regularizations `A, B`
and good variables `G` on `B̄(0,R)`, with common limits `κ` (`Cov(Z(G k z), Z(A ε x)) → κ(G k z, x)`) and `K`
(`Cov(Z(A ε x), Z(B δ y)) → K(x,y)`, `x ≠ y`, along a filter `l`).

**`tendsto_lintegral_truncM_mul`**: along `l`, `E[J^A_ε J^B_δ] → ∬ f(x) f(y) w(x) w(y) e^{α²K(x,y)} 𝗀(x,y) dx dy` — the
limit depends only on `(f, w, K, κ)`, not on the pair `(A, B)`; this is what makes `E(J^A_ε − J^B_δ)² → 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLFPP (Rd)

variable {d : ℕ}

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : I → Ω → ℝ}

/-- The covariance hypotheses of the engine for one regularization `A` against the good variables `G`, on `B̄(0,R)`. -/
structure GoodRegHyp (P : Measure Ω) (Z : I → Ω → ℝ) (G : ℕ → Rd d → I) (A : ℝ → Rd d → I) (κ : I → Rd d → ℝ)
    (R c : ℝ) : Prop where
  meas : ∀ ε, 0 < ε → Measurable fun q : Ω × Rd d => Z (A ε q.2) q.1
  up : ∀ ε, 0 < ε → ε ≤ 1 → ∀ (k : ℕ) (z x : Rd d), ‖z‖ ≤ R → ‖x‖ ≤ R → cov[Z (G k z), Z (A ε x); P] ≤ k + c
  upFar : ∀ ε, 0 < ε → ε ≤ 1 → ∀ (k : ℕ) (z x : Rd d), ‖z‖ ≤ R → ‖x‖ ≤ R → z ≠ x →
    cov[Z (G k z), Z (A ε x); P] ≤ -Real.log ‖z - x‖ + c
  low : ∀ ε, 0 < ε → ε ≤ 1 → ∀ (k : ℕ) (z x : Rd d), ‖z‖ ≤ R → ‖x‖ ≤ R → ε ≤ Real.exp (-k) →
    ‖z - x‖ ≤ Real.exp (-k) → (k : ℝ) - c ≤ cov[Z (G k z), Z (A ε x); P]
  lim : ∀ (k : ℕ) (z x : Rd d), Tendsto (fun ε => cov[Z (G k z), Z (A ε x); P]) (𝓝[>] 0) (𝓝 (κ (G k z) x))

/-- The good variables. -/
structure GoodVarHyp (P : Measure Ω) (Z : I → Ω → ℝ) (G : ℕ → Rd d → I) (R c : ℝ) : Prop where
  meas : ∀ k, Measurable fun q : Ω × Rd d => Z (G k q.2) q.1
  var : ∀ (k : ℕ) (x : Rd d), ‖x‖ ≤ R → cov[Z (G k x), Z (G k x); P] ≤ k + c

/-- The weights `n_A(ε, ·)`: nonnegative, continuous, bounded on `B̄(0,R)` uniformly in `ε ∈ (0,1]`, `→ w`. -/
structure GoodWeightHyp (nA : ℝ → Rd d → ℝ) (w : Rd d → ℝ) (R Nb : ℝ) : Prop where
  nonneg : ∀ ε x, 0 ≤ nA ε x
  cont : ∀ ε, 0 < ε → Continuous (nA ε)
  bdd : ∀ ε, 0 < ε → ε ≤ 1 → ∀ x : Rd d, ‖x‖ ≤ R → nA ε x ≤ Nb
  lim : ∀ x, Tendsto (fun ε => nA ε x) (𝓝[>] 0) (𝓝 (w x))

/-- The limit kernel `w(x) w(y) e^{α²K(x,y)} 𝗀(x,y)` on `B̄(0,R)²`. -/
noncomputable def limKer (P : Measure Ω) (Z : I → Ω → ℝ) (α gb : ℝ) (G : ℕ → Rd d → I) (n0 : ℕ)
    (κ : I → Rd d → ℝ) (K : Rd d → Rd d → ℝ) (w : Rd d → ℝ) (R : ℝ) (q : Rd d × Rd d) : ℝ :=
  (closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R).indicator (fun q => w q.1 * w q.2 *
    (Real.exp (α ^ 2 * K q.1 q.2) * goodLim P Z gb G n0 q.1 q.2 (fun i => α * κ i q.1 + α * κ i q.2))) q

/-- The kernel along the filter. -/
noncomputable def pairKer (P : Measure Ω) (Z : I → Ω → ℝ) (α gb : ℝ) (G : ℕ → Rd d → I) (n0 : ℕ)
    (A B : ℝ → Rd d → I) (nA nB : ℝ → Rd d → ℝ) (R : ℝ) (p : ℝ × ℝ) (q : Rd d × Rd d) : ℝ :=
  (closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R).indicator (fun q => nA p.1 q.1 * nB p.2 q.2 *
    (pairT P Z α gb G (Finset.Icc n0 (scaleIdx p.1)) (Finset.Icc n0 (scaleIdx p.2)) (A p.1 q.1) (B p.2 q.2)
      q.1 q.2).toReal) q

theorem pairT_ne_top (hZ : IsGaussianProcess Z P) (hZm : ∀ i, Measurable (Z i)) (hZc : ∀ i, P[Z i] = 0)
    (α gb : ℝ) (G : ℕ → Rd d → I) (S T : Finset ℕ) (i j : I) (x y : Rd d) :
    pairT P Z α gb G S T i j x y ≠ ⊤ := by
  rw [pairT_eq hZ hZm hZc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (pairQ_le_one α gb G S T i j x y))

theorem toReal_pairT (hZ : IsGaussianProcess Z P) (hZm : ∀ i, Measurable (Z i)) (hZc : ∀ i, P[Z i] = 0)
    (α gb : ℝ) (G : ℕ → Rd d → I) (S T : Finset ℕ) (i j : I) (x y : Rd d) :
    (pairT P Z α gb G S T i j x y).toReal = Real.exp (α ^ 2 * cov[Z i, Z j; P]) *
      goodQ P Z gb G S T x y (fun k => α * cov[Z k, Z i; P] + α * cov[Z k, Z j; P]) := by
  rw [pairT_eq hZ hZm hZc, pairQ_eq_ofReal hZm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (goodQ_nonneg gb G S T x y _)]

/-- The domination constant of the engine. -/
noncomputable def domC (α gb c R Nb : ℝ) (n0 : ℕ) : ℝ :=
  Nb ^ 2 * (Real.exp (α ^ 2 * c + (2 * α - gb) * (2 * α * c + 1) + (2 * α - gb) ^ 2 * c / 2 +
    (2 * α - gb) ^ 2 / 2) + Real.exp (α ^ 2 * c + α ^ 2 * n0) * (2 * R) ^ eZero α gb +
    Real.exp (α ^ 2 * c) * (2 * R) ^ eZero α gb)

theorem eZero_nonneg {α gb : ℝ} (hα : 0 ≤ α) (hgbα : α ≤ gb) (hgb : gb < 2 * α) : 0 ≤ eZero α gb := by
  unfold eZero
  have h1 : 2 * α - gb ≤ α := by linarith
  have h0 : 0 < 2 * α - gb := by linarith
  have h2 : (2 * α - gb) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ h0.le h1 2
  nlinarith

/-- `1 ≤ (2R)^{e₀} |v|^{−e₀}` for `0 < |v| ≤ 2R`. -/
theorem one_le_rpow_mul_rz {κ R : ℝ} (hκ : 0 ≤ κ) {v : Rd d} (hv : 0 < ‖v‖) (hvR : ‖v‖ ≤ 2 * R) :
    1 ≤ (2 * R) ^ κ * GMCTilings.rz κ v := by
  unfold GMCTilings.rz
  have hR : 0 < 2 * R := lt_of_lt_of_le hv hvR
  have h1 : (2 * R) ^ (-κ) ≤ ‖v‖ ^ (-κ) := Real.rpow_le_rpow_of_nonpos hv hvR (by linarith)
  calc (1 : ℝ) = (2 * R) ^ κ * (2 * R) ^ (-κ) := by
        rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
    _ ≤ (2 * R) ^ κ * ‖v‖ ^ (-κ) := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hR.le _)

/-- **Domination of the kernel** (step 2 on `B̄(0,R)`). -/
theorem pairKer_le (hZ : IsGaussianProcess Z P) (hZm : ∀ i, Measurable (Z i)) (hZc : ∀ i, P[Z i] = 0)
    {G : ℕ → Rd d → I} {A B : ℝ → Rd d → I} {κ : I → Rd d → ℝ} {nA nB : ℝ → Rd d → ℝ} {w : Rd d → ℝ}
    {R c Nb α gb : ℝ} (hGV : GoodVarHyp P Z G R c) (hA : GoodRegHyp P Z G A κ R c) (hB : GoodRegHyp P Z G B κ R c)
    (hnA : GoodWeightHyp nA w R Nb) (hnB : GoodWeightHyp nB w R Nb) (hα : 0 ≤ α) (hgbα : α ≤ gb)
    (hgb : gb < 2 * α)
    (hAB : ∀ ε, 0 < ε → ε ≤ 1 → ∀ δ, 0 < δ → δ ≤ 1 → ∀ x y : Rd d, ‖x‖ ≤ R → ‖y‖ ≤ R →
      cov[Z (A ε x), Z (B δ y); P] ≤ -Real.log (max (max ε δ) ‖x - y‖) + c)
    (n0 : ℕ) {p : ℝ × ℝ} (hp1 : 0 < p.1) (hp1' : p.1 ≤ 1) (hp2 : 0 < p.2) (hp2' : p.2 ≤ 1) {q : Rd d × Rd d}
    (hq1 : ‖q.1‖ ≤ R) (hq2 : ‖q.2‖ ≤ R) (hne : q.1 ≠ q.2) :
    pairKer P Z α gb G n0 A B nA nB R p q ≤ domC α gb c R Nb n0 * GMCTilings.rz (eZero α gb) (q.1 - q.2) := by
  have hqmem : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R :=
    ⟨by simpa using hq1, by simpa using hq2⟩
  unfold pairKer
  rw [Set.indicator_of_mem hqmem]
  set x := q.1
  set y := q.2
  have hxy0 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hxyR : ‖x - y‖ ≤ 2 * R := (norm_sub_le x y).trans (by linarith)
  have he0 := eZero_nonneg hα hgbα hgb
  have hone := one_le_rpow_mul_rz (d := d) he0 hxy0 hxyR
  have hrz0 : 0 ≤ GMCTilings.rz (eZero α gb) (x - y) := GMCTilings.rz_nonneg _ _
  set C1 := Real.exp (α ^ 2 * c + (2 * α - gb) * (2 * α * c + 1) + (2 * α - gb) ^ 2 * c / 2 +
    (2 * α - gb) ^ 2 / 2) with hC1
  set C2 := Real.exp (α ^ 2 * c + α ^ 2 * n0) with hC2
  set C3 := Real.exp (α ^ 2 * c) with hC3
  have hT : (pairT P Z α gb G (Finset.Icc n0 (scaleIdx p.1)) (Finset.Icc n0 (scaleIdx p.2)) (A p.1 x) (B p.2 y)
      x y).toReal ≤ (C1 + C2 * (2 * R) ^ eZero α gb + C3 * (2 * R) ^ eZero α gb) * GMCTilings.rz (eZero α gb) (x - y) := by
    have hC2' : C2 ≤ C2 * (2 * R) ^ eZero α gb * GMCTilings.rz (eZero α gb) (x - y) := by
      have := mul_le_mul_of_nonneg_left hone (Real.exp_pos (α ^ 2 * c + α ^ 2 * n0)).le
      rw [mul_one] at this
      linarith [this, mul_assoc C2 ((2 * R) ^ eZero α gb) (GMCTilings.rz (eZero α gb) (x - y))]
    have hC3' : C3 ≤ C3 * (2 * R) ^ eZero α gb * GMCTilings.rz (eZero α gb) (x - y) := by
      have := mul_le_mul_of_nonneg_left hone (Real.exp_pos (α ^ 2 * c)).le
      rw [mul_one] at this
      linarith [this, mul_assoc C3 ((2 * R) ^ eZero α gb) (GMCTilings.rz (eZero α gb) (x - y))]
    have hC1pos : 0 ≤ C1 * GMCTilings.rz (eZero α gb) (x - y) := mul_nonneg (Real.exp_pos _).le hrz0
    have hC2pos : 0 ≤ C2 * (2 * R) ^ eZero α gb * GMCTilings.rz (eZero α gb) (x - y) := by
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ 2 * R by linarith) (eZero α gb)
      positivity
    have hC3pos : 0 ≤ C3 * (2 * R) ^ eZero α gb * GMCTilings.rz (eZero α gb) (x - y) := by
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ 2 * R by linarith) (eZero α gb)
      positivity
    set m := max (max p.1 p.2) ‖x - y‖ with hm
    have hm0 : 0 < m := lt_max_of_lt_left (lt_max_of_lt_left hp1)
    by_cases hm1 : m ≤ 1
    · have h := pairT_le hZ hZm hZc G hα hgbα hgb n0 hp1 hp1' hp2 hp2' (A p.1 x) (B p.2 y) hne hm1
        (fun k => hGV.var k x hq1)
        (fun k hk => hA.low p.1 hp1 hp1' k x x hq1 hq1
          ((le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_exp_neg_of_le_scaleIdx hm0 hm1 hk)))
          (by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le))
        (fun k hk => hB.low p.2 hp2 hp2' k x y hq1 hq2
          ((le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_exp_neg_of_le_scaleIdx hm0 hm1 hk)))
          (le_trans (le_max_right _ _) (le_exp_neg_of_le_scaleIdx hm0 hm1 hk)))
        (hAB p.1 hp1 hp1' p.2 hp2 hp2' x y hq1 hq2)
      have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
      rw [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _))
        (Real.exp_pos _).le)] at h'
      refine h'.trans ?_
      have e : ‖x - y‖ ^ (-eZero α gb) = GMCTilings.rz (eZero α gb) (x - y) := rfl
      rw [e]
      nlinarith
    · have hm1' : 1 < m := not_le.1 hm1
      rw [toReal_pairT hZ hZm hZc]
      have hQ1 : goodQ P Z gb G (Finset.Icc n0 (scaleIdx p.1)) (Finset.Icc n0 (scaleIdx p.2)) x y
          (fun k => α * cov[Z k, Z (A p.1 x); P] + α * cov[Z k, Z (B p.2 y); P]) ≤ 1 := by
        unfold goodQ
        calc _ ≤ ∫ _ω, (1 : ℝ) ∂P := integral_mono (integrable_goodW_mul hZm G gb _ _ x y _) (integrable_const _)
              fun ω => mul_le_one₀ (goodW_le_one G gb _ x _) (goodW_nonneg G gb _ y _) (goodW_le_one G gb _ y _)
          _ = 1 := by simp
      have hQ0 := goodQ_nonneg (P := P) (Z := Z) gb G (Finset.Icc n0 (scaleIdx p.1)) (Finset.Icc n0 (scaleIdx p.2))
        x y (fun k => α * cov[Z k, Z (A p.1 x); P] + α * cov[Z k, Z (B p.2 y); P])
      have hexp : Real.exp (α ^ 2 * cov[Z (A p.1 x), Z (B p.2 y); P]) ≤ C3 := by
        rw [hC3]
        refine Real.exp_le_exp.2 ?_
        have h1 := hAB p.1 hp1 hp1' p.2 hp2 hp2' x y hq1 hq2
        have h2 : 0 < Real.log m := Real.log_pos hm1'
        nlinarith [sq_nonneg α]
      have := mul_le_mul hexp hQ1 hQ0 (Real.exp_pos _).le
      rw [mul_one] at this
      nlinarith
  have hnAx := hnA.bdd p.1 hp1 hp1' x hq1
  have hnBy := hnB.bdd p.2 hp2 hp2' y hq2
  have hnA0 := hnA.nonneg p.1 x
  have hnB0 := hnB.nonneg p.2 y
  have hT0 := ENNReal.toReal_nonneg (a := pairT P Z α gb G (Finset.Icc n0 (scaleIdx p.1))
    (Finset.Icc n0 (scaleIdx p.2)) (A p.1 x) (B p.2 y) x y)
  unfold domC
  rw [← hC1, ← hC2, ← hC3]
  have hNb : 0 ≤ Nb := hnA0.trans hnAx
  calc nA p.1 x * nB p.2 y * (pairT P Z α gb G (Finset.Icc n0 (scaleIdx p.1)) (Finset.Icc n0 (scaleIdx p.2))
        (A p.1 x) (B p.2 y) x y).toReal
      ≤ Nb * Nb * ((C1 + C2 * (2 * R) ^ eZero α gb + C3 * (2 * R) ^ eZero α gb) *
          GMCTilings.rz (eZero α gb) (x - y)) :=
        mul_le_mul (mul_le_mul hnAx hnBy hnB0 hNb) hT hT0 (mul_nonneg hNb hNb)
    _ = _ := by ring

end LBMHigherDim
