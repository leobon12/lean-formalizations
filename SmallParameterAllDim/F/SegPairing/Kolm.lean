import SmallParameterAllDim.F.SegPairing.Moment
import SmallParameterAllDim.Frozen.F.Defs.SegLenPairing
import QuantumZipper.Proofs.Probability.KolmN

/-!
# F §2 (PG-SP): the Kolmogorov process of the length-weighted segment pairings

Parameter space `ℝ^{2d+1}`: `q ↦ (ε, x, y)` with `ε = clamp_{[0,1]}(q₀)`, `x = (q₁, …, q_d)`,
`y = (q_{d+1}, …, q_{2d})`. The process is `kProc h q = Z_ε(x, y)` for `ε > 0` and
`kProc h q = |x - y| (segPairing h x y - ⟨h, φ_*⟩)` for `ε = 0` (the frozen `segPairing`, a pointwise limit).

* `ae_tendsto_segPairing`: for fixed `x ≠ y`, a.s. the mollified segment pairings converge to `segPairing`
  (`E[(H_{n+1} - H_n)²] ≤ C 2^{-n}/|y - x|`, Chebyshev + Borel–Cantelli: LQGMetric's
  `CircleAvg.ae_tendsto_of_sq_incr_le`);
* `momentBound_kProc`: `E|kProc q - kProc q'|^{2k} ≤ K_R |q - q'|^k` on every box `[-R, R]^{2d+1}` — for `ε, ε' > 0`
  from the Gaussian moments of `Moment.lean`, and at `ε = 0` by Fatou's lemma along `ε = 2^{-n}`;
* `exists_continuous_modification_kProc`: QuantumZipper's Kolmogorov–Čentsov theorem
  (`KolmN.exists_continuous_modification_N`, exponent `k = 2d + 2 > 2d + 1`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace SmallParameterAllDim.F.SegPair

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open HigherDimLFPP.Upper (segMeasure)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-! ### A.s. convergence at a fixed pair of endpoints -/

theorem integral_segMeasure_eq_apply_segMol (g : DistRd d) (n : ℕ) (x y : Rd d) :
    ∫ z, g (bumpTest n z) ∂(segMeasure x y) = g (segMol ((2 : ℝ) ^ n)⁻¹ x y) := by
  rw [segMol_two_pow_inv, apply_segBump]

theorem abs_two_pow_inv_sub (n : ℕ) :
    |((2 : ℝ) ^ (n + 1))⁻¹ - ((2 : ℝ) ^ n)⁻¹| = (1 / 2) ^ n * (1 / 2) := by
  rw [← inv_pow, ← inv_pow, pow_succ, one_div,
    show (2 : ℝ)⁻¹ ^ n * 2⁻¹ - 2⁻¹ ^ n = -(2⁻¹ ^ n * 2⁻¹) by ring, abs_neg,
    abs_of_pos (by positivity)]

/-- **A.s. convergence of the mollified segment pairings at a fixed pair** (`d ≥ 2`, `x ≠ y`). -/
theorem ae_tendsto_segPairing [IsFiniteMeasure P] (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P)
    {x y : Rd d} (hxy : x ≠ y) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ∫ z, h ω (bumpTest n z) ∂(segMeasure x y)) atTop
      (𝓝 (segPairing (h ω) x y)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC0, hC⟩ := exists_abs_logCov_segLaw_le d
  have key : ∀ n : ℕ, Integrable (fun ω => (h ω (segMol ((2 : ℝ) ^ (n + 1))⁻¹ x y) -
        h ω (segMol ((2 : ℝ) ^ n)⁻¹ x y)) ^ 2) P ∧
      ∫ ω, (h ω (segMol ((2 : ℝ) ^ (n + 1))⁻¹ x y) - h ω (segMol ((2 : ℝ) ^ n)⁻¹ x y)) ^ 2 ∂P ≤
        C / (2 * ‖y - x‖) * (1 / 2) ^ n := by
    intro n
    obtain ⟨hi, he⟩ := sq_mol hh (P := P) (ε := ((2 : ℝ) ^ (n + 1))⁻¹) (ε' := ((2 : ℝ) ^ n)⁻¹)
      (by positivity) (by positivity) x y x y
    refine ⟨hi, ?_⟩
    rw [he]
    refine (le_abs_self _).trans ((hC x y _ x y _ hxy hxy).trans (le_of_eq ?_))
    simp only [segCpl, sub_self, norm_zero, zero_add, min_self]
    rw [abs_two_pow_inv_sub]
    ring
  have hae := LQGMetric.CircleAvg.ae_tendsto_of_sq_incr_le
    (X := fun n ω => h ω (segMol ((2 : ℝ) ^ n)⁻¹ x y)) (fun n => (key n).1) (by norm_num)
    (by norm_num) fun n => (key n).2
  filter_upwards [hae] with ω hω
  obtain ⟨a, ha⟩ := hω
  simp_rw [integral_segMeasure_eq_apply_segMol]
  have hs : segPairing (h ω) x y = a := by
    unfold segPairing
    simp_rw [integral_segMeasure_eq_apply_segMol]
    exact ha.limUnder_eq
  rw [hs]
  exact ha

/-! ### Parameters -/

/-- The clamp `s ↦ min(max(s, 0), 1)`. -/
def clampE (s : ℝ) : ℝ := max (min s 1) 0

theorem clampE_nonneg (s : ℝ) : 0 ≤ clampE s := le_max_right _ _

theorem clampE_le_one (s : ℝ) : clampE s ≤ 1 := max_le (min_le_right _ _) zero_le_one

theorem clampE_of_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : clampE s = s := by
  rw [clampE, min_eq_left h1, max_eq_left h0]

theorem clampE_of_nonpos {s : ℝ} (h0 : s ≤ 0) : clampE s = 0 := by
  rw [clampE, max_eq_right ((min_le_left _ _).trans h0)]

theorem clampE_pos {s : ℝ} (h0 : 0 < s) : 0 < clampE s :=
  lt_of_lt_of_le (lt_min h0 one_pos) (le_max_left _ _)

theorem abs_clampE_sub_le (a b : ℝ) : |clampE a - clampE b| ≤ |a - b| := by
  unfold clampE
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  exact abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)

/-- `x = (q₁, …, q_d)`. -/
def pX (q : Fin (d + d + 1) → ℝ) : Rd d := WithLp.toLp 2 fun i : Fin d => q (Fin.castAdd d i).succ

/-- `y = (q_{d+1}, …, q_{2d})`. -/
def pY (q : Fin (d + d + 1) → ℝ) : Rd d := WithLp.toLp 2 fun i : Fin d => q (Fin.natAdd d i).succ

/-- `ε = clamp(q₀)`. -/
def pE (q : Fin (d + d + 1) → ℝ) : ℝ := clampE (q 0)

/-- `|x - y| (segPairing g x y - ⟨g, φ_*⟩)`, the value at `ε = 0`. -/
def zLim (g : DistRd d) (x y : Rd d) : ℝ := dist x y * (segPairing g x y - g (refTest d))

/-- **The Kolmogorov process.** -/
def kProc (h : Ω → DistRd d) (q : Fin (d + d + 1) → ℝ) (ω : Ω) : ℝ :=
  if pE q = 0 then zLim (h ω) (pX q) (pY q) else zMol (h ω) (pE q) (pX q) (pY q)

omit [MeasurableSpace Ω] in
theorem kProc_of_pos {q : Fin (d + d + 1) → ℝ} (hq : 0 < q 0) (ω : Ω) :
    kProc h q ω = zMol (h ω) (pE q) (pX q) (pY q) := by
  have : pE q ≠ 0 := (clampE_pos hq).ne'
  simp only [kProc, this, ite_false]

omit [MeasurableSpace Ω] in
theorem kProc_of_nonpos {q : Fin (d + d + 1) → ℝ} (hq : q 0 ≤ 0) (ω : Ω) :
    kProc h q ω = zLim (h ω) (pX q) (pY q) := by
  have : pE q = 0 := clampE_of_nonpos hq
  simp only [kProc, this, ite_true]

/-- `‖v‖₂ ≤ d ‖v‖_∞` on `ℝ^d`. -/
theorem norm_toLp_le' (v : Fin d → ℝ) : ‖(WithLp.toLp 2 v : Rd d)‖ ≤ d * ‖v‖ := by
  have h1 : ‖(WithLp.toLp 2 v : Rd d)‖ ^ 2 ≤ d * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    calc ∑ i, ‖(WithLp.toLp 2 v : Rd d).ofLp i‖ ^ 2 ≤ ∑ _i : Fin d, ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [PiLp.toLp_apply]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
      _ = d * ‖v‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · simp [h0]
    · have : (1 : ℝ) ≤ d := by exact_mod_cast hpos
      nlinarith
  have h2 : ‖(WithLp.toLp 2 v : Rd d)‖ ^ 2 ≤ ((d : ℝ) * ‖v‖) ^ 2 := by
    calc _ ≤ d * ‖v‖ ^ 2 := h1
      _ ≤ (d : ℝ) ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hd2 (sq_nonneg _)
      _ = ((d : ℝ) * ‖v‖) ^ 2 := by rw [mul_pow]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

theorem abs_apply_le_norm (q : Fin (d + d + 1) → ℝ) (i : Fin (d + d + 1)) : |q i| ≤ ‖q‖ := by
  have := norm_le_pi_norm q i
  rwa [Real.norm_eq_abs] at this

theorem norm_pX_sub_le (q q' : Fin (d + d + 1) → ℝ) : ‖pX q - pX q'‖ ≤ d * ‖q - q'‖ := by
  have e : pX q - pX q' = WithLp.toLp 2 fun i : Fin d => (q - q') (Fin.castAdd d i).succ := by
    rw [pX, pX, ← WithLp.toLp_sub]; rfl
  rw [e]
  refine (norm_toLp_le' _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (q - q') _

theorem norm_pY_sub_le (q q' : Fin (d + d + 1) → ℝ) : ‖pY q - pY q'‖ ≤ d * ‖q - q'‖ := by
  have e : pY q - pY q' = WithLp.toLp 2 fun i : Fin d => (q - q') (Fin.natAdd d i).succ := by
    rw [pY, pY, ← WithLp.toLp_sub]; rfl
  rw [e]
  refine (norm_toLp_le' _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (q - q') _

theorem norm_pX_le {R : ℕ} {q : Fin (d + d + 1) → ℝ} (hq : q ∈ QuantumZipper.KolmD.boxD R) :
    ‖pX q‖ ≤ d * R := by
  refine (norm_toLp_le' _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
  exact (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)).2 fun i => by
    rw [Real.norm_eq_abs]; exact hq _

theorem norm_pY_le {R : ℕ} {q : Fin (d + d + 1) → ℝ} (hq : q ∈ QuantumZipper.KolmD.boxD R) :
    ‖pY q‖ ≤ d * R := by
  refine (norm_toLp_le' _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
  exact (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)).2 fun i => by
    rw [Real.norm_eq_abs]; exact hq _

theorem segCpl_le (q q' : Fin (d + d + 1) → ℝ) :
    segCpl (pX q) (pY q) (pE q) (pX q') (pY q') (pE q') ≤ (3 * d + 1) * ‖q - q'‖ := by
  have h1 := norm_pX_sub_le q q'
  have h2 := norm_pY_sub_le q q'
  have h3 : |pE q - pE q'| ≤ ‖q - q'‖ := by
    refine (abs_clampE_sub_le _ _).trans ?_
    have := abs_apply_le_norm (q - q') 0
    rwa [Pi.sub_apply] at this
  have h4 : ‖(pY q - pX q) - (pY q' - pX q')‖ ≤ ‖pY q - pY q'‖ + ‖pX q - pX q'‖ := by
    rw [show (pY q - pX q) - (pY q' - pX q') = (pY q - pY q') - (pX q - pX q') by abel]
    exact norm_sub_le _ _
  simp only [segCpl]
  linarith

/-! ### Moment bounds for positive scales -/

/-- **Moment bound for `ε, ε' > 0`** on the box `[-R, R]^{2d+1}`. -/
theorem momentBound_pos (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) (k R : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ q ∈ QuantumZipper.KolmD.boxD R, ∀ q' ∈ QuantumZipper.KolmD.boxD R,
      0 < q 0 → 0 < q' 0 →
        ∫⁻ ω, ENNReal.ofReal (|kProc h q ω - kProc h q' ω| ^ (2 * k)) ∂P ≤
          ENNReal.ofReal (K * ‖q - q'‖ ^ k) := by
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_integral_sq_zMol_sub_le hd ((d : ℝ) * R) (by positivity)
  set M := QuantumZipper.gaussianAbsMoment (2 * k) with hM
  have hM0 : 0 ≤ M := QuantumZipper.gaussianAbsMoment_nonneg _
  refine ⟨(K₀ * (3 * d + 1)) ^ k * M, by positivity, fun q hq q' hq' h0 h0' => ?_⟩
  simp only [kProc_of_pos h0, kProc_of_pos h0']
  rw [lintegral_pow_zMol_sub (by omega) hh (ε := pE q) (ε' := pE q') (clampE_pos h0)
    (clampE_pos h0')]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨-, hb⟩ := hK₀ hh (ε := pE q) (ε' := pE q') (clampE_pos h0) (clampE_le_one _) (clampE_pos h0') (clampE_le_one _)
    (pX q) (pY q) (pX q') (pY q') (norm_pX_le hq) (norm_pY_le hq) (norm_pX_le hq') (norm_pY_le hq')
  have hb' : ∫ ω, (zMol (h ω) (pE q) (pX q) (pY q) - zMol (h ω) (pE q') (pX q') (pY q')) ^ 2 ∂P ≤
      K₀ * (3 * d + 1) * ‖q - q'‖ := by
    refine hb.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (segCpl_le q q') hK₀0
  have hV0 : 0 ≤ ∫ ω, (zMol (h ω) (pE q) (pX q) (pY q) - zMol (h ω) (pE q') (pX q') (pY q')) ^ 2 ∂P :=
    integral_nonneg fun ω => sq_nonneg _
  calc (∫ ω, (zMol (h ω) (pE q) (pX q) (pY q) - zMol (h ω) (pE q') (pX q') (pY q')) ^ 2 ∂P) ^ k * M
      ≤ (K₀ * (3 * d + 1) * ‖q - q'‖) ^ k * M :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hV0 hb' k) hM0
    _ = (K₀ * (3 * d + 1)) ^ k * M * ‖q - q'‖ ^ k := by rw [mul_pow]; ring

/-! ### Fatou extension to `ε = 0` -/

/-- The approximation of `q` by the scale `ε = 2^{-n}` when `q₀ ≤ 0` (unchanged when `q₀ > 0`). -/
def apx (n : ℕ) (q : Fin (d + d + 1) → ℝ) : Fin (d + d + 1) → ℝ :=
  Function.update q 0 (if 0 < q 0 then q 0 else ((2 : ℝ) ^ n)⁻¹)

theorem apx_zero (n : ℕ) (q : Fin (d + d + 1) → ℝ) :
    apx n q 0 = if 0 < q 0 then q 0 else ((2 : ℝ) ^ n)⁻¹ := Function.update_self _ _ _

theorem apx_ne (n : ℕ) (q : Fin (d + d + 1) → ℝ) {i : Fin (d + d + 1)} (hi : i ≠ 0) :
    apx n q i = q i := Function.update_of_ne hi _ _

theorem apx_pos (n : ℕ) (q : Fin (d + d + 1) → ℝ) : 0 < apx n q 0 := by
  rw [apx_zero]
  split_ifs with h
  · exact h
  · positivity

theorem pX_apx (n : ℕ) (q : Fin (d + d + 1) → ℝ) : pX (apx n q) = pX q := by
  simp only [pX, apx_ne n q (Fin.succ_ne_zero _)]

theorem pY_apx (n : ℕ) (q : Fin (d + d + 1) → ℝ) : pY (apx n q) = pY q := by
  simp only [pY, apx_ne n q (Fin.succ_ne_zero _)]

theorem apx_of_pos (n : ℕ) {q : Fin (d + d + 1) → ℝ} (h : 0 < q 0) : apx n q = q := by
  simp only [apx, h, ↓reduceIte, Function.update_eq_self]

theorem two_pow_inv_le_one (n : ℕ) : ((2 : ℝ) ^ n)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

theorem pE_apx_of_nonpos (n : ℕ) {q : Fin (d + d + 1) → ℝ} (h : q 0 ≤ 0) :
    pE (apx n q) = ((2 : ℝ) ^ n)⁻¹ := by
  have h' : ¬ 0 < q 0 := not_lt.2 h
  simp only [pE, apx_zero, h', ↓reduceIte]
  exact clampE_of_mem (by positivity) (two_pow_inv_le_one n)

theorem apx_mem {R : ℕ} {q : Fin (d + d + 1) → ℝ} (hq : q ∈ QuantumZipper.KolmD.boxD R) (n : ℕ) :
    apx n q ∈ QuantumZipper.KolmD.boxD (R + 1) := by
  intro i
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  push_cast
  by_cases hi : i = 0
  · subst hi
    rw [apx_zero]
    split_ifs with h
    · exact (hq 0).trans (by linarith)
    · rw [abs_of_pos (by positivity)]
      exact (two_pow_inv_le_one n).trans (by linarith)
  · rw [apx_ne n q hi]
    exact (hq i).trans (by linarith)

theorem norm_apx_sub_le (n : ℕ) (q q' : Fin (d + d + 1) → ℝ) :
    ‖apx n q - apx n q'‖ ≤ ‖q - q'‖ + ((2 : ℝ) ^ n)⁻¹ := by
  have hε : 0 < ((2 : ℝ) ^ n)⁻¹ := by positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hqi := abs_apply_le_norm (q - q') i
  rw [Pi.sub_apply] at hqi
  by_cases hi : i = 0
  · subst hi
    rw [apx_zero, apx_zero]
    have a1 := le_abs_self (q 0 - q' 0)
    have a2 := neg_abs_le (q 0 - q' 0)
    split_ifs with h1 h2 h2
    · linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [sub_self, abs_zero]; positivity
  · rw [apx_ne n q hi, apx_ne n q' hi]
    linarith

theorem ae_tendsto_kProc_apx [IsFiniteMeasure P] (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P)
    (q : Fin (d + d + 1) → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => kProc h (apx n q) ω) atTop (𝓝 (kProc h q ω)) := by
  by_cases h0 : 0 < q 0
  · exact ae_of_all _ fun ω => by simp only [apx_of_pos _ h0]; exact tendsto_const_nhds
  · have h0' : q 0 ≤ 0 := not_lt.1 h0
    have e : ∀ n ω, kProc h (apx n q) ω = zMol (h ω) ((2 : ℝ) ^ n)⁻¹ (pX q) (pY q) := fun n ω => by
      rw [kProc_of_pos (apx_pos n q), pE_apx_of_nonpos n h0', pX_apx, pY_apx]
    simp_rw [e, kProc_of_nonpos h0']
    by_cases hxy : pX q = pY q
    · refine ae_of_all _ fun ω => ?_
      simp only [zMol, zLim, hxy, dist_self, zero_mul]
      exact tendsto_const_nhds
    · filter_upwards [ae_tendsto_segPairing hd hh hxy] with ω hω
      simp_rw [integral_segMeasure_eq_apply_segMol] at hω
      exact tendsto_const_nhds.mul (hω.sub tendsto_const_nhds)

theorem measurable_kProc_of_pos {q : Fin (d + d + 1) → ℝ} (h0 : 0 < q 0) (hm : Measurable h) :
    Measurable (kProc h q) := by
  have e : kProc h q = fun ω => zMol (h ω) (pE q) (pX q) (pY q) := funext (kProc_of_pos h0)
  rw [e]
  exact (measurable_zMol _ _ _).comp hm

theorem aemeasurable_kProc [IsFiniteMeasure P] (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P)
    (q : Fin (d + d + 1) → ℝ) : AEMeasurable (kProc h q) P :=
  aemeasurable_of_tendsto_metrizable_ae' (fun n =>
    (measurable_kProc_of_pos (apx_pos n q) hh.measurable).aemeasurable) (ae_tendsto_kProc_apx hd hh q)

theorem tendsto_two_pow_inv : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
  simp_rw [← inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- **The Kolmogorov moment bound** on every box (Fatou at `ε = 0`). -/
theorem momentBound_kProc [IsFiniteMeasure P] (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) (k R : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ q ∈ QuantumZipper.KolmD.boxD R, ∀ q' ∈ QuantumZipper.KolmD.boxD R,
      ∫⁻ ω, ENNReal.ofReal (|kProc h q ω - kProc h q' ω| ^ (2 * k)) ∂P ≤
        ENNReal.ofReal (K * ‖q - q'‖ ^ k) := by
  obtain ⟨K, hK0, hK⟩ := momentBound_pos (P := P) hd hh k (R + 1)
  refine ⟨K, hK0, fun q hq q' hq' => ?_⟩
  set f : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (|kProc h (apx n q) ω - kProc h (apx n q') ω| ^ (2 * k)) with hf
  have hfm : ∀ n, AEMeasurable (f n) P := fun n =>
    ((((measurable_kProc_of_pos (apx_pos n q) hh.measurable).sub
      (measurable_kProc_of_pos (apx_pos n q') hh.measurable)).norm.pow_const _).ennreal_ofReal).aemeasurable
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop
      (𝓝 (ENNReal.ofReal (|kProc h q ω - kProc h q' ω| ^ (2 * k)))) := by
    filter_upwards [ae_tendsto_kProc_apx hd hh q, ae_tendsto_kProc_apx hd hh q'] with ω h1 h2
    exact (ENNReal.continuous_ofReal.tendsto _).comp (((h1.sub h2).abs).pow _)
  have hbound : Tendsto (fun n : ℕ => ENNReal.ofReal (K * (‖q - q'‖ + ((2 : ℝ) ^ n)⁻¹) ^ k)) atTop
      (𝓝 (ENNReal.ofReal (K * ‖q - q'‖ ^ k))) := by
    have h3 := (tendsto_const_nhds (x := ‖q - q'‖)).add tendsto_two_pow_inv
    rw [add_zero] at h3
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((h3.pow k).const_mul K)
  calc ∫⁻ ω, ENNReal.ofReal (|kProc h q ω - kProc h q' ω| ^ (2 * k)) ∂P
      = ∫⁻ ω, liminf (fun n => f n ω) atTop ∂P :=
        lintegral_congr_ae (hlim.mono fun ω hω => hω.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ ω, f n ω ∂P) atTop := lintegral_liminf_le' hfm
    _ ≤ liminf (fun n : ℕ => ENNReal.ofReal (K * (‖q - q'‖ + ((2 : ℝ) ^ n)⁻¹) ^ k)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
        refine (hK _ (apx_mem hq n) _ (apx_mem hq' n) (apx_pos n q) (apx_pos n q')).trans ?_
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_apx_sub_le n q q') k) hK0)
    _ = ENNReal.ofReal (K * ‖q - q'‖ ^ k) := hbound.liminf_eq

/-- **The continuous modification** (QuantumZipper's Kolmogorov–Čentsov theorem, `2(2d+2)`-th moments,
exponent `2d + 2 > 2d + 1`). -/
theorem exists_continuous_modification_kProc [IsFiniteMeasure P] (hd : 2 ≤ d)
    (hh : IsWholeSpaceLGF h P) :
    ∃ Y : (Fin (d + d + 1) → ℝ) → Ω → ℝ, (∀ ω, Continuous fun q => Y q ω) ∧
      ∀ q, (fun ω => Y q ω) =ᵐ[P] kProc h q := by
  have hmom : ∀ R : ℕ, ∃ K, 0 ≤ K ∧ QuantumZipper.KolmG.MomentBoundG (kProc h) P
      (2 * (d + d + 2)) ((d + d + 2 : ℕ) : ℝ) K R := by
    intro R
    obtain ⟨K, hK0, hK⟩ := momentBound_kProc (P := P) hd hh (d + d + 2) R
    refine ⟨K, hK0, fun q hq q' hq' => ?_⟩
    rw [Real.rpow_natCast]
    exact hK q hq q' hq'
  obtain ⟨Y, hYc, hYZ, -⟩ := QuantumZipper.KolmN.exists_continuous_modification_N (P := P)
    (Z := kProc h) (aemeasurable_kProc hd hh) (p := 2 * (d + d + 2)) (by omega)
    (a := ((d + d + 2 : ℕ) : ℝ)) (by push_cast; linarith) hmom
  exact ⟨Y, hYc, hYZ⟩

end SmallParameterAllDim.F.SegPair
