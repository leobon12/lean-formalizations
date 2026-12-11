import ConformalDimension.Chaos.BandField
import HigherDimLFPP.Field.OscBlock
import LQGMetric.Gaussian.SupTailField
import LQGMetric.Gaussian.FerniqueFinite
import LQGMetric.Papers.DZZ.S3L4Tail

/-!
# Uniform linear deficit of the band field (blueprint C §C.6.1.4–C.6.1.5, packet PC1 item 3)

For a continuous version `H` of the band field (`IsBandField`):

* **Cell tail** (`cell_tail`): on the space-time cell `[n, n+1] × B̄(z, e^{-n})` the oscillation `H_t(x) − H_n(z)` is a
  continuous centred Gaussian field with `E(ΔH)² ≤ L_c² ‖Δq‖_∞` in the rescaled coordinates
  `q = (t − n, e^n (x − z))` (`norm_bandT_sub_le_cell`), so chaining (`LQGMetric.SupTail.integral_iSup_family_le`,
  built on `LQGDimension.ChainBox.chainingBox_bound`, `d + 1` coordinates) and Borell–TIS
  (`LQGMetric.SupTail.tail_iSup_abs_le`) give `P(sup |ΔH| ≥ M + u) ≤ 2 e^{−u²/(2σ²)}` with `M, σ` independent of `n, z`.
* **Uniform linear bound** (`IsBandField.ae_le_linear`, C.6.1.4): a.s., for every compact `K` and `ε > 0` there is `C`
  with `H_t(x) ≤ (√(2d) + ε) t + C` for all `x ∈ K`, `t ≥ 0`. Proof: union bound over the grid of mesh `e^{-n}/√d`
  (`#G_n ≤ C e^{dn}`, Gaussian tails `e^{−λ²n/2}`, `λ > √(2d)`) and over the cells, Borel–Cantelli, continuity on
  `[0, n₀] × K`.
* **Lemma 6.1, subcritical form** (C.6.1.5, `IsBandField.ae_lemma61`): with `V_t(x) = Qt − H_t(x)` and
  `0 < c < Q − √(2d)`: `V_t(x) ≥ ct − C₀` on `K`, so `Σ_{n≥m} e^{−ηV_n(x)} ≤ C e^{−ηcm}` and
  `∫_m^∞ e^{−ηV_t(x)} dt ≤ C e^{−ηcm}` uniformly in `x ∈ K`, for all `m`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise bandVec)

namespace ConformalDimension.Chaos

variable {d : ℕ}

/-! ## Summability of the union bounds -/

theorem summable_exp_mul_sub_mul {b c : ℝ} (h : b < c) :
    Summable fun n : ℕ => Real.exp (b * n - c * n) := by
  have := Real.summable_exp_nat_mul_iff.2 (show b - c < 0 by linarith)
  refine this.congr fun n => ?_
  congr 1; ring

theorem summable_exp_mul_sub_sq {b c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ => Real.exp (b * n - c * n ^ 2) := by
  refine (Real.summable_exp_neg_nat.mul_left (Real.exp ((b + 1) ^ 2 / (4 * c)))).of_nonneg_of_le
    (fun n => (Real.exp_pos _).le) fun n => ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h : 0 ≤ c * ((n : ℝ) - (b + 1) / (2 * c)) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
  have e : c * ((n : ℝ) - (b + 1) / (2 * c)) ^ 2 =
      c * n ^ 2 - (b + 1) * n + (b + 1) ^ 2 / (4 * c) := by
    field_simp; ring
  nlinarith

/-! ## Space-time cells -/

/-- Rescaled coordinates of the cell at level `n` around `z`: `(t, x) ↦ (t − n, e^n (x − z)) ∈ ℝ^{1+d}`. -/
def cellCoord (n : ℕ) (z : Rd d) (p : ℝ × Rd d) : Fin (d + 1) → ℝ :=
  Fin.cons (p.1 - n) (Real.exp n • WithLp.ofLp (p.2 - z))

/-- The space-time cell `[n, n+1] × B̄(z, e^{-n})`. -/
def cell (n : ℕ) (z : Rd d) : Set (ℝ × Rd d) := Icc (n : ℝ) (n + 1) ×ˢ closedBall z (Real.exp (-n))

theorem isCompact_cell (n : ℕ) (z : Rd d) : IsCompact (cell n z) :=
  isCompact_Icc.prod (isCompact_closedBall z _)

theorem mem_cell_self (n : ℕ) (z : Rd d) : ((n : ℝ), z) ∈ cell n z :=
  ⟨⟨le_rfl, by linarith⟩, mem_closedBall_self (Real.exp_pos _).le⟩

theorem cellCoord_sub_zero (n : ℕ) (z : Rd d) (p p' : ℝ × Rd d) :
    (cellCoord n z p - cellCoord n z p') 0 = p.1 - p'.1 := by
  simp only [cellCoord, Pi.sub_apply, Fin.cons_zero]; ring

theorem tail_cellCoord_sub (n : ℕ) (z : Rd d) (p p' : ℝ × Rd d) :
    Fin.tail (cellCoord n z p) - Fin.tail (cellCoord n z p') = Real.exp n • WithLp.ofLp (p.2 - p'.2) := by
  simp only [cellCoord, Fin.tail_cons, ← smul_sub, ← WithLp.ofLp_sub, sub_sub_sub_cancel_right]

/-- The rescaled coordinates of a cell have diameter at most `2`. -/
theorem norm_cellCoord_sub_le {n : ℕ} {z : Rd d} {p p' : ℝ × Rd d} (hp : p ∈ cell n z) (hp' : p' ∈ cell n z) :
    ‖cellCoord n z p - cellCoord n z p'‖ ≤ 2 := by
  have hx : ‖p.2 - p'.2‖ ≤ 2 * Real.exp (-n) := by
    have h1 : dist p.2 z ≤ Real.exp (-n) := hp.2
    have h2 : dist p'.2 z ≤ Real.exp (-n) := hp'.2
    have := dist_triangle_right p.2 p'.2 z
    rw [dist_eq_norm] at this
    linarith
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [cellCoord_sub_zero, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hp.1.1, hp.1.2, hp'.1.1, hp'.1.2]
  · have h := congr_fun (tail_cellCoord_sub n z p p') j
    simp only [Fin.tail, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [Pi.sub_apply, h, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h3 : ‖WithLp.ofLp (p.2 - p'.2) j‖ ≤ ‖p.2 - p'.2‖ := by
      have h4 := HigherDimLFPP.Osc.norm_ofLp_sub_le (p.2 - p'.2) 0
      rw [WithLp.ofLp_zero, sub_zero, sub_zero] at h4
      exact (norm_le_pi_norm _ j).trans h4
    calc Real.exp n * ‖WithLp.ofLp (p.2 - p'.2) j‖ ≤ Real.exp n * (2 * Real.exp (-n)) := by
          gcongr; exact h3.trans hx
      _ = 2 := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- The chaining constant of the cells: `L_c = √(2 + 4 L e² d)`. -/
def cellLc (d : ℕ) : ℝ := √(2 + 4 * bandL d * Real.exp 2 * d)

theorem cellLc_sq (d : ℕ) : cellLc d ^ 2 = 2 + 4 * bandL d * Real.exp 2 * d :=
  Real.sq_sqrt (by have := bandL_nonneg (d := d); positivity)

/-- **Increments on a cell**: `‖bandT t x − bandT t' x'‖² ≤ L_c² ‖q − q'‖_∞` in the rescaled coordinates. -/
theorem norm_bandT_sub_le_cell {n : ℕ} {z : Rd d} {p p' : ℝ × Rd d} (hp : p ∈ cell n z)
    (hp' : p' ∈ cell n z) :
    ‖bandT p.1 p.2 - bandT p'.1 p'.2‖ ^ 2 ≤ cellLc d ^ 2 * ‖cellCoord n z p - cellCoord n z p'‖ := by
  rw [cellLc_sq]
  have hL := bandL_nonneg (d := d)
  set Δ := ‖cellCoord n z p - cellCoord n z p'‖ with hΔ
  have hΔ0 : 0 ≤ Δ := norm_nonneg _
  have hΔ2 : Δ ≤ 2 := norm_cellCoord_sub_le hp hp'
  -- the time coordinate
  have ht : |p.1 - p'.1| ≤ Δ := by
    have h := norm_le_pi_norm (cellCoord n z p - cellCoord n z p') 0
    rwa [cellCoord_sub_zero, Real.norm_eq_abs] at h
  -- the space coordinates
  have hx : Real.exp (2 * n) * ‖p.2 - p'.2‖ ^ 2 ≤ d * Δ ^ 2 := by
    have h1 := HigherDimLFPP.norm_toLp_sq_le_dim_mul (d := d) (WithLp.ofLp (p.2 - p'.2))
    rw [WithLp.toLp_ofLp] at h1
    have h2 : Real.exp n * ‖WithLp.ofLp (p.2 - p'.2)‖ ≤ Δ := by
      have h := norm_tail_sub_le (cellCoord n z p) (cellCoord n z p')
      rwa [tail_cellCoord_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h
    have e : Real.exp (2 * n) = Real.exp n ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc Real.exp n ^ 2 * ‖p.2 - p'.2‖ ^ 2 ≤ Real.exp n ^ 2 * (d * ‖WithLp.ofLp (p.2 - p'.2)‖ ^ 2) := by
          gcongr
      _ = d * (Real.exp n * ‖WithLp.ofLp (p.2 - p'.2)‖) ^ 2 := by ring
      _ ≤ d * Δ ^ 2 := by gcongr
  have key : ∀ q q' : ℝ × Rd d, q ∈ cell n z → q' ∈ cell n z → q'.1 ≤ q.1 →
      |q.1 - q'.1| ≤ Δ → Real.exp (2 * n) * ‖q.2 - q'.2‖ ^ 2 ≤ d * Δ ^ 2 →
      ‖bandT q.1 q.2 - bandT q'.1 q'.2‖ ^ 2 ≤ (2 + 4 * bandL d * Real.exp 2 * d) * Δ := by
    intro q q' hq hq' hle htq hxq
    have hq0 : (0 : ℝ) ≤ q'.1 := (Nat.cast_nonneg n).trans hq'.1.1
    have h1 := norm_bandT_sub_le (d := d) hq0 hle q.2 q'.2
    have h2 : Real.exp (2 * q'.1) ≤ Real.exp 2 * Real.exp (2 * n) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hq'.1.2])
    have h3 : q.1 - q'.1 ≤ Δ := (le_abs_self _).trans htq
    have h4 : Real.exp (2 * q'.1) * ‖q.2 - q'.2‖ ^ 2 ≤ Real.exp 2 * (d * Δ ^ 2) := by
      calc Real.exp (2 * q'.1) * ‖q.2 - q'.2‖ ^ 2 ≤ Real.exp 2 * Real.exp (2 * n) * ‖q.2 - q'.2‖ ^ 2 := by
            gcongr
        _ = Real.exp 2 * (Real.exp (2 * n) * ‖q.2 - q'.2‖ ^ 2) := by ring
        _ ≤ Real.exp 2 * (d * Δ ^ 2) := by gcongr
    have h5 : Δ ^ 2 ≤ 2 * Δ := by nlinarith
    have hE := Real.exp_pos 2
    calc ‖bandT q.1 q.2 - bandT q'.1 q'.2‖ ^ 2
        ≤ 2 * (q.1 - q'.1) + 2 * bandL d * (Real.exp (2 * q'.1) * ‖q.2 - q'.2‖ ^ 2) := by linarith
      _ ≤ 2 * Δ + 2 * bandL d * (Real.exp 2 * (d * (2 * Δ))) := by
          have h6 : Real.exp (2 * q'.1) * ‖q.2 - q'.2‖ ^ 2 ≤ Real.exp 2 * (d * (2 * Δ)) :=
            h4.trans (by gcongr)
          have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 2 * bandL d)
          linarith
      _ = (2 + 4 * bandL d * Real.exp 2 * d) * Δ := by ring
  rcases le_total p'.1 p.1 with h | h
  · exact key p p' hp hp' h ht hx
  · have h' := key p' p hp' hp h (by rwa [abs_sub_comm]) (by rwa [norm_sub_rev])
    rwa [norm_sub_rev] at h'

/-- The variance on a cell: `‖bandT t x − bandT n z‖² ≤ 2 + 2L`. -/
theorem norm_bandT_sub_center_le {n : ℕ} {z : Rd d} {p : ℝ × Rd d} (hp : p ∈ cell n z) :
    ‖bandT p.1 p.2 - bandT n z‖ ^ 2 ≤ 2 + 2 * bandL d := by
  have hL := bandL_nonneg (d := d)
  have h1 := norm_bandT_sub_le (d := d) (Nat.cast_nonneg n) hp.1.1 p.2 z
  have hx : ‖p.2 - z‖ ≤ Real.exp (-n) := by rw [← dist_eq_norm]; exact hp.2
  have h2 : Real.exp (2 * n) * ‖p.2 - z‖ ^ 2 ≤ 1 := by
    have e : Real.exp (2 * n) = (Real.exp (-n))⁻¹ ^ 2 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    rw [e, ← mul_pow]
    have h3 : (Real.exp (-n))⁻¹ * ‖p.2 - z‖ ≤ 1 := by
      rw [inv_mul_le_iff₀ (Real.exp_pos _), mul_one]; exact hx
    have h4 : 0 ≤ (Real.exp (-n))⁻¹ * ‖p.2 - z‖ := by positivity
    nlinarith
  have h5 : 2 * bandL d * Real.exp (2 * n) * ‖p.2 - z‖ ^ 2 ≤ 2 * bandL d := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * bandL d)
    linarith [show 2 * bandL d * Real.exp (2 * n) * ‖p.2 - z‖ ^ 2 =
      2 * bandL d * (Real.exp (2 * n) * ‖p.2 - z‖ ^ 2) by ring]
  linarith [hp.1.2]

/-- The cell chaining constant `M = 20 √5 L_c √(((d+1) + 1) · 2)`. -/
def cellM (d : ℕ) : ℝ := 20 * √5 * cellLc d * √((((d + 1 : ℕ) : ℝ) + 1) * 2)

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {H : ℝ → Rd d → Ω → ℝ}

/-- **Cell tail** (chaining + Borell–TIS): for every `n`, `z` and `u ≥ 0`,
`P(∃ (t, x) ∈ [n, n+1] × B̄(z, e^{-n}), M + u < |H_t(x) − H_n(z)|) ≤ 2 exp(−u²/(2(2 + 2L)))`. -/
theorem cell_tail (hH : IsBandField P W H) (hW : IsWhiteNoise P W) (n : ℕ) (z : Rd d) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | ∃ p ∈ cell n z, cellM d + u < |H p.1 p.2 ω - H n z ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * (2 + 2 * bandL d)))) := by
  have := hW.isProbabilityMeasure
  set K : Set (ℝ × Rd d) := cell n z with hK
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_cell n z)
  have : Nonempty K := ⟨⟨((n : ℝ), z), mem_cell_self n z⟩⟩
  set X : K → Ω → ℝ := fun p ω => H (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω - H n z ω with hXdef
  have hX : IsGaussianProcess X P := hH.isGaussianProcess_sub hW (fun p : K => (p : ℝ × Rd d)) n z
  have h0 : ∀ p, ∫ ω, X p ω ∂P = 0 := fun p => by
    simp only [hXdef]
    rw [integral_sub (hH.integrable hW _ _) (hH.integrable hW _ _), hH.integral_eq_zero hW,
      hH.integral_eq_zero hW, sub_zero]
  have hc : ∀ ω, Continuous fun p => X p ω := fun ω =>
    ((hH.continuous ω).comp continuous_subtype_val).sub continuous_const
  have hXinc : ∀ p p' : K, ∫ ω, (X p ω - X p' ω) ^ 2 ∂P =
      ‖bandT (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 - bandT (p' : ℝ × Rd d).1 (p' : ℝ × Rd d).2‖ ^ 2 := by
    intro p p'
    simp only [hXdef, sub_sub_sub_cancel_right]
    exact hH.integral_sub_sq hW _ _ _ _
  have hchain : ∀ Y : K → Ω → ℝ, IsGaussianProcess Y P → (∀ p, ∫ ω, Y p ω ∂P = 0) →
      (∀ p p' : K, ∫ ω, (Y p ω - Y p' ω) ^ 2 ∂P =
        ‖bandT (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 - bandT (p' : ℝ × Rd d).1 (p' : ℝ × Rd d).2‖ ^ 2) →
      ∀ (m : ℕ) (t : Fin (m + 1) → K), ∫ ω, ⨆ i, Y (t i) ω ∂P ≤ cellM d := by
    intro Y hY hY0 hYinc m t
    have h := LQGMetric.SupTail.integral_iSup_family_le hY hY0 (n := m + 1) (d := d + 1)
      (Nat.succ_pos m) t (fun p => cellCoord n z (p : ℝ × Rd d)) (L := cellLc d) (a := 2)
      (Real.sqrt_nonneg _) (fun i j => norm_cellCoord_sub_le (t i).2 (t j).2) (fun i j => ?_)
    · simpa only [cellM] using h
    · rw [hYinc]
      exact norm_bandT_sub_le_cell (t i).2 (t j).2
  have hnX : IsGaussianProcess (fun p ω => -X p ω) P := LQGMetric.SupTail.isGaussianProcess_neg hX
  have hnX0 : ∀ p, ∫ ω, -X p ω ∂P = 0 := fun p => by rw [integral_neg, h0, neg_zero]
  have hnXinc : ∀ p p' : K, ∫ ω, (-X p ω - -X p' ω) ^ 2 ∂P =
      ‖bandT (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 - bandT (p' : ℝ × Rd d).1 (p' : ℝ × Rd d).2‖ ^ 2 := by
    intro p p'
    have e : ∀ ω, (-X p ω - -X p' ω) ^ 2 = (X p ω - X p' ω) ^ 2 := fun ω => by ring
    simp_rw [e]
    exact hXinc p p'
  obtain ⟨hint, hM⟩ := LQGMetric.SupTail.integrable_iSup_of_continuous hX hc (hchain X hX h0 hXinc)
  obtain ⟨hint', hM'⟩ := LQGMetric.SupTail.integrable_iSup_of_continuous hnX
    (fun ω => (hc ω).neg) (hchain _ hnX hnX0 hnXinc)
  have hvar : ∀ p : K, Var[X p; P] ≤ (√(2 + 2 * bandL d)) ^ 2 := fun p => by
    rw [Real.sq_sqrt (by have := bandL_nonneg (d := d); positivity)]
    rw [show X p = fun ω => H (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω - H n z ω from rfl, hH.variance_sub hW]
    exact norm_bandT_sub_center_le p.2
  have htail := LQGMetric.SupTail.tail_iSup_abs_le hX h0 hc hint hint' hM hM' hvar hu
  have hsub : {ω | ∃ p ∈ cell n z, cellM d + u < |H p.1 p.2 ω - H n z ω|} ⊆
      {ω | cellM d + u ≤ ⨆ p, |X p ω|} := by
    rintro ω ⟨p, hp, hlt⟩
    have hb : BddAbove (range fun p : K => |X p ω|) :=
      (isCompact_range (continuous_abs.comp (hc ω))).bddAbove
    exact hlt.le.trans (le_ciSup (f := fun p : K => |X p ω|) hb ⟨p, hp⟩)
  calc P {ω | ∃ p ∈ cell n z, cellM d + u < |H p.1 p.2 ω - H n z ω|}
      ≤ P {ω | cellM d + u ≤ ⨆ p, |X p ω|} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | cellM d + u ≤ ⨆ p, |X p ω|}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * (2 + 2 * bandL d)))) := by
        refine ENNReal.ofReal_le_ofReal (htail.trans_eq ?_)
        rw [Real.sq_sqrt (by have := bandL_nonneg (d := d); positivity)]

end Tail

/-! ## Grids -/

open HigherDimLFPP.Osc in
/-- The grid of mesh `e^{-n}/√d` in the box `[-R, R]^d`: every point of the box is within `e^{-n}` of it. -/
def gridN (d : ℕ) (R : ℝ) (n : ℕ) : Finset (Rd d) := grid 0 R (Real.exp (-n) / √(d : ℝ))

theorem sqrt_dim_pos [NeZero d] : 0 < √(d : ℝ) :=
  Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d)))

theorem mesh_pos [NeZero d] (n : ℕ) : 0 < Real.exp (-n) / √(d : ℝ) := div_pos (Real.exp_pos _) sqrt_dim_pos

/-- `#G_n ≤ (2R√d + 1)^d e^{dn}`. -/
theorem card_gridN_le [NeZero d] {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    ((gridN d R n).card : ℝ) ≤ (2 * R * √(d : ℝ) + 1) ^ d * Real.exp (d * n) := by
  refine (HigherDimLFPP.Osc.card_grid_le 0 hR (mesh_pos n)).trans ?_
  have hs := sqrt_dim_pos (d := d)
  have e1 : 2 * R / (Real.exp (-n) / √(d : ℝ)) = 2 * R * √(d : ℝ) * Real.exp n := by
    rw [Real.exp_neg]; field_simp
  have e2 : Real.exp (d * n) = Real.exp n ^ d := by rw [← Real.exp_nat_mul]
  rw [e1, e2, ← mul_pow]
  have h1 : 1 ≤ Real.exp n := Real.one_le_exp (Nat.cast_nonneg n)
  gcongr
  nlinarith [show 0 ≤ 2 * R * √(d : ℝ) by positivity]

/-- Every point of the box is within `e^{-n}` of its grid point, which belongs to `G_n`. -/
theorem exists_gridN [NeZero d] {R : ℝ} (n : ℕ) {x : Rd d} (hx : x ∈ HigherDimLFPP.Osc.box 0 R) :
    ∃ z ∈ gridN d R n, ‖x - z‖ ≤ Real.exp (-n) := by
  refine ⟨_, HigherDimLFPP.Osc.gridOf_mem_grid 0 (mesh_pos n) hx, ?_⟩
  refine (HigherDimLFPP.Osc.norm_sub_gridOf_le 0 (mesh_pos n) hx).trans (le_of_eq ?_)
  have hs := sqrt_dim_pos (d := d)
  field_simp

/-! ## The uniform linear bound (C.6.1.4) -/

section Linear

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {H : ℝ → Rd d → Ω → ℝ}

/-- The bad event at level `n`: a grid value above `λ n` (`λ = √(2d) + ε/2`) or a cell oscillation above `M + εn/2`. -/
def badSet (H : ℝ → Rd d → Ω → ℝ) (R ε : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ z ∈ gridN d R n, (√(2 * d) + ε / 2) * n ≤ |H n z ω|} ∪
    {ω | ∃ z ∈ gridN d R n, ∃ p ∈ cell n z, cellM d + ε * n / 2 < |H p.1 p.2 ω - H n z ω|}

/-- The union bound at level `n ≥ 1`. -/
theorem measure_badSet_le [NeZero d] (hH : IsBandField P W H) (hW : IsWhiteNoise P W) {R ε : ℝ} (hR : 0 ≤ R)
    (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    P (badSet H R ε n) ≤ ENNReal.ofReal ((2 * R * √(d : ℝ) + 1) ^ d *
      (2 * Real.exp (d * n - (√(2 * d) + ε / 2) ^ 2 / 2 * n) +
        2 * Real.exp (d * n - ε ^ 2 / (8 * (2 + 2 * bandL d)) * n ^ 2))) := by
  have := hW.isProbabilityMeasure
  have hL := bandL_nonneg (d := d)
  set A : ℝ := (2 * R * √(d : ℝ) + 1) ^ d with hA
  have hA0 : 0 ≤ A := by positivity
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  set lam : ℝ := √(2 * d) + ε / 2 with hlam
  have hlam0 : 0 ≤ lam := by positivity
  set G := gridN d R n with hG
  have hcard := card_gridN_le (d := d) hR n
  -- grid values
  have h1 : ∀ z ∈ G, P {ω | lam * n ≤ |H n z ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(lam ^ 2 / 2 * n))) := by
    intro z _
    have hlaw := hH.hasLaw hW (Nat.cast_nonneg n) z
    have h := LQGMetric.DZZ.tail_abs_le_of_hasLaw_le hlaw hn0
      (le_of_eq (Real.coe_toNNReal _ (Nat.cast_nonneg n))) (mul_nonneg hlam0 hn0.le)
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal (h.trans_eq ?_)
    congr 2
    field_simp
  -- cell oscillations
  have h2 : ∀ z ∈ G, P {ω | ∃ p ∈ cell n z, cellM d + ε * n / 2 < |H p.1 p.2 ω - H n z ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-(ε ^ 2 / (8 * (2 + 2 * bandL d)) * n ^ 2))) := by
    intro z _
    refine (cell_tail hH hW n z (by positivity : 0 ≤ ε * n / 2)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    congr 2
    field_simp
    ring
  have hsub : badSet H R ε n ⊆ (⋃ z ∈ G, {ω | lam * n ≤ |H n z ω|}) ∪
      ⋃ z ∈ G, {ω | ∃ p ∈ cell n z, cellM d + ε * n / 2 < |H p.1 p.2 ω - H n z ω|} := by
    rintro ω (⟨z, hz, h⟩ | ⟨z, hz, h⟩)
    · exact Or.inl (mem_biUnion hz h)
    · exact Or.inr (mem_biUnion hz h)
  have hsum1 := (measure_biUnion_finset_le G fun z => {ω | lam * n ≤ |H n z ω|}).trans
    (Finset.sum_le_sum h1)
  have hsum2 := (measure_biUnion_finset_le G fun z =>
    {ω | ∃ p ∈ cell n z, cellM d + ε * n / 2 < |H p.1 p.2 ω - H n z ω|}).trans (Finset.sum_le_sum h2)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum1 hsum2
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hsum1 hsum2).trans ?_))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : Real.exp (d * n - lam ^ 2 / 2 * n) = Real.exp (d * n) * Real.exp (-(lam ^ 2 / 2 * n)) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (d * n - ε ^ 2 / (8 * (2 + 2 * bandL d)) * n ^ 2) =
      Real.exp (d * n) * Real.exp (-(ε ^ 2 / (8 * (2 + 2 * bandL d)) * n ^ 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, e2]
  have hE1 := Real.exp_pos (-(lam ^ 2 / 2 * n))
  have hE2 := Real.exp_pos (-(ε ^ 2 / (8 * (2 + 2 * bandL d)) * n ^ 2))
  have hc1 : (G.card : ℝ) * (2 * Real.exp (-(lam ^ 2 / 2 * n))) ≤
      A * Real.exp (d * n) * (2 * Real.exp (-(lam ^ 2 / 2 * n))) := by gcongr
  have hc2 : (G.card : ℝ) * (2 * Real.exp (-(ε ^ 2 / (8 * (2 + 2 * bandL d)) * n ^ 2))) ≤
      A * Real.exp (d * n) * (2 * Real.exp (-(ε ^ 2 / (8 * (2 + 2 * bandL d)) * n ^ 2))) := by gcongr
  nlinarith

/-- **Borel–Cantelli**: a.s. the bad events at levels `n ≥ 1` occur only finitely often. -/
theorem ae_eventually_not_badSet [NeZero d] (hH : IsBandField P W H) (hW : IsWhiteNoise P W) {R ε : ℝ}
    (hR : 0 ≤ R) (hε : 0 < ε) : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ badSet H R ε (k + 1) := by
  have hL := bandL_nonneg (d := d)
  set A : ℝ := (2 * R * √(d : ℝ) + 1) ^ d with hA
  set f : ℕ → ℝ := fun n => A * (2 * Real.exp (d * n - (√(2 * d) + ε / 2) ^ 2 / 2 * n) +
    2 * Real.exp (d * n - ε ^ 2 / (8 * (2 + 2 * bandL d)) * n ^ 2)) with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have hlam : (d : ℝ) < (√(2 * d) + ε / 2) ^ 2 / 2 := by
    have h2d : √(2 * (d : ℝ)) ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
    have hs : 0 ≤ √(2 * (d : ℝ)) := Real.sqrt_nonneg _
    nlinarith
  have hfs : Summable f := by
    refine Summable.mul_left A (Summable.add ?_ ?_)
    · exact (summable_exp_mul_sub_mul hlam).mul_left 2
    · exact (summable_exp_mul_sub_sq (by positivity)).mul_left 2
  have hfs' : Summable fun k : ℕ => f (k + 1) := (summable_nat_add_iff 1).2 hfs
  refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k =>
    measure_badSet_le hH hW hR hε (Nat.le_add_left 1 k)))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => hf0 (k + 1)) hfs']
  exact ENNReal.ofReal_ne_top

/-- The uniform linear bound on a fixed box and for a fixed `ε > 0`. -/
theorem ae_le_linear_box [NeZero d] (hH : IsBandField P W H) (hW : IsWhiteNoise P W) {R ε : ℝ} (hR : 0 ≤ R)
    (hε : 0 < ε) : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ x ∈ HigherDimLFPP.Osc.box 0 R, ∀ t : ℝ, 0 ≤ t →
      H t x ω ≤ (√(2 * d) + ε) * t + C := by
  filter_upwards [ae_eventually_not_badSet hH hW hR hε] with ω hω
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hω
  -- the bounded part `[0, k₀ + 1] × box`
  have hcpt : IsCompact (Icc (0 : ℝ) (k₀ + 1) ×ˢ HigherDimLFPP.Osc.box (0 : Rd d) R) :=
    isCompact_Icc.prod (HigherDimLFPP.Osc.isCompact_box 0 R)
  obtain ⟨S, hS⟩ := (hcpt.image (hH.continuous ω)).isBounded.bddAbove
  have hsq : 0 ≤ √(2 * (d : ℝ)) := Real.sqrt_nonneg _
  refine ⟨max (cellM d) S, fun x hx t ht => ?_⟩
  rcases le_or_gt t (k₀ + 1) with htk | htk
  · have h1 : H t x ω ≤ S := hS ⟨(t, x), ⟨⟨ht, htk⟩, hx⟩, rfl⟩
    have h2 : 0 ≤ (√(2 * d) + ε) * t := by positivity
    linarith [le_max_right (cellM d) S]
  · set n : ℕ := ⌊t⌋₊ with hn
    have hnt : (n : ℝ) ≤ t := Nat.floor_le ht
    have htn : t < n + 1 := Nat.lt_floor_add_one t
    have hkn : k₀ + 1 ≤ n := by
      have : ((k₀ + 1 : ℕ) : ℝ) ≤ t := by push_cast; exact htk.le
      exact Nat.le_floor this
    have hgood := hk₀ (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at hgood
    obtain ⟨z, hz, hxz⟩ := exists_gridN (R := R) n hx
    have hcell : (t, x) ∈ cell n z := ⟨⟨hnt, htn.le⟩, by rw [mem_closedBall, dist_eq_norm]; exact hxz⟩
    have hg1 : |H n z ω| < (√(2 * d) + ε / 2) * n := by
      by_contra hc
      exact hgood (Or.inl ⟨z, hz, not_lt.1 hc⟩)
    have hg2 : |H t x ω - H n z ω| ≤ cellM d + ε * n / 2 := by
      by_contra hc
      exact hgood (Or.inr ⟨z, hz, (t, x), hcell, not_le.1 hc⟩)
    have h3 : H t x ω ≤ |H n z ω| + |H t x ω - H n z ω| := by
      have := le_abs_self (H n z ω)
      have := le_abs_self (H t x ω - H n z ω)
      linarith
    have h4 : (√(2 * d) + ε) * (n : ℝ) ≤ (√(2 * d) + ε) * t := by gcongr
    linarith [le_max_left (cellM d) S]

/-- **Uniform linear bound** (blueprint C.6.1.4): a.s., for every compact `K` and every `ε > 0` there is `C` with
`H_t(x) ≤ (√(2d) + ε) t + C` for all `x ∈ K` and `t ≥ 0`. -/
theorem IsBandField.ae_le_linear [NeZero d] (hH : IsBandField P W H) (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → H t x ω ≤ (√(2 * d) + ε) * t + C := by
  have hall : ∀ᵐ ω ∂P, ∀ R m : ℕ, ∃ C : ℝ, ∀ x ∈ HigherDimLFPP.Osc.box 0 (R : ℝ), ∀ t : ℝ, 0 ≤ t →
      H t x ω ≤ (√(2 * d) + 1 / ((m : ℝ) + 1)) * t + C := by
    refine ae_all_iff.2 fun R => ae_all_iff.2 fun m => ?_
    exact ae_le_linear_box hH hW (Nat.cast_nonneg R) (by positivity)
  filter_upwards [hall] with ω hω K hK ε hε
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨C, hC⟩ := hω ⌈B⌉₊ m
  refine ⟨C, fun x hx t ht => ?_⟩
  have hbox : x ∈ HigherDimLFPP.Osc.box 0 (⌈B⌉₊ : ℝ) := fun i => by
    have h1 : |x i| ≤ ‖x‖ := by
      have := PiLp.norm_apply_le x i
      rwa [Real.norm_eq_abs] at this
    have h2 : (0 : Rd d) i = 0 := rfl
    rw [h2, sub_zero]
    exact h1.trans ((hB x hx).trans (Nat.le_ceil B))
  refine (hC x hbox t ht).trans ?_
  have : (√(2 * d) + 1 / ((m : ℝ) + 1)) * t ≤ (√(2 * d) + ε) * t := by gcongr
  linarith

/-! ## Lemma 6.1, subcritical form (C.6.1.5) -/

/-- **Uniform linear deficit**: for `Q > √(2d)` and `c < Q − √(2d)`, a.s., for every compact `K` there is `C₀` with
`V_t(x) = Qt − H_t(x) ≥ ct − C₀` for all `x ∈ K`, `t ≥ 0`. -/
theorem IsBandField.ae_deficit [NeZero d] (hH : IsBandField P W H) (hW : IsWhiteNoise P W) (Q : ℝ) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ∀ c : ℝ, c < Q - √(2 * d) →
      ∃ C₀ : ℝ, ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → c * t - C₀ ≤ Q * t - H t x ω := by
  filter_upwards [hH.ae_le_linear hW] with ω hω K hK c hc
  obtain ⟨C, hC⟩ := hω K hK (Q - √(2 * d) - c) (by linarith)
  refine ⟨C, fun x hx t ht => ?_⟩
  have := hC x hx t ht
  nlinarith

/-- **Uniform linear deficit at integer times** (packet PC1 item 3): for `c < Q − √(2d)`, a.s., for every compact `K`
there is `n₀` with `V_n(x) = Qn − H_n(x) ≥ cn` for all `x ∈ K` and `n ≥ n₀`. -/
theorem IsBandField.ae_deficit_eventually [NeZero d] (hH : IsBandField P W H) (hW : IsWhiteNoise P W) (Q : ℝ) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ∀ c : ℝ, c < Q - √(2 * d) →
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x ∈ K, c * n ≤ Q * n - H n x ω := by
  filter_upwards [hH.ae_deficit hW Q] with ω hω K hK c hc
  set c' : ℝ := (c + (Q - √(2 * d))) / 2 with hc'
  obtain ⟨C₀, hC₀⟩ := hω K hK c' (by rw [hc']; linarith)
  have hcc : 0 < c' - c := by rw [hc']; linarith
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (C₀ / (c' - c))
  refine ⟨n₀, fun n hn x hx => ?_⟩
  have h1 := hC₀ x hx n (Nat.cast_nonneg n)
  have h2 : C₀ ≤ (c' - c) * n := by
    rw [div_le_iff₀ hcc] at hn₀
    have : (n₀ : ℝ) ≤ n := Nat.cast_le.2 hn
    nlinarith
  linarith

/-- **Lemma 6.1, subcritical (geometric) form** (blueprint C.6.1.5): for `Q > √(2d)`, a.s., for every compact `K`,
`η > 0` and `0 < c < Q − √(2d)` there is `C` such that for all `x ∈ K`:
`Σ_{n ≥ m} e^{−η V_n(x)} ≤ C e^{−ηcm}` (`m ∈ ℕ`) and `∫_m^∞ e^{−η V_t(x)} dt ≤ C e^{−ηcm}` (`m ≥ 0`), with
`V_t(x) = Qt − H_t(x)` (the series converge and the integrands are integrable). -/
theorem IsBandField.ae_lemma61 [NeZero d] (hH : IsBandField P W H) (hW : IsWhiteNoise P W) (Q : ℝ) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ∀ η : ℝ, 0 < η → ∀ c : ℝ, 0 < c → c < Q - √(2 * d) →
      ∃ C : ℝ, ∀ x ∈ K,
        (∀ m : ℕ, Summable (fun k : ℕ => Real.exp (-η * (Q * (m + k : ℕ) - H (m + k : ℕ) x ω))) ∧
          ∑' k : ℕ, Real.exp (-η * (Q * (m + k : ℕ) - H (m + k : ℕ) x ω)) ≤ C * Real.exp (-η * c * m)) ∧
        (∀ m : ℝ, 0 ≤ m → IntegrableOn (fun t => Real.exp (-η * (Q * t - H t x ω))) (Ioi m) ∧
          ∫ t in Ioi m, Real.exp (-η * (Q * t - H t x ω)) ≤ C * Real.exp (-η * c * m)) := by
  filter_upwards [hH.ae_deficit hW Q] with ω hω K hK η hη c hc hcQ
  obtain ⟨C₀, hC₀⟩ := hω K hK c hcQ
  have hq0 : 0 ≤ Real.exp (-(η * c)) := (Real.exp_pos _).le
  have hq1 : Real.exp (-(η * c)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  set C : ℝ := Real.exp (η * C₀) * max (1 - Real.exp (-(η * c)))⁻¹ (η * c)⁻¹ with hCdef
  refine ⟨C, fun x hx => ⟨fun m => ?_, fun m hm => ?_⟩⟩
  · -- the series
    have hpt : ∀ k : ℕ, Real.exp (-η * (Q * (m + k : ℕ) - H (m + k : ℕ) x ω)) ≤
        Real.exp (η * C₀) * Real.exp (-η * c * m) * Real.exp (-(η * c)) ^ k := by
      intro k
      have h := hC₀ x hx ((m + k : ℕ) : ℝ) (Nat.cast_nonneg _)
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast at h ⊢
      nlinarith
    have hgeo : Summable fun k : ℕ => Real.exp (η * C₀) * Real.exp (-η * c * m) * Real.exp (-(η * c)) ^ k :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left _
    have hs : Summable (fun k : ℕ => Real.exp (-η * (Q * (m + k : ℕ) - H (m + k : ℕ) x ω))) :=
      hgeo.of_nonneg_of_le (fun k => (Real.exp_pos _).le) hpt
    refine ⟨hs, (hs.tsum_le_tsum hpt hgeo).trans ?_⟩
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    have h1 : (1 - Real.exp (-(η * c)))⁻¹ ≤ max (1 - Real.exp (-(η * c)))⁻¹ (η * c)⁻¹ := le_max_left _ _
    have h2 := Real.exp_pos (η * C₀)
    have h3 := Real.exp_pos (-η * c * m)
    calc Real.exp (η * C₀) * Real.exp (-η * c * m) * (1 - Real.exp (-(η * c)))⁻¹
        ≤ Real.exp (η * C₀) * Real.exp (-η * c * m) * max (1 - Real.exp (-(η * c)))⁻¹ (η * c)⁻¹ := by gcongr
      _ = C * Real.exp (-η * c * m) := by rw [hCdef]; ring
  · -- the integral
    have hηc : -(η * c) < 0 := by nlinarith
    have hpt : ∀ t ∈ Ioi m, Real.exp (-η * (Q * t - H t x ω)) ≤ Real.exp (η * C₀) * Real.exp (-(η * c) * t) := by
      intro t htm
      have h := hC₀ x hx t (hm.trans (le_of_lt htm))
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have hint : IntegrableOn (fun t => Real.exp (η * C₀) * Real.exp (-(η * c) * t)) (Ioi m) :=
      (integrableOn_exp_mul_Ioi hηc m).const_mul _
    have hcont : Continuous fun t => Real.exp (-η * (Q * t - H t x ω)) :=
      Real.continuous_exp.comp (continuous_const.mul ((continuous_const.mul continuous_id).sub
        (hH.continuous_time x ω)))
    have hI : IntegrableOn (fun t => Real.exp (-η * (Q * t - H t x ω))) (Ioi m) := by
      refine hint.mono' hcont.aestronglyMeasurable.restrict ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hpt t ht
    refine ⟨hI, (setIntegral_mono_on hI hint measurableSet_Ioi hpt).trans ?_⟩
    rw [integral_const_mul, integral_exp_mul_Ioi hηc]
    have h1 : (η * c)⁻¹ ≤ max (1 - Real.exp (-(η * c)))⁻¹ (η * c)⁻¹ := le_max_right _ _
    have h2 := Real.exp_pos (η * C₀)
    have h3 := Real.exp_pos (-η * c * m)
    have e : -Real.exp (-(η * c) * m) / -(η * c) = Real.exp (-η * c * m) * (η * c)⁻¹ := by
      rw [neg_div_neg_eq, div_eq_mul_inv]; ring_nf
    rw [e]
    calc Real.exp (η * C₀) * (Real.exp (-η * c * m) * (η * c)⁻¹)
        ≤ Real.exp (η * C₀) * (Real.exp (-η * c * m) * max (1 - Real.exp (-(η * c)))⁻¹ (η * c)⁻¹) := by
          gcongr
      _ = C * Real.exp (-η * c * m) := by rw [hCdef]; ring

end Linear

end ConformalDimension.Chaos
