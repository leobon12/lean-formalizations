import SmallParameterAllDim.F.SegPairing
import SmallParameterAllDim.G.Line.Triangle
import SmallParameterAllDim.G.Remainder.GoodEvent
import SmallParameterAllDim.G.Unif.Concentration
import SmallParameterAllDim.F.FaceMedian
import SmallParameterAllDim.R2.Inputs.Strong

/-!
# PF-ALPHA: the exponent estimate `|ξ Q(ξ) - 1| = O(ξ^{1+θ})` (PLAN-F, Layer E; finding PF-F1)

`phiXi_sub_one_rate` (the planned statement, rate `ξ^{1 + 1/512}`) and the stronger
`phiXi_sub_one_rate_sixteenth` (rate `ξ^{1 + 1/16}`), every `d ≥ 2`, with `α = ξ Q(ξ) = ξ * distExp d ξ`.

Route (PLAN-F D-4, the doubling comparison replacing F's §5.3 reweighting and Lemma 5.2): pick ONE field `g` in the
intersection of four events of probability `≥ 7/8` each plus a null set:
* `S ≤ 8C ξ^{1+1/16}` where `S = sup_{x,y ∈ B̄₁} |ρ(x,y) - |x-y|^α - ξ L(x,y)|` (PF-510 at `R = 1`, `p = 1`, Markov;
  `S` is replaced by its sup over a countable dense set, which is measurable, and recovered from continuity of `L`);
* `Δ ≤ δ = C ξ log(e/ξ)` (G Lemma 4.2, PG-L42 `G.euclid_good_event`, landed);
* the Kolmogorov chaining of the pairing process is good from level `N` on (`KGood N`), with `N` fixed independently of
  `ξ` (the field and `L` do not depend on `ξ`), and `|⟨g, φ_*⟩| ≤ Λ`;
* a.s.: `L` continuous (`F.segPairing_spec`), `L(0,e₁/2) + L(e₁/2,e₁) = L(0,e₁)` (G's `Triangle.ae_segPairing_split`),
  a constant-speed `ρ`-geodesic `0 → e₁` exists (`G.ae_exists_constSpeedGeod_rho`).
On that field: upper bound `ρ(0,e₁) ≤ ρ(0,e₁/2) + ρ(e₁/2,e₁)` gives `1 ≤ 2^{1-α} + 3S`; the geodesic crosses `|z| = 1/2`
at `z` with `|z - e₁/2| ≤ √(2δ)` (`exists_crossing_half`), so `ρ(0,e₁) = ρ(0,z) + ρ(z,e₁) ≥ 2·2^{-α} + ξ(L(0,z) + L(z,e₁)) - 2S`
(only `α ≥ 0` and `|e₁ - z| ≥ 1/2` are used), and the modulus `|ΔL| ≤ C θ^n`, `θ = 2^{-1/4}`, at the dyadic scale of
`√δ` gives `2^{1-α} ≤ 1 + 3S + C ξ^{1+1/16}`. Inverting `2^{1-α}` (`abs_sub_one_le_of_two_mul_half_rpow`) ends the proof.

## Inputs taken as named hypotheses
PF-510 (`F/Spatial/FirstOrderSup.lean`, running) is the `Prop` `FirstOrderSupStmt d`: its planned statement
`firstOrder_sup_Lp` (PLAN-F §3) verbatim after `(hd : 2 ≤ d)`, with `firstOrderErr` written out. Nothing else is assumed:
PLAN-F also lists PG-L44 (pointwise expansions at the three pairs) and PF-SP3 (Hölder moments of `L`), but PF-510's
spatial sup already contains the three pairs, and the modulus of `L` is derived here from the landed moment bound
`SegPair.momentBound_kProc` and QuantumZipper's chaining (`KolmG.level_mod_G`, `KolmN.measure_badSetG_le_N`), so neither
is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open scoped ENNReal

namespace SmallParameterAllDim.F

variable {d : ℕ}

namespace Exponent

/-! ## Deterministic part -/

/-- Inverting `2^{1-α} = 2 (1/2)^α ∈ [1 - ε, 1 + ε]` (with `ε ≤ 1/2`): `|α - 1| ≤ 3ε`. -/
theorem abs_sub_one_le_of_two_mul_half_rpow {α ε : ℝ} (hε : ε ≤ 1 / 2)
    (hlo : 1 - ε ≤ 2 * (1 / 2 : ℝ) ^ α) (hhi : 2 * (1 / 2 : ℝ) ^ α ≤ 1 + ε) : |α - 1| ≤ 3 * ε := by
  set v : ℝ := 2 * (1 / 2 : ℝ) ^ α with hv
  have hv0 : 0 < v := by positivity
  have hε0 : 0 ≤ ε := by linarith
  have hlog : Real.log v = (1 - α) * Real.log 2 := by
    rw [hv, Real.log_mul two_ne_zero (by positivity : (1 / 2 : ℝ) ^ α ≠ 0), Real.log_rpow (by norm_num),
      one_div, Real.log_inv]
    ring
  have h1 : Real.log v ≤ v - 1 := Real.log_le_sub_one_of_pos hv0
  have h2 : 1 - v⁻¹ ≤ Real.log v := Real.one_sub_inv_le_log_of_pos hv0
  have hl2 : (2 : ℝ) / 3 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hinv : v⁻¹ ≤ 1 + 2 * ε := by
    rw [inv_le_iff_one_le_mul₀ hv0]
    nlinarith
  have hup : (1 - α) * Real.log 2 ≤ ε := by linarith
  have hdn : -(2 * ε) ≤ (1 - α) * Real.log 2 := by linarith
  rw [abs_le]
  constructor
  · -- α - 1 ≥ -3ε, i.e. (1 - α) ≤ 3ε
    by_contra hc
    replace hc := not_le.1 hc
    have : 3 * ε * Real.log 2 < (1 - α) * Real.log 2 := by
      apply mul_lt_mul_of_pos_right _ (by linarith); linarith
    nlinarith
  · by_contra hc
    replace hc := not_le.1 hc
    have : (1 - α) * Real.log 2 < -(3 * ε) * Real.log 2 := by
      apply mul_lt_mul_of_pos_right _ (by linarith); linarith
    nlinarith

/-- The midpoint `m = e₁/2`. -/
abbrev mid (d : ℕ) : Rd d := (1 / 2 : ℝ) • e₁ d

theorem norm_mid (hd : 1 ≤ d) : ‖mid d‖ = 1 / 2 := by
  rw [norm_smul, G.norm_e₁_eq hd]; norm_num

theorem mid_sub_e₁ : mid d - e₁ d = (-(1 / 2) : ℝ) • e₁ d := by
  rw [show (-(1 / 2) : ℝ) = 1 / 2 - 1 by norm_num, sub_smul, one_smul]

theorem norm_mid_sub_e₁ (hd : 1 ≤ d) : ‖mid d - e₁ d‖ = 1 / 2 := by
  rw [mid_sub_e₁, norm_smul, G.norm_e₁_eq hd]; norm_num

/-- **The doubling comparison** (PLAN-F D-4). If `ρ` is a metric with `|ρ(x,y) - |x-y|^α - ξ L(x,y)| ≤ S` on
`B̄₁ × B̄₁`, `L` is additive at the collinear triple `(0, e₁/2, e₁)`, and some `z` with `|z| = 1/2` splits
`ρ(0, e₁)` with `|L(0,z) - L(0,e₁/2)|, |L(z,e₁) - L(e₁/2,e₁)| ≤ T`, then
`1 - 3S ≤ 2^{1-α} ≤ 1 + 3S + 2ξT`. -/
theorem doubling_bounds (hd : 1 ≤ d) {ρ : Rd d × Rd d → ℝ} (hρ : IsMetricFn ρ) {L : Rd d → Rd d → ℝ}
    {α ξ S T : ℝ} (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hS : ∀ x ∈ closedBall (0 : Rd d) 1, ∀ y ∈ closedBall (0 : Rd d) 1,
      |ρ (x, y) - ‖x - y‖ ^ α - ξ * L x y| ≤ S)
    (hadd : L 0 (mid d) + L (mid d) (e₁ d) = L 0 (e₁ d))
    {z : Rd d} (hz : ‖z‖ = 1 / 2) (hgeo : ρ (0, e₁ d) = ρ (0, z) + ρ (z, e₁ d))
    (hT1 : |L 0 z - L 0 (mid d)| ≤ T) (hT2 : |L z (e₁ d) - L (mid d) (e₁ d)| ≤ T) :
    1 - 3 * S ≤ 2 * (1 / 2 : ℝ) ^ α ∧ 2 * (1 / 2 : ℝ) ^ α ≤ 1 + 3 * S + 2 * ξ * T := by
  have he : ‖e₁ d‖ = 1 := G.norm_e₁_eq hd
  have h0B : (0 : Rd d) ∈ closedBall (0 : Rd d) 1 := mem_closedBall_self zero_le_one
  have heB : e₁ d ∈ closedBall (0 : Rd d) 1 := mem_closedBall_zero_iff.2 he.le
  have hmB : mid d ∈ closedBall (0 : Rd d) 1 := mem_closedBall_zero_iff.2 (by rw [norm_mid hd]; norm_num)
  have hzB : z ∈ closedBall (0 : Rd d) 1 := mem_closedBall_zero_iff.2 (by rw [hz]; norm_num)
  have n0e : ‖(0 : Rd d) - e₁ d‖ ^ α = 1 := by rw [zero_sub, norm_neg, he, Real.one_rpow]
  have n0m : ‖(0 : Rd d) - mid d‖ ^ α = (1 / 2 : ℝ) ^ α := by rw [zero_sub, norm_neg, norm_mid hd]
  have nme : ‖mid d - e₁ d‖ ^ α = (1 / 2 : ℝ) ^ α := by rw [norm_mid_sub_e₁ hd]
  have n0z : ‖(0 : Rd d) - z‖ ^ α = (1 / 2 : ℝ) ^ α := by rw [zero_sub, norm_neg, hz]
  have nze : (1 / 2 : ℝ) ^ α ≤ ‖z - e₁ d‖ ^ α := by
    refine Real.rpow_le_rpow (by norm_num) ?_ hα
    have := norm_sub_norm_le (e₁ d) z
    rw [norm_sub_rev] at this
    rw [he, hz] at this
    linarith
  have s0e := abs_le.1 (hS 0 h0B (e₁ d) heB)
  have s0m := abs_le.1 (hS 0 h0B (mid d) hmB)
  have sme := abs_le.1 (hS (mid d) hmB (e₁ d) heB)
  have s0z := abs_le.1 (hS 0 h0B z hzB)
  have sze := abs_le.1 (hS z hzB (e₁ d) heB)
  rw [n0e] at s0e
  rw [n0m] at s0m
  rw [nme] at sme
  rw [n0z] at s0z
  have htri := hρ.triangle 0 (mid d) (e₁ d)
  have t1 := abs_le.1 hT1
  have t2 := abs_le.1 hT2
  have hξT1 : ξ * L 0 (mid d) - ξ * T ≤ ξ * L 0 z := by nlinarith
  have hξT2 : ξ * L (mid d) (e₁ d) - ξ * T ≤ ξ * L z (e₁ d) := by nlinarith
  have hadd' : ξ * L 0 (mid d) + ξ * L (mid d) (e₁ d) = ξ * L 0 (e₁ d) := by rw [← mul_add, hadd]
  constructor
  · linarith
  · linarith

/-- **The midpoint crossing.** A constant-speed geodesic `0 → e₁` of a metric that is `δ`-close to the Euclidean one
on `B̄₃` (`δ ≤ 1/100`, PG-AG's `ApproxGeodRd`) crosses the sphere `|z| = 1/2` at a point `z` that splits `ρ(0, e₁)`
and lies within `√(2δ)` of `e₁/2`. -/
theorem exists_crossing_half (hd : 1 ≤ d) {ρ : ContMetric d} {η : C(unitInterval, Rd d)} {δ : ℝ}
    (hη : IsConstSpeedGeod ρ 0 (e₁ d) η) (hA : G.ApproxGeodRd d ρ.1 η δ) :
    ∃ z : Rd d, ‖z‖ = 1 / 2 ∧ ρ.1 (0, e₁ d) = ρ.1 (0, z) + ρ.1 (z, e₁ d) ∧
      ‖z - mid d‖ ≤ Real.sqrt (2 * δ) := by
  have he : ‖e₁ d‖ = 1 := G.norm_e₁_eq hd
  have hcont : Continuous fun t : unitInterval => ‖η t‖ := continuous_norm.comp η.continuous
  have hmem : (1 / 2 : ℝ) ∈ Icc (‖η 0‖) (‖η 1‖) := by
    rw [hη.1, hη.2.1, norm_zero, he]; constructor <;> norm_num
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hcont hmem
  simp only at ht
  refine ⟨η t, ht, ?_, ?_⟩
  · have h1 := hη.2.2 0 t
    have h2 := hη.2.2 t 1
    rw [hη.1] at h1
    rw [hη.2.1] at h2
    have t0 : (0 : ℝ) ≤ t := t.2.1
    have t1 : (t : ℝ) ≤ 1 := t.2.2
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at h1 h2
    rw [h1, h2, abs_of_nonpos (by linarith : (t : ℝ) - 1 ≤ 0), zero_sub, abs_neg, abs_of_nonneg t0]
    ring
  · have hδ0 := hA.nonneg
    have hδ1 := hA.le
    have hb := hA.norm_add_norm_sub_le hd t
    rw [ht] at hb
    set z := η t
    have hze : ‖z - e₁ d‖ ≤ 1 / 2 + 3 * δ := by linarith
    have hze0 : 0 ≤ ‖z - e₁ d‖ := norm_nonneg _
    -- parallelogram law with `x = z - m`, `y = m`
    have hpar := parallelogram_law_with_norm ℝ (z - mid d) (mid d)
    have e1 : z - mid d + mid d = z := sub_add_cancel z (mid d)
    have e2 : z - mid d - mid d = z - e₁ d := by
      rw [sub_sub, ← two_smul ℝ (mid d), smul_smul]; norm_num
    rw [e1, e2, ht, norm_mid hd] at hpar
    have hsq : ‖z - mid d‖ ^ 2 ≤ 2 * δ := by nlinarith
    rw [← Real.sqrt_sq (norm_nonneg (z - mid d))]
    exact Real.sqrt_le_sqrt hsq

/-! ## A quantitative modulus of continuity of `L` (Kolmogorov chaining with an explicit level threshold)

The landed pairing chain (`F/SegPairing/Kolm.lean`) proves the moment bounds `momentBound_kProc` of the process
`kProc` on `ℝ^{2d+1}` (all orders) but exports only continuity. Running QuantumZipper's dyadic chaining with the level
threshold `θ = 2^{-1/4}` gives a modulus `|L(x,y) - L(x',y')| ≤ C θ^n` for `|x - x'|, |y - y'| < 2^{-n}`, `n ≥ N(g)`,
where `N(g)` is a.s. finite and, being independent of `ξ`, can be fixed with probability `≥ 1 - ε`. -/

/-- The level threshold `θ = 2^{-1/4}`. -/
def thetaK : ℝ := (1 / 2 : ℝ) ^ (1 / 4 : ℝ)

theorem thetaK_pos : 0 < thetaK := by unfold thetaK; positivity

theorem thetaK_lt_one : thetaK < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

theorem thetaK_pow_four : thetaK ^ 4 = 1 / 2 := by
  unfold thetaK
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem thetaK_pow (n : ℕ) : thetaK ^ n = ((1 / 2 : ℝ) ^ n) ^ (1 / 4 : ℝ) := by
  unfold thetaK
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    mul_comm]

theorem half_pow_le_thetaK_pow (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ thetaK ^ n := by
  refine pow_le_pow_left₀ (by norm_num) ?_ n
  unfold thetaK
  calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)

/-- The moment order `k = 2(2d+1) + 2` (moments `2k`, exponent `k`). -/
abbrev kOrd (d : ℕ) : ℕ := 2 * (d + d + 1) + 2

/-- With `p = 2k`, `a = k`, the chaining ratio `2^{2d+1} 2^{-a} / θ^p` equals `1/2`. -/
theorem ratio_eq (d : ℕ) :
    (2 : ℝ) ^ (d + d + 1) * ((1 / 2 : ℝ) ^ ((kOrd d : ℕ) : ℝ) / thetaK ^ (2 * kOrd d)) = 1 / 2 := by
  rw [Real.rpow_natCast]
  have e1 : thetaK ^ (2 * kOrd d) = (1 / 2 : ℝ) ^ (d + d + 1 + 1) := by
    rw [show 2 * kOrd d = 4 * (d + d + 1 + 1) by unfold kOrd; ring, pow_mul, thetaK_pow_four]
  have e2 : (1 / 2 : ℝ) ^ kOrd d = (1 / 2 : ℝ) ^ (d + d + 1 + 1) * (1 / 2 : ℝ) ^ (d + d + 1 + 1) := by
    rw [← pow_add]; unfold kOrd; ring_nf
  rw [e1, e2, mul_div_assoc, div_self (by positivity), mul_one, pow_succ (1 / 2 : ℝ) (d + d + 1), ← mul_assoc,
    ← mul_pow]
  norm_num

/-- The chaining constant of `level_mod_G` in dimension `2d + 1`. -/
def kConst (d : ℕ) : ℝ := 2 * (((d + d + 1 : ℕ) : ℝ) / (1 - thetaK)) + ((d + d + 1 : ℕ) : ℝ)

theorem kConst_nonneg (d : ℕ) : 0 ≤ kConst d := by
  have := thetaK_lt_one
  unfold kConst
  have : 0 < 1 - thetaK := by linarith
  positivity

/-- The good event of the chaining: all levels `j ≥ N` are good on the box `[-2, 2]^{2d+1}`. -/
def KGood (N : ℕ) (g : DistRd d) : Prop :=
  ∀ j ≥ N, QuantumZipper.KolmG.GoodG thetaK
    (fun q => SegPair.kProc (id : DistRd d → DistRd d) q g) 2 j

/-- `‖wOf x y‖ ≤ 1` on `B̄₁ × B̄₁`. -/
theorem norm_wOf_le {x y : Rd d} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖SegPair.wOf x y‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [SegPair.wOf, Fin.append_left]
    exact (PiLp.norm_apply_le x i).trans hx
  · simp only [SegPair.wOf, Fin.append_right]
    exact (PiLp.norm_apply_le y i).trans hy

theorem abs_wOf_sub_lt {x y x' y' : Rd d} {r : ℝ} (hx : ‖x - x'‖ < r) (hy : ‖y - y'‖ < r)
    (j : Fin (d + d)) : |SegPair.wOf x y j - SegPair.wOf x' y' j| < r := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [SegPair.wOf, Fin.append_left]
    have := PiLp.norm_apply_le (x - x') i
    rw [Real.norm_eq_abs] at this
    simp only [WithLp.ofLp_sub, Pi.sub_apply] at this
    exact lt_of_le_of_lt this hx
  · simp only [SegPair.wOf, Fin.append_right]
    have := PiLp.norm_apply_le (y - y') i
    rw [Real.norm_eq_abs] at this
    simp only [WithLp.ofLp_sub, Pi.sub_apply] at this
    exact lt_of_le_of_lt this hy

/-- `zLim = L - |x - y| ⟨g, φ_*⟩`. -/
theorem zLim_eq (g : DistRd d) (x y : Rd d) :
    SegPair.zLim g x y = segLenPairing g x y - dist x y * g (SegPair.refTest d) := by
  unfold SegPair.zLim segLenPairing; ring

theorem rndD_cons_zero (M : ℕ) (w : Fin (d + d) → ℝ) :
    QuantumZipper.KolmD.rndD M (Fin.cons 0 w : Fin (d + d + 1) → ℝ) 0 = 0 := by
  simp [QuantumZipper.KolmD.rndD, QuantumZipper.KolmD.lptD, QuantumZipper.KolmD.flr]

/-- Along the dyadic roundings of a point of the slice `ε = 0`, `kProc` converges to `zLim` when `L` is continuous. -/
theorem tendsto_kProc_rndD {g : DistRd d}
    (hc : Continuous fun p : Rd d × Rd d => segLenPairing g p.1 p.2) (x y : Rd d) :
    Tendsto (fun M => SegPair.kProc (id : DistRd d → DistRd d)
      (QuantumZipper.KolmD.rndD M (Fin.cons 0 (SegPair.wOf x y) : Fin (d + d + 1) → ℝ)) g) atTop
      (𝓝 (SegPair.zLim g x y)) := by
  set q : Fin (d + d + 1) → ℝ := Fin.cons 0 (SegPair.wOf x y) with hq
  have e : ∀ M, SegPair.kProc (id : DistRd d → DistRd d) (QuantumZipper.KolmD.rndD M q) g =
      SegPair.zLim g (SegPair.pX (QuantumZipper.KolmD.rndD M q)) (SegPair.pY (QuantumZipper.KolmD.rndD M q)) := by
    intro M
    have h0 : QuantumZipper.KolmD.rndD M q 0 ≤ 0 := le_of_eq (rndD_cons_zero M _)
    exact SegPair.kProc_of_nonpos (h := (id : DistRd d → DistRd d)) (q := QuantumZipper.KolmD.rndD M q) h0 g
  rw [show (fun M => SegPair.kProc (id : DistRd d → DistRd d) (QuantumZipper.KolmD.rndD M q) g) =
    fun M => SegPair.zLim g (SegPair.pX (QuantumZipper.KolmD.rndD M q))
      (SegPair.pY (QuantumZipper.KolmD.rndD M q)) from funext e]
  have hzc : Continuous fun p : Rd d × Rd d => SegPair.zLim g p.1 p.2 := by
    simp_rw [zLim_eq]
    exact hc.sub ((continuous_fst.dist continuous_snd).mul continuous_const)
  have hrq : Tendsto (fun M => QuantumZipper.KolmD.rndD M q) atTop (𝓝 q) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun M => QuantumZipper.KolmD.norm_rndD_sub_le M q) ?_
    simp_rw [one_div, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpX : Tendsto (fun M => SegPair.pX (QuantumZipper.KolmD.rndD M q)) atTop (𝓝 x) := by
    have hx : SegPair.pX q = x := by rw [hq, SegPair.pX_cons, SegPair.wX_wOf]
    rw [← hx, tendsto_iff_norm_sub_tendsto_zero]
    rw [tendsto_iff_norm_sub_tendsto_zero] at hrq
    have h0 : Tendsto (fun M => (d : ℝ) * ‖QuantumZipper.KolmD.rndD M q - q‖) atTop (𝓝 0) := by
      simpa using hrq.const_mul (d : ℝ)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun M => SegPair.norm_pX_sub_le _ _) h0
  have hpY : Tendsto (fun M => SegPair.pY (QuantumZipper.KolmD.rndD M q)) atTop (𝓝 y) := by
    have hy : SegPair.pY q = y := by rw [hq, SegPair.pY_cons, SegPair.wY_wOf]
    rw [← hy, tendsto_iff_norm_sub_tendsto_zero]
    rw [tendsto_iff_norm_sub_tendsto_zero] at hrq
    have h0 : Tendsto (fun M => (d : ℝ) * ‖QuantumZipper.KolmD.rndD M q - q‖) atTop (𝓝 0) := by
      simpa using hrq.const_mul (d : ℝ)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun M => SegPair.norm_pY_sub_le _ _) h0
  have hpair := hpX.prodMk_nhds hpY
  have hz := (hzc.tendsto (x, y)).comp hpair
  exact hz

/-- **The modulus of `L` on a good field.** -/
theorem segLenPairing_modulus_of_good {g : DistRd d} {N : ℕ} (hg : KGood N g)
    (hc : Continuous fun p : Rd d × Rd d => segLenPairing g p.1 p.2) {n : ℕ} (hn : N ≤ n)
    {x y x' y' : Rd d} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) (hy' : ‖y'‖ ≤ 1)
    (hxx : ‖x - x'‖ < (1 / 2 : ℝ) ^ n) (hyy : ‖y - y'‖ < (1 / 2 : ℝ) ^ n) :
    |segLenPairing g x y - segLenPairing g x' y'| ≤ (kConst d + 2 * |g (SegPair.refTest d)|) * thetaK ^ n := by
  set q : Fin (d + d + 1) → ℝ := Fin.cons 0 (SegPair.wOf x y) with hq
  set q' : Fin (d + d + 1) → ℝ := Fin.cons 0 (SegPair.wOf x' y') with hq'
  have hqB : q ∈ QuantumZipper.KolmD.boxD 2 :=
    SegPair.cons_mem_boxD (by norm_num) _ (by have := norm_wOf_le hx hy; push_cast; linarith)
  have hq'B : q' ∈ QuantumZipper.KolmD.boxD 2 :=
    SegPair.cons_mem_boxD (by norm_num) _ (by have := norm_wOf_le hx' hy'; push_cast; linarith)
  have hqq : ∀ i, |q i - q' i| < 1 / 2 ^ n := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hq, hq']
    · simp only [hq, hq', Fin.cons_succ]
      rw [one_div, ← inv_pow, ← one_div]
      exact abs_wOf_sub_lt hxx hyy j
  have hmod : ∀ M ≥ n, |SegPair.kProc (id : DistRd d → DistRd d) (QuantumZipper.KolmD.rndD M q) g -
      SegPair.kProc (id : DistRd d → DistRd d) (QuantumZipper.KolmD.rndD M q') g| ≤ kConst d * thetaK ^ n :=
    fun M hM => QuantumZipper.KolmG.level_mod_G (f := fun q => SegPair.kProc (id : DistRd d → DistRd d) q g)
      thetaK_pos thetaK_lt_one hqB hq'B hg hn hqq hM
  have hz : |SegPair.zLim g x y - SegPair.zLim g x' y'| ≤ kConst d * thetaK ^ n :=
    le_of_tendsto (((tendsto_kProc_rndD hc x y).sub (tendsto_kProc_rndD hc x' y')).abs)
      (eventually_atTop.2 ⟨n, hmod⟩)
  rw [zLim_eq, zLim_eq] at hz
  have hdd : |dist x y - dist x' y'| ≤ 2 * (1 / 2 : ℝ) ^ n := by
    have := dist_dist_dist_le x y x' y'
    rw [Real.dist_eq, dist_eq_norm x x', dist_eq_norm y y'] at this
    linarith
  have hθn := half_pow_le_thetaK_pow n
  have habs : |(dist x y - dist x' y') * g (SegPair.refTest d)| ≤ 2 * |g (SegPair.refTest d)| * thetaK ^ n := by
    rw [abs_mul]
    have h0 : 0 ≤ |g (SegPair.refTest d)| := abs_nonneg _
    nlinarith [abs_nonneg (dist x y - dist x' y')]
  calc |segLenPairing g x y - segLenPairing g x' y'|
      = |(segLenPairing g x y - dist x y * g (SegPair.refTest d) -
          (segLenPairing g x' y' - dist x' y' * g (SegPair.refTest d))) +
          (dist x y - dist x' y') * g (SegPair.refTest d)| := by ring_nf
    _ ≤ kConst d * thetaK ^ n + 2 * |g (SegPair.refTest d)| * thetaK ^ n := (abs_add_le _ _).trans (add_le_add hz habs)
    _ = (kConst d + 2 * |g (SegPair.refTest d)|) * thetaK ^ n := by ring

/-! ## Probability of the good events -/

/-- **The chaining good event has probability close to one** (Borel–Cantelli tail with ratio `1/2`). -/
theorem exists_KGood (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, normLGFLaw d {g | ¬ KGood N g} ≤ ENNReal.ofReal ε := by
  obtain ⟨hP, hh, -⟩ := normLGFLaw_spec_holds d hd
  have hW : IsWholeSpaceLGF (id : DistRd d → DistRd d) (normLGFLaw d) := hh.1
  obtain ⟨K, hK0, hK⟩ := SegPair.momentBound_kProc (P := normLGFLaw d) hd hW (kOrd d) (2 + 1)
  have hmom : QuantumZipper.KolmG.MomentBoundG (SegPair.kProc (id : DistRd d → DistRd d)) (normLGFLaw d)
      (2 * kOrd d) ((kOrd d : ℕ) : ℝ) K (2 + 1) := by
    intro q hq q' hq'
    rw [Real.rpow_natCast]
    exact hK q hq q' hq'
  set c₀ : ℝ := ((d + d + 1 : ℕ) : ℝ) * (2 * ((2 : ℕ) : ℝ) + 1) ^ (d + d + 1) * K with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hbad : ∀ j, normLGFLaw d (QuantumZipper.KolmG.badSetG (SegPair.kProc (id : DistRd d → DistRd d))
      thetaK 2 j) ≤ ENNReal.ofReal (c₀ * (1 / 2 : ℝ) ^ j) := by
    intro j
    have := QuantumZipper.KolmN.measure_badSetG_le_N (Z := SegPair.kProc (id : DistRd d → DistRd d))
      (P := normLGFLaw d) thetaK_pos (SegPair.aemeasurable_kProc hd hW) (p := 2 * kOrd d)
      (a := ((kOrd d : ℕ) : ℝ)) (by positivity) hK0 hmom j
    rwa [ratio_eq] at this
  set f : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (c₀ * (1 / 2 : ℝ) ^ j) with hf
  have hsum : ∑' j, f j ≠ ∞ := by
    have hs : Summable fun j : ℕ => c₀ * (1 / 2 : ℝ) ^ j :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c₀
    rw [hf, ← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  obtain ⟨N, hN⟩ := ((ENNReal.tendsto_sum_nat_add f hsum).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨N, ?_⟩
  have hsub : {g | ¬ KGood N g} ⊆ ⋃ k : ℕ, QuantumZipper.KolmG.badSetG
      (SegPair.kProc (id : DistRd d → DistRd d)) thetaK 2 (k + N) := by
    intro g hg
    simp only [KGood, Set.mem_ofPred_eq, not_forall] at hg
    obtain ⟨j, hj, hgj⟩ := hg
    refine Set.mem_iUnion.2 ⟨j - N, ?_⟩
    rw [Nat.sub_add_cancel hj]
    exact hgj
  calc normLGFLaw d {g | ¬ KGood N g}
      ≤ ∑' k : ℕ, normLGFLaw d (QuantumZipper.KolmG.badSetG
          (SegPair.kProc (id : DistRd d → DistRd d)) thetaK 2 (k + N)) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' k, f (k + N) := ENNReal.tsum_le_tsum fun k => hbad (k + N)
    _ ≤ ENNReal.ofReal ε := hN.le

/-- `|⟨g, φ_*⟩|` is bounded by a deterministic `Λ` with probability close to one. -/
theorem exists_refTest_bound (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ normLGFLaw d {g | Λ < |g (SegPair.refTest d)|} ≤ ENNReal.ofReal ε := by
  obtain ⟨hP, -, -⟩ := normLGFLaw_spec_holds d hd
  have hX : Measurable fun g : DistRd d => |g (SegPair.refTest d)| := (measurable_distOn_apply _).abs
  set s : ℕ → Set (DistRd d) := fun n => {g | (n : ℝ) < |g (SegPair.refTest d)|} with hs
  have hsm : ∀ n, MeasurableSet (s n) := fun n => measurableSet_lt measurable_const hX
  have hanti : Antitone s := by
    intro m n hmn g hg
    simp only [hs, Set.mem_ofPred_eq] at hg ⊢
    exact lt_of_le_of_lt (by exact_mod_cast hmn) hg
  have hI : (⋂ n, s n) = ∅ := by
    ext g
    simp only [hs, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_ge |g (SegPair.refTest d)|
    exact ⟨n, hn⟩
  have ht := tendsto_measure_iInter_atTop (μ := normLGFLaw d) (fun n => (hsm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hI, measure_empty] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  exact ⟨n, Nat.cast_nonneg n, hn.le⟩

/-! ## The sup error on a countable dense set (measurability for Markov's inequality) -/

theorem exists_countable_dense_ball (d : ℕ) :
    ∃ Q : Set (Rd d), Q.Countable ∧ Q ⊆ closedBall (0 : Rd d) 1 ∧ closedBall (0 : Rd d) 1 ⊆ closure Q :=
  TopologicalSpace.exists_countable_dense_subset _

/-- A continuous `F` bounded by `c` on `Q × Q` is bounded by `c` on `B̄₁ × B̄₁` when `B̄₁ ⊆ closure Q`. -/
theorem abs_le_of_dense {Q : Set (Rd d)} (hQ : closedBall (0 : Rd d) 1 ⊆ closure Q)
    {F : Rd d × Rd d → ℝ} (hF : Continuous F) {c : ℝ} (hc : ∀ x ∈ Q, ∀ y ∈ Q, |F (x, y)| ≤ c) :
    ∀ x ∈ closedBall (0 : Rd d) 1, ∀ y ∈ closedBall (0 : Rd d) 1, |F (x, y)| ≤ c := by
  have hcl : IsClosed {p : Rd d × Rd d | |F p| ≤ c} := isClosed_le (continuous_abs.comp hF) continuous_const
  have hsub : Q ×ˢ Q ⊆ {p : Rd d × Rd d | |F p| ≤ c} := fun p hp => hc p.1 hp.1 p.2 hp.2
  have h2 := hcl.closure_subset_iff.2 hsub
  rw [closure_prod_eq] at h2
  intro x hx y hy
  exact h2 ⟨hQ hx, hQ hy⟩

theorem measurable_segLenPairing (x y : Rd d) : Measurable fun g : DistRd d => segLenPairing g x y := by
  unfold segLenPairing
  exact measurable_const.mul (FaceMedian.measurable_segPairing x y)

/-- The countable sup error is measurable. -/
theorem measurable_supQ {Q : Set (Rd d)} (hQ : Q.Countable) {D : DistRd d → ContMetric d} (hD : Measurable D)
    (α ξ : ℝ) :
    Measurable fun g : DistRd d => ⨆ x ∈ Q, ⨆ y ∈ Q,
      ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ α - ξ * segLenPairing g x y| := by
  refine Measurable.biSup _ hQ fun x _ => Measurable.biSup _ hQ fun y _ => ?_
  refine ENNReal.measurable_ofReal.comp (((?_ : Measurable fun g => (rho D g).1 (x, y)).sub
    measurable_const).sub (measurable_const.mul (measurable_segLenPairing x y))).abs
  exact p2_measurable_contMetric_apply (measurable_rho hD) (x, y)


/-- Arithmetic for `θ^n`: from `x < 4r`, `r² = 2δ`, `0 ≤ δ ≤ 3C√ξ` follows `x⁴ ≤ 9216 C² ξ`. -/
theorem pow_four_le_of {x r δ C ξ : ℝ} (hx0 : 0 ≤ x) (hx : x < 4 * r) (hr2 : r ^ 2 = 2 * δ) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 3 * C * Real.sqrt ξ) (hξ : 0 ≤ ξ) : x ^ 4 ≤ 9216 * C ^ 2 * ξ := by
  have h4 : x ^ 4 ≤ (4 * r) ^ 4 := pow_le_pow_left₀ hx0 hx.le 4
  have hδsq : δ ^ 2 ≤ (3 * C * Real.sqrt ξ) ^ 2 := pow_le_pow_left₀ hδ0 hδ 2
  rw [mul_pow, Real.sq_sqrt hξ] at hδsq
  have e : (4 * r) ^ 4 = 256 * (r ^ 2) ^ 2 := by ring
  rw [e, hr2] at h4
  nlinarith

/-- `θ^n ≤ (9216 C²)^{1/16} ξ^{1/16}` from `(1/2)^{n+1} < 2r`, `r = √(2δ)`, `δ ≤ 3C√ξ`. -/
theorem thetaK_pow_le {n : ℕ} {δ C ξ : ℝ} (hn : (1 / 2 : ℝ) ^ (n + 1) < 2 * Real.sqrt (2 * δ)) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 3 * C * Real.sqrt ξ) (hξ : 0 ≤ ξ) :
    thetaK ^ n ≤ (9216 * C ^ 2) ^ (1 / 16 : ℝ) * ξ ^ (1 / 16 : ℝ) := by
  have hθn : 0 ≤ thetaK ^ n := pow_nonneg thetaK_pos.le n
  have e : (thetaK ^ n) ^ 16 = ((1 / 2 : ℝ) ^ n) ^ 4 := by
    rw [← pow_mul, ← pow_mul, show n * 16 = 4 * (n * 4) by ring, pow_mul, thetaK_pow_four]
  have hlt : (1 / 2 : ℝ) ^ n < 4 * Real.sqrt (2 * δ) := by rw [pow_succ] at hn; linarith
  have h16 : (thetaK ^ n) ^ 16 ≤ 9216 * C ^ 2 * ξ := by
    rw [e]
    exact pow_four_le_of (by positivity) hlt (Real.sq_sqrt (by positivity)) hδ0 hδ hξ
  have e1 : thetaK ^ n = ((thetaK ^ n) ^ 16) ^ ((16 : ℕ)⁻¹ : ℝ) :=
    (Real.pow_rpow_inv_natCast hθn (by norm_num)).symm
  have e2 : ((16 : ℕ)⁻¹ : ℝ) = 1 / 16 := by norm_num
  rw [e1, e2, ← Real.mul_rpow (by positivity) hξ]
  exact Real.rpow_le_rpow (by positivity) h16 (by norm_num)

/-- **The doubling bounds on one good field.** All the deterministic work after the good events are fixed. -/
theorem bounds_at_good_field (hd : 2 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) {C₂ α lam δ Λ : ℝ} {N : ℕ}
    (hα : 0 ≤ α) {ρ : ContMetric d} {g : DistRd d}
    (hS : ∀ x ∈ closedBall (0 : Rd d) 1, ∀ y ∈ closedBall (0 : Rd d) 1,
      |ρ.1 (x, y) - ‖x - y‖ ^ α - ξ * segLenPairing g x y| ≤ lam)
    (hgc : Continuous fun p : Rd d × Rd d => segLenPairing g p.1 p.2)
    (hgadd : segLenPairing g 0 (mid d) + segLenPairing g (mid d) (e₁ d) = segLenPairing g 0 (e₁ d))
    (hgK : KGood N g) (hgΛ : |g (SegPair.refTest d)| ≤ Λ)
    {η : C(unitInterval, Rd d)} (hη : IsConstSpeedGeod ρ 0 (e₁ d) η)
    (hgΔ : supDistLU d 3 ρ.1 (euclidDistC d) ≤ ENNReal.ofReal δ) (hδ0 : 0 < δ)
    (hδle : δ ≤ 3 * C₂ * Real.sqrt ξ) (hδ1 : δ ≤ 1 / 100)
    (h2r : 2 * Real.sqrt (6 * C₂ * Real.sqrt ξ) < (1 / 2 : ℝ) ^ (N + 1)) :
    1 - 3 * lam ≤ 2 * (1 / 2 : ℝ) ^ α ∧
      2 * (1 / 2 : ℝ) ^ α ≤ 1 + 3 * lam + 2 * ξ *
        ((kConst d + 2 * Λ) * ((9216 * C₂ ^ 2) ^ (1 / 16 : ℝ) * ξ ^ (1 / 16 : ℝ))) := by
  have hd1 : 1 ≤ d := by omega
  have hA := G.GoodEvent.approxGeodRd_of_supDistLU hη hδ0.le hδ1 hgΔ
  obtain ⟨z, hz, hsplit, hzm⟩ := exists_crossing_half hd1 hη hA
  set r : ℝ := Real.sqrt (2 * δ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hrle : r ≤ Real.sqrt (6 * C₂ * Real.sqrt ξ) := Real.sqrt_le_sqrt (by linarith)
  have h2r' : 2 * r < (1 / 2 : ℝ) ^ (N + 1) := by linarith
  have h2r1 : 2 * r ≤ 1 := h2r'.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (by positivity : 0 < 2 * r) h2r1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hNn : N ≤ n := by
    by_contra hcon
    have : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hzm' : ‖z - mid d‖ < (1 / 2 : ℝ) ^ n := by linarith
  have hpos : ‖(0 : Rd d) - 0‖ < (1 / 2 : ℝ) ^ n := by rw [sub_zero, norm_zero]; positivity
  have hpos' : ‖e₁ d - e₁ d‖ < (1 / 2 : ℝ) ^ n := by rw [sub_self, norm_zero]; positivity
  have hzB : ‖z‖ ≤ 1 := by rw [hz]; norm_num
  have hmB : ‖mid d‖ ≤ 1 := by rw [norm_mid hd1]; norm_num
  have heB : ‖e₁ d‖ ≤ 1 := (G.norm_e₁_eq hd1).le
  have h0B : ‖(0 : Rd d)‖ ≤ 1 := by rw [norm_zero]; norm_num
  have hθle := thetaK_pow_le hn1 hδ0.le hδle hξ0.le
  have hθn : 0 ≤ thetaK ^ n := pow_nonneg thetaK_pos.le n
  have hcoef : 0 ≤ kConst d + 2 * Λ := by
    have := kConst_nonneg d; have := abs_nonneg (g (SegPair.refTest d)); linarith
  have hT : (kConst d + 2 * |g (SegPair.refTest d)|) * thetaK ^ n ≤
      (kConst d + 2 * Λ) * ((9216 * C₂ ^ 2) ^ (1 / 16 : ℝ) * ξ ^ (1 / 16 : ℝ)) :=
    mul_le_mul (by linarith) hθle hθn hcoef
  have hT1 := (segLenPairing_modulus_of_good hgK hgc hNn h0B hzB h0B hmB hpos hzm').trans hT
  have hT2 := (segLenPairing_modulus_of_good hgK hgc hNn hzB heB hmB heB hzm' hpos').trans hT
  exact doubling_bounds hd1 ρ.2.toIsMetricFn hα hξ0.le hS hgadd hz hsplit hT1 hT2

/-- The final arithmetic: from the doubling bounds, `|α - 1| ≤ 3 K₀ ξ^{1+1/16}`. -/
theorem final_arith {ξ C₁' Λ' K₁ lam α : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hC₁' : 0 < C₁') (hΛ' : 0 ≤ Λ')
    (hK₁ : 0 ≤ K₁) (hlam : lam = 8 * C₁' * ξ ^ (1 + 1 / 16 : ℝ))
    (hlo : 1 - 3 * lam ≤ 2 * (1 / 2 : ℝ) ^ α)
    (hhi : 2 * (1 / 2 : ℝ) ^ α ≤ 1 + 3 * lam + 2 * ξ * (Λ' * (K₁ * ξ ^ (1 / 16 : ℝ))))
    (hsmall : (24 * C₁' + 2 * Λ' * K₁) * ξ < 1 / 2) :
    |α - 1| ≤ 3 * (24 * C₁' + 2 * Λ' * K₁) * ξ ^ (1 + 1 / 16 : ℝ) := by
  set K₀ : ℝ := 24 * C₁' + 2 * Λ' * K₁ with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hξa : 0 < ξ ^ (1 + 1 / 16 : ℝ) := Real.rpow_pos_of_pos hξ0 _
  have e : ξ * (Λ' * (K₁ * ξ ^ (1 / 16 : ℝ))) = Λ' * K₁ * ξ ^ (1 + 1 / 16 : ℝ) := by
    rw [Real.rpow_add hξ0, Real.rpow_one]; ring
  set ε' : ℝ := 3 * lam + 2 * ξ * (Λ' * (K₁ * ξ ^ (1 / 16 : ℝ))) with hε'
  have hε'eq : ε' = K₀ * ξ ^ (1 + 1 / 16 : ℝ) := by
    rw [hε', mul_assoc 2 ξ, e, hlam, hK₀]; ring
  have hξaξ : ξ ^ (1 + 1 / 16 : ℝ) ≤ ξ := by
    calc ξ ^ (1 + 1 / 16 : ℝ) ≤ ξ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 (by norm_num)
      _ = ξ := Real.rpow_one ξ
  have hε'half : ε' ≤ 1 / 2 := by
    rw [hε'eq]; nlinarith [mul_le_mul_of_nonneg_left hξaξ hK₀0]
  have hT0 : 0 ≤ 2 * ξ * (Λ' * (K₁ * ξ ^ (1 / 16 : ℝ))) := by positivity
  have key := abs_sub_one_le_of_two_mul_half_rpow (α := α) hε'half (by linarith) (by linarith)
  rw [hε'eq] at key
  linarith

end Exponent

open Exponent

/-! ## The PF-510 input (planned statement, PLAN-F §3) -/

/-- **PF-510** `firstOrder_sup_Lp` (PLAN-F §3, Layer E, packet PF-510, file `F/Spatial/FirstOrderSup.lean`, still
running), verbatim after the binder `(hd : 2 ≤ d)`, with PF-510's `firstOrderErr ξ (rho D g).1 g R` written out (it is
`⨆ x ∈ B̄_R, ⨆ y ∈ B̄_R, ofReal |F (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y|` with
`F = (rho D g).1`). Once PF-510 lands, `F.firstOrder_sup_Lp hd` closes it by `exact` (delta-unfolding). -/
def FirstOrderSupStmt (d : ℕ) : Prop :=
  ∀ R p : ℝ, 1 ≤ R → 1 ≤ p → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∫⁻ g, (⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R),
        ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y|) ^ p
          ∂(normLGFLaw d) ≤ ENNReal.ofReal (C * ξ ^ ((1 + 1 / 16) * p))

/-! ## The exponent estimate -/

/-- **The exponent estimate at rate `ξ^{1 + 1/16}`** (PLAN-F D-4, finding PF-F1): from PF-510 at `R = 1`, `p = 1`,
G Lemma 4.2 (PG-L42, landed), the landed pairing chain and G's collinear splitting. -/
theorem phiXi_sub_one_rate_sixteenth (hd : 2 ≤ d) (h510 : FirstOrderSupStmt d) :
    ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ 0 ≤ C ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
      |ξ * distExp d ξ - 1| ≤ C * ξ ^ (1 + 1 / 16 : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hP, hh, -⟩ := normLGFLaw_spec_holds d hd
  obtain ⟨ξ₁, C₁, hξ₁, h1⟩ := h510 1 1 le_rfl le_rfl
  obtain ⟨ξ₂, C₂, hξ₂, hC₂, h2⟩ := G.euclid_good_event hd 1 one_pos
  obtain ⟨N, hN⟩ := exists_KGood hd (ε := 1 / 8) (by norm_num)
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_refTest_bound hd (ε := 1 / 8) (by norm_num)
  obtain ⟨Q, hQc, hQB, hBQ⟩ := exists_countable_dense_ball d
  set C₁' : ℝ := max C₁ 1 with hC₁'def
  have hC₁' : 0 < C₁' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set Λ' : ℝ := kConst d + 2 * Λ with hΛ'def
  have hΛ' : 0 ≤ Λ' := by have := kConst_nonneg d; positivity
  set A : ℝ := 9216 * C₂ ^ 2 with hA
  set K₁ : ℝ := A ^ (1 / 16 : ℝ) with hK₁def
  have hK₁ : 0 ≤ K₁ := by positivity
  set K₀ : ℝ := 24 * C₁' + 2 * Λ' * K₁ with hK₀def
  have hK₀ : 0 ≤ K₀ := by positivity
  have hxc := xiCrit_pos hd
  -- smallness of `ξ`
  have hev : ∀ᶠ ξ in 𝓝 (0 : ℝ), 3 * C₂ * Real.sqrt ξ < 1 / 100 ∧
      2 * Real.sqrt (6 * C₂ * Real.sqrt ξ) < (1 / 2 : ℝ) ^ (N + 1) ∧ K₀ * ξ < 1 / 2 ∧ C₂ * ξ < 1 / 8 := by
    refine (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)).and
      ((ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)).and
      ((ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)).and
      (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp))))
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (min ξ₁ ξ₂) (min (ε₀ / 2) (min 1 (xiCrit d / 2))), 3 * K₀, by positivity, by positivity, ?_⟩
  intro ξ hξ
  obtain ⟨hξ0, hξ3⟩ := hξ
  have hξξ₁ : ξ ≤ ξ₁ := hξ3.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hξξ₂ : ξ ≤ ξ₂ := hξ3.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξε : ξ ≤ ε₀ / 2 := hξ3.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξ1 : ξ ≤ 1 := hξ3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hξc : ξ ≤ xiCrit d / 2 :=
    hξ3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hball (show dist ξ 0 < ε₀ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ0]; linarith)
  have hsub : ξ ∈ subcritSet d := by rw [subcritSet_eq_Ioo hd]; exact ⟨hξ0, by linarith⟩
  obtain ⟨D, hD⟩ := R2.Inputs.strongAt_window hd (ξ₀ := xiCrit d / 2) (by linarith) ξ ⟨hξ0, hξc⟩
  set α : ℝ := ξ * distExp d ξ with hαdef
  have hα : 0 < α := mul_pos hξ0 (lt_of_le_of_lt (Real.sqrt_nonneg _) hsub.2)
  set a : ℝ := 1 + 1 / 16 with hadef
  set lam : ℝ := 8 * C₁' * ξ ^ a with hlam
  have hξa : 0 < ξ ^ a := Real.rpow_pos_of_pos hξ0 a
  have hlam0 : 0 < lam := by positivity
  -- Markov for the countable sup error
  set SQ : DistRd d → ℝ≥0∞ := fun g => ⨆ x ∈ Q, ⨆ y ∈ Q,
    ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ α - ξ * segLenPairing g x y| with hSQ
  have hI := h1 ξ ⟨hξ0, hξξ₁⟩ D hD
  simp only [ENNReal.rpow_one, mul_one] at hI
  have hSQle : ∀ g, SQ g ≤ ⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) 1) (y : Rd d)
      (_ : y ∈ closedBall (0 : Rd d) 1),
      ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ α - ξ * segLenPairing g x y| := fun g =>
    iSup₂_le fun x hx => iSup₂_le fun y hy =>
      le_iSup₂_of_le (f := fun x (_ : x ∈ closedBall (0 : Rd d) 1) => ⨆ (y : Rd d)
        (_ : y ∈ closedBall (0 : Rd d) 1),
        ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ α - ξ * segLenPairing g x y|) x (hQB hx)
        (le_iSup₂_of_le (f := fun y (_ : y ∈ closedBall (0 : Rd d) 1) =>
          ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ α - ξ * segLenPairing g x y|) y (hQB hy) le_rfl)
  have hSQint : ∫⁻ g, SQ g ∂(normLGFLaw d) ≤ ENNReal.ofReal (C₁' * ξ ^ a) :=
    (lintegral_mono hSQle).trans (hI.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hξa.le)))
  have hB1 : normLGFLaw d {g | ENNReal.ofReal lam ≤ SQ g} ≤ ENNReal.ofReal (1 / 8) := by
    refine (meas_ge_le_lintegral_div (measurable_supQ hQc hD.measurable α ξ).aemeasurable
      (ENNReal.ofReal_pos.2 hlam0).ne' ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right hSQint _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_div_of_pos hlam0, hlam]
    congr 1
    field_simp
  -- the Euclidean good event (G Lemma 4.2)
  set δ : ℝ := C₂ * ξ * Real.log (Real.exp 1 / ξ) with hδdef
  have hB2 : normLGFLaw d {g | ENNReal.ofReal δ < supDistLU d 3 (rho D g).1 (euclidDistC d)} ≤
      ENNReal.ofReal (1 / 8) := by
    refine (h2 ξ ⟨hξ0, hξξ₂⟩ D hD).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.rpow_one]; linarith
  -- the almost-sure facts
  have hae : ∀ᵐ g ∂(normLGFLaw d), Continuous (fun p : Rd d × Rd d => segLenPairing g p.1 p.2) ∧
      segLenPairing g 0 (mid d) + segLenPairing g (mid d) (e₁ d) = segLenPairing g 0 (e₁ d) ∧
      ∃ η : C(unitInterval, Rd d), IsConstSpeedGeod (rho D g) 0 (e₁ d) η := by
    filter_upwards [(F.segPairing_spec d hd (normLGFLaw d) id hh).1,
      G.Triangle.ae_segPairing_split (P := normLGFLaw d) (h := id) hd hh,
      G.ae_exists_constSpeedGeod_rho hd hsub hD] with g hc hs hgeo
    refine ⟨hc.1, ?_, hgeo⟩
    have h := hs 0 (e₁ d) (p2_zero_ne_e₁ hd1) (1 / 2) (by norm_num) (by norm_num)
    simp only [id, zero_add, sub_zero] at h
    have d1 : dist (0 : Rd d) (mid d) = 1 / 2 := by rw [dist_eq_norm, zero_sub, norm_neg, norm_mid hd1]
    have d2 : dist (mid d) (e₁ d) = 1 / 2 := by rw [dist_eq_norm, norm_mid_sub_e₁ hd1]
    have d3 : dist (0 : Rd d) (e₁ d) = 1 := by rw [dist_eq_norm, zero_sub, norm_neg, G.norm_e₁_eq hd1]
    unfold segLenPairing
    rw [d1, d2, d3, h]
    ring
  have hB5 := ae_iff.1 hae
  -- a field in the intersection of the good events
  obtain ⟨g, hg⟩ : ∃ g : DistRd d, g ∉ {g | ENNReal.ofReal lam ≤ SQ g} ∪
      {g | ENNReal.ofReal δ < supDistLU d 3 (rho D g).1 (euclidDistC d)} ∪ {g | ¬ KGood N g} ∪
      {g | Λ < |g (SegPair.refTest d)|} ∪ {g | ¬ (Continuous (fun p : Rd d × Rd d => segLenPairing g p.1 p.2) ∧
      segLenPairing g 0 (mid d) + segLenPairing g (mid d) (e₁ d) = segLenPairing g 0 (e₁ d) ∧
      ∃ η : C(unitInterval, Rd d), IsConstSpeedGeod (rho D g) 0 (e₁ d) η)} := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have hU := measure_mono (μ := normLGFLaw d) (fun g (_ : g ∈ (univ : Set (DistRd d))) => hcon g)
    rw [measure_univ] at hU
    have hsum := hU.trans ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add hB1 hB2)) hN)) hΛ)) (le_of_eq hB5)))
    rw [add_zero, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hsum
    exact absurd hsum (not_le.2 (ENNReal.ofReal_lt_one.2 (by norm_num)))
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_lt, not_not] at hg
  obtain ⟨⟨⟨⟨hgS, hgΔ⟩, hgK⟩, hgΛ⟩, hgc, hgadd, η, hη⟩ := hg
  -- the spatial first-order bound on `B̄₁ × B̄₁`
  have hFc : Continuous fun p : Rd d × Rd d =>
      (rho D g).1 p - ‖p.1 - p.2‖ ^ α - ξ * segLenPairing g p.1 p.2 :=
    ((rho D g).1.continuous.sub ((Real.continuous_rpow_const hα.le).comp
      (continuous_fst.sub continuous_snd).norm)).sub (continuous_const.mul hgc)
  have hQb : ∀ x ∈ Q, ∀ y ∈ Q,
      |(fun p : Rd d × Rd d => (rho D g).1 p - ‖p.1 - p.2‖ ^ α - ξ * segLenPairing g p.1 p.2) (x, y)| ≤ lam := by
    intro x hx y hy
    have h0 : ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ α - ξ * segLenPairing g x y| ≤ SQ g :=
      le_iSup₂_of_le (f := fun x (_ : x ∈ Q) => ⨆ y ∈ Q,
        ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ α - ξ * segLenPairing g x y|) x hx
        (le_iSup₂_of_le (f := fun y (_ : y ∈ Q) =>
          ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ α - ξ * segLenPairing g x y|) y hy le_rfl)
    exact (ENNReal.ofReal_le_ofReal_iff hlam0.le).1 (h0.trans hgS.le)
  have hS := abs_le_of_dense hBQ hFc hQb
  have hlog1 := G.GoodEvent.one_le_logE hξ0 hξ1
  have hδ0 : 0 < δ := by rw [hδdef]; have := mul_pos hC₂ hξ0; nlinarith
  have hδle : δ ≤ 3 * C₂ * Real.sqrt ξ := by
    have := G.GoodEvent.mul_logE_le hξ0 hξ1
    rw [hδdef, mul_assoc, mul_assoc]
    nlinarith
  obtain ⟨hlo, hhi⟩ := bounds_at_good_field hd hξ0 hα.le hS hgc hgadd hgK hgΛ hη hgΔ hδ0 hδle
    (by linarith) hs2
  exact final_arith hξ0 hξ1 hC₁' hΛ' hK₁ hlam hlo hhi hs3

/-- **PF-ALPHA, the planned statement** (PLAN-F §3, Layer E): `|ξ Q(ξ) - 1| ≤ C ξ^{1 + 1/512}` for small `ξ`, from
PF-510's planned statement `FirstOrderSupStmt d` (named hypothesis). -/
theorem phiXi_sub_one_rate (hd : 2 ≤ d) (h510 : FirstOrderSupStmt d) :
    ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
      |ξ * distExp d ξ - 1| ≤ C * ξ ^ (1 + 1 / 512 : ℝ) := by
  obtain ⟨ξ₃, C, hξ₃, hC, h⟩ := phiXi_sub_one_rate_sixteenth hd h510
  refine ⟨min ξ₃ 1, C, lt_min hξ₃ one_pos, fun ξ hξ => ?_⟩
  have hξ0 := hξ.1
  have hξ1 : ξ ≤ 1 := hξ.2.trans (min_le_right _ _)
  refine (h ξ ⟨hξ0, hξ.2.trans (min_le_left _ _)⟩).trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 (by norm_num)

end SmallParameterAllDim.F

#print axioms SmallParameterAllDim.F.phiXi_sub_one_rate
#print axioms SmallParameterAllDim.F.phiXi_sub_one_rate_sixteenth
#print axioms SmallParameterAllDim.F.Exponent.bounds_at_good_field
#print axioms SmallParameterAllDim.F.Exponent.segLenPairing_modulus_of_good
#print axioms SmallParameterAllDim.F.Exponent.exists_KGood
