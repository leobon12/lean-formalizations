import ConformalDimension.Chaos.Deficit
import LBMHigherDim.GMC.Moments.FieldFacts

/-!
# Grid deficit for sphere averages (blueprint C §C.6.1.3; replaces (6.3) for Proposition 6.2)

For a normalized LGF `h̄` (any probability space, `d ≥ 2`), `Q` and `c < Q − √(2d)`, and finite sets `G_n ⊆ B̄(0,R)`
with `#G_n ≤ A e^{dn}` (for instance the grid `gridN d R n` of mesh `e^{-n}/√d` in `[-R,R]^d`): almost surely, for
all large `n` and all `z ∈ G_n`, `V_n(z) = Qn − h̄_{e^{-n}}(z) ≥ cn` (`ae_sphereAvg_grid_deficit`). No
Ding–Roy–Zeitouni bound is needed: `Var h̄_{e^{-n}}(z) ≤ n + C_R` (`variance_sphereAvg_le`, LBM's covariance formula),
the Gaussian tail `e^{−(Q−c)²n²/(2(n+C_R))} ≤ C e^{−(Q−c)²n/2}` beats `e^{dn}` because `(Q − c)² > 2d`, and
Borel–Cantelli.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open HigherDimLFPP (Rd)
open HigherDimLQGMetric (DistRd IsNormalizedLGF sphereAvg)

namespace ConformalDimension.Chaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- The constant of the variance bound: `C_R = 2^d + 2(2^d + log(R + 2)) + |c_d|`. -/
def sphVarConst (d : ℕ) (R : ℝ) : ℝ :=
  2 ^ d + 2 * (2 ^ d + Real.log (R + 2)) + |HigherDimLQGMetric.sphEnergy d|

theorem sphVarConst_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ sphVarConst d R := by
  have : 0 ≤ Real.log (R + 2) := Real.log_nonneg (by linarith)
  unfold sphVarConst; positivity

/-- **Variance of sphere averages**: `Var h̄_ε(z) ≤ log(1/ε) + C_R` for `0 < ε ≤ 1`, `‖z‖ ≤ R`. -/
theorem variance_sphereAvg_le (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) {ε R : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {z : Rd d} (hz : ‖z‖ ≤ R) :
    Var[fun ω => sphereAvg (h ω) ε z; P] ≤ -Real.log ε + sphVarConst d R := by
  have hm : AEMeasurable (fun ω => sphereAvg (h ω) ε z) P :=
    ((hh.isGaussianProcess_sphereAvg hd hε).hasGaussianLaw_eval z).aemeasurable
  rw [← covariance_self hm, hh.covariance_sphereAvg_eq hd hε z z, sub_self, smul_zero]
  have hA := LBMHigherDim.sphPotAvg_le hd (0 : Rd d)
  have hB := LBMHigherDim.abs_sphPotOff_le hd hε.le hε1 hz
  have hE := le_abs_self (HigherDimLQGMetric.sphEnergy d)
  rw [abs_le] at hB
  unfold sphVarConst
  linarith [hB.1]

/-- Sphere averages of a normalized LGF are centred Gaussian: `h̄_ε(z) ~ N(0, Var)`. -/
theorem hasLaw_sphereAvg (hd : 2 ≤ d) [IsProbabilityMeasure P] (hh : IsNormalizedLGF h P) {ε : ℝ} (hε : 0 < ε)
    (z : Rd d) :
    HasLaw (fun ω => sphereAvg (h ω) ε z) (gaussianReal 0 (Var[fun ω => sphereAvg (h ω) ε z; P]).toNNReal) P := by
  have hG := (hh.isGaussianProcess_sphereAvg hd hε).hasGaussianLaw_eval z
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hh.integral_sphereAvg hd hε z]

/-- **Grid deficit for sphere averages** (blueprint C.6.1.3): for finite sets `G_n ⊆ B̄(0, R)` with
`#G_n ≤ A e^{dn}` and `c < Q − √(2d)`, a.s. for all large `n`: `cn ≤ Qn − h̄_{e^{-n}}(z)` for every `z ∈ G_n`. -/
theorem ae_sphereAvg_grid_deficit (hd : 2 ≤ d) [IsProbabilityMeasure P] (hh : IsNormalizedLGF h P) {Q c R A : ℝ}
    (hcQ : c < Q - √(2 * d)) (hR : 0 ≤ R) (G : ℕ → Finset (Rd d)) (hGR : ∀ n, ∀ z ∈ G n, ‖z‖ ≤ R)
    (hGc : ∀ n, ((G n).card : ℝ) ≤ A * Real.exp (d * n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ z ∈ G n, c * n ≤ Q * n - sphereAvg (h ω) (Real.exp (-n)) z := by
  set a : ℝ := Q - c with ha
  have hs0 : 0 ≤ √(2 * (d : ℝ)) := Real.sqrt_nonneg _
  have ha0 : 0 < a := by rw [ha]; linarith
  have had : (d : ℝ) < a ^ 2 / 2 := by
    have h2d : √(2 * (d : ℝ)) ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
    have : √(2 * (d : ℝ)) < a := by rw [ha]; linarith
    nlinarith
  set C : ℝ := sphVarConst d R with hC
  have hC0 : 0 ≤ C := sphVarConst_nonneg hR
  have hA0 : 0 ≤ A := by
    have h1 := hGc 0
    have h2 : (0 : ℝ) ≤ ((G 0).card : ℝ) := Nat.cast_nonneg _
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h1
    linarith
  set B : ℕ → Set Ω := fun n => {ω | ∃ z ∈ G n, a * n < sphereAvg (h ω) (Real.exp (-n)) z} with hB
  set f : ℕ → ℝ := fun n => A * (2 * Real.exp (a ^ 2 * C / 2)) * Real.exp (d * n - a ^ 2 / 2 * n) with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have hfs : Summable f := (summable_exp_mul_sub_mul had).mul_left _
  have hbound : ∀ n : ℕ, 1 ≤ n → P (B n) ≤ ENNReal.ofReal (f n) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hpt : ∀ z ∈ G n, P {ω | a * n ≤ |sphereAvg (h ω) (Real.exp (-n)) z|} ≤
        ENNReal.ofReal (2 * Real.exp (a ^ 2 * C / 2) * Real.exp (-(a ^ 2 / 2 * n))) := by
      intro z hz
      have hε1 : Real.exp (-n) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have hvar := variance_sphereAvg_le hd hh (Real.exp_pos _) hε1 (hGR n z hz)
      rw [Real.log_exp, neg_neg] at hvar
      have hlaw := hasLaw_sphereAvg hd hh (Real.exp_pos (-(n : ℝ))) z
      have hV : (0 : ℝ) < n + C := by linarith
      have htail := LQGMetric.DZZ.tail_abs_le_of_hasLaw_le hlaw hV
        ((Real.coe_toNNReal _ (variance_nonneg _ _)).trans_le hvar) (by positivity : 0 ≤ a * n)
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal (htail.trans ?_)
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
      -- `(an)²/(2(n + C)) ≥ (a²/2)(n − C)`
      rw [neg_div, neg_le, le_div_iff₀ (by positivity)]
      have : (a ^ 2 / 2 * n - a ^ 2 * C / 2) * (2 * (n + C)) = a ^ 2 * (n ^ 2 - C ^ 2) := by ring
      nlinarith [sq_nonneg (a * C)]
    have hsub : B n ⊆ ⋃ z ∈ G n, {ω | a * n ≤ |sphereAvg (h ω) (Real.exp (-n)) z|} := by
      rintro ω ⟨z, hz, hlt⟩
      exact mem_biUnion hz (hlt.le.trans (le_abs_self _))
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum hpt).trans ?_))
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Real.exp (d * n - a ^ 2 / 2 * n) = Real.exp (d * n) * Real.exp (-(a ^ 2 / 2 * n)) := by
      rw [← Real.exp_add]; ring_nf
    simp only [hf]
    rw [e]
    have hE := Real.exp_pos (-(a ^ 2 / 2 * n))
    have hE' := Real.exp_pos (a ^ 2 * C / 2)
    calc ((G n).card : ℝ) * (2 * Real.exp (a ^ 2 * C / 2) * Real.exp (-(a ^ 2 / 2 * n)))
        ≤ A * Real.exp (d * n) * (2 * Real.exp (a ^ 2 * C / 2) * Real.exp (-(a ^ 2 / 2 * n))) := by
          gcongr; exact hGc n
      _ = A * (2 * Real.exp (a ^ 2 * C / 2)) * (Real.exp (d * n) * Real.exp (-(a ^ 2 / 2 * n))) := by ring
  have hfs' : Summable fun k : ℕ => f (k + 1) := (summable_nat_add_iff 1).2 hfs
  have hBC : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ B (k + 1) := by
    refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k =>
      hbound (k + 1) (Nat.le_add_left 1 k)))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => hf0 (k + 1)) hfs']
    exact ENNReal.ofReal_ne_top
  filter_upwards [hBC] with ω hω
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hω
  refine eventually_atTop.2 ⟨k₀ + 1, fun n hn z hz => ?_⟩
  have hgood := hk₀ (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at hgood
  have : sphereAvg (h ω) (Real.exp (-n)) z ≤ a * n := by
    by_contra hc
    exact hgood ⟨z, hz, not_le.1 hc⟩
  rw [ha] at this
  linarith

/-- The grid version: `G_n = gridN d R n` (mesh `e^{-n}/√d` in `[-R, R]^d`). -/
theorem ae_sphereAvg_gridN_deficit (hd : 2 ≤ d) [IsProbabilityMeasure P] (hh : IsNormalizedLGF h P) {Q c R : ℝ}
    (hcQ : c < Q - √(2 * d)) (hR : 0 ≤ R) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ z ∈ gridN d R n, c * n ≤ Q * n - sphereAvg (h ω) (Real.exp (-n)) z := by
  have : NeZero d := ⟨by omega⟩
  refine ae_sphereAvg_grid_deficit hd hh hcQ (R := √(d : ℝ) * R) (by positivity) (gridN d R) (fun n z hz => ?_)
    (fun n => card_gridN_le hR n)
  have h1 := HigherDimLFPP.Osc.grid_subset_box 0 hR (mesh_pos n) hz
  have h2 := HigherDimLFPP.Osc.norm_sub_le_of_mem_box hR h1
  rwa [sub_zero] at h2

end ConformalDimension.Chaos
