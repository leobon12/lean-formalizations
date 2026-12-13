import LFPPSmallDisorder.Lower.CellCert
import LFPPSmallDisorder.Lower.Atom
import LFPPSmallDisorder.Lower.J2Cert
import HigherDimLFPP.Frozen.Kappa
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# LE — `k₂ > 0.19967021` (packet P-LS-LE)

SD l. 739–754 (LS-PROOFS-23 PF3-N1). Substitute `z = 3/20` in the atom bound (3.8) (packet LB2),
`cGeoPhi ≥ 376737543/637534208` (packet LC, (3.7)) and `J₂(3/20) ≥ 0.78966` (packet LD):

  `k₂ ≥ c₀^{2/3} (π²/10)^{1/3} · 0.78966 / (4 log 2) ≈ 0.199684 > 0.19967021`.

The numerical step cubes both sides: with `a = 0.19967021 · 4 log 2 / 0.78966`, `a³ < c₀² π² / 10`
(using `log 2 < 0.6931471808` and `π > 3.141592`), so `a < (c₀² π²/10)^{1/3} = c₀^{2/3} (π²/10)^{1/3}`.

Early start: LB2 (`P_LB2_atom_bound`) and LD (`P_LD_J2_cert`) are taken as hypotheses (their probe statements
verbatim); LC (`P_LC_cGeo_cert`) is used directly.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace LFPPSmallDisorder

open HigherDimLFPP (kappa)

namespace LE

/-- The lower bound of `cGeoPhi` from packet LC. -/
abbrev c₀ : ℝ := 376737543 / 637534208

/-- `SD:s3.3-k2-bound` numerical core: `0.19967021 < c₀^{2/3} (π²/10)^{1/3} · 0.78966 / (4 log 2)`. -/
theorem numeric_core :
    (0.19967021 : ℝ) < c₀ ^ (2 / 3 : ℝ) * (Real.pi ^ 2 / 10) ^ (1 / 3 : ℝ) * 0.78966 / (4 * Real.log 2) := by
  have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hπ : 3.141592 < Real.pi := Real.pi_gt_d6
  set a : ℝ := 0.19967021 * (4 * Real.log 2) / 0.78966 with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  have hau : a < 0.19967021 * (4 * 0.6931471808) / 0.78966 := by
    rw [ha]; gcongr
  -- cube both sides
  have hcube : a ^ 3 < c₀ ^ 2 * (Real.pi ^ 2 / 10) := by
    have h1 : a ^ 3 < (0.19967021 * (4 * 0.6931471808) / 0.78966 : ℝ) ^ 3 := by
      gcongr
    have h2 : c₀ ^ 2 * ((3.141592 : ℝ) ^ 2 / 10) < c₀ ^ 2 * (Real.pi ^ 2 / 10) := by
      gcongr
    have h3 : (0.19967021 * (4 * 0.6931471808) / 0.78966 : ℝ) ^ 3 < c₀ ^ 2 * ((3.141592 : ℝ) ^ 2 / 10) := by
      norm_num [c₀]
    linarith
  have hc0 : (0 : ℝ) ≤ c₀ := by norm_num [c₀]
  have hP : (0 : ℝ) ≤ Real.pi ^ 2 / 10 := by positivity
  have hX : (c₀ ^ 2 * (Real.pi ^ 2 / 10)) ^ (1 / 3 : ℝ) = c₀ ^ (2 / 3 : ℝ) * (Real.pi ^ 2 / 10) ^ (1 / 3 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hP]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0]
    norm_num
  have haX : a < c₀ ^ (2 / 3 : ℝ) * (Real.pi ^ 2 / 10) ^ (1 / 3 : ℝ) := by
    rw [← hX]
    have : a = (a ^ 3) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num
    rw [this]
    exact Real.rpow_lt_rpow (by positivity) hcube (by norm_num)
  rw [lt_div_iff₀ (by positivity)]
  have : (0.19967021 : ℝ) * (4 * Real.log 2) = a * 0.78966 := by rw [ha]; field_simp
  rw [this]
  exact mul_lt_mul_of_pos_right haX (by norm_num)

/-- `SD:s3.3-k2-bound#substitution`: the atom bound at `z = 3/20` with the LC and LD certificates substituted. -/
theorem substitution
    (hLB2 : ∀ {z : ℝ}, 0 < z → 0 < cGeoPhi →
      cGeoPhi ^ (2 / 3 : ℝ) * (2 * Real.pi ^ 2 * z / 3) ^ (1 / 3 : ℝ) * J2 z / (4 * Real.log 2) ≤ kappa 2)
    (hLD : (0.78966 : ℝ) ≤ J2 (3 / 20)) :
    c₀ ^ (2 / 3 : ℝ) * (Real.pi ^ 2 / 10) ^ (1 / 3 : ℝ) * 0.78966 / (4 * Real.log 2) ≤ kappa 2 := by
  have hLC : c₀ ≤ cGeoPhi := P_LC_cGeo_cert
  have hc0 : (0 : ℝ) < c₀ := by norm_num [c₀]
  have hc : 0 < cGeoPhi := lt_of_lt_of_le hc0 hLC
  have hz : (2 * Real.pi ^ 2 * (3 / 20 : ℝ) / 3) = Real.pi ^ 2 / 10 := by ring
  have h := hLB2 (z := 3 / 20) (by norm_num) hc
  rw [hz] at h
  refine le_trans ?_ h
  have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  gcongr

end LE

/-- `SD:s3.3-k2-bound` (early-start form; LB2 and LD as hypotheses, probe statements verbatim). -/
theorem P_LE_kappa_two_lower_of
    (hLB2 : ∀ {z : ℝ}, 0 < z → 0 < cGeoPhi →
      cGeoPhi ^ (2 / 3 : ℝ) * (2 * Real.pi ^ 2 * z / 3) ^ (1 / 3 : ℝ) * J2 z / (4 * Real.log 2) ≤ kappa 2)
    (hLD : (0.78966 : ℝ) ≤ J2 (3 / 20)) :
    (0.19967021 : ℝ) < kappa 2 :=
  lt_of_lt_of_le LE.numeric_core (LE.substitution hLB2 hLD)

/-- **SD l. 739–754: `k₂ > 0.19967021`** (packet P-LS-LE, probe statement), unconditional: the early-start form
`P_LE_kappa_two_lower_of` with the landed LB2 atom bound `P_LB2_atom_bound` and the LD certificate
`LD.P_LD_J2_cert` plugged in (orchestrator plug-in). -/
theorem P_LE_kappa_two_lower : (0.19967021 : ℝ) < kappa 2 :=
  P_LE_kappa_two_lower_of (fun hz hc => P_LB2_atom_bound hz hc) LD.P_LD_J2_cert

end LFPPSmallDisorder
