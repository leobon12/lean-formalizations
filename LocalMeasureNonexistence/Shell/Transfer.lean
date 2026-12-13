import LocalMeasureNonexistence.Shell.Defs
import HigherDimLQGMetric.WNSplit.Vectors
import HigherDimLQGMetric.WNSplit.Generic
import HigherDimLQGMetric.Field.StandardBorel
import HigherDimLQGMetric.Field.LGFPlusCont

/-!
# SH-TRANS: `H_W` is a measurable functional of the shells (packet P-LM-SH-TRANS)

LM: `source/higher-dimensional-local-measure-nonexistence.pdf`, (8) (l. 174–191) and (9) (l. 192–207); blueprint A10, A12.
Route GCR B2 / contract GCR C3 of `planning/PACKETS-LM.md`: the shell series is replaced by white-noise identities.

For a white noise `W` let `H_W = fieldHW P W = lgfReal P W − coarsePt P W 1 0` (DEF-SHELL). Its pairings are
`⟨H_W, φ⟩ = W(trVec φ)` a.s. with `trVec φ = gramVec (φ − (∫φ)θ) − (∫φ) wnsPt 1 0`, whose representative is
`(t, y) ↦ 1_{t>0} (K_t ⋆ φ)(y) − (∫φ) 1_{t≥1} K_t(−y)` (`coeFn_trVec`). Cutting scale space into the bands
`[e^{-n-1}, e^{-n})` (`trBandSet`), the band-`n` piece of `trVec φ` is the deterministic Fubini integral
`∫ φ(x) (k_{n}(x) − 1_{n<0} k_{n}(0)) dx` of the shell vectors `k_n(x) = shellVec n (e^n x)` (`integral_mul_inner_trPt`,
HDLM `wns_integral_mul_inner`), so by HDLM's stochastic Fubini `wns_ae_integral_mul_eq`

  `∫ φ(x) (F_n(e^n x) − 1_{n<0} F_n(0)) dx = W(band-n piece of trVec φ)` a.s. (`ae_trPair_eq`).

Summing over `−N ≤ n < N` and letting `N → ∞` (dominated convergence in `L²(ℝ × ℝ^d)`) gives **(8) pairing-wise in
`L²(P)`** (`tendsto_integral_sq_trSum_sub_fieldHW`, node `LM:eq8`). Choosing a deterministic subsequence with summable
errors, Borel–Cantelli gives almost sure convergence for every white noise at once (`tr_ae_tendsto_of_integral_sq_le`), and
the countable generating family `distGen ⊤` plus the measurable embedding of the pairings (`injective_distOn_pairings`,
`standardBorelSpace_distOn`, Lusin–Souslin) turn the limits into one measurable map `trMap` (`exists_shellTransfer`).
Node `LM:eq9` (`H_W` satisfies (1)) is `isWholeSpaceLGF_fieldHW`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal RealInnerProductSpace
open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise scaleKernel bandVec)

namespace LocalMeasureNonexistence.Shell

variable {d : ℕ}

/-! ## The scale bands of the shells -/

/-- Lower end `e^{-n-1}` of the scale band of the shell `F_n` (LM (7)). -/
def trLo (n : ℤ) : ℝ := Real.exp (-(n : ℝ) - 1)

/-- Upper end `e^{-n}` of the scale band of the shell `F_n`. -/
def trHi (n : ℤ) : ℝ := Real.exp (-(n : ℝ))

/-- `1` for the coarse shells `n < 0` (LM (8): `Y` subtracts `F_n(0)`), `0` for the fine shells `n ≥ 0`. -/
def trCoef (n : ℤ) : ℝ := if n < 0 then 1 else 0

theorem trLo_pos (n : ℤ) : 0 < trLo n := Real.exp_pos _

theorem trLo_le_trHi (n : ℤ) : trLo n ≤ trHi n := Real.exp_le_exp.2 (by linarith)

theorem log_trHi_div_trLo (n : ℤ) : Real.log (trHi n / trLo n) = 1 := by
  rw [trHi, trLo, ← Real.exp_sub, Real.log_exp]
  ring

/-- `shellVec n (e^n x)` is the band `(e^{-n-1}, e^{-n})` of `κ₀` at `x`. -/
theorem shellVec_exp_smul_eq_trBandVec (n : ℤ) (x : Rd d) :
    shellVec d n (Real.exp (n : ℝ) • x) = bandVec (kappa0 d) (trLo n) (trHi n) x := by
  simp only [shellVec, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, trLo, trHi]

theorem shellVec_zero_eq_trBandVec (n : ℤ) : shellVec d n 0 = bandVec (kappa0 d) (trLo n) (trHi n) 0 := by
  simp only [shellVec, smul_zero, trLo, trHi]

theorem norm_trBandVec_le (n : ℤ) (z : Rd d) : ‖bandVec (kappa0 d) (trLo n) (trHi n) z‖ ≤ 1 := by
  have h := HigherDimLFPP.norm_bandVec_sq wns_isLFPPKernel (trLo_pos n) (trLo_le_trHi n) z
  rw [log_trHi_div_trLo] at h
  nlinarith [norm_nonneg (bandVec (kappa0 d) (trLo n) (trHi n) z)]

/-! ## The band-`n` point vectors and their representatives -/

/-- The white-noise vector of `F_n(e^n x) − 1_{n<0} F_n(0)`. -/
def trPt (n : ℤ) (x : Rd d) : WN d :=
  bandVec (kappa0 d) (trLo n) (trHi n) x - trCoef n • bandVec (kappa0 d) (trLo n) (trHi n) 0

theorem norm_trPt_sq_le (n : ℤ) (x : Rd d) : ‖trPt n x‖ ^ 2 ≤ 4 := by
  have h1 := norm_trBandVec_le (d := d) n x
  have h2 := norm_trBandVec_le (d := d) n 0
  have hc : |trCoef n| ≤ 1 := by
    unfold trCoef
    split_ifs <;> simp
  have h3 : ‖trPt n x‖ ≤ 2 := by
    calc ‖trPt n x‖ ≤ ‖bandVec (kappa0 d) (trLo n) (trHi n) x‖ +
          ‖trCoef n • bandVec (kappa0 d) (trLo n) (trHi n) 0‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add h1 (by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul hc h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      _ = 2 := by norm_num
  nlinarith [norm_nonneg (trPt n x)]

/-- Representative of `trPt n x`, with the band closed on the left. -/
def trPtRep (n : ℤ) (x : Rd d) (p : ℝ × Rd d) : ℝ :=
  (Ico (trLo n) (trHi n)).indicator
    (fun t => scaleKernel (kappa0 d) t (x - p.2) - trCoef n * scaleKernel (kappa0 d) t (0 - p.2)) p.1

theorem tr_ae_fst_ne (a : ℝ) : ∀ᵐ p : ℝ × Rd d ∂volume, p.1 ≠ a := by
  have h0 : (volume : Measure (ℝ × Rd d)) ({a} ×ˢ univ) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with p hp h
  exact hp (Set.mem_prod.2 ⟨h, mem_univ _⟩)

theorem coeFn_trPt (n : ℤ) (x : Rd d) : (trPt n x : ℝ × Rd d → ℝ) =ᵐ[volume] trPtRep n x := by
  filter_upwards [Lp.coeFn_sub (bandVec (kappa0 d) (trLo n) (trHi n) x)
      (trCoef n • bandVec (kappa0 d) (trLo n) (trHi n) 0),
    Lp.coeFn_smul (trCoef n) (bandVec (kappa0 d) (trLo n) (trHi n) 0),
    HigherDimLFPP.coeFn_bandVec wns_isLFPPKernel (trLo_pos n) (trHi n) x,
    HigherDimLFPP.coeFn_bandVec wns_isLFPPKernel (trLo_pos n) (trHi n) (0 : Rd d),
    tr_ae_fst_ne (d := d) (trLo n)] with p h1 h2 h3 h4 h5
  rw [trPt, h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  simp only [HigherDimLFPP.bandKernel, trPtRep]
  by_cases hp : p.1 ∈ Ioo (trLo n) (trHi n)
  · have hp' : p.1 ∈ Ico (trLo n) (trHi n) := Ioo_subset_Ico_self hp
    rw [indicator_of_mem hp, indicator_of_mem hp, indicator_of_mem hp']
  · have hp' : p.1 ∉ Ico (trLo n) (trHi n) := fun h => hp ⟨lt_of_le_of_ne h.1 (Ne.symm h5), h.2⟩
    rw [indicator_of_notMem hp, indicator_of_notMem hp, indicator_of_notMem hp']
    ring

theorem measurable_trPtRep (n : ℤ) :
    Measurable fun q : Rd d × (ℝ × Rd d) => trPtRep n q.1 q.2 := by
  have hK := HigherDimLFPP.measurable_scaleKernel_prod (wns_isLFPPKernel (d := d))
  have h1 : Measurable fun q : Rd d × (ℝ × Rd d) => scaleKernel (kappa0 d) q.2.1 (q.1 - q.2.2) :=
    hK.comp (measurable_snd.prodMk measurable_fst)
  have h2 : Measurable fun q : Rd d × (ℝ × Rd d) => scaleKernel (kappa0 d) q.2.1 (0 - q.2.2) :=
    hK.comp (measurable_snd.prodMk measurable_const)
  have e : (fun q : Rd d × (ℝ × Rd d) => trPtRep n q.1 q.2) = fun q =>
      if q.2.1 ∈ Ico (trLo n) (trHi n) then
        scaleKernel (kappa0 d) q.2.1 (q.1 - q.2.2) - trCoef n * scaleKernel (kappa0 d) q.2.1 (0 - q.2.2)
      else 0 := by
    funext q
    simp only [trPtRep, indicator_apply]
  rw [e]
  exact Measurable.ite (measurableSet_Ico.preimage measurable_snd.fst) (h1.sub (h2.const_mul _))
    measurable_const

/-! ## The pairing vector of `H_W` -/

/-- `⟨H_W, φ⟩ = W(trVec φ)` a.s. (`ae_fieldHW_apply_eq_trVec`). -/
def trVec (φ : TestRd d) : WN d := gramVec (subTheta φ) - (∫ x, φ x) • wnsPt 1 (0 : Rd d)

/-- Representative of `trVec φ`: `(t, y) ↦ 1_{t>0} (K_t ⋆ φ)(y) − (∫φ) 1_{t≥1} K_t(−y)`. -/
def trRep (φ : TestRd d) (p : ℝ × Rd d) : ℝ :=
  wnsFn (Ioi 0) (φ : Rd d → ℝ) p -
    (∫ x, φ x) * (Ici (1 : ℝ)).indicator (fun t => scaleKernel (kappa0 d) t (0 - p.2)) p.1

theorem coeFn_trVec [NeZero d] (φ : TestRd d) : (trVec φ : ℝ × Rd d → ℝ) =ᵐ[volume] trRep φ := by
  filter_upwards [Lp.coeFn_sub (gramVec (subTheta φ)) ((∫ x, φ x) • wnsPt 1 (0 : Rd d)),
    Lp.coeFn_smul (∫ x, φ x) (wnsPt 1 (0 : Rd d)), wns_coeFn_gramVec_subTheta φ,
    coeFn_wnsPt (d := d) one_pos 0] with p h1 h2 h3 h4
  rw [trVec, h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  simp only [trRep, wnsPtRep, wnsFn]
  have hφ : Integrable (fun x => φ x) := integrable_testOn φ
  have hθ : Integrable (fun x => theta d x) := integrable_testOn (theta d)
  by_cases ht : 0 < p.1
  · have e : wnsConv p.1 p.2 (subTheta φ) = wnsConv p.1 p.2 (φ : Rd d → ℝ) -
        (∫ y, φ y) * wnsConv p.1 p.2 (theta d : Rd d → ℝ) :=
      wnsConv_sub_mul p.1 p.2 hφ hθ (∫ y, φ y)
    rw [indicator_of_mem (show p.1 ∈ Ioi (0 : ℝ) from ht),
      indicator_of_mem (show p.1 ∈ Ioi (0 : ℝ) from ht), e]
    by_cases h1 : 1 ≤ p.1
    · rw [indicator_of_mem (show p.1 ∈ Ici (1 : ℝ) from h1), indicator_of_mem (show p.1 ∈ Ici (1 : ℝ) from h1),
        indicator_of_notMem (show p.1 ∉ Ioo (0 : ℝ) 1 from fun h => (not_lt.2 h1) h.2)]
      ring
    · replace h1 : p.1 < 1 := lt_of_not_ge h1
      rw [indicator_of_notMem (show p.1 ∉ Ici (1 : ℝ) from fun h => (not_le.2 h1) h),
        indicator_of_notMem (show p.1 ∉ Ici (1 : ℝ) from fun h => (not_le.2 h1) h),
        indicator_of_mem (show p.1 ∈ Ioo (0 : ℝ) 1 from ⟨ht, h1⟩)]
      ring
  · have h0 : p.1 ∉ Ioi (0 : ℝ) := ht
    have h1 : p.1 ∉ Ici (1 : ℝ) := fun h => ht (lt_of_lt_of_le one_pos h)
    have h2 : p.1 ∉ Ioo (0 : ℝ) 1 := fun h => ht h.1
    simp only [indicator_of_notMem h0, indicator_of_notMem h1, indicator_of_notMem h2]
    ring

theorem trRep_of_nonpos (φ : TestRd d) {p : ℝ × Rd d} (hp : p.1 ≤ 0) : trRep φ p = 0 := by
  have h0 : p.1 ∉ Ioi (0 : ℝ) := not_lt.2 hp
  have h1 : p.1 ∉ Ici (1 : ℝ) := fun h => absurd (lt_of_lt_of_le one_pos h) (not_lt.2 hp)
  simp only [trRep, wnsFn, indicator_of_notMem h0, indicator_of_notMem h1]
  ring

theorem memLp_trRep [NeZero d] (φ : TestRd d) : MemLp (trRep φ) 2 volume :=
  (Lp.memLp (trVec φ)).ae_eq (coeFn_trVec φ)

/-- On the band of `F_n`, `1_{t ≥ 1} = 1_{n < 0}`. -/
theorem indicator_Ici_one_eq_trCoef (n : ℤ) {t : ℝ} (ht : t ∈ Ico (trLo n) (trHi n)) (f : ℝ → ℝ) :
    (Ici (1 : ℝ)).indicator f t = trCoef n * f t := by
  unfold trCoef
  split_ifs with hn
  · have h1 : (1 : ℝ) ≤ t := by
      have h0 : (0 : ℝ) ≤ -(n : ℝ) - 1 := by
        have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        linarith
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (-(n : ℝ) - 1) := Real.exp_le_exp.2 h0
        _ ≤ t := ht.1
    rw [indicator_of_mem (show t ∈ Ici (1 : ℝ) from h1), one_mul]
  · have h1 : t < 1 := by
      have h0 : -(n : ℝ) ≤ 0 := by
        have : (0 : ℝ) ≤ n := by exact_mod_cast (show 0 ≤ n by omega)
        linarith
      calc t < Real.exp (-(n : ℝ)) := ht.2
        _ ≤ Real.exp 0 := Real.exp_le_exp.2 h0
        _ = 1 := Real.exp_zero
    rw [indicator_of_notMem (show t ∉ Ici (1 : ℝ) from fun h => absurd h (not_le.2 h1)), zero_mul]

/-! ## The bands of scale space and the band pieces of `trVec φ` -/

/-- The band `[e^{-n-1}, e^{-n}) × ℝ^d` of `ℝ × ℝ^d`. -/
def trBandSet (n : ℤ) : Set (ℝ × Rd d) := Ico (trLo n) (trHi n) ×ˢ univ

theorem measurableSet_trBandSet (n : ℤ) : MeasurableSet (trBandSet (d := d) n) :=
  measurableSet_Ico.prod MeasurableSet.univ

theorem pairwise_disjoint_trBandSet : Pairwise (Function.onFun Disjoint fun n : ℤ => trBandSet (d := d) n) := by
  intro n m hnm
  rw [Function.onFun, Set.disjoint_left]
  intro p hp hq
  simp only [trBandSet, mem_prod, mem_Ico, mem_univ, and_true, trLo, trHi] at hp hq
  have e1 : -(n : ℝ) - 1 < -(m : ℝ) := Real.exp_lt_exp.1 (lt_of_le_of_lt hp.1 hq.2)
  have e2 : -(m : ℝ) - 1 < -(n : ℝ) := Real.exp_lt_exp.1 (lt_of_le_of_lt hq.1 hp.2)
  have e3 : m < n + 1 := by exact_mod_cast (show (m : ℝ) < n + 1 by linarith)
  have e4 : n < m + 1 := by exact_mod_cast (show (n : ℝ) < m + 1 by linarith)
  exact hnm (by omega)

theorem exists_mem_Ico_trLo {t : ℝ} (ht : 0 < t) : ∃ m : ℤ, t ∈ Ico (trLo m) (trHi m) := by
  refine ⟨-⌊Real.log t⌋ - 1, ?_, ?_⟩
  · have e : -((-⌊Real.log t⌋ - 1 : ℤ) : ℝ) - 1 = (⌊Real.log t⌋ : ℝ) := by push_cast; ring
    show Real.exp (-((-⌊Real.log t⌋ - 1 : ℤ) : ℝ) - 1) ≤ t
    rw [e]
    calc Real.exp ⌊Real.log t⌋ ≤ Real.exp (Real.log t) := Real.exp_le_exp.2 (Int.floor_le _)
      _ = t := Real.exp_log ht
  · have e : -((-⌊Real.log t⌋ - 1 : ℤ) : ℝ) = (⌊Real.log t⌋ : ℝ) + 1 := by push_cast; ring
    show t < Real.exp (-((-⌊Real.log t⌋ - 1 : ℤ) : ℝ))
    rw [e]
    calc t = Real.exp (Real.log t) := (Real.exp_log ht).symm
      _ < Real.exp (⌊Real.log t⌋ + 1) := Real.exp_lt_exp.2 (Int.lt_floor_add_one _)

/-- The band-`n` piece `1_{[e^{-n-1}, e^{-n})}(t) · trVec φ` of the pairing vector. -/
def trBand [NeZero d] (φ : TestRd d) (n : ℤ) : WN d :=
  (MemLp.indicator (measurableSet_trBandSet n) (Lp.memLp (trVec φ))).toLp _

theorem coeFn_trBand [NeZero d] (φ : TestRd d) (n : ℤ) :
    (trBand φ n : ℝ × Rd d → ℝ) =ᵐ[volume] (trBandSet n).indicator (trRep φ) := by
  have h0 : (trBand φ n : ℝ × Rd d → ℝ) =ᵐ[volume] (trBandSet n).indicator (trVec φ : ℝ × Rd d → ℝ) :=
    MemLp.coeFn_toLp _
  filter_upwards [h0, coeFn_trVec φ] with p h1 h2
  rw [h1]
  by_cases hp : p ∈ trBandSet n
  · rw [indicator_of_mem hp, indicator_of_mem hp, h2]
  · rw [indicator_of_notMem hp, indicator_of_notMem hp]

/-- The band piece is the Fubini integral of the point vectors: pointwise identity of representatives. -/
theorem integral_mul_trPtRep (φ : TestRd d) (n : ℤ) (p : ℝ × Rd d) :
    ∫ x, φ x * trPtRep n x p = (trBandSet n).indicator (trRep φ) p := by
  by_cases hp : p.1 ∈ Ico (trLo n) (trHi n)
  · have hp' : p ∈ trBandSet (d := d) n := Set.mem_prod.2 ⟨hp, mem_univ _⟩
    have ht : 0 < p.1 := lt_of_lt_of_le (trLo_pos n) hp.1
    rw [indicator_of_mem hp']
    simp only [trPtRep, indicator_of_mem hp]
    have hi1 : Integrable (fun x => φ x * scaleKernel (kappa0 d) p.1 (x - p.2)) :=
      integrable_testOn_mul φ
        ((HigherDimLFPP.continuous_scaleKernel wns_isLFPPKernel p.1).comp (continuous_id.sub continuous_const))
    have hi2 : Integrable (fun x => φ x * (trCoef n * scaleKernel (kappa0 d) p.1 (0 - p.2))) :=
      (integrable_testOn φ).mul_const _
    simp_rw [mul_sub]
    rw [integral_sub hi1 hi2, integral_mul_const]
    simp only [trRep, wnsFn, indicator_of_mem (show p.1 ∈ Ioi (0 : ℝ) from ht),
      indicator_Ici_one_eq_trCoef n hp, wnsConv]
    have e : ∫ x, φ x * scaleKernel (kappa0 d) p.1 (x - p.2) =
        ∫ z, scaleKernel (kappa0 d) p.1 (z - p.2) * φ z := by
      congr 1
      funext z
      ring
    rw [e]
  · have hp' : p ∉ trBandSet (d := d) n := fun h => hp (Set.mem_prod.1 h).1
    rw [indicator_of_notMem hp']
    simp only [trPtRep, indicator_of_notMem hp, mul_zero, integral_zero]

/-- **Deterministic Fubini on band `n`** (HDLM `wns_integral_mul_inner`):
`⟪band-n piece of trVec φ, g⟫ = ∫ φ(x) ⟪k_n(x) − 1_{n<0} k_n(0), g⟫ dx`. -/
theorem integral_mul_inner_trPt [NeZero d] (φ : TestRd d) (n : ℤ) (g : WN d) :
    ∫ x, φ x * ⟪trPt n x, g⟫ = ⟪trBand φ n, g⟫ :=
  wns_integral_mul_inner (measurable_trPtRep n) (coeFn_trPt n)
    (fun _ => ⟨4, fun x _ => norm_trPt_sq_le n x⟩) φ.continuous φ.hasCompactSupport
    ((coeFn_trBand φ n).trans (Eventually.of_forall fun p => (integral_mul_trPtRep φ n p).symm)) g

/-! ## The shell series of (8), pairing-wise -/

/-- The shell pairing `∫ φ(x) (f(e^n x) − 1_{n<0} f(0)) dx` (one term of (8) paired with `φ`). -/
def trPair (φ : TestRd d) (n : ℤ) (f : C(Rd d, ℝ)) : ℝ :=
  ∫ x, φ x * (f (Real.exp (n : ℝ) • x) - trCoef n * f 0)

/-- The partial sum over `−N ≤ n < N` of the shell series (8) paired with `φ`. -/
def trSum (φ : TestRd d) (N : ℕ) (f : ℤ → C(Rd d, ℝ)) : ℝ :=
  ∑ n ∈ Finset.Ico (-(N : ℤ)) N, trPair φ n (f n)

theorem measurable_trPair (φ : TestRd d) (n : ℤ) : Measurable (trPair φ n) := by
  have h1 : Continuous fun q : C(Rd d, ℝ) × Rd d => q.1 (Real.exp (n : ℝ) • q.2) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_snd.const_smul (Real.exp (n : ℝ))))
  have h2 : Continuous fun q : C(Rd d, ℝ) × Rd d => q.1 0 :=
    continuous_eval.comp (continuous_fst.prodMk continuous_const)
  have hc : Continuous fun q : C(Rd d, ℝ) × Rd d =>
      φ q.2 * (q.1 (Real.exp (n : ℝ) • q.2) - trCoef n * q.1 0) :=
    (φ.continuous.comp continuous_snd).mul (h1.sub (continuous_const.mul h2))
  exact (hc.measurable.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem measurable_trSum (φ : TestRd d) (N : ℕ) : Measurable (trSum (d := d) φ N) :=
  Finset.measurable_sum (f := fun n (g : ℤ → C(Rd d, ℝ)) => trPair φ n (g n)) _
    fun n _ => (measurable_trPair φ n).comp (measurable_pi_apply n)

section WhiteNoise

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- a.s. linearity of `W` over a finite sum of a.s. identities. -/
theorem tr_ae_sum_eq_wn (hW : IsWhiteNoise P W) {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ} {v : ι → WN d}
    (h : ∀ i ∈ s, X i =ᵐ[P] W (v i)) : (fun ω => ∑ i ∈ s, X i ω) =ᵐ[P] W (∑ i ∈ s, v i) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
    intro _
    filter_upwards [hW.smul_ae 0 0] with ω hω
    simp only [Finset.sum_empty, zero_smul, zero_mul] at hω ⊢
    exact hω.symm
  | @insert a s ha ih =>
    intro h
    filter_upwards [h a (Finset.mem_insert_self a s), ih (fun i hi => h i (Finset.mem_insert_of_mem hi)),
      hW.add_ae (v a) (∑ i ∈ s, v i)] with ω h1 h2 h3
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h3, h1, h2]

/-- **The pairing of `H_W`**: `⟨H_W, φ⟩ = W(trVec φ)` a.s. -/
theorem ae_fieldHW_apply_eq_trVec [NeZero d] (hW : IsWhiteNoise P W) (φ : TestRd d) :
    (fun ω => fieldHW P W ω φ) =ᵐ[P] W (trVec φ) := by
  filter_upwards [ConformalDimension.Field.lgfReal_ae hW φ,
    MinkowskiContent.Field.coarsePt_ae hW one_pos (0 : Rd d),
    hW.sub_ae (gramVec (subTheta φ)) ((∫ x, φ x) • wnsPt 1 (0 : Rd d)),
    hW.smul_ae (∫ x, φ x) (wnsPt 1 (0 : Rd d))] with ω h1 h2 h3 h4
  rw [fieldHW, addConst_apply, h1, h2, trVec, h3, h4]
  ring

variable [NeZero d] (hW : IsWhiteNoise P W) {F : Ω → ℤ → C(Rd d, ℝ)} (hF : Measurable F)
  (hFW : ∀ (n : ℤ) (x : Rd d), (fun ω => F ω n x) =ᵐ[P] W (shellVec d n x))
include hW hF hFW

/-- **Stochastic Fubini on band `n`** (HDLM `wns_ae_integral_mul_eq`): the `n`-th term of (8) paired with `φ` is
`W` of the band-`n` piece of `trVec φ`. -/
theorem ae_trPair_eq (φ : TestRd d) (n : ℤ) :
    (fun ω => trPair φ n (F ω n)) =ᵐ[P] W (trBand φ n) := by
  have hm : ∀ y : Rd d, Measurable fun ω => F ω n y := fun y =>
    (ContinuousMap.measurable_eval y).comp ((measurable_pi_apply n).comp hF)
  refine wns_ae_integral_mul_eq hW (u := trPt n)
    (Y := fun x ω => F ω n (Real.exp (n : ℝ) • x) - trCoef n * F ω n 0)
    (fun ω => ((F ω n).continuous.comp (continuous_const_smul _)).sub continuous_const)
    (fun x => (hm _).sub ((hm 0).const_mul _)) (fun x => ?_)
    (fun _ => ⟨4, fun x _ => norm_trPt_sq_le n x⟩) φ.continuous φ.hasCompactSupport
    (integral_mul_inner_trPt φ n)
  have h1 := hFW n (Real.exp (n : ℝ) • x)
  have h2 := hFW n 0
  rw [shellVec_exp_smul_eq_trBandVec] at h1
  rw [shellVec_zero_eq_trBandVec] at h2
  filter_upwards [h1, h2, hW.sub_ae (bandVec (kappa0 d) (trLo n) (trHi n) x)
      (trCoef n • bandVec (kappa0 d) (trLo n) (trHi n) 0),
    hW.smul_ae (trCoef n) (bandVec (kappa0 d) (trLo n) (trHi n) 0)] with ω e1 e2 e3 e4
  rw [trPt, e3, e4, e1, e2]

theorem ae_trSum_eq (φ : TestRd d) (N : ℕ) :
    (fun ω => trSum φ N (F ω)) =ᵐ[P] W (∑ n ∈ Finset.Ico (-(N : ℤ)) N, trBand φ n) :=
  tr_ae_sum_eq_wn hW (X := fun n ω => trPair φ n (F ω n)) _ fun n _ => ae_trPair_eq hW hF hFW φ n

theorem ae_trSum_sub_eq (φ : TestRd d) (N : ℕ) :
    (fun ω => trSum φ N (F ω) - fieldHW P W ω φ) =ᵐ[P]
      W (∑ n ∈ Finset.Ico (-(N : ℤ)) N, trBand φ n - trVec φ) := by
  filter_upwards [ae_trSum_eq hW hF hFW φ N, ae_fieldHW_apply_eq_trVec hW φ,
    hW.sub_ae (∑ n ∈ Finset.Ico (-(N : ℤ)) N, trBand φ n) (trVec φ)] with ω h1 h2 h3
  rw [h1, h2, h3]

theorem integrable_sq_trSum_sub (φ : TestRd d) (N : ℕ) :
    Integrable (fun ω => (trSum φ N (F ω) - fieldHW P W ω φ) ^ 2) P :=
  ((hW.memLp _ 2 (by norm_num)).ae_eq (ae_trSum_sub_eq hW hF hFW φ N).symm).integrable_sq

/-- The `L²(P)` error of the partial sum is the `L²(ℝ × ℝ^d)` norm of the cut-off pairing vector. -/
theorem integral_sq_trSum_sub (φ : TestRd d) (N : ℕ) :
    ∫ ω, (trSum φ N (F ω) - fieldHW P W ω φ) ^ 2 ∂P =
      ‖∑ n ∈ Finset.Ico (-(N : ℤ)) N, trBand φ n - trVec φ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← wn_integral_mul hW]
  refine integral_congr_ae ?_
  filter_upwards [ae_trSum_sub_eq hW hF hFW φ N] with ω h
  rw [h, sq]

end WhiteNoise

/-! ## The cut-off pairing vectors converge in `L²(ℝ × ℝ^d)` -/

theorem tr_coeFn_finset_sum_wn {ι : Type*} (s : Finset ι) (f : ι → WN d) :
    ((∑ i ∈ s, f i : WN d) : ℝ × Rd d → ℝ) =ᵐ[volume] fun p => ∑ i ∈ s, (f i : ℝ × Rd d → ℝ) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 volume
  | @insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with p h1 h2
    rw [Finset.sum_insert ha, h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- The union `[e^{-N}, e^N) × ℝ^d` of the bands `−N ≤ n < N`. -/
def trCut (N : ℕ) : Set (ℝ × Rd d) := ⋃ n ∈ Finset.Ico (-(N : ℤ)) N, trBandSet n

theorem measurableSet_trCut (N : ℕ) : MeasurableSet (trCut (d := d) N) :=
  Finset.measurableSet_biUnion _ fun n _ => measurableSet_trBandSet n

theorem sum_indicator_trBandSet (f : ℝ × Rd d → ℝ) (N : ℕ) (p : ℝ × Rd d) :
    ∑ n ∈ Finset.Ico (-(N : ℤ)) N, (trBandSet n).indicator f p = (trCut N).indicator f p :=
  (congrFun (Finset.indicator_biUnion _ _ (pairwise_disjoint_trBandSet.set_pairwise _)) p).symm

theorem norm_sum_trBand_sub_sq [NeZero d] (φ : TestRd d) (N : ℕ) :
    ‖∑ n ∈ Finset.Ico (-(N : ℤ)) N, trBand φ n - trVec φ‖ ^ 2 =
      ∫ p, ((trCut N).indicator (trRep φ) p - trRep φ p) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, wns_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (∑ n ∈ Finset.Ico (-(N : ℤ)) N, trBand φ n) (trVec φ),
    tr_coeFn_finset_sum_wn (Finset.Ico (-(N : ℤ)) N) (trBand φ),
    ae_all_iff.2 (fun n : ℤ => coeFn_trBand φ n), coeFn_trVec φ] with p h1 h2 h3 h4
  have e : ((∑ n ∈ Finset.Ico (-(N : ℤ)) N, trBand φ n - trVec φ : WN d) : ℝ × Rd d → ℝ) p =
      (trCut N).indicator (trRep φ) p - trRep φ p := by
    rw [h1, Pi.sub_apply, h2, h4, ← sum_indicator_trBandSet]
    congr 1
    exact Finset.sum_congr rfl fun n _ => h3 n
  rw [e, sq]

/-- **Dominated convergence in scale space**: the cut-off pairing vectors converge to `trVec φ`. -/
theorem tendsto_norm_sum_trBand_sub_sq [NeZero d] (φ : TestRd d) :
    Tendsto (fun N : ℕ => ‖∑ n ∈ Finset.Ico (-(N : ℤ)) N, trBand φ n - trVec φ‖ ^ 2) atTop (𝓝 0) := by
  have hR := memLp_trRep φ
  simp_rw [norm_sum_trBand_sub_sq φ]
  rw [show (0 : ℝ) = ∫ _ : ℝ × Rd d, (0 : ℝ) by rw [integral_zero]]
  refine tendsto_integral_of_dominated_convergence (fun p => trRep φ p ^ 2)
    (fun N => ((hR.1.indicator (measurableSet_trCut N)).sub hR.1).pow 2) hR.integrable_sq
    (fun N => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hp : p ∈ trCut (d := d) N
    · rw [indicator_of_mem hp, sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _
    · rw [indicator_of_notMem hp, zero_sub, neg_sq]
  · by_cases ht : 0 < p.1
    · obtain ⟨m, hm⟩ := exists_mem_Ico_trLo ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop m.natAbs] with N hN
      have hmN : m ∈ Finset.Ico (-(N : ℤ)) N := Finset.mem_Ico.2 ⟨by omega, by omega⟩
      have hp : p ∈ trCut (d := d) N := Set.mem_biUnion hmN (Set.mem_prod.2 ⟨hm, mem_univ _⟩)
      rw [indicator_of_mem hp, sub_self]
      ring
    · have h0 := trRep_of_nonpos φ (not_lt.1 ht)
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun N => ?_)
      dsimp only
      by_cases hp : p ∈ trCut (d := d) N
      · rw [indicator_of_mem hp, sub_self]
        ring
      · rw [indicator_of_notMem hp, h0]
        ring

/-- **(8), pairing-wise in `L²(P)`** (node `LM:eq8`, contract GCR C3; LM l. 174–191): for every white noise `W` and
every version `F` of its shells, the partial sums `Σ_{−N ≤ n < N} ∫ φ(x) (F_n(e^n x) − 1_{n<0} F_n(0)) dx` of the shell
series (8) converge in `L²(P)` to `⟨H_W, φ⟩`. -/
theorem tendsto_integral_sq_trSum_sub_fieldHW [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {F : Ω → ℤ → C(Rd d, ℝ)} (hF : Measurable F)
    (hFW : ∀ (n : ℤ) (x : Rd d), (fun ω => F ω n x) =ᵐ[P] W (shellVec d n x)) (φ : TestRd d) :
    Tendsto (fun N : ℕ => ∫ ω, (trSum φ N (F ω) - fieldHW P W ω φ) ^ 2 ∂P) atTop (𝓝 0) :=
  (tendsto_norm_sum_trBand_sub_sq φ).congr fun N => (integral_sq_trSum_sub hW hF hFW φ N).symm

/-- **(9), `H_W` satisfies (1)** (node `LM:eq9`, contract GCR C3; LM l. 192–207): `H_W = lgfReal − coarsePt(1, 0)` is
the library white-noise LGF plus a random constant (`isWholeSpaceLGF_lgfReal`, `IsWholeSpaceLGF.addConst`). -/
theorem isWholeSpaceLGF_fieldHW [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) : IsWholeSpaceLGF (fieldHW P W) P :=
  (ConformalDimension.Field.isWholeSpaceLGF_lgfReal hW).addConst
    (MinkowskiContent.Field.measurable_coarsePt 1 0).neg

/-! ## Almost sure convergence along a deterministic subsequence -/

/-- Borel–Cantelli with deterministic rates: `E (X_k − Y)² ≤ 16^{-k}` forces `X_k → Y` a.s. -/
theorem tr_ae_tendsto_of_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hint : ∀ k, Integrable (fun ω => (X k ω - Y ω) ^ 2) P)
    (hle : ∀ k, ∫ ω, (X k ω - Y ω) ^ 2 ∂P ≤ (1 / 16 : ℝ) ^ k) :
    ∀ᵐ ω ∂P, Tendsto (fun k => X k ω) atTop (𝓝 (Y ω)) := by
  set s : ℕ → Set Ω := fun k => {ω | (1 / 4 : ℝ) ^ k ≤ (X k ω - Y ω) ^ 2} with hs
  have hmeas : ∀ k, P (s k) ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
    intro k
    have h1 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg (X k ω - Y ω))
      (hint k) ((1 / 4 : ℝ) ^ k)
    have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
    have h2 : P.real (s k) ≤ (1 / 4 : ℝ) ^ k := by
      have h3 : (1 / 4 : ℝ) ^ k * P.real (s k) ≤ (1 / 4 : ℝ) ^ k * (1 / 4 : ℝ) ^ k :=
        calc (1 / 4 : ℝ) ^ k * P.real (s k) ≤ ∫ ω, (X k ω - Y ω) ^ 2 ∂P := h1
          _ ≤ (1 / 16 : ℝ) ^ k := hle k
          _ = (1 / 4 : ℝ) ^ k * (1 / 4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      exact le_of_mul_le_mul_left h3 hpos
    rw [← ofReal_measureReal (measure_ne_top P (s k))]
    exact ENNReal.ofReal_le_ofReal h2
  have hsum : ∑' k, P (s k) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hmeas)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  have hb : ∀ᶠ k in atTop, ‖X k ω - Y ω‖ ≤ (1 / 2 : ℝ) ^ k := by
    filter_upwards [hω] with k hk
    have h1 : (X k ω - Y ω) ^ 2 < ((1 / 2 : ℝ) ^ k) ^ 2 := by
      have e : ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [e]
      exact lt_of_not_ge hk
    rw [Real.norm_eq_abs]
    exact (abs_lt_of_sq_lt_sq h1 (by positivity)).le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) hb
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

/-! ## The transfer map `𝓗` -/

/-- The countable generating family of test functions (HDLM `distGen ⊤`). -/
abbrev trGen (j : ℕ × ℕ) : TestRd d := distGen ⊤ j

theorem exists_trSeq [NeZero d] (j : ℕ × ℕ) (k : ℕ) :
    ∃ N : ℕ, ‖∑ n ∈ Finset.Ico (-(N : ℤ)) N, trBand (trGen (d := d) j) n - trVec (trGen (d := d) j)‖ ^ 2 <
      (1 / 16 : ℝ) ^ k :=
  ((tendsto_order.1 (tendsto_norm_sum_trBand_sub_sq (trGen (d := d) j))).2 _ (by positivity)).exists

/-- A deterministic cut-off sequence with summable `L²` errors. -/
def trSeq [NeZero d] (j : ℕ × ℕ) (k : ℕ) : ℕ := (exists_trSeq (d := d) j k).choose

/-- The pairing code of `𝓗(f)`: `limsup` of the partial sums of (8) along the cut-off sequence. -/
def trCode [NeZero d] (f : ℤ → C(Rd d, ℝ)) (j : ℕ × ℕ) : ℝ :=
  limsup (fun k => trSum (trGen j) (trSeq (d := d) j k) f) atTop

/-- The pairings of a distribution with the generating family. -/
def trPairings (h : DistRd d) (j : ℕ × ℕ) : ℝ := h (trGen j)

/-- **The transfer map `𝓗`**: the distribution with pairing code `trCode f` (`0` off the range). -/
def trMap [NeZero d] (f : ℤ → C(Rd d, ℝ)) : DistRd d :=
  Function.extend (trPairings (d := d)) id (fun _ => 0) (trCode f)

theorem measurableEmbedding_trPairings : MeasurableEmbedding (trPairings (d := d)) :=
  Measurable.measurableEmbedding (measurable_pi_iff.2 fun _ => measurable_distOn_apply _)
    (injective_distOn_pairings ⊤)

theorem measurable_trCode [NeZero d] : Measurable (trCode (d := d)) :=
  measurable_pi_iff.2 fun j =>
    Measurable.limsup (f := fun k => trSum (trGen j) (trSeq (d := d) j k)) fun _ => measurable_trSum _ _

theorem measurable_trMap [NeZero d] : Measurable (trMap (d := d)) :=
  (measurableEmbedding_trPairings.measurable_extend measurable_id measurable_const).comp measurable_trCode

/-- `𝓗(F) = H_W` almost surely, for every white noise `W` and every version `F` of its shells. -/
theorem ae_trMap_eq [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {F : Ω → ℤ → C(Rd d, ℝ)} (hF : Measurable F)
    (hFW : ∀ (n : ℤ) (x : Rd d), (fun ω => F ω n x) =ᵐ[P] W (shellVec d n x)) :
    (fun ω => trMap (F ω)) =ᵐ[P] fieldHW P W := by
  have hj : ∀ j : ℕ × ℕ, ∀ᵐ ω ∂P,
      Tendsto (fun k => trSum (trGen j) (trSeq (d := d) j k) (F ω)) atTop (𝓝 (fieldHW P W ω (trGen j))) := by
    intro j
    refine tr_ae_tendsto_of_integral_sq_le (X := fun k ω => trSum (trGen j) (trSeq (d := d) j k) (F ω))
      (Y := fun ω => fieldHW P W ω (trGen j)) (fun k => integrable_sq_trSum_sub hW hF hFW _ _) (fun k => ?_)
    rw [integral_sq_trSum_sub hW hF hFW]
    exact (exists_trSeq j k).choose_spec.le
  filter_upwards [ae_all_iff.2 hj] with ω hω
  have hcode : trCode (F ω) = trPairings (fieldHW P W ω) := funext fun j => (hω j).limsup_eq
  show Function.extend trPairings id (fun _ => 0) (trCode (F ω)) = fieldHW P W ω
  rw [hcode, measurableEmbedding_trPairings.injective.extend_apply]
  rfl

/-- **SH-TRANS** (A10, A12, `LM:eq8`, `LM:eq9`): `H_W` is a measurable functional of the shells, the same for every
white noise. -/
theorem exists_shellTransfer (hd : 2 ≤ d) [NeZero d] :
    ∃ 𝓗 : (ℤ → C(Rd d, ℝ)) → DistRd d, Measurable 𝓗 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ),
        IsWhiteNoise P W → ∀ F : Ω → ℤ → C(Rd d, ℝ), Measurable F →
          (∀ (n : ℤ) (x : Rd d), (fun ω => F ω n x) =ᵐ[P] W (shellVec d n x)) →
          (fun ω => 𝓗 (F ω)) =ᵐ[P] fieldHW P W := by
  refine ⟨trMap, measurable_trMap, ?_⟩
  intro Ω _ P _ W hW F hF hFW
  exact ae_trMap_eq hW hF hFW

end LocalMeasureNonexistence.Shell
