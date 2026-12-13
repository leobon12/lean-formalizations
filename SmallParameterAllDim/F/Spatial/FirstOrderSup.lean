import SmallParameterAllDim.F.SegPairing
import SmallParameterAllDim.F.Law
import HigherDimLQGContinuity.MarginalEuclid.Grid
import SmallParameterAllDim.F.Lp.MaxDevRate
import SmallParameterAllDim.F.ParamRate
import SmallParameterAllDim.G.Unif.Main
import SmallParameterAllDim.G.Geodesic.Unique
import SmallParameterAllDim.F.FaceMedian
import SmallParameterAllDim.G.Remainder.PairExpansion
import SmallParameterAllDim.G.Remainder.Energy
import SmallParameterAllDim.G.Remainder.GoodEvent

/-!
# PF-510: the spatial first-order bound of F (F (5.10)/(5.11), every `d ≥ 2`)

`firstOrder_sup_Lp`: for `R ≥ 1`, `p ≥ 1` there are `ξ₃ > 0`, `C` with
`E sup_{x,y ∈ B̄_R} |ρ(x,y) − |x−y|^{ξQ(ξ)} − ξ L(x,y)|^p ≤ C ξ^{(1+1/16)p}` for `ξ ∈ (0, ξ₃]` and every strong `D`
(PLAN-F §3 PF-510, statement verbatim; `ρ = rho D g`, `L = segLenPairing g`).

## Route
* **Grid.** QuantumZipper's dyadic lattice in the endpoint coordinates `w = (x, y) ∈ ℝ^{2d}` (PG-SP's `SegPair.wOf`), at a
  level `m` with `2^{-m} ≈ ξ^K`, `K = 3/β`, `β = G.unifBeta d`. On the lattice: PG-L44's `pair_expansion` (second
  conjunct, `α = 1/2`, `q = 2k`), the maxDev rate `m_{k} ≤ C ξ^{1/3}` (PF-RATE `maxDev_moment_rate`), `ω ≤ C ξ^{1/4}`
  and `|1 − ξQ| ≤ √(2d) ξ` give `‖E(x,y)‖_{2k} ≤ B ξ^{9/8}`; a union bound over the `≲ ξ^{-2dK}` lattice pairs costs
  `ξ^{-2dK/(2k)} ≤ ξ^{-1/16}` once `k ≥ 16 d K`.
* **Off the grid (deterministic, `pointwise_le`).** `ρ` by the Hölder constant on `B̄_{d(R+1)}` (HDC
  `n5_ofReal_metric_le_holder_mul`, bounded by `4^{m₀}` times G's Hölder growth, whose moments are PG-U's
  `uniform_scale_moments_all`); `r^α` by `|r^α − r'^α| ≤ 2M|r−r'|^{1/2}` (`α ∈ [1/2, 2]`); `L = Z(w) + |x−y|⟨g, φ_*⟩` with
  `Z = zLim` handled by dyadic chaining with level maxima of the increments (moments from PG-SP's `momentBound_kProc`)
  and `⟨g, φ_*⟩` by its Gaussian moments.
* **Combination.** Minkowski in `L^{2k}` for the five nonnegative terms, then Lyapunov down to `p`.

PF-SP3's Hölder/sup moments of `L` (listed as a dependency in the plan) are not used: chaining with level maxima of the
Kolmogorov process `zLim` replaces them.

## Inputs
`firstOrder_sup_Lp_of` takes PG-L44's planned `pair_expansion` (`PairExpansionStmt d`, with `mpNorm`/`omegaG`
written out) and PG-L42's two planned statements (`EuclidGoodEventStmt d`, `MaxDevMomentUniformStmt d`, from
`F/Lp/MaxDevRate.lean`) as named hypotheses. All three have landed and are discharged in this file
(`pairExpansionStmt_holds` via `G.pair_expansion` and `G.remainder_Lq`, `euclidGoodEventStmt_holds`,
`maxDevMomentUniformStmt_holds`), so `firstOrder_sup_Lp` is unconditional.

Lemmas copied from the (unlanded) PF-31 file `F/Lp/Prop31.lean` carry a prime (`omegaW_le`, `geodChoice'`, …).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.F.FOS

open QuantumZipper.KolmD QuantumZipper.KolmG

variable {n : ℕ}

/-! ## A. Dyadic chaining with level maxima (abstract) -/

/-- One dyadic step with a real bound `b` on the level-`(j+1)` increments (QuantumZipper's `consec_G` at
`θ = (b + ε)^{1/(j+1)}`, then `ε → 0`). -/
theorem consec_of_bound {f : (Fin n → ℝ) → ℝ} {R j : ℕ} {q : Fin n → ℝ} (hq : q ∈ boxD R) {b : ℝ}
    (hb : 0 ≤ b)
    (hg : ∀ a, InRangeD R (j + 1) a → ∀ i, |f (lptD (j + 1) (a + Pi.single i 1)) - f (lptD (j + 1) a)| ≤ b) :
    |f (rndD (j + 1) q) - f (rndD j q)| ≤ n * b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  set b' : ℝ := b + ε / (n + 1) with hb'
  have hεn : 0 < ε / (n + 1) := by positivity
  have hb'0 : 0 < b' := by positivity
  set θ : ℝ := b' ^ ((j + 1 : ℕ) : ℝ)⁻¹ with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hb'0 _
  have hθj : θ ^ (j + 1) = b' := Real.rpow_inv_natCast_pow hb'0.le (Nat.succ_ne_zero j)
  have h := consec_G (f := f) hθ0 hq (j := j) (fun a ha i => (hg a ha i).trans (by rw [hθj]; linarith))
  rw [hθj] at h
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hfrac : (n : ℝ) * (ε / (n + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hn1]; nlinarith
  calc |f (rndD (j + 1) q) - f (rndD j q)| ≤ n * b' := h
    _ = n * b + n * (ε / (n + 1)) := by rw [hb']; ring
    _ ≤ n * b + ε := by linarith

/-- The lattice indices of level `j` in the box `[-R, R]^n`. -/
def latS (R j : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-((R : ℤ) * 2 ^ j)) ((R : ℤ) * 2 ^ j)

theorem mem_latS {R j : ℕ} {a : Fin n → ℤ} : a ∈ latS R j ↔ InRangeD R j a := by
  simp only [latS, Fintype.mem_piFinset, Finset.mem_Icc, InRangeD, abs_le]

theorem card_latS_le (R j : ℕ) : ((latS (n := n) R j).card : ℝ) ≤ ((2 * R + 1 : ℝ) * 2 ^ j) ^ n := by
  have hA0 : (0 : ℤ) ≤ (R : ℤ) * 2 ^ j := by positivity
  rw [latS, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  have h1 : (0 : ℤ) ≤ (R : ℤ) * 2 ^ j + 1 - -((R : ℤ) * 2 ^ j) := by omega
  push_cast
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
  push_cast
  have ht : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hRj : (0 : ℝ) ≤ R * 2 ^ j := by positivity
  exact pow_le_pow_left₀ (by linarith) (by nlinarith) n

/-- The lattice step sites of level `j` (index and direction). -/
def latSite (R j : ℕ) : Finset ((Fin n → ℤ) × Fin n) := latS R j ×ˢ Finset.univ

/-- Increment at site `s`. -/
def siteInc (f : (Fin n → ℝ) → ℝ) (j : ℕ) (s : (Fin n → ℤ) × Fin n) : ℝ≥0∞ :=
  ENNReal.ofReal |f (lptD j (s.1 + Pi.single s.2 1)) - f (lptD j s.1)|

/-- The largest one-step increment of `f` at level `j` in the box `R` (a supremum over finitely many sites). -/
def incMax (f : (Fin n → ℝ) → ℝ) (R j : ℕ) : ℝ≥0∞ :=
  ⨆ s : latSite (n := n) R j, siteInc f j s

theorem le_incMax (f : (Fin n → ℝ) → ℝ) {R j : ℕ} {a : Fin n → ℤ} (ha : InRangeD R j a) (i : Fin n) :
    ENNReal.ofReal |f (lptD j (a + Pi.single i 1)) - f (lptD j a)| ≤ incMax f R j := by
  have hs : (a, i) ∈ latSite (n := n) R j := Finset.mem_product.2 ⟨mem_latS.2 ha, Finset.mem_univ _⟩
  exact le_iSup (fun s : latSite (n := n) R j => siteInc f j s) ⟨(a, i), hs⟩

theorem incMax_pow_le (f : (Fin n → ℝ) → ℝ) (R j : ℕ) {k : ℕ} (hk : k ≠ 0) :
    incMax f R j ^ k ≤ ∑ s ∈ latSite (n := n) R j, siteInc f j s ^ k := by
  unfold incMax
  rcases isEmpty_or_nonempty (latSite (n := n) R j) with he | hne
  · rw [iSup_of_empty, ENNReal.bot_eq_zero, zero_pow hk]; exact bot_le
  rw [ENNReal.iSup_pow]
  refine iSup_le fun s => ?_
  exact Finset.single_le_sum (f := fun s => siteInc f j s ^ k) (fun _ _ => bot_le) s.2

theorem incMax_ne_top (f : (Fin n → ℝ) → ℝ) (R j : ℕ) : incMax f R j ≠ ⊤ := by
  have h := incMax_pow_le f R j one_ne_zero
  simp only [pow_one] at h
  exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun s _ => ENNReal.ofReal_ne_top) h

/-- **Deterministic chaining**: for continuous `f` and `q` in the box,
`|f q - f (rndD m q)| ≤ n ∑_{i} M_{m+i+1}`. -/
theorem ofReal_abs_sub_rndD_le {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) {R : ℕ} {q : Fin n → ℝ}
    (hq : q ∈ boxD R) (m : ℕ) :
    ENNReal.ofReal |f q - f (rndD m q)| ≤ n * ∑' i : ℕ, incMax f R (m + i + 1) := by
  have step : ∀ j : ℕ, ENNReal.ofReal |f (rndD (j + 1) q) - f (rndD j q)| ≤ n * incMax f R (j + 1) := by
    intro j
    have hb := consec_of_bound (f := f) hq (j := j) ENNReal.toReal_nonneg (fun a ha i =>
      (ENNReal.ofReal_le_iff_le_toReal (incMax_ne_top f R (j + 1))).1 (le_incMax f ha i))
    calc ENNReal.ofReal |f (rndD (j + 1) q) - f (rndD j q)|
        ≤ ENNReal.ofReal (n * (incMax f R (j + 1)).toReal) := ENNReal.ofReal_le_ofReal hb
      _ = n * incMax f R (j + 1) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
          ENNReal.ofReal_toReal (incMax_ne_top f R (j + 1))]
  have hpart : ∀ N : ℕ, ENNReal.ofReal |f (rndD (m + N) q) - f (rndD m q)| ≤
      n * ∑ i ∈ Finset.range N, incMax f R (m + i + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      calc ENNReal.ofReal |f (rndD (m + (N + 1)) q) - f (rndD m q)|
          ≤ ENNReal.ofReal (|f (rndD (m + N + 1) q) - f (rndD (m + N) q)| +
              |f (rndD (m + N) q) - f (rndD m q)|) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← add_assoc]; exact abs_sub_le _ _ _
        _ = ENNReal.ofReal |f (rndD (m + N + 1) q) - f (rndD (m + N) q)| +
              ENNReal.ofReal |f (rndD (m + N) q) - f (rndD m q)| :=
            ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
        _ ≤ n * incMax f R (m + N + 1) + n * ∑ i ∈ Finset.range N, incMax f R (m + i + 1) :=
            add_le_add (step (m + N)) ih
        _ = n * ∑ i ∈ Finset.range (N + 1), incMax f R (m + i + 1) := by
            rw [Finset.sum_range_succ, mul_add, add_comm]
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal |f (rndD (m + N) q) - f (rndD m q)|) atTop
      (𝓝 (ENNReal.ofReal |f q - f (rndD m q)|)) := by
    have hr : Tendsto (fun N : ℕ => rndD (m + N) q) atTop (𝓝 q) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => norm_rndD_sub_le (m + N) q) ?_
      have h2 : Tendsto (fun N : ℕ => ((1 : ℝ) / 2) ^ (m + N)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) fun b => ⟨b, by omega⟩)
      simpa [one_div, inv_pow] using h2
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((((hf.tendsto q).comp hr).sub tendsto_const_nhds).abs)
  refine le_of_tendsto' hlim fun N => (hpart N).trans ?_
  gcongr
  exact ENNReal.sum_le_tsum _

/-- Weighted comparison of a series with its terms: `(∑ a)^k ≤ (∑ w)^k ∑ (a/w)^k`. -/
theorem tsum_pow_le (a w : ℕ → ℝ≥0∞) (hw0 : ∀ i, w i ≠ 0) (hwt : ∀ i, w i ≠ ⊤) (k : ℕ) :
    (∑' i, a i) ^ k ≤ (∑' i, w i) ^ k * ∑' i, (a i / w i) ^ k := by
  set S : ℝ≥0∞ := ⨆ i, a i / w i
  have h1 : ∀ i, a i ≤ w i * S := fun i => by
    calc a i = w i * (a i / w i) := (ENNReal.mul_div_cancel (hw0 i) (hwt i)).symm
      _ ≤ w i * S := by gcongr; exact le_iSup (fun i => a i / w i) i
  have h2 : ∑' i, a i ≤ (∑' i, w i) * S := by
    rw [← ENNReal.tsum_mul_right]; exact ENNReal.tsum_le_tsum h1
  have h3 : S ^ k ≤ ∑' i, (a i / w i) ^ k := by
    rw [ENNReal.iSup_pow]; exact iSup_le fun i => ENNReal.le_tsum (f := fun i => (a i / w i) ^ k) i
  calc (∑' i, a i) ^ k ≤ ((∑' i, w i) * S) ^ k := by gcongr
    _ = (∑' i, w i) ^ k * S ^ k := mul_pow _ _ _
    _ ≤ (∑' i, w i) ^ k * ∑' i, (a i / w i) ^ k := by gcongr

/-! ## B. Moments of the level maxima and of the chain sum -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem aemeasurable_siteInc {Z : (Fin n → ℝ) → Ω → ℝ} (hZ : ∀ q, AEMeasurable (Z q) P) (j : ℕ)
    (s : (Fin n → ℤ) × Fin n) : AEMeasurable (fun ω => siteInc (fun q => Z q ω) j s) P :=
  (continuous_abs.measurable.comp_aemeasurable ((hZ _).sub (hZ _))).ennreal_ofReal

theorem aemeasurable_incMax {Z : (Fin n → ℝ) → Ω → ℝ} (hZ : ∀ q, AEMeasurable (Z q) P) (R j : ℕ) :
    AEMeasurable (fun ω => incMax (fun q => Z q ω) R j) P :=
  AEMeasurable.iSup fun s => aemeasurable_siteInc hZ j s

theorem aemeasurable_chain {Z : (Fin n → ℝ) → Ω → ℝ} (hZ : ∀ q, AEMeasurable (Z q) P) (R m : ℕ) :
    AEMeasurable (fun ω => ∑' i : ℕ, incMax (fun q => Z q ω) R (m + i + 1)) P :=
  AEMeasurable.tsum fun _ => aemeasurable_incMax hZ R _

/-- `E M_j^{2k} ≤ n (2R+1)^n K (2^n 2^{-k})^j` from `E|Z_q - Z_q'|^{2k} ≤ K ‖q - q'‖^k` on the box `R + 1`. -/
theorem lintegral_incMax_pow_le {Z : (Fin n → ℝ) → Ω → ℝ} (hZ : ∀ q, AEMeasurable (Z q) P) {k R : ℕ}
    (hk : k ≠ 0) {K : ℝ} (hK : 0 ≤ K)
    (hmom : ∀ q ∈ boxD (d := n) (R + 1), ∀ q' ∈ boxD (d := n) (R + 1),
      ∫⁻ ω, ENNReal.ofReal (|Z q ω - Z q' ω| ^ (2 * k)) ∂P ≤ ENNReal.ofReal (K * ‖q - q'‖ ^ k)) (j : ℕ) :
    ∫⁻ ω, incMax (fun q => Z q ω) R j ^ (2 * k) ∂P ≤
      ENNReal.ofReal (n * (2 * R + 1) ^ n * K * ((2 : ℝ) ^ n * (1 / 2) ^ k) ^ j) := by
  have hk2 : 2 * k ≠ 0 := by omega
  have hsite : ∀ s ∈ latSite (n := n) R j,
      ∫⁻ ω, siteInc (fun q => Z q ω) j s ^ (2 * k) ∂P ≤ ENNReal.ofReal (K * ((1 / 2 : ℝ) ^ j) ^ k) := by
    intro s hs
    have ha : InRangeD R j s.1 := mem_latS.1 (Finset.mem_product.1 hs).1
    obtain ⟨h1, h2⟩ := lptD_mem_boxD ha s.2
    have hn := norm_lptD_step_le j s.1 s.2
    have e : ∀ ω, siteInc (fun q => Z q ω) j s ^ (2 * k) =
        ENNReal.ofReal (|Z (lptD j (s.1 + Pi.single s.2 1)) ω - Z (lptD j s.1) ω| ^ (2 * k)) := by
      intro ω
      rw [siteInc, ENNReal.ofReal_pow (abs_nonneg _)]
    simp_rw [e]
    refine (hmom _ h1 _ h2).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ k) hK
    simpa [one_div, inv_pow] using hn
  calc ∫⁻ ω, incMax (fun q => Z q ω) R j ^ (2 * k) ∂P
      ≤ ∫⁻ ω, ∑ s ∈ latSite (n := n) R j, siteInc (fun q => Z q ω) j s ^ (2 * k) ∂P :=
        lintegral_mono fun ω => incMax_pow_le _ R j hk2
    _ = ∑ s ∈ latSite (n := n) R j, ∫⁻ ω, siteInc (fun q => Z q ω) j s ^ (2 * k) ∂P :=
        lintegral_finsetSum' _ fun s _ => (aemeasurable_siteInc hZ j s).pow_const _
    _ ≤ ∑ _s ∈ latSite (n := n) R j, ENNReal.ofReal (K * ((1 / 2 : ℝ) ^ j) ^ k) := Finset.sum_le_sum hsite
    _ = ENNReal.ofReal ((latSite (n := n) R j).card * (K * ((1 / 2 : ℝ) ^ j) ^ k)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (n * (2 * R + 1) ^ n * K * ((2 : ℝ) ^ n * (1 / 2) ^ k) ^ j) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hc : ((latSite (n := n) R j).card : ℝ) = (latS (n := n) R j).card * n := by
          rw [latSite, Finset.card_product, Finset.card_univ, Fintype.card_fin]; push_cast; ring
        rw [hc]
        have hcard := card_latS_le (n := n) R j
        have hX : 0 ≤ K * ((1 / 2 : ℝ) ^ j) ^ k := by positivity
        have e2 : n * (2 * R + 1 : ℝ) ^ n * K * ((2 : ℝ) ^ n * (1 / 2) ^ k) ^ j =
            ((2 * R + 1 : ℝ) * 2 ^ j) ^ n * n * (K * ((1 / 2 : ℝ) ^ j) ^ k) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm n j, mul_comm k j]
          ring
        rw [e2]
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hn0) hX

/-- **Moment of the chain sum**: with `b = 2^n 2^{-k}` and `k ≥ n + 2`,
`E (∑_i M_{m+i+1})^{2k} ≤ C b^{m+1}`. -/
theorem lintegral_chain_pow_le {Z : (Fin n → ℝ) → Ω → ℝ} (hZ : ∀ q, AEMeasurable (Z q) P) {k R : ℕ}
    (hk : n + 2 ≤ k) {K : ℝ} (hK : 0 ≤ K)
    (hmom : ∀ q ∈ boxD (d := n) (R + 1), ∀ q' ∈ boxD (d := n) (R + 1),
      ∫⁻ ω, ENNReal.ofReal (|Z q ω - Z q' ω| ^ (2 * k)) ∂P ≤ ENNReal.ofReal (K * ‖q - q'‖ ^ k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∫⁻ ω, (∑' i : ℕ, incMax (fun q => Z q ω) R (m + i + 1)) ^ (2 * k) ∂P ≤
      ENNReal.ofReal (C * ((2 : ℝ) ^ n * (1 / 2) ^ k) ^ (m + 1)) := by
  set b : ℝ := (2 : ℝ) ^ n * (1 / 2) ^ k with hbdef
  have hb0 : 0 < b := by positivity
  have hb1 : b < 1 := by
    have e : b = (1 / 2) ^ (k - n) := by
      rw [hbdef, show k = (k - n) + n by omega, pow_add]
      rw [show k - n + n - n = k - n by omega]
      have h2 : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
      linear_combination ((1 / 2 : ℝ) ^ (k - n)) * h2
    rw [e]; exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hk0 : k ≠ 0 := by omega
  set A : ℝ := n * (2 * R + 1) ^ n * K with hA
  have hA0 : 0 ≤ A := by positivity
  set t : ℝ := b ^ (1 / (4 * k : ℝ)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hb0 _
  have ht1 : t < 1 := Real.rpow_lt_one hb0.le hb1 (by positivity)
  set u : ℝ := Real.sqrt b with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : u < 1 := by rw [hu, Real.sqrt_lt' one_pos]; simpa using hb1
  have htu : ∀ i : ℕ, (t ^ i) ^ (2 * k) = u ^ i := by
    intro i
    rw [← pow_mul, ht, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le, hu, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast _ i, ← Real.rpow_mul hb0.le]
    congr 1
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    push_cast; field_simp; ring
  have hbu : b = u ^ 2 := by rw [hu, Real.sq_sqrt hb0.le]
  refine ⟨(1 / (1 - t)) ^ (2 * k) * (A / (1 - u)), by
    have : 0 < 1 - t := by linarith
    have : 0 < 1 - u := by linarith
    positivity, fun m => ?_⟩
  set w : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (t ^ i) with hw
  have hw0 : ∀ i, w i ≠ 0 := fun i => by
    simp only [hw, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hwt : ∀ i, w i ≠ ⊤ := fun i => ENNReal.ofReal_ne_top
  have hsw : ∑' i, w i = ENNReal.ofReal (1 / (1 - t)) := by
    rw [hw, ← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
      (summable_geometric_of_lt_one ht0.le ht1), tsum_geometric_of_lt_one ht0.le ht1, one_div]
  have hu0' : 0 < u := Real.sqrt_pos.2 hb0
  have hlev : ∀ i : ℕ, ∫⁻ ω, (incMax (fun q => Z q ω) R (m + i + 1) / w i) ^ (2 * k) ∂P ≤
      ENNReal.ofReal (A * b ^ (m + 1) * u ^ i) := by
    intro i
    have e : ∀ ω, (incMax (fun q => Z q ω) R (m + i + 1) / w i) ^ (2 * k) =
        incMax (fun q => Z q ω) R (m + i + 1) ^ (2 * k) * ((w i) ^ (2 * k))⁻¹ := fun ω => by
      rw [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
    simp_rw [e]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (pow_ne_zero _ (hw0 i)))]
    have h1 := lintegral_incMax_pow_le hZ hk0 hK hmom (m + i + 1)
    have hwp : w i ^ (2 * k) = ENNReal.ofReal (u ^ i) := by
      simp only [hw]; rw [← ENNReal.ofReal_pow (by positivity), htu]
    rw [hwp]
    calc _ ≤ ENNReal.ofReal (A * b ^ (m + i + 1)) * (ENNReal.ofReal (u ^ i))⁻¹ := by gcongr
      _ = ENNReal.ofReal (A * b ^ (m + 1) * u ^ i) := by
        rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        rw [hbu]
        field_simp
        ring
  have hmeas : ∀ i : ℕ, AEMeasurable (fun ω => (incMax (fun q => Z q ω) R (m + i + 1) / w i) ^ (2 * k)) P :=
    fun i => ((aemeasurable_incMax hZ R _).div_const _).pow_const _
  calc ∫⁻ ω, (∑' i : ℕ, incMax (fun q => Z q ω) R (m + i + 1)) ^ (2 * k) ∂P
      ≤ ∫⁻ ω, (∑' i, w i) ^ (2 * k) * ∑' i, (incMax (fun q => Z q ω) R (m + i + 1) / w i) ^ (2 * k) ∂P :=
        lintegral_mono fun ω => tsum_pow_le (fun i => incMax (fun q => Z q ω) R (m + i + 1)) w hw0 hwt (2 * k)
    _ = (∑' i, w i) ^ (2 * k) * ∑' i, ∫⁻ ω, (incMax (fun q => Z q ω) R (m + i + 1) / w i) ^ (2 * k) ∂P := by
        rw [lintegral_const_mul' _ _ (by rw [hsw]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
          lintegral_tsum hmeas]
    _ ≤ ENNReal.ofReal (1 / (1 - t)) ^ (2 * k) * ∑' i : ℕ, ENNReal.ofReal (A * b ^ (m + 1) * u ^ i) := by
        rw [hsw]; gcongr with i; exact hlev i
    _ = ENNReal.ofReal ((1 / (1 - t)) ^ (2 * k) * (A / (1 - u)) * b ^ (m + 1)) := by
        have h1t : 0 < 1 - t := by linarith
        have h1u : 0 < 1 - u := by linarith
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
            ((summable_geometric_of_lt_one hu0 hu1).mul_left _),
          tsum_mul_left, tsum_geometric_of_lt_one hu0 hu1, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

end Moments

/-! ## C. The segment-pairing process in endpoint coordinates -/

section Process

open HigherDimLQGMetric SegPair
open HigherDimLFPP (Rd e₁)

variable {d : ℕ}

/-- `Z(w) = |x - y| (H(x, y) - ⟨g, φ_*⟩)` at `x = wX w`, `y = wY w` (PG-SP's `zLim`). -/
def zW (g : DistRd d) (w : Fin (d + d) → ℝ) : ℝ := zLim g (wX w) (wY w)

theorem segLenPairing_eq_zLim (g : DistRd d) (x y : Rd d) :
    segLenPairing g x y = zLim g x y + dist x y * g (refTest d) := by
  simp only [segLenPairing, zLim]; ring

theorem cons_zero_mem_boxD {R : ℕ} {w : Fin (d + d) → ℝ} (hw : w ∈ boxD (d := d + d) R) :
    (Fin.cons 0 w : Fin (d + d + 1) → ℝ) ∈ boxD (d := d + d + 1) R := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · rw [Fin.cons_succ]; exact hw j

theorem norm_cons_zero_sub_le (w w' : Fin (d + d) → ℝ) :
    ‖(Fin.cons 0 w : Fin (d + d + 1) → ℝ) - Fin.cons 0 w'‖ ≤ ‖w - w'‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp only [Pi.sub_apply, Fin.cons_succ]
    exact norm_le_pi_norm (w - w') j

/-- `‖e₁‖ = 1` (copy of `SmallParameterAllDim.FaceMedian.norm_e₁`). -/
theorem norm_e₁' (hd : 1 ≤ d) : ‖e₁ d‖ = 1 := by
  have : ‖e₁ d‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp [e₁]
    · intro b _ hb
      have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
      simp [e₁, this]
    · simp
  nlinarith [norm_nonneg (e₁ d)]

variable (hd : 2 ≤ d)
include hd

theorem isWholeSpaceLGF_id : IsWholeSpaceLGF (id : DistRd d → DistRd d) (normLGFLaw d) :=
  (normLGFLaw_spec_holds d hd).2.1.1

theorem aemeasurable_zW (w : Fin (d + d) → ℝ) : AEMeasurable (fun g : DistRd d => zW g w) (normLGFLaw d) := by
  have := (normLGFLaw_spec_holds d hd).1
  have h := aemeasurable_kProc (P := normLGFLaw d) hd (isWholeSpaceLGF_id hd) (Fin.cons 0 w)
  refine h.congr (ae_of_all _ fun g => ?_)
  simp only [kProc_cons_zero, zW, id]

theorem zW_moment (k R : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ boxD (d := d + d) (R + 1), ∀ w' ∈ boxD (d := d + d) (R + 1),
    ∫⁻ g, ENNReal.ofReal (|zW g w - zW g w'| ^ (2 * k)) ∂(normLGFLaw d) ≤ ENNReal.ofReal (K * ‖w - w'‖ ^ k) := by
  have := (normLGFLaw_spec_holds d hd).1
  obtain ⟨K, hK0, hK⟩ := momentBound_kProc (P := normLGFLaw d) hd (isWholeSpaceLGF_id hd) k (R + 1)
  refine ⟨K, hK0, fun w hw w' hw' => ?_⟩
  have h := hK _ (cons_zero_mem_boxD hw) _ (cons_zero_mem_boxD hw')
  simp only [kProc_cons_zero, id] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hK0))
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_cons_zero_sub_le w w') k

theorem ae_continuous_zW : ∀ᵐ g ∂(normLGFLaw d), Continuous (fun w : Fin (d + d) → ℝ => zW g w) := by
  have := (normLGFLaw_spec_holds d hd).1
  filter_upwards [(ae_continuous_segLenPairing (P := normLGFLaw d) hd (isWholeSpaceLGF_id hd))] with g hg
  have e : (fun w : Fin (d + d) → ℝ => zW g w) = fun w =>
      segLenPairing g (wX w) (wY w) - dist (wX w) (wY w) * g (refTest d) := by
    funext w; simp only [zW, id] at *; rw [segLenPairing_eq_zLim]; ring
  rw [e]
  have h1 := hg.1.comp (continuous_wX.prodMk continuous_wY)
  exact h1.sub ((continuous_wX.dist continuous_wY).mul continuous_const)

/-- The level-sum moment for `zW` (section B with `n = 2d`, `k ≥ 2d + 2`). -/
theorem zW_chain_moment {k : ℕ} (hk : d + d + 2 ≤ k) (R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∫⁻ g, (∑' i : ℕ, incMax (fun w => zW g w) R (m + i + 1)) ^ (2 * k) ∂(normLGFLaw d) ≤
      ENNReal.ofReal (C * ((2 : ℝ) ^ (d + d) * (1 / 2) ^ k) ^ (m + 1)) := by
  obtain ⟨K, hK0, hK⟩ := zW_moment hd k R
  exact lintegral_chain_pow_le (aemeasurable_zW hd) hk hK0 hK

/-- Moments of the reference pairing `⟨g, φ_*⟩` (`= H(0, e₁) - Z(0, e₁)`; `H(0, e₁)` is Gaussian, F's (1.11)). -/
theorem refTest_moment {k : ℕ} (hk : k ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧
    ∫⁻ g, ENNReal.ofReal (|g (refTest d)| ^ (2 * k)) ∂(normLGFLaw d) ≤ ENNReal.ofReal C := by
  have := (normLGFLaw_spec_holds d hd).1
  have hid : IsNormalizedLGF (id : DistRd d → DistRd d) (normLGFLaw d) := (normLGFLaw_spec_holds d hd).2.1
  set w₁ : Fin (d + d) → ℝ := wOf 0 (e₁ d) with hw₁
  set w₀ : Fin (d + d) → ℝ := wOf 0 0 with hw₀
  have he1 : ‖e₁ d‖ = 1 := norm_e₁' (by omega)
  have hgref : ∀ g : DistRd d, g (refTest d) = segPairing g 0 (e₁ d) - zW g w₁ := by
    intro g
    simp only [zW, hw₁, wX_wOf, wY_wOf, zLim, dist_zero_left, he1, one_mul]
    ring
  have hz0 : ∀ g : DistRd d, zW g w₀ = 0 := by
    intro g; simp only [zW, hw₀, wX_wOf, wY_wOf, zLim, dist_self, zero_mul]
  have hbox : ∀ w : Fin (d + d) → ℝ, w = w₀ ∨ w = w₁ → w ∈ boxD (d := d + d) (0 + 1) := by
    intro w hw j
    rcases hw with rfl | rfl
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [hw₀, wOf, Fin.append_left]; simp
      · simp only [hw₀, wOf, Fin.append_right]; simp
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp [hw₁, wOf]
      · simp only [hw₁, wOf, Fin.append_right]
        have := PiLp.norm_apply_le (e₁ d) i
        rw [Real.norm_eq_abs, he1] at this
        push_cast; linarith
  obtain ⟨K, hK0, hK⟩ := zW_moment hd k 0
  have hZm := hK w₁ (hbox _ (Or.inr rfl)) w₀ (hbox _ (Or.inl rfl))
  simp only [hz0, sub_zero] at hZm
  -- the Gaussian part
  have hG := (FLaw.hasGaussianLaw_segPairing hd hid).1
  have hmem : MemLp (fun g : DistRd d => segPairing g 0 (e₁ d)) ((2 * k : ℕ) : ℝ≥0∞) (normLGFLaw d) :=
    hG.memLp (ENNReal.natCast_ne_top _)
  have hfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by exact_mod_cast (by omega : 2 * k ≠ 0))
    (ENNReal.natCast_ne_top _) hmem.eLpNorm_lt_top
  have e1 : ∀ g : DistRd d, ‖segPairing (id g) 0 (e₁ d)‖ₑ ^ (((2 * k : ℕ) : ℝ≥0∞).toReal) =
      ENNReal.ofReal (|segPairing g 0 (e₁ d)| ^ (2 * k)) := by
    intro g
    rw [Real.enorm_eq_ofReal_abs, ENNReal.toReal_natCast, ENNReal.rpow_natCast,
      ENNReal.ofReal_pow (abs_nonneg _)]
    rfl
  simp only [id] at e1
  simp_rw [e1] at hfin
  set CS : ℝ := (∫⁻ g, ENNReal.ofReal (|segPairing g 0 (e₁ d)| ^ (2 * k)) ∂(normLGFLaw d)).toReal
  have hCS : ∫⁻ g, ENNReal.ofReal (|segPairing g 0 (e₁ d)| ^ (2 * k)) ∂(normLGFLaw d) = ENNReal.ofReal CS :=
    (ENNReal.ofReal_toReal hfin.ne).symm
  refine ⟨2 ^ (2 * k) * (CS + K * ‖w₁ - w₀‖ ^ k), by positivity, ?_⟩
  have hpt : ∀ g : DistRd d, |g (refTest d)| ^ (2 * k) ≤
      2 ^ (2 * k) * (|segPairing g 0 (e₁ d)| ^ (2 * k) + |zW g w₁| ^ (2 * k)) := by
    intro g
    rw [hgref g]
    set a := |segPairing g 0 (e₁ d)|
    set b := |zW g w₁|
    have ha : 0 ≤ a := abs_nonneg _
    have hb : 0 ≤ b := abs_nonneg _
    calc |segPairing g 0 (e₁ d) - zW g w₁| ^ (2 * k) ≤ (2 * max a b) ^ (2 * k) := by
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
          have := abs_sub (segPairing g 0 (e₁ d)) (zW g w₁)
          linarith [le_max_left a b, le_max_right a b]
      _ = 2 ^ (2 * k) * max a b ^ (2 * k) := mul_pow _ _ _
      _ ≤ 2 ^ (2 * k) * (a ^ (2 * k) + b ^ (2 * k)) := by
          gcongr
          rcases le_total a b with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg ha (2 * k)]
          · rw [max_eq_left h]; linarith [pow_nonneg hb (2 * k)]
  have hmeasS : AEMeasurable (fun g : DistRd d => ENNReal.ofReal (|segPairing g 0 (e₁ d)| ^ (2 * k)))
      (normLGFLaw d) :=
    ((continuous_abs.measurable.comp_aemeasurable hG.aemeasurable).pow_const _).ennreal_ofReal
  calc ∫⁻ g, ENNReal.ofReal (|g (refTest d)| ^ (2 * k)) ∂(normLGFLaw d)
      ≤ ∫⁻ g, ENNReal.ofReal (2 ^ (2 * k)) * (ENNReal.ofReal (|segPairing g 0 (e₁ d)| ^ (2 * k)) +
          ENNReal.ofReal (|zW g w₁| ^ (2 * k))) ∂(normLGFLaw d) := by
        refine lintegral_mono fun g => ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt g)
    _ = ENNReal.ofReal (2 ^ (2 * k)) * (ENNReal.ofReal CS +
          ∫⁻ g, ENNReal.ofReal (|zW g w₁| ^ (2 * k)) ∂(normLGFLaw d)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hmeasS, hCS]
    _ ≤ ENNReal.ofReal (2 ^ (2 * k)) * (ENNReal.ofReal CS + ENNReal.ofReal (K * ‖w₁ - w₀‖ ^ k)) := by
        gcongr
    _ = ENNReal.ofReal (2 ^ (2 * k) * (CS + K * ‖w₁ - w₀‖ ^ k)) := by
        rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity)]

end Process

/-! ## E. The deterministic comparison with the grid -/

section Deterministic

/-- `|r^α - r'^α| ≤ 2M |r - r'|^{1/2}` for `α ∈ [1/2, 2]`, `r, r' ∈ [0, M]`, `M ≥ 1`, `|r - r'| ≤ 1`. -/
theorem abs_rpow_sub_rpow_le {α r r' M : ℝ} (hα1 : 1 / 2 ≤ α) (hα2 : α ≤ 2) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hrM : r ≤ M) (hr'M : r' ≤ M) (hM : 1 ≤ M) (ht : |r - r'| ≤ 1) :
    |r ^ α - r' ^ α| ≤ 2 * M * |r - r'| ^ (1 / 2 : ℝ) := by
  wlog h : r' ≤ r generalizing r r'
  · have := this hr' hr hr'M hrM (by rwa [abs_sub_comm]) (le_of_not_ge h)
    rwa [abs_sub_comm, abs_sub_comm r'] at this
  set t := r - r' with htdef
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 := by rwa [abs_of_nonneg ht0] at ht
  rw [abs_of_nonneg ht0]
  have hα0 : 0 ≤ α := by linarith
  have hmono : r' ^ α ≤ r ^ α := Real.rpow_le_rpow hr' h hα0
  rw [abs_of_nonneg (by linarith)]
  have hhalf : t ≤ t ^ (1 / 2 : ℝ) := by
    calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ t ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' ht0 ht1 (by norm_num) (by norm_num)
  have hth0 : 0 ≤ t ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht0 _
  rcases le_total α 1 with hα | hα
  · -- subadditivity of `t ↦ t^α`
    have hsub : r ^ α ≤ r' ^ α + t ^ α := by
      have h1 := NNReal.rpow_add_le_add_rpow (r'.toNNReal) (t.toNNReal) hα0 hα
      have h2 : ((r'.toNNReal + t.toNNReal : NNReal) : ℝ) = r := by
        push_cast; rw [Real.coe_toNNReal _ hr', Real.coe_toNNReal _ ht0]; ring
      have h3 := NNReal.coe_le_coe.2 h1
      push_cast at h3
      rwa [Real.coe_toNNReal _ hr', Real.coe_toNNReal _ ht0, show r' + t = r by ring] at h3
    have htα : t ^ α ≤ t ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' ht0 ht1 (by norm_num) hα1
    nlinarith
  · -- Bernoulli
    rcases hr.eq_or_lt with hr0 | hr0
    · have : r' = 0 := le_antisymm (hr0 ▸ h) hr'
      rw [← hr0, this, sub_self]; nlinarith
    have hs : -1 ≤ -(t / r) := by
      rw [neg_le_neg_iff, div_le_one hr0]; linarith
    have hB := one_add_mul_self_le_rpow_one_add hs hα
    have e1 : 1 + -(t / r) = r' / r := by field_simp; ring
    rw [e1, Real.div_rpow hr' hr0.le] at hB
    have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr0 α
    have hB' : r ^ α * (1 + α * -(t / r)) ≤ r' ^ α := by
      rw [le_div_iff₀ hrα] at hB; linarith
    have hpow : r ^ α * (t / r) = r ^ (α - 1) * t := by
      rw [Real.rpow_sub_one hr0.ne']; field_simp
    have hra : r ^ (α - 1) ≤ M := by
      calc r ^ (α - 1) ≤ M ^ (α - 1) := Real.rpow_le_rpow hr hrM (by linarith)
        _ ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by linarith)
        _ = M := Real.rpow_one M
    have hra0 : 0 ≤ r ^ (α - 1) := Real.rpow_nonneg hr _
    have key : r ^ α - r' ^ α ≤ α * (r ^ (α - 1) * t) := by nlinarith
    calc r ^ α - r' ^ α ≤ α * (r ^ (α - 1) * t) := key
      _ ≤ 2 * (M * t ^ (1 / 2 : ℝ)) := by
          apply mul_le_mul hα2 _ (by positivity) (by norm_num)
          exact mul_le_mul hra hhalf ht0 (by linarith)
      _ = 2 * M * t ^ (1 / 2 : ℝ) := by ring

end Deterministic

section Grid

open HigherDimLQGMetric HigherDimLQGContinuity SegPair
open HigherDimLFPP (Rd e₁)

variable {d : ℕ}

theorem wOf_wX_wY (w : Fin (d + d) → ℝ) : wOf (wX w) (wY w) = w := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [wOf, wX, Fin.append_left]
  · simp only [wOf, wY, Fin.append_right]

theorem norm_wX_sub_le (w w' : Fin (d + d) → ℝ) : ‖wX w - wX w'‖ ≤ d * ‖w - w'‖ := by
  have e : wX w - wX w' = WithLp.toLp 2 fun i : Fin d => (w - w') (Fin.castAdd d i) := by
    rw [wX, wX, ← WithLp.toLp_sub]; rfl
  rw [e]
  refine (norm_toLp_le' _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (w - w') _

theorem norm_wY_sub_le (w w' : Fin (d + d) → ℝ) : ‖wY w - wY w'‖ ≤ d * ‖w - w'‖ := by
  have e : wY w - wY w' = WithLp.toLp 2 fun i : Fin d => (w - w') (Fin.natAdd d i) := by
    rw [wY, wY, ← WithLp.toLp_sub]; rfl
  rw [e]
  refine (norm_toLp_le' _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (w - w') _

theorem norm_le_of_mem_boxD {n R : ℕ} {w : Fin n → ℝ} (hw : w ∈ boxD R) : ‖w‖ ≤ R :=
  (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)).2 fun i => by rw [Real.norm_eq_abs]; exact hw i

theorem norm_wX_le {R : ℕ} {w : Fin (d + d) → ℝ} (hw : w ∈ boxD R) : ‖wX w‖ ≤ d * R := by
  have := norm_wX_sub_le w 0
  have e : wX (0 : Fin (d + d) → ℝ) = 0 := by simp [wX]; rfl
  rw [e, sub_zero, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left (norm_le_of_mem_boxD hw) (Nat.cast_nonneg d))

theorem norm_wY_le {R : ℕ} {w : Fin (d + d) → ℝ} (hw : w ∈ boxD R) : ‖wY w‖ ≤ d * R := by
  have := norm_wY_sub_le w 0
  have e : wY (0 : Fin (d + d) → ℝ) = 0 := by simp [wY]; rfl
  rw [e, sub_zero, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left (norm_le_of_mem_boxD hw) (Nat.cast_nonneg d))

theorem wOf_mem_boxD {R : ℕ} {x y : Rd d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) : wOf x y ∈ boxD (d := d + d) R := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [wOf, Fin.append_left]
    have := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at this; exact this.trans hx
  · simp only [wOf, Fin.append_right]
    have := PiLp.norm_apply_le y i
    rw [Real.norm_eq_abs] at this; exact this.trans hy

theorem lptD_mem_boxD' {n R j : ℕ} {a : Fin n → ℤ} (ha : InRangeD R j a) : lptD j a ∈ boxD R := by
  intro i
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  simp only [lptD]
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, ← Int.cast_abs]
  exact_mod_cast ha i

/-- The grid maximum of the first-order error. -/
def gridErr (ρ : ContMetric d) (L : Rd d → Rd d → ℝ) (ξ α : ℝ) (R m : ℕ) : ℝ≥0∞ :=
  ⨆ a : latS (n := d + d) R m, ENNReal.ofReal |ρ.1 (wX (lptD m (a : Fin (d + d) → ℤ)), wY (lptD m (a : Fin (d + d) → ℤ))) -
    ‖wX (lptD m (a : Fin (d + d) → ℤ)) - wY (lptD m (a : Fin (d + d) → ℤ))‖ ^ α -
    ξ * L (wX (lptD m (a : Fin (d + d) → ℤ))) (wY (lptD m (a : Fin (d + d) → ℤ)))|

/-- **The pathwise comparison with the grid** (deterministic): for `x, y ∈ B̄_{R}` (`R ≤ Rn`), with
`L(x, y) = Z(w) + |x - y| c` for a continuous `Z` of the endpoint coordinates `w = (x, y)`. -/
theorem pointwise_le (hd : 1 ≤ d) (ρ : ContMetric d) {zf : (Fin (d + d) → ℝ) → ℝ} (hzf : Continuous zf) {L : Rd d → Rd d → ℝ}
    {c : ℝ} (hL : ∀ x y, L x y = zf (wOf x y) + dist x y * c) {ξ α β : ℝ} (hξ : 0 ≤ ξ) (hα1 : 1 / 2 ≤ α)
    (hα2 : α ≤ 2) (hβ : 0 < β) {Rn m : ℕ} (hRn : 1 ≤ Rn) (hm : 2 * d * (1 / 2 : ℝ) ^ m ≤ 1)
    {x y : Rd d} (hx : ‖x‖ ≤ Rn) (hy : ‖y‖ ≤ Rn) :
    ENNReal.ofReal |ρ.1 (x, y) - ‖x - y‖ ^ α - ξ * L x y| ≤
      gridErr ρ L ξ α Rn m +
      2 * holderConstRd ρ.1 (Metric.closedBall 0 (d * (Rn + 1))) β * ENNReal.ofReal ((d * (1 / 2 : ℝ) ^ m) ^ β) +
      ENNReal.ofReal ξ * (((d + d : ℕ) : ℝ≥0∞) * ∑' i : ℕ, incMax zf Rn (m + i + 1)) +
      ENNReal.ofReal (ξ * (2 * d * (1 / 2 : ℝ) ^ m) * |c|) +
      ENNReal.ofReal (2 * (2 * d * (Rn + 1)) * (2 * d * (1 / 2 : ℝ) ^ m) ^ (1 / 2 : ℝ)) := by
  set w := wOf x y with hw
  have hwb : w ∈ boxD (d := d + d) Rn := wOf_mem_boxD hx hy
  set a₀ := flr m w with ha₀
  have ha₀R : InRangeD Rn m a₀ := inRange_flr hwb m
  set w' := rndD m w with hw'
  have hw'eq : w' = lptD m a₀ := rfl
  have hw'b : w' ∈ boxD (d := d + d) Rn := lptD_mem_boxD' ha₀R
  set x' := wX w'
  set y' := wY w'
  have hxw : wX w = x := wX_wOf x y
  have hyw : wY w = y := wY_wOf x y
  have hdel : ‖w - w'‖ ≤ (1 / 2 : ℝ) ^ m := by
    rw [norm_sub_rev]; simpa [one_div, inv_pow] using norm_rndD_sub_le m w
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set δ : ℝ := d * (1 / 2 : ℝ) ^ m with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hxx : ‖x - x'‖ ≤ δ := by
    rw [← hxw]; exact (norm_wX_sub_le w w').trans (mul_le_mul_of_nonneg_left hdel hd0)
  have hyy : ‖y - y'‖ ≤ δ := by
    rw [← hyw]; exact (norm_wY_sub_le w w').trans (mul_le_mul_of_nonneg_left hdel hd0)
  have hRn' : (1 : ℝ) ≤ Rn := by exact_mod_cast hRn
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx'n : ‖x'‖ ≤ d * Rn := norm_wX_le hw'b
  have hy'n : ‖y'‖ ≤ d * Rn := norm_wY_le hw'b
  set K : Set (Rd d) := Metric.closedBall 0 (d * (Rn + 1))
  have hxK : x ∈ K := by rw [mem_closedBall_zero_iff]; nlinarith
  have hyK : y ∈ K := by rw [mem_closedBall_zero_iff]; nlinarith
  have hx'K : x' ∈ K := by rw [mem_closedBall_zero_iff]; nlinarith
  have hy'K : y' ∈ K := by rw [mem_closedBall_zero_iff]; nlinarith
  -- the four real comparisons
  have hρ : |ρ.1 (x, y) - ρ.1 (x', y')| ≤ ρ.1 (x, x') + ρ.1 (y, y') := by
    have h1 := ρ.apply_triangle x x' y
    have h2 := ρ.apply_triangle x' y' y
    have h3 := ρ.apply_triangle x' x y'
    have h4 := ρ.apply_triangle x y y'
    have c1 := ρ.apply_comm y' y
    have c2 := ρ.apply_comm x' x
    rw [abs_le]; constructor <;> linarith
  have hr : |‖x - y‖ - ‖x' - y'‖| ≤ 2 * δ := by
    have := abs_norm_sub_norm_le (x - y) (x' - y')
    have e : x - y - (x' - y') = (x - x') - (y - y') := by abel
    rw [e] at this
    exact this.trans ((norm_sub_le _ _).trans (by linarith))
  have hrα : |‖x - y‖ ^ α - ‖x' - y'‖ ^ α| ≤ 2 * (2 * d * (Rn + 1)) * (2 * δ) ^ (1 / 2 : ℝ) := by
    have hM : (1 : ℝ) ≤ 2 * d * (Rn + 1) := by nlinarith
    have hxy : ‖x - y‖ ≤ 2 * d * (Rn + 1) := (norm_sub_le x y).trans (by nlinarith)
    have hxy' : ‖x' - y'‖ ≤ 2 * d * (Rn + 1) := (norm_sub_le x' y').trans (by nlinarith)
    have h2δ : 2 * δ ≤ 1 := by rw [hδ]; linarith
    refine (abs_rpow_sub_rpow_le hα1 hα2 (norm_nonneg _) (norm_nonneg _) hxy hxy' hM (hr.trans h2δ)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hr (by norm_num)) (by positivity)
  have hdist : |dist x y - dist x' y'| ≤ 2 * δ := by
    rw [dist_eq_norm, dist_eq_norm]; exact hr
  have hLd : L x y - L x' y' = (zf w - zf w') + (dist x y - dist x' y') * c := by
    rw [hL, hL, hw, wOf_wX_wY]; ring
  have hLabs : |L x y - L x' y'| ≤ |zf w - zf w'| + 2 * δ * |c| := by
    rw [hLd]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hdist (abs_nonneg _)
  have hreal : |ρ.1 (x, y) - ‖x - y‖ ^ α - ξ * L x y| ≤
      |ρ.1 (x', y') - ‖x' - y'‖ ^ α - ξ * L x' y'| + (ρ.1 (x, x') + ρ.1 (y, y')) +
        ξ * |zf w - zf w'| + ξ * (2 * δ) * |c| + 2 * (2 * d * (Rn + 1)) * (2 * δ) ^ (1 / 2 : ℝ) := by
    have e : ρ.1 (x, y) - ‖x - y‖ ^ α - ξ * L x y =
        (ρ.1 (x', y') - ‖x' - y'‖ ^ α - ξ * L x' y') + (ρ.1 (x, y) - ρ.1 (x', y')) -
          ξ * (L x y - L x' y') - (‖x - y‖ ^ α - ‖x' - y'‖ ^ α) := by ring
    rw [e]
    have hξL : |ξ * (L x y - L x' y')| ≤ ξ * |zf w - zf w'| + ξ * (2 * δ) * |c| := by
      rw [abs_mul, abs_of_nonneg hξ]
      nlinarith [mul_le_mul_of_nonneg_left hLabs hξ]
    have a1 := le_abs_self (ρ.1 (x', y') - ‖x' - y'‖ ^ α - ξ * L x' y')
    have a2 := neg_abs_le (ρ.1 (x', y') - ‖x' - y'‖ ^ α - ξ * L x' y')
    have b1 := le_abs_self (ρ.1 (x, y) - ρ.1 (x', y'))
    have b2 := neg_abs_le (ρ.1 (x, y) - ρ.1 (x', y'))
    have c1 := le_abs_self (ξ * (L x y - L x' y'))
    have c2 := neg_abs_le (ξ * (L x y - L x' y'))
    have d1 := le_abs_self (‖x - y‖ ^ α - ‖x' - y'‖ ^ α)
    have d2 := neg_abs_le (‖x - y‖ ^ α - ‖x' - y'‖ ^ α)
    rw [abs_le]; constructor <;> linarith [hρ, hξL, hrα]
  -- to `ℝ≥0∞`
  have hgrid : ENNReal.ofReal |ρ.1 (x', y') - ‖x' - y'‖ ^ α - ξ * L x' y'| ≤ gridErr ρ L ξ α Rn m := by
    have hmem : a₀ ∈ latS (n := d + d) Rn m := mem_latS.2 ha₀R
    exact le_iSup (fun a : latS (n := d + d) Rn m => ENNReal.ofReal
      |ρ.1 (wX (lptD m (a : Fin (d + d) → ℤ)), wY (lptD m (a : Fin (d + d) → ℤ))) -
        ‖wX (lptD m (a : Fin (d + d) → ℤ)) - wY (lptD m (a : Fin (d + d) → ℤ))‖ ^ α -
        ξ * L (wX (lptD m (a : Fin (d + d) → ℤ))) (wY (lptD m (a : Fin (d + d) → ℤ)))|) ⟨a₀, hmem⟩
  have hhol : ENNReal.ofReal (ρ.1 (x, x') + ρ.1 (y, y')) ≤
      2 * holderConstRd ρ.1 K β * ENNReal.ofReal (δ ^ β) := by
    rw [ENNReal.ofReal_add (ρ.nonneg _ _) (ρ.nonneg _ _), two_mul, add_mul]
    have h1 := n5_ofReal_metric_le_holder_mul ρ hβ hxK hx'K
    have h2 := n5_ofReal_metric_le_holder_mul ρ hβ hyK hy'K
    have p1 : ENNReal.ofReal (‖x - x'‖ ^ β) ≤ ENNReal.ofReal (δ ^ β) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hxx hβ.le)
    have p2 : ENNReal.ofReal (‖y - y'‖ ^ β) ≤ ENNReal.ofReal (δ ^ β) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hyy hβ.le)
    exact add_le_add (h1.trans (by gcongr)) (h2.trans (by gcongr))
  have hchain : ENNReal.ofReal (ξ * |zf w - zf w'|) ≤
      ENNReal.ofReal ξ * (((d + d : ℕ) : ℝ≥0∞) * ∑' i : ℕ, incMax zf Rn (m + i + 1)) := by
    rw [ENNReal.ofReal_mul hξ]
    gcongr
    exact ofReal_abs_sub_rndD_le hzf hwb m
  have h2δ : 2 * δ = 2 * d * (1 / 2 : ℝ) ^ m := by rw [hδ]; ring
  calc ENNReal.ofReal |ρ.1 (x, y) - ‖x - y‖ ^ α - ξ * L x y|
      ≤ ENNReal.ofReal (|ρ.1 (x', y') - ‖x' - y'‖ ^ α - ξ * L x' y'| + (ρ.1 (x, x') + ρ.1 (y, y')) +
        ξ * |zf w - zf w'| + ξ * (2 * δ) * |c| + 2 * (2 * d * (Rn + 1)) * (2 * δ) ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_le_ofReal hreal
    _ ≤ ENNReal.ofReal |ρ.1 (x', y') - ‖x' - y'‖ ^ α - ξ * L x' y'| +
          ENNReal.ofReal (ρ.1 (x, x') + ρ.1 (y, y')) + ENNReal.ofReal (ξ * |zf w - zf w'|) +
          ENNReal.ofReal (ξ * (2 * δ) * |c|) + ENNReal.ofReal (2 * (2 * d * (Rn + 1)) * (2 * δ) ^ (1 / 2 : ℝ)) := by
        refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
        refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
        refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
        exact ENNReal.ofReal_add_le
    _ ≤ _ := by
        rw [h2δ]
        gcongr

end Grid

/-! ## F. Helpers for the assembly -/

section Helpers

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)

variable {d : ℕ}

theorem holderConstRd_mono' (F : Rd d × Rd d → ℝ) {K K' : Set (Rd d)} (h : K ⊆ K') (β : ℝ) :
    holderConstRd F K β ≤ holderConstRd F K' β := by
  unfold holderConstRd
  exact iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hxy =>
    le_iSup₂_of_le x (h hx) (le_iSup₂_of_le y (h hy) (le_iSup_of_le hxy le_rfl))

/-- `[ρ]_{β, B̄_{2^{m+2}}} ≤ 4^m A` (G (3.4)). -/
theorem holderConstRd_le_growth (β : ℝ) (ρ : ContMetric d) (m : ℕ) :
    holderConstRd ρ.1 (Metric.closedBall 0 (2 ^ (m + 2))) β ≤ 4 ^ m * G.holderGrowth β ρ := by
  have h1 : (2 : ℝ≥0∞)⁻¹ ^ (2 * m) * holderConstRd ρ.1 (Metric.closedBall 0 (2 ^ (m + 2))) β ≤
      G.holderGrowth β ρ :=
    le_max_of_le_right (le_iSup (fun n : ℕ => (2 : ℝ≥0∞)⁻¹ ^ (2 * n) *
      holderConstRd ρ.1 (Metric.closedBall 0 (2 ^ (n + 2))) β) m)
  have e : (4 : ℝ≥0∞) ^ m * (2 : ℝ≥0∞)⁻¹ ^ (2 * m) = 1 := by
    rw [pow_mul, ← mul_pow, ← ENNReal.inv_pow]
    norm_num
    rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  calc holderConstRd ρ.1 (Metric.closedBall 0 (2 ^ (m + 2))) β
      = 4 ^ m * ((2 : ℝ≥0∞)⁻¹ ^ (2 * m) * holderConstRd ρ.1 (Metric.closedBall 0 (2 ^ (m + 2))) β) := by
        rw [← mul_assoc, e, one_mul]
    _ ≤ 4 ^ m * G.holderGrowth β ρ := by gcongr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `eLpNorm' X q ≤ C^{1/q}` from `∫ X^q ≤ C` (`ℝ≥0∞`-valued `X`). -/
theorem eLpNorm'_le_of_lintegral_le {X : Ω → ℝ≥0∞} {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    (h : ∫⁻ ω, X ω ^ q ∂P ≤ ENNReal.ofReal C) : eLpNorm' X q P ≤ ENNReal.ofReal (C ^ (1 / q)) := by
  unfold eLpNorm'
  simp only [enorm_eq_self]
  calc (∫⁻ ω, X ω ^ q ∂P) ^ (1 / q) ≤ ENNReal.ofReal C ^ (1 / q) := ENNReal.rpow_le_rpow h (by positivity)
    _ = ENNReal.ofReal (C ^ (1 / q)) := ENNReal.ofReal_rpow_of_nonneg hC (by positivity)

theorem lintegral_rpow_eq_eLpNorm' (X : Ω → ℝ≥0∞) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, X ω ^ q ∂P = eLpNorm' X q P ^ q := by
  unfold eLpNorm'
  simp only [enorm_eq_self]
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-- The `ξ`-power bookkeeping: `ξ^a ≤ ξ^b` for `b ≤ a`, `0 < ξ ≤ 1`. -/
theorem rpow_le_rpow_of_le_one' {ξ a b : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hab : b ≤ a) : ξ ^ a ≤ ξ ^ b :=
  Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 hab

/-! ### Copies of PF-31's elementary bounds (`F/Lp/Prop31.lean` is not landed) -/

theorem log_e_div_eq' {ξ : ℝ} (hξ : 0 < ξ) : Real.log (Real.exp 1 / ξ) = 1 + Real.log ξ⁻¹ := by
  rw [Real.log_div (Real.exp_pos 1).ne' hξ.ne', Real.log_exp, Real.log_inv]; ring

theorem log_e_div_le' {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    0 ≤ Real.log (Real.exp 1 / ξ) ∧ Real.log (Real.exp 1 / ξ) ≤ 4 * ξ ^ (-(3 / 8) : ℝ) := by
  rw [log_e_div_eq' hξ0]
  have hl0 : 0 ≤ Real.log ξ⁻¹ := Real.log_nonneg (one_le_inv₀ hξ0 |>.2 hξ1)
  have h1 : Real.log ξ⁻¹ ≤ ξ⁻¹ ^ (3 / 8 : ℝ) / (3 / 8) :=
    Real.log_le_rpow_div (inv_nonneg.2 hξ0.le) (by norm_num)
  have h2 : ξ⁻¹ ^ (3 / 8 : ℝ) = ξ ^ (-(3 / 8) : ℝ) := by
    rw [Real.inv_rpow hξ0.le, Real.rpow_neg hξ0.le]
  have h3 : 1 ≤ ξ ^ (-(3 / 8) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hξ0 hξ1 (by norm_num)
  rw [h2] at h1
  constructor
  · linarith
  · linarith

theorem xi_mul_log_sq_le' {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ξ * Real.log (Real.exp 1 / ξ) ^ 2 ≤ 16 * ξ ^ (1 / 4 : ℝ) := by
  obtain ⟨h0, h1⟩ := log_e_div_le' hξ0 hξ1
  have hsq : Real.log (Real.exp 1 / ξ) ^ 2 ≤ (4 * ξ ^ (-(3 / 8) : ℝ)) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have he : ξ * (4 * ξ ^ (-(3 / 8) : ℝ)) ^ 2 = 16 * ξ ^ (1 / 4 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (ξ ^ _), ← Real.rpow_mul hξ0.le]
    have : ξ * ξ ^ ((-(3 / 8) : ℝ) * ((2 : ℕ) : ℝ)) = ξ ^ (1 / 4 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one ξ]
      rw [← Real.rpow_add hξ0]; norm_num
    calc ξ * ((4 : ℝ) ^ 2 * ξ ^ ((-(3 / 8) : ℝ) * ((2 : ℕ) : ℝ)))
        = 16 * (ξ * ξ ^ ((-(3 / 8) : ℝ) * ((2 : ℕ) : ℝ))) := by ring
      _ = 16 * ξ ^ (1 / 4 : ℝ) := by rw [this]
  calc ξ * Real.log (Real.exp 1 / ξ) ^ 2 ≤ ξ * (4 * ξ ^ (-(3 / 8) : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hξ0.le
    _ = 16 * ξ ^ (1 / 4 : ℝ) := he

theorem mul_log_e_div_le_add_sqrt' {l : ℝ} (hl : 0 ≤ l) :
    l * Real.log (Real.exp 1 / l) ≤ l + 2 * Real.sqrt l := by
  rcases hl.eq_or_lt with h | h
  · subst h; simp
  rw [log_e_div_eq' h]
  have h1 : Real.log l⁻¹ ≤ l⁻¹ ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div (inv_nonneg.2 h.le) (by norm_num)
  have h2 : l⁻¹ ^ (1 / 2 : ℝ) = (Real.sqrt l)⁻¹ := by
    rw [Real.inv_rpow h.le, Real.sqrt_eq_rpow]
  rw [h2] at h1
  have h3 : l * (Real.sqrt l)⁻¹ = Real.sqrt l := by
    rw [← div_eq_mul_inv, Real.div_sqrt]
  calc l * (1 + Real.log l⁻¹) ≤ l * (1 + (Real.sqrt l)⁻¹ / (1 / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) h.le
    _ = l + 2 * (l * (Real.sqrt l)⁻¹) := by ring
    _ = l + 2 * Real.sqrt l := by rw [h3]

/-- The constant of `omegaW_le`. -/
def omegaConst' (d : ℕ) : ℝ := 16 + Real.sqrt (2 * d) + 2 * Real.sqrt (Real.sqrt (2 * d))

theorem omegaConst'_nonneg (d : ℕ) : 0 ≤ omegaConst' d := by unfold omegaConst'; positivity

/-- PG-L43's `ω(ξ) ≤ K ξ^{1/4}` on `(0, 1]` (the planned `omegaG`, written out). -/
theorem omegaW_le (hd : 2 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ξ * Real.log (Real.exp 1 / ξ) ^ 2 +
        |1 - ξ * distExp d ξ| * Real.log (Real.exp 1 / |1 - ξ * distExp d ξ|) ≤
      omegaConst' d * ξ ^ (1 / 4 : ℝ) := by
  set a : ℝ := Real.sqrt (2 * d)
  set l : ℝ := |1 - ξ * distExp d ξ|
  have hl0 : 0 ≤ l := abs_nonneg _
  have hla : l ≤ a * ξ := by
    have := abs_xi_mul_distExp_sub_one_le hd hξ0
    rwa [abs_sub_comm] at this
  have h1 := xi_mul_log_sq_le' hξ0 hξ1
  have h2 := mul_log_e_div_le_add_sqrt' hl0
  have hq : ξ ≤ ξ ^ (1 / 4 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one ξ]
    exact rpow_le_rpow_of_le_one' hξ0 hξ1 (by norm_num)
  have hsq : Real.sqrt l ≤ Real.sqrt a * ξ ^ (1 / 4 : ℝ) := by
    calc Real.sqrt l ≤ Real.sqrt (a * ξ) := Real.sqrt_le_sqrt hla
      _ = Real.sqrt a * ξ ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ξ]
      _ ≤ Real.sqrt a * ξ ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_le_one' hξ0 hξ1 (by norm_num)) (by positivity)
  have ha : 0 ≤ a := by positivity
  have h3 : l ≤ a * ξ ^ (1 / 4 : ℝ) := hla.trans (mul_le_mul_of_nonneg_left hq ha)
  unfold omegaConst'
  have : l * Real.log (Real.exp 1 / l) ≤ a * ξ ^ (1 / 4 : ℝ) + 2 * (Real.sqrt a * ξ ^ (1 / 4 : ℝ)) := by
    linarith
  linarith

/-- A pointwise choice of a constant-speed `D_g`-geodesic from `0` to `e₁` (copy of PF-31's `geodChoice`). -/
def geodChoice' (D : DistRd d → ContMetric d) (g : DistRd d) : C(unitInterval, Rd d) :=
  haveI := Classical.propDecidable (∃ η : C(unitInterval, Rd d), IsConstSpeedGeod (D g) 0 (e₁ d) η)
  if h : ∃ η : C(unitInterval, Rd d), IsConstSpeedGeod (D g) 0 (e₁ d) η then h.choose
  else ContinuousMap.const _ 0

theorem ae_isConstSpeedGeod_geodChoice' (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ subcritSet d)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D) :
    ∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (geodChoice' D g) := by
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  have hid : IsNormalizedLGF id (normLGFLaw d) := (normLGFLaw_spec_holds d hd).2.1
  filter_upwards [G.ae_existsUnique_constSpeedGeod hd hξ hD (normLGFLaw d) hid] with g hg
  have h : ∃ η, IsConstSpeedGeod (D g) 0 (e₁ d) η := hg.exists
  simp only [geodChoice', dite_eq_left h]
  exact h.choose_spec

end Helpers

end SmallParameterAllDim.F.FOS

/-! ## G. Statements -/

namespace SmallParameterAllDim.F

open MeasureTheory Filter Topology Set Metric
open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open scoped ENNReal

variable {d : ℕ}

/-- PG-L44 `pair_expansion` (PLAN-G §3, G Lemma 4.4 (4.9)–(4.10) with the `q`-tracked form (7.13)), verbatim after the
binder `(hd : 2 ≤ d)`, with PG-L43's planned `mpNorm (q/2) η` and `omegaG d ξ` written out (as in PF-31's
`RemainderLqStmt`); the second conjunct is (4.10) with `ξ ℓ` in place of `ℓ` (PLAN-G: "(4.10), ξℓ in place of ℓ").
Discharged by `fun _ hα hα1 R hR => G.pair_expansion hd hα hα1 R hR` once PG-L44 lands. -/
def PairExpansionStmt (d : ℕ) : Prop :=
  ∀ {α : ℝ}, 0 < α → α < 1 → ∀ R : ℝ, 0 < R →
    ∃ C₀ : ℝ, ∀ q : ℝ, 2 ≤ q → ∃ ξ₃ Cq : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
    ∀ η : DistRd d → C(unitInterval, Rd d), (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
    ∀ x y : Rd d, x ∈ Metric.closedBall 0 R → y ∈ Metric.closedBall 0 R → x ≠ y →
      eLpNorm (fun g => (rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y) (ENNReal.ofReal q)
          (normLGFLaw d) ≤
        ENNReal.ofReal (‖x - y‖ ^ α * (C₀ * Real.sqrt q * ξ *
            Real.sqrt ((∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ (q / 2) ∂normLGFLaw d).toReal ^ (1 / (q / 2))) +
          Cq * (ξ * Real.sqrt (ξ * Real.log (Real.exp 1 / ξ) ^ 2 +
              |1 - ξ * distExp d ξ| * Real.log (Real.exp 1 / |1 - ξ * distExp d ξ|)) +
            |1 - ξ * distExp d ξ| + ξ ^ 2))) ∧
      eLpNorm (fun g => (rho D g).1 (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y)
          (ENNReal.ofReal q) (normLGFLaw d) ≤
        ENNReal.ofReal (‖x - y‖ ^ α * (C₀ * Real.sqrt q * ξ *
            Real.sqrt ((∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ (q / 2) ∂normLGFLaw d).toReal ^ (1 / (q / 2))) +
          Cq * (ξ * Real.sqrt (ξ * Real.log (Real.exp 1 / ξ) ^ 2 +
              |1 - ξ * distExp d ξ| * Real.log (Real.exp 1 / |1 - ξ * distExp d ξ|)) +
            ξ * |1 - ξ * distExp d ξ| + ξ ^ 2)))

/-- The spatial first-order error of F (5.10) on `B̄_R²`, with the exact profile `r^{α(ξ)}`, `α(ξ) = ξ Q(ξ)`
(PLAN-F §3 PF-510, verbatim). -/
def firstOrderErr (ξ : ℝ) (F : C(Rd d × Rd d, ℝ)) (g : DistRd d) (R : ℝ) : ℝ≥0∞ :=
  ⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R),
    ENNReal.ofReal |F (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y|

namespace FOS

/-- The deterministic part of the per-pair bound: the right side of PG-L44's second conjunct is
`≤ √Rad B₀ ξ^{9/8}` on `(0, 1]` once `m_{q/2} ≤ C_r ξ^{1/3}`. -/
theorem pair_rhs_le (hd : 2 ≤ d) {C₀ q Cq Cr ξ m r Rad : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hm : m ≤ Cr * ξ ^ (1 / 3 : ℝ)) (hr0 : 0 ≤ r) (hr : r ≤ Rad) :
    r ^ (1 / 2 : ℝ) * (C₀ * Real.sqrt q * ξ * Real.sqrt m +
        Cq * (ξ * Real.sqrt (ξ * Real.log (Real.exp 1 / ξ) ^ 2 +
            |1 - ξ * distExp d ξ| * Real.log (Real.exp 1 / |1 - ξ * distExp d ξ|)) +
          ξ * |1 - ξ * distExp d ξ| + ξ ^ 2)) ≤
      Real.sqrt Rad * ((|C₀| * Real.sqrt q * Real.sqrt (max Cr 0) +
        |Cq| * (Real.sqrt (omegaConst' d) + Real.sqrt (2 * d) + 1)) * ξ ^ (9 / 8 : ℝ)) := by
  set ω := ξ * Real.log (Real.exp 1 / ξ) ^ 2 +
    |1 - ξ * distExp d ξ| * Real.log (Real.exp 1 / |1 - ξ * distExp d ξ|)
  set l := |1 - ξ * distExp d ξ|
  have h98 : ξ ^ (9 / 8 : ℝ) = ξ * ξ ^ (1 / 8 : ℝ) := by
    rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, Real.rpow_add hξ0, Real.rpow_one]
  have h18 : 0 ≤ ξ ^ (1 / 8 : ℝ) := Real.rpow_nonneg hξ0.le _
  have hsm : Real.sqrt m ≤ Real.sqrt (max Cr 0) * ξ ^ (1 / 8 : ℝ) := by
    calc Real.sqrt m ≤ Real.sqrt (max Cr 0 * ξ ^ (1 / 3 : ℝ)) :=
          Real.sqrt_le_sqrt (hm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      _ = Real.sqrt (max Cr 0) * ξ ^ (1 / 6 : ℝ) := by
          rw [Real.sqrt_mul (le_max_right _ _), Real.sqrt_eq_rpow (ξ ^ _), ← Real.rpow_mul hξ0.le]; norm_num
      _ ≤ Real.sqrt (max Cr 0) * ξ ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_le_one' hξ0 hξ1 (by norm_num)) (Real.sqrt_nonneg _)
  have hso : Real.sqrt ω ≤ Real.sqrt (omegaConst' d) * ξ ^ (1 / 8 : ℝ) := by
    calc Real.sqrt ω ≤ Real.sqrt (omegaConst' d * ξ ^ (1 / 4 : ℝ)) := Real.sqrt_le_sqrt (omegaW_le hd hξ0 hξ1)
      _ = Real.sqrt (omegaConst' d) * ξ ^ (1 / 8 : ℝ) := by
          rw [Real.sqrt_mul (omegaConst'_nonneg d), Real.sqrt_eq_rpow (ξ ^ _), ← Real.rpow_mul hξ0.le]; norm_num
  have hl : l ≤ Real.sqrt (2 * d) * ξ := by
    have := abs_xi_mul_distExp_sub_one_le hd hξ0
    rwa [abs_sub_comm] at this
  have hξ8 : ξ ≤ ξ ^ (1 / 8 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one ξ]
    exact rpow_le_rpow_of_le_one' hξ0 hξ1 (by norm_num)
  have hX : 0 ≤ ξ * Real.sqrt ω + ξ * l + ξ ^ 2 := by positivity
  have hA : C₀ * Real.sqrt q * ξ * Real.sqrt m ≤
      |C₀| * Real.sqrt q * Real.sqrt (max Cr 0) * (ξ * ξ ^ (1 / 8 : ℝ)) := by
    calc C₀ * Real.sqrt q * ξ * Real.sqrt m ≤ |C₀| * Real.sqrt q * ξ * Real.sqrt m := by
          gcongr; exact le_abs_self _
      _ ≤ |C₀| * Real.sqrt q * ξ * (Real.sqrt (max Cr 0) * ξ ^ (1 / 8 : ℝ)) := by gcongr
      _ = _ := by ring
  have hB : Cq * (ξ * Real.sqrt ω + ξ * l + ξ ^ 2) ≤
      |Cq| * (Real.sqrt (omegaConst' d) + Real.sqrt (2 * d) + 1) * (ξ * ξ ^ (1 / 8 : ℝ)) := by
    calc Cq * (ξ * Real.sqrt ω + ξ * l + ξ ^ 2) ≤ |Cq| * (ξ * Real.sqrt ω + ξ * l + ξ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hX
      _ ≤ |Cq| * (ξ * (Real.sqrt (omegaConst' d) * ξ ^ (1 / 8 : ℝ)) + ξ * (Real.sqrt (2 * d) * ξ ^ (1 / 8 : ℝ)) +
            ξ * ξ ^ (1 / 8 : ℝ)) := by
          gcongr
          · exact hl.trans (mul_le_mul_of_nonneg_left hξ8 (by positivity))
          · rw [sq]; exact mul_le_mul_of_nonneg_left hξ8 hξ0.le
      _ = _ := by ring
  have hr2 : r ^ (1 / 2 : ℝ) ≤ Real.sqrt Rad := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow hr0 hr (by norm_num)
  have hS : C₀ * Real.sqrt q * ξ * Real.sqrt m + Cq * (ξ * Real.sqrt ω + ξ * l + ξ ^ 2) ≤
      (|C₀| * Real.sqrt q * Real.sqrt (max Cr 0) +
        |Cq| * (Real.sqrt (omegaConst' d) + Real.sqrt (2 * d) + 1)) * ξ ^ (9 / 8 : ℝ) := by
    rw [h98]; nlinarith [hA, hB]
  have hS0 : 0 ≤ (|C₀| * Real.sqrt q * Real.sqrt (max Cr 0) +
        |Cq| * (Real.sqrt (omegaConst' d) + Real.sqrt (2 * d) + 1)) * ξ ^ (9 / 8 : ℝ) := by positivity
  rcases le_or_gt 0 (C₀ * Real.sqrt q * ξ * Real.sqrt m + Cq * (ξ * Real.sqrt ω + ξ * l + ξ ^ 2)) with h0 | h0
  · calc r ^ (1 / 2 : ℝ) * _ ≤ Real.sqrt Rad * (C₀ * Real.sqrt q * ξ * Real.sqrt m +
          Cq * (ξ * Real.sqrt ω + ξ * l + ξ ^ 2)) := mul_le_mul_of_nonneg_right hr2 h0
      _ ≤ _ := mul_le_mul_of_nonneg_left hS (Real.sqrt_nonneg _)
  · have : r ^ (1 / 2 : ℝ) * (C₀ * Real.sqrt q * ξ * Real.sqrt m + Cq * (ξ * Real.sqrt ω + ξ * l + ξ ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hr0 _) h0.le
    exact this.trans (mul_nonneg (Real.sqrt_nonneg _) hS0)

open QuantumZipper.KolmD SegPair in
/-- The five-term majorant of `firstOrderErr` (grid, Hölder growth, chain, reference pairing, deterministic). -/
def bigT (D : DistRd d → ContMetric d) (ξ β : ℝ) (Rn m m₀ : ℕ) (g : DistRd d) : ℝ≥0∞ :=
  gridErr (rho D g) (segLenPairing g) ξ (ξ * distExp d ξ) Rn m +
    ENNReal.ofReal (2 * 4 ^ m₀ * ξ ^ (17 / 16 : ℝ)) * G.holderGrowth β (rho D g) +
    ENNReal.ofReal ξ * (((d + d : ℕ) : ℝ≥0∞) * ∑' i : ℕ, incMax (fun w => zW g w) Rn (m + i + 1)) +
    ENNReal.ofReal (ξ ^ (17 / 16 : ℝ)) * ENNReal.ofReal |g (SegPair.refTest d)| +
    ENNReal.ofReal (4 * d * (Rn + 1) * ξ ^ (17 / 16 : ℝ))

open QuantumZipper.KolmD SegPair in
/-- **Pathwise**: `firstOrderErr ≤ bigT` whenever `w ↦ Z(w)` is continuous. -/
theorem firstOrderErr_le_bigT (hd : 2 ≤ d) (D : DistRd d → ContMetric d) {g : DistRd d}
    (hzc : Continuous (fun w : Fin (d + d) → ℝ => zW g w)) {ξ β R : ℝ} (hξ0 : 0 ≤ ξ)
    (hα1 : 1 / 2 ≤ ξ * distExp d ξ) (hα2 : ξ * distExp d ξ ≤ 2) (hβ : 0 < β) {Rn m m₀ : ℕ} (hRn1 : 1 ≤ Rn)
    (hRRn : R ≤ Rn) (hm : 2 * d * (1 / 2 : ℝ) ^ m ≤ 1) (hm₀ : (d : ℝ) * (Rn + 1) ≤ 2 ^ (m₀ + 2))
    (h2 : (d * (1 / 2 : ℝ) ^ m) ^ β ≤ ξ ^ (17 / 16 : ℝ)) (h4 : ξ * (2 * d * (1 / 2 : ℝ) ^ m) ≤ ξ ^ (17 / 16 : ℝ))
    (h5 : (2 * d * (1 / 2 : ℝ) ^ m) ^ (1 / 2 : ℝ) ≤ ξ ^ (17 / 16 : ℝ)) :
    firstOrderErr ξ (rho D g).1 g R ≤ bigT D ξ β Rn m m₀ g := by
  unfold firstOrderErr
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
  have hx' : ‖x‖ ≤ Rn := (mem_closedBall_zero_iff.1 hx).trans hRRn
  have hy' : ‖y‖ ≤ Rn := (mem_closedBall_zero_iff.1 hy).trans hRRn
  have hL : ∀ x y : Rd d, segLenPairing g x y = zW g (wOf x y) + dist x y * g (refTest d) := by
    intro x y; rw [segLenPairing_eq_zLim]; simp only [zW, wX_wOf, wY_wOf]
  have h := pointwise_le (by omega) (rho D g) hzc hL hξ0 hα1 hα2 hβ hRn1 hm hx' hy'
  refine h.trans ?_
  unfold bigT
  have hT2 : 2 * holderConstRd (rho D g).1 (Metric.closedBall 0 (d * (Rn + 1))) β *
      ENNReal.ofReal ((d * (1 / 2 : ℝ) ^ m) ^ β) ≤
      ENNReal.ofReal (2 * 4 ^ m₀ * ξ ^ (17 / 16 : ℝ)) * G.holderGrowth β (rho D g) := by
    have hH : holderConstRd (rho D g).1 (Metric.closedBall 0 (d * (Rn + 1))) β ≤
        4 ^ m₀ * G.holderGrowth β (rho D g) :=
      (holderConstRd_mono' _ (Metric.closedBall_subset_closedBall hm₀) β).trans
        (holderConstRd_le_growth β (rho D g) m₀)
    have hO : ENNReal.ofReal ((d * (1 / 2 : ℝ) ^ m) ^ β) ≤ ENNReal.ofReal (ξ ^ (17 / 16 : ℝ)) :=
      ENNReal.ofReal_le_ofReal h2
    have e : ENNReal.ofReal (2 * 4 ^ m₀ * ξ ^ (17 / 16 : ℝ)) = 2 * 4 ^ m₀ * ENNReal.ofReal (ξ ^ (17 / 16 : ℝ)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [e]
    calc 2 * holderConstRd (rho D g).1 (Metric.closedBall 0 (d * (Rn + 1))) β *
          ENNReal.ofReal ((d * (1 / 2 : ℝ) ^ m) ^ β)
        ≤ 2 * (4 ^ m₀ * G.holderGrowth β (rho D g)) * ENNReal.ofReal (ξ ^ (17 / 16 : ℝ)) := by gcongr
      _ = 2 * 4 ^ m₀ * ENNReal.ofReal (ξ ^ (17 / 16 : ℝ)) * G.holderGrowth β (rho D g) := by ring
  have hT4 : ENNReal.ofReal (ξ * (2 * d * (1 / 2 : ℝ) ^ m) * |g (refTest d)|) ≤
      ENNReal.ofReal (ξ ^ (17 / 16 : ℝ)) * ENNReal.ofReal |g (refTest d)| := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h4 (abs_nonneg _))
  have hT5 : ENNReal.ofReal (2 * (2 * d * (Rn + 1)) * (2 * d * (1 / 2 : ℝ) ^ m) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal (4 * d * (Rn + 1) * ξ ^ (17 / 16 : ℝ)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have : 2 * (2 * (d : ℝ) * (Rn + 1)) * (2 * d * (1 / 2 : ℝ) ^ m) ^ (1 / 2 : ℝ) =
        (4 * d * (Rn + 1)) * (2 * d * (1 / 2 : ℝ) ^ m) ^ (1 / 2 : ℝ) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  gcongr

/-- **Per-pair moment of order `2k`** on `B̄_Rad`, uniformly in the pair: from PG-L44's second conjunct at `α = 1/2`,
the maxDev rate (PG-L42) and `ω ≤ C ξ^{1/4}`, `|1 - αQ| ≤ √(2d) ξ`. -/
theorem pair_moment (hd : 2 ≤ d) (hPE : PairExpansionStmt d) (hGood : EuclidGoodEventStmt d)
    (hMom : MaxDevMomentUniformStmt d) {Rad : ℝ} (hRad : 0 < Rad) {k : ℕ} (hk : 1 ≤ k) :
    ∃ ξa B : ℝ, 0 < ξa ∧ ξa ≤ 1 ∧ 0 ≤ B ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξa, ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D → ∀ x y : Rd d, ‖x‖ ≤ Rad → ‖y‖ ≤ Rad →
        ∫⁻ g, ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y| ^ (2 * k)
          ∂normLGFLaw d ≤ ENNReal.ofReal ((B * ξ ^ (9 / 8 : ℝ)) ^ (2 * k)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set q : ℝ := 2 * (k : ℝ) with hqdef
  have hq2 : 2 ≤ q := by linarith
  have hqn : q = ((2 * k : ℕ) : ℝ) := by rw [hqdef]; push_cast; ring
  obtain ⟨C₀, hC₀⟩ := hPE (α := 1 / 2) (by norm_num) (by norm_num) Rad hRad
  obtain ⟨ξ₃, Cq, hξ₃, H⟩ := hC₀ q hq2
  obtain ⟨ξm, Cr, hξm, Hm⟩ := maxDev_moment_rate hd hGood hMom (q / 2) (by linarith)
  obtain ⟨ξ₁, hξ₁, hsub⟩ := G.logInt_all hd
  set B := Real.sqrt (2 * Rad) * (|C₀| * Real.sqrt q * Real.sqrt (max Cr 0) +
        |Cq| * (Real.sqrt (omegaConst' d) + Real.sqrt (2 * d) + 1)) with hBdef
  refine ⟨min (min ξ₃ ξm) (min ξ₁ 1), B, by positivity, (min_le_right _ _).trans (min_le_right _ _),
    by positivity, ?_⟩
  intro ξ hξ D hD x y hx hy
  have hξ0 : 0 < ξ := hξ.1
  have hξ3 : ξ ≤ ξ₃ := hξ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hξm' : ξ ≤ ξm := hξ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξ1' : ξ ≤ ξ₁ := hξ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξ1 : ξ ≤ 1 := hξ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs : ξ ∈ subcritSet d := (hsub ξ ⟨hξ0, hξ1'⟩).1
  have hB0 : 0 ≤ B * ξ ^ (9 / 8 : ℝ) := by positivity
  by_cases hxy : x = y
  · subst hxy
    have hα : 0 < ξ * distExp d ξ := mul_pos hξ0 (lt_of_le_of_lt (Real.sqrt_nonneg _) hs.2)
    have h0 : ∀ g : DistRd d, (rho D g).1 (x, x) - ‖x - x‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x x = 0 := by
      intro g
      rw [ContMetric.apply_self, sub_self, norm_zero, Real.zero_rpow hα.ne', segLenPairing_eq_zLim]
      simp [SegPair.zLim]
    simp only [h0, abs_zero, ENNReal.ofReal_zero, zero_pow (by omega : 2 * k ≠ 0), lintegral_zero]
    exact bot_le
  · have hr : ‖x - y‖ ≤ 2 * Rad := (norm_sub_le _ _).trans (by linarith)
    obtain ⟨-, h2⟩ := H ξ ⟨hξ0, hξ3⟩ D hD (geodChoice' D) (ae_isConstSpeedGeod_geodChoice' hd hs hD) x y
      (mem_closedBall_zero_iff.2 hx) (mem_closedBall_zero_iff.2 hy) hxy
    have hm := Hm ξ ⟨hξ0, hξm'⟩ D hD (geodChoice' D) (ae_isConstSpeedGeod_geodChoice' hd hs hD)
    have hR := pair_rhs_le hd (C₀ := C₀) (q := q) (Cq := Cq) hξ0 hξ1 hm (norm_nonneg (x - y)) hr
    have hR' : _ ≤ B * ξ ^ (9 / 8 : ℝ) := hR.trans_eq (by rw [hBdef]; ring)
    have h3 := h2.trans (ENNReal.ofReal_le_ofReal hR')
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith)] at h3
    have h4 := ENNReal.rpow_le_rpow h3 (by linarith : 0 ≤ q)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one] at h4
    calc ∫⁻ g, ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y| ^ (2 * k)
          ∂normLGFLaw d
        = ∫⁻ g, ‖(rho D g).1 (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y‖ₑ ^ q
          ∂normLGFLaw d := by
          refine lintegral_congr fun g => ?_
          rw [Real.enorm_eq_ofReal_abs, hqn, ENNReal.rpow_natCast]
      _ ≤ ENNReal.ofReal (B * ξ ^ (9 / 8 : ℝ)) ^ q := h4
      _ = ENNReal.ofReal ((B * ξ ^ (9 / 8 : ℝ)) ^ (2 * k)) := by
          rw [hqn, ENNReal.rpow_natCast, ENNReal.ofReal_pow hB0]

/-- Finite maxima: `∫ (max_{i ∈ s} Y_i)^k ≤ #s · B` from `∫ Y_i^k ≤ B`. -/
theorem lintegral_iSup_pow_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} (s : Finset ι)
    {Y : ι → Ω → ℝ≥0∞} (hY : ∀ i, AEMeasurable (Y i) P) {k : ℕ} (hk : k ≠ 0) {B : ℝ≥0∞}
    (hB : ∀ i ∈ s, ∫⁻ ω, Y i ω ^ k ∂P ≤ B) : ∫⁻ ω, (⨆ i : s, Y i ω) ^ k ∂P ≤ s.card * B := by
  have hpt : ∀ ω, (⨆ i : s, Y i ω) ^ k ≤ ∑ i ∈ s, Y i ω ^ k := by
    intro ω
    rcases isEmpty_or_nonempty s with he | hne
    · rw [iSup_of_empty, ENNReal.bot_eq_zero, zero_pow hk]; exact bot_le
    rw [ENNReal.iSup_pow]
    exact iSup_le fun i => Finset.single_le_sum (f := fun j => Y j ω ^ k) (fun _ _ => bot_le) i.2
  calc ∫⁻ ω, (⨆ i : s, Y i ω) ^ k ∂P ≤ ∫⁻ ω, ∑ i ∈ s, Y i ω ^ k ∂P := lintegral_mono hpt
    _ = ∑ i ∈ s, ∫⁻ ω, Y i ω ^ k ∂P := lintegral_finsetSum' _ fun i _ => (hY i).pow_const _
    _ ≤ ∑ _i ∈ s, B := Finset.sum_le_sum hB
    _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

open QuantumZipper.KolmD SegPair in
/-- **The grid term**: `E (gridErr)^{2k} ≤ #lattice · (B ξ^{9/8})^{2k}`, uniformly in the level `m`. -/
theorem grid_moment (hd : 2 ≤ d) (hPE : PairExpansionStmt d) (hGood : EuclidGoodEventStmt d)
    (hMom : MaxDevMomentUniformStmt d) {Rn : ℕ} (hRn : 1 ≤ Rn) {k : ℕ} (hk : 1 ≤ k) :
    ∃ ξa B : ℝ, 0 < ξa ∧ ξa ≤ 1 ∧ 0 ≤ B ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξa, ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D → ∀ m : ℕ,
        ∫⁻ g, gridErr (rho D g) (segLenPairing g) ξ (ξ * distExp d ξ) Rn m ^ (2 * k) ∂normLGFLaw d ≤
          ENNReal.ofReal (((2 * Rn + 1 : ℝ) * 2 ^ m) ^ (d + d) * (B * ξ ^ (9 / 8 : ℝ)) ^ (2 * k)) := by
  have hRad : (0 : ℝ) < d * Rn := by
    have : (1 : ℝ) ≤ Rn := by exact_mod_cast hRn
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  obtain ⟨ξa, B, hξa, hξa1, hB, H⟩ := pair_moment hd hPE hGood hMom hRad hk
  refine ⟨ξa, B, hξa, hξa1, hB, fun ξ hξ D hD m => ?_⟩
  unfold gridErr
  have hYm : ∀ a : Fin (d + d) → ℤ, AEMeasurable (fun g : DistRd d => ENNReal.ofReal
      |(rho D g).1 (wX (lptD m a), wY (lptD m a)) - ‖wX (lptD m a) - wY (lptD m a)‖ ^ (ξ * distExp d ξ) -
        ξ * segLenPairing g (wX (lptD m a)) (wY (lptD m a))|) (normLGFLaw d) := by
    intro a
    refine (continuous_abs.measurable.comp_aemeasurable ?_).ennreal_ofReal
    refine (((p2_measurable_contMetric_apply (measurable_rho hD.measurable) _).sub
      measurable_const).sub (measurable_const.mul ((FaceMedian.measurable_segPairing _ _).const_mul _))).aemeasurable
  have h := lintegral_iSup_pow_le (latS (n := d + d) Rn m) hYm (k := 2 * k) (by omega)
    (B := ENNReal.ofReal ((B * ξ ^ (9 / 8 : ℝ)) ^ (2 * k))) (fun a ha => by
      have hb := lptD_mem_boxD' (mem_latS.1 ha)
      exact H ξ hξ D hD _ _ (norm_wX_le hb) (norm_wY_le hb))
  refine h.trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (card_latS_le Rn m)

section Assembly

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `eLpNorm' X (2k) ≤ C^{1/(2k)} Y` from `∫ X^{2k} ≤ C Y^{2k}`. -/
theorem eLpNorm'_le_of_lintegral_pow_le {X : Ω → ℝ≥0∞} {k : ℕ} (hk : k ≠ 0) {C Y : ℝ} (hC : 0 ≤ C) (hY : 0 ≤ Y)
    (h : ∫⁻ ω, X ω ^ (2 * k) ∂P ≤ ENNReal.ofReal (C * Y ^ (2 * k))) :
    eLpNorm' X ((2 * k : ℕ) : ℝ) P ≤ ENNReal.ofReal (C ^ (1 / ((2 * k : ℕ) : ℝ)) * Y) := by
  have hq : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    have : 0 < 2 * k := by omega
    exact_mod_cast this
  have h' : ∫⁻ ω, X ω ^ ((2 * k : ℕ) : ℝ) ∂P ≤ ENNReal.ofReal (C * Y ^ (2 * k)) := by
    simp_rw [ENNReal.rpow_natCast]; exact h
  refine (eLpNorm'_le_of_lintegral_le hq (by positivity) h').trans_eq ?_
  congr 1
  rw [Real.mul_rpow hC (by positivity), one_div, Real.pow_rpow_inv_natCast hY (by omega)]

/-- Minkowski for five nonnegative terms. -/
theorem eLpNorm'_add5_le {X₁ X₂ X₃ X₄ X₅ : Ω → ℝ≥0∞} (h₁ : AEMeasurable X₁ P) (h₂ : AEMeasurable X₂ P)
    (h₃ : AEMeasurable X₃ P) (h₄ : AEMeasurable X₄ P) (h₅ : AEMeasurable X₅ P) {q : ℝ} (hq : 1 ≤ q)
    {c₁ c₂ c₃ c₄ c₅ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hc₅ : 0 ≤ c₅)
    (b₁ : eLpNorm' X₁ q P ≤ ENNReal.ofReal c₁) (b₂ : eLpNorm' X₂ q P ≤ ENNReal.ofReal c₂)
    (b₃ : eLpNorm' X₃ q P ≤ ENNReal.ofReal c₃) (b₄ : eLpNorm' X₄ q P ≤ ENNReal.ofReal c₄)
    (b₅ : eLpNorm' X₅ q P ≤ ENNReal.ofReal c₅) :
    eLpNorm' (fun ω => X₁ ω + X₂ ω + X₃ ω + X₄ ω + X₅ ω) q P ≤ ENNReal.ofReal (c₁ + c₂ + c₃ + c₄ + c₅) := by
  have e : (fun ω => X₁ ω + X₂ ω + X₃ ω + X₄ ω + X₅ ω) = X₁ + X₂ + X₃ + X₄ + X₅ := rfl
  rw [e, ENNReal.ofReal_add (by positivity) hc₅, ENNReal.ofReal_add (by positivity) hc₄,
    ENNReal.ofReal_add (by positivity) hc₃, ENNReal.ofReal_add hc₁ hc₂]
  have s₂ := h₁.add h₂
  have s₃ := s₂.add h₃
  have s₄ := s₃.add h₄
  calc eLpNorm' (X₁ + X₂ + X₃ + X₄ + X₅) q P
      ≤ eLpNorm' (X₁ + X₂ + X₃ + X₄) q P + eLpNorm' X₅ q P :=
        eLpNorm'_add_le s₄.aestronglyMeasurable h₅.aestronglyMeasurable hq
    _ ≤ eLpNorm' (X₁ + X₂ + X₃) q P + eLpNorm' X₄ q P + eLpNorm' X₅ q P := by
        gcongr; exact eLpNorm'_add_le s₃.aestronglyMeasurable h₄.aestronglyMeasurable hq
    _ ≤ eLpNorm' (X₁ + X₂) q P + eLpNorm' X₃ q P + eLpNorm' X₄ q P + eLpNorm' X₅ q P := by
        gcongr; exact eLpNorm'_add_le s₂.aestronglyMeasurable h₃.aestronglyMeasurable hq
    _ ≤ eLpNorm' X₁ q P + eLpNorm' X₂ q P + eLpNorm' X₃ q P + eLpNorm' X₄ q P + eLpNorm' X₅ q P := by
        gcongr; exact eLpNorm'_add_le h₁.aestronglyMeasurable h₂.aestronglyMeasurable hq
    _ ≤ _ := by gcongr

end Assembly

/-- The grid arithmetic: `(A 2^m)^{n} (B ξ^{9/8})^{2k} ≤ (A c)^{n} B^{2k} (ξ^{17/16})^{2k}` when `2^m ξ^K ≤ c`
and `8 n K ≤ k`. -/
theorem grid_arith {ξ K A B c : ℝ} {k n m : ℕ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hm : (2 : ℝ) ^ m * ξ ^ K ≤ c) (hk : 8 * n * K ≤ k) :
    (A * 2 ^ m) ^ n * (B * ξ ^ (9 / 8 : ℝ)) ^ (2 * k) ≤ (A * c) ^ n * B ^ (2 * k) * (ξ ^ (17 / 16 : ℝ)) ^ (2 * k) := by
  have e1 : (ξ ^ (9 / 8 : ℝ)) ^ (2 * k) = (ξ ^ (17 / 16 : ℝ)) ^ (2 * k) * ξ ^ ((k : ℝ) / 8) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hξ0.le, ← Real.rpow_mul hξ0.le,
      ← Real.rpow_add hξ0]
    congr 1; push_cast; ring
  have e2 : ξ ^ ((k : ℝ) / 8) ≤ (ξ ^ K) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hξ0.le]
    exact rpow_le_rpow_of_le_one' hξ0 hξ1 (by nlinarith)
  have hxK : 0 ≤ ξ ^ K := by positivity
  have h3 : (A * 2 ^ m) ^ n * (ξ ^ K) ^ n ≤ (A * c) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) n
  have h17 : 0 ≤ (ξ ^ (17 / 16 : ℝ)) ^ (2 * k) := by positivity
  rw [mul_pow B, e1]
  calc (A * 2 ^ m) ^ n * (B ^ (2 * k) * ((ξ ^ (17 / 16 : ℝ)) ^ (2 * k) * ξ ^ ((k : ℝ) / 8)))
      ≤ (A * 2 ^ m) ^ n * (B ^ (2 * k) * ((ξ ^ (17 / 16 : ℝ)) ^ (2 * k) * (ξ ^ K) ^ n)) := by gcongr
    _ = ((A * 2 ^ m) ^ n * (ξ ^ K) ^ n) * (B ^ (2 * k) * (ξ ^ (17 / 16 : ℝ)) ^ (2 * k)) := by ring
    _ ≤ (A * c) ^ n * (B ^ (2 * k) * (ξ ^ (17 / 16 : ℝ)) ^ (2 * k)) := by gcongr
    _ = _ := by ring

/-- The chain arithmetic: `(2^{n} 2^{-k})^{m+1} ≤ (ξ^{1/16})^{2k}` when `2^{-m} ≤ ξ^K`, `K ≥ 3`, `24 n ≤ k`. -/
theorem chain_arith {ξ K : ℝ} {k n m : ℕ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hK : 3 ≤ K)
    (hm : (1 / 2 : ℝ) ^ m ≤ ξ ^ K) (hk : 24 * n ≤ k) :
    ((2 : ℝ) ^ n * (1 / 2) ^ k) ^ (m + 1) ≤ (ξ ^ (1 / 16 : ℝ)) ^ (2 * k) := by
  have hnk : n ≤ k := by omega
  have eb : (2 : ℝ) ^ n * (1 / 2) ^ k = (1 / 2) ^ (k - n) := by
    rw [show k = (k - n) + n from (Nat.sub_add_cancel hnk).symm, pow_add]
    rw [Nat.add_sub_cancel]
    have : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination (1 / 2 : ℝ) ^ (k - n) * this
  have hb1 : (1 / 2 : ℝ) ^ (k - n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [eb]
  calc ((1 / 2 : ℝ) ^ (k - n)) ^ (m + 1) ≤ ((1 / 2 : ℝ) ^ (k - n)) ^ m :=
        pow_le_pow_of_le_one (by positivity) hb1 (Nat.le_succ m)
    _ = ((1 / 2 : ℝ) ^ m) ^ (k - n) := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (ξ ^ K) ^ (k - n) := pow_le_pow_left₀ (by positivity) hm _
    _ ≤ (ξ ^ (1 / 16 : ℝ)) ^ (2 * k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hξ0.le, ← Real.rpow_natCast, ← Real.rpow_mul hξ0.le]
        refine rpow_le_rpow_of_le_one' hξ0 hξ1 ?_
        have : ((k - n : ℕ) : ℝ) = (k : ℝ) - n := by push_cast [hnk]; ring
        rw [this]
        have hk' : (24 : ℝ) * n ≤ k := by exact_mod_cast hk
        push_cast
        nlinarith

/-- A dyadic level `m` with `2d 2^{-m} ≤ t` and `2^m t ≤ 4d`, for `0 < t ≤ 1`. -/
theorem exists_level {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hd : 1 ≤ d) :
    ∃ m : ℕ, 2 * d * (1 / 2 : ℝ) ^ m ≤ t ∧ (2 : ℝ) ^ m * t ≤ 4 * d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx : (1 : ℝ) ≤ 2 * d / t := by rw [le_div_iff₀ ht0]; linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + 1, ?_, ?_⟩
  · rw [div_lt_iff₀ ht0] at hn2
    have : (1 / 2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 1)]
  · rw [le_div_iff₀ ht0] at hn1
    rw [pow_succ]; linarith

open QuantumZipper.KolmD SegPair in
theorem aemeasurable_gridErr {ξ : ℝ} {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D)
    (Rn m : ℕ) : AEMeasurable (fun g => gridErr (rho D g) (segLenPairing g) ξ (ξ * distExp d ξ) Rn m)
      (normLGFLaw d) := by
  unfold gridErr
  refine AEMeasurable.iSup fun a => ?_
  refine (continuous_abs.measurable.comp_aemeasurable ?_).ennreal_ofReal
  exact (((p2_measurable_contMetric_apply (measurable_rho hD.measurable) _).sub
    measurable_const).sub (measurable_const.mul ((FaceMedian.measurable_segPairing _ _).const_mul _))).aemeasurable

end FOS

open FOS QuantumZipper.KolmD SegPair in
/-- **PF-510 `firstOrder_sup_Lp`** (F (5.10)/(5.11), PLAN-F §3): for every `d ≥ 2`, radius `R ≥ 1` and `p ≥ 1`, on a
window `(0, ξ₃]`, `E sup_{x, y ∈ B̄_R} |ρ(x, y) − |x − y|^{ξQ} − ξ L(x, y)|^p ≤ C ξ^{(1 + 1/16) p}` for every strong `D`;
conditional on PG-L44's `pair_expansion` (`PairExpansionStmt`) and PG-L42's two inputs (all discharged below). -/
theorem firstOrder_sup_Lp_of (hd : 2 ≤ d) (hPE : PairExpansionStmt d) (hGood : EuclidGoodEventStmt d)
    (hMom : MaxDevMomentUniformStmt d) :
    ∀ R p : ℝ, 1 ≤ R → 1 ≤ p → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
        ∫⁻ g, firstOrderErr ξ (rho D g).1 g R ^ p ∂(normLGFLaw d) ≤
          ENNReal.ofReal (C * ξ ^ ((1 + 1 / 16) * p)) := by
  intro R p hR hp
  have hP : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  have hd1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set β := G.unifBeta d with hβdef
  have hβ0 : 0 < β := G.unifBeta_pos hd
  have hβ1 : β < 1 := G.unifBeta_lt_one hd
  set K : ℝ := 3 / β with hKdef
  have hKβ : K * β = 3 := by rw [hKdef]; field_simp
  have hK3 : 3 ≤ K := by rw [hKdef, le_div_iff₀ hβ0]; linarith
  set Rn : ℕ := ⌈R⌉₊ with hRndef
  have hRRn : R ≤ Rn := Nat.le_ceil R
  have hRn1 : 1 ≤ Rn := by
    have : (1 : ℝ) ≤ Rn := hR.trans hRRn
    exact_mod_cast this
  set m₀ : ℕ := d * (Rn + 1) with hm₀def
  set k : ℕ := ⌈p⌉₊ + ⌈16 * d * K⌉₊ + 24 * (d + d) + 2 with hkdef
  have hk1 : 1 ≤ k := by omega
  have hpk : p ≤ k := by
    have h1 := Nat.le_ceil p
    have h2 : ((⌈p⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : ⌈p⌉₊ ≤ k)
    linarith
  have hKk : 8 * ((d + d : ℕ) : ℝ) * K ≤ k := by
    have h1 := Nat.le_ceil (16 * d * K)
    have h2 : ((⌈16 * (d : ℝ) * K⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : ⌈16 * (d : ℝ) * K⌉₊ ≤ k)
    push_cast; linarith
  have hk24 : 24 * (d + d) ≤ k := by omega
  have hkc : d + d + 2 ≤ k := by omega
  set q : ℝ := ((2 * k : ℕ) : ℝ) with hqdef
  have hkq : (k : ℝ) ≤ q := by rw [hqdef]; push_cast; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hq1 : 1 ≤ q := le_trans (by exact_mod_cast hk1) hkq
  have hpq : p ≤ q := hpk.trans hkq
  obtain ⟨ξa, B, hξa, hξa1, hB, HG⟩ := grid_moment hd hPE hGood hMom hRn1 hk1
  obtain ⟨ξh, CH, hξh, HH⟩ := G.uniform_scale_moments_all hd q hq1
  obtain ⟨Cc, hCc, HC⟩ := zW_chain_moment hd hkc Rn
  obtain ⟨Cr, hCr, HR⟩ := refTest_moment hd (k := k) (by omega)
  set C₁ : ℝ := ((2 * Rn + 1 : ℝ) * (4 * d)) ^ (d + d) * B ^ (2 * k) with hC₁
  set C₂ : ℝ := (2 * 4 ^ m₀ : ℝ) ^ (2 * k) * max CH 0 with hC₂
  set C₃ : ℝ := ((d + d : ℕ) : ℝ) ^ (2 * k) * Cc with hC₃
  set C₅ : ℝ := (4 * d * (Rn + 1) : ℝ) ^ (2 * k) with hC₅
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hC₃0 : 0 ≤ C₃ := by positivity
  have hC₅0 : 0 ≤ C₅ := by positivity
  set Ctot : ℝ := C₁ ^ (1 / q) + C₂ ^ (1 / q) + C₃ ^ (1 / q) + Cr ^ (1 / q) + C₅ ^ (1 / q) with hCtot
  have hCtot0 : 0 ≤ Ctot := by positivity
  have hs2d : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.2 (by positivity)
  refine ⟨min (min ξa ξh) (1 / (2 * Real.sqrt (2 * d))), Ctot ^ p, by positivity, ?_⟩
  intro ξ hξ D hD
  have hξ0 : 0 < ξ := hξ.1
  have hξa' : ξ ≤ ξa := hξ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hξh' : ξ ≤ ξh := hξ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξs : ξ ≤ 1 / (2 * Real.sqrt (2 * d)) := hξ.2.trans (min_le_right _ _)
  have hξ1 : ξ ≤ 1 := hξa'.trans hξa1
  -- the exponent `α = ξ Q(ξ) ∈ [1/2, 2]`
  have hl := abs_xi_mul_distExp_sub_one_le hd hξ0
  have hsξ : Real.sqrt (2 * d) * ξ ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hξs
    linarith
  have hα1 : 1 / 2 ≤ ξ * distExp d ξ := by linarith [(abs_le.1 (hl.trans hsξ)).1]
  have hα2 : ξ * distExp d ξ ≤ 2 := by linarith [(abs_le.1 (hl.trans hsξ)).2]
  -- the level `m`
  have hξK0 : 0 < ξ ^ K := Real.rpow_pos_of_pos hξ0 K
  have hξK1 : ξ ^ K ≤ 1 := Real.rpow_le_one hξ0.le hξ1 (by linarith)
  obtain ⟨m, hm1, hm2⟩ := exists_level hξK0 hξK1 (by omega : 1 ≤ d)
  have hhalf : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
  have hm : 2 * d * (1 / 2 : ℝ) ^ m ≤ 1 := hm1.trans hξK1
  have hmK : (1 / 2 : ℝ) ^ m ≤ ξ ^ K := le_trans (le_mul_of_one_le_left hhalf (by linarith)) hm1
  have hmdK : (d : ℝ) * (1 / 2 : ℝ) ^ m ≤ ξ ^ K :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hhalf) hm1
  have h2 : ((d : ℝ) * (1 / 2 : ℝ) ^ m) ^ β ≤ ξ ^ (17 / 16 : ℝ) := by
    calc ((d : ℝ) * (1 / 2 : ℝ) ^ m) ^ β ≤ (ξ ^ K) ^ β := Real.rpow_le_rpow (by positivity) hmdK hβ0.le
      _ = ξ ^ (3 : ℝ) := by rw [← Real.rpow_mul hξ0.le, hKβ]
      _ ≤ ξ ^ (17 / 16 : ℝ) := rpow_le_rpow_of_le_one' hξ0 hξ1 (by norm_num)
  have h4 : ξ * (2 * d * (1 / 2 : ℝ) ^ m) ≤ ξ ^ (17 / 16 : ℝ) := by
    calc ξ * (2 * d * (1 / 2 : ℝ) ^ m) ≤ ξ * ξ ^ K := mul_le_mul_of_nonneg_left hm1 hξ0.le
      _ = ξ ^ (1 + K) := by rw [Real.rpow_add hξ0, Real.rpow_one]
      _ ≤ ξ ^ (17 / 16 : ℝ) := rpow_le_rpow_of_le_one' hξ0 hξ1 (by linarith)
  have h5 : (2 * d * (1 / 2 : ℝ) ^ m) ^ (1 / 2 : ℝ) ≤ ξ ^ (17 / 16 : ℝ) := by
    calc (2 * d * (1 / 2 : ℝ) ^ m) ^ (1 / 2 : ℝ) ≤ (ξ ^ K) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hm1 (by norm_num)
      _ = ξ ^ (K * (1 / 2)) := by rw [← Real.rpow_mul hξ0.le]
      _ ≤ ξ ^ (17 / 16 : ℝ) := rpow_le_rpow_of_le_one' hξ0 hξ1 (by linarith)
  have hm₀ : (d : ℝ) * (Rn + 1) ≤ 2 ^ (m₀ + 2) := by
    have h1 : m₀ < 2 ^ m₀ := Nat.lt_two_pow_self
    have h2 : 2 ^ m₀ ≤ 2 ^ (m₀ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : ((m₀ : ℕ) : ℝ) ≤ ((2 ^ (m₀ + 2) : ℕ) : ℝ) := by exact_mod_cast (h1.le.trans h2)
    rw [hm₀def] at h3; push_cast at h3; exact h3
  -- pathwise comparison
  have hpt : ∀ᵐ g ∂(normLGFLaw d), firstOrderErr ξ (rho D g).1 g R ≤ bigT D ξ β Rn m m₀ g := by
    filter_upwards [ae_continuous_zW hd] with g hg
    exact firstOrderErr_le_bigT hd D hg hξ0.le hα1 hα2 hβ0 hRn1 hRRn hm hm₀ h2 h4 h5
  -- measurability of the five terms
  have hX1 := aemeasurable_gridErr hD Rn m
  have hX2 : AEMeasurable (fun g => ENNReal.ofReal (2 * 4 ^ m₀ * ξ ^ (17 / 16 : ℝ)) *
      G.holderGrowth β (rho D g)) (normLGFLaw d) :=
    ((G.measurable_holderGrowth_rho hD.measurable β).const_mul _).aemeasurable
  have hX3 : AEMeasurable (fun g => ENNReal.ofReal ξ * (((d + d : ℕ) : ℝ≥0∞) *
      ∑' i : ℕ, incMax (fun w => zW g w) Rn (m + i + 1))) (normLGFLaw d) :=
    ((aemeasurable_chain (aemeasurable_zW hd) Rn m).const_mul _).const_mul _
  have hX4 : AEMeasurable (fun g : DistRd d => ENNReal.ofReal (ξ ^ (17 / 16 : ℝ)) *
      ENNReal.ofReal |g (SegPair.refTest d)|) (normLGFLaw d) :=
    ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      (measurable_distOn_apply (refTest d)))).const_mul _).aemeasurable
  have hX5 : AEMeasurable (fun _ : DistRd d => ENNReal.ofReal (4 * d * (Rn + 1) * ξ ^ (17 / 16 : ℝ)))
    (normLGFLaw d) := aemeasurable_const
  have hTm : AEMeasurable (bigT D ξ β Rn m m₀) (normLGFLaw d) := (((hX1.add hX2).add hX3).add hX4).add hX5
  -- the five moment bounds, each `≤ C_i (ξ^{17/16})^{2k}`
  have hY0 : 0 ≤ ξ ^ (17 / 16 : ℝ) := by positivity
  have hk0 : k ≠ 0 := by omega
  have b1 : ∫⁻ g, gridErr (rho D g) (segLenPairing g) ξ (ξ * distExp d ξ) Rn m ^ (2 * k) ∂normLGFLaw d ≤
      ENNReal.ofReal (C₁ * (ξ ^ (17 / 16 : ℝ)) ^ (2 * k)) :=
    (HG ξ ⟨hξ0, hξa'⟩ D hD m).trans (ENNReal.ofReal_le_ofReal
      (grid_arith hξ0 hξ1 (by positivity) hB hm2 hKk))
  have b2 : ∫⁻ g, (ENNReal.ofReal (2 * 4 ^ m₀ * ξ ^ (17 / 16 : ℝ)) * G.holderGrowth β (rho D g)) ^ (2 * k)
      ∂normLGFLaw d ≤ ENNReal.ofReal (C₂ * (ξ ^ (17 / 16 : ℝ)) ^ (2 * k)) := by
    have hH : ∫⁻ g, G.holderGrowth β (rho D g) ^ (2 * k) ∂normLGFLaw d ≤ ENNReal.ofReal (max CH 0) := by
      have := (HH ξ ⟨hξ0, hξh'⟩ D hD).1
      simp_rw [hqdef, ENNReal.rpow_natCast] at this
      exact this.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    simp_rw [mul_pow]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    calc ENNReal.ofReal (2 * 4 ^ m₀ * ξ ^ (17 / 16 : ℝ)) ^ (2 * k) *
          ∫⁻ g, G.holderGrowth β (rho D g) ^ (2 * k) ∂normLGFLaw d
        ≤ ENNReal.ofReal (2 * 4 ^ m₀ * ξ ^ (17 / 16 : ℝ)) ^ (2 * k) * ENNReal.ofReal (max CH 0) := by gcongr
      _ = ENNReal.ofReal (C₂ * (ξ ^ (17 / 16 : ℝ)) ^ (2 * k)) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), hC₂]
        congr 1; ring
  have b3 : ∫⁻ g, (ENNReal.ofReal ξ * (((d + d : ℕ) : ℝ≥0∞) *
      ∑' i : ℕ, incMax (fun w => zW g w) Rn (m + i + 1))) ^ (2 * k) ∂normLGFLaw d ≤
      ENNReal.ofReal (C₃ * (ξ ^ (17 / 16 : ℝ)) ^ (2 * k)) := by
    have hch := (HC m).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (chain_arith hξ0 hξ1 hK3 hmK hk24) hCc))
    simp_rw [mul_pow]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
      lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]
    calc ENNReal.ofReal ξ ^ (2 * k) * (((d + d : ℕ) : ℝ≥0∞) ^ (2 * k) *
          ∫⁻ g, (∑' i : ℕ, incMax (fun w => zW g w) Rn (m + i + 1)) ^ (2 * k) ∂normLGFLaw d)
        ≤ ENNReal.ofReal ξ ^ (2 * k) * (((d + d : ℕ) : ℝ≥0∞) ^ (2 * k) *
          ENNReal.ofReal (Cc * (ξ ^ (1 / 16 : ℝ)) ^ (2 * k))) := by gcongr
      _ = ENNReal.ofReal (C₃ * (ξ ^ (17 / 16 : ℝ)) ^ (2 * k)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hC₃]
        congr 1
        have e : ξ ^ (17 / 16 : ℝ) = ξ * ξ ^ (1 / 16 : ℝ) := by
          rw [show (17 / 16 : ℝ) = 1 + 1 / 16 by norm_num, Real.rpow_add hξ0, Real.rpow_one]
        rw [e, mul_pow]; ring
  have b4 : ∫⁻ g : DistRd d, (ENNReal.ofReal (ξ ^ (17 / 16 : ℝ)) * ENNReal.ofReal |g (SegPair.refTest d)|) ^ (2 * k)
      ∂normLGFLaw d ≤ ENNReal.ofReal (Cr * (ξ ^ (17 / 16 : ℝ)) ^ (2 * k)) := by
    have e : ∀ g : DistRd d, (ENNReal.ofReal (ξ ^ (17 / 16 : ℝ)) * ENNReal.ofReal |g (SegPair.refTest d)|) ^ (2 * k) =
        ENNReal.ofReal (ξ ^ (17 / 16 : ℝ)) ^ (2 * k) * ENNReal.ofReal (|g (SegPair.refTest d)| ^ (2 * k)) := fun g => by
      rw [mul_pow, ENNReal.ofReal_pow (abs_nonneg _)]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    calc ENNReal.ofReal (ξ ^ (17 / 16 : ℝ)) ^ (2 * k) *
          ∫⁻ g : DistRd d, ENNReal.ofReal (|g (SegPair.refTest d)| ^ (2 * k)) ∂normLGFLaw d
        ≤ ENNReal.ofReal (ξ ^ (17 / 16 : ℝ)) ^ (2 * k) * ENNReal.ofReal Cr := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_pow hY0, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have b5 : ∫⁻ _g : DistRd d, ENNReal.ofReal (4 * d * (Rn + 1) * ξ ^ (17 / 16 : ℝ)) ^ (2 * k) ∂normLGFLaw d ≤
      ENNReal.ofReal (C₅ * (ξ ^ (17 / 16 : ℝ)) ^ (2 * k)) := by
    rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_pow (by positivity), hC₅, mul_pow]
  have e1 := eLpNorm'_le_of_lintegral_pow_le hk0 hC₁0 hY0 b1
  have e2 := eLpNorm'_le_of_lintegral_pow_le hk0 hC₂0 hY0 b2
  have e3 := eLpNorm'_le_of_lintegral_pow_le hk0 hC₃0 hY0 b3
  have e4 := eLpNorm'_le_of_lintegral_pow_le hk0 hCr hY0 b4
  have e5 := eLpNorm'_le_of_lintegral_pow_le hk0 hC₅0 hY0 b5
  have hT := eLpNorm'_add5_le hX1 hX2 hX3 hX4 hX5 hq1 (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) e1 e2 e3 e4 e5
  have hT' : eLpNorm' (bigT D ξ β Rn m m₀) q (normLGFLaw d) ≤ ENNReal.ofReal (Ctot * ξ ^ (17 / 16 : ℝ)) :=
    hT.trans_eq (by rw [hCtot]; congr 1; ring)
  have hp0 : 0 < p := by linarith
  calc ∫⁻ g, firstOrderErr ξ (rho D g).1 g R ^ p ∂(normLGFLaw d)
      ≤ ∫⁻ g, bigT D ξ β Rn m m₀ g ^ p ∂(normLGFLaw d) :=
        lintegral_mono_ae (hpt.mono fun g hg => ENNReal.rpow_le_rpow hg hp0.le)
    _ = eLpNorm' (bigT D ξ β Rn m m₀) p (normLGFLaw d) ^ p := lintegral_rpow_eq_eLpNorm' _ hp0
    _ ≤ eLpNorm' (bigT D ξ β Rn m m₀) q (normLGFLaw d) ^ p :=
        ENNReal.rpow_le_rpow (eLpNorm'_le_eLpNorm'_of_exponent_le hp0 hpq _ hTm.aestronglyMeasurable) hp0.le
    _ ≤ ENNReal.ofReal (Ctot * ξ ^ (17 / 16 : ℝ)) ^ p := ENNReal.rpow_le_rpow hT' hp0.le
    _ = ENNReal.ofReal (Ctot ^ p * ξ ^ ((1 + 1 / 16) * p)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, Real.mul_rpow hCtot0 hY0,
          ← Real.rpow_mul hξ0.le]
        norm_num

/-! ## Discharge of the named inputs by the landed PG-L42, PG-L43, PG-L44 -/

/-- PG-L42 `euclid_good_event`, landed (`G/Remainder/GoodEvent.lean`). -/
theorem euclidGoodEventStmt_holds (hd : 2 ≤ d) : EuclidGoodEventStmt d := G.euclid_good_event hd

/-- PG-L42 `maxDev_moment_uniform`, landed (`G/Remainder/GoodEvent.lean`). -/
theorem maxDevMomentUniformStmt_holds (hd : 2 ≤ d) : MaxDevMomentUniformStmt d := G.maxDev_moment_uniform hd

/-- PG-L44 `pair_expansion` (landed, `G/Remainder/PairExpansion.lean`), with its named input `RemainderLqStmt`
discharged by the landed PG-L43 `remainder_Lq` (`G/Remainder/Energy.lean`); `PairExp.mpNorm`/`PairExp.omegaG` and
`G.mpNorm`/`G.omegaG` unfold to the bodies written out in `PairExpansionStmt`. -/
theorem pairExpansionStmt_holds (hd : 2 ≤ d) : PairExpansionStmt d :=
  fun hα hα1 R hR => G.pair_expansion
    (G.remainder_Lq hd (euclidGoodEventStmt_holds hd) (maxDevMomentUniformStmt_holds hd)) hd hα hα1 R hR

/-- **PF-510 `firstOrder_sup_Lp`** (F (5.10)/(5.11); PLAN-F §3, statement verbatim), unconditional for every `d ≥ 2`. -/
theorem firstOrder_sup_Lp (hd : 2 ≤ d) :
    ∀ R p : ℝ, 1 ≤ R → 1 ≤ p → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
        ∫⁻ g, firstOrderErr ξ (rho D g).1 g R ^ p ∂(normLGFLaw d) ≤
          ENNReal.ofReal (C * ξ ^ ((1 + 1 / 16) * p)) :=
  firstOrder_sup_Lp_of hd (pairExpansionStmt_holds hd) (euclidGoodEventStmt_holds hd)
    (maxDevMomentUniformStmt_holds hd)

end SmallParameterAllDim.F
