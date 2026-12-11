import PositiveQMetric.S03.Summability
import PositiveQMetric.S04.RandomCore
import PositiveQMetric.S04.LocalSupMoment
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# SV-04.15: the sharp admissible moment interval and integration arithmetic

Paper Lemma 4.5 / (4.10), text lines 1116–1119 and 1148–1172.
These local helpers prove the summability and small-order integration
steps of the source proof. They do not assert a point-distance moment
theorem without the geometric core and endpoint construction.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- The exact admissible range is `p < 2 Q / ξ`, preserving the variance
coefficient `1/2` from (4.13). -/
theorem point_moment_decay_pos {ξ Q p δ : ℝ} (hξ : 0 < ξ)
    (hpQ : p < 2 * Q / ξ) (hδ : 0 < δ) :
    0 < ξ * Q + δ - p * ξ ^ 2 / 2 := by
  have h := (lt_div_iff₀ hξ).mp hpQ
  have hprod := mul_pos hξ (sub_pos.mpr h)
  nlinarith

/-- After taking the `p`th power, the geometric decay is still strict
throughout the same full admissible interval, including `p < 1`. -/
theorem point_moment_integrated_decay_pos {ξ Q p δ : ℝ} (hξ : 0 < ξ)
    (hp : 0 < p) (hpQ : p < 2 * Q / ξ) (hδ : 0 < δ) :
    0 < p * (ξ * Q + δ) - p ^ 2 * ξ ^ 2 / 2 := by
  have h := mul_pos hp (point_moment_decay_pos hξ hpQ hδ)
  nlinarith

/-- The moment-root majorant for the Minkowski branch (`p > 1`) is
summable; the arithmetic itself holds for every positive order. -/
theorem summable_point_endpoint_roots {ξ Q p δ b : ℝ} (hξ : 0 < ξ)
    (hpQ : p < 2 * Q / ξ) (hδ : 0 < δ) (hb : 0 ≤ b) :
    Summable (fun k : ℕ => (1 + (k : ℝ)) ^ b *
      (2 : ℝ) ^ (-(ξ * Q + δ - p * ξ ^ 2 / 2) * (k : ℝ))) := by
  have h := summable_surface_connection (ξ := 1)
    (Q := ξ * Q + δ - p * ξ ^ 2 / 2) (a := 0)
    zero_lt_one (point_moment_decay_pos hξ hpQ hδ) hb
  simpa only [sub_zero, neg_mul, one_mul] using h

/-- The integrated majorant for the subadditive branch (`0 < p ≤ 1`)
is summable, again with exactly the sharp source interval. -/
theorem summable_point_endpoint_powers {ξ Q p δ b : ℝ} (hξ : 0 < ξ)
    (hp : 0 < p) (hpQ : p < 2 * Q / ξ) (hδ : 0 < δ) (hb : 0 ≤ b) :
    Summable (fun k : ℕ => (1 + (k : ℝ)) ^ b *
      (2 : ℝ) ^ (-(p * (ξ * Q + δ) - p ^ 2 * ξ ^ 2 / 2) * (k : ℝ))) := by
  have h := summable_surface_connection (ξ := 1)
    (Q := p * (ξ * Q + δ) - p ^ 2 * ξ ^ 2 / 2) (a := 0)
    zero_lt_one (point_moment_integrated_decay_pos hξ hp hpQ hδ) hb
  simpa only [sub_zero, neg_mul, one_mul] using h

/-- A finite upper logarithmic limsup gives the exact global upper growth
bound used in SV-04.14–15. This proves the `Cδ` step instead of assuming a
point-exponent limit or a normalizer ratio estimate. -/
theorem point_normalizer_upper_growth (b : ℕ → ℝ) (hb : ∀ n, 0 < b n)
    (hbounded : atTop.IsBoundedUnder (· ≤ ·)
      (fun n : ℕ => Real.log (b n) / Real.log 2 / (n : ℝ)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, b n ≤ C * (2 : ℝ) ^
      ((limsup (fun k : ℕ => Real.log (b k) / Real.log 2 / (k : ℝ)) atTop + δ) * (n : ℝ)) := by
  let γ := limsup (fun k : ℕ => Real.log (b k) / Real.log 2 / (k : ℝ)) atTop
  have hevent : ∀ᶠ n : ℕ in atTop, Real.log (b n) / Real.log 2 / (n : ℝ) < γ + δ :=
    eventually_lt_of_limsup_lt (by dsimp [γ]; linarith) hbounded
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hevent.and (eventually_ge_atTop 1))
  let g : ℕ → ℝ := fun n => b n / (2 : ℝ) ^ ((γ + δ) * (n : ℝ))
  have hg : ∀ n, 0 ≤ g n := fun n => div_nonneg (hb n).le (by positivity)
  let C := 1 + ∑ k ∈ Finset.range N, g k
  have hC1 : 1 ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hg k)
  refine ⟨C, by linarith, fun n => ?_⟩
  change b n ≤ C * (2 : ℝ) ^ ((γ + δ) * (n : ℝ))
  by_cases hn : N ≤ n
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (hN n hn).2
    have h1 := (div_lt_iff₀ hn0).mp (hN n hn).1
    have h2 := (div_lt_iff₀ hlog2).mp h1
    have hbpow : b n ≤ (2 : ℝ) ^ ((γ + δ) * (n : ℝ)) := by
      rw [← Real.exp_log (hb n), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      nlinarith
    exact hbpow.trans (le_mul_of_one_le_left (by positivity) hC1)
  · have hn' : n ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hsingle : g n ≤ ∑ k ∈ Finset.range N, g k :=
      Finset.single_le_sum (fun k _ => hg k) hn'
    have hgC : g n ≤ C := by dsimp [C]; linarith
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((γ + δ) * (n : ℝ)))).mp hgC

/-- The raw-chain coefficient normalization used in SV-04.14–15 follows
from a limsup upper growth estimate, without any normalizer ratio bound. -/
theorem point_chain_coefficient_le {b : ℕ → ℝ} {χ δ C : ℝ}
    (hb : ∀ j, b j ≤ C * (2 : ℝ) ^ ((-χ + δ) * (j : ℝ)))
    {n k : ℕ} (hkn : k ≤ n) :
    (2 : ℝ) ^ (-(k : ℝ)) * b (n - k) /
        (2 : ℝ) ^ ((-χ + δ) * (n : ℝ)) ≤
      C * (2 : ℝ) ^ (-(1 - χ + δ) * (k : ℝ)) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have heq : (2 : ℝ) ^ (-(k : ℝ)) *
      (2 : ℝ) ^ ((-χ + δ) * ((n - k : ℕ) : ℝ)) /
        (2 : ℝ) ^ ((-χ + δ) * (n : ℝ)) =
      (2 : ℝ) ^ (-(1 - χ + δ) * (k : ℝ)) := by
    rw [← Real.rpow_add htwo, ← Real.rpow_sub htwo]
    congr 1
    rw [Nat.cast_sub hkn]
    ring
  calc
    _ ≤ (2 : ℝ) ^ (-(k : ℝ)) *
        (C * (2 : ℝ) ^ ((-χ + δ) * ((n - k : ℕ) : ℝ))) /
          (2 : ℝ) ^ ((-χ + δ) * (n : ℝ)) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hb (n-k)) (Real.rpow_nonneg htwo.le _))
        (Real.rpow_nonneg htwo.le _)
    _ = C * ((2 : ℝ) ^ (-(k : ℝ)) *
        (2 : ℝ) ^ ((-χ + δ) * ((n - k : ℕ) : ℝ)) /
          (2 : ℝ) ^ ((-χ + δ) * (n : ℝ))) := by ring
    _ = _ := by rw [heq]

open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ

/-- Normalize the actual macroscopic core using only upper limsup growth.
The remaining depth factor is explicit and at most exponential by the
proved containing-box count. No ratio estimate for `b` is used. -/
theorem macroscopic_good_core_normalized {d : ℕ} (hd : 3 ≤ d)
    {Good : Set (Zd d)} (hf : Goodᶜ.Finite) {B j n : ℕ} (hjn : j ≤ n)
    (hs : SmallClusters Good (B * (1 + j) ^ 2))
    {R ξ χ δ C S : ℝ} (hR : 0 ≤ R) (hξ : 0 ≤ ξ)
    {b : ℕ → ℝ} (hb0 : ∀ k, 0 ≤ b k)
    (hb : ∀ k, b k ≤ C * (2 : ℝ) ^ ((-χ + δ) * (k : ℝ)))
    {V U : Set (Rd d)} (hVo : IsOpen V) (hV : V ⊆ cbox 0 R)
    (hbuffer : ∀ w ∈ V, obox w
      ((((B * (1 + j) ^ 2 : ℕ) : ℝ) + 4) * rscale j) ⊆ U)
    {u v : Zd d} (hu : u ∈ infCluster Good) (hv : v ∈ infCluster Good)
    (hjoin : JoinedIn V (latPt (rscale j) u) (latPt (rscale j) v))
    {φ ψ : Rd d → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hFine : ∀ a ∈ Good, ∀ a', LAdj a a' →
      lfppDistOn ξ φ (obox (latPt (rscale j) a) (2 * rscale j))
        (latPt (rscale j) a) (latPt (rscale j) a') ≤ rscale j * b (n-j))
    (hCoarse : ∀ z ∈ U, ψ z ≤ S) :
    weightedDistanceIn ξ (fun z => φ z + ψ z) U
      (latPt (rscale j) u) (latPt (rscale j) v) ≤ ENNReal.ofReal
        (C * (2 * R + 2 * (B : ℝ) + 7) ^ d * (4 : ℝ) ^ (d * j) *
          (2 : ℝ) ^ (-(1 - χ + δ) * (j : ℝ)) * Real.exp (ξ * S) *
          (2 : ℝ) ^ ((-χ + δ) * (n : ℝ))) := by
  have hraw := macroscopic_good_core_cost hd hf hs (rscale_pos j) hξ (hb0 (n-j))
    hVo hV hbuffer hu hv hjoin hφ hψ (fun a ha _ => hFine a ha) hCoarse
  have hscale : (2 : ℝ) ^ (-(j : ℝ)) = rscale j := by
    simpa only [dyadicScale, NNReal.coe_natCast] using dyadicScale_nat j
  have hcoeff := point_chain_coefficient_le hb hjn
  rw [hscale] at hcoeff
  have hcoeff' := (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
    ((-χ + δ) * (n : ℝ)))).mp hcoeff
  have hcount := macroscopic_good_core_count_le hR B d j
  refine hraw.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ ((2 * R + 2 * (B : ℝ) + 7) ^ d * (4 : ℝ) ^ (d * j)) *
        Real.exp (ξ * S) *
        (C * (2 : ℝ) ^ (-(1 - χ + δ) * (j : ℝ)) *
          (2 : ℝ) ^ ((-χ + δ) * (n : ℝ))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hcount (Real.exp_nonneg _)) hcoeff'
        (mul_nonneg (rscale_pos j).le (hb0 (n-j))) (by positivity)
    _ = _ := by ring

/-- Small-order powers are subadditive on every finite sum. This is the
correct substitute for Minkowski when the moment root is a quasinorm. -/
theorem finsetSum_rpow_le_sum_rpow {ι : Type*} (s : Finset ι)
    (z : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, z i) ^ p ≤ ∑ i ∈ s, z i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans (add_le_add le_rfl ih)

/-- The finite partial sums in the `0 < p ≤ 1` argument can be integrated
termwise after applying power subadditivity. -/
theorem lintegral_finsetSum_rpow_le {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Finset ι) {z : ι → Ω → ℝ≥0∞}
    (hz : ∀ i ∈ s, AEMeasurable (z i) P) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (∫⁻ ω, (∑ i ∈ s, z i ω) ^ p ∂P) ≤
      ∑ i ∈ s, ∫⁻ ω, z i ω ^ p ∂P := by
  calc
    _ ≤ ∫⁻ ω, ∑ i ∈ s, z i ω ^ p ∂P :=
      lintegral_mono fun ω => finsetSum_rpow_le_sum_rpow s (fun i => z i ω) hp hp1
    _ = _ := lintegral_finsetSum' s fun i hi => (hz i hi).pow_const p

/-- Countable power subadditivity for `0 < p ≤ 1`, obtained by passing
through the actual finite partial sums in `ℝ≥0∞`. -/
theorem tsum_rpow_le_tsum_rpow {ι : Type*} (z : ι → ℝ≥0∞)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (∑' i, z i) ^ p ≤ ∑' i, z i ^ p := by
  change (ENNReal.orderIsoRpow p hp) (∑' i, z i) ≤ _
  rw [ENNReal.tsum_eq_iSup_sum, OrderIso.map_iSup]
  apply iSup_le
  intro s
  exact (finsetSum_rpow_le_sum_rpow s z hp hp1).trans (ENNReal.sum_le_tsum s)

/-- Monotone integration of the endpoint series in the subadditive
branch. This applies directly to the infinite nonnegative chain bound. -/
theorem lintegral_tsum_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {z : ℕ → Ω → ℝ≥0∞}
    (hz : ∀ i, AEMeasurable (z i) P) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (∫⁻ ω, (∑' i, z i ω) ^ p ∂P) ≤ ∑' i, ∫⁻ ω, z i ω ^ p ∂P := by
  calc
    _ ≤ ∫⁻ ω, ∑' i, z i ω ^ p ∂P :=
      lintegral_mono fun ω => tsum_rpow_le_tsum_rpow (fun i => z i ω) hp hp1
    _ = _ := lintegral_tsum fun i => (hz i).pow_const p

/-- Finite Minkowski inequality in the nonnegative moment-root form,
using the pinned library's inequality directly. -/
theorem lintegral_finsetSum_root_le {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Finset ι) {z : ι → Ω → ℝ≥0∞}
    (hz : ∀ i, AEMeasurable (z i) P) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, (∑ i ∈ s, z i ω) ^ p ∂P) ^ (1 / p) ≤
      ∑ i ∈ s, (∫⁻ ω, z i ω ^ p ∂P) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  induction s using Finset.induction_on with
  | empty => simp [hp0]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hs : AEMeasurable (fun ω => ∑ j ∈ s, z j ω) P :=
        Finset.aemeasurable_fun_sum s fun j _ => hz j
      have h := ENNReal.lintegral_Lp_add_le (hz i) hs hp
      exact h.trans (add_le_add le_rfl ih)

/-- Countable Minkowski inequality for the endpoint series, obtained from
finite partial sums and monotone convergence, with no assumption that the
series already has a finite moment. -/
theorem lintegral_tsum_root_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {z : ℕ → Ω → ℝ≥0∞}
    (hz : ∀ i, AEMeasurable (z i) P) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, (∑' i, z i ω) ^ p ∂P) ^ (1 / p) ≤
      ∑' i, (∫⁻ ω, z i ω ^ p ∂P) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hm : ∀ n : ℕ, AEMeasurable
      (fun ω => (∑ i ∈ Finset.range n, z i ω) ^ p) P :=
    fun n => (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ => hz i).pow_const p
  have hmono : Monotone (fun n : ℕ => fun ω => (∑ i ∈ Finset.range n, z i ω) ^ p) := by
    intro n m hnm ω
    exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hnm)) hp0.le
  have hpow : ∀ ω, (∑' i, z i ω) ^ p =
      ⨆ n : ℕ, (∑ i ∈ Finset.range n, z i ω) ^ p := by
    intro ω
    rw [ENNReal.tsum_eq_iSup_nat]
    exact (ENNReal.orderIsoRpow p hp0).map_iSup _
  calc
    _ = (∫⁻ ω, ⨆ n : ℕ, (∑ i ∈ Finset.range n, z i ω) ^ p ∂P) ^ (1 / p) := by
      congr 1
      exact lintegral_congr hpow
    _ = (⨆ n : ℕ, ∫⁻ ω, (∑ i ∈ Finset.range n, z i ω) ^ p ∂P) ^ (1 / p) := by
      rw [lintegral_iSup' hm (Filter.Eventually.of_forall fun ω n m hnm => hmono hnm ω)]
    _ = ⨆ n : ℕ, (∫⁻ ω, (∑ i ∈ Finset.range n, z i ω) ^ p ∂P) ^ (1 / p) :=
      (ENNReal.orderIsoRpow (1 / p) (one_div_pos.mpr hp0)).map_iSup _
    _ ≤ _ := iSup_le fun n => (lintegral_finsetSum_root_le P (Finset.range n) hz hp).trans
      (ENNReal.sum_le_tsum (Finset.range n))

/-- Exact scalar arithmetic in the endpoint moment calculation. The
variance exponent remains `p² ξ²/2`, with no Hölder loss. -/
theorem point_endpoint_moment_coefficient (k : ℕ) (a b C ξ Q δ p : ℝ) :
    (((1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(ξ * Q + δ) * (k : ℝ))) ^ p) *
        (C * (1 + (k : ℝ)) ^ b * (2 : ℝ) ^ (p ^ 2 * ξ ^ 2 * (k : ℝ) / 2)) =
      C * (1 + (k : ℝ)) ^ (a * p + b) *
        (2 : ℝ) ^ (-(p * (ξ * Q + δ) - p ^ 2 * ξ ^ 2 / 2) * (k : ℝ)) := by
  have hk : 0 < 1 + (k : ℝ) := by positivity
  rw [Real.mul_rpow (Real.rpow_nonneg hk.le _) (by positivity),
    ← Real.rpow_mul hk.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = C * ((1 + (k : ℝ)) ^ (a * p) * (1 + (k : ℝ)) ^ b) *
        ((2 : ℝ) ^ ((-(ξ * Q + δ) * (k : ℝ)) * p) *
          (2 : ℝ) ^ (p ^ 2 * ξ ^ 2 * (k : ℝ) / 2)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hk, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2
      ring

/-- Taking the moment root gives precisely the geometric decay used by
the Minkowski branch of (4.10). -/
theorem point_endpoint_root_coefficient (k : ℕ) (a b ξ Q δ : ℝ)
    {C p : ℝ} (hC : 0 ≤ C) (hp : 0 < p) :
    (C * (1 + (k : ℝ)) ^ (a * p + b) *
        (2 : ℝ) ^ (-(p * (ξ * Q + δ) - p ^ 2 * ξ ^ 2 / 2) * (k : ℝ))) ^ (1 / p) =
      C ^ (1 / p) * (1 + (k : ℝ)) ^ (a + b / p) *
        (2 : ℝ) ^ (-(ξ * Q + δ - p * ξ ^ 2 / 2) * (k : ℝ)) := by
  have hk : 0 < 1 + (k : ℝ) := by positivity
  rw [Real.mul_rpow (mul_nonneg hC (by positivity)) (by positivity),
    Real.mul_rpow hC (by positivity), ← Real.rpow_mul hk.le,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2 <;> field_simp

/-- Uniform integration of the actual endpoint coefficient series from
the local Gaussian supremum moment estimate. This is the analytic step of
SV-04.15, valid for the entire sharp interval, including orders below one.
`Z k` is the positive exponential of the local coarse supremum. -/
theorem exists_endpoint_series_moment_bound {ξ Q p δ a b C : ℝ}
    (hξ : 0 < ξ) (hp : 0 < p) (hpQ : p < 2 * Q / ξ) (hδ : 0 < δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) {Z : ℕ → Ω → ℝ≥0∞},
      (∀ k, AEMeasurable (Z k) P) →
      (∀ k : ℕ, (∫⁻ ω, Z k ω ^ p ∂P) ≤ ENNReal.ofReal
        (C * (1 + (k : ℝ)) ^ b * (2 : ℝ) ^ (p ^ 2 * ξ ^ 2 * (k : ℝ) / 2))) →
      (∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal
        ((1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(ξ * Q + δ) * (k : ℝ))) *
          Z k ω) ^ p ∂P) ≤ ENNReal.ofReal K := by
  let f : ℕ → ℝ := fun k => C * (1 + (k : ℝ)) ^ (a * p + b) *
    (2 : ℝ) ^ (-(p * (ξ * Q + δ) - p ^ 2 * ξ ^ 2 / 2) * (k : ℝ))
  let g : ℕ → ℝ := fun k => C ^ (1 / p) * (1 + (k : ℝ)) ^ (a + b / p) *
    (2 : ℝ) ^ (-(ξ * Q + δ - p * ξ ^ 2 / 2) * (k : ℝ))
  have hf : Summable f := by
    simpa only [f, mul_assoc] using
      (summable_point_endpoint_powers hξ hp hpQ hδ (by positivity : 0 ≤ a * p + b)).mul_left C
  have hg : Summable g := by
    simpa only [g, mul_assoc] using
      (summable_point_endpoint_roots hξ hpQ hδ (by positivity : 0 ≤ a + b / p)).mul_left (C ^ (1 / p))
  have hf0 : ∀ k, 0 ≤ f k := fun k => by dsimp [f]; positivity
  have hg0 : ∀ k, 0 ≤ g k := fun k => by dsimp [g]; positivity
  have hfsum : 0 ≤ ∑' k, f k := tsum_nonneg hf0
  have hgsum : 0 ≤ ∑' k, g k := tsum_nonneg hg0
  let K := if p ≤ 1 then (∑' k, f k) + 1 else ((∑' k, g k) + 1) ^ p
  have hK : 0 < K := by
    dsimp [K]
    split_ifs
    · linarith
    · exact Real.rpow_pos_of_pos (by linarith) p
  refine ⟨K, hK, fun {Ω} _ P {Z} hZ hmoment => ?_⟩
  let z : ℕ → Ω → ℝ≥0∞ := fun k ω => ENNReal.ofReal
    ((1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(ξ * Q + δ) * (k : ℝ))) * Z k ω
  have hz : ∀ k, AEMeasurable (z k) P := fun k => aemeasurable_const.mul (hZ k)
  have hzbound : ∀ k, (∫⁻ ω, z k ω ^ p ∂P) ≤ ENNReal.ofReal (f k) := by
    intro k
    simp only [z, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    rw [lintegral_const_mul'' _ ((hZ k).pow_const p)]
    calc
      _ ≤ (ENNReal.ofReal ((1 + (k : ℝ)) ^ a *
          (2 : ℝ) ^ (-(ξ * Q + δ) * (k : ℝ)))) ^ p *
          ENNReal.ofReal (C * (1 + (k : ℝ)) ^ b *
            (2 : ℝ) ^ (p ^ 2 * ξ ^ 2 * (k : ℝ) / 2)) :=
        by gcongr; exact hmoment k
      _ = ENNReal.ofReal (f k) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
          ← ENNReal.ofReal_mul (by positivity)]
        exact congrArg ENNReal.ofReal (point_endpoint_moment_coefficient k a b C ξ Q δ p)
  by_cases hp1 : p ≤ 1
  · calc
      _ ≤ ∑' k, ∫⁻ ω, z k ω ^ p ∂P := lintegral_tsum_rpow_le P hz hp hp1
      _ ≤ ∑' k, ENNReal.ofReal (f k) := ENNReal.tsum_le_tsum hzbound
      _ = ENNReal.ofReal (∑' k, f k) := (ENNReal.ofReal_tsum_of_nonneg hf0 hf).symm
      _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (by simp [K, hp1])
  · have hroot : (∫⁻ ω, (∑' k, z k ω) ^ p ∂P) ^ (1 / p) ≤
        ENNReal.ofReal ((∑' k, g k) + 1) := by
      calc
        _ ≤ ∑' k, (∫⁻ ω, z k ω ^ p ∂P) ^ (1 / p) :=
          lintegral_tsum_root_le P hz (le_of_not_ge hp1)
        _ ≤ ∑' k, ENNReal.ofReal (g k) := ENNReal.tsum_le_tsum fun k => by
          calc
            _ ≤ (ENNReal.ofReal (f k)) ^ (1 / p) :=
              ENNReal.rpow_le_rpow (hzbound k) (by positivity)
            _ = ENNReal.ofReal (g k) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (hf0 k) (by positivity)]
              exact congrArg ENNReal.ofReal
                (point_endpoint_root_coefficient k a b ξ Q δ hC hp)
        _ = ENNReal.ofReal (∑' k, g k) := (ENNReal.ofReal_tsum_of_nonneg hg0 hg).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
    have hh := ENNReal.rpow_le_rpow hroot hp.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by linarith) hp.le] at hh
    simpa only [K, ite_eq_right hp1] using hh

/-- Apply the endpoint-series estimate to the literal exponential of a
real local supremum. The only moment used is order `pξ` of that supremum;
no larger order of a point distance is assumed. -/
theorem exists_endpoint_exp_series_moment_bound {ξ Q p δ a b C : ℝ}
    (hξ : 0 < ξ) (hp : 0 < p) (hpQ : p < 2 * Q / ξ) (hδ : 0 < δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) {S : ℕ → Ω → ℝ},
      (∀ k, Integrable (fun ω => Real.exp (p * ξ * S k ω)) P) →
      (∀ k : ℕ, (∫ ω, Real.exp (p * ξ * S k ω) ∂P) ≤
        C * (1 + (k : ℝ)) ^ b * (2 : ℝ) ^ (p ^ 2 * ξ ^ 2 * (k : ℝ) / 2)) →
      (∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal
        ((1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(ξ * Q + δ) * (k : ℝ))) *
          ENNReal.ofReal (Real.exp (ξ * S k ω))) ^ p ∂P) ≤ ENNReal.ofReal K := by
  obtain ⟨K, hK, h⟩ := exists_endpoint_series_moment_bound hξ hp hpQ hδ ha hb hC
  refine ⟨K, hK, fun {Ω} _ P {S} hI hB => ?_⟩
  let Z : ℕ → Ω → ℝ≥0∞ := fun k ω => ENNReal.ofReal (Real.exp (ξ * S k ω))
  have hZ : ∀ k, AEMeasurable (Z k) P := by
    intro k
    have hh := ((hI k).aemeasurable.pow_const (1 / p)).ennreal_ofReal
    convert hh using 1
    ext ω
    dsimp [Z]
    rw [← Real.exp_mul]
    congr 2
    field_simp
  have hmoment : ∀ k : ℕ, (∫⁻ ω, Z k ω ^ p ∂P) ≤ ENNReal.ofReal
      (C * (1 + (k : ℝ)) ^ b * (2 : ℝ) ^ (p ^ 2 * ξ ^ 2 * (k : ℝ) / 2)) := by
    intro k
    have heq : (fun ω => Z k ω ^ p) = fun ω => ENNReal.ofReal (Real.exp (p * ξ * S k ω)) := by
      funext ω
      dsimp [Z]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hp.le, ← Real.exp_mul]
      congr 2
      ring
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hI k)
      (Filter.Eventually.of_forall fun ω => Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hB k)
  exact h P hZ hmoment

/-- The actual white-noise sharp endpoint series in SV-04.15 has a
uniform finite `p` moment, with no moment input left from §2. The
deterministic center can be any point of the ambient space. -/
theorem sharp_endpoint_series_moment_bound {d : ℕ} [NeZero d]
    (K : NoiseKernel d) {ξ Q p δ A t a : ℝ}
    (hξ : 0 < ξ) (hp : 0 < p) (hpQ : p < 2 * Q / ξ) (hδ : 0 < δ)
    (hA : 0 < A) (ht : 0 ≤ t) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W →
      ∀ {H : ℕ → Space d → Ω → ℝ},
      (∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (H k)) → ∀ x : Space d,
      (∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal
        ((1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(ξ * Q + δ) * (k : ℝ))) *
          ENNReal.ofReal (Real.exp (ξ * (⨆ z : HigherDimLFPP.Osc.box x
            (A * (1 + (k : ℝ)) ^ t * (2 : ℝ) ^ (-(k : ℝ))), H k z ω)))) ^ p ∂P)
              ≤ ENNReal.ofReal C := by
  obtain ⟨C₀, b, hC₀, hb, hlocal⟩ :=
    s04_sharp_exp_localSup_integral_le_of_whiteNoise K (mul_pos hp hξ) hA ht
  obtain ⟨C, hC, hseries⟩ := exists_endpoint_exp_series_moment_bound
    hξ hp hpQ hδ ha hb.le hC₀.le
  refine ⟨C, hC, fun {Ω} _ {P W} hW {H} hH x => ?_⟩
  apply hseries P
  · exact fun k => (hlocal hW hH k x).1
  · intro k
    simpa only [mul_pow, mul_assoc] using (hlocal hW hH k x).2

end PositiveQMetric

#print axioms PositiveQMetric.point_moment_decay_pos
#print axioms PositiveQMetric.point_moment_integrated_decay_pos
#print axioms PositiveQMetric.summable_point_endpoint_roots
#print axioms PositiveQMetric.summable_point_endpoint_powers
#print axioms PositiveQMetric.lintegral_finsetSum_rpow_le

#print axioms PositiveQMetric.point_chain_coefficient_le

#print axioms PositiveQMetric.tsum_rpow_le_tsum_rpow
#print axioms PositiveQMetric.lintegral_tsum_rpow_le

#print axioms PositiveQMetric.macroscopic_good_core_normalized

#print axioms PositiveQMetric.lintegral_finsetSum_root_le
#print axioms PositiveQMetric.lintegral_tsum_root_le

#print axioms PositiveQMetric.point_normalizer_upper_growth
#print axioms PositiveQMetric.point_endpoint_moment_coefficient
#print axioms PositiveQMetric.point_endpoint_root_coefficient
#print axioms PositiveQMetric.exists_endpoint_series_moment_bound
#print axioms PositiveQMetric.exists_endpoint_exp_series_moment_bound
#print axioms PositiveQMetric.sharp_endpoint_series_moment_bound
