import PositiveQMetric.S18.OutputCount
import PositiveQMetric.S18.ShiftedCount
import PositiveQMetric.S18.GaussianCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PositiveQMetric.S21.ChargedIntervals
import PositiveQMetric.S21.CountNumerics

/-!
# SV-21.13, SV-21.16, SV-21.17: the finite counts of Theorem 13.46

Theorem 13.46, paper pp. 96–97, text lines 5106–5138 (displays (13.30),
(13.31) reused with the one-sided constants).

* SV-21.13 (`s21_weighted_output_lower_count`): every `k`-subset of the visited
  labels is an allowed input; the size-stratified count of output events
  satisfies `Σ_{m=m₀}^k q^m A_m ≥ c_k v^k` with the explicit deterministic
  `c_k = (2^(k+1) k!)⁻¹`, once `N ≥ 2k` (`s21_visited_card_large`, which holds
  for all small `ε` by `s21_eventually_two_k_le`).
* SV-21.16 (`s21_active_universe_card_le`, `s21_shifted_output_count_le`):
  the active-universe bound from charged intervals (SV-21.15), the hybrid
  surgery ledger and the target endpoint lower bound; then the finite count
  `B_m ≤ C_k q^{-(m-r_m)}`.
* SV-21.17 (`s21_gaussian_output_moment`): the CM/Hölder bound
  `q^m E[A_m] ≤ C ε^{γ m}`, reusing the checked SV-18.22/23 helpers.

All three are finite/real statements about the actual counts; the geometric
inputs (output map, surgery ledger, shifted-event identification) are explicit
hypotheses whose producers are named in each docstring.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- Every fixed power of `log ε⁻¹` is dominated by a positive power of `ε`.
Same statement and proof as the SV-18.23 helper `s18_log_power_decay`
(`S18/B_23.lean`), restated here because that module does not currently
compile (its later declarations are mid-edit by their owner). -/
theorem s21_log_power_decay (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ => (Real.log ε⁻¹) ^ n * ε ^ r) (𝓝[>] 0) (𝓝 0) := by
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (n : ℝ)
    (neg_lt_zero.mpr hr)).tendsto_div_nhds_zero
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with ε hε hε1
  simp only [Real.rpow_natCast, Real.rpow_neg hε.le, div_inv_eq_mul,
    abs_of_nonpos (Real.log_nonpos hε.le hε1.le), Real.log_inv]

open Classical in
/-- Finite event counts are integrable (local copy of the SV-18.23 helper). -/
theorem s21_integrable_finite_event_count {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Finset ι)
    (E : ι → Set Ω) (hE : ∀ i ∈ S, MeasurableSet (E i)) :
    Integrable (fun ω => ((S.filter (fun i => ω ∈ E i)).card : ℝ)) P := by
  have hpoint : (fun ω => ∑ i ∈ S, (E i).indicator (fun _ => (1 : ℝ)) ω) =
      (fun ω => ((S.filter (fun i => ω ∈ E i)).card : ℝ)) := by
    funext ω
    simp only [Set.indicator_apply, Finset.sum_boole]
  rw [← hpoint]
  exact integrable_finsetSum S (fun i hi => (integrable_const (1 : ℝ)).indicator (hE i hi))

open Classical in
/-- Expectation of a finite event count is the sum of the probabilities. -/
theorem s21_integral_finite_event_count {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Finset ι)
    (E : ι → Set Ω) (hE : ∀ i ∈ S, MeasurableSet (E i)) :
    (∫ ω, ((S.filter (fun i => ω ∈ E i)).card : ℝ) ∂P) =
      ∑ i ∈ S, P.real (E i) := by
  have hpoint : (fun ω => ∑ i ∈ S, (E i).indicator (fun _ => (1 : ℝ)) ω) =
      (fun ω => ((S.filter (fun i => ω ∈ E i)).card : ℝ)) := by
    funext ω
    simp only [Set.indicator_apply, Finset.sum_boole]
  rw [← hpoint, integral_finsetSum S
    (fun i hi => (integrable_const (1 : ℝ)).indicator (hE i hi))]
  exact Finset.sum_congr rfl (fun i hi => integral_indicator_one (hE i hi))

/-- SV-21.13 numerical precondition: `Nq ≥ v`, `q ≤ ε^θ` and `2k ≤ v ε^{-θ}`
force `N ≥ 2k`. -/
theorem s21_visited_card_large {N k : ℕ} {q v ε θ : ℝ} (hε : 0 < ε)
    (hunit : v ≤ (N : ℝ) * q) (hqε : q ≤ ε ^ θ)
    (hlarge : (2 * k : ℝ) ≤ v * ε ^ (-θ)) : 2 * k ≤ N := by
  have hεθ : 0 < ε ^ θ := Real.rpow_pos_of_pos hε θ
  have h1 : v * ε ^ (-θ) ≤ (N : ℝ) := by
    rw [Real.rpow_neg hε.le]
    have hv : v ≤ (N : ℝ) * ε ^ θ :=
      hunit.trans (mul_le_mul_of_nonneg_left hqε (Nat.cast_nonneg N))
    calc v * (ε ^ θ)⁻¹ ≤ (N : ℝ) * ε ^ θ * (ε ^ θ)⁻¹ :=
          mul_le_mul_of_nonneg_right hv (inv_nonneg.mpr hεθ.le)
      _ = N := by field_simp
  exact_mod_cast hlarge.trans h1

/-- SV-21.13: `v_ε ε^{-θ₀} = c_v (log ε⁻¹)^{-2} ε^{-θ₀}` eventually exceeds
`2k`, so `N ≥ 2k` for all sufficiently small `ε`. -/
theorem s21_eventually_two_k_le (k : ℕ) {cv θ : ℝ} (hcv : 0 < cv) (hθ : 0 < θ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (2 * k : ℝ) ≤ cv / (Real.log ε⁻¹) ^ 2 * ε ^ (-θ) := by
  have hlim := s21_log_power_decay 2 hθ
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (Real.log ε⁻¹) ^ 2 * ε ^ θ < cv / (2 * k + 1) :=
    hlim.eventually (eventually_lt_nhds (by positivity))
  filter_upwards [hsmall, self_mem_nhdsWithin,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with ε hε hε0 hε1
  have hε0 : (0 : ℝ) < ε := hε0
  have hlog : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε0).mpr hε1)
  have hεθ : 0 < ε ^ θ := Real.rpow_pos_of_pos hε0 θ
  have hprod : 0 < (Real.log ε⁻¹) ^ 2 * ε ^ θ := by positivity
  have hk : (2 * k : ℝ) ≤ cv / ((Real.log ε⁻¹) ^ 2 * ε ^ θ) := by
    rw [le_div_iff₀ hprod]
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * k + 1)).mp hε
    nlinarith
  rw [Real.rpow_neg hε0.le]
  calc (2 * k : ℝ) ≤ cv / ((Real.log ε⁻¹) ^ 2 * ε ^ θ) := hk
    _ = cv / (Real.log ε⁻¹) ^ 2 * (ε ^ θ)⁻¹ := by field_simp

/-- **SV-21.13** (size-stratified lower count). `visited` is the visited label
set of a fixed bin (its `N` labels), contained in the deterministic label
universe `labels`. `out` is the SV-21.10 output map on all `k`-subsets of the
visited labels, with `out I ⊆ I`, the SV-21.12 survival floor `m₀ ≤ |out I|`
and the output event `A_{out I}(h)`. Then the weighted count of output events
`A_m = #{Z ⊆ labels : |Z| = m, A_Z(h)}` satisfies (13.30)'s lower bound with
the deterministic constant `c_k = (2^(k+1) k!)⁻¹`, independent of `ε`, the
endpoint-menu pair and the bin. -/
theorem s21_weighted_output_lower_count {α : Type*} [DecidableEq α]
    (labels visited : Finset α) (hsub : visited ⊆ labels) (k m₀ : ℕ)
    (Aevent : Finset α → Prop) [DecidablePred Aevent]
    (out : Finset α → Finset α)
    (hout : ∀ I ∈ visited.powersetCard k,
      out I ⊆ I ∧ m₀ ≤ (out I).card ∧ Aevent (out I))
    {q v : ℝ} (hq : 0 ≤ q) (hv : 0 < v) (hv1 : v ≤ 1)
    (hunit : v ≤ (visited.card : ℝ) * q) (hN : 2 * k ≤ visited.card) (hk : 1 ≤ k) :
    ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ))⁻¹ * v ^ k ≤
      ∑ m ∈ Finset.Icc m₀ k,
        q ^ m * (((labels.powersetCard m).filter Aevent).card : ℝ) := by
  classical
  have hN0 : 0 < visited.card := by omega
  have hlarge : ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ))⁻¹ * (visited.card : ℝ) ^ k ≤
      ((visited.powersetCard k).card : ℝ) := by
    rw [Finset.card_powersetCard]
    exact half_subsets_card_lower_bound hN (by
      have : (0 : ℝ) ≤ (visited.card.choose k : ℝ) := Nat.cast_nonneg _
      linarith)
  have hbase := weighted_output_count_by_size visited (visited.powersetCard k) k m₀
    (Finset.Subset.refl _) out (fun t ht => (hout t ht).1) (fun t ht => (hout t ht).2.1)
    hq hv hv1 hunit hN0 hlarge
  refine hbase.trans (Finset.sum_le_sum fun m _ => ?_)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq m)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro o ho
  obtain ⟨hoimg, hocard⟩ := Finset.mem_filter.mp ho
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hoimg
  obtain ⟨hIsub, -⟩ := Finset.mem_powersetCard.mp hI
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨((hout I hI).1.trans hIsub).trans hsub, hocard⟩, (hout I hI).2.2⟩

/-- **SV-21.16, active-universe bound.** `act` is the set of labels active in
some shifted output, `Z₀` a target output with `|Z₀| ≤ k`. Each label of
`act \ Z₀` has an active parameter interval `[a i, b i] ⊆ [0,T]` of the
common selected path containing its own-region time charge `H i`
(`volume (H i) ≥ b₀ q S`), and distinct labels have disjoint charges. The
hypothesis `hledger` is the surgery/restoration upper ledger for every
disjoint-interior subfamily (shortcut insertion along the selected intervals
plus the hybrid restoration of Lemma 13.37 at the target field), and
`hlower` the target endpoint lower bound from (13.38) together with
`L_{H₀} ≥ L_h` (SV-21.14). Then `|act| ≤ (1 + 5(2A+1)/((C-c₁)b₀)) k`. -/
theorem s21_active_universe_card_le {ι : Type*} [DecidableEq ι]
    (act Z₀ : Finset ι) (k : ℕ) (hk : 1 ≤ k) (hZ₀ : Z₀.card ≤ k)
    (a b : ι → ℝ) (H : ι → Set ℝ) {T C c₁ b₀ A q S δ L Eup : ℝ}
    (hc : c₁ < C) (hb₀ : 0 < b₀) (hA : 0 ≤ A) (hq : 0 < q) (hS : 0 < S)
    (herror : δ / q ≤ 1)
    (hinside : ∀ i ∈ act \ Z₀, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ T)
    (hHm : ∀ i ∈ act \ Z₀, MeasurableSet (H i))
    (hHJ : ∀ i ∈ act \ Z₀, H i ⊆ Icc (a i) (b i))
    (hdisj : (↑(act \ Z₀) : Set ι).PairwiseDisjoint H)
    (hcharge : ∀ i ∈ act \ Z₀, ENNReal.ofReal (b₀ * q * S) ≤ volume (H i))
    (hledger : ∀ G ⊆ act \ Z₀,
      (∀ i ∈ G, ∀ j ∈ G, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
        Eup ≤ C * L - (C - c₁) * ∑ i ∈ G, (b i - a i) + 2 * A * k * q * S)
    (hlower : C * L - δ * S ≤ Eup) :
    (act.card : ℝ) ≤ (1 + 5 * (2 * A + 1) / ((C - c₁) * b₀)) * k := by
  classical
  set n : ℕ := (act \ Z₀).card with hn
  have hmass : ENNReal.ofReal ((n : ℝ) * (b₀ * q * S)) ≤
      ∑ i ∈ act \ Z₀, volume (H i) := by
    calc ENNReal.ofReal ((n : ℝ) * (b₀ * q * S))
        = ∑ _i ∈ act \ Z₀, ENNReal.ofReal (b₀ * q * S) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ _ := Finset.sum_le_sum hcharge
  obtain ⟨G, hG, hGdisj, hGlen⟩ := exists_disjoint_intervals_of_disjoint_charges
    (act \ Z₀) a b H hinside hHm hHJ hdisj hmass
  have hled := hledger G hG hGdisj
  have hkey : ((C - c₁) * b₀ / 5) * n * q * S ≤ 2 * A * k * q * S + δ * S := by
    have hCc : 0 ≤ C - c₁ := (sub_pos.mpr hc).le
    have h1 : (C - c₁) * ((n : ℝ) * (b₀ * q * S) / 5) ≤
        (C - c₁) * ∑ i ∈ G, (b i - a i) := mul_le_mul_of_nonneg_left hGlen hCc
    nlinarith
  have hbound := s21_active_universe_bound hc hb₀ hA hq hS hk herror hkey
  have hcard : (act.card : ℝ) ≤ n + k := by
    have h1 : act.card ≤ (act \ Z₀).card + Z₀.card := by
      have := Finset.card_union_le (act \ Z₀) Z₀
      have hsub : act ⊆ (act \ Z₀) ∪ Z₀ := by
        intro x hx
        by_cases hxZ : x ∈ Z₀
        · exact Finset.mem_union_right _ hxZ
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxZ⟩)
      exact (Finset.card_le_card hsub).trans this
    have h2 : (act.card : ℝ) ≤ (act \ Z₀).card + Z₀.card := by exact_mod_cast h1
    have h3 : (Z₀.card : ℝ) ≤ k := by exact_mod_cast hZ₀
    linarith
  linarith

/-- **SV-21.16, finite shifted count** (display (13.31) in its one-sided form).
Every size-`m` shifted output contains at least `r` labels of the common active
universe and all its labels lie in the common visited universe `V(h)` with
`|V(h)| ≤ A_V/q` (SV-21.14). Then `B_m ≤ 2^{n_act} A_V^{m-r} q^{-(m-r)}`. -/
theorem s21_shifted_output_count_le {α : Type*} [DecidableEq α]
    (active visited : Finset α) (family : Finset (Finset α)) (m r nAct : ℕ)
    {AV q : ℝ} (hq : 0 < q) (hrm : r ≤ m)
    (hvisited : ∀ Z ∈ family, Z ⊆ visited)
    (hsize : ∀ Z ∈ family, Z.card = m)
    (hactive : ∀ Z ∈ family, r ≤ (Z ∩ active).card)
    (hact : active.card ≤ nAct) (hV : (visited.card : ℝ) ≤ AV / q) :
    (family.card : ℝ) ≤ ((2 : ℝ) ^ nAct * AV ^ (m - r)) * q ^ (-((m : ℝ) - r)) := by
  have hbase := shifted_family_card_le active visited family m r hvisited hsize hactive
  have hAV : 0 ≤ AV / q := (Nat.cast_nonneg _).trans hV
  have hAV0 : 0 ≤ AV := by
    have := mul_nonneg hAV hq.le
    rwa [div_mul_cancel₀ _ hq.ne'] at this
  have hreal : (family.card : ℝ) ≤ (2 : ℝ) ^ active.card * (visited.card : ℝ) ^ (m - r) := by
    exact_mod_cast hbase
  have h2 : (2 : ℝ) ^ active.card ≤ (2 : ℝ) ^ nAct := pow_le_pow_right₀ (by norm_num) hact
  have hVpow : (visited.card : ℝ) ^ (m - r) ≤ (AV / q) ^ (m - r) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hV _
  have hexp : ((m - r : ℕ) : ℝ) = (m : ℝ) - r := by push_cast [hrm]; ring
  calc (family.card : ℝ) ≤ (2 : ℝ) ^ active.card * (visited.card : ℝ) ^ (m - r) := hreal
    _ ≤ (2 : ℝ) ^ nAct * (AV / q) ^ (m - r) :=
        mul_le_mul h2 hVpow (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    _ = ((2 : ℝ) ^ nAct * AV ^ (m - r)) * q ^ (-((m : ℝ) - r)) := by
        rw [div_pow, Real.rpow_neg hq.le, ← hexp, Real.rpow_natCast]
        ring

open Classical in
/-- **SV-21.17** (scale-uniform Cameron–Martin and Gaussian finite-sum bound).
For the finite deterministic size-`m` label subsets `S` (at most
`(H ε^{-2d})^m` of them), measurable output events `A_Z` and CM-bounded
profile sums `F Z = f_Z` (each `IsCMBounded (F Z) M`, `M = k M_H` by
`IsCMBounded.sum`), and the shifted pointwise bound `B_m ≤ K q^{-(m-r)}`
from SV-21.16 in the pinned representation, the expected output count obeys
`q^m E[A_m] ≤ C_{α,k} ε^{(α κ θ₀ - 2d(1-α)) m}`. Direct reuse of the checked
SV-18.22 helper `cm_holder_count_alpha` and `gaussian_count_power_decay`; the
proof is that of the SV-18.23 adapter `s18_actual_output_count_moment`, whose
module does not currently compile (paper's displays after (13.31)); here `r = ⌈κ₂ m⌉ ≥ κ₂ m`. -/
theorem s21_gaussian_output_moment {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → HigherDimLQGMetric.DistRd d) (hh : HigherDimLQGMetric.IsNormalizedLGF h P)
    {ι : Type*} (S : Finset ι) (A : ι → Set (HigherDimLQGMetric.DistRd d))
    (hA : ∀ i, MeasurableSet (A i)) (F : ι → C(Space d, ℝ))
    {M α H K q ε κ₂ θ₀ : ℝ} {m k : ℕ}
    (hF : ∀ i, HigherDimLQGMetric.IsCMBounded (F i) M)
    (hα0 : 0 < α) (hα1 : α < 1) (hH : 1 ≤ H) (hK : 0 ≤ K)
    (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 < ε)
    (hκ : 0 ≤ κ₂) (hθ : 0 ≤ θ₀) (hmk : m ≤ k) (hunit : q ≤ ε ^ θ₀)
    (hcard : (S.card : ℝ) ≤ (H * ε ^ (-2 * (d : ℝ))) ^ m)
    (hshift : ∀ᵐ ω ∂P,
      ((S.filter (fun i => HigherDimLQGMetric.shiftNorm (h ω) (F i) ∈ A i)).card : ℝ) ≤
        K * q ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊))) :
    Integrable (fun ω => ((S.filter (fun i => h ω ∈ A i)).card : ℝ)) P ∧
      q ^ m * (∫ ω, ((S.filter (fun i => h ω ∈ A i)).card : ℝ) ∂P) ≤
        (Real.exp (α / (2 * (1 - α)) * M ^ 2) *
          H ^ ((k : ℝ) * (1 - α)) * K ^ α) *
          ε ^ ((α * κ₂ * θ₀ - 2 * (d : ℝ) * (1 - α)) * (m : ℝ)) := by
  set r : ℕ := ⌈κ₂ * m⌉₊
  have hr : κ₂ * (m : ℝ) ≤ r := Nat.le_ceil _
  have hmeas : ∀ i, MeasurableSet {ω | h ω ∈ A i} :=
    fun i => (hA i).preimage hh.1.measurable
  have hint := s21_integrable_finite_event_count P S _ (fun i _ => hmeas i)
  have hsum := s21_integral_finite_event_count P S _ (fun i _ => hmeas i)
  simp only [Set.mem_ofPred_eq] at hint hsum
  refine ⟨hint, ?_⟩
  rw [hsum]
  have hcm := cm_holder_count_alpha hd hh S A hA F hF hα0 hα1
    (mul_nonneg hK (Real.rpow_nonneg hq.le _)) hshift
  have hcardpow : (S.card : ℝ) ^ (1 - α) ≤
      H ^ ((m : ℝ) * (1 - α)) * ε ^ (-2 * d * m * (1 - α)) := by
    calc
      _ ≤ ((H * ε ^ (-2 * (d : ℝ))) ^ m) ^ (1 - α) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (sub_nonneg.mpr hα1.le)
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ H * ε ^ (-2 * (d : ℝ))),
          Real.mul_rpow (by linarith : 0 ≤ H) (Real.rpow_nonneg hε.le _),
          ← Real.rpow_mul hε.le]
        congr 1
        ring
  have hHpow : H ^ ((m : ℝ) * (1 - α)) ≤ H ^ ((k : ℝ) * (1 - α)) :=
    Real.rpow_le_rpow_of_exponent_le hH
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hmk) (sub_nonneg.mpr hα1.le))
  have hcost : q ^ m * (Real.exp (α / (2 * (1 - α)) * M ^ 2) *
      (S.card : ℝ) ^ (1 - α) * (K * q ^ (-((m : ℝ) - r))) ^ α) ≤
      (Real.exp (α / (2 * (1 - α)) * M ^ 2) *
        H ^ ((k : ℝ) * (1 - α)) * K ^ α) *
      (ε ^ (-2 * d * m * (1 - α)) * q ^ ((m : ℝ) - α * ((m : ℝ) - r))) := by
    rw [Real.mul_rpow hK (Real.rpow_nonneg hq.le _), ← Real.rpow_mul hq.le]
    calc
      _ ≤ q ^ m * (Real.exp (α / (2 * (1 - α)) * M ^ 2) *
          (H ^ ((k : ℝ) * (1 - α)) * ε ^ (-2 * d * m * (1 - α))) *
          (K ^ α * q ^ (-((m : ℝ) - r) * α))) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le _)
        gcongr
        exact hcardpow.trans (mul_le_mul_of_nonneg_right hHpow (Real.rpow_nonneg hε.le _))
      _ = _ := by
        rw [← Real.rpow_natCast, show (m : ℝ) - α * ((m : ℝ) - r) =
          (m : ℝ) + (-((m : ℝ) - r) * α) by ring, Real.rpow_add hq]
        ring
  exact (mul_le_mul_of_nonneg_left hcm (pow_nonneg hq.le _)).trans
    (hcost.trans (mul_le_mul_of_nonneg_left
      (gaussian_count_power_decay hq hq1 hε hα0.le hα1.le hκ hθ
        (Nat.cast_nonneg m) hr hunit) (by positivity)))

end PositiveQMetric

#print axioms PositiveQMetric.s21_log_power_decay
#print axioms PositiveQMetric.s21_integrable_finite_event_count
#print axioms PositiveQMetric.s21_integral_finite_event_count
#print axioms PositiveQMetric.s21_visited_card_large
#print axioms PositiveQMetric.s21_eventually_two_k_le
#print axioms PositiveQMetric.s21_weighted_output_lower_count
#print axioms PositiveQMetric.s21_active_universe_card_le
#print axioms PositiveQMetric.s21_shifted_output_count_le
#print axioms PositiveQMetric.s21_gaussian_output_moment
