import PositiveQMetric.S18.B_Inputs
import PositiveQMetric.S18.GaussianCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# SV-18.23: finite-count Markov bounds and fixed-threshold suppression

Proposition 13.31, paper text lines 4497–4512. All endpoint menus and bins
are deterministic finite sets. The common environment failure is added once.
The microscopic parameter is fixed before choosing the upper ratio threshold.
The Gaussian and pointwise counting conclusions are earlier named inputs;
their geometric/CM proofs are not replaced by a probability assumption here.
For the literal finite output counts, the SV-18.22 moment input is derived
from the pinned SV-18.21 count with the landed CM/Hölder helpers of
`S18/GaussianCount.lean` (`s18_output_moment_of_pinned_count`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- Choose the fixed input cardinality after the decay/profile constants.
The ceiling is taken only after the real survivor fraction is fixed. -/
theorem s18_exists_counting_order {γ κ E : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) :
    ∃ k : ℕ, 1 ≤ k ∧ E + 1 < γ * (⌈κ * (k : ℝ)⌉₊ : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((E + 1) / (γ * κ))
  let k := max 1 n
  have hnk : (n : ℝ) ≤ k := by exact_mod_cast le_max_right 1 n
  have hprod : 0 < γ * κ := mul_pos hγ hκ
  have hk : (E + 1) / (γ * κ) < (k : ℝ) := hn.trans_le hnk
  have hlarge : E + 1 < γ * (κ * (k : ℝ)) := by
    have h := (div_lt_iff₀ hprod).mp hk
    nlinarith
  refine ⟨k, le_max_left _ _, hlarge.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) hγ.le

/-- The literal endpoint-menu accuracy `δ = ε^(B₀+1)` converts the
`δ^(-2K₀)` pair count into the polynomial cost used below. -/
theorem s18_endpoint_menu_power {ε : ℝ} (hε : 0 ≤ ε) (B₀ K₀ : ℝ) :
    (ε ^ (B₀ + 1)) ^ (-2 * K₀) = ε ^ (-(2 * K₀ * (B₀ + 1))) := by
  rw [← Real.rpow_mul hε]
  congr 1
  ring

/-- Every fixed power of the logarithmic costs is dominated by a positive
power of the microscopic scale. This directly reuses Mathlib's logarithm
versus power asymptotics at zero. -/
theorem s18_log_power_decay (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ => (Real.log ε⁻¹) ^ n * ε ^ r) (𝓝[>] 0) (𝓝 0) := by
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (n : ℝ)
    (neg_lt_zero.mpr hr)).tendsto_div_nhds_zero
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with ε hε hε1
  simp only [Real.rpow_natCast, Real.rpow_neg hε.le, div_inv_eq_mul,
    abs_of_nonpos (Real.log_nonpos hε.le hε1.le), Real.log_inv]

/-- Markov plus the finite endpoint/bin union bound. The only event
inclusion is the earlier pointwise weighted-output conclusion; no independence
between the random counts is required. -/
theorem s18_finite_menu_probability_bound {Ω ι β : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (event : Set Ω) (menu : Finset ι) (bins : Finset β)
    (A : ι → β → ℕ → Ω → ℝ) (q : β → ℝ)
    (r k : ℕ) {c v ε γ C : ℝ}
    (hc : 0 < c) (hv : 0 < v) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hq : ∀ b ∈ bins, 0 ≤ q b)
    (hA : ∀ e ∈ menu, ∀ b ∈ bins, ∀ m ∈ Finset.Icc r k, ∀ ω, 0 ≤ A e b m ω)
    (hpoint : S18WeightedOutputCountInput event menu bins A q r k c v)
    (hmoment : S18OutputMomentInput P menu bins A q r k C ε γ) :
    P.real event ≤ (menu.card : ℝ) * bins.card *
      (((k : ℝ) + 1) * C * ε ^ (γ * (r : ℝ)) / (c * v ^ k)) := by
  classical
  let F (e : ι) (b : β) (ω : Ω) :=
    ∑ m ∈ Finset.Icc r k, q b ^ m * A e b m ω
  let T := c * v ^ k
  have hT : 0 < T := mul_pos hc (pow_pos hv _)
  have hint (e : ι) (he : e ∈ menu) (b : β) (hb : b ∈ bins) : Integrable (F e b) P :=
    integrable_finsetSum _ (fun m hm => (hmoment e he b hb m hm).1.const_mul _)
  have hnonneg (e : ι) (he : e ∈ menu) (b : β) (hb : b ∈ bins) (ω : Ω) :
      0 ≤ F e b ω := Finset.sum_nonneg fun m hm =>
    mul_nonneg (pow_nonneg (hq b hb) _) (hA e he b hb m hm ω)
  have hcard : ((Finset.Icc r k).card : ℝ) ≤ (k : ℝ) + 1 := by
    have hsub : Finset.Icc r k ⊆ Finset.range (k + 1) := by
      intro m hm
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  have hbound (e : ι) (he : e ∈ menu) (b : β) (hb : b ∈ bins) :
      ∫ ω, F e b ω ∂P ≤ ((k : ℝ) + 1) * C * ε ^ (γ * (r : ℝ)) := by
    calc
      _ = ∑ m ∈ Finset.Icc r k, q b ^ m * (∫ ω, A e b m ω ∂P) := by
        rw [integral_finsetSum _ (fun m hm => (hmoment e he b hb m hm).1.const_mul _)]
        exact Finset.sum_congr rfl fun m hm => integral_const_mul _ _
      _ ≤ ∑ _m ∈ Finset.Icc r k, C * ε ^ (γ * (r : ℝ)) := by
        apply Finset.sum_le_sum
        intro m hm
        apply (hmoment e he b hb m hm).2.trans
        apply mul_le_mul_of_nonneg_left _ hC
        apply Real.rpow_le_rpow_of_exponent_ge hε hε1
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_Icc.mp hm).1) hγ
      _ = ((Finset.Icc r k).card : ℝ) * (C * ε ^ (γ * (r : ℝ))) := by simp
      _ ≤ ((k : ℝ) + 1) * C * ε ^ (γ * (r : ℝ)) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcard
          (mul_nonneg hC (Real.rpow_nonneg hε.le _))
  have hmarkov (e : ι) (he : e ∈ menu) (b : β) (hb : b ∈ bins) :
      P.real {ω | T ≤ F e b ω} ≤
        ((k : ℝ) + 1) * C * ε ^ (γ * (r : ℝ)) / T := by
    apply (le_div_iff₀ hT).mpr
    simpa only [mul_comm] using
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hnonneg e he b hb))
        (hint e he b hb) T).trans (hbound e he b hb)
  have hsub : event ⊆ ⋃ e ∈ menu, ⋃ b ∈ bins, {ω | T ≤ F e b ω} := by
    intro ω hω
    obtain ⟨e, he, b, hb, hcount⟩ := hpoint ω hω
    exact mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨he,
      mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hb, hcount⟩⟩⟩⟩
  calc
    _ ≤ P.real (⋃ e ∈ menu, ⋃ b ∈ bins, {ω | T ≤ F e b ω}) :=
      measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ e ∈ menu, P.real (⋃ b ∈ bins, {ω | T ≤ F e b ω}) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ e ∈ menu, ∑ b ∈ bins, P.real {ω | T ≤ F e b ω} :=
      Finset.sum_le_sum fun e he => measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _e ∈ menu, ∑ _b ∈ bins,
        ((k : ℝ) + 1) * C * ε ^ (γ * (r : ℝ)) / T :=
      Finset.sum_le_sum fun e he => Finset.sum_le_sum fun b hb => hmarkov e he b hb
    _ = _ := by simp [T, mul_assoc]


/-- Endpoint polynomial cost, logarithmic bin cost and `v_ε^{-k}` combine
into exactly one logarithmic power and the remaining positive ε-power. -/
theorem s18_absorb_menu_and_bin_costs {M B CM CB C c v₀ ε γ r E : ℝ}
    {k a : ℕ} (_hM : 0 ≤ M) (hB : 0 ≤ B)
    (hCM : 0 ≤ CM) (_hCB : 0 ≤ CB) (hC : 0 ≤ C)
    (hc : 0 < c) (hv₀ : 0 < v₀) (hε : 0 < ε) (hε1 : ε < 1)
    (hmenu : M ≤ CM * ε ^ (-E))
    (hbins : B ≤ CB * (Real.log ε⁻¹) ^ a) :
    M * B * (((k : ℝ) + 1) * C * ε ^ (γ * r) /
      (c * (v₀ / (Real.log ε⁻¹) ^ 2) ^ k)) ≤
    (((k : ℝ) + 1) * C * CM * CB / (c * v₀ ^ k)) *
      (Real.log ε⁻¹) ^ (a + 2 * k) * ε ^ (γ * r - E) := by
  have hlog : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε).mpr hε1)
  have hcost : 0 ≤ ((k : ℝ) + 1) * C * ε ^ (γ * r) /
      (c * (v₀ / (Real.log ε⁻¹) ^ 2) ^ k) := by positivity
  calc
    _ ≤ (CM * ε ^ (-E)) * (CB * (Real.log ε⁻¹) ^ a) *
        (((k : ℝ) + 1) * C * ε ^ (γ * r) /
          (c * (v₀ / (Real.log ε⁻¹) ^ 2) ^ k)) := by
      apply mul_le_mul_of_nonneg_right _ hcost
      exact mul_le_mul hmenu hbins hB (mul_nonneg hCM (Real.rpow_nonneg hε.le _))
    _ = _ := by
      rw [Real.rpow_sub hε, Real.rpow_neg hε.le, pow_add, pow_mul, div_pow]
      field_simp

/-- Suppression at one fixed upper threshold, the precise conclusion used
by SV-18.24. Endpoint/menu extraction, inner-bin construction and Gaussian
moments are consumed as the explicitly named earlier inputs. The proof is
Markov, the two finite union bounds, power absorption and one choice of ε.
The common failure probability is added once, outside both finite sums. -/
theorem s18_fixed_threshold_suppression {d : ℕ} {Ω ι β : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D E : Ω → ExtMetric (Space d)) (s : ℝ → Ω → ℝ)
    (menu : ℝ → Finset ι) (bins : ℝ → Finset β)
    (event bad : ℝ → ℝ → Set Ω)
    (A : ℝ → ℝ → ι → β → ℕ → Ω → ℝ) (q : ℝ → ℝ → β → ℝ)
    (r k a : ℕ) {C AUp pUp ARev pRev b₂ εMax γ v₀ cCount CM CB Cmoment Ecost : ℝ}
    (hpUp : 0 < pUp) (hεMax : 0 < εMax) (hγ : 0 ≤ γ)
    (hv₀ : 0 < v₀) (hcCount : 0 < cCount)
    (hCM : 0 ≤ CM) (hCB : 0 ≤ CB) (hCmoment : 0 ≤ Cmoment)
    (hdecay : 0 < γ * (r : ℝ) - Ecost)
    (hmenu : S18EndpointMenuCardinalityInput menu CM Ecost εMax)
    (hbins : S18BinCardinalityInput bins CB a εMax)
    (hq : ∀ ε ∈ Ioo 0 εMax, ∀ R : ℝ, 0 < R → ∀ b ∈ bins ε, 0 ≤ q ε R b)
    (hA : ∀ ε ∈ Ioo 0 εMax, ∀ R : ℝ, 0 < R →
      ∀ e ∈ menu ε, ∀ b ∈ bins ε, ∀ m ∈ Finset.Icc r k, ∀ ω, 0 ≤ A ε R e b m ω)
    (hpoint : ∀ ε ∈ Ioo 0 εMax, ∀ R : ℝ, 0 < R →
      S18ScaleDensity (S18CappedGoodLevels P E D s ARev pRev b₂) ε R →
      S18WeightedOutputCountInput (event ε R) (menu ε) (bins ε)
        (A ε R) (q ε R) r k cCount (v₀ / (Real.log ε⁻¹) ^ 2))
    (hmoment : ∀ ε ∈ Ioo 0 εMax, ∀ R : ℝ, 0 < R →
      S18ScaleDensity (S18CappedGoodLevels P E D s ARev pRev b₂) ε R →
      S18OutputMomentInput P (menu ε) (bins ε) (A ε R) (q ε R) r k Cmoment ε γ)
    (hbad : S18CommonEnvironmentFailureInput P bad pUp εMax)
    (htransfer : S18UpperCappedMenuTransferInput P D E s C AUp εMax event bad) :
    S18FixedThresholdSuppressionInput P D E s C AUp pUp ARev pRev b₂ := by
  let K := ((k : ℝ) + 1) * Cmoment * CM * CB / (cCount * v₀ ^ k)
  have hlimit : Tendsto (fun ε : ℝ => K * (Real.log ε⁻¹) ^ (a + 2 * k) *
      ε ^ (γ * (r : ℝ) - Ecost)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using
      (s18_log_power_decay (a + 2 * k) hdecay).const_mul K
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      K * (Real.log ε⁻¹) ^ (a + 2 * k) * ε ^ (γ * (r : ℝ) - Ecost) < pUp / 8 :=
    hlimit.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < pUp / 8))
  intro ε₀ hε₀
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 < ε ∧ ε < min (min 1 ε₀) εMax ∧
      K * (Real.log ε⁻¹) ^ (a + 2 * k) * ε ^ (γ * (r : ℝ) - Ecost) < pUp / 8 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (lt_min (lt_min zero_lt_one hε₀) hεMax)).filter_mono
        nhdsWithin_le_nhds, hsmall] with ε hε hcut hbound
    exact ⟨hε, hcut, hbound⟩
  obtain ⟨ε, hε, hcut, hbound⟩ := hev.exists
  have hεM : ε ∈ Ioo 0 εMax := ⟨hε, hcut.trans_le (min_le_right _ _)⟩
  have hε1 : ε < 1 := hcut.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hlog : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε).mpr hε1)
  obtain ⟨u, huhalf, huhigh, hinclude⟩ := htransfer ε hεM
  refine ⟨ε, hε, hcut.trans_le (min_le_left _ _), u, huhalf, huhigh, ?_⟩
  intro R hR hdensity
  have hprob := s18_finite_menu_probability_bound P (event ε R) (menu ε) (bins ε)
    (A ε R) (q ε R) r k hcCount (div_pos hv₀ (sq_pos_of_pos hlog))
    hε hε1.le hγ hCmoment (hq ε hεM R hR) (hA ε hεM R hR)
    (hpoint ε hεM R hR hdensity) (hmoment ε hεM R hR hdensity)
  have habsorb := s18_absorb_menu_and_bin_costs (γ := γ) (r := (r : ℝ)) (k := k)
    (Nat.cast_nonneg (menu ε).card) (Nat.cast_nonneg (bins ε).card)
    hCM hCB hCmoment hcCount hv₀ hε hε1 (hmenu ε hεM) (hbins ε hεM)
  have hevent : P.real (event ε R) < pUp / 8 := (hprob.trans habsorb).trans_lt hbound
  have hcap : P.real {ω | CappedWitness (D ω) (E ω) 0 R u (s R ω) AUp} < pUp / 2 := by
    have hle := (measureReal_mono (hinclude R hR) (measure_ne_top P _)).trans
      (measureReal_union_le (bad ε R) (event ε R))
    linarith [hbad ε hεM R hR]
  apply (ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mp
  simpa only [S18CappedProbability, ENNReal.toReal_ofReal (by positivity : 0 ≤ pUp / 2),
    measureReal_def] using hcap


open Classical in
/-- Finite event counts are integrable on the probability space. This is the
literal real-valued count used for `A_m`, rather than an arbitrary surrogate. -/
theorem s18_integrable_finite_event_count {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Finset ι)
    (E : ι → Set Ω) (hE : ∀ i ∈ S, MeasurableSet (E i)) :
    Integrable (fun ω => ((S.filter (fun i => ω ∈ E i)).card : ℝ)) P := by
  classical
  have hpoint : (fun ω => ∑ i ∈ S, (E i).indicator (fun _ => (1 : ℝ)) ω) =
      (fun ω => ((S.filter (fun i => ω ∈ E i)).card : ℝ)) := by
    funext ω
    simp only [Set.indicator_apply, Finset.sum_boole]
  rw [← hpoint]
  exact integrable_finsetSum S (fun i hi => (integrable_const (1 : ℝ)).indicator (hE i hi))

open Classical in
/-- Expectation of the actual output count equals the finite sum of event
probabilities, so the checked Gaussian counting inequality applies directly. -/
theorem s18_integral_finite_event_count {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Finset ι)
    (E : ι → Set Ω) (hE : ∀ i ∈ S, MeasurableSet (E i)) :
    (∫ ω, ((S.filter (fun i => ω ∈ E i)).card : ℝ) ∂P) =
      ∑ i ∈ S, P.real (E i) := by
  classical
  have hpoint : (fun ω => ∑ i ∈ S, (E i).indicator (fun _ => (1 : ℝ)) ω) =
      (fun ω => ((S.filter (fun i => ω ∈ E i)).card : ℝ)) := by
    funext ω
    simp only [Set.indicator_apply, Finset.sum_boole]
  rw [← hpoint, integral_finsetSum S
    (fun i hi => (integrable_const (1 : ℝ)).indicator (hE i hi))]
  exact Finset.sum_congr rfl (fun i hi => integral_indicator_one (hE i hi))

open HigherDimLQGMetric Classical in
/-- Adapter from the existing SV-18.22 CM/Hölder and power helpers to the
literal size-`m` output count needed in SV-18.23. The shifted bound is stated
in the library's actual pinned representation (`shiftNorm`). Identifying it
with the geometric shifted-output count still requires the source pinning
argument; this lemma does not assume that unpinned and pinned events coincide.
The resulting constant is uniform for `m ≤ k`. -/
theorem s18_actual_output_count_moment {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution d) (hh : IsNormalizedLGF h P)
    {ι : Type*} (S : Finset ι) (E : ι → Set (Distribution d))
    (hE : ∀ i, MeasurableSet (E i)) (F : ι → C(Space d, ℝ))
    {M α H K q ε κ θ : ℝ} {m k : ℕ} (r : ℕ)
    (hF : ∀ i, IsCMBounded (F i) M)
    (hα0 : 0 < α) (hα1 : α < 1) (hH : 1 ≤ H) (hK : 0 ≤ K)
    (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 < ε)
    (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hmk : m ≤ k)
    (hr : κ * (m : ℝ) ≤ r) (hunit : q ≤ ε ^ θ)
    (hcard : (S.card : ℝ) ≤ (H * ε ^ (-2 * (d : ℝ))) ^ m)
    (hshift : ∀ᵐ ω ∂P,
      ((S.filter (fun i => shiftNorm (h ω) (F i) ∈ E i)).card : ℝ) ≤
        K * q ^ (-((m : ℝ) - r))) :
    Integrable (fun ω => ((S.filter (fun i => h ω ∈ E i)).card : ℝ)) P ∧
      q ^ m * (∫ ω, ((S.filter (fun i => h ω ∈ E i)).card : ℝ) ∂P) ≤
        (Real.exp (α / (2 * (1 - α)) * M ^ 2) *
          H ^ ((k : ℝ) * (1 - α)) * K ^ α) *
          ε ^ ((α * κ * θ - 2 * (d : ℝ) * (1 - α)) * (m : ℝ)) := by
  classical
  have hmeas : ∀ i, MeasurableSet {ω | h ω ∈ E i} :=
    fun i => (hE i).preimage hh.1.measurable
  refine ⟨s18_integrable_finite_event_count P S _ (fun i _ => hmeas i), ?_⟩
  have hint : (∫ ω, ((S.filter (fun i => h ω ∈ E i)).card : ℝ) ∂P) =
      ∑ i ∈ S, P.real {ω | h ω ∈ E i} :=
    s18_integral_finite_event_count P S (fun i => {ω | h ω ∈ E i}) (fun i _ => hmeas i)
  rw [hint]
  have hcm := cm_holder_count_alpha hd hh S E hE F hF hα0 hα1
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
        ring_nf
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
        ring_nf
  exact (mul_le_mul_of_nonneg_left hcm (pow_nonneg hq.le _)).trans
    (hcost.trans (mul_le_mul_of_nonneg_left
      (gaussian_count_power_decay hq hq1 hε hα0.le hα1.le hκ hθ
        (Nat.cast_nonneg m) hr hunit) (by positivity)))

open HigherDimLQGMetric Classical in
/-- SV-18.22 over the whole finite endpoint/bin/size universe. The literal
output counts `A_m(h) = #{Z ∈ U : h ∈ A_Z}` satisfy `S18OutputMomentInput`
with the source exponent `γ = ακ₂θ₀ - 2d(1-α)` and one constant
`C = exp(α M²/(2(1-α))) H^(k(1-α)) C_k^α` for all `m ≤ k`. The inputs are the
pinned SV-18.21 count, the common CM bound `M` of the summed profiles, the
deterministic universe cardinality, `r_m ≥ κ₂ m` and `0 < q ≤ min(1, ε^θ₀)`.
This discharges `S18OutputMomentInput` from the landed Gaussian helpers
(`cm_holder_count_alpha`, `gaussian_count_power_decay` in `GaussianCount`). -/
theorem s18_output_moment_of_pinned_count {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution d) (hh : IsNormalizedLGF h P)
    {ι β L : Type*} (menu : Finset ι) (bins : Finset β) (r k : ℕ)
    (U : ι → β → ℕ → Finset L) (Ev : ι → β → ℕ → L → Set (Distribution d))
    (hEv : ∀ e b m Z, MeasurableSet (Ev e b m Z))
    (F : ι → β → ℕ → L → C(Space d, ℝ)) (q : β → ℝ) (active : ℕ → ℕ)
    {M α H K ε κ θ : ℝ}
    (hF : ∀ e b m Z, IsCMBounded (F e b m Z) M)
    (hα0 : 0 < α) (hα1 : α < 1) (hH : 1 ≤ H) (hK : 0 ≤ K) (hε : 0 < ε)
    (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hactive : ∀ m : ℕ, κ * (m : ℝ) ≤ active m)
    (hq : ∀ b ∈ bins, 0 < q b ∧ q b ≤ 1 ∧ q b ≤ ε ^ θ)
    (hcard : S18LabelUniverseCardInput d menu bins r k U H ε)
    (hshift : S18PinnedShiftedCountInput P h menu bins r k U Ev F q active K) :
    S18OutputMomentInput P menu bins
      (fun e b m ω => (((U e b m).filter (fun Z => h ω ∈ Ev e b m Z)).card : ℝ))
      q r k
      (Real.exp (α / (2 * (1 - α)) * M ^ 2) * H ^ ((k : ℝ) * (1 - α)) * K ^ α) ε
      (α * κ * θ - 2 * (d : ℝ) * (1 - α)) := by
  intro e he b hb m hm
  obtain ⟨hq0, hq1, hqu⟩ := hq b hb
  exact s18_actual_output_count_moment hd P h hh (U e b m) (Ev e b m) (hEv e b m)
    (F e b m) (active m) (hF e b m) hα0 hα1 hH hK hq0 hq1 hε hκ hθ
    (Finset.mem_Icc.mp hm).2 (hactive m) hqu (hcard e he b hb m hm)
    (hshift e he b hb m hm)

end PositiveQMetric

#print axioms PositiveQMetric.s18_exists_counting_order
#print axioms PositiveQMetric.s18_log_power_decay
#print axioms PositiveQMetric.s18_finite_menu_probability_bound

#print axioms PositiveQMetric.s18_absorb_menu_and_bin_costs
#print axioms PositiveQMetric.s18_fixed_threshold_suppression

#print axioms PositiveQMetric.s18_endpoint_menu_power

#print axioms PositiveQMetric.s18_actual_output_count_moment
#print axioms PositiveQMetric.s18_output_moment_of_pinned_count
