import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Packet ERG-WALK: recurrence of the Gaussian random walk; Kolmogorov's zero-one law

Source: `source/higher-dimensional-local-measure-nonexistence.txt` l. 291–292 ("the first coordinate returns to each strip
almost surely by recurrence of a centered one-dimensional Gaussian random walk") and l. 577–578 ("They recur because a
centered one-dimensional Gaussian random walk returns to bounded intervals"); blueprint node A14 (LM-A §5 step 2). Graph
nodes `ext:rw-recurrence` (contract `lm.ext:rw-recurrence` v1) and `ext:tail-01` (contract `lm.ext:tail-01` v1, consumed
at l. 417).

Proof route: a last-exit decomposition. It replaces the second moment, Paley–Zygmund and tail 0-1 route of LM-A §5 step 2,
and it gives the strong contract form of `ext:rw-recurrence`. Write `S n = ∑_{i<n} ζ i`, which has law `N(0, n)`
(`Walk.map_sum_range`). Fix `ε > 0` and `k`, and let `q = P(∀ n ≥ k, 2ε ≤ |S n|)`. For `m_j = (j+1)(k+1)` the events
`C_j = {|S m_j| < ε} ∩ {∀ n ≥ k, 2ε ≤ |S (m_j + n) − S m_j|}` are pairwise disjoint. The past and the future of the walk
are independent, and the shifted walk has the same law (`Walk.measure_inter_shift`), so `P(C_j) = P(|S m_j| < ε) · q`.
Hence `q · ∑_j P(|S m_j| < ε) ≤ 1`. The Gaussian density bound `P(|S n| < ε) ≥ c/n` (`Walk.gaussianReal_Ioo_ge`) makes the
series diverge, so `q = 0`. This means a.s. `|S n| < 2ε` infinitely often. The start `s` reduces to the start `0`: the
first step lands within `ε` of `s` with positive probability, independently of the future.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal

namespace LocalMeasureNonexistence.Ergodic

namespace Walk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ζ : ℕ → Ω → ℝ}

/-- The partial sum `∑_{k<n} ζ k` of iid standard Gaussians has law `N(0, n)`. -/
lemma map_sum_range (hmeas : ∀ k, Measurable (ζ k)) (hind : iIndepFun ζ P)
    (hlaw : ∀ k, P.map (ζ k) = gaussianReal 0 1) (n : ℕ) :
    P.map (fun ω => ∑ k ∈ Finset.range n, ζ k ω) = gaussianReal 0 n := by
  induction n with
  | zero => simp [Measure.map_const]
  | succ n ih =>
    have hfun : (fun ω => ∑ k ∈ Finset.range (n + 1), ζ k ω)
        = (fun ω => ∑ k ∈ Finset.range n, ζ k ω) + ζ n := by
      ext ω; simp [Finset.sum_range_succ]
    have hind' : IndepFun (fun ω => ∑ k ∈ Finset.range n, ζ k ω) (ζ n) P := by
      have := hind.indepFun_finsetSum_of_notMem hmeas (s := Finset.range n) (i := n) (by simp)
      simpa [Finset.sum_fn] using this
    have hm : Measurable (fun ω => ∑ k ∈ Finset.range n, ζ k ω) :=
      Finset.measurable_sum _ fun k _ => hmeas k
    rw [hfun, gaussianReal_add_gaussianReal_of_indepFun hind' ⟨hm.aemeasurable, ih⟩
      ⟨(hmeas n).aemeasurable, hlaw n⟩]
    congr 1
    · simp
    · push_cast; ring

/-- Gaussian density lower bound: for `n ≥ 1`, `N(0, n)(a, b) ≥ (b − a) e^{−(a² + b²)/2} / (3n)`. -/
lemma gaussianReal_Ioo_ge {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    ENNReal.ofReal ((b - a) * (Real.exp (-(a ^ 2 + b ^ 2) / 2) / (3 * n))) ≤
      gaussianReal 0 n (Set.Ioo a b) := by
  have hv : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [gaussianReal_apply 0 hv]
  calc ENNReal.ofReal ((b - a) * (Real.exp (-(a ^ 2 + b ^ 2) / 2) / (3 * n)))
      = ∫⁻ _ in Set.Ioo a b, ENNReal.ofReal (Real.exp (-(a ^ 2 + b ^ 2) / 2) / (3 * n)) := by
        rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity), mul_comm]
    _ ≤ ∫⁻ x in Set.Ioo a b, gaussianPDF 0 n x := by
        refine setLIntegral_mono (measurable_gaussianPDF _ _) fun x hx => ?_
        rw [gaussianPDF]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [gaussianPDFReal, NNReal.coe_natCast, div_eq_inv_mul]
        have hx2 : x ^ 2 ≤ a ^ 2 + b ^ 2 := by
          rcases le_or_gt 0 x with h | h <;> nlinarith [hx.1, hx.2]
        have hsq : √(2 * Real.pi * n) ≤ 3 * n := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          nlinarith [Real.pi_lt_four]
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · exact inv_anti₀ (Real.sqrt_pos.2 (by positivity)) hsq
        · refine Real.exp_le_exp.2 ?_
          rw [sub_zero, neg_div, neg_div, neg_le_neg_iff]
          calc x ^ 2 / (2 * n) ≤ x ^ 2 / 2 :=
                div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) (by linarith)
            _ ≤ (a ^ 2 + b ^ 2) / 2 := by linarith

omit [IsProbabilityMeasure P] in
/-- Past/future factorization with stationarity: an event of the partial sum `S m` is independent of an event of the
shifted sequence `(ζ (m + i))_i`, and the shifted sequence has the law of `(ζ i)_i` (both are `infinitePi` of `N(0,1)`). -/
lemma measure_inter_shift (hmeas : ∀ k, Measurable (ζ k)) (hind : iIndepFun ζ P)
    (hlaw : ∀ k, P.map (ζ k) = gaussianReal 0 1) (m : ℕ) {B : Set ℝ} (hB : MeasurableSet B)
    {G : Set (ℕ → ℝ)} (hG : MeasurableSet G) :
    P ((fun ω => ∑ k ∈ Finset.range m, ζ k ω) ⁻¹' B ∩ (fun ω i => ζ (m + i) ω) ⁻¹' G) =
      P ((fun ω => ∑ k ∈ Finset.range m, ζ k ω) ⁻¹' B) * P ((fun ω i => ζ i ω) ⁻¹' G) := by
  set mζ : ℕ → MeasurableSpace Ω := fun i => MeasurableSpace.comap (ζ i) inferInstance
  have hle : ∀ i, mζ i ≤ ‹MeasurableSpace Ω› := fun i => (hmeas i).comap_le
  have hI := indep_iSup_of_disjoint hle ((iIndepFun_iff_iIndep _ _ _).1 hind)
    (Set.Iio_disjoint_Ici (le_refl m))
  have hpast : Measurable[⨆ i ∈ Set.Iio m, mζ i] (fun ω => ∑ k ∈ Finset.range m, ζ k ω) := by
    refine Finset.measurable_sum (Finset.range m) fun i hi => ?_
    exact (comap_measurable (ζ i)).mono
      (le_iSup₂ (f := fun j (_ : j ∈ Set.Iio m) => mζ j) i (by simpa using hi)) le_rfl
  have hfut : Measurable[⨆ i ∈ Set.Ici m, mζ i] (fun ω i => ζ (m + i) ω) := by
    refine (@measurable_pi_iff Ω ℕ (fun _ => ℝ) (⨆ i ∈ Set.Ici m, mζ i) _ _).2 fun i => ?_
    exact (comap_measurable (ζ (m + i))).mono
      (le_iSup₂ (f := fun j (_ : j ∈ Set.Ici m) => mζ j) (m + i) (by simp)) le_rfl
  rw [(Indep_iff _ _ _).1 hI _ _ (hpast hB) (hfut hG)]
  congr 1
  have h1 : Measurable (fun ω i => ζ (m + i) ω) := measurable_pi_iff.2 fun i => hmeas _
  have h0 : Measurable (fun ω i => ζ i ω) := measurable_pi_iff.2 hmeas
  rw [← Measure.map_apply h1 hG, ← Measure.map_apply h0 hG,
    (hind.precomp (add_right_injective m)).map_fun_eq_infinitePi_map (fun i => hmeas _),
    hind.map_fun_eq_infinitePi_map hmeas]
  simp only [hlaw]

/-- `∑_j c / ((j + 1)(k + 1)) = ∞` in `ℝ≥0∞` for `c > 0` (harmonic series). -/
lemma tsum_ofReal_div_eq_top {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∑' j : ℕ, ENNReal.ofReal (c / (((j + 1) * (k + 1) : ℕ) : ℝ)) = ∞ := by
  by_contra h
  have h1 := ENNReal.summable_toReal h
  replace h1 : Summable (fun j : ℕ => c / (((j + 1) * (k + 1) : ℕ) : ℝ)) :=
    h1.congr fun j => ENNReal.toReal_ofReal (by positivity)
  have h2 : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ)⁻¹) := by
    refine (h1.mul_left ((k + 1) / c)).congr fun j => ?_
    push_cast
    field_simp
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 h2)

/-- Last-exit core: for `ε > 0` and every `k`, the walk started at `0` almost surely does not stay at distance `≥ 2ε`
from `0` from time `k` on. -/
lemma measure_forall_two_mul_le_abs_sum_eq_zero (hmeas : ∀ k, Measurable (ζ k)) (hind : iIndepFun ζ P)
    (hlaw : ∀ k, P.map (ζ k) = gaussianReal 0 1) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    P {ω | ∀ n, k ≤ n → 2 * ε ≤ |∑ i ∈ Finset.range n, ζ i ω|} = 0 := by
  set G : Set (ℕ → ℝ) := {x | ∀ n, k ≤ n → 2 * ε ≤ |∑ i ∈ Finset.range n, x i|} with hGdef
  have hG : MeasurableSet G := by
    simp only [hGdef, Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (by fun_prop)
  set S : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range n, ζ i ω with hS
  have hSm : ∀ n, Measurable (S n) := fun n => Finset.measurable_sum _ fun i _ => hmeas i
  set mj : ℕ → ℕ := fun j => (j + 1) * (k + 1) with hmj
  set C : ℕ → Set Ω := fun j => S (mj j) ⁻¹' Set.Ioo (-ε) ε ∩ (fun ω i => ζ (mj j + i) ω) ⁻¹' G
  change P ((fun ω i => ζ i ω) ⁻¹' G) = 0
  set q := P ((fun ω i => ζ i ω) ⁻¹' G)
  have hC : ∀ j, P (C j) = P (S (mj j) ⁻¹' Set.Ioo (-ε) ε) * q := fun j =>
    measure_inter_shift hmeas hind hlaw (mj j) measurableSet_Ioo hG
  have hCm : ∀ j, MeasurableSet (C j) := fun j =>
    (hSm _ measurableSet_Ioo).inter ((measurable_pi_iff.2 fun i => hmeas _) hG)
  have hdisj : Pairwise (Function.onFun Disjoint C) := by
    refine (pairwise_disjoint_on C).2 fun j j' hjj' => Set.disjoint_left.2 fun ω h1 h2 => ?_
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, -⟩ := h2
    have hle : mj j + (k + 1) ≤ mj j' := by simp only [hmj]; nlinarith
    simp only [Set.mem_preimage, hGdef, Set.mem_ofPred_eq, Set.mem_Ioo] at h1a h1b h2a
    have key := h1b (mj j' - mj j) (by omega)
    have hsum : ∑ i ∈ Finset.range (mj j' - mj j), ζ (mj j + i) ω = S (mj j') ω - S (mj j) ω := by
      have := Finset.sum_range_add (fun i => ζ i ω) (mj j) (mj j' - mj j)
      rw [Nat.add_sub_cancel' (by omega)] at this
      simp only [hS]; linarith
    rw [hsum] at key
    have := abs_sub_lt_iff.2 (⟨by linarith, by linarith⟩ :
      S (mj j') ω - S (mj j) ω < 2 * ε ∧ S (mj j) ω - S (mj j') ω < 2 * ε)
    linarith
  have hsum_le : ∑' j, P (C j) ≤ 1 := by
    rw [← measure_iUnion hdisj hCm]; exact prob_le_one
  simp_rw [hC, ENNReal.tsum_mul_right] at hsum_le
  set c : ℝ := (ε - -ε) * Real.exp (-((-ε) ^ 2 + ε ^ 2) / 2) / 3 with hc
  have hcpos : 0 < c := by
    rw [hc]; have := Real.exp_pos (-((-ε) ^ 2 + ε ^ 2) / 2); have : 0 < ε - -ε := by linarith
    positivity
  have htop : ∑' j, P (S (mj j) ⁻¹' Set.Ioo (-ε) ε) = ∞ := by
    refine top_unique ((tsum_ofReal_div_eq_top hcpos k).symm.le.trans
      (ENNReal.tsum_le_tsum fun j => ?_))
    rw [← Measure.map_apply (hSm _) measurableSet_Ioo, map_sum_range hmeas hind hlaw]
    refine le_trans (le_of_eq ?_)
      (gaussianReal_Ioo_ge (n := mj j) (by simp only [hmj]; nlinarith) (-ε) ε)
    congr 1
    simp only [hmj, hc]
    push_cast
    field_simp
  rw [htop] at hsum_le
  by_contra hq0
  rw [ENNReal.top_mul hq0] at hsum_le
  exact absurd hsum_le (by simp)

/-- The same for the walk started at `s`: almost surely `s + S n` does not stay at distance `≥ 2ε` from `0` from time
`k` on. Reduction to the start `0`: on `{|S 1 − s| < ε} ∩ {∀ n ≥ k, 2ε ≤ |s + S (1 + n) − S 1|}` the walk from `0` stays
at distance `≥ ε` after time `k + 1`; the two events are independent and the first has positive probability. -/
lemma measure_forall_two_mul_le_abs_add_sum_eq_zero (hmeas : ∀ k, Measurable (ζ k))
    (hind : iIndepFun ζ P) (hlaw : ∀ k, P.map (ζ k) = gaussianReal 0 1) (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) :
    P {ω | ∀ n, k ≤ n → 2 * ε ≤ |s + ∑ i ∈ Finset.range n, ζ i ω|} = 0 := by
  set G : Set (ℕ → ℝ) := {x | ∀ n, k ≤ n → 2 * ε ≤ |s + ∑ i ∈ Finset.range n, x i|} with hGdef
  have hG : MeasurableSet G := by
    simp only [hGdef, Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (by fun_prop)
  change P ((fun ω i => ζ i ω) ⁻¹' G) = 0
  have hS1 : Measurable (fun ω => ∑ i ∈ Finset.range 1, ζ i ω) :=
    Finset.measurable_sum _ fun i _ => hmeas i
  have hE := measure_inter_shift hmeas hind hlaw 1 (measurableSet_Ioo (a := s - ε) (b := s + ε)) hG
  have hE0 : P ((fun ω => ∑ i ∈ Finset.range 1, ζ i ω) ⁻¹' Set.Ioo (s - ε) (s + ε) ∩
      (fun ω i => ζ (1 + i) ω) ⁻¹' G) = 0 := by
    refine measure_mono_null (fun ω hω => ?_)
      (measure_forall_two_mul_le_abs_sum_eq_zero hmeas hind hlaw (half_pos hε) (k + 1))
    obtain ⟨ha, hb⟩ := hω
    simp only [Set.mem_preimage, hGdef, Set.mem_ofPred_eq, Set.mem_Ioo] at ha hb ⊢
    intro N hN
    obtain ⟨n, rfl⟩ : ∃ n, N = 1 + n := ⟨N - 1, by omega⟩
    have hkn := hb n (by omega)
    rw [Finset.sum_range_add]
    set a := ∑ i ∈ Finset.range 1, ζ i ω
    set b := ∑ i ∈ Finset.range n, ζ (1 + i) ω
    have h1 : |s + b| ≤ |a + b| + |s - a| := by
      calc |s + b| = |(a + b) + (s - a)| := by ring_nf
        _ ≤ |a + b| + |s - a| := abs_add_le _ _
    have h2 : |s - a| < ε := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    linarith
  have hpos : P ((fun ω => ∑ i ∈ Finset.range 1, ζ i ω) ⁻¹' Set.Ioo (s - ε) (s + ε)) ≠ 0 := by
    rw [← Measure.map_apply hS1 measurableSet_Ioo, map_sum_range hmeas hind hlaw]
    refine (lt_of_lt_of_le ?_ (gaussianReal_Ioo_ge (n := 1) le_rfl (s - ε) (s + ε))).ne'
    refine ENNReal.ofReal_pos.2 ?_
    have := Real.exp_pos (-((s - ε) ^ 2 + (s + ε) ^ 2) / 2)
    have : 0 < s + ε - (s - ε) := by linarith
    positivity
  rw [hE0, eq_comm, mul_eq_zero] at hE
  exact hE.resolve_left hpos

end Walk

open Walk

/-- Graph node `ext:rw-recurrence` (contract `lm.ext:rw-recurrence` v1, strong form; source l. 291–292 and l. 577–578,
"recurrence of a centered one-dimensional Gaussian random walk", "returns to bounded intervals"): for iid `N(0,1)` steps
`ζ k`, the walk `S n = s + ∑_{k<n} ζ k` started at any `s ∈ ℝ` lies in `[−M, M]` for infinitely many `n`, almost surely,
for every `M > 0`. The backward walk (steps `−ζ k`, used for `T⁻¹`, l. 580) is again of this kind. -/
theorem ae_frequently_add_sum_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ζ : ℕ → Ω → ℝ} (hmeas : ∀ k, Measurable (ζ k)) (hind : iIndepFun ζ P)
    (hlaw : ∀ k, P.map (ζ k) = gaussianReal 0 1) (s : ℝ) {M : ℝ} (hM : 0 < M) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, s + ∑ k ∈ Finset.range n, ζ k ω ∈ Set.Icc (-M) M := by
  have h : ∀ᵐ ω ∂P, ∀ k, ¬ ∀ n, k ≤ n → 2 * (M / 2) ≤ |s + ∑ i ∈ Finset.range n, ζ i ω| :=
    ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1
      (measure_forall_two_mul_le_abs_add_sum_eq_zero hmeas hind hlaw s (half_pos hM) k)
  filter_upwards [h] with ω hω
  refine Filter.frequently_atTop.2 fun k => ?_
  have := hω k
  simp only [not_forall, not_le] at this
  obtain ⟨n, hkn, hn⟩ := this
  exact ⟨n, hkn, abs_le.1 (by linarith)⟩

/-- ERG-WALK (A14, `ext:rw-recurrence`, weak form): a Gaussian random walk is a.s. bounded infinitely often. -/
theorem ae_exists_frequently_abs_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → ℝ} (hmeas : ∀ k, Measurable (ζ k)) (hind : iIndepFun ζ P)
    (hlaw : ∀ k, P.map (ζ k) = gaussianReal 0 1) :
    ∀ᵐ ω ∂P, ∃ M : ℝ, ∃ᶠ n in atTop, |∑ k ∈ Finset.range n, ζ k ω| ≤ M := by
  filter_upwards [ae_frequently_add_sum_mem_Icc hmeas hind hlaw 0 one_pos] with ω hω
  exact ⟨1, hω.mono fun n hn => by rw [zero_add] at hn; exact abs_le.2 hn⟩

/-- Graph node `ext:tail-01` (contract `lm.ext:tail-01` v1; source l. 417, "The tail zero-one law"): Kolmogorov's
zero-one law. For independent random elements `F n` and an event `A` that is almost surely equal to an event `T` of the
tail σ-field `⋂_{n₀} σ(F n : n ≥ n₀)`, `P A ∈ {0, 1}` (take `A = T` for tail events themselves). Bound to Mathlib's
`ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop`. -/
theorem measure_zero_or_one_of_ae_eq_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℕ → Type*} [mβ : ∀ n, MeasurableSpace (β n)] {F : ∀ n, Ω → β n}
    (hF : ∀ n, Measurable (F n)) (hind : iIndepFun F P) {A T : Set Ω}
    (hT : MeasurableSet[⨅ n₀, ⨆ n ≥ n₀, MeasurableSpace.comap (F n) (mβ n)] T) (hAT : A =ᵐ[P] T) :
    P A = 0 ∨ P A = 1 := by
  rw [measure_congr hAT]
  refine measure_zero_or_one_of_measurableSet_limsup_atTop (fun n => (hF n).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).1 hind) ?_
  rwa [limsup_eq_iInf_iSup_of_nat]

end LocalMeasureNonexistence.Ergodic
