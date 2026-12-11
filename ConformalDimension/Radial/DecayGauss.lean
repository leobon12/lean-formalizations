import ConformalDimension.Radial.DecayWindows

/-!
# Gaussian tails of unit-window oscillations (for Lemmas B3.8 and B7.1)

Setting: `V ~ driftBMLaw a 0` (Brownian motion with drift `a ≥ 0` from `0`), `o_x(V) = osc_{[x, x+1]} V`
(`winOsc V x`).

* `driftBMLaw_le_winOsc_le`: `P(o_0 ≥ h) ≤ 2 e^{λ a + λ²/2 − λ h/2}` for every `λ ≥ 0` (weak Doob, Lemma B3.2, for both
  signs of the exponential martingale);
* `lintegral_exp_sq_winOsc_le`: `E e^{θ o_0²} ≤ 2 e^{2(a+4)² + 1} (1 − e^{−1})⁻¹` for `0 ≤ θ ≤ 1/64`;
  `lintegral_exp_mul_winOsc_lt_top`: `E e^{c o_0} < ∞` for every `c`;
* `lintegral_prod_winOsc`: the unit windows `o_0, o_1, …` are i.i.d. (iterated simple Markov property):
  `E ∏_{j<K} f(o_j) = (E f(o_0))^K`; `lintegral_winOsc_shift` (stationarity);
* the past window under `P_*`: `q(0) ≤ e^{ξ osc_{[−1,0]} w}` on `Ω_good`, hence
  `E_* g(osc_{[−1,0]} w) ≤ (E₀ q(0))⁻¹ E[e^{ξ o_0} g(o_0)]` (`lintegral_past_oscR_le`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open LBMHigherDim LBMHigherDim.DMS HigherDimLQGMetric GMCTilings

/-- The unit-window oscillation `o_x(V) = osc_{[x, x+1]} V` of a forward path. -/
noncomputable def winOsc (V : C(ℝ≥0, ℝ)) (x : ℝ) : ℝ := oscR (extF V) x (x + 1)

theorem winOsc_nonneg (V : C(ℝ≥0, ℝ)) (x : ℝ) : 0 ≤ winOsc V x := oscR_nonneg _ _ _

theorem measurable_winOsc (x : ℝ) : Measurable fun V : C(ℝ≥0, ℝ) => winOsc V x :=
  (measurable_oscR_const x (x + 1)).comp measurable_extF

theorem winOsc_realShift (s : ℝ≥0) (V : C(ℝ≥0, ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    winOsc (realShift s V) x = winOsc V (s + x) := by
  rw [winOsc, oscR_extF_realShift s V hx, winOsc, add_assoc]

/-- Window functionals before time `s` are `realFilt s`-measurable. -/
theorem measurable_winOsc_realFilt {x : ℝ} {s : ℝ≥0} (hxs : x + 1 ≤ s) :
    Measurable[realFilt s] fun V : C(ℝ≥0, ℝ) => winOsc V x :=
  measurable_realFilt_of_stopAt (measurable_winOsc x) fun V => oscR_extF_stopAt_of_le s V hxs

/-! ### Tails and moments -/

variable {a : ℝ}

/-- **Gaussian tail of the unit-window oscillation**: `P(o_0 ≥ h) ≤ 2 e^{λ a + λ²/2 − λ h/2}` for every `λ ≥ 0`. -/
theorem driftBMLaw_le_winOsc_le (ha : 0 ≤ a) {lam : ℝ} (hlam : 0 ≤ lam) (h : ℝ) :
    driftBMLaw a 0 {V | h ≤ winOsc V 0} ≤
      2 * ENNReal.ofReal (Real.exp (lam * a + lam ^ 2 / 2 - lam * (h / 2))) := by
  set A := {V : C(ℝ≥0, ℝ) | ∃ r ≤ (1 : ℝ≥0), lam * (h / 2) ≤ lam * V r}
  set B := {V : C(ℝ≥0, ℝ) | ∃ r ≤ (1 : ℝ≥0), lam * (h / 2) ≤ -lam * V r}
  have hsub : {V | h ≤ winOsc V 0} ≤ᵐ[driftBMLaw a 0] (A ∪ B : Set C(ℝ≥0, ℝ)) := by
    filter_upwards [ae_driftBMLaw_zero a] with V hV0 hV
    change h ≤ winOsc V 0 at hV
    by_contra hnot
    simp only [Set.mem_union, A, B, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hnot
    obtain ⟨hA, hB⟩ := hnot
    -- `λ > 0` (for `λ = 0` the point `r = 0` is in `A`)
    rcases eq_or_lt_of_le hlam with h0 | hpos
    · have := hA 0 (by norm_num)
      rw [← h0] at this
      simp at this
    have hlt : ∀ r : ℝ≥0, r ≤ 1 → |V r| < h / 2 := fun r hr => by
      have h1 := hA r hr
      have h2 := hB r hr
      rw [abs_lt]
      constructor
      · nlinarith
      · nlinarith
    -- the maximum of `|extF V|` on `[0,1]`
    obtain ⟨s₀, hs₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn (nonempty_Icc.2 zero_le_one)
      ((continuous_abs.comp (extF V).continuous).continuousOn)
    have hs₀1 : s₀.toNNReal ≤ 1 := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs₀.1]; exact hs₀.2
    have hm : |extF V s₀| < h / 2 := by rw [extF_apply]; exact hlt _ hs₀1
    have hosc : winOsc V 0 ≤ 2 * |extF V s₀| := by
      refine oscR_le (by positivity) fun s hs s' hs' => ?_
      rw [zero_add] at hs hs'
      have e1 : |extF V s| ≤ |extF V s₀| := hmax hs
      have e2 : |extF V s'| ≤ |extF V s₀| := hmax hs'
      calc |extF V s - extF V s'| ≤ |extF V s| + |extF V s'| := abs_sub _ _
        _ ≤ 2 * |extF V s₀| := by linarith
    linarith
  have hA : driftBMLaw a 0 A ≤ ENNReal.ofReal (Real.exp (lam * a + lam ^ 2 / 2 - lam * (h / 2))) := by
    refine (driftBMLaw_exists_mul_ge_le a lam 1 (lam * (h / 2))).trans (ENNReal.ofReal_le_ofReal ?_)
    refine Real.exp_le_exp.2 ?_
    have : max (expRate a lam) 0 = lam * a + lam ^ 2 / 2 := by
      unfold expRate; exact max_eq_left (by positivity)
    rw [this]; simp
  have hB : driftBMLaw a 0 B ≤ ENNReal.ofReal (Real.exp (lam * a + lam ^ 2 / 2 - lam * (h / 2))) := by
    refine (driftBMLaw_exists_mul_ge_le a (-lam) 1 (lam * (h / 2))).trans (ENNReal.ofReal_le_ofReal ?_)
    refine Real.exp_le_exp.2 ?_
    have : max (expRate a (-lam)) 0 ≤ lam * a + lam ^ 2 / 2 := by
      unfold expRate
      refine max_le ?_ (by positivity)
      nlinarith
    simp only [NNReal.coe_one, mul_one]
    linarith
  calc driftBMLaw a 0 {V | h ≤ winOsc V 0} ≤ driftBMLaw a 0 (A ∪ B) := measure_mono_ae hsub
    _ ≤ driftBMLaw a 0 A + driftBMLaw a 0 B := measure_union_le _ _
    _ ≤ _ := by rw [two_mul]; exact add_le_add hA hB

theorem exponent_sq_bound (ha : 0 ≤ a) {θ : ℝ} (hθ : θ ≤ 1 / 64) (k : ℝ) :
    k / 2 * a + (k / 2) ^ 2 / 2 - k / 2 * (k / 2) + θ * (k + 1) ^ 2 ≤ 2 * (a + 4) ^ 2 + 1 + -k := by
  have h1 : θ * (k + 1) ^ 2 ≤ 1 / 64 * (k + 1) ^ 2 := mul_le_mul_of_nonneg_right hθ (sq_nonneg _)
  nlinarith [sq_nonneg (k - 32 / 7 * (a / 2 + 33 / 32)), sq_nonneg (a + 4)]

/-- **Exponential-square moment of the unit-window oscillation**: for `0 ≤ θ ≤ 1/64`,
`E e^{θ o_0²} ≤ 2 e^{2(a+4)² + 1} (1 − e^{−1})⁻¹`. -/
theorem lintegral_exp_sq_winOsc_le (ha : 0 ≤ a) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 64) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (θ * winOsc V 0 ^ 2)) ∂(driftBMLaw a 0) ≤
      ENNReal.ofReal (2 * Real.exp (2 * (a + 4) ^ 2 + 1)) * (1 - ENNReal.ofReal (Real.exp (-1)))⁻¹ := by
  set E : ℕ → Set C(ℝ≥0, ℝ) := fun k => {V | (k : ℝ) ≤ winOsc V 0}
  have hE : ∀ k, MeasurableSet (E k) := fun k => measurableSet_le measurable_const (measurable_winOsc 0)
  have hpt : ∀ V : C(ℝ≥0, ℝ), ENNReal.ofReal (Real.exp (θ * winOsc V 0 ^ 2)) ≤
      ∑' k : ℕ, (E k).indicator (fun _ => ENNReal.ofReal (Real.exp (θ * ((k : ℝ) + 1) ^ 2))) V := fun V => by
    set o := winOsc V 0
    have ho : 0 ≤ o := winOsc_nonneg V 0
    set k₀ := ⌊o⌋₊
    have hk1 : (k₀ : ℝ) ≤ o := Nat.floor_le ho
    have hk2 : o < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one o
    refine le_trans ?_ (ENNReal.le_tsum k₀)
    rw [Set.indicator_of_mem (show V ∈ E k₀ from hk1)]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hθ0))
    exact pow_le_pow_left₀ ho hk2.le 2
  have hgeo : ENNReal.ofReal (Real.exp (-1)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (Real.exp_lt_one_iff.2 (by norm_num))
  calc ∫⁻ V, ENNReal.ofReal (Real.exp (θ * winOsc V 0 ^ 2)) ∂(driftBMLaw a 0)
      ≤ ∫⁻ V, ∑' k : ℕ, (E k).indicator (fun _ => ENNReal.ofReal (Real.exp (θ * ((k : ℝ) + 1) ^ 2))) V
          ∂(driftBMLaw a 0) := lintegral_mono hpt
    _ = ∑' k : ℕ, ENNReal.ofReal (Real.exp (θ * ((k : ℝ) + 1) ^ 2)) * driftBMLaw a 0 (E k) := by
        rw [lintegral_tsum fun k => (measurable_const.indicator (hE k)).aemeasurable]
        exact tsum_congr fun k => lintegral_indicator_const (hE k) _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * Real.exp (2 * (a + 4) ^ 2 + 1)) * ENNReal.ofReal (Real.exp (-1)) ^ k := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have ht := driftBMLaw_le_winOsc_le ha (lam := (k : ℝ) / 2) (by positivity) (k : ℝ)
        calc ENNReal.ofReal (Real.exp (θ * ((k : ℝ) + 1) ^ 2)) * driftBMLaw a 0 (E k)
            ≤ ENNReal.ofReal (Real.exp (θ * ((k : ℝ) + 1) ^ 2)) *
                (2 * ENNReal.ofReal (Real.exp ((k : ℝ) / 2 * a + ((k : ℝ) / 2) ^ 2 / 2 -
                  (k : ℝ) / 2 * ((k : ℝ) / 2)))) := mul_le_mul' le_rfl ht
          _ = ENNReal.ofReal (2 * Real.exp ((k : ℝ) / 2 * a + ((k : ℝ) / 2) ^ 2 / 2 -
                (k : ℝ) / 2 * ((k : ℝ) / 2) + θ * ((k : ℝ) + 1) ^ 2)) := by
              rw [Real.exp_add, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (Real.exp_pos _).le,
                ENNReal.ofReal_ofNat]
              ring
          _ ≤ ENNReal.ofReal (2 * Real.exp (2 * (a + 4) ^ 2 + 1 + -(k : ℝ))) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.2 (exponent_sq_bound ha hθ (k : ℝ))) (by norm_num))
          _ = ENNReal.ofReal (2 * Real.exp (2 * (a + 4) ^ 2 + 1)) * ENNReal.ofReal (Real.exp (-1)) ^ k := by
              have e : 2 * Real.exp (2 * (a + 4) ^ 2 + 1 + -(k : ℝ)) =
                  2 * Real.exp (2 * (a + 4) ^ 2 + 1) * Real.exp (-1) ^ k := by
                rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
                congr 2
                ring
              rw [e, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Real.exp_pos _).le]
    _ = ENNReal.ofReal (2 * Real.exp (2 * (a + 4) ^ 2 + 1)) * (1 - ENNReal.ofReal (Real.exp (-1)))⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

theorem lintegral_exp_sq_winOsc_lt_top (ha : 0 ≤ a) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 64) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (θ * winOsc V 0 ^ 2)) ∂(driftBMLaw a 0) < ∞ := by
  refine (lintegral_exp_sq_winOsc_le ha hθ0 hθ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  refine ENNReal.inv_lt_top.2 (tsub_pos_of_lt ?_)
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (Real.exp_lt_one_iff.2 (by norm_num))

/-- **Linear exponential moments of the unit-window oscillation**: `E e^{c o_0} < ∞` for every `c`. -/
theorem lintegral_exp_mul_winOsc_lt_top (ha : 0 ≤ a) (c : ℝ) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (c * winOsc V 0)) ∂(driftBMLaw a 0) < ∞ := by
  have h := lintegral_exp_sq_winOsc_lt_top ha (θ := 1 / 64) (by norm_num) le_rfl
  have hpt : ∀ V : C(ℝ≥0, ℝ), ENNReal.ofReal (Real.exp (c * winOsc V 0)) ≤
      ENNReal.ofReal (Real.exp (16 * c ^ 2)) * ENNReal.ofReal (Real.exp (1 / 64 * winOsc V 0 ^ 2)) := fun V => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    nlinarith [sq_nonneg (winOsc V 0 / 8 - 4 * c)]
  refine (lintegral_mono hpt).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

/-! ### Independence and stationarity of the unit windows -/

/-- **The unit windows are i.i.d.**: `E ∏_{j<K} f(o_j) = (E f(o_0))^K` (iterated simple Markov property at time `1`). -/
theorem lintegral_prod_winOsc (a : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (K : ℕ) :
    ∫⁻ V, ∏ j ∈ Finset.range K, f (winOsc V j) ∂(driftBMLaw a 0) =
      (∫⁻ V, f (winOsc V 0) ∂(driftBMLaw a 0)) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    have e : ∀ V : C(ℝ≥0, ℝ), ∏ j ∈ Finset.range (K + 1), f (winOsc V j) =
        f (winOsc V 0) * ∏ j ∈ Finset.range K, f (winOsc (realShift 1 V) j) := fun V => by
      rw [Finset.prod_range_succ', mul_comm]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun j _ => ?_
        rw [winOsc_realShift 1 V (Nat.cast_nonneg j)]
        congr 2
        push_cast; ring
    simp_rw [e]
    have hh : Measurable[realFilt 1] fun V : C(ℝ≥0, ℝ) => f (winOsc V 0) :=
      hf.comp (measurable_winOsc_realFilt (by norm_num))
    have hF : Measurable fun V : C(ℝ≥0, ℝ) => ∏ j ∈ Finset.range K, f (winOsc V j) :=
      Finset.measurable_prod _ fun j _ => hf.comp (measurable_winOsc j)
    rw [lintegral_mul_realShift_driftBMLaw a hh hF, ih, pow_succ, mul_comm]

/-- **Stationarity of the increments**: `E F(V(s + ·) − V(s)) = E F(V)`. -/
theorem lintegral_comp_realShift_driftBMLaw (a : ℝ) (s : ℝ≥0) {F : C(ℝ≥0, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ V, F (realShift s V) ∂(driftBMLaw a 0) = ∫⁻ V, F V ∂(driftBMLaw a 0) := by
  have h := lintegral_mul_realShift_driftBMLaw a (s := s) (h := fun _ => 1) measurable_const hF
  simp only [one_mul, lintegral_const, measure_univ] at h
  exact h

/-! ### The past window under `P_*` -/

variable {d : ℕ} {ξ : ℝ}

/-- `q(0) ≤ e^{ξ osc_{[−1,0]} w}` on `Ω_good`. -/
theorem qProc_zero_le_exp_oscR (hξ : 0 < ξ) (ha : 0 < a) {ω : envSpace d} (hω : ω ∈ goodSet d a) :
    qProc ξ ω 0 ≤ Real.exp (ξ * oscR ω.1 (-1) 0) := by
  set o := oscR ω.1 (-1) 0
  have hcont : Continuous fun v => Real.exp (ξ * ω.1 v) :=
    Real.continuous_exp.comp (continuous_const.mul ω.1.continuous)
  have hlow : Real.exp (-(ξ * o)) ≤ jInt ξ ω 0 := by
    have h1 := jInt_eq_add hξ ha hω (-1) 0
    have h2 : Real.exp (-(ξ * o)) ≤ ∫ v in (-1 : ℝ)..0, Real.exp (ξ * ω.1 v) := by
      have h := intervalIntegral.integral_mono_on (f := fun _ => Real.exp (-(ξ * o)))
        (g := fun v => Real.exp (ξ * ω.1 v)) (a := -1) (b := 0) (μ := volume) (by norm_num)
        intervalIntegrable_const (hcont.intervalIntegrable _ _) (fun v hv => by
          refine Real.exp_le_exp.2 ?_
          have h3 := abs_sub_le_oscR ω.1 hv (show (0 : ℝ) ∈ Icc (-1 : ℝ) 0 from ⟨by norm_num, le_rfl⟩)
          rw [hω.1, sub_zero] at h3
          have h4 : -o ≤ ω.1 v := by
            have := neg_abs_le (ω.1 v); linarith
          nlinarith)
      simpa using h
    have h3 := (jInt_pos hξ ha hω (-1)).le
    linarith
  have hJ := jInt_pos hξ ha hω 0
  rw [qProc, hω.1, mul_zero, Real.exp_zero, div_le_iff₀ hJ]
  calc (1 : ℝ) = Real.exp (ξ * o) * Real.exp (-(ξ * o)) := by rw [← Real.exp_add]; simp
    _ ≤ Real.exp (ξ * o) * jInt ξ ω 0 := mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le

/-- The window `[−1, 0]` of the path under `P₀` has the law of `o_0` under `driftBMLaw a 0`. -/
theorem lintegral_oscR_past_envLaw₀ (a : ℝ) {μG : Measure (DistRd d)} [IsProbabilityMeasure μG]
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (oscR ω.1 (-1) 0) ∂(envLaw₀ d a μG) = ∫⁻ V, G (winOsc V 0) ∂(driftBMLaw a 0) := by
  have hW : (envLaw₀ d a μG).map Prod.fst = wienerDriftLaw a := by
    rw [envLaw₀, Measure.map_fst_prod, measure_univ, one_smul]
  have hfwd : (wienerDriftLaw a).map fwdPath = driftBMLaw a 0 := by
    rw [← hW, Measure.map_map measurable_fwdPath measurable_fst]
    exact map_fwdPath_envLaw₀ a μG
  have e : ∀ w : C(ℝ, ℝ), oscR w (-1) 0 = winOsc (fwdPath (pathShift (-1) w)) 0 := fun w => by
    rw [winOsc, oscR_extF_fwdPath _ le_rfl, oscR_pathShift]
    norm_num
  have hm : Measurable fun w : C(ℝ, ℝ) => G (oscR w (-1) 0) := hG.comp (measurable_oscR_const _ _)
  rw [← lintegral_map (f := fun w : C(ℝ, ℝ) => G (oscR w (-1) 0)) hm measurable_fst, hW]
  simp_rw [e]
  have hps : Measurable (pathShift (-1 : ℝ)) := (Cone.measurable_pathShift (-1 : ℝ))
  have hm2 : Measurable fun w : C(ℝ, ℝ) => G (winOsc (fwdPath w) 0) :=
    hG.comp ((measurable_winOsc 0).comp measurable_fwdPath)
  rw [← lintegral_map (f := fun w : C(ℝ, ℝ) => G (winOsc (fwdPath w) 0)) hm2 hps,
    map_pathShift_wienerDriftLaw, ← hfwd,
    lintegral_map (f := fun V : C(ℝ≥0, ℝ) => G (winOsc V 0)) (hG.comp (measurable_winOsc 0)) measurable_fwdPath]

/-- **The past window under `P_*`**: `E_* g(osc_{[−1,0]} w) ≤ (E₀ q(0))⁻¹ E[e^{ξ o_0} g(o_0)]`. -/
theorem lintegral_past_oscR_le (hξ : 0 < ξ) (ha : 0 < a) {μG : Measure (DistRd d)} [IsProbabilityMeasure μG]
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (oscR ω.1 (-1) 0) ∂(palmLaw d a ξ μG) ≤
      ENNReal.ofReal (∫ ω, qProc ξ ω 0 ∂(envLaw₀ d a μG))⁻¹ *
        ∫⁻ V, ENNReal.ofReal (Real.exp (ξ * winOsc V 0)) * g (winOsc V 0) ∂(driftBMLaw a 0) := by
  set c := ∫ ω, qProc ξ ω 0 ∂(envLaw₀ d a μG)
  have hc : 0 < c := integral_qProc_zero_pos (μG := μG) hξ ha
  have hm : Measurable fun ω : envSpace d => g (oscR ω.1 (-1) 0) :=
    hg.comp ((measurable_oscR_const _ _).comp measurable_fst)
  rw [lintegral_palmLaw hm]
  have hG : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (ξ * x)) * g x :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul hg
  rw [← lintegral_oscR_past_envLaw₀ a (μG := μG) hG, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_goodSet a μG] with ω hω
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (qProc_zero_le_exp_oscR hξ ha hω) (inv_nonneg.2 hc.le)

end ConformalDimension.Radial
