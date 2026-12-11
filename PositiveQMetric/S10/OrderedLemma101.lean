import PositiveQMetric.S10.OrderedDeletion
import PositiveQMetric.S10.Lemma101
import PositiveQMetric.S10.BridgedLemma101
import PositiveQMetric.S10.B2_Vanishing

/-!
# Lemma 10.1 in the paper's order, and PR-SV-10-B2's bundle `S10B2LocalInputs`

Packet PR-SV-10 (round 3), repair of PR-SV-10-B2's finding F1, continued.

* `s10o_lemma_10_1_at`, `s10o_contact_crossing_at`: Lemma 10.1 / (10.1) and its path form at
  contacts (SV-10.3), at an explicit depth `m` (conditions on `m, d, R_K, R_ρ` only) and every
  level `p ∈ (0, p̄(d,N₀,m)]`, for every wide shell radius `R ≥ 2^m` (convolution model).
* `s10o_contactCrossingInput_actual`: for the actual F-0 fields, B2's
  `S10B2ContactCrossingInput P ρ Fd ξ R p₀` at every natural `R ≥ 2^m` and every
  `p₀ ∈ (0, p̄]`, with no input.
* `S10xLocalizedInputs p`: the remaining content of B2's `S10B2LocalInputs` — the localized
  target menus and cheap arms of Lemmas 5.3–5.4 at `0, e₁` (SV-10.4) together with
  Proposition 9.3 / (9.8) for the convolution objective on these menus (§9), i.e. B2's
  `S10B2LocalizedInput`, for every admissible choice of `(R, p_m, p₀)`.
* `s10x_localInputs`: **`S10B2LocalInputs p` from `S10xLocalizedInputs p`.** The shell radius
  is `R = 2^{k₁}` with `k₁` from `s10o_depth_exists` (fixed by the kernel and mollifier supports),
  then `p₀` is chosen below `p̄`, below §5's and §7's smallness at `R`, and below `1/2`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

open S07 Assembly

variable {d : ℕ}

/-- **Lemma 10.1 / (10.1) in the paper's order** (convolution model), at an explicit depth. -/
theorem s10o_lemma_10_1_at {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (hd : 0 < d) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F) (hsym : ConvolutionSymmetryInput P X)
    {RK Rρ : ℝ} (hRestrict : FineRestrictionInput P W F RK Rρ) (hRK : 0 ≤ RK) (hRρ : 0 < Rρ)
    (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hErase : S04WeightedErasureInput d) {ξ : ℝ} (hξ : 0 < ξ)
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (hHm : ∀ n : ℕ, ∀ x, Measurable (fun ω => H n ω x))
    (hFm : ∀ q : CutoffPair, ∀ x, Measurable (fun ω => F q ω x))
    (m : ℕ) (hmesh1 : 6*((largeGapClusterSize d m : ℝ)+1)*(1*rscale m) < 1)
    (hmN : 2 * s10oN0 d RK Rρ ≤ m) (hm1 : 1 ≤ m)
    (pr : ℝ) (hpr : 0 < pr) (hprb : pr ≤ s10oPbar d (s10oN0 d RK Rρ) m) :
    ∀ R : ℝ, (2 : ℝ) ^ m ≤ R → 1 ≤ R →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ L a : ℝ, 0 < L ∧ 0 < a ∧ ∀ n : ℕ,
        ENNReal.ofReal a ≤ P {ω | ENNReal.ofReal
          (lfppSetDist ξ (X n ω) (obox 0 2) (obox 0 (δ / 8)) (obox (e₁ d) (δ / 8))) ≤
          ENNReal.ofReal (L * LQGMetric.lowerQuantile
            (P.map (fun ω => shellCrossing ξ R (X n ω))) (ENNReal.ofReal pr))} := by
  intro R hR hR1 δ hδ hδ1
  obtain ⟨Kdel, hKdel, hdel⟩ := s10o_fixed_deletion_at hW hd h210 hRestrict hRK hRρ hSupport
    hErase hξ hXm hHm hFm m hmesh1 hmN hm1 pr hpr hprb R hR1
  set p : ℝ≥0∞ := ENNReal.ofReal pr with hpdef
  have hpr1 : pr < 1 := hprb.trans_lt (s10oPbar_lt_one _ _ _)
  have hp0 : 0 < p := ENNReal.ofReal_pos.mpr hpr
  have hp1 : p < 1 := ENNReal.ofReal_lt_one.mpr hpr1
  obtain ⟨L, hL, a, ha, hlarge⟩ := s10_stop_localize hd h210 hsym hRρ hSupport hXm hHm hξ
    hp0 hp1 m hR hδ hδ1
  set c : ℕ → ℝ := fun n => LQGMetric.lowerQuantile
    (P.map (fun ω => shellCrossing ξ R (X n ω))) p with hc
  have hRpos : 0 < R := by linarith
  have hcpos : ∀ n, 0 < c n := fun n => HigherDimLFPP.Conc.lowerQuantile_map_pos
    (measurable_acrossDist (fun ω => (X n ω).continuous) (hXm n) ξ 0 (2*R) R).aemeasurable
    (ae_of_all _ fun ω => acrossDist_pos hd (X n ω).continuous hRpos.le (by linarith)) hp0 hp1
  have hafin : a ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top P _) (hlarge m le_rfl)
  have hY : ∀ (n : ℕ) (ω : Ω), ENNReal.ofReal
      (lfppSetDist ξ (X n ω) (obox 0 2) (obox 0 (δ / 8)) (obox (e₁ d) (δ / 8))) ≠ ⊤ :=
    fun _ _ => ENNReal.ofReal_ne_top
  apply s10_cheap_event_all_cutoffs P (fun n ω => ENNReal.ofReal
      (lfppSetDist ξ (X n ω) (obox 0 2) (obox 0 (δ / 8)) (obox (e₁ d) (δ / 8))))
    hY c hcpos m hKdel
  · intro n hn
    have h := hdel (n - m)
    rwa [Nat.sub_add_cancel hn] at h
  · refine ⟨L, a.toReal, hL, ENNReal.toReal_pos ha.ne' hafin, fun n hn => ?_⟩
    rw [ENNReal.ofReal_toReal hafin]
    refine (hlarge n hn).trans (measure_mono fun ω hω => ?_)
    exact ENNReal.ofReal_le_ofReal hω.le

/-- **SV-10.3 in path form at contacts, in the paper's order** (convolution model). -/
theorem s10o_contact_crossing_at {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (hd : 0 < d) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F) (hsym : ConvolutionSymmetryInput P X)
    {RK Rρ : ℝ} (hRestrict : FineRestrictionInput P W F RK Rρ) (hRK : 0 ≤ RK) (hRρ : 0 < Rρ)
    (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hErase : S04WeightedErasureInput d) {ξ : ℝ} (hξ : 0 < ξ)
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (hHm : ∀ n : ℕ, ∀ x, Measurable (fun ω => H n ω x))
    (hFm : ∀ q : CutoffPair, ∀ x, Measurable (fun ω => F q ω x))
    (m : ℕ) (hmesh1 : 6*((largeGapClusterSize d m : ℝ)+1)*(1*rscale m) < 1)
    (hmN : 2 * s10oN0 d RK Rρ ≤ m) (hm1 : 1 ≤ m)
    (pr : ℝ) (hpr : 0 < pr) (hprb : pr ≤ s10oPbar d (s10oN0 d RK Rρ) m) :
    ∀ R : ℝ, (2 : ℝ) ^ m ≤ R → 1 ≤ R →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ L' : ℝ, 0 < L' ∧ ∃ p' : ℝ, 0 < p' ∧
        ∀ (Cn : ℕ → ℝ) (N : ℕ → ℕ),
          (∀ j, Cn (N j) = LQGMetric.lowerQuantile
            (P.map (fun ω => shellCrossing ξ R (X (N j) ω))) (ENNReal.ofReal pr)) →
          ∀ j, ENNReal.ofReal p' ≤ P {ω | ∃ (γ : ℝ → Space d) (y z : Space d),
            (γ 0 ∈ obox (0 : Rd d) (δ / 8) ∧ γ 1 ∈ obox (e₁ d) (δ / 8)) ∧
            HigherDimLQGMetric.IsPiecewiseC1Path γ y z ∧ MapsTo γ (Icc 0 1) (obox (0 : Rd d) 2) ∧
            weightedLength ξ (X (N j) ω) γ < ENNReal.ofReal (L' * Cn (N j))} := by
  intro R hR hR1 δ hδ hδ1
  obtain ⟨L, a, hL, ha, hev⟩ := s10o_lemma_10_1_at hW hd h210 hsym hRestrict hRK hRρ hSupport
    hErase hξ hXm hHm hFm m hmesh1 hmN hm1 pr hpr hprb R hR hR1 δ hδ hδ1
  refine ⟨L + 1, by linarith, a, ha, fun Cn N hCn j => (hev (N j)).trans
    (measure_mono fun ω hω => ?_)⟩
  simp only [mem_ofPred_eq] at hω ⊢
  have hRpos : 0 < R := by linarith
  have hpr1 : pr < 1 := hprb.trans_lt (s10oPbar_lt_one _ _ _)
  have hc : 0 < LQGMetric.lowerQuantile
      (P.map (fun ω => shellCrossing ξ R (X (N j) ω))) (ENNReal.ofReal pr) :=
    HigherDimLFPP.Conc.lowerQuantile_map_pos
      (measurable_acrossDist (fun ω => (X (N j) ω).continuous) (hXm (N j)) ξ 0 (2*R) R).aemeasurable
      (ae_of_all _ fun ω => acrossDist_pos hd (X (N j) ω).continuous hRpos.le (by linarith))
      (ENNReal.ofReal_pos.mpr hpr) (ENNReal.ofReal_lt_one.mpr hpr1)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hω
  rw [hCn j]
  exact s10_cheap_path_of_setDist (X (N j) ω).continuous hδ hδ1 hd (by nlinarith)

/-- **B2's `S10B2ContactCrossingInput` for the actual stationary field, in the paper's order, no
input**: at a depth `m` satisfying the conditions of `s10o_depth_exists` for `(R_K, R_ρ+1)`,
every natural shell radius `R ≥ 2^m` and every level `p₀ ∈ (0, p̄]`. -/
theorem s10o_contactCrossingInput_actual [NeZero d] {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    (m : ℕ) (hmesh1 : 6*((largeGapClusterSize d m : ℝ)+1)*(1*rscale m) < 1)
    (hmN : 2 * s10oN0 d RK (Rρ + 1) ≤ m) (hm1 : 1 ≤ m)
    (p₀ : ℝ) (hp₀ : 0 < p₀) (hp₀b : p₀ ≤ s10oPbar d (s10oN0 d RK (Rρ + 1)) m)
    (R : ℕ) (hR : 2 ^ m ≤ R) :
    S10B2ContactCrossingInput P ρ Fd ξ R p₀ := by
  have hP := hW.isProbabilityMeasure
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  choose Hs hH using fun k : ℝ≥0 => exists_sharpVersion hW K k
  have hρ' : tsupport ρ.1 ⊆ Metric.closedBall 0 (Rρ + 1) :=
    hρ.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hR' : (2 : ℝ) ^ m ≤ (R : ℝ) := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := le_trans (one_le_pow₀ (by norm_num)) hR'
  intro δ hδ hδ1
  exact s10o_contact_crossing_at hW hd (Bridges.ConvolutionDecompositionInput_holds hW K hF ρ hH)
    (Bridges.ConvolutionSymmetryInput_holds hW K hF ρ)
    (Bridges.FineRestrictionInput_holds hW K hF ρ hH hK (by linarith) hρ') hRK (by linarith)
    (s10br_support_of_tsupport ρ hρ) S04.B2.s04WeightedErasureInput_holds hξ
    (fun n x => s10br_measX hF ρ n x) (fun n x => s10br_measH hH n x) (s10br_measF hF ρ hH)
    m hmesh1 hmN hm1 p₀ hp₀ hp₀b (R : ℝ) hR' hR1 δ hδ hδ1

/-- **The remaining content of PR-SV-10-B2's bundle `S10B2LocalInputs`** (named input): for every
kernel, natural shell radius `R > 0`, realization, moment order `p_m` and level `p₀ ∈ (0, 1/2]` in
the ranges of §§5–7, B2's `S10B2LocalizedInput` for all small envelope slacks: the localized
target menus and cheap arms of Lemmas 5.3–5.4 at `0, e₁` (SV-10.4; producer §5 at this
geometry, after §6's `BridgedArms` pattern) and Proposition 9.3 / (9.8) for the convolution
objective on these menus (producer §9, SV-09.23; `network_bernstein_bridged` covers it for any
field given its coordinate realization and block presentations). -/
def S10xLocalizedInputs (p : Parameters) : Prop :=
  letI : NeZero p.d := ⟨by have := p.dimension; omega⟩
  0 < Q p → ∀ (K : NoiseKernel p.d) (R : ℕ), 0 < R →
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ},
    IsWhiteNoise P W → ∀ (Fd : Ω → Distribution p.d) (Hs : ℝ≥0 → Space p.d → Ω → ℝ),
      IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd → ∀ hH : (∀ k, IsSharpVersion P W K k (Hs k)),
      ∀ pm p₀ : ℝ, 0 < pm → pm < 1 / 8 → 8 * pm * p.ξ.1 < Q p → 0 < p₀ → p₀ ≤ 1 / 2 →
        ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
          ∀ α ε δ : ℝ, max 0 (Q p - 1 / p.ξ.1) < α → α < Q p → 0 < ε → 0 < δ → δ < 1 / 2 →
            S10B2LocalizedInput P p.ξ.1 α ε δ (srcH Hs (fun k => (hH k).continuous))
              (srcX p.ρ Fd) (s10b2C P p.ρ Fd p.ξ.1 (Q p) η R p₀)
              (recordRatio (s10b2A P p.ρ Fd p.ξ.1 pm) (s10b2C P p.ρ Fd p.ξ.1 (Q p) η R p₀))

/-- **PR-SV-10-B2's `S10B2LocalInputs p` from the localized inputs alone** (F1 repaired: the
shell radius `R = 2^{k₁}` is fixed by the supports, then `p₀` is chosen small). -/
theorem s10x_localInputs (p : Parameters) (hloc : S10xLocalizedInputs p) :
    S10B2LocalInputs p := by
  have hNZ : NeZero p.d := ⟨by have := p.dimension; omega⟩
  intro hQ _hexp K
  obtain ⟨RK, hRK, hK⟩ := s10b2_kernel_radius K
  obtain ⟨Rρ, hRρ, hρ⟩ := s10b2_mollifier_radius p.ρ
  obtain ⟨k₁, hk₁⟩ := s10o_depth_exists p.d RK (Rρ + 1)
  obtain ⟨hgeo, hmN, hm1⟩ := hk₁ k₁ le_rfl
  refine ⟨2 ^ k₁, by positivity, fun {Ω} _ {P} {W} hW Fd Hs hF hH => ?_⟩
  have hξ : 0 < p.ξ.1 := p.ξ.2
  -- the moment order
  set pm : ℝ := min (1 / 16) (Q p / (16 * p.ξ.1)) with hpm
  have hpm0 : 0 < pm := lt_min (by norm_num) (by positivity)
  have hpm8 : pm < 1 / 8 := (min_le_left _ _).trans_lt (by norm_num)
  have hpmQ : 8 * pm * p.ξ.1 < Q p := by
    have h1 : pm ≤ Q p / (16 * p.ξ.1) := min_le_right _ _
    have h2 : 8 * pm * p.ξ.1 ≤ 8 * (Q p / (16 * p.ξ.1)) * p.ξ.1 := by gcongr
    have h3 : 8 * (Q p / (16 * p.ξ.1)) * p.ξ.1 = Q p / 2 := by field_simp; ring
    linarith
  -- the label parameter `θ = (2·3^d)⁻¹` and the level `p₀`
  set θr : ℝ := 1 / (2 * (3 : ℝ) ^ p.d) with hθr
  have hθr0 : 0 < θr := by positivity
  have hθr1 : θr ≤ 1 := by
    rw [hθr, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (3 : ℝ) ^ p.d := one_le_pow₀ (by norm_num)
    linarith
  set θ : ℝ≥0∞ := ENNReal.ofReal θr with hθ
  set N7 := s10b2N7 p.d (2 ^ k₁) RK Rρ
  set N5 := s10b2N5 p.d (2 ^ k₁) RK Rρ
  set p₀ : ℝ := min (min (s10oPbar p.d (s10oN0 p.d RK (Rρ + 1)) k₁) (1 / 2))
    (min (θr ^ N7 / (7 : ℝ) ^ p.d) (θr ^ N5)) with hp₀
  have hp₀0 : 0 < p₀ := lt_min (lt_min (s10oPbar_pos _ _ _) (by norm_num))
    (lt_min (by positivity) (by positivity))
  have hp₀b : p₀ ≤ s10oPbar p.d (s10oN0 p.d RK (Rρ + 1)) k₁ :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hp₀2 : p₀ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hp₀7 : p₀ ≤ θr ^ N7 / (7 : ℝ) ^ p.d := (min_le_right _ _).trans (min_le_left _ _)
  have hp₀5 : p₀ ≤ θr ^ N5 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨pm, hpm0, hpm8, hpmQ, RK, Rρ, p₀, θ, hK, hRK, hRρ, hρ, hp₀0, hp₀2,
    ENNReal.ofReal_le_one.mpr hθr1, ?_, ?_, ?_, ?_, ?_⟩
  · -- `3^d θ ≤ 1/2`
    rw [hθ, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
        one_div]]
    apply ENNReal.ofReal_le_ofReal
    rw [hθr]; field_simp; norm_num
  · -- §7's smallness at `R`
    rw [hθ, ← ENNReal.ofReal_pow hθr0.le, ← ENNReal.ofReal_ofNat 7,
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h7 : (0 : ℝ) < (7 : ℝ) ^ p.d := by positivity
    have := mul_le_mul_of_nonneg_left hp₀7 h7.le
    rwa [mul_div_cancel₀ _ h7.ne'] at this
  · -- §5's smallness at `R`
    rw [hθ, ← ENNReal.ofReal_pow hθr0.le]
    exact ENNReal.ofReal_le_ofReal hp₀5
  · -- SV-10.3 at `R`, F1 repaired
    exact s10o_contactCrossingInput_actual hW K hF p.ρ hK hRK hRρ hρ hξ k₁ hgeo hmN hm1 p₀ hp₀0
      hp₀b (2 ^ k₁) le_rfl
  · -- the localized menus and (9.8)
    exact hloc hQ K (2 ^ k₁) (by positivity) hW Fd Hs hF hH pm p₀ hpm0 hpm8 hpmQ hp₀0 hp₀2

end PositiveQMetric

#print axioms PositiveQMetric.s10o_lemma_10_1_at
#print axioms PositiveQMetric.s10o_contact_crossing_at
#print axioms PositiveQMetric.s10o_contactCrossingInput_actual
#print axioms PositiveQMetric.s10x_localInputs
