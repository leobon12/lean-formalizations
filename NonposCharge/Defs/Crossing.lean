import NonposCharge.Defs.Field
import PositiveQMetric.S04.AnnularExponent
import PositiveQMetric.Prelim.E21SharpMoment

/-!
# Path metrics, reference crossing, charge and normalizer (Definitions 1.2-1.5)

Reused from `PositiveQMetric`:
* `weightedLength ξ f P = ∫_P e^{ξ f} |dz|` for a piecewise `C¹` path `P : [0,1] → ℝ^d`, and
  `D_f(x,y;U) = weightedDistanceIn ξ f U x y ∈ [0,∞]`, the infimum over piecewise `C¹` paths in `U` from `x` to `y`, with
  `inf ∅ = ∞`; the same definition serves for closed sets `F` (Definition 1.2, `def:pathmetric`). Only the values of `f`
  on `U` matter;
* `D_f(A,B;U) = weightedSetDistanceIn ξ f U A B`, the infimum over `x ∈ A`, `y ∈ B`;
* `annularQ K ξ`, the exponent of `T_n`; it is `q(ξ)` in Definition 1.4 (`def:charge`).

New: `T_t` for real `t ≥ 0` (`PositiveQMetric` has it only for integers `n`), and the normalizer `a_t`
(`PositiveQMetric` normalizes by a median of a point-to-point distance, the text by `(E[T_t^{-1}])^{-1}`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

/-- The boundary `∂C_r(z)` of the closed cube is `{x : |x - z|_∞ = r}` (check of the reused definition `lsph`). -/
theorem mem_lsph_iff {z x : Space d} {r : ℝ} :
    x ∈ lsph z r ↔ (∀ i, |x i - z i| ≤ r) ∧ ∃ i, |x i - z i| = r := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra hne
    push Not at hne
    exact h2 fun i => lt_of_le_of_ne (h1 i) (hne i)
  · rintro ⟨h1, i, hi⟩
    exact ⟨h1, fun h2 => (h2 i).ne hi⟩

/-- `D_f(∂C_1, ∂C_2; ℝ^d)`, the crossing distance of **Definition 1.3** (`def:crossing`) for one function `f`. -/
def crossing (ξ : ℝ) (f : Space d → ℝ) : ℝ≥0∞ :=
  weightedSetDistanceIn ξ f univ (lsph 0 1) (lsph 0 2)

/-- The crossing distance is the real number `acrossDist` used for the quoted results of `PositiveQMetric`. -/
theorem crossing_eq_ofReal (hd : 0 < d) (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) :
    crossing ξ f = ENNReal.ofReal (acrossDist ξ f 0 2 1) :=
  weightedSetDistanceIn_eq_ofReal ξ hf ⟨_, add_smul_e₁_mem_lsph hd 0 zero_le_one⟩
    ⟨_, add_smul_e₁_mem_lsph hd 0 zero_le_two⟩ (fun x _ y _ => pcwJoined_univ x y)

theorem toReal_crossing (hd : 0 < d) (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) :
    (crossing ξ f).toReal = acrossDist ξ f 0 2 1 := by
  rw [crossing_eq_ofReal hd ξ hf, ENNReal.toReal_ofReal (acrossDist_nonneg ξ f 0 2 1)]

/-- "Clearly `0 < T_t`." -/
theorem crossing_pos (hd : 0 < d) (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) : 0 < crossing ξ f := by
  rw [crossing_eq_ofReal hd ξ hf]
  exact ENNReal.ofReal_pos.2 (acrossDist_pos hd hf zero_le_one one_lt_two)

/-- "Clearly `T_t < ∞`." -/
theorem crossing_lt_top (hd : 0 < d) (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) : crossing ξ f < ∞ := by
  rw [crossing_eq_ofReal hd ξ hf]
  exact ENNReal.ofReal_lt_top

/-- The crossing distance is a Borel functional of a continuous function. -/
theorem measurable_crossing (hd : 0 < d) (ξ : ℝ) :
    Measurable fun f : C(Space d, ℝ) => crossing ξ f := by
  have : (fun f : C(Space d, ℝ) => crossing ξ f) =
      fun f : C(Space d, ℝ) => ENNReal.ofReal (acrossDist ξ f 0 2 1) :=
    funext fun f => crossing_eq_ofReal hd ξ f.continuous
  rw [this]
  exact (measurable_acrossDist_continuousMap ξ 0 2 1).ennreal_ofReal

/-- The remark after Definition 1.3: the paths may be restricted to the closed shell `C_2 \ C_1°`. -/
theorem crossing_eq_shell (hd : 0 < d) (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) :
    crossing ξ f = weightedSetDistanceIn ξ f (cbox 0 2 \ obox 0 1) (lsph 0 1) (lsph 0 2) := by
  rw [← closed_crossing_eq_shell ξ hf 0 one_lt_two,
    closed_crossing_eq_ofReal_acrossDist hd ξ hf 0 zero_le_one one_lt_two, crossing_eq_ofReal hd ξ hf]

/-- **Definition 1.4** (`def:charge`): the set-to-set charge `q(ξ)`. It is the number `Q_a` of `PositiveQMetric`, chosen there from
the theorem that exactly one real number satisfies `(1/n) log₂ med(T_n) → -(1 - ξ Q_a)` (`existsUnique_annularQ`,
`inp:exponent`); the default value `0` of `annularQ` is taken only if `d < 3` or `ξ ≤ 0`, which the theorems below exclude.
See `Setup.tendsto_medT` and `Setup.eq_charge_of_tendsto`. -/
def charge (K : NoiseKernel d) (ξ : ℝ) : ℝ := annularQ K ξ

/-- `χ = 1 - ξ q`, (1.6) in Definition 1.4. -/
def chi (K : NoiseKernel d) (ξ : ℝ) : ℝ := 1 - ξ * charge K ξ

namespace Setup

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Definition 1.3** (`def:crossing`): `T_t = D_{H_t}(∂C_1, ∂C_2; ℝ^d)`, `t ≥ 0`. -/
def T (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ := crossing ξ (S.sharp t ω)

/-- The (lower) median of `T_t`. By `crossingQuantile_annularQ_limit` of `PositiveQMetric` all fixed quantiles of `T_n`, hence
all choices of a median, have the same exponent. -/
def medT (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) : ℝ :=
  LQGMetric.lowerQuantile (P.map fun ω => (S.T ξ t ω).toReal) (ENNReal.ofReal (1 / 2))

/-- **Definition 1.5** (`def:a`): `a_t = (E[T_t^{-1}])^{-1}`. The expectation is taken in `[0,∞]`; `toReal` is harmless because
`0 < E[T_t^{-1}] < ∞` (`lintegral_inv_T_ne_zero`, `lintegral_inv_T_ne_top`). The number depends only on `K`, `ξ`, `t`
(`a_eq`). -/
def a (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) : ℝ := ((∫⁻ ω, (S.T ξ t ω)⁻¹ ∂P)⁻¹).toReal

/-- `H_{s,t}` is a version of the white-noise integral also for `s = t`. -/
theorem band_le (S : Setup K P) {s t : ℝ} (hst : s ≤ t) :
    HigherDimLFPP.IsBandVersion P S.W K.1 ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-s)) (S.H s t) := by
  rcases hst.eq_or_lt with rfl | h
  · have h2 : (0 : ℝ) < (2 : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by norm_num) _
    refine ⟨S.continuous_H le_rfl, S.measurable_H le_rfl, fun x => ?_⟩
    have hnorm : ‖HigherDimLFPP.bandVec K.1 ((2 : ℝ) ^ (-s)) ((2 : ℝ) ^ (-s)) x‖ = 0 := by
      have hh := HigherDimLFPP.norm_bandVec_sq K.2 h2 le_rfl x
      rwa [div_self h2.ne', Real.log_one, sq_eq_zero_iff] at hh
    have hh := S.whiteNoise.ae_eq_zero_of_norm_eq_zero
      (fun _ : Fin 1 => HigherDimLFPP.bandVec K.1 ((2 : ℝ) ^ (-s)) ((2 : ℝ) ^ (-s)) x)
      (fun _ => (1 : ℝ)) (by simpa using hnorm)
    filter_upwards [hh] with ω hω
    rw [S.band_self]
    simpa using hω.symm
  · exact S.band s t h

/-- `H_t` is the sharp field of `PositiveQMetric`. -/
theorem isSharpVersion (S : Setup K P) (t : ℝ≥0) : IsSharpVersion P S.W K t (S.H 0 t) := by
  have h := S.band_le (s := 0) (t := t) t.2
  simpa only [IsSharpVersion, dyadicScale, neg_zero, Real.rpow_zero] using h

/-- The fields `H_n`, `n ∈ ℕ`, form the dyadic family for which the quoted results of `PositiveQMetric` are stated. -/
theorem isDyadicRealization (S : Setup K P) :
    IsDyadicRealization K.1 P S.W (fun n : ℕ => S.H 0 n) := by
  refine ⟨S.whiteNoise, fun n => ?_⟩
  have h := S.band_le (s := 0) (t := n) n.cast_nonneg
  simpa only [neg_zero, Real.rpow_zero, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow] using h

theorem T_pos (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (ω : Ω) : 0 < S.T ξ t ω :=
  crossing_pos (Nat.pos_of_ne_zero (NeZero.ne d)) ξ (S.sharp t ω).continuous

theorem T_lt_top (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (ω : Ω) : S.T ξ t ω < ∞ :=
  crossing_lt_top (Nat.pos_of_ne_zero (NeZero.ne d)) ξ (S.sharp t ω).continuous

theorem toReal_T (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (ω : Ω) :
    (S.T ξ t ω).toReal = acrossDist ξ (fun z => S.H 0 t z ω) 0 2 1 :=
  toReal_crossing (Nat.pos_of_ne_zero (NeZero.ne d)) ξ (S.sharp t ω).continuous

theorem measurable_T (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) : Measurable (S.T ξ t) :=
  (measurable_crossing (Nat.pos_of_ne_zero (NeZero.ne d)) ξ).comp (S.measurable_sharp t)

/-- (1.6) in Definition 1.4: `-(1/n) log₂ med(T_n) → χ = 1 - ξ q`. -/
theorem tendsto_medT (S : Setup K P) (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun n : ℕ => -(1 / (n : ℝ) * Real.logb 2 (S.medT ξ n))) atTop (𝓝 (chi K ξ)) := by
  have h := (annularQ_spec hd K hξ S.isDyadicRealization).neg
  rw [neg_neg] at h
  refine h.congr fun n => ?_
  have he : S.medT ξ n = crossingMedian P ξ (fun n : ℕ => S.H 0 n) n := by
    unfold medT crossingMedian crossingQuantile crossingDistance
    congr 2
    funext ω
    exact S.toReal_T ξ n ω
  rw [he, crossingLogMedian, Real.logb]
  ring

/-- `q(ξ)` is the only real number with (1.6). -/
theorem eq_charge_of_tendsto (S : Setup K P) (hd : 3 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ)
    (hq : Tendsto (fun n : ℕ => -(1 / (n : ℝ) * Real.logb 2 (S.medT ξ n))) atTop (𝓝 (1 - ξ * q))) :
    q = charge K ξ := by
  have h := tendsto_nhds_unique hq (S.tendsto_medT hd hξ)
  have h' : ξ * q = ξ * charge K ξ := by unfold chi at h; linarith
  exact mul_left_cancel₀ hξ.ne' h'

/-- `E[T_t^{-1}] > 0`. -/
theorem lintegral_inv_T_ne_zero (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) : ∫⁻ ω, (S.T ξ t ω)⁻¹ ∂P ≠ 0 := by
  have := S.isProbabilityMeasure
  intro h
  obtain ⟨ω, hω⟩ := ((lintegral_eq_zero_iff (S.measurable_T ξ t).inv).1 h).exists
  exact ENNReal.inv_ne_zero.2 (S.T_lt_top ξ t ω).ne hω

/-- `E[T_t^{-1}] < ∞`, because `T_t^{-1} ≤ exp(ξ sup_{C_2} |H_t|)`. -/
theorem lintegral_inv_T_ne_top (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (t : ℝ≥0) :
    ∫⁻ ω, (S.T ξ t ω)⁻¹ ∂P ≠ ∞ := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨C, -, hC⟩ := sharp_field_exp_sup_abs K.2 (R := 2) (u := ξ) zero_le_two hξ
  obtain ⟨hint, -⟩ := hC S.whiteNoise (dyadicScale t).2 (dyadicScale_le_one t) (S.isSharpVersion t) 0
  refine ne_top_of_le_ne_top hint.lintegral_lt_top.ne (lintegral_mono fun ω => ?_)
  have hc : Continuous fun z => S.H 0 t z ω := S.continuous_H t.2 ω
  set M : ℝ := ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) 2, |S.H 0 t z ω| with hM
  have hK : IsCompact (HigherDimLFPP.Osc.box (0 : Space d) 2) := HigherDimLFPP.Osc.isCompact_box 0 2
  have hb : ∀ z ∈ cbox (0 : Space d) 2, |S.H 0 t z ω| ≤ M := fun z hz =>
    HigherDimLFPP.Conc.abs_le_iSup_abs_of_isCompact hK hc hz
  have hlow : Real.exp (-(ξ * M)) * (2 - 1) ≤ acrossDist ξ (fun z => S.H 0 t z ω) 0 2 1 := by
    refine exp_mul_le_acrossDist hd0 hc zero_le_one one_lt_two fun z hz => ?_
    have := (abs_le.1 (hb z hz.1)).1
    nlinarith
  have hT : ENNReal.ofReal (Real.exp (-(ξ * M))) ≤ S.T ξ t ω := by
    rw [T, crossing_eq_ofReal hd0 ξ (S.sharp t ω).continuous]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hlow)
    ring
  calc (S.T ξ t ω)⁻¹ ≤ (ENNReal.ofReal (Real.exp (-(ξ * M))))⁻¹ := ENNReal.inv_le_inv.2 hT
    _ = ENNReal.ofReal (Real.exp (ξ * M)) := by
        rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg]

/-- `a_t^{-1} = E[T_t^{-1}]`, without default values. -/
theorem ofReal_inv_a (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (t : ℝ≥0) :
    ENNReal.ofReal (S.a ξ t)⁻¹ = ∫⁻ ω, (S.T ξ t ω)⁻¹ ∂P := by
  rw [a, ENNReal.toReal_inv, inv_inv, ENNReal.ofReal_toReal (S.lintegral_inv_T_ne_top hξ t)]

/-- `0 < a_t < ∞`: `a_t` is a positive real number. -/
theorem a_pos (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (t : ℝ≥0) : 0 < S.a ξ t :=
  ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 (S.lintegral_inv_T_ne_top hξ t))
    (ENNReal.inv_ne_top.2 (S.lintegral_inv_T_ne_zero ξ t))

/-- `a_t` does not depend on the probability space, the white noise or the versions of the fields. -/
theorem a_eq (S : Setup K P) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} (S' : Setup K P')
    (ξ : ℝ) (t : ℝ≥0) : S.a ξ t = S'.a ξ t := by
  have hm := measurable_crossing (Nat.pos_of_ne_zero (NeZero.ne d)) (d := d) ξ
  have hlaw := (S.isSharpVersion t).map_comp_eq_of_measurable (S'.isSharpVersion t) S.whiteNoise S'.whiteNoise
    (G := fun f => crossing ξ f) hm
  have h1 : ∫⁻ ω, (S.T ξ t ω)⁻¹ ∂P = ∫⁻ x, x⁻¹ ∂(P.map (S.T ξ t)) :=
    (lintegral_map measurable_inv (S.measurable_T ξ t)).symm
  have h2 : ∫⁻ ω, (S'.T ξ t ω)⁻¹ ∂P' = ∫⁻ x, x⁻¹ ∂(P'.map (S'.T ξ t)) :=
    (lintegral_map measurable_inv (S'.measurable_T ξ t)).symm
  have hlaw' : P.map (S.T ξ t) = P'.map (S'.T ξ t) := hlaw
  rw [a, a, h1, h2, hlaw']

end Setup
end NonposCharge
