import PositiveQMetric.S04.PointExponent
import PositiveQMetric.S04.FunctionalQuantileTransfer
import PositiveQMetric.Prelim.E22Levels
import HigherDimLQGMetric.DGZ.FunctionalsLaw

/-!
# SV-04.10: similarities and the exponent of every `(1,2)`-annulus

Proposition 4.4, similarity/shape transfer, paper p. 21, source text lines
1084–1095. For a fixed similarity `S(z) = x₀ + r z` (`r > 0`), the crossing of
the cube annulus `B̄_{2r}(x₀) \ B_r(x₀)` by the sharp field `H_n` has, by the
library's similarity covariance of laws (`map_acrossDist_sim_eq`), the law of
`r · D(B̄₁, S₂)` for a version of the band `H_{2⁻ⁿ/r, 1/r}`. That band differs
from `H_{2⁻ⁿ,1}` by one fixed-log-width coarse band and one fixed-log-width
cutoff band; the library's Gaussian band supremum bound
(`HigherDimLFPP.exists_bandSup_bounds`) controls both by `O(√(n+1))` on the
reference cube, and the field-error quantile transfer
(`functional_quantile_of_field_error`) moves fixed log quantiles by `O(√(n+1))`.
The additive `log r` is retained (IMPRECISE in the source: harmless, not zero).

Exports: `annulusQuantile` (lower quantile of a translated/dilated reference
crossing), `annulusQuantile_log_window` (the `O(√(n+1))` comparison) and
`annulusQuantile_annularQ_limit` (all similar `(1,2)`-annuli have the
exponent of SV-04.9, at every fixed level). Rotations are not needed for cube
annuli centred anywhere; the same argument applies with
`IsBandVersion.comp_sim`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox)

namespace PositiveQMetric

/-- Lower quantile of the crossing of the cube annulus `B̄_{2r}(x₀) \ B_r(x₀)`. -/
def annulusQuantile {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℝ)
    (Y : ℕ → Space d → Ω → ℝ) (x₀ : Space d) (r q : ℝ) (n : ℕ) : ℝ :=
  LQGMetric.lowerQuantile (P.map fun ω => acrossDist ξ (fun z => Y n z ω) x₀ (2 * r) r)
    (ENNReal.ofReal q)

/-- Two adjacent bands add to the union band. -/
theorem bandVersion_add {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {κ : Space d → ℝ} (hκ : IsLFPPKernel κ)
    (hW : IsWhiteNoise P W) {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    {H₁ H₂ : Space d → Ω → ℝ} (h₁ : IsBandVersion P W κ a b H₁)
    (h₂ : IsBandVersion P W κ b c H₂) :
    IsBandVersion P W κ a c (fun z ω => H₁ z ω + H₂ z ω) where
  continuous ω := (h₁.continuous ω).add (h₂.continuous ω)
  measurable z := (h₁.measurable z).add (h₂.measurable z)
  ae_eq z := by
    filter_upwards [h₁.ae_eq z, h₂.ae_eq z, hW.bandVec_add_ae hκ ha hab hbc z]
      with ω e1 e2 e3
    rw [e1, e2, e3]

/-- Lower quantiles commute with positive scaling. -/
theorem lowerQuantile_map_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {r : ℝ} (hr : 0 < r)
    {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) :
    LQGMetric.lowerQuantile (P.map fun ω => r * X ω) p =
      r * LQGMetric.lowerQuantile (P.map X) p := by
  have hrX : Measurable fun ω => r * X ω := hX.const_mul r
  have key : ∀ x : ℝ, (P.map fun ω => r * X ω) (Iic x) = (P.map X) (Iic (x / r)) := by
    intro x
    rw [Measure.map_apply hrX measurableSet_Iic, Measure.map_apply hX measurableSet_Iic]
    congr 1
    ext ω
    simp only [mem_preimage, mem_Iic]
    rw [le_div_iff₀ hr, mul_comm]
  apply le_antisymm
  · apply (LQGMetric.le_measure_Iic_iff_lowerQuantile_le hp0 hp1).1
    rw [key, mul_div_cancel_left₀ _ hr.ne']
    exact (LQGMetric.le_measure_Iic_iff_lowerQuantile_le hp0 hp1).2 le_rfl
  · rw [← le_div_iff₀' hr]
    apply (LQGMetric.le_measure_Iic_iff_lowerQuantile_le hp0 hp1).1
    rw [← key]
    exact (LQGMetric.le_measure_Iic_iff_lowerQuantile_le hp0 hp1).2 le_rfl

/-- `supMean` grows like `√(1+ℓ)`. -/
theorem supMean_le_sqrt {d : ℕ} {L V ℓ : ℝ} (hL : 0 ≤ L) (hV : 0 ≤ V) (hℓ : 0 ≤ ℓ) :
    SupB.supMean d L V ℓ ≤ (2 * Real.sqrt (V / 2) + Osc.blockConst d L (Real.sqrt d) +
      2 * Real.sqrt (Real.pi ^ 2 * (Real.sqrt (d : ℝ) ^ 2 * L) / 8)) * Real.sqrt (1 + ℓ) := by
  have h1 : 1 ≤ Real.sqrt (1 + ℓ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + ℓ by linarith)
  have hb : 0 ≤ Osc.blockConst d L (Real.sqrt d) := Osc.blockConst_nonneg d (Real.sqrt_nonneg _)
  unfold SupB.supMean
  nlinarith [mul_le_mul_of_nonneg_left h1 hb, Real.sqrt_nonneg (V / 2),
    Real.sqrt_nonneg (Real.pi ^ 2 * (Real.sqrt (d : ℝ) ^ 2 * L) / 8)]

/-- `√(1 + d log(c 2ⁿ + 1)) ≤ K √(n+1)` for fixed `c ≥ 0`. -/
theorem sqrt_one_add_log_dyadic_le (d : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      Real.sqrt (1 + d * Real.log (c * (2 : ℝ) ^ n + 1)) ≤ K * Real.sqrt ((n : ℝ) + 1) := by
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlc : 0 ≤ Real.log (c + 1) := Real.log_nonneg (by linarith)
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hpos : 0 < 1 + d * (Real.log (c + 1) + Real.log 2) := by positivity
  refine ⟨Real.sqrt (1 + d * (Real.log (c + 1) + Real.log 2)), Real.sqrt_pos.mpr hpos,
    fun n => ?_⟩
  rw [← Real.sqrt_mul hpos.le]
  apply Real.sqrt_le_sqrt
  have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hlog : Real.log (c * (2 : ℝ) ^ n + 1) ≤ Real.log (c + 1) + (n : ℝ) * Real.log 2 := by
    calc Real.log (c * (2 : ℝ) ^ n + 1) ≤ Real.log ((c + 1) * (2 : ℝ) ^ n) := by
          apply Real.log_le_log (by positivity)
          nlinarith
      _ = Real.log (c + 1) + (n : ℝ) * Real.log 2 := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc 1 + d * Real.log (c * (2 : ℝ) ^ n + 1) ≤ 1 + d * (Real.log (c + 1) + n * Real.log 2) := by
        gcongr
    _ ≤ (1 + d * (Real.log (c + 1) + Real.log 2)) * ((n : ℝ) + 1) := by
        nlinarith [mul_nonneg hd hlc, mul_nonneg hd hl2, mul_nonneg (mul_nonneg hd hlc) hn,
          mul_nonneg (mul_nonneg hd hl2) hn]

/-- The band `H_{a/r,1/r}` and `H_{a,1}` (`a = 2⁻ⁿ`) differ on the reference
cube by `O(√(n+1))` outside an arbitrarily small fixed probability. -/
theorem similar_band_error_R {d : ℕ} [NeZero d] (K : NoiseKernel d) {r : ℝ} (hr : 0 < r)
    {R₀ : ℝ} (hR₀ : 0 < R₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W → ∀ n : ℕ,
      ∀ {X Z : Space d → Ω → ℝ},
      IsBandVersion P W K.1 ((2 : ℝ)⁻¹ ^ n) 1 X →
      IsBandVersion P W K.1 ((2 : ℝ)⁻¹ ^ n / r) (1 / r) Z →
      P {ω | ∃ z ∈ cbox (0 : Space d) R₀, C * Real.sqrt ((n : ℝ) + 1) < |Z z ω - X z ω|} ≤
        ENNReal.ofReal δ := by
  obtain ⟨L, hL, htail⟩ := exists_bandSup_bounds (d := d) K.2
  let V : ℝ := Real.log (r + r⁻¹ + 1) + 1
  have hlogV : 0 ≤ Real.log (r + r⁻¹ + 1) := Real.log_nonneg (by
    have : 0 < r⁻¹ := inv_pos.mpr hr; linarith)
  have hV : 0 < V := by dsimp [V]; linarith
  let u₀ : ℝ := Real.sqrt (2 * V * Real.log (4 / δ + 1))
  have hlogδ : 0 ≤ Real.log (4 / δ + 1) := Real.log_nonneg (by
    have : 0 < 4 / δ := by positivity
    linarith)
  have hu₀ : 0 ≤ u₀ := Real.sqrt_nonneg _
  have hexp : 2 * Real.exp (-u₀ ^ 2 / (2 * V)) ≤ δ / 2 := by
    have hsq : u₀ ^ 2 = 2 * V * Real.log (4 / δ + 1) := Real.sq_sqrt (by positivity)
    have : -u₀ ^ 2 / (2 * V) = -Real.log (4 / δ + 1) := by
      rw [hsq]; field_simp
    rw [this, Real.exp_neg, Real.exp_log (by positivity)]
    rw [show 2 * (4 / δ + 1)⁻¹ = 2 / (4 / δ + 1) by ring, div_le_div_iff₀ (by positivity)
      (by norm_num)]
    have : 2 * 2 ≤ δ * (4 / δ + 1) := by
      rw [mul_add, mul_div_cancel₀ _ hδ.ne']; linarith
    linarith
  let m₀ : ℝ := min 1 r⁻¹
  have hm₀ : 0 < m₀ := lt_min one_pos (inv_pos.mpr hr)
  obtain ⟨Kd, hKd, hKbound⟩ := sqrt_one_add_log_dyadic_le d (c := (2 * R₀) / m₀) (by positivity)
  let Cs : ℝ := 2 * Real.sqrt (V / 2) + Osc.blockConst d L (Real.sqrt d) +
    2 * Real.sqrt (Real.pi ^ 2 * (Real.sqrt (d : ℝ) ^ 2 * L) / 8)
  have hCs : 0 ≤ Cs := by
    have := Osc.blockConst_nonneg d (L := L) (Real.sqrt_nonneg (d : ℝ))
    dsimp [Cs]; positivity
  let C : ℝ := 2 * (Cs * Kd + u₀) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω _ P W hW n X Z hX hZ
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let a : ℝ := (2 : ℝ)⁻¹ ^ n
  have ha : 0 < a := by positivity
  have ha1 : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hsq1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) + 1 by
      have := Nat.cast_nonneg (α := ℝ) n; linarith)
  -- generic two-band estimate
  have key : ∀ (B F : Space d → Ω → ℝ) (xB yB xF yF : ℝ), 0 < xB → xB ≤ yB → 0 < xF →
      xF ≤ yF → IsBandVersion P W K.1 xB yB B → IsBandVersion P W K.1 xF yF F →
      Real.log (yB / xB) ≤ V → Real.log (yF / xF) ≤ V →
      2 * R₀ / xB + 1 ≤ (2 * R₀) / m₀ * (2 : ℝ) ^ n + 1 → 2 * R₀ / xF + 1 ≤ (2 * R₀) / m₀ * (2 : ℝ) ^ n + 1 →
      (∀ᵐ ω ∂P, ∀ z, |Z z ω - X z ω| ≤ |B z ω| + |F z ω|) →
      P {ω | ∃ z ∈ cbox (0 : Space d) R₀, C * Real.sqrt ((n : ℝ) + 1) < |Z z ω - X z ω|} ≤
        ENNReal.ofReal δ := by
    intro B F xB yB xF yF hxB hxyB hxF hxyF hB hF hlB hlF hcB hcF hae
    let M : ℝ := Cs * Kd * Real.sqrt ((n : ℝ) + 1) + u₀
    have hthr : ∀ x : ℝ, 0 < x → 2 * R₀ / x + 1 ≤ (2 * R₀) / m₀ * (2 : ℝ) ^ n + 1 →
        SupB.supMean d L V (d * Real.log (2 * R₀ / x + 1)) + u₀ ≤ M := by
      intro x hx hcx
      have hℓ : 0 ≤ (d : ℝ) * Real.log (2 * R₀ / x + 1) :=
        mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by
          have : 0 < 2 * R₀ / x := by positivity
          linarith))
      have h1 := supMean_le_sqrt (d := d) hL.le hV.le hℓ
      have h2 : Real.sqrt (1 + d * Real.log (2 * R₀ / x + 1)) ≤ Kd * Real.sqrt ((n : ℝ) + 1) := by
        refine le_trans (Real.sqrt_le_sqrt ?_) (hKbound n)
        have := Real.log_le_log (by positivity) hcx
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 hCs
      dsimp only [M]
      have : SupB.supMean d L V (d * Real.log (2 * R₀ / x + 1)) ≤ Cs * (Kd * Real.sqrt ((n : ℝ) + 1)) :=
        h1.trans h3
      nlinarith
    obtain ⟨-, -, -, tB⟩ := htail hW hxB hxyB hB hV hlB (0 : Space d) (R := R₀) hR₀.le
    obtain ⟨-, -, -, tF⟩ := htail hW hxF hxyF hF hV hlF (0 : Space d) (R := R₀) hR₀.le
    have hEB := tB (u := u₀) hu₀
    have hEF := tF (u := u₀) hu₀
    let N : Set Ω := {ω | ¬ ∀ z, |Z z ω - X z ω| ≤ |B z ω| + |F z ω|}
    have hN : P N = 0 := ae_iff.mp hae
    let EB : Set Ω := {ω | ∃ z ∈ Osc.box (0 : Space d) R₀,
      SupB.supMean d L V (d * Real.log (2 * R₀ / xB + 1)) + u₀ < |B z ω|}
    let EF : Set Ω := {ω | ∃ z ∈ Osc.box (0 : Space d) R₀,
      SupB.supMean d L V (d * Real.log (2 * R₀ / xF + 1)) + u₀ < |F z ω|}
    have hsub : {ω | ∃ z ∈ cbox (0 : Space d) R₀,
        C * Real.sqrt ((n : ℝ) + 1) < |Z z ω - X z ω|} ⊆ N ∪ EB ∪ EF := by
      intro ω ⟨z, hz, hlt⟩
      by_contra hcon
      simp only [mem_union, not_or] at hcon
      obtain ⟨⟨hNω, hBω⟩, hFω⟩ := hcon
      have hall : ∀ z, |Z z ω - X z ω| ≤ |B z ω| + |F z ω| := by
        by_contra h; exact hNω h
      have hz' : z ∈ Osc.box (0 : Space d) R₀ := hz
      have hb : |B z ω| ≤ M := by
        by_contra h; push Not at h
        exact hBω ⟨z, hz', lt_of_le_of_lt (hthr xB hxB hcB) h⟩
      have hf : |F z ω| ≤ M := by
        by_contra h; push Not at h
        exact hFω ⟨z, hz', lt_of_le_of_lt (hthr xF hxF hcF) h⟩
      have h2M : 2 * M ≤ C * Real.sqrt ((n : ℝ) + 1) := by
        dsimp only [M, C]
        nlinarith [mul_nonneg (mul_nonneg hCs hKd.le) (Real.sqrt_nonneg ((n : ℝ) + 1))]
      linarith [hall z]
    calc P {ω | ∃ z ∈ cbox (0 : Space d) R₀, C * Real.sqrt ((n : ℝ) + 1) < |Z z ω - X z ω|}
        ≤ P (N ∪ EB ∪ EF) := measure_mono hsub
      _ ≤ P N + P EB + P EF := by
        refine (measure_union_le _ _).trans ?_
        gcongr
        exact measure_union_le _ _
      _ ≤ 0 + ENNReal.ofReal (2 * Real.exp (-u₀ ^ 2 / (2 * V))) +
          ENNReal.ofReal (2 * Real.exp (-u₀ ^ 2 / (2 * V))) := by
        rw [hN]; gcongr
      _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
        rw [zero_add]; gcongr
      _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hr1 : 0 < r⁻¹ := inv_pos.mpr hr
  rcases le_total r 1 with hle | hge
  · -- `a ≤ a/r ≤ 1 ≤ 1/r`
    have hm₀1 : m₀ = 1 := min_eq_left (one_le_inv₀ hr |>.mpr hle)
    have har : a ≤ a / r := le_div_self ha.le hr hle
    have hr1' : 1 ≤ 1 / r := by rw [one_div]; exact one_le_inv₀ hr |>.mpr hle
    have har1 : a / r ≤ 1 / r := div_le_div_of_nonneg_right ha1 hr.le
    obtain ⟨F, hF⟩ := exists_isBandVersion K.2 hW ha (a / r)
    obtain ⟨B, hB⟩ := exists_isBandVersion K.2 hW one_pos (1 / r)
    have hG1 := bandVersion_add K.2 hW ha har har1 hF hZ
    have hG2 := bandVersion_add K.2 hW ha ha1 hr1' hX hB
    have hae : ∀ᵐ ω ∂P, ∀ z, |Z z ω - X z ω| ≤ |B z ω| + |F z ω| := by
      filter_upwards [hG1.ae_eq_forall hG2] with ω hω z
      have h := hω z
      have : Z z ω - X z ω = B z ω - F z ω := by linarith
      rw [this]; exact abs_sub _ _
    have hrat : r⁻¹ ≤ r + r⁻¹ + 1 := by linarith
    refine key B F 1 (1 / r) a (a / r) one_pos hr1' ha har hB hF ?_ ?_ ?_ ?_ hae
    · rw [div_one, one_div]
      exact (Real.log_le_log hr1 hrat).trans (by dsimp [V]; linarith)
    · rw [div_div_cancel_left' ha.ne']
      exact (Real.log_le_log hr1 hrat).trans (by dsimp [V]; linarith)
    · rw [hm₀1]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      simp only [div_one]
      nlinarith
    · rw [hm₀1]
      have : 2 * R₀ / a = 2 * R₀ / 1 * (2 : ℝ) ^ n := by
        dsimp only [a]; rw [inv_pow]; field_simp
      rw [this]
  · -- `a/r ≤ a ≤ 1` and `a/r ≤ 1/r ≤ 1`
    have hm₀r : m₀ = r⁻¹ := min_eq_right (inv_le_one_of_one_le₀ hge)
    have har : a / r ≤ a := div_le_self ha.le hge
    have hr1' : 1 / r ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ hge
    have har1 : a / r ≤ 1 / r := div_le_div_of_nonneg_right ha1 hr.le
    have har0 : 0 < a / r := div_pos ha hr
    obtain ⟨F, hF⟩ := exists_isBandVersion K.2 hW har0 a
    obtain ⟨B, hB⟩ := exists_isBandVersion K.2 hW (by positivity : (0 : ℝ) < 1 / r) 1
    have hG1 := bandVersion_add K.2 hW har0 har1 hr1' hZ hB
    have hG2 := bandVersion_add K.2 hW har0 har ha1 hF hX
    have hae : ∀ᵐ ω ∂P, ∀ z, |Z z ω - X z ω| ≤ |B z ω| + |F z ω| := by
      filter_upwards [hG1.ae_eq_forall hG2] with ω hω z
      have h := hω z
      have : Z z ω - X z ω = F z ω - B z ω := by linarith
      rw [this, add_comm]; exact abs_sub _ _
    have hrat : r ≤ r + r⁻¹ + 1 := by linarith
    refine key B F (1 / r) 1 (a / r) a (by positivity) hr1' har0 har hB hF ?_ ?_ ?_ ?_ hae
    · rw [one_div_one_div]
      exact (Real.log_le_log hr hrat).trans (by dsimp [V]; linarith)
    · rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ ha.ne']
      exact (Real.log_le_log hr hrat).trans (by dsimp [V]; linarith)
    · rw [hm₀r, one_div]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have : 0 ≤ 2 * R₀ / r⁻¹ := by positivity
      nlinarith
    · rw [hm₀r]
      have : 2 * R₀ / (a / r) = 2 * R₀ / r⁻¹ * (2 : ℝ) ^ n := by
        dsimp only [a]; rw [inv_pow]; field_simp
      rw [this]

/-- The reference-cube specialization (`R₀ = 2`) of `similar_band_error_R`. -/
theorem similar_band_error {d : ℕ} [NeZero d] (K : NoiseKernel d) {r : ℝ} (hr : 0 < r)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W → ∀ n : ℕ,
      ∀ {X Z : Space d → Ω → ℝ},
      IsBandVersion P W K.1 ((2 : ℝ)⁻¹ ^ n) 1 X →
      IsBandVersion P W K.1 ((2 : ℝ)⁻¹ ^ n / r) (1 / r) Z →
      P {ω | ∃ z ∈ cbox (0 : Space d) 2, C * Real.sqrt ((n : ℝ) + 1) < |Z z ω - X z ω|} ≤
        ENNReal.ofReal δ :=
  similar_band_error_R K hr (by norm_num : (0 : ℝ) < 2) hδ

/-- SV-04.10, quantitative form: for a fixed dilation/translation `z ↦ x₀ + r z`,
the fixed-level log quantile of the crossing of `B̄_{2r}(x₀) \ B_r(x₀)` equals
`log r` plus that of the reference crossing, up to `O(√(n+1))`, uniformly in
`n ≥ 1` and in the realization. -/
theorem annulusQuantile_log_window {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ}
    (hξ : 0 < ξ) {r : ℝ} (hr : 0 < r) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ} {Y : ℕ → Space d → Ω → ℝ},
      IsDyadicRealization K.1 P W Y → ∀ n : ℕ, 1 ≤ n →
      |Real.log (annulusQuantile P ξ Y x₀ r q n) - Real.log r -
        Real.log (crossingQuantile P ξ Y q n)| ≤ C * Real.sqrt ((n : ℝ) + 1) := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨δ, lo, hi, hδ0, hδ1, hlo0, hlo1, hhi0, hhi1, hup, hlow⟩ :=
    e22_probability_margins (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1)
  have hδtop : δ ≠ ∞ := (hδ1.trans ENNReal.one_lt_top).ne
  have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ0.ne' hδtop
  obtain ⟨C₁, hC₁, herr⟩ := similar_band_error K hr hδr
  let Fq := quantileConst lo.toReal + quantileConst hi.toReal + 2 * quantileConst q
  have hFq : 0 ≤ Fq := by
    have := quantileConst_nonneg lo.toReal
    have := quantileConst_nonneg hi.toReal
    have := quantileConst_nonneg q
    dsimp [Fq]; positivity
  refine ⟨ξ * C₁ + ξ * Real.sqrt (Real.log 2) * Fq + 1, by positivity, ?_⟩
  intro x₀ Ω _ P W Y hY n hn
  have hW := hY.whiteNoise
  haveI : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let a : ℝ := (2 : ℝ)⁻¹ ^ n
  have ha : 0 < a := by positivity
  have ha1 : a < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  obtain ⟨Z, hZ⟩ := exists_isBandVersion K.2 hW (div_pos ha hr) (1 / r)
  have hE := herr hW n (hY.band n) hZ
  rw [ENNReal.ofReal_toReal hδtop] at hE
  have hM : 0 ≤ C₁ * Real.sqrt ((n : ℝ) + 1) := by positivity
  have hpos : ∀ φ : Space d → ℝ, Continuous φ → 0 < acrossDist ξ φ (0 : Space d) 2 1 :=
    fun φ hφ => acrossDist_pos (by omega) hφ (by norm_num) (by norm_num)
  have htr := functional_quantile_of_field_error hW K ha ha1 (hY.band n) hZ.continuous
    hZ.measurable (isCompact_cbox (0 : Space d) 2) hξ (fun φ => acrossDist ξ φ 0 2 1)
    (isSupLipschitzOn_log_acrossDist ξ (0 : Space d) (by norm_num : (1 : ℝ) < 2)) hpos hM hE
    (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1) hlo0 hlo1 hhi0 hhi1
    ((add_le_add le_rfl (show δ ≤ δ + δ from le_add_self)).trans hup)
    ((add_le_add le_rfl (show δ ≤ δ + δ from le_add_self)).trans_lt hlow)
  -- similarity covariance of the law
  have hlaw := map_acrossDist_sim_eq (hY.band n) hZ hW hW K.2 x₀ hr ha ξ (0 : Space d) 2 1
  rw [smul_zero, add_zero, mul_one, mul_comm r 2] at hlaw
  have hmZ : Measurable fun ω => acrossDist ξ (fun z => Z z ω) (0 : Space d) 2 1 :=
    measurable_acrossDist hZ.continuous hZ.measurable ξ 0 2 1
  have hq : annulusQuantile P ξ Y x₀ r q n = r * LQGMetric.lowerQuantile
      (P.map fun ω => acrossDist ξ (fun z => Z z ω) (0 : Space d) 2 1) (ENNReal.ofReal q) := by
    unfold annulusQuantile
    rw [hlaw]
    exact lowerQuantile_map_const_mul hmZ hr (ENNReal.ofReal_pos.mpr hq0)
      (ENNReal.ofReal_lt_one.mpr hq1)
  have hqZ : 0 < LQGMetric.lowerQuantile
      (P.map fun ω => acrossDist ξ (fun z => Z z ω) (0 : Space d) 2 1) (ENNReal.ofReal q) :=
    lowerQuantile_map_pos hmZ.aemeasurable (ae_of_all _ fun ω => hpos _ (hZ.continuous ω))
      (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1)
  rw [hq, Real.log_mul hr.ne' hqZ.ne']
  have hcq : crossingQuantile P ξ Y q n = LQGMetric.lowerQuantile
      (P.map fun ω => acrossDist ξ (fun z => Y n z ω) (0 : Space d) 2 1) (ENNReal.ofReal q) := rfl
  rw [hcq]
  have hlog : Real.log (1 / a) = (n : ℝ) * Real.log 2 := by
    dsimp only [a]; rw [one_div, ← inv_pow, inv_inv, Real.log_pow]
  rw [hlog, ENNReal.toReal_ofReal hq0.le] at htr
  have hsq : Real.sqrt ((n : ℝ) * Real.log 2) ≤
      Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) + 1) := by
    rw [← Real.sqrt_mul (Real.log_nonneg (by norm_num))]
    apply Real.sqrt_le_sqrt
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    nlinarith
  have hgoal : |Real.log r + Real.log (LQGMetric.lowerQuantile
      (P.map fun ω => acrossDist ξ (fun z => Z z ω) (0 : Space d) 2 1) (ENNReal.ofReal q)) -
      Real.log r - Real.log (LQGMetric.lowerQuantile
      (P.map fun ω => acrossDist ξ (fun z => Y n z ω) (0 : Space d) 2 1) (ENNReal.ofReal q))| =
      |Real.log (LQGMetric.lowerQuantile
      (P.map fun ω => acrossDist ξ (fun z => Z z ω) (0 : Space d) 2 1) (ENNReal.ofReal q)) -
      Real.log (LQGMetric.lowerQuantile
      (P.map fun ω => acrossDist ξ (fun z => Y n z ω) (0 : Space d) 2 1) (ENNReal.ofReal q))| := by
    congr 1; ring
  rw [hgoal]
  refine htr.trans ?_
  have h1 : ξ * Real.sqrt ((n : ℝ) * Real.log 2) * Fq ≤
      ξ * Real.sqrt (Real.log 2) * Fq * Real.sqrt ((n : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_left hsq (mul_nonneg hξ.le hFq)
    nlinarith
  have hs0 : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
  change ξ * (C₁ * Real.sqrt ((n : ℝ) + 1)) + ξ * Real.sqrt ((n : ℝ) * Real.log 2) * Fq ≤ _
  nlinarith

/-- SV-04.10, consequence: every `(1,2)` cube annulus, at any center and scale,
has the annular exponent of SV-04.9 at every fixed level. -/
theorem annulusQuantile_annularQ_limit {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ}
    (hξ : 0 < ξ) {r : ℝ} (hr : 0 < r) (x₀ : Space d) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) :
    Tendsto (fun n : ℕ => Real.log (annulusQuantile P ξ Y x₀ r q n) / Real.log 2 / n)
      atTop (𝓝 (-(1 - ξ * annularQ K ξ))) := by
  obtain ⟨C, hC, hwin⟩ := annulusQuantile_log_window hd K hξ hr hq0 hq1
  let e₀ := |Real.log (annulusQuantile P ξ Y x₀ r q 0) - Real.log (crossingQuantile P ξ Y q 0)|
  refine normalized_limit_of_sqrt_log_error (a := fun n => Real.log (crossingQuantile P ξ Y q n))
    (C := C + |Real.log r| + e₀) (fun n => ?_) (crossingQuantile_annularQ_limit hd K hξ hq0 hq1 hY)
  have hs1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) + 1 by
      have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have he₀ : 0 ≤ e₀ := abs_nonneg _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_add, Real.sqrt_one, mul_one]
    have := abs_nonneg (Real.log r)
    change e₀ ≤ _
    linarith
  · have h := hwin x₀ hY n hn
    have htri : |Real.log (annulusQuantile P ξ Y x₀ r q n) - Real.log (crossingQuantile P ξ Y q n)| ≤
        |Real.log (annulusQuantile P ξ Y x₀ r q n) - Real.log r -
          Real.log (crossingQuantile P ξ Y q n)| + |Real.log r| := by
      have := abs_add_le (Real.log (annulusQuantile P ξ Y x₀ r q n) - Real.log r -
          Real.log (crossingQuantile P ξ Y q n)) (Real.log r)
      have he : Real.log (annulusQuantile P ξ Y x₀ r q n) - Real.log r -
          Real.log (crossingQuantile P ξ Y q n) + Real.log r =
          Real.log (annulusQuantile P ξ Y x₀ r q n) - Real.log (crossingQuantile P ξ Y q n) := by ring
      rw [he] at this; exact this
    change |Real.log (annulusQuantile P ξ Y x₀ r q n) - Real.log (crossingQuantile P ξ Y q n)| ≤ _
    nlinarith [abs_nonneg (Real.log r)]

end PositiveQMetric

#print axioms PositiveQMetric.similar_band_error
#print axioms PositiveQMetric.annulusQuantile_log_window
#print axioms PositiveQMetric.annulusQuantile_annularQ_limit
