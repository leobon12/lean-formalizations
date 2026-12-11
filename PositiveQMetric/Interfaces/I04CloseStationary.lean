import PositiveQMetric.Interfaces.I04Close

/-!
# IF-04-c: the point-moment input of I04 from the stationary convolution model

PR-SV-04 proves Lemma 4.5, (4.10), in §3's **stationary convolution model**
(`S04/PointMomentsMain.lean`, `point_moment_upper_conv`, in progress), while IF-04 consumes the
**sharp-model** statement `I04SharpPointMomentsInput`. This file closes that gap:

* `I04StationaryPointMomentsInput p`: (4.10) for the stationary convolution field
  `X_n = ρ_{2^{-n}} * H_{fine}` of any fine version on any white-noise space, at integer cutoffs,
  at a single bounded open joined geometry, for every order `0 < q < 2Q/ξ` with the literal
  `Q = Assembly.Q p` (equal to §3's `(1+γ_p)/ξ` by `point_exponent_Q_unconditional`), in PR-SV-04's
  raw form `E D_n^q ≤ C 2^{-q(χ-δ)n}`;
* `i04c_sharp_stationary_error`: `sup_box |H_n − X_n|` has a Gaussian tail above `A √(n+1)`
  (IF-02's `i02_field_error` twice and `i02_correction_tail`, with the identity
  `h*ρ_ε = X_t + g*ρ_ε − pin` of `i02_mollify_spherePinned`);
* `I04SharpPointMomentsInput_of_stationary`: the sharp input from the stationary one
  (Hölder with the exponential error, as in `i04_holds`);
* `i04_holds_of_stationaryMoments`: `PointMomentsStatement p` from the stationary input alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- Producing step **SV-04.15**, Lemma 4.5, (4.10), paper lines 1113–1172, in the **stationary
convolution model** (the model of PR-SV-04's `point_moment_upper_conv`). For every white-noise
space, fine version `F` (so `X_n = stationaryField ρ n (F ·)`), bounded open `U`, joined distinct
`x, y ∈ U`, order `0 < q < 2Q/ξ` and slack `δ > 0`, there is `C > 0` with
`E D_n(x,y;U)^q ≤ C 2^{-q(χ-δ)n}` for all integers `n ≥ 0`, where `χ = 1 − ξQ` and `Q` is the
literal (2.9). (§3's identity (3.2), `point_exponent_Q_unconditional`, gives `Q = (1+γ_p)/ξ`, so
`q(γ_p+δ) = −q(χ−δ)`: this is PR-SV-04's displayed conclusion.) -/
def I04StationaryPointMomentsInput (p : Parameters) : Prop :=
  letI : NeZero p.d := ⟨by have := p.dimension; omega⟩
  ∀ (K : NoiseKernel p.d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (W : WhiteNoiseIndex p.d → Ω → ℝ), IsWhiteNoise P W →
    ∀ F : Ω → Distribution p.d, IsFineVersion P W K ⟨1, zero_lt_one⟩ F →
      ∀ U : Opens (Space p.d), Bornology.IsBounded (U : Set (Space p.d)) →
        ∀ x y : Space p.d, HigherDimLFPP.PcwJoined U x y → x ≠ y →
          ∀ q : ℝ, 0 < q → q < 2 * Q p / p.ξ.1 → ∀ δ : ℝ, 0 < δ →
            ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
              ∫⁻ ω, stationaryDistanceIn p.ξ.1 p.ρ (n : ℝ≥0) (F ω) U x y ^ q ∂P ≤
                ENNReal.ofReal (C * (2 : ℝ) ^ (-q * (χ p - δ) * n))

/-! ## Error moments (as in IF-04's private helpers of `I04Moments.lean`) -/

theorem i04c_sqrt_exponential_bound {a b : ℝ} (hb : 0 < b) (n : ℕ) :
    a * Real.sqrt ((n : ℝ) + 1) ≤ b * n + a ^ 2 / (4 * b) + b := by
  have hs : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 :=
    Real.sq_sqrt (by positivity)
  have h := sq_nonneg (a - 2 * b * Real.sqrt ((n : ℝ) + 1))
  have hs' := congrArg (fun z : ℝ => 4 * b ^ 2 * z) hs
  have hh : (4 * b) * (a * Real.sqrt ((n : ℝ) + 1)) ≤
      (4 * b) * (b * n + b) + a ^ 2 := by nlinarith only [h, hs']
  have hd : a * Real.sqrt ((n : ℝ) + 1) ≤
      ((4 * b) * (b * n + b) + a ^ 2) / (4 * b) :=
    (le_div_iff₀ (show 0 < 4 * b by positivity)).mpr (by nlinarith only [hh])
  convert hd using 1
  field_simp
  ring

theorem i04c_error_exponential_moment {A V u η : ℝ}
    (hA : 0 < A) (hV : 0 < V) (hu : 0 < u) (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (S : Ω → ℝ),
      Measurable S → (∀ ω, 0 ≤ S ω) →
      (∀ s : ℝ, 0 ≤ s → P.real {ω | A * Real.sqrt ((n : ℝ) + 1) + s ≤ S ω} ≤
        2 * Real.exp (-s ^ 2 / (2 * V))) →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (u * S ω)) ∂P) ≤
        ENNReal.ofReal (B * (2 : ℝ) ^ (η * n)) := by
  let b := η * Real.log 2
  have hb : 0 < b := mul_pos hη (Real.log_pos (by norm_num))
  let B := (1 + 2 * u) * Real.exp ((u * A) ^ 2 / (4 * b) + b + V * (u + 1) ^ 2 / 2)
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro Ω _ P _ n S hSm hS0 htail
  obtain ⟨hi, hbound⟩ := exp_moment_of_gaussian_upper_tail hS0 hSm.aemeasurable
    (mul_nonneg hA.le (Real.sqrt_nonneg _)) hV hu htail
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  refine hbound.trans ?_
  have hs := i04c_sqrt_exponential_bound (a := u * A) hb n
  calc
    _ ≤ (1 + 2 * u) * Real.exp
        (b * n + (u * A) ^ 2 / (4 * b) + b + V * (u + 1) ^ 2 / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = B * (2 : ℝ) ^ (η * n) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      dsimp [B, b]
      rw [mul_assoc (1 + 2 * u), ← Real.exp_add]
      congr 2
      ring

theorem i04c_error_moment_root {A V ξ k η : ℝ}
    (hA : 0 < A) (hV : 0 < V) (hξ : 0 < ξ) (hk : 0 < k) (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (S : Ω → ℝ),
      Measurable S → (∀ ω, 0 ≤ S ω) →
      (∀ s : ℝ, 0 ≤ s → P.real {ω | A * Real.sqrt ((n : ℝ) + 1) + s ≤ S ω} ≤
        2 * Real.exp (-s ^ 2 / (2 * V))) →
      (∫⁻ ω, (ENNReal.ofReal (Real.exp (ξ * S ω))) ^ k ∂P) ^ (1 / k) ≤
        ENNReal.ofReal (B * (2 : ℝ) ^ (η * n)) := by
  obtain ⟨B, hB, hbound⟩ :=
    i04c_error_exponential_moment hA hV (mul_pos hξ hk) (mul_pos hη hk)
  refine ⟨B ^ (1 / k), Real.rpow_pos_of_pos hB _, ?_⟩
  intro Ω _ P _ n S hSm hS0 htail
  have hp : ∀ ω, (ENNReal.ofReal (Real.exp (ξ * S ω))) ^ k =
      ENNReal.ofReal (Real.exp (ξ * k * S ω)) := by
    intro ω
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 2
    ring
  simp_rw [hp]
  have hb := ENNReal.rpow_le_rpow (hbound P n S hSm hS0 htail)
    (one_div_nonneg.mpr hk.le)
  refine hb.trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow hB.le (by positivity),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 3
  field_simp

/-! ## The sharp/stationary field error -/

/-- Splitting a large sum of three terms. -/
theorem i04c_split3 {a b c T : ℝ} (h : T / 2 < |a - b + c|) :
    T / 6 < |a| ∨ T / 6 < |b| ∨ T / 6 < |c| := by
  by_contra hc
  rw [not_or, not_or, not_lt, not_lt, not_lt] at hc
  have h1 := abs_add_le (a - b) c
  have h2 := abs_sub a b
  linarith [hc.1, hc.2.1, hc.2.2]

/-- **Sharp versus stationary field, Gaussian tail.** On a box, `sup |H_n − X_n|` is dominated by
a measurable `S_n ≥ 0` with `P(S_n ≥ A √(n+1) + s) ≤ 2 exp(−s²/(2V))`, uniformly in `n`. -/
theorem i04c_sharp_stationary_error {d : ℕ} [NeZero d] (hd : 2 ≤ d) (ρ : Mollifier d)
    (K : NoiseKernel d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {F : Ω → Distribution d} {g : Ω → C(Space d, ℝ)}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F)
    (hg : IsCoarseVersion P W K (fun x ω => g ω x))
    (hp : IsPrePinnedVersion P W K (fineCoarseSum F g))
    (H : ℕ → Space d → Ω → ℝ) (hH : ∀ n : ℕ, IsSharpVersion P W K n (H n))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ A V : ℝ, 0 < A ∧ 0 < V ∧ ∀ n : ℕ,
      ∃ S : Ω → ℝ, Measurable S ∧ (∀ ω, 0 ≤ S ω) ∧
        (∀ ω, ∀ z ∈ HigherDimLFPP.Osc.box (0 : Space d) R,
          |H n z ω - stationaryField ρ (n : ℝ≥0) (F ω) z| ≤ S ω) ∧
        ∀ s : ℝ, 0 ≤ s →
          P.real {ω | A * Real.sqrt ((n : ℝ) + 1) + s ≤ S ω} ≤
            2 * Real.exp (-s ^ 2 / (2 * V)) := by
  have := hW.isProbabilityMeasure
  choose H' hH' using fun t : ℝ≥0 => exists_sharpVersion hW K t
  obtain ⟨B, K₀, l, c, hB, hK₀, hl, hc, herr1, herr2⟩ :=
    i02_field_error hd hW K ρ hF hg hp H' hH' hR
  obtain ⟨rρ, hrρ0, hrρ⟩ := i02_mollifier_support ρ
  obtain ⟨A₀, v, hA₀, hv, hcorr⟩ := i02_correction_tail hd hW hg hp ρ hrρ0.le hrρ R
  obtain ⟨cv, hcv⟩ : ∃ cv : ℝ, cv = (2 * v)⁻¹ := ⟨_, rfl⟩
  have hcv0 : 0 < cv := by rw [hcv]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 5 * Real.sqrt ((l + 3 * K₀) / c) := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : ℝ, D' = 5 * Real.sqrt ((0 + 12) / cv) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hD'0 : 0 ≤ D' := by rw [hD']; positivity
  obtain ⟨cs, hcs⟩ : ∃ cs : ℝ, cs = min (c / 25) (cv / 25) := ⟨_, rfl⟩
  have hcs0 : 0 < cs := by rw [hcs]; exact lt_min (by positivity) (by positivity)
  have hcs1 : cs ≤ c / 25 := hcs ▸ min_le_left _ _
  have hcs2 : cs ≤ cv / 25 := hcs ▸ min_le_right _ _
  refine ⟨6 * (B + D + A₀ + D'), 18 / cs, by positivity, by positivity, fun n => ?_⟩
  let f : Ω → Space d → ℝ := fun ω z => H n z ω - stationaryField ρ (n : ℝ≥0) (F ω) z
  have hfc : ∀ ω, Continuous (f ω) := fun ω =>
    ((hH n).continuous ω).sub (continuous_stationaryField _ _ _)
  have hfm : ∀ z, Measurable fun ω => f ω z := fun z =>
    ((hH n).measurable z).sub
      ((measurable_stationaryField ρ _).comp (hF.measurable.prodMk measurable_const))
  obtain ⟨hSm, hS0, hSdom, hSapprox⟩ := i04c_boxSup f hfc hfm hR
  refine ⟨_, hSm, hS0, hSdom, fun s hs => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have hr1 : 1 ≤ r := by
    rw [hr]; exact Real.one_le_sqrt.mpr (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  rw [← hr]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = s / 6 := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (D * r + u) / 5 := ⟨_, rfl⟩
  obtain ⟨σ', hσ'⟩ : ∃ σ' : ℝ, σ' = (D' * r + u) / 5 := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have hσ'0 : 0 ≤ σ' := by rw [hσ']; positivity
  -- the three bad events
  let Ea : Set Ω := {ω | ∃ z ∈ HigherDimLFPP.Osc.box (0 : Space d) R,
    B * Real.sqrt ((n : ℝ) + 1) + 5 * σ < |H' (n : ℝ≥0) z ω - H' ((n : ℝ≥0) + 1) z ω|}
  let Eb : Set Ω := {ω | ∃ z ∈ HigherDimLFPP.Osc.box (0 : Space d) R,
    B * Real.sqrt ((n : ℝ) + 1) + 5 * σ <
      |mollify ρ (dyadicScale (n : ℝ≥0)) (spherePinnedField F g ω) z - H' ((n : ℝ≥0) + 1) z ω|}
  let Ec : Set Ω := {ω | ∃ (t : ℝ≥0) (z : Space d), z ∈ HigherDimLFPP.Osc.box (0 : Space d) R ∧
    A₀ + 2 * σ' < |(∫ y, mollifierTest ρ (dyadicScale t) z y * g ω y) -
      HigherDimLQGMetric.sphereAvg (fineCoarseSum F g ω) 1 0|}
  have hPa : P Ea ≤ ENNReal.ofReal
      (K₀ * Real.exp (l * ((n : ℝ) + 1)) * Real.exp (-c * σ ^ 2)) :=
    herr2 n (n : ℝ≥0) (by rw [NNReal.coe_natCast]; linarith)
      (by rw [NNReal.coe_natCast]; norm_num) σ hσ0
  have hPb : P Eb ≤ ENNReal.ofReal
      (K₀ * Real.exp (l * ((n : ℝ) + 1)) * Real.exp (-c * σ ^ 2)) :=
    herr1 n (n : ℝ≥0) (by rw [NNReal.coe_natCast]) (by rw [NNReal.coe_natCast]; linarith) σ hσ0
  have hPc : P Ec ≤ ENNReal.ofReal (4 * Real.exp (-σ' ^ 2 / (2 * v))) := hcorr σ' hσ'0
  -- numerics
  have hna : K₀ * Real.exp (l * ((n : ℝ) + 1)) * Real.exp (-c * σ ^ 2) ≤
      Real.exp (-cs * u ^ 2) / 3 := by
    have h := i04c_tail_numeric (K₀ := 3 * K₀) (by positivity) hl hc hD n hu0
    rw [← hr, ← hσ] at h
    have hm : Real.exp (-c * u ^ 2 / 25) ≤ Real.exp (-cs * u ^ 2) := by
      apply Real.exp_le_exp.mpr
      have : cs * u ^ 2 ≤ c / 25 * u ^ 2 := mul_le_mul_of_nonneg_right hcs1 (sq_nonneg u)
      linarith
    have h3 : 3 * (K₀ * Real.exp (l * ((n : ℝ) + 1)) * Real.exp (-c * σ ^ 2)) ≤
        Real.exp (-cs * u ^ 2) := by linarith
    linarith
  have hnc : 4 * Real.exp (-σ' ^ 2 / (2 * v)) ≤ Real.exp (-cs * u ^ 2) / 3 := by
    have h := i04c_tail_numeric (K₀ := 12) (l := 0) (by norm_num) le_rfl hcv0 hD' n hu0
    rw [← hr, ← hσ'] at h
    have he : Real.exp (-σ' ^ 2 / (2 * v)) = Real.exp (-cv * σ' ^ 2) := by
      congr 1; rw [hcv]; field_simp
    have hm : Real.exp (-cv * u ^ 2 / 25) ≤ Real.exp (-cs * u ^ 2) := by
      apply Real.exp_le_exp.mpr
      have : cs * u ^ 2 ≤ cv / 25 * u ^ 2 := mul_le_mul_of_nonneg_right hcs2 (sq_nonneg u)
      linarith
    rw [he]
    have h0 : Real.exp (0 * ((n : ℝ) + 1)) = 1 := by rw [zero_mul, Real.exp_zero]
    rw [h0, mul_one] at h
    linarith
  -- the event lies almost surely in the union
  have hT0 : 0 < 6 * (B + D + A₀ + D') * r + s := by
    have : 0 < 6 * (B + D + A₀ + D') * r := by positivity
    linarith
  have hsub : {ω | 6 * (B + D + A₀ + D') * r + s ≤
      ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |f ω z|} ≤ᵐ[P] (Ea ∪ Eb ∪ Ec : Set Ω) := by
    filter_upwards [sharpVersion_unique K (n : ℝ≥0) (hH n) (hH' (n : ℝ≥0))] with ω hω hmem
    have hlt : (6 * (B + D + A₀ + D') * r + s) / 2 <
        ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |f ω z| :=
      lt_of_lt_of_le (by linarith) hmem
    obtain ⟨z, hz, hzlt⟩ := hSapprox ω _ hlt
    have hfz : f ω z = (H' (n : ℝ≥0) z ω - H' ((n : ℝ≥0) + 1) z ω) -
        (mollify ρ (dyadicScale (n : ℝ≥0)) (spherePinnedField F g ω) z -
          H' ((n : ℝ≥0) + 1) z ω) +
        ((∫ y, mollifierTest ρ (dyadicScale (n : ℝ≥0)) z y * g ω y) -
          HigherDimLQGMetric.sphereAvg (fineCoarseSum F g ω) 1 0) := by
      simp only [f, hω z, i02_mollify_spherePinned ρ F g (n : ℝ≥0) ω z]
      ring
    rw [hfz] at hzlt
    have hab : B * r + 5 * σ ≤ (6 * (B + D + A₀ + D') * r + s) / 6 := by
      rw [hσ, hu]
      have : 0 ≤ (A₀ + D') * r := by positivity
      nlinarith
    have hc' : A₀ + 2 * σ' ≤ (6 * (B + D + A₀ + D') * r + s) / 6 := by
      rw [hσ', hu]
      have h1 : A₀ ≤ A₀ * r := le_mul_of_one_le_right hA₀ hr1
      have h2 : 0 ≤ (B + D) * r := by positivity
      have h3 : 0 ≤ D' * r := by positivity
      nlinarith
    rcases i04c_split3 hzlt with h | h | h
    · left; left
      exact ⟨z, hz, by rw [← hr]; linarith⟩
    · left; right
      exact ⟨z, hz, by rw [← hr]; linarith⟩
    · right
      exact ⟨(n : ℝ≥0), z, hz, by linarith⟩
  have hPev : P {ω | 6 * (B + D + A₀ + D') * r + s ≤
      ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |f ω z|} ≤
      ENNReal.ofReal (Real.exp (-cs * u ^ 2)) := by
    calc _ ≤ P (Ea ∪ Eb ∪ Ec) := measure_mono_ae hsub
      _ ≤ P Ea + P Eb + P Ec := by
        refine (measure_union_le (Ea ∪ Eb) Ec).trans ?_
        exact add_le_add (measure_union_le (μ := P) Ea Eb) le_rfl
      _ ≤ ENNReal.ofReal (Real.exp (-cs * u ^ 2) / 3) +
          ENNReal.ofReal (Real.exp (-cs * u ^ 2) / 3) +
          ENNReal.ofReal (Real.exp (-cs * u ^ 2) / 3) :=
        add_le_add (add_le_add (hPa.trans (ENNReal.ofReal_le_ofReal hna))
          (hPb.trans (ENNReal.ofReal_le_ofReal hna))) (hPc.trans (ENNReal.ofReal_le_ofReal hnc))
      _ = ENNReal.ofReal (Real.exp (-cs * u ^ 2)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have hV : 2 * Real.exp (-s ^ 2 / (2 * (18 / cs))) = 2 * Real.exp (-cs * u ^ 2) := by
    congr 2
    rw [hu]
    field_simp
    ring
  rw [hV, measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hPev.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have := Real.exp_pos (-cs * u ^ 2)
  linarith

/-! ## The sharp input from the stationary one -/

/-- **`I04SharpPointMomentsInput` from the stationary convolution model.** The sharp reference
limsup premise identifies `Qp` with `Q` (`I04UpperPointExponentInput_holds`); on the same space,
F-0's source fields give the stationary field, and `D^H_n ≤ D^X_n e^{ξ S_n}` with the Gaussian
error `S_n` of `i04c_sharp_stationary_error`; Hölder at orders `q < r < 2Q/ξ` finishes. -/
theorem I04SharpPointMomentsInput_of_stationary (p : Parameters)
    (hStat : I04StationaryPointMomentsInput p) : I04SharpPointMomentsInput p := by
  intro K Ω _ P W hW H hH Qp hQp hlim U hUb x y hj hxy q hq hqQ δ hδ
  have := hW.isProbabilityMeasure
  have hd3 := p.dimension
  have : NeZero p.d := ⟨by omega⟩
  have hd2 : 2 ≤ p.d := by omega
  have hξ := p.ξ.2
  -- the premise fixes `Qp = Q p`
  have hQeq : Qp = Q p := by
    have h1 := hlim.2
    have h2 := (I04UpperPointExponentInput_holds p K P W hW H hH).2
    rw [h1] at h2
    have h3 : p.ξ.1 * Qp = p.ξ.1 * Q p := by linarith
    exact mul_left_cancel₀ hξ.ne' h3
  subst hQeq
  obtain ⟨F, g, hF, -, hg, hp, -⟩ := exists_source_field hd2 hW K
  obtain ⟨R, hR, hUR⟩ := i04c_subset_box hUb
  obtain ⟨A, V, hA, hV, herr⟩ := i04c_sharp_stationary_error hd2 p.ρ K hW hF hg hp H hH hR
  obtain ⟨r, hqr, hrQ⟩ := exists_between hqQ
  have hr : 0 < r := hq.trans hqr
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = q * r / (r - q) := ⟨_, rfl⟩
  have hk : 0 < k := by rw [hkdef]; exact div_pos (mul_pos hq hr) (sub_pos.mpr hqr)
  have hrecip : 1 / q = 1 / r + 1 / k := by
    rw [hkdef]
    have h1 : r - q ≠ 0 := (sub_pos.mpr hqr).ne'
    field_simp
    ring
  obtain ⟨C, hC, hCn⟩ := hStat K P W hW F hF U hUb x y hj hxy r hr hrQ (δ / 2) (by positivity)
  obtain ⟨B, hB, hBn⟩ := i04c_error_moment_root hA hV hξ hk (show 0 < δ / 2 by positivity)
  refine ⟨C ^ (1 / r) * B, by positivity, fun n => ?_⟩
  obtain ⟨S, hSm, hS0, hSdom, hStail⟩ := herr n
  let DX : Ω → ℝ≥0∞ := fun ω => stationaryDistanceIn p.ξ.1 p.ρ (n : ℝ≥0) (F ω) U x y
  let E : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (p.ξ.1 * S ω))
  have hXc : ∀ ω, Continuous (stationaryField p.ρ (n : ℝ≥0) (F ω)) := fun ω =>
    continuous_stationaryField _ _ _
  have hDXm : Measurable DX := by
    have heq : DX = fun ω => ENNReal.ofReal (HigherDimLFPP.lfppDistOn p.ξ.1
        (fun z => stationaryField p.ρ (n : ℝ≥0) (F ω) z) U x y) := by
      funext ω
      exact weightedDistanceIn_eq_ofReal p.ξ.1 (hXc ω) hj
    rw [heq]
    exact (HigherDimLFPP.measurable_lfppDistOn
      (H := fun z ω => stationaryField p.ρ (n : ℝ≥0) (F ω) z) hXc
      (fun z => (measurable_stationaryField p.ρ _).comp (hF.measurable.prodMk measurable_const))
      U.isOpen p.ξ.1 x y).ennreal_ofReal
  have hEm : Measurable E := (hSm.const_mul p.ξ.1).exp.ennreal_ofReal
  have hcmp : ∀ ω, weightedDistanceIn p.ξ.1 (fun z => H n z ω) U x y ≤ DX ω * E ω := by
    intro ω
    have hM : ∀ z ∈ (U : Set (Space p.d)),
        |H n z ω - stationaryField p.ρ (n : ℝ≥0) (F ω) z| ≤ S ω :=
      fun z hz => hSdom ω z (hUR hz)
    have hc := HigherDimLFPP.lfppDistOn_le_exp_mul (ζ := p.ξ.1) (x := x) (y := y)
      ((hH n).continuous ω) (hXc ω) hM
    rw [abs_of_pos hξ] at hc
    dsimp only [DX, E, stationaryDistanceIn]
    rw [weightedDistanceIn_eq_ofReal p.ξ.1 ((hH n).continuous ω) hj,
      weightedDistanceIn_eq_ofReal p.ξ.1 (hXc ω) hj,
      ← ENNReal.ofReal_mul (HigherDimLFPP.lfppDistOn_nonneg _ _ _ _ _)]
    refine ENNReal.ofReal_le_ofReal (hc.trans_eq (mul_comm _ _))
  have hholder := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hq hqr hrecip P
    hDXm.aemeasurable hEm.aemeasurable
  have hroot : (∫⁻ ω, DX ω ^ r ∂P) ^ (1 / r) ≤
      ENNReal.ofReal (C ^ (1 / r) * (2 : ℝ) ^ (-(χ p - δ / 2) * n)) := by
    have h := ENNReal.rpow_le_rpow (hCn n) (one_div_nonneg.mpr hr.le)
    refine h.trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow hC.le (by positivity),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 3
    field_simp
  calc (∫⁻ ω, (weightedDistanceIn p.ξ.1 (fun z => H n z ω) U x y) ^ q ∂P) ^ (1 / q)
      ≤ (∫⁻ ω, (DX ω * E ω) ^ q ∂P) ^ (1 / q) := by
        apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hq.le)
        exact lintegral_mono fun ω => ENNReal.rpow_le_rpow (hcmp ω) hq.le
    _ ≤ (∫⁻ ω, DX ω ^ r ∂P) ^ (1 / r) * (∫⁻ ω, E ω ^ k ∂P) ^ (1 / k) := hholder
    _ ≤ ENNReal.ofReal (C ^ (1 / r) * (2 : ℝ) ^ (-(χ p - δ / 2) * n)) *
        ENNReal.ofReal (B * (2 : ℝ) ^ ((δ / 2) * n)) :=
      mul_le_mul' hroot (hBn P n S hSm hS0 hStail)
    _ = ENNReal.ofReal (C ^ (1 / r) * B * (2 : ℝ) ^ (-(1 - p.ξ.1 * Q p - δ) * n)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_mul_mul_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2
      simp only [χ]
      ring

/-- **Interface I04 from the stationary-model point moments alone** (with the exponent and
regularization inputs discharged). -/
theorem i04_holds_of_stationaryMoments (p : Parameters) (hQ : 0 < Q p)
    (hStat : I04StationaryPointMomentsInput p) : PointMomentsStatement p :=
  i04_holds_of_sharpMoments p hQ (I04SharpPointMomentsInput_of_stationary p hStat)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i04c_sharp_stationary_error
#print axioms PositiveQMetric.Interfaces.I04SharpPointMomentsInput_of_stationary
#print axioms PositiveQMetric.Interfaces.i04_holds_of_stationaryMoments
