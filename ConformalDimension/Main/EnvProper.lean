import ConformalDimension.Main.Prop51Input
import HigherDimLQGMetric.Proper.Proper
import HigherDimLQGMetric.Sec10.Lemma101

/-!
# Properness of the environment metric (packet PB-PROP; the first clause of `Prop51Input`)

For `d ≥ 2`, `0 < γ < √(2d)`, `ξ > 0`, `a = d/γ − γ/2 = Q − γ > 0` (`Q = d/γ + γ/2`) and a strong metric `D` at
`(ξ, Q)`: for every continuous `f` with `|f| ≤ 1`, `P₀`-a.s. the environment metric `envMetric D γ a ξ e f` is proper
(`envMetric_proper`, exactly the first clause of `Prop51Input`).

Route (template: HigherDimLQGMetric `Proper/Proper.lean`, `lemma27_proper`, with the drift `Q` replaced by `a`).
* `properSpace_envMetric` (PC7) reduces to the cut-off metric at `n = 0`, `D(h(e) + g)` with
  `g = −γ log max(|·|, 1) − a c_K − ξ⁻¹ log J₀(e) + f ≥ C_e − γ log max(|·|, 1)`.
* **One scale** (`env_exists_high_sphere`, copy of HDM `proper_exists_high_sphere` with a modified drift): the
  normalized distance from `0` to the unit sphere is bounded below with high probability (`proper_exists_sphere_lower`),
  and the sphere average increment `h_R − h_{e^n R}` is below `(Q − γ) n / 2` with high probability
  (`proper_exists_large_step` at drift `Q − γ`); hence `D_h(0, ∂B(0, e^n R)) > B e^{ξγn} 𝔰_R(0)` with high probability.
* **Borel–Cantelli** (`ae_sphere_growth`): a.s., for every `M` there is `n` with `D_h(0, v) > M e^{ξγn}` on
  `∂B(0, e^n)`.
* **Exit bound** (`le_weylScale_of_sphere`, from HDM `le_weylCost_of_exit`): a path from `0` to the outside of
  `B(0, R)` pays at least `e^c · D_h(0, ∂B(0, R))` when `ξ g ≥ c` on `B(0, R)`; with `c = ξC − ξγn` on `B(0, e^n)`,
  `D_{h+g}(0, z) ≥ e^{ξC} M` for `|z| ≥ e^n`, so `D_{h+g}` is coercive, hence proper
  (`properSpace_of_weylScale_growth`, `Hull.properSpace_of_coercive`).
* Weyl scaling (III) holds a.s. simultaneously for all continuous `g`, and only the length property (I) of `D_h`
  itself is used (coercivity needs no length property of `D_{h+g}`), so the random (`e`-dependent) weight is
  allowed (`ae_properSpace_addFun_of_logWeight`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open LQGMetric.MetricGeometry

variable {d : ℕ}

/-! ### Deterministic part -/

/-- **Exit bound for a Weyl scaling at the origin.** If `D` is a length metric whose distance from `0` to every point of
the sphere `∂B(0, R)` exceeds `m`, and `c ≤ ξ g` on the open ball `B(0, R)`, then `(e^{ξ g}·D)(0, w) ≥ e^c m` for
every `w` with `‖w‖ ≥ R`. -/
theorem le_weylScale_of_sphere {D : ContMetric d} (hL : D.IsLength) {ξ c m R : ℝ} {g : C(Rd d, ℝ)}
    (hR : 0 < R) (hm : ∀ v : Rd d, ‖v‖ = R → m < D.1 (0, v))
    (hg : ∀ x : Rd d, ‖x‖ < R → c ≤ ξ * g x) {w : Rd d} (hw : R ≤ ‖w‖) :
    ENNReal.ofReal (Real.exp c) * ENNReal.ofReal m ≤ weylScale ξ g D 0 w := by
  refine le_weylScale fun L P hL0 hc hu h0 h1 => ?_
  have hV : IsOpen (Metric.ball (0 : Rd d) R) := Metric.isOpen_ball
  have ha : ∀ x ∈ Metric.ball (0 : Rd d) R, c ≤ ξ * g x := fun x hx => hg x (mem_ball_zero_iff.1 hx)
  have hexit : ∃ t ∈ Icc 0 L, P t ∉ Metric.ball (0 : Rd d) R :=
    ⟨L, ⟨hL0, le_rfl⟩, by rw [h1, mem_ball_zero_iff, not_lt]; exact hw⟩
  refine le_trans ?_ (le_weylCost_of_exit hL0 hc hu hV ha hexit)
  gcongr
  rw [h0]
  refine Metric.le_infEDist.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := hy
  have hxR : R ≤ ‖x‖ := by
    have hx' : x ∉ Metric.ball (0 : Rd d) R := hx
    rwa [mem_ball_zero_iff, not_lt] at hx'
  rw [D.edist_pt]
  refine ENNReal.ofReal_le_ofReal (le_of_not_gt fun hlt => ?_)
  exact absurd (proper_norm_lt_of_dist_lt_sphere D hL hR hm hlt) (not_lt.2 hxR)

/-- **Properness of a Weyl scaling from sphere growth.** Let `D₀` be a length metric and `D'` the Weyl scaling
`e^{ξ g}·D₀`. If `ξ g ≥ C − ξγn` on `B(0, e^n)` for every `n`, and for every `M` some sphere `∂B(0, e^n)` is at
`D₀`-distance more than `M e^{ξγn}` from `0`, then `D'` is proper. -/
theorem properSpace_of_weylScale_growth {D₀ D' : ContMetric d} (hL : D₀.IsLength) {ξ γ C : ℝ}
    {g : C(Rd d, ℝ)} (hW : ∀ z w : Rd d, weylScale ξ g D₀ z w = ENNReal.ofReal (D'.1 (z, w)))
    (hg : ∀ n : ℕ, ∀ x : Rd d, ‖x‖ < Real.exp n → C - ξ * γ * n ≤ ξ * g x)
    (hgrow : ∀ M : ℝ, ∃ n : ℕ, ∀ v : Rd d, ‖v‖ = Real.exp n → M * Real.exp (ξ * γ * n) < D₀.1 (0, v)) :
    ProperSpace D'.Space := by
  refine Hull.properSpace_of_coercive D' fun K => ?_
  obtain ⟨n, hn⟩ := hgrow ((|K| + 1) * Real.exp (-C))
  refine ⟨Real.exp n, fun z hz => ?_⟩
  have hle := le_weylScale_of_sphere hL (Real.exp_pos _) hn (hg n) hz
  rw [hW, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hle
  have h1 : Real.exp (C - ξ * γ * n) * Real.exp (-C) * Real.exp (ξ * γ * n) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show C - ξ * γ * n + -C + ξ * γ * n = 0 by ring, Real.exp_zero]
  have hval : Real.exp (C - ξ * γ * n) * ((|K| + 1) * Real.exp (-C) * Real.exp (ξ * γ * n)) = |K| + 1 := by
    linear_combination (|K| + 1) * h1
  rw [hval] at hle
  have hD' := (ENNReal.ofReal_le_ofReal_iff (D'.nonneg 0 z)).1 hle
  linarith [le_abs_self K]

/-! ### Probabilistic part -/

/-- **One scale** (template: HDM `proper_exists_high_sphere`, with the drift `Q` of the field increment replaced by
`Q − γ > 0`): for every `B` and `δ > 0` there is `n` such that, uniformly in `R > 0`, with probability `> 1 − δ` every
point of `∂B(0, e^n R)` is at `D_h`-distance more than `B e^{ξγn} 𝔰_R(0)` from `0`. -/
theorem env_exists_high_sphere (hd : 2 ≤ d) {ξ Q γ : ℝ} (hξ : 0 < ξ) (hγQ : γ < Q)
    {D : DistRd d → ContMetric d} (hD : IsSharpWeakExpMetric d ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) (B δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ R : ℝ, 0 < R →
      P {ω | ¬ ∀ v : Rd d, ‖v‖ = Real.exp n * R →
        B * Real.exp (ξ * γ * n) * sNorm ξ Q (h ω) R 0 < (D (h ω)).1 (0, v)} < ENNReal.ofReal δ := by
  have ha : 0 < Q - γ := sub_pos.2 hγQ
  have hhalf : 0 < δ / 2 := by linarith
  obtain ⟨al, hal, hlow⟩ := proper_exists_sphere_lower P h hD hh (ENNReal.ofReal_pos.mpr hhalf)
  obtain ⟨n, -, -, hB, hfield⟩ := proper_exists_large_step P h hd hh hξ ha hal hhalf 0 (B := B)
  refine ⟨n, fun R hR => ?_⟩
  let E₁ : Set Ω := {ω | ∃ u ∈ Metric.sphere (0 : Rd d) 1,
    normalizedAtScale ξ D (fun s => s ^ (ξ * Q)) (h ω) (Real.exp n * R) (0, u) ≤ al}
  let E₂ : Set Ω := {ω | (Q - γ) / 2 * n ≤ sphereAvg (h ω) R 0 - sphereAvg (h ω) (Real.exp n * R) 0}
  have hRbig : 0 < Real.exp (n : ℝ) * R := mul_pos (Real.exp_pos _) hR
  have hsubset : {ω | ¬ ∀ v : Rd d, ‖v‖ = Real.exp n * R →
      B * Real.exp (ξ * γ * n) * sNorm ξ Q (h ω) R 0 < (D (h ω)).1 (0, v)} ⊆ E₁ ∪ E₂ := by
    intro ω hω
    by_contra hnot
    have hnot₁ : ω ∉ E₁ := fun he => hnot (Or.inl he)
    have hnot₂ : ω ∉ E₂ := fun he => hnot (Or.inr he)
    have hω' : ¬ ∀ v : Rd d, ‖v‖ = Real.exp n * R →
        B * Real.exp (ξ * γ * n) * sNorm ξ Q (h ω) R 0 < (D (h ω)).1 (0, v) := hω
    push Not at hω'
    obtain ⟨v, hv, hvD⟩ := hω'
    obtain ⟨u, hu, huv⟩ := proper_exists_unit_sphere hRbig hv
    have hu' : u ∈ Metric.sphere (0 : Rd d) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact hu
    have hmetric : al < normalizedAtScale ξ D (fun s => s ^ (ξ * Q)) (h ω) (Real.exp n * R) (0, u) :=
      lt_of_not_ge fun hle => hnot₁ ⟨u, hu', hle⟩
    have hfield' : sphereAvg (h ω) R 0 - sphereAvg (h ω) (Real.exp n * R) 0 < (Q - γ) / 2 * n :=
      lt_of_not_ge hnot₂
    have heq := proper_normalized_mul ξ Q D (h ω) hRbig 0 u
    rw [smul_zero, huv] at heq
    have hs := proper_sNorm_exp_mul ξ Q (h ω) hR n
    have hpR := proper_sNorm_pos ξ Q (h ω) hR
    have hpBig := proper_sNorm_pos ξ Q (h ω) hRbig
    have hexp : ξ * γ * n + ξ * (Q - γ) / 2 * n <
        ξ * Q * n + ξ * (sphereAvg (h ω) (Real.exp n * R) 0 - sphereAvg (h ω) R 0) := by
      have := mul_lt_mul_of_pos_left hfield' hξ
      nlinarith
    have hcontra : B * Real.exp (ξ * γ * n) * sNorm ξ Q (h ω) R 0 < (D (h ω)).1 (0, v) := by
      calc B * Real.exp (ξ * γ * n) * sNorm ξ Q (h ω) R 0
          < (al * Real.exp (ξ * (Q - γ) / 2 * n)) * (Real.exp (ξ * γ * n) * sNorm ξ Q (h ω) R 0) := by
            rw [mul_assoc]
            exact mul_lt_mul_of_pos_right hB (mul_pos (Real.exp_pos _) hpR)
        _ = al * (sNorm ξ Q (h ω) R 0 * Real.exp (ξ * γ * n + ξ * (Q - γ) / 2 * n)) := by
            rw [Real.exp_add]; ring
        _ < al * (sNorm ξ Q (h ω) R 0 * Real.exp (ξ * Q * n + ξ *
              (sphereAvg (h ω) (Real.exp n * R) 0 - sphereAvg (h ω) R 0))) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 hexp) hpR) hal
        _ = sNorm ξ Q (h ω) (Real.exp n * R) 0 * al := by rw [hs]; ring
        _ < sNorm ξ Q (h ω) (Real.exp n * R) 0 *
              normalizedAtScale ξ D (fun s => s ^ (ξ * Q)) (h ω) (Real.exp n * R) (0, u) :=
            mul_lt_mul_of_pos_left hmetric hpBig
        _ = (D (h ω)).1 (0, v) := heq
    exact (not_lt_of_ge hvD) hcontra
  have hE₁ : P E₁ < ENNReal.ofReal (δ / 2) := hlow _ hRbig
  have hE₂ : P E₂ < ENNReal.ofReal (δ / 2) := hfield R hR
  calc P {ω | ¬ ∀ v : Rd d, ‖v‖ = Real.exp n * R →
        B * Real.exp (ξ * γ * n) * sNorm ξ Q (h ω) R 0 < (D (h ω)).1 (0, v)}
      ≤ P (E₁ ∪ E₂) := measure_mono hsubset
    _ ≤ P E₁ + P E₂ := measure_union_le _ _
    _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := ENNReal.add_lt_add hE₁ hE₂
    _ = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add hhalf.le hhalf.le]
      congr 1
      ring

/-- **Sphere growth beating `e^{ξγn}`** (Borel–Cantelli over `env_exists_high_sphere` with `B = k + 1`,
`δ = 2^{-k}`, `R = 1`; template: HDM `lemma27_proper`): a.s., for every `M` there is `n` such that every point of
`∂B(0, e^n)` is at `D_h`-distance more than `M e^{ξγn}` from `0`. -/
theorem ae_sphere_growth (hd : 2 ≤ d) {ξ Q γ : ℝ} (hξ : 0 < ξ) (hγQ : γ < Q)
    {D : DistRd d → ContMetric d} (hD : IsSharpWeakExpMetric d ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ∀ M : ℝ, ∃ n : ℕ, ∀ v : Rd d, ‖v‖ = Real.exp n →
      M * Real.exp (ξ * γ * n) < (D (h ω)).1 (0, v) := by
  let δ : ℕ → ℝ := fun k => ((1 : ℝ) / 2) ^ k
  have hδ : ∀ k, 0 < δ k := fun k => by dsimp [δ]; positivity
  have hchoice := fun k : ℕ =>
    env_exists_high_sphere hd hξ hγQ hD P h hh ((k : ℝ) + 1) (δ k) (hδ k)
  let n : ℕ → ℕ := fun k => (hchoice k).choose
  let Bad : ℕ → Set Ω := fun k =>
    {ω | ¬ ∀ v : Rd d, ‖v‖ = Real.exp (n k) * 1 →
      ((k : ℝ) + 1) * Real.exp (ξ * γ * n k) * sNorm ξ Q (h ω) 1 0 < (D (h ω)).1 (0, v)}
  have hbad : ∀ k, P (Bad k) ≤ (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    have hbound := (hchoice k).choose_spec 1 one_pos
    have hreal : ENNReal.ofReal (δ k) = (1 / 2 : ℝ≥0∞) ^ k := by
      change ENNReal.ofReal (((1 : ℝ) / 2) ^ k) = (1 / 2 : ℝ≥0∞) ^ k
      rw [ENNReal.ofReal_pow (by norm_num : 0 ≤ (1 : ℝ) / 2)]
      congr 1
      norm_num [ENNReal.ofReal_div_of_pos]
    exact hbound.le.trans_eq hreal
  have hsum : (∑' k, P (Bad k)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbad)
    rw [ENNReal.tsum_geometric]
    norm_num
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  intro M
  have hc : 0 < sNorm ξ Q (h ω) 1 0 := proper_sNorm_pos ξ Q (h ω) one_pos
  have hshift : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hdiverge : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * sNorm ξ Q (h ω) 1 0) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hc hshift
  obtain ⟨k, hkbad, hklarge⟩ := (hω.and (hdiverge.eventually_gt_atTop M)).exists
  refine ⟨n k, fun v hv => ?_⟩
  have hgood : ((k : ℝ) + 1) * Real.exp (ξ * γ * n k) * sNorm ξ Q (h ω) 1 0 < (D (h ω)).1 (0, v) := by
    have hk : ¬ ¬ ∀ v : Rd d, ‖v‖ = Real.exp (n k) * 1 →
        ((k : ℝ) + 1) * Real.exp (ξ * γ * n k) * sNorm ξ Q (h ω) 1 0 < (D (h ω)).1 (0, v) := hkbad
    exact (not_not.1 hk) v (by rw [mul_one]; exact hv)
  calc M * Real.exp (ξ * γ * n k)
      < ((k : ℝ) + 1) * sNorm ξ Q (h ω) 1 0 * Real.exp (ξ * γ * n k) :=
        mul_lt_mul_of_pos_right hklarge (Real.exp_pos _)
    _ = ((k : ℝ) + 1) * Real.exp (ξ * γ * n k) * sNorm ξ Q (h ω) 1 0 := by ring
    _ < (D (h ω)).1 (0, v) := hgood

/-- **Properness for logarithmically decaying weights**: for `d ≥ 2`, `ξ > 0`, `0 ≤ γ < Q` and a strong metric `D`
at `(ξ, Q)`, for every whole-space LGF `h`, almost surely, simultaneously for every continuous `g` with
`g ≥ C − γ log max(|·|, 1)` for some constant `C`, the metric `D(h + g)` is proper. -/
theorem ae_properSpace_addFun_of_logWeight (hd : 2 ≤ d) {ξ Q γ : ℝ} (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hγQ : γ < Q)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ∀ g : C(Rd d, ℝ), (∃ C : ℝ, ∀ x : Rd d, C - γ * Real.log (max ‖x‖ 1) ≤ g x) →
      ProperSpace (D (addFun (h ω) g)).Space := by
  filter_upwards [ae_sphere_growth hd hξ hγQ (lemma101 hd hξ hD) P h hh,
    hD.length P h hh.isLGFPlusCont, hD.weyl P h hh.isLGFPlusCont] with ω hgrow hL hW g hg
  obtain ⟨C, hC⟩ := hg
  refine properSpace_of_weylScale_growth (C := ξ * C) (γ := γ) hL (hW g) (fun n x hx => ?_) hgrow
  have hmax : max ‖x‖ 1 ≤ Real.exp n := max_le hx.le (Real.one_le_exp (Nat.cast_nonneg n))
  have hlog : Real.log (max ‖x‖ 1) ≤ n := by
    calc Real.log (max ‖x‖ 1) ≤ Real.log (Real.exp n) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _)) hmax
      _ = n := Real.log_exp _
  have h1 : C - γ * n ≤ g x := le_trans (by nlinarith) (hC x)
  nlinarith

/-! ### The environment metric -/

/-- **Properness of the environment metric** (packet PB-PROP; the first clause of `Prop51Input`): for `d ≥ 2`,
`0 < γ < √(2d)`, `ξ > 0` and a strong metric `D` at `(ξ, d/γ + γ/2)`, for every continuous `f` with `|f| ≤ 1`,
`P₀`-almost surely `envMetric D γ a ξ e f` (`a = d/γ − γ/2`) is proper. -/
theorem envMetric_proper [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ < Real.sqrt (2 * d))
    (hξ : 0 < ξ) {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D) :
    ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
      ∀ᵐ e ∂(Radial.envLaw₀ d ((d : ℝ) / γ - γ / 2) (Field.residualLaw d)),
        ProperSpace (envMetric D γ ((d : ℝ) / γ - γ / 2) ξ e f).Space := by
  intro f hf
  set a : ℝ := (d : ℝ) / γ - γ / 2 with ha_def
  have hγ2 : γ ^ 2 < 2 * d := by
    have h2d : (0 : ℝ) ≤ 2 * d := by positivity
    have := (Real.lt_sqrt hγ.le).1 hγd
    linarith
  have hγQ : γ < (d : ℝ) / γ + γ / 2 := by
    have hdγ : γ / 2 < (d : ℝ) / γ := by
      rw [lt_div_iff₀ hγ]
      nlinarith
    linarith
  filter_upwards [ae_properSpace_addFun_of_logWeight hd hξ hγ.le hγQ hD _ (Field.envField a)
    (Field.isWholeSpaceLGF_envField a)] with e he
  have hP : ProperSpace (envCutMetric D γ a ξ 0 e f).Space := by
    refine he (envCutW γ a ξ 0 e + f) ⟨-(a * Field.cK d) - ξ⁻¹ * Real.log (Radial.jInt ξ e 0) - 1, fun x => ?_⟩
    have hfx : -1 ≤ f x := (abs_le.1 (hf x)).1
    rw [ContinuousMap.add_apply, envCutW_apply]
    norm_num
    linarith
  exact properSpace_envMetric

end ConformalDimension
