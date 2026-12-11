import PositiveQMetric.S15.BridgedCentreCore
import PositiveQMetric.S18.CappedDensity

/-!
# PR-SV-15 round 4: the initial envelope from Lemma 2.1

`CentreCoreDataInput` still asks for an initial envelope: a measurable `A_0 ≥ 0` with
`L s_R(0) ≤ c_0 e^{ξ h_{ρ_0}(x)} A_0` and `E (1 + A_0)^3 ≤ C`, uniformly. For the paper's raw units
`s_r(z) = c_r e^{ξ h_r(z)}` this file constructs it from a deterministic profile ratio
`c_R ≤ K_r c_0` (with `K_r` depending on the margin `ρm` only):
`A_0 = max(L, 0) K_r e^{ξ (h_R(0) - h_{ρ_0}(x))}`, whose cubic moment is bounded by Lemma 2.1
(F-0: the difference is centred Gaussian with variance `≤ |log(R/ρ_0)| + K`, and
`R/ρ_0 ∈ (2(√d+1)/ρm, 128(√d+1)/ρm)` by the margins; `|x| ≤ 4√d R` on the capped constraint).

* `CentreFieldDataInput ξ0 cp`: `CentreCoreDataInput` with the initial envelope replaced by the
  profile ratio `cp R ≤ K_r c_0`.
* **`centreCoreData_of_centreField`** (any `d ≥ 2`, `cp ≥ 0`).
* **`i11_cappedSpanEnvelope_of_centreFieldData`** (`d ≤ 3`, `0 ≤ Q`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

variable {d : ℕ}

open Classical in
/-- **SV-15.15's centre-core data with the initial envelope replaced by a profile ratio**: as
`CentreCoreDataInput`, except that instead of `A_0` the normalizer `c_0` dominates the profile at the
outer scale, `cp R ≤ K_r c_0`, with `K_r` depending only on the margin `ρm`. -/
def CentreFieldDataInput (ξ0 : ℝ) (cp : ℝ → ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → HigherDimLQGMetric.DistRd d) (A : Ω → ExtMetric (Space d)) {S : Type*}
    [MeasurableSpace S] (ev : S → Space d → Space d → ℝ≥0∞) : Prop :=
  ∃ Kc K64 : ℝ, 0 < Kc ∧ 0 < K64 ∧
  ∀ ℓ : ℕ, 0 < ℓ → ∀ a : ℝ, 0 < a →
  ∃ ε : ℝ, 0 ≤ ε ∧ ε / (1 + ε) ≤ Real.exp (-a) ∧
  ∃ M₁ Mt : ℝ≥0∞, M₁ < ∞ ∧ Mt < ∞ ∧
  ∀ ρm : ℝ, 0 < ρm → ∃ Kr : ℝ, 0 < Kr ∧
  ∀ Rr : ℝ, 0 < Rr → ∀ (x : Space d) (ρ : ℕ → ℝ) (jtop : ℤ),
    (∀ k : ℕ, ρ k = 4 * (64 : ℝ) ^ (jtop - (k : ℤ))) →
    Real.sqrt d * ρ 0 + ρ 0 ≤ ρm * Rr / 2 → ρm * Rr / 128 < Real.sqrt d * ρ 0 + ρ 0 →
    (∀ y ∉ cappedConstraint (0 : Space d) Rr, ρm * Rr / 2 ≤ dist x y) →
    ∃ (c : ℕ → ℝ) (U W : ℕ → Set (Space d)) (F : ℕ → Ω → S) (Yret : ℕ → Ω → ℝ≥0∞),
      (∀ k, U k ⊆ cappedConstraint (0 : Space d) Rr) ∧
      (∀ k, annulusBox x (ρ (k + 1)) (ρ k) ⊆ U k) ∧
      (∀ k, W k ⊆ HigherDimLQGMetric.ann x ((1 / 128 : ℝ) * ρ k)
        ((2 * (Real.sqrt d + 1)) * ρ k)) ∧
      (∀ k, Measurable[restrictionSigma h (W k)] (F k)) ∧
      (∀ k, ∀ᵐ ω ∂P, ∀ y ∈ annulusBox x (ρ (k + 1)) (ρ k),
        ∀ z ∈ annulusBox x (ρ (k + 1)) (ρ k),
          ev (F k ω) y z = ENNReal.ofReal (Real.exp
            (-ξ0 * HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1)) x)) *
            localRho (A ω) (U k) y z) ∧
      (∀ k, 0 < c k) ∧ (∀ k, AEMeasurable (Yret k) P) ∧
      (∀ k, ∀ᵐ ω ∂P, localCoreExcess (localRho (A ω) (U k))
        (annulusBox x (ρ (k + 1)) (ρ k))
        (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) (HigherDimLFPP.DGZ.obox x (ρ k)) ε
        (c k * Real.exp (ξ0 * HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1)) x)) ≤ Yret k ω) ∧
      (∀ k, ∫⁻ ω, Yret k ω ^ (1 : ℝ) ∂P ≤ M₁) ∧
      (∀ k, ∫⁻ ω, Yret k ω ^ ((2 : ℝ) * (ℓ : ℝ) * 3 + 1) ∂P ≤ Mt) ∧
      cp Rr ≤ Kr * c 0 ∧
      (∀ k, c k ≤ K64 * c (k + 1)) ∧ (∀ k, c k ≤ Kc * cp (ρ (k + 1) / 4))

/-- Exponential moments of `|h_r(z) - h_R(w)|` from Lemma 2.1, in either order of the radii. -/
theorem lintegral_exp_abs_sphereAvg_sub_le (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HigherDimLQGMetric.DistRd d}
    (hh : HigherDimLQGMetric.IsWholeSpaceLGF h P) {r R V t : ℝ} (hr : 0 < r) (hR : 0 < R)
    (ht : 0 ≤ t) (z w : Space d)
    (hV : Var[fun ω => HigherDimLQGMetric.sphereAvg (h ω) r z -
      HigherDimLQGMetric.sphereAvg (h ω) R w; P] ≤ V) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * |HigherDimLQGMetric.sphereAvg (h ω) r z -
      HigherDimLQGMetric.sphereAvg (h ω) R w|)) ∂P ≤
      2 * ENNReal.ofReal (Real.exp (V * t ^ 2 / 2)) := by
  have hX := PositiveQMetric.hasGaussianLaw_sphereAvg_sub hd hh hr hR z w
  refine (lintegral_exp_mul_abs_of_gaussian hX.1 hX.2 ht).trans ?_
  gcongr

/-- **The initial envelope from Lemma 2.1 and a profile ratio.** -/
theorem centreCoreData_of_centreField {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (h : Ω → HigherDimLQGMetric.DistRd d)
    (hh : HigherDimLQGMetric.IsWholeSpaceLGF h P) (A : Ω → ExtMetric (Space d))
    {S : Type*} [MeasurableSpace S] (ev : S → Space d → Space d → ℝ≥0∞) (ξ0 : ℝ)
    (cp : ℝ → ℝ) (hcp : ∀ r, 0 < r → 0 ≤ cp r)
    (hdata : CentreFieldDataInput ξ0 cp P h A ev) :
    CentreCoreDataInput ξ0 cp P h A
      (fun r z ω => cp r * Real.exp (ξ0 * HigherDimLQGMetric.sphereAvg (h ω) r z)) ev := by
  obtain ⟨Kc, K64, hKc, hK64, hdata⟩ := hdata
  refine ⟨Kc, K64, hKc, hK64, fun ℓ hℓ a ha => ?_⟩
  obtain ⟨ε, hε, hqa, M₁, Mt, hM₁, hMt, hdata⟩ := hdata ℓ hℓ a ha
  refine ⟨ε, hε, hqa, M₁, Mt, hM₁, hMt, fun Lcap ρm hρm => ?_⟩
  obtain ⟨Kr, hKr, hdata⟩ := hdata ρm hρm
  obtain ⟨K, hK⟩ := HigherDimLQGMetric.exists_abs_variance_sphereAvg_sub_sub_log_le hd
    (4 * Real.sqrt d)
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  set Vb : ℝ := |Real.log (128 * (Real.sqrt d + 1) / ρm)| +
    |Real.log (ρm / (2 * (Real.sqrt d + 1)))| + |K| with hVb
  set M : ℝ := max Lcap 0 * Kr with hM
  have hM0 : 0 ≤ M := mul_nonneg (le_max_right _ _) hKr.le
  set t : ℝ := 3 * |ξ0| with ht
  have ht0 : 0 ≤ t := by positivity
  refine ⟨ENNReal.ofReal (Real.exp (3 * Real.log (1 + M))) *
      (2 * ENNReal.ofReal (Real.exp (Vb * t ^ 2 / 2))),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top),
    fun Rr hRr x ρ jtop hρ hmarg hlow hcl => ?_⟩
  obtain ⟨c, U, W, F, Yret, hUK, hKU, hWann, hF, hloc, hc, hYretm, hdom, hret1, hretM,
    hKrc, h64, hprof⟩ := hdata Rr hRr x ρ jtop hρ hmarg hlow hcl
  have hρ0 : 0 < ρ 0 := by rw [hρ]; positivity
  have hx : ‖x - 0‖ ≤ 4 * Real.sqrt d * Rr := by
    have hmem : x ∈ cappedConstraint (0 : Space d) Rr := by
      by_contra hn
      have := hcl x hn
      rw [dist_self] at this
      have : 0 < ρm * Rr / 2 := by positivity
      linarith
    have h1 := PositiveQMetric.norm_le_sqrt_mul_cubicalRadius (x - 0)
    have h2 := hmem.2
    nlinarith
  -- the averages
  let a : Ω → ℝ := fun ω => HigherDimLQGMetric.sphereAvg (h ω) Rr 0
  let b : Ω → ℝ := fun ω => HigherDimLQGMetric.sphereAvg (h ω) (ρ 0) x
  have ham : Measurable a := (HigherDimLQGMetric.measurable_sphereAvg_left Rr 0).comp hh.measurable
  have hbm : Measurable b :=
    (HigherDimLQGMetric.measurable_sphereAvg_left (ρ 0) x).comp hh.measurable
  set A₀ : Ω → ℝ := fun ω => M * Real.exp (ξ0 * (a ω - b ω)) with hA₀
  -- the moment of `|a - b|`
  have hmom : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * |a ω - b ω|)) ∂P ≤
      2 * ENNReal.ofReal (Real.exp (Vb * t ^ 2 / 2)) := by
    have hlowρ : ρm * Rr < 128 * (Real.sqrt d + 1) * ρ 0 := by linarith
    have hupρ : 2 * (Real.sqrt d + 1) * ρ 0 ≤ ρm * Rr := by linarith
    have hsd1 : 0 < Real.sqrt d + 1 := by linarith
    rcases le_or_gt (ρ 0) Rr with hle | hlt
    · -- `ρ_0 ≤ R`: Lemma 2.1 with `r = ρ_0`, `R = Rr`
      have hb := hK hh hρ0 hle x 0 hx
      have hlog : Real.log (Rr / ρ 0) ≤ |Real.log (128 * (Real.sqrt d + 1) / ρm)| := by
        refine (Real.log_le_log (by positivity) ?_).trans (le_abs_self _)
        rw [div_le_div_iff₀ hρ0 hρm]
        nlinarith
      have hV : Var[fun ω => HigherDimLQGMetric.sphereAvg (h ω) (ρ 0) x -
          HigherDimLQGMetric.sphereAvg (h ω) Rr 0; P] ≤ Vb := by
        have := (abs_le.mp hb).2
        have := le_abs_self K
        have := abs_nonneg (Real.log (ρm / (2 * (Real.sqrt d + 1))))
        linarith
      have e : (fun ω => ENNReal.ofReal (Real.exp (t * |a ω - b ω|))) =
          fun ω => ENNReal.ofReal (Real.exp (t * |HigherDimLQGMetric.sphereAvg (h ω) (ρ 0) x -
            HigherDimLQGMetric.sphereAvg (h ω) Rr 0|)) := by
        funext ω; rw [abs_sub_comm]
      rw [e]
      exact lintegral_exp_abs_sphereAvg_sub_le hd hh hρ0 hRr ht0 x 0 hV
    · -- `R < ρ_0`: Lemma 2.1 with `r = Rr`, `R = ρ_0`
      have hx' : ‖(0 : Space d) - x‖ ≤ 4 * Real.sqrt d * ρ 0 := by
        rw [norm_sub_rev]
        refine hx.trans ?_
        have : 0 ≤ 4 * Real.sqrt d := by positivity
        nlinarith
      have hb := hK hh hRr hlt.le 0 x hx'
      have hlog : Real.log (ρ 0 / Rr) ≤ |Real.log (ρm / (2 * (Real.sqrt d + 1)))| := by
        refine (Real.log_le_log (by positivity) ?_).trans (le_abs_self _)
        rw [div_le_div_iff₀ hRr (by positivity)]
        nlinarith
      have hV : Var[fun ω => HigherDimLQGMetric.sphereAvg (h ω) Rr 0 -
          HigherDimLQGMetric.sphereAvg (h ω) (ρ 0) x; P] ≤ Vb := by
        have := (abs_le.mp hb).2
        have := le_abs_self K
        have := abs_nonneg (Real.log (128 * (Real.sqrt d + 1) / ρm))
        linarith
      exact lintegral_exp_abs_sphereAvg_sub_le hd hh hRr hρ0 ht0 0 x hV
  refine ⟨c, U, W, F, Yret, A₀, hUK, hKU, hWann, hF, hloc, hc, hYretm, hdom, hret1, hretM,
    ?_, ?_, ?_, ?_, h64, hprof⟩
  · exact measurable_const.mul (Real.measurable_exp.comp ((ham.sub hbm).const_mul _))
  · intro ω
    exact mul_nonneg hM0 (Real.exp_pos _).le
  · -- the cubic moment
    have hpt : ∀ ω, ENNReal.ofReal (Real.exp (3 * Real.log (1 + A₀ ω))) ≤
        ENNReal.ofReal (Real.exp (3 * Real.log (1 + M))) *
          ENNReal.ofReal (Real.exp (t * |a ω - b ω|)) := by
      intro ω
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hE1 : Real.exp (ξ0 * (a ω - b ω)) ≤ Real.exp (|ξ0| * |a ω - b ω|) := by
        apply Real.exp_le_exp.mpr
        calc ξ0 * (a ω - b ω) ≤ |ξ0 * (a ω - b ω)| := le_abs_self _
          _ = |ξ0| * |a ω - b ω| := abs_mul _ _
      have hE2 : 1 ≤ Real.exp (|ξ0| * |a ω - b ω|) := Real.one_le_exp (by positivity)
      have hA : 1 + A₀ ω ≤ (1 + M) * Real.exp (|ξ0| * |a ω - b ω|) := by
        show 1 + M * Real.exp (ξ0 * (a ω - b ω)) ≤ _
        nlinarith
      have hlog : Real.log (1 + A₀ ω) ≤ Real.log (1 + M) + |ξ0| * |a ω - b ω| := by
        have hpos : 0 < 1 + A₀ ω := by
          have : 0 ≤ A₀ ω := mul_nonneg hM0 (Real.exp_pos _).le
          linarith
        refine (Real.log_le_log hpos hA).trans (le_of_eq ?_)
        rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
      rw [ht]
      nlinarith
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * Real.log (1 + A₀ ω))) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * Real.log (1 + M))) *
          ENNReal.ofReal (Real.exp (t * |a ω - b ω|)) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal (Real.exp (3 * Real.log (1 + M))) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (t * |a ω - b ω|)) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr
  · -- the initial envelope
    intro ω
    show Lcap * (cp Rr * Real.exp (ξ0 * a ω)) ≤ c 0 * Real.exp (ξ0 * b ω) *
      (M * Real.exp (ξ0 * (a ω - b ω)))
    have e : Real.exp (ξ0 * a ω) = Real.exp (ξ0 * b ω) * Real.exp (ξ0 * (a ω - b ω)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hE := (Real.exp_pos (ξ0 * a ω)).le
    calc Lcap * (cp Rr * Real.exp (ξ0 * a ω))
        ≤ max Lcap 0 * (cp Rr * Real.exp (ξ0 * a ω)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (hcp Rr hRr) hE)
      _ ≤ max Lcap 0 * (Kr * c 0 * Real.exp (ξ0 * a ω)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKrc hE) (le_max_right _ _)
      _ = c 0 * Real.exp (ξ0 * b ω) * (M * Real.exp (ξ0 * (a ω - b ω))) := by
          rw [e, hM]; ring

/-- **Lemma 13.14 in SV-18.5's capped form for a canonical rule, from the §12 local rule, the §10
cores normalized by the centre sphere averages and the profile ratios** (`d ≤ 3`, `0 ≤ Q`). The
initial envelope, the centre units, their ratios and moments (Lemma 2.1), the unit cover and the
dense count (Lemma 2.3) are proved. -/
theorem i11_cappedSpanEnvelope_of_centreFieldData {p : Assembly.Parameters} (hd3 : p.d ≤ 3)
    (hQ : 0 ≤ Assembly.Q p) (H : Interfaces.XferS11Inputs p)
    {D : Assembly.Rule p} (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    {cp : ℝ → ℝ} (hc0 : ∀ r, 0 < r → 0 ≤ cp r)
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space p.d → Space p.d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space p.d × Space p.d) => ev q.1 q.2.1 q.2.2))
    (hdata : CentreFieldDataInput p.ξ.1 cp (Interfaces.i11Law p) id (Interfaces.i11Metric D) ev) :
    ∃ AH₀ : ℝ, ∀ AH : ℝ, AH₀ ≤ AH →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
        (Interfaces.i11RawUnit p cp) AH := by
  have h2 : 2 ≤ p.d := by have := p.dimension; omega
  have hh : HigherDimLQGMetric.IsWholeSpaceLGF (id : HigherDimLQGMetric.DistRd p.d → _)
      (Interfaces.i11Law p) := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d h2).2.1.1
  exact i11_cappedSpanEnvelope_of_centreCoreData hd3 hQ H hD hDpre hc0 ev hev
    (centreCoreData_of_centreField (Interfaces.i11Law p) h2 id hh _ ev p.ξ.1 cp hc0 hdata)

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.lintegral_exp_abs_sphereAvg_sub_le
#print axioms PositiveQMetric.S15.centreCoreData_of_centreField
#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_of_centreFieldData
