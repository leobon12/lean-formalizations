import PositiveQMetric.S15.BridgedCentreUnit
import PositiveQMetric.S12.BridgedLemma21

/-!
# PR-SV-15 round 4: the centre units from Lemma 2.1

`CentreUnitDataInput` still lists the centre units `v_k`, their ratios `R_{k+1}` (annular, with
uniform exponential moments) and the averages `avg_k`. This file constructs them from the field:
`v_k = c_{k-1} e^{ξ a_k}` with `a_0 = h_{ρ_0}(x)` and `a_{k+1} = a_k + Y_k`, `Y_k` the version of
`h_{ρ_{k+1}}(x) - h_{ρ_k}(x)` measurable for the field on `ann(x, ρ_k/128, 2ρ_k)` modulo constants
(S21's `s21_sphereAvg_sub_local`), so that `R_{k+1} = (c_{k-1}/c_k) e^{-ξ Y_k}` is exactly
annular, and `a_k = h_{ρ_k}(x)` a.s. The exponential moments come from Lemma 2.1 (F-0, landed):
the increment is centred Gaussian (`hasGaussianLaw_sphereAvg_sub`) with variance
`≤ log 64 + K` (`exists_abs_variance_sphereAvg_sub_sub_log_le`).

* `lintegral_exp_mul_of_gaussian`, `lintegral_exp_mul_abs_of_gaussian`: Gaussian exponential
  moments in `lintegral` form.
* `CentreCoreDataInput ξ0 cp`: the §12 local rule and §10 cores, normalized by the sphere average
  `h_{ρ_{k+1}}(x)`; the initial envelope; the profile ratios `c_k ≤ K64 c_{k+1}` and
  `c_k ≤ Kc cp(ρ_{k+1}/4)`.
* **`centreUnitData_of_centreCore`**: `CentreCoreDataInput` gives `CentreUnitDataInput` (any `d ≥ 2`).
* **`i11_cappedSpanEnvelope_of_centreCoreData`** (`d ≤ 3`, `0 ≤ Q`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

variable {d : ℕ}

/-- Exponential moments of a centred Gaussian variable. -/
theorem lintegral_exp_mul_of_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hG : HasGaussianLaw X P) (hm : P[X] = 0) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P =
      ENNReal.ofReal (Real.exp (Var[X; P] * t ^ 2 / 2)) := by
  have hlaw : HasLaw X (gaussianReal 0 (Var[X; P]).toNNReal) P := by
    refine ⟨hG.aemeasurable, ?_⟩
    rw [hG.map_eq_gaussianReal, hm]
  have hmgf := mgf_gaussianReal hlaw t
  have hint : Integrable (fun ω => Real.exp (t * X ω)) P := by
    rw [← mgf_pos_iff, hmgf]; exact Real.exp_pos _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun ω => (Real.exp_pos _).le)]
  congr 1
  have h1 : ∫ ω, Real.exp (t * X ω) ∂P = mgf X P t := rfl
  rw [h1, hmgf, Real.coe_toNNReal _ (variance_nonneg X P)]
  congr 1
  ring

/-- Exponential moments of the absolute value of a centred Gaussian variable. -/
theorem lintegral_exp_mul_abs_of_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hG : HasGaussianLaw X P) (hm : P[X] = 0) {t : ℝ}
    (_ht : 0 ≤ t) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * |X ω|)) ∂P ≤
      2 * ENNReal.ofReal (Real.exp (Var[X; P] * t ^ 2 / 2)) := by
  have hX : AEMeasurable X P := hG.aemeasurable
  have hm1 : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (t * X ω))) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (Real.measurable_exp.comp_aemeasurable (hX.const_mul t))
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (t * |X ω|)) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (t * X ω)) +
          ENNReal.ofReal (Real.exp ((-t) * X ω))) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        apply ENNReal.ofReal_le_ofReal
        rcases le_total 0 (X ω) with h | h
        · rw [abs_of_nonneg h]; linarith [Real.exp_pos ((-t) * X ω)]
        · rw [abs_of_nonpos h]
          have : t * -X ω = (-t) * X ω := by ring
          rw [this]; linarith [Real.exp_pos (t * X ω)]
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P +
          ∫⁻ ω, ENNReal.ofReal (Real.exp ((-t) * X ω)) ∂P := lintegral_add_left' hm1 _
    _ = 2 * ENNReal.ofReal (Real.exp (Var[X; P] * t ^ 2 / 2)) := by
        rw [lintegral_exp_mul_of_gaussian hG hm t, lintegral_exp_mul_of_gaussian hG hm (-t),
          neg_sq, two_mul]

open Classical in
/-- **SV-15.15's data with the cores normalized by the centre sphere averages** (the paper's
centre units). Constants: the profile ratios `Kc`, `K64`; for every colour count `ℓ` and
contraction exponent `a`, the core excess `ε` and the core moments `M₁, Mt`; for every cap `Lcap`
and margin `ρm`, the initial moment `Cinit`; then per chain the local rule `F_k` and the retained
cores `Yret_k` on annular buffers (normalized by `e^{ξ h_{ρ_{k+1}}(x)}`), the core normalizers
`c_k`, and the initial envelope `A_0` against `c_0 e^{ξ h_{ρ_0}(x)}`. -/
def CentreCoreDataInput (ξ0 : ℝ) (cp : ℝ → ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → HigherDimLQGMetric.DistRd d) (A : Ω → ExtMetric (Space d))
    (s : ℝ → Space d → Ω → ℝ) {S : Type*} [MeasurableSpace S]
    (ev : S → Space d → Space d → ℝ≥0∞) : Prop :=
  ∃ Kc K64 : ℝ, 0 < Kc ∧ 0 < K64 ∧
  ∀ ℓ : ℕ, 0 < ℓ → ∀ a : ℝ, 0 < a →
  ∃ ε : ℝ, 0 ≤ ε ∧ ε / (1 + ε) ≤ Real.exp (-a) ∧
  ∃ M₁ Mt : ℝ≥0∞, M₁ < ∞ ∧ Mt < ∞ ∧
  ∀ Lcap ρm : ℝ, 0 < ρm → ∃ Cinit : ℝ≥0∞, Cinit < ∞ ∧
  ∀ Rr : ℝ, 0 < Rr → ∀ (x : Space d) (ρ : ℕ → ℝ) (jtop : ℤ),
    (∀ k : ℕ, ρ k = 4 * (64 : ℝ) ^ (jtop - (k : ℤ))) →
    Real.sqrt d * ρ 0 + ρ 0 ≤ ρm * Rr / 2 → ρm * Rr / 128 < Real.sqrt d * ρ 0 + ρ 0 →
    (∀ y ∉ cappedConstraint (0 : Space d) Rr, ρm * Rr / 2 ≤ dist x y) →
    ∃ (c : ℕ → ℝ) (U W : ℕ → Set (Space d)) (F : ℕ → Ω → S) (Yret : ℕ → Ω → ℝ≥0∞)
      (A₀ : Ω → ℝ),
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
      Measurable A₀ ∧ (∀ ω, 0 ≤ A₀ ω) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (3 * Real.log (1 + A₀ ω))) ∂P ≤ Cinit) ∧
      (∀ ω, Lcap * s Rr 0 ω ≤
        c 0 * Real.exp (ξ0 * HigherDimLQGMetric.sphereAvg (h ω) (ρ 0) x) * A₀ ω) ∧
      (∀ k, c k ≤ K64 * c (k + 1)) ∧ (∀ k, c k ≤ Kc * cp (ρ (k + 1) / 4))

open Classical in
/-- **The centre units from Lemma 2.1.** -/
theorem centreUnitData_of_centreCore {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (h : Ω → HigherDimLQGMetric.DistRd d)
    (hh : HigherDimLQGMetric.IsWholeSpaceLGF h P) (A : Ω → ExtMetric (Space d))
    (s : ℝ → Space d → Ω → ℝ) {S : Type*} [MeasurableSpace S]
    (ev : S → Space d → Space d → ℝ≥0∞) (ξ0 : ℝ) (cp : ℝ → ℝ)
    (hdata : CentreCoreDataInput ξ0 cp P h A s ev) :
    CentreUnitDataInput ξ0 cp P h A s ev := by
  obtain ⟨Kc, K64, hKc, hK64, hdata⟩ := hdata
  obtain ⟨K₀, hK₀⟩ := HigherDimLQGMetric.exists_abs_variance_sphereAvg_sub_sub_log_le hd (0 : ℝ)
  set V : ℝ := Real.log 64 + K₀ with hV
  set B : ℝ := |Real.log K64| + Real.log 2 with hB
  have hB0 : 0 ≤ B := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    positivity
  refine ⟨Kc, 1, hKc, one_pos, fun ℓ hℓ => ?_⟩
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  set κV : ℝ := 3 * B + Real.log 2 / (2 * ℓ) + 9 * ℓ * ξ0 ^ 2 * V with hκV
  refine ⟨κV, fun a ha => ?_⟩
  obtain ⟨ε, hε, hqa, M₁, Mt, hM₁, hMt, hdata⟩ := hdata ℓ hℓ a ha
  refine ⟨ε, hε, hqa, M₁, Mt, hM₁, hMt, fun Lcap ρm hρm => ?_⟩
  obtain ⟨Cinit, hCinit, hdata⟩ := hdata Lcap ρm hρm
  refine ⟨Cinit, hCinit, fun Rr hRr x ρ jtop hρ hmarg hlow hcl => ?_⟩
  obtain ⟨c, U, W, F, Yret, A₀, hUK, hKU, hWann, hF, hloc, hc, hYretm, hdom, hret1, hretM,
    hA₀m, hA₀0, hinit, htop, h64, hprof⟩ := hdata Rr hRr x ρ jtop hρ hmarg hlow hcl
  have hρpos : ∀ k, 0 < ρ k := fun k => by rw [hρ]; positivity
  have hρ1 : ∀ k, ρ (k + 1) = ρ k / 64 := by
    intro k
    rw [hρ, hρ]
    have : jtop - ((k + 1 : ℕ) : ℤ) = (jtop - (k : ℤ)) - 1 := by push_cast; ring
    rw [this, zpow_sub_one₀ (by norm_num : (64 : ℝ) ≠ 0)]
    ring
  -- the annuli of the increments and the local increments
  set Wv : ℕ → Set (Space d) := fun k =>
    HigherDimLQGMetric.ann x ((1 / 128 : ℝ) * ρ k) (2 * ρ k) with hWvdef
  let J : ℕ → TopologicalSpace.Opens (Space d) := fun k =>
    ⟨Wv k, HigherDimLQGMetric.isOpen_ann _ _ _⟩
  have hS1 : ∀ k, Metric.sphere x (ρ (k + 1)) ⊆ (J k : Set (Space d)) := fun k =>
    s21_sphere_subset_ann x (by rw [hρ1]; linarith [hρpos k]) (by rw [hρ1]; linarith [hρpos k])
  have hS0 : ∀ k, Metric.sphere x (ρ k) ⊆ (J k : Set (Space d)) := fun k =>
    s21_sphere_subset_ann x (by linarith [hρpos k]) (by linarith [hρpos k])
  choose Y hYm hYeq using fun k =>
    s21_sphereAvg_sub_local hd hh (J k) x (hρpos (k + 1)) (hρpos k) (hS1 k) (hS0 k)
  have hYamb : ∀ k, Measurable (Y k) := fun k =>
    (hYm k).mono (restrictionSigma_le_ambient hh.measurable _) le_rfl
  -- the averages, normalizers, units and ratios
  set a0 : Ω → ℝ := fun ω => HigherDimLQGMetric.sphereAvg (h ω) (ρ 0) x with ha0
  set aa : ℕ → Ω → ℝ := fun k ω => a0 ω + ∑ i ∈ Finset.range k, Y i ω with haa
  have haa_succ : ∀ k ω, aa (k + 1) ω = aa k ω + Y k ω := by
    intro k ω; simp only [haa, Finset.sum_range_succ]; ring
  have haa0 : ∀ ω, aa 0 ω = a0 ω := by intro ω; simp [haa]
  have haa_ae : ∀ k, aa k =ᵐ[P] fun ω => HigherDimLQGMetric.sphereAvg (h ω) (ρ k) x := by
    intro k
    induction k with
    | zero => exact ae_of_all _ fun ω => haa0 ω
    | succ k ih =>
      filter_upwards [ih, hYeq k] with ω h1 h2
      have h2' : Y k ω = HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1)) x -
          HigherDimLQGMetric.sphereAvg (h ω) (ρ k) x := h2
      have h1' : aa k ω = HigherDimLQGMetric.sphereAvg (h ω) (ρ k) x := h1
      show aa (k + 1) ω = HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1)) x
      rw [haa_succ, h1', h2']
      ring
  set cc : ℕ → ℝ := fun k => c (k - 1) with hcc
  have hccpos : ∀ k, 0 < cc k := fun k => hc _
  have hccs : ∀ k, cc (k + 1) = c k := fun k => by simp [hcc]
  have hcc0 : cc 0 = c 0 := by simp [hcc]
  set v : ℕ → Ω → ℝ := fun k ω => cc k * Real.exp (ξ0 * aa k ω) with hv
  set avg : ℕ → Ω → ℝ := fun k => aa (k + 1) with havgdef
  let R : ℕ → Ω → ℝ := fun k ω => match k with
    | 0 => 1
    | k + 1 => cc k / cc (k + 1) * Real.exp (-ξ0 * Y k ω)
  have hRs : ∀ k ω, R (k + 1) ω = cc k / cc (k + 1) * Real.exp (-ξ0 * Y k ω) :=
    fun _ _ => rfl
  have hlogR : ∀ k ω, Real.log (R (k + 1) ω) = Real.log (cc k / cc (k + 1)) + -ξ0 * Y k ω := by
    intro k ω
    rw [hRs, Real.log_mul (div_pos (hccpos _) (hccpos _)).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hWsub : ∀ k, Wv k ⊆ HigherDimLQGMetric.ann x ((1 / 128 : ℝ) * ρ k)
      ((2 * (Real.sqrt d + 1)) * ρ k) := fun k => by
    refine ann_subset_ann le_rfl ?_
    have := Real.sqrt_nonneg (d : ℝ)
    nlinarith [hρpos k]
  refine ⟨ξ0, avg, c, U, fun k => W k ∪ Wv k, F, Yret, R, A₀, v,
    hUK, hKU, fun k => union_subset (hWann k) (hWsub k),
    fun k => (hF k).mono (restrictionSigma_mono h subset_union_left) le_rfl, ?_, hc, hYretm, ?_,
    hret1, hretM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hA₀m, hA₀0, hinit, ?_, rfl, hprof, ?_, ?_⟩
  · -- the local rule
    intro k
    filter_upwards [hloc k, haa_ae (k + 1)] with ω h1 h2
    intro y hy z hz
    have e : avg k ω = HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1)) x := h2
    rw [h1 y hy z hz, e]
  · -- the cores
    intro k
    filter_upwards [hdom k, haa_ae (k + 1)] with ω h1 h2
    have e : avg k ω = HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1)) x := h2
    rw [e]
    exact h1
  · -- the ratios are measurable
    intro k
    cases k with
    | zero => exact measurable_const
    | succ k => exact measurable_const.mul (Real.measurable_exp.comp ((hYamb k).const_mul _))
  · intro k ω
    cases k with
    | zero => exact one_pos
    | succ k => exact mul_pos (div_pos (hccpos _) (hccpos _)) (Real.exp_pos _)
  · -- the ratios are annular
    intro k
    have e : (fun ω => Real.log (R (k + 1) ω) + Real.log 2) =
        fun ω => Real.log (cc k / cc (k + 1)) + -ξ0 * Y k ω + Real.log 2 := by
      funext ω; rw [hlogR]
    rw [e]
    exact (measurable_const.add (((hYm k).mono (restrictionSigma_mono h subset_union_right)
      le_rfl).const_mul _)).add measurable_const
  · -- Lemma 2.1: uniform exponential moments of the ratios
    intro k
    have hpt : ∀ ω, ENNReal.ofReal (Real.exp ((2 : ℝ) * (ℓ : ℝ) * 3 *
        max (Real.log (R (k + 1) ω) + Real.log 2) 0)) ≤
        ENNReal.ofReal (Real.exp ((2 : ℝ) * ℓ * 3 * B)) *
          ENNReal.ofReal (Real.exp ((6 * ℓ * |ξ0|) * |Y k ω|)) := by
      intro ω
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hratio : Real.log (cc k / cc (k + 1)) ≤ |Real.log K64| := by
        cases k with
        | zero =>
          have : cc 0 / cc (0 + 1) = 1 := by
            rw [hcc0]; exact div_self (hc 0).ne'
          rw [this, Real.log_one]; exact abs_nonneg _
        | succ k =>
          have : cc (k + 1) / cc (k + 1 + 1) ≤ K64 := by
            rw [hccs, hccs, div_le_iff₀ (hc _)]; exact h64 k
          exact (Real.log_le_log (div_pos (hccpos _) (hccpos _)) this).trans (le_abs_self _)
      have hxi : -ξ0 * Y k ω ≤ |ξ0| * |Y k ω| := by
        calc -ξ0 * Y k ω ≤ |-ξ0 * Y k ω| := le_abs_self _
          _ = |ξ0| * |Y k ω| := by rw [abs_mul, abs_neg]
      have hmax : max (Real.log (R (k + 1) ω) + Real.log 2) 0 ≤ B + |ξ0| * |Y k ω| := by
        refine max_le ?_ (by positivity)
        rw [hlogR]
        linarith
      have h6 : (0 : ℝ) ≤ 2 * ℓ * 3 := by positivity
      calc (2 : ℝ) * ℓ * 3 * max (Real.log (R (k + 1) ω) + Real.log 2) 0
          ≤ 2 * ℓ * 3 * (B + |ξ0| * |Y k ω|) := mul_le_mul_of_nonneg_left hmax h6
        _ = 2 * ℓ * 3 * B + 6 * ℓ * |ξ0| * |Y k ω| := by ring
    have hX := PositiveQMetric.hasGaussianLaw_sphereAvg_sub hd hh (hρpos (k + 1)) (hρpos k) x x
    have hvar : Var[fun ω => HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1)) x -
        HigherDimLQGMetric.sphereAvg (h ω) (ρ k) x; P] ≤ V := by
      have hrR : ρ (k + 1) ≤ ρ k := by rw [hρ1]; linarith [hρpos k]
      have hb := hK₀ hh (hρpos (k + 1)) hrR x x (by simp)
      have hlog : Real.log (ρ k / ρ (k + 1)) = Real.log 64 := by
        have hne : ρ k ≠ 0 := (hρpos k).ne'
        rw [hρ1]; congr 1; field_simp
      rw [hlog] at hb
      have := (abs_le.mp hb).2
      linarith
    have hYint : ∫⁻ ω, ENNReal.ofReal (Real.exp ((6 * ℓ * |ξ0|) * |Y k ω|)) ∂P =
        ∫⁻ ω, ENNReal.ofReal (Real.exp ((6 * ℓ * |ξ0|) *
          |HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1)) x -
            HigherDimLQGMetric.sphereAvg (h ω) (ρ k) x|)) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hYeq k] with ω hω
      have hω' : Y k ω = HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1)) x -
          HigherDimLQGMetric.sphereAvg (h ω) (ρ k) x := hω
      rw [hω']
    have hmom := lintegral_exp_mul_abs_of_gaussian hX.1 hX.2
      (t := 6 * ℓ * |ξ0|) (by positivity)
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp ((2 : ℝ) * (ℓ : ℝ) * 3 *
          max (Real.log (R (k + 1) ω) + Real.log 2) 0)) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp ((2 : ℝ) * ℓ * 3 * B)) *
          ENNReal.ofReal (Real.exp ((6 * ℓ * |ξ0|) * |Y k ω|)) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal (Real.exp ((2 : ℝ) * ℓ * 3 * B)) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp ((6 * ℓ * |ξ0|) * |Y k ω|)) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp ((2 : ℝ) * ℓ * 3 * B)) *
          (2 * ENNReal.ofReal (Real.exp (V * (6 * ℓ * |ξ0|) ^ 2 / 2))) := by
          rw [hYint]
          gcongr
          refine hmom.trans ?_
          gcongr
      _ = ENNReal.ofReal (Real.exp ((2 : ℝ) * (ℓ : ℝ) * κV)) := by
          have he : Real.exp ((2 : ℝ) * ℓ * κV) = Real.exp ((2 : ℝ) * ℓ * 3 * B) *
              (2 * Real.exp (V * (6 * ℓ * |ξ0|) ^ 2 / 2)) := by
            have hk : (2 : ℝ) * ℓ * κV =
                (2 * ℓ * 3 * B + V * (6 * ℓ * |ξ0|) ^ 2 / 2) + Real.log 2 := by
              rw [hκV, mul_pow, sq_abs]; field_simp; ring
            rw [hk, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
            ring
          rw [he, ENNReal.ofReal_mul (Real.exp_pos _).le,
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  · intro k ω
    exact (mul_pos (hccpos k) (Real.exp_pos _)).le
  · intro k ω
    show c k * Real.exp (ξ0 * aa (k + 1) ω) ≤ cc (k + 1) * Real.exp (ξ0 * aa (k + 1) ω)
    rw [hccs]
  · intro k ω
    show cc k * Real.exp (ξ0 * aa k ω) ≤
      cc (k + 1) * Real.exp (ξ0 * aa (k + 1) ω) * R (k + 1) ω
    have e1 : Real.exp (ξ0 * aa (k + 1) ω) =
        Real.exp (ξ0 * aa k ω) * Real.exp (ξ0 * Y k ω) := by
      rw [← Real.exp_add, haa_succ]; congr 1; ring
    have e2 : R (k + 1) ω = cc k / cc (k + 1) * (Real.exp (ξ0 * Y k ω))⁻¹ := by
      rw [hRs, neg_mul, Real.exp_neg]
    rw [e1, e2]
    have hne := (hccpos (k + 1)).ne'
    have hE := (Real.exp_pos (ξ0 * Y k ω)).ne'
    generalize Real.exp (ξ0 * aa k ω) = A0
    generalize Real.exp (ξ0 * Y k ω) = E at hE ⊢
    apply le_of_eq
    calc cc k * A0 = cc k * A0 * (cc (k + 1) * (cc (k + 1))⁻¹) * (E * E⁻¹) := by
          rw [mul_inv_cancel₀ hne, mul_inv_cancel₀ hE]; ring
      _ = _ := by ring
  · intro ω
    show Lcap * s Rr 0 ω ≤ cc 0 * Real.exp (ξ0 * aa 0 ω) * A₀ ω
    rw [haa0, hcc0]
    exact htop ω
  · intro k
    exact haa_ae (k + 1)
  · intro k ω
    rw [one_mul]
    show cc (k + 1) * Real.exp (ξ0 * aa (k + 1) ω) ≤ c k * Real.exp (ξ0 * aa (k + 1) ω)
    rw [hccs]

/-- **Lemma 13.14 in SV-18.5's capped form for a canonical rule, from the §12 local rule, the §10
cores normalized by the centre sphere averages, the initial envelope and the profile ratios**
(`d ≤ 3`, `0 ≤ Q`). The centre units, their ratios and moments (Lemma 2.1), the unit cover and
the dense count (Lemma 2.3) are proved. -/
theorem i11_cappedSpanEnvelope_of_centreCoreData {p : Assembly.Parameters} (hd3 : p.d ≤ 3)
    (hQ : 0 ≤ Assembly.Q p) (H : Interfaces.XferS11Inputs p)
    {D : Assembly.Rule p} (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    {cp : ℝ → ℝ} (hc0 : ∀ r, 0 < r → 0 ≤ cp r)
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space p.d → Space p.d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space p.d × Space p.d) => ev q.1 q.2.1 q.2.2))
    (hdata : CentreCoreDataInput p.ξ.1 cp (Interfaces.i11Law p) id (Interfaces.i11Metric D)
      (Interfaces.i11RawUnit p cp) ev) :
    ∃ AH₀ : ℝ, ∀ AH : ℝ, AH₀ ≤ AH →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
        (Interfaces.i11RawUnit p cp) AH := by
  have h2 : 2 ≤ p.d := by have := p.dimension; omega
  have hh : HigherDimLQGMetric.IsWholeSpaceLGF (id : HigherDimLQGMetric.DistRd p.d → _)
      (Interfaces.i11Law p) := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d h2).2.1.1
  exact i11_cappedSpanEnvelope_of_centreUnitData hd3 hQ H hD hDpre hc0 ev hev
    (centreUnitData_of_centreCore (Interfaces.i11Law p) h2 id hh _ _ ev p.ξ.1 cp hdata)

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.lintegral_exp_mul_of_gaussian
#print axioms PositiveQMetric.S15.lintegral_exp_mul_abs_of_gaussian
#print axioms PositiveQMetric.S15.centreUnitData_of_centreCore
#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_of_centreCoreData
