import ParameterizedWalk.Analysis.MeasurePotential
import ParameterizedWalk.Analysis.WeylRegularity
import ParameterizedWalk.Analysis.WeakSolutionRegularity

/-!
# Paper Cor 9.7.A for measures

`HasLocalDecayBound σ O δ`: the restriction of `σ` to every compact `K ⊆ O` satisfies (9.1) with exponent
`δ` (blueprint: "`|σ||_{O'}` satisfies (9.1) for each `O' ⋐ O`"); the frozen decay condition (1.14) on `O`
implies it (`hasLocalDecayBound_of_decayCondition`, Lemma 9.1).

* **Cor 9.7.A** (`isC1HolderOn_of_integral_eq_sub_measure`): if `u ∈ C(O)` and `-Δu = σ₁ - σ₂` in `𝒟'(O)`
  with `σ₁, σ₂` locally decaying (exponent `0 < δ < 1`), then `u ∈ C^{1,1-δ}_loc(O)`.
* **Cor 9.7.A, "in particular"** (`isC1HolderOn_of_integral_eq_potential`): if `u ∈ C(O)` and
  `-Δu + uμ = ν₁ - ν₂` in `𝒟'(O)` with `μ, ν₁, ν₂` locally decaying, then `u ∈ C^{1,1-δ}_loc(O)`
  (`σ = ν - uμ`, split as `(ν₁ + u⁻μ) - (ν₂ + u⁺μ)` on balls).

Proof (blueprint): on a ball `B ⋐ O`, `w = Γ * (σ|_B)` is `C^{1,1-δ}` and `-Δw = σ|_B` (Prop 9.7(a) for
measures, `MeasurePotential.lean`), so `u - w` is continuous and weakly harmonic in `B`, hence smooth
(Weyl, `contDiffOn_of_isWeaklyHarmonicOn`).
-/

open MeasureTheory Metric Filter Set Function
open scoped InnerProductSpace Topology ContDiff NNReal ENNReal
open InnerProductSpace Laplacian

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- Local decay bound: `σ|_K` satisfies (9.1) with exponent `δ` (some constant) for every compact `K ⊆ O`. -/
def HasLocalDecayBound (σ : Measure (Euc d)) (O : Set (Euc d)) (δ : ℝ) : Prop :=
  ∀ K ⊆ O, IsCompact K → ∃ A, HasDecayBound (σ.restrict K) δ A

/-- Lemma 9.1: the decay condition (1.14) on `O` gives local decay bounds. -/
theorem hasLocalDecayBound_of_decayCondition {O : Set (Euc d)} {μ : Measure (Euc d)} {δ C : ℝ}
    (h : DecayCondition O μ δ C) (hd : 1 ≤ d) : HasLocalDecayBound μ O δ :=
  fun _ hKO hK => ⟨_, HasDecayBound.of_decayCondition h hd hKO hK.isBounded⟩

namespace HasLocalDecayBound

variable {σ : Measure (Euc d)} {O : Set (Euc d)} {δ : ℝ}

theorem mono (h : HasLocalDecayBound σ O δ) {O' : Set (Euc d)} (hO' : O' ⊆ O) :
    HasLocalDecayBound σ O' δ :=
  fun K hK hKc => h K (hK.trans hO') hKc

/-- Measures with local decay bounds are finite on compact subsets of `O`. -/
theorem measure_lt_top (h : HasLocalDecayBound σ O δ) {K : Set (Euc d)} (hKO : K ⊆ O)
    (hK : IsCompact K) : σ K < ⊤ := by
  obtain ⟨A, hA⟩ := h K hKO hK
  rw [← Measure.restrict_apply_self σ K]
  exact hA.measure_lt_top_of_isBounded hK.isBounded

/-- The restriction to a ball `B_R(x)` with `closedBall x R ⊆ O` is a decay measure. -/
theorem isDecayMeasure_restrict_ball (h : HasLocalDecayBound σ O δ) {x : Euc d} {R : ℝ}
    (hxR : closedBall x R ⊆ O) : ∃ A, IsDecayMeasure (σ.restrict (ball x R)) δ A (‖x‖ + R) := by
  obtain ⟨A, hA⟩ := h (closedBall x R) hxR (isCompact_closedBall x R)
  refine ⟨max A 0, ?_, le_max_right _ _, ?_⟩
  · exact (hA.mono (Measure.restrict_mono ball_subset_closedBall le_rfl)).mono_const
      (le_max_left _ _)
  · rw [Measure.restrict_apply measurableSet_ball.compl]
    refine measure_mono_null (fun y hy => ?_) measure_empty
    exfalso
    obtain ⟨hy1, hy2⟩ := hy
    apply hy1
    rw [mem_ball, dist_zero_right]
    rw [mem_ball, dist_eq_norm] at hy2
    calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ < ‖x‖ + R := by linarith

end HasLocalDecayBound

theorem toNNReal_one_sub_le_one (δ : ℝ) (hδ0 : 0 ≤ δ) : (1 - δ).toNNReal ≤ 1 := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one, Real.coe_toNNReal']
  exact max_le (by linarith) zero_le_one

/-- **Paper Cor 9.7.A (measures).** If `u` is continuous on the open set `O` and `-Δu = σ₁ - σ₂` in
`𝒟'(O)`, where `σ₁, σ₂` satisfy (9.1) locally on `O` with exponent `0 < δ < 1`, then
`u ∈ C^{1,1-δ}_loc(O)`. -/
theorem isC1HolderOn_of_integral_eq_sub_measure (hd : 2 ≤ d) {O : Set (Euc d)} (hO : IsOpen O)
    {u : Euc d → ℝ} (hu : ContinuousOn u O) {σ₁ σ₂ : Measure (Euc d)} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hσ₁ : HasLocalDecayBound σ₁ O δ) (hσ₂ : HasLocalDecayBound σ₂ O δ)
    (h : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∫ x, u x * -Δ φ x = (∫ x, φ x ∂σ₁) - ∫ x, φ x ∂σ₂) :
    IsC1HolderOn u O (1 - δ).toNNReal := by
  refine isC1HolderOn_of_locally hO fun x hx => ?_
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO x hx
  set R := ε / 2 with hRdef
  have hR : 0 < R := half_pos hε
  have hcb : closedBall x R ⊆ O := (closedBall_subset_ball (half_lt_self hε)).trans hεO
  have hBO : ball x R ⊆ O := ball_subset_closedBall.trans hcb
  obtain ⟨A₁, h₁⟩ := hσ₁.isDecayMeasure_restrict_ball hcb
  obtain ⟨A₂, h₂⟩ := hσ₂.isDecayMeasure_restrict_ball hcb
  have hw₁ := isC1HolderOn_measureNewtonPotential h₁ hd hδ0 hδ1 (ball x R)
  have hw₂ := isC1HolderOn_measureNewtonPotential h₂ hd hδ0 hδ1 (ball x R)
  have hw := hw₁.sub isOpen_ball hw₂
  have hc₁ := (contDiff_measureNewtonPotential h₁ hd hδ0 hδ1).continuous
  have hc₂ := (contDiff_measureNewtonPotential h₂ hd hδ0 hδ1).continuous
  refine ⟨R, hR, hBO, isC1HolderOn_of_isWeaklyHarmonicOn_sub hd isOpen_ball (hu.mono hBO)
    (toNNReal_one_sub_le_one δ hδ0.le) hw ?_⟩
  refine isWeaklyHarmonicOn_sub_of_integral_eq isOpen_ball (hu.mono hBO) hw.1.continuousOn
    fun φ hφ hφc hφB => ?_
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hφ0 : ∀ y ∉ ball x R, φ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h' => hy (hφB h')
  have hΔ := continuous_laplacian hφ2
  have hΔc := hasCompactSupport_laplacian hφc
  have hI : ∀ g : Euc d → ℝ, Continuous g → Integrable fun z => g z * -Δ φ z := fun g hg =>
    (hg.mul hΔ.neg).integrable_of_hasCompactSupport hΔc.neg.mul_left
  rw [h φ hφ hφc (hφB.trans hBO), Pi.sub_def]
  simp only [sub_mul]
  rw [integral_sub (hI _ hc₁) (hI _ hc₂),
    integral_measureNewtonPotential_mul_neg_laplacian h₁ hd hφ2 hφc,
    integral_measureNewtonPotential_mul_neg_laplacian h₂ hd hφ2 hφc,
    setIntegral_eq_integral_of_forall_compl_eq_zero hφ0,
    setIntegral_eq_integral_of_forall_compl_eq_zero hφ0]

/-- **Paper Cor 9.7.A, second statement.** If `u` is continuous on the open set `O` and
`-Δu + uμ = ν₁ - ν₂` in `𝒟'(O)` (`∫ u(-Δφ) + ∫ uφ dμ = ∫ φ dν₁ - ∫ φ dν₂` for `φ ∈ C_c^∞(O)`), where
`μ, ν₁, ν₂` satisfy (9.1) locally on `O` with exponent `0 < δ < 1`, then `u ∈ C^{1,1-δ}_loc(O)`. -/
theorem isC1HolderOn_of_integral_eq_potential (hd : 2 ≤ d) {O : Set (Euc d)} (hO : IsOpen O)
    {u : Euc d → ℝ} (hu : ContinuousOn u O) {μ ν₁ ν₂ : Measure (Euc d)} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hμ : HasLocalDecayBound μ O δ) (hν₁ : HasLocalDecayBound ν₁ O δ)
    (hν₂ : HasLocalDecayBound ν₂ O δ)
    (h : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      (∫ x, u x * -Δ φ x) + ∫ x, u x * φ x ∂μ = (∫ x, φ x ∂ν₁) - ∫ x, φ x ∂ν₂) :
    IsC1HolderOn u O (1 - δ).toNNReal := by
  classical
  refine isC1HolderOn_of_locally hO fun x hx => ?_
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO x hx
  set R := ε / 2 with hRdef
  have hR : 0 < R := half_pos hε
  have hcb : closedBall x R ⊆ O := (closedBall_subset_ball (half_lt_self hε)).trans hεO
  have hBO : ball x R ⊆ O := ball_subset_closedBall.trans hcb
  set K := closedBall x R with hKdef
  have hKc : IsCompact K := isCompact_closedBall x R
  have hKm : MeasurableSet K := measurableSet_closedBall
  have huK : ContinuousOn u K := hu.mono hcb
  obtain ⟨Mu, hMu⟩ := hKc.exists_bound_of_continuousOn huK
  set M := max Mu 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMuK : ∀ z ∈ K, |u z| ≤ M := fun z hz => by
    rw [← Real.norm_eq_abs]; exact (hMu z hz).trans (le_max_left _ _)
  set uK := K.indicator u with huKdef
  have huKm : Measurable uK := by
    rw [huKdef, ← Set.piecewise_eq_indicator]
    exact huK.measurable_piecewise continuousOn_const hKm
  set f₁ : Euc d → ℝ≥0∞ := fun z => ENNReal.ofReal (-uK z) with hf₁
  set f₂ : Euc d → ℝ≥0∞ := fun z => ENNReal.ofReal (uK z) with hf₂
  have hf₁b : ∀ z ∈ K, f₁ z ≤ ENNReal.ofReal M := fun z hz => by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [huKdef, indicator_of_mem hz]; linarith [neg_abs_le (u z), hMuK z hz]
  have hf₂b : ∀ z ∈ K, f₂ z ≤ ENNReal.ofReal M := fun z hz => by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [huKdef, indicator_of_mem hz]; linarith [le_abs_self (u z), hMuK z hz]
  have hμK : μ K < ⊤ := hμ.measure_lt_top hcb hKc
  -- local decay of the two measures on the ball
  have hdec : ∀ (ν : Measure (Euc d)) (f : Euc d → ℝ≥0∞), HasLocalDecayBound ν O δ →
      (∀ z ∈ K, f z ≤ ENNReal.ofReal M) →
      HasLocalDecayBound (ν + (μ.restrict K).withDensity f) (ball x R) δ := by
    intro ν f hν hf K' hK' hK'c
    obtain ⟨A, hA⟩ := hν K' (hK'.trans hBO) hK'c
    obtain ⟨Aμ, hAμ⟩ := hμ K hcb hKc
    refine ⟨max A 0 + M * max Aμ 0, ?_⟩
    rw [Measure.restrict_add]
    exact (hA.mono_const (le_max_left _ _)).add
      (((hAμ.mono_const (le_max_left _ _)).withDensity_restrict hM0 hf).restrict K')
      (le_max_right _ _) (mul_nonneg hM0 (le_max_right _ _))
  refine ⟨R, hR, hBO, isC1HolderOn_of_integral_eq_sub_measure hd isOpen_ball (hu.mono hBO) hδ0 hδ1
    (hdec ν₁ f₁ hν₁ hf₁b) (hdec ν₂ f₂ hν₂ hf₂b) fun φ hφ hφc hφB => ?_⟩
  -- the identity on the ball
  have hφK : tsupport φ ⊆ K := hφB.trans ball_subset_closedBall
  have hφ0 : ∀ y ∉ K, φ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h' => hy (hφK h')
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hφC : ∀ y, |φ y| ≤ Cφ := fun y => by rw [← Real.norm_eq_abs]; exact hCφ y
  -- integrability of `φ` against `ν_i` (finite on `K`) and against the density parts
  have hIν : ∀ ν : Measure (Euc d), HasLocalDecayBound ν O δ → Integrable φ ν := by
    intro ν hν
    have hfin : ν K ≠ ⊤ := (hν.measure_lt_top hcb hKc).ne
    have := integrableOn_of_bound hfin hφ.continuous.aestronglyMeasurable hφC
    exact (integrableOn_iff_integrable_of_support_subset fun y hy => by
      by_contra h'; exact hy (hφ0 y h')).1 this
  have hIW : ∀ f : Euc d → ℝ≥0∞, (∀ z ∈ K, f z ≤ ENNReal.ofReal M) →
      Integrable φ ((μ.restrict K).withDensity f) := by
    intro f hf
    have hfin : IsFiniteMeasure ((μ.restrict K).withDensity f) := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      calc ∫⁻ z in K, f z ∂μ ≤ ∫⁻ _ in K, ENNReal.ofReal M ∂μ := setLIntegral_mono measurable_const hf
        _ = ENNReal.ofReal M * μ K := setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμK
    exact Integrable.mono' (integrable_const Cφ) hφ.continuous.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hφC y)
  have hdens : ∀ (g v : Euc d → ℝ), Measurable g → (∀ z ∈ K, g z = v z) →
      ∫ y, φ y ∂((μ.restrict K).withDensity fun z => ENNReal.ofReal (g z)) =
        ∫ y in K, max (v y) 0 * φ y ∂μ := by
    intro g v hg hgK
    rw [integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun hKm fun y hy => ?_
    simp only [ENNReal.toReal_ofReal', smul_eq_mul, hgK y hy]
  have h1 : ∫ y, φ y ∂((μ.restrict K).withDensity f₁) = ∫ y in K, max (-u y) 0 * φ y ∂μ :=
    hdens (fun z => -uK z) (fun z => -u z) huKm.neg fun z hz => by
      simp only [huKdef, indicator_of_mem hz]
  have h2 : ∫ y, φ y ∂((μ.restrict K).withDensity f₂) = ∫ y in K, max (u y) 0 * φ y ∂μ :=
    hdens uK u huKm fun z hz => by simp only [huKdef, indicator_of_mem hz]
  -- integrability on `K` of `max(±u, 0) φ`
  have hIK : ∀ v : Euc d → ℝ, ContinuousOn v K → (∀ z ∈ K, |v z| ≤ M) →
      IntegrableOn (fun y => max (v y) 0 * φ y) K μ := by
    intro v hv hvM
    have hm : AEStronglyMeasurable (fun y => max (v y) 0 * φ y) (μ.restrict K) :=
      ((((continuous_id.max continuous_const).comp_continuousOn hv)).mul
        hφ.continuous.continuousOn).aestronglyMeasurable hKm
    have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hμK.ne
    refine Integrable.mono' (integrable_const (M * Cφ)) hm ?_
    rw [ae_restrict_iff' hKm]
    refine Eventually.of_forall fun y hy => ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ?_ (hφC y) (abs_nonneg _) hM0
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hvM y hy)) hM0
  have hdiff : (∫ y in K, max (-u y) 0 * φ y ∂μ) - ∫ y in K, max (u y) 0 * φ y ∂μ =
      -∫ y, u y * φ y ∂μ := by
    rw [← integral_sub (hIK (fun z => -u z) huK.neg fun z hz => by rw [abs_neg]; exact hMuK z hz)
      (hIK u huK hMuK)]
    have h3 : ∫ y, u y * φ y ∂μ = ∫ y in K, u y * φ y ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hφ0 y hy, mul_zero]).symm
    rw [h3, ← integral_neg]
    refine setIntegral_congr_fun hKm fun y _ => ?_
    rcases le_total 0 (u y) with h' | h'
    · rw [max_eq_right (by linarith), max_eq_left h']; ring
    · rw [max_eq_left (by linarith), max_eq_right h']; ring
  have hmain := h φ hφ hφc (hφB.trans hBO)
  rw [integral_add_measure (hIν ν₁ hν₁) (hIW f₁ hf₁b), integral_add_measure (hIν ν₂ hν₂) (hIW f₂ hf₂b),
    h1, h2]
  linarith

end ParameterizedWalk
