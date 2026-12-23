import NonposCharge.Proofs.S08MeanSpl
import NonposCharge.Proofs.S08MeanDer
import PositiveQMetric.Bridges.F0.CoordinateRealizationBasis
import Mathlib.Probability.Martingale.Convergence

/-!
# Proposition 8.5 (`prop:conc`), part 11: events of the noise

`approx_event`: the indicator of an event of the noise is the limit in `L¹` of functions `φ_N(W(e_1), …, W(e_N))` with values in `[0,1]` and mean `P[ℰ]`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs.Mean

variable {d : ℕ}

/-- the first `N` vectors of an orthonormal basis -/
def eb (d N : ℕ) (i : Fin N) : WhiteNoiseIndex d := PositiveQMetric.Bridges.coordBasis d i

theorem orthonormal_eb (N : ℕ) : Orthonormal ℝ (eb d N) := PositiveQMetric.Bridges.orthonormal_coordBasis.comp _ Fin.val_injective

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

theorem eLpNorm_W (hW : IsWhiteNoise P W) (f : WhiteNoiseIndex d) : eLpNorm (W f) 2 P = ENNReal.ofReal ‖f‖ := by
  have := hW.isProbabilityMeasure
  have h1 : ∫ ω, W f ω ^ 2 ∂P = ‖f‖ ^ 2 := by
    rw [← hW.variance_eq f, variance_eq_integral (hW.measurable f).aemeasurable, hW.integral_eq_zero]; simp
  have h2 : eLpNorm (W f) 2 P ^ 2 = ENNReal.ofReal ‖f‖ ^ 2 := by
    rw [eLpNorm_two_sq, ← ofReal_integral_eq_lintegral_ofReal (hW.memLp f 2 ENNReal.ofNat_ne_top).integrable_sq (ae_of_all _ fun ω => sq_nonneg _), h1,
      ENNReal.ofReal_pow (norm_nonneg _)]
  exact (ENNReal.pow_right_strictMono two_ne_zero).injective h2

/-- the filtration of the coordinates -/
def coordFil (hW : IsWhiteNoise P W) : Filtration ℕ mΩ where
  seq N := MeasurableSpace.comap (xi W (eb d N)) inferInstance
  mono' N N' h := by
    have h1 : xi W (eb d N) = (fun x : GSpace N' => (WithLp.toLp 2 fun i : Fin N => x (Fin.castLE h i) : GSpace N)) ∘ xi W (eb d N') := rfl
    have h2 : Measurable fun x : GSpace N' => (WithLp.toLp 2 fun i : Fin N => x (Fin.castLE h i) : GSpace N) :=
      (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp (WithLp.measurable_ofLp 2 _))
    change MeasurableSpace.comap (xi W (eb d N)) _ ≤ _
    rw [h1, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono h2.comap_le
  le' N := (measurable_xi hW _).comap_le

theorem coord_measurable (hW : IsWhiteNoise P W) (N : ℕ) (i : Fin N) : Measurable[coordFil hW N] (W (eb d N i)) :=
  ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin N → ℝ))).comp (comap_measurable (xi W (eb d N)))

/-- Every `W(v)` is almost surely equal to a function of the coordinates. -/
theorem noise_measurable (hW : IsWhiteNoise P W) (v : WhiteNoiseIndex d) : Measurable[wnsComplete (⨆ N, (coordFil hW N : MeasurableSpace Ω)) P] (W v) := by
  let s : ℕ → WhiteNoiseIndex d := fun N => ∑ i, ⟪v, eb d N i⟫ • eb d N i
  let X : ℕ → Ω → ℝ := fun N ω => ∑ i, ⟪v, eb d N i⟫ * W (eb d N i) ω
  have hX : ∀ N, Measurable[⨆ N, (coordFil hW N : MeasurableSpace Ω)] (X N) := fun N => by
    refine Measurable.mono ?_ (le_iSup (fun N => (coordFil hW N : MeasurableSpace Ω)) N) le_rfl
    exact Finset.measurable_fun_sum _ fun i _ => (coord_measurable hW N i).const_mul _
  have hXm : ∀ N, Measurable (X N) := fun N => Finset.measurable_fun_sum _ fun i _ => (hW.measurable _).const_mul _
  have hs : Tendsto s atTop (𝓝 v) := by
    have h1 := (PositiveQMetric.Bridges.hasSum_coordBasis v).tendsto_sum_nat
    refine h1.congr fun N => ?_
    exact (Fin.sum_univ_eq_sum_range (fun i => ⟪v, PositiveQMetric.Bridges.coordBasis d i⟫ • PositiveQMetric.Bridges.coordBasis d i) N).symm
  have h2 : ∀ N, eLpNorm (X N - W v) 2 P = ENNReal.ofReal ‖s N - v‖ := fun N => by
    rw [← eLpNorm_W hW]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hW.sum_smul_ae (eb d N) fun i => ⟪v, eb d N i⟫, hW.sub_ae (s N) v] with ω h3 h4
    rw [h4, Pi.sub_apply]
    exact congrArg (· - W v ω) h3.symm
  have h3 : Tendsto (fun N => eLpNorm (X N - W v) 2 P) atTop (𝓝 0) := by
    simp only [h2]
    have := (hs.sub_const v).norm
    rw [sub_self, norm_zero] at this
    simpa using ENNReal.tendsto_ofReal this
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun N => (hXm N).aestronglyMeasurable) (hW.measurable v).aestronglyMeasurable h3).exists_seq_tendsto_ae
  refine measurable_wnsComplete_of_ae_eq (hW.measurable v) (Y := fun ω => limsup (fun k => X (ns k) ω) atTop) (@Measurable.limsup _ _ (_) _ _ _ _ _ _ _ fun k => hX (ns k)) ?_
  filter_upwards [hns] with ω hω
  exact hω.limsup_eq.symm

theorem approx_event (hW : IsWhiteNoise P W) {E : Set Ω} (hE : MeasurableSet[noiseBlockSigma P W univ] E) :
    ∃ φ : ∀ N : ℕ, GSpace N → ℝ, (∀ N, Measurable (φ N)) ∧ (∀ N x, φ N x ∈ Icc (0 : ℝ) 1) ∧ (∀ N, ∫ ω, φ N (xi W (eb d N) ω) ∂P = (P E).toReal) ∧
      Tendsto (fun N => ∫ ω, |φ N (xi W (eb d N) ω) - E.indicator 1 ω| ∂P) atTop (𝓝 0) := by
  have := hW.isProbabilityMeasure
  -- a version of the event which is determined by the coordinates
  obtain ⟨-, B, hB, hEB⟩ := hE
  have hB' : MeasurableSet[wnsComplete (⨆ N, (coordFil hW N : MeasurableSpace Ω)) P] B := by
    refine (Measurable.comap_le ?_ : MeasurableSpace.comap (fullNoiseRestriction W univ) MeasurableSpace.pi ≤ _) B hB
    exact @measurable_pi_iff _ _ _ (_) _ _ |>.2 fun v => noise_measurable hW v.1
  obtain ⟨hBm, E₀, hE₀, hBE⟩ := hB'
  have hE₀m : MeasurableSet E₀ := (iSup_le fun N => (coordFil hW).le N) _ hE₀
  have hEE : E =ᵐ[P] E₀ := hEB.trans hBE
  set g : Ω → ℝ := E₀.indicator 1 with hg
  have hgi : Integrable g P := (integrable_const (1 : ℝ)).indicator hE₀m
  have hgm : StronglyMeasurable[⨆ N, (coordFil hW N : MeasurableSpace Ω)] g := stronglyMeasurable_const.indicator hE₀
  have hlim := hgi.tendsto_eLpNorm_condExp hgm
  choose h hhm hh using fun N => (stronglyMeasurable_condExp (μ := P) (m := coordFil hW N) (f := g)).measurable.exists_eq_measurable_comp (f := xi W (eb d N))
  have hae : ∀ N, (fun ω => max 0 (min 1 (h N (xi W (eb d N) ω)))) =ᵐ[P] P[g | coordFil hW N] := fun N => by
    have h1 : 0 ≤ᵐ[P] P[g | coordFil hW N] := condExp_nonneg (ae_of_all _ fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω)
    have h2 : P[g | coordFil hW N] ≤ᵐ[P] P[fun _ => (1 : ℝ) | coordFil hW N] := condExp_mono hgi (integrable_const _)
      (ae_of_all _ fun ω => indicator_le_self' (fun _ _ => zero_le_one) ω)
    rw [condExp_const ((coordFil hW).le N)] at h2
    filter_upwards [h1, h2] with ω h3 h4
    have h5 : P[g | coordFil hW N] ω = h N (xi W (eb d N) ω) := congrFun (hh N) ω
    rw [← h5, min_eq_right h4, max_eq_right (show (0 : ℝ) ≤ _ from h3)]
  refine ⟨fun N x => max 0 (min 1 (h N x)), fun N => measurable_const.max (measurable_const.min (hhm N)), fun N x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    fun N => ?_, ?_⟩
  · rw [integral_congr_ae (hae N), integral_condExp ((coordFil hW).le N), hg, integral_indicator_one hE₀m, measureReal_def, measure_congr hEE]
  · have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    rw [ENNReal.toReal_zero] at h1
    refine h1.congr fun N => ?_
    rw [Function.comp_apply, eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm (integrable_condExp.sub hgi).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hae N, indicator_ae_eq_of_ae_eq_set (f := (1 : Ω → ℝ)) hEE] with ω h2 h3
    rw [h2, h3, Pi.sub_apply, Real.norm_eq_abs]

end NonposCharge.Proofs.Mean
