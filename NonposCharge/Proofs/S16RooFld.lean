import NonposCharge.Defs.S16
import NonposCharge.Proofs.S14StrNoise
import NonposCharge.Proofs.S16PolExp
import PositiveQMetric.Bridges.F0.CoordinateRealizationCanonical
import PositiveQMetric.S14.BridgedSrcPinId

/-!
# The large-scale correction `G` has uniform exponential moments

`sv01_11_correction_gaussianTail` gives the tail of `sup_V |G|` with constants which may depend on the setup. Every setup is compared here with one setup on the coordinate space `(ℕ → ℝ, stdP)`,
so one constant serves for all setups, in all universes.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric PositiveQMetric.S01 PositiveQMetric.Bridges HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S16Roo

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- Setups with a.s. equal noises, one of them pulled back by a measure preserving map `T`, have a.s. equal corrections `G`. -/
theorem G_comp_ae_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {T : Ω → Ω'} (hT : MeasurePreserving T P P')
    (S : Setup K P) (S' : Setup K P') (h : ∀ f, (fun ω => S'.W f (T ω)) =ᵐ[P] S.W f) : ∀ᵐ ω ∂P, S'.G (T ω) = S.G ω := by
  have hq := hT.quasiMeasurePreserving
  have h1 : (fun ω => S'.Hfine (T ω)) =ᵐ[P] S.Hfine := by
    refine S14.distribution_ae_eq_of_pairings fun φ => ?_
    filter_upwards [hq.ae (S'.fine.ae_pairing φ), h (fineVector K ⟨1, zero_lt_one⟩ φ), S.fine.ae_pairing φ] with ω e1 e2 e3
    exact e1.trans (e2.trans e3.symm)
  have h2 : IsCoarseVersion P S.W K fun x ω => S'.g (T ω) x := by
    refine ⟨fun ω => (S'.g (T ω)).continuous, fun x => (S'.coarse.measurable x).comp hT.measurable, fun x => ?_⟩
    filter_upwards [hq.ae (S'.coarse.ae_eq x), h (coarseVector K ⟨1, zero_lt_one⟩ x)] with ω e1 e2
    exact e1.trans e2
  filter_upwards [h1, h2.ae_eq_forall S.coarse] with ω e1 e2
  have e2 : S'.g (T ω) = S.g ω := ContinuousMap.ext e2
  simp only [Setup.G, Setup.sphereConst, fineCoarseSum, e1, e2]

/-- `sup_V |G|` has all exponential moments, with one constant for all setups. -/
theorem exists_G_moment (hd : 3 ≤ d) (K : NoiseKernel d) {V : Set (Space d)} (hV : IsCompact V) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∃ N : Ω → ℝ, Measurable N ∧
      (∀ᵐ ω ∂P, ∀ x ∈ V, |S.G ω x| ≤ N ω) ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (q * N ω)) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨S', hS'⟩ := Setup.exists_setup (isWhiteNoise_coordLim (orthonormal_coordBasis (d := d)) hasCoordExpansion_coordBasis) K
  have := S'.isProbabilityMeasure
  obtain ⟨c, C, hc, hC, h⟩ := sv01_11_correction_gaussianTail (by omega) S'.whiteNoise S'.isPrePinned S'.coarse hV
  obtain ⟨C', hC', hm⟩ := exists_exp_moment_sq hc (show 0 < C + 1 by linarith) hq
  set N : (ℕ → ℝ) → ℝ := fun ω => compactCoarseSup (fun x ω => S'.g ω x) S'.coarse.continuous V hV ω + |S'.sphereConst ω| with hN
  have hNm : Measurable N := (measurable_compactCoarseSup _ S'.coarse.continuous S'.coarse.measurable V hV).add
    ((measurable_sphereAvg_left 1 0).comp (S'.fine.measurable.add (Measurable.ofCont S'.measurable_g))).abs
  have hNG : ∀ ω, ∀ x ∈ V, |S'.G ω x| ≤ N ω := fun ω x hx => by
    have : CompactSpace V := isCompact_iff_compactSpace.1 hV
    have h1 : |S'.g ω x| ≤ compactCoarseSup (fun x ω => S'.g ω x) S'.coarse.continuous V hV ω :=
      ContinuousMap.norm_coe_le_norm (⟨fun x : V => S'.g ω x.1, (S'.coarse.continuous ω).comp continuous_subtype_val⟩ : C(_, ℝ)) ⟨x, hx⟩
    exact (abs_sub _ _).trans (add_le_add h1 le_rfl)
  have hN' := hm hNm fun v hv => (h v hv).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le))
  refine ⟨C', hC', fun {Ω _ P} S => ?_⟩
  have hT : MeasurePreserving (fun ω i => S.W (coordBasis d i) ω) P GaussianLQG.stdP :=
    ⟨measurable_pi_iff.2 fun i => S.whiteNoise.measurable _, (Lit.whiteNoise_orthonormal_hasLaw S.whiteNoise orthonormal_coordBasis).map_eq⟩
  refine ⟨fun ω => N fun i => S.W (coordBasis d i) ω, hNm.comp hT.measurable, ?_, ?_⟩
  · filter_upwards [G_comp_ae_eq hT S S' fun f => by rw [hS']; exact ae_coordLim_eq S.whiteNoise hasCoordExpansion_coordBasis f] with ω e x hx
    rw [← e]; exact hNG _ x hx
  · rwa [hT.lintegral_comp (f := fun y => ENNReal.ofReal (Real.exp (q * N y))) ((hNm.const_mul q).exp.ennreal_ofReal)]

end NonposCharge.Proofs.S16Roo
