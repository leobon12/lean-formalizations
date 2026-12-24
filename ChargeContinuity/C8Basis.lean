import ChargeContinuity.SkelCDef
import ChargeContinuity.C8Gs
import NonposCharge.Proofs.S08MeanCnd
import PositiveQMetric.S11.NoiseKeepingWN

/-!
# `StC8`, part 3: an orthonormal basis of the noise whose elements live in finitely many bands

`exists_basis`: a complete orthonormal sequence `b` of `L²(ℝ × ℝ^d)`, each `b_i` in some `𝓗_L`. `approx_event`: `NonposCharge.Proofs.Mean.approx_event` for any complete sequence (same proof).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace InnerProductSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace ChargeContinuity.C8
open Skel Skel.Sec3 NonposCharge NonposCharge.Proofs NonposCharge.Proofs.Mean

variable {d : ℕ}

theorem bandL_mono {L L' : ℕ} (h : L ≤ L') {v : WhiteNoiseIndex d} (hv : BandL L v) : BandL L' v := by
  filter_upwards [hv] with q hq h0 h1
  exact hq h0 (h1.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) h))

theorem bandL_zero (L : ℕ) : BandL L (0 : WhiteNoiseIndex d) := by
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × Space d))] with q hq _ _
  rw [hq]; rfl

theorem bandL_add {L : ℕ} {v w : WhiteNoiseIndex d} (hv : BandL L v) (hw : BandL L w) : BandL L (v + w) := by
  filter_upwards [hv, hw, Lp.coeFn_add v w] with q h1 h2 h3 h4 h5
  rw [h3, Pi.add_apply, h1 h4 h5, h2 h4 h5, add_zero]

theorem bandL_smul {L : ℕ} {v : WhiteNoiseIndex d} (hv : BandL L v) (c : ℝ) : BandL L (c • v) := by
  filter_upwards [hv, Lp.coeFn_smul c v] with q h1 h3 h4 h5
  rw [h3, Pi.smul_apply, h1 h4 h5, smul_zero]

theorem bandL_neg {L : ℕ} {v : WhiteNoiseIndex d} (hv : BandL L v) : BandL L (-v) := by
  have := bandL_smul hv (-1); rwa [neg_one_smul] at this

theorem bandL_Vb {L N : ℕ} {e : Fin N → WhiteNoiseIndex d} (he : ∀ i, BandL L (e i)) (x : GSpace N) : BandL L (Vb e x) := by
  rw [Vb_apply]
  exact Finset.sum_induction _ (BandL L) (fun _ _ => bandL_add) (bandL_zero L) fun i _ => bandL_smul (he i) _

variable (d) in
/-- the union of the `𝓗_L` -/
def bandU : Submodule ℝ (WhiteNoiseIndex d) where
  carrier := {v | ∃ L, BandL L v}
  add_mem' := by
    rintro v w ⟨L, hv⟩ ⟨L', hw⟩
    exact ⟨max L L', bandL_add (bandL_mono (le_max_left _ _) hv) (bandL_mono (le_max_right _ _) hw)⟩
  zero_mem' := ⟨0, bandL_zero 0⟩
  smul_mem' := by
    rintro c v ⟨L, hv⟩
    exact ⟨L, bandL_smul hv c⟩

theorem bandU_dense : (bandU d).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro w hw
  have h1 : ∀ L : ℕ, ∀ᵐ q : ℝ × Space d, ¬ (0 < q.1 ∧ q.1 ≤ msh L) → w q = 0 := fun L => by
    have hA : MeasurableSet {q : ℝ × Space d | ¬ (0 < q.1 ∧ q.1 ≤ msh L)} :=
      ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_le measurable_fst measurable_const)).compl
    have hr : (S11.noiseRestrict _ hA w : ℝ × Space d → ℝ) =ᵐ[volume] _ := S11.coeFn_noiseRestrict _ hA w
    have hm : S11.noiseRestrict _ hA w ∈ bandU d := ⟨L, by
      filter_upwards [hr] with q hq h2 h3
      rw [hq, indicator_of_notMem]; exact fun h => h ⟨h2, h3⟩⟩
    have h0 := (Submodule.mem_orthogonal _ w).1 hw _ hm
    rw [L2.inner_def] at h0
    have e : (fun q => ⟪(S11.noiseRestrict _ hA w : ℝ × Space d → ℝ) q, w q⟫) =ᵐ[volume] fun q => (S11.noiseRestrict _ hA w : ℝ × Space d → ℝ) q ^ 2 := by
      filter_upwards [hr] with q hq
      rw [hq]
      by_cases h : q ∈ {q : ℝ × Space d | ¬ (0 < q.1 ∧ q.1 ≤ msh L)}
      · rw [indicator_of_mem h]; simp [sq]
      · rw [indicator_of_notMem h]; simp
    rw [integral_congr_ae e, integral_eq_zero_iff_of_nonneg (fun q => sq_nonneg _) ((Lp.memLp _).integrable_sq)] at h0
    filter_upwards [h0, hr] with q h2 h3 h4
    have h5 : (S11.noiseRestrict _ hA w : ℝ × Space d → ℝ) q = 0 := by simpa using h2
    rw [h3, indicator_of_mem (show q ∈ {q : ℝ × Space d | ¬ (0 < q.1 ∧ q.1 ≤ msh L)} from h4)] at h5
    exact h5
  apply Lp.ext
  filter_upwards [ae_all_iff.2 h1, Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × Space d))] with q hq h0
  rw [h0, Pi.zero_apply]
  by_cases h2 : 0 < q.1
  · obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one h2 (show (2 : ℝ)⁻¹ < 1 by norm_num)
    exact hq L fun h => absurd h.2 (not_le.2 hL)
  · exact hq 0 fun h => h2 h.1

/-- **A complete orthonormal sequence in the union of the `𝓗_L`.** -/
theorem exists_basis (d : ℕ) : ∃ b : ℕ → WhiteNoiseIndex d, Orthonormal ℝ b ∧ (∀ x : WhiteNoiseIndex d, HasSum (fun i => ⟪x, b i⟫ • b i) x) ∧ ∀ i, ∃ L, BandL L (b i) :=
  exists_seq (bandU d) bandU_dense PositiveQMetric.Bridges.orthonormal_coordBasis

/-- the first `N` vectors -/
def fb (b : ℕ → WhiteNoiseIndex d) (N : ℕ) (i : Fin N) : WhiteNoiseIndex d := b i

variable {b : ℕ → WhiteNoiseIndex d} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- the filtration of the coordinates -/
def coordFil (b : ℕ → WhiteNoiseIndex d) (hW : IsWhiteNoise P W) : Filtration ℕ mΩ where
  seq N := MeasurableSpace.comap (xi W (fb b N)) inferInstance
  mono' N N' h := by
    have h1 : xi W (fb b N) = (fun x : GSpace N' => (WithLp.toLp 2 fun i : Fin N => x (Fin.castLE h i) : GSpace N)) ∘ xi W (fb b N') := rfl
    have h2 : Measurable fun x : GSpace N' => (WithLp.toLp 2 fun i : Fin N => x (Fin.castLE h i) : GSpace N) :=
      (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp (WithLp.measurable_ofLp 2 _))
    change MeasurableSpace.comap (xi W (fb b N)) _ ≤ _
    rw [h1, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono h2.comap_le
  le' N := (measurable_xi hW _).comap_le

theorem coord_measurable (hW : IsWhiteNoise P W) (N : ℕ) (i : Fin N) : Measurable[coordFil b hW N] (W (fb b N i)) :=
  ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin N → ℝ))).comp (comap_measurable (xi W (fb b N)))

/-- Every `W(v)` is almost surely equal to a function of the coordinates. -/
theorem noise_measurable (hb : ∀ x : WhiteNoiseIndex d, HasSum (fun i => ⟪x, b i⟫ • b i) x) (hW : IsWhiteNoise P W) (v : WhiteNoiseIndex d) : Measurable[wnsComplete (⨆ N, (coordFil b hW N : MeasurableSpace Ω)) P] (W v) := by
  let s : ℕ → WhiteNoiseIndex d := fun N => ∑ i, ⟪v, fb b N i⟫ • fb b N i
  let X : ℕ → Ω → ℝ := fun N ω => ∑ i, ⟪v, fb b N i⟫ * W (fb b N i) ω
  have hX : ∀ N, Measurable[⨆ N, (coordFil b hW N : MeasurableSpace Ω)] (X N) := fun N => by
    refine Measurable.mono ?_ (le_iSup (fun N => (coordFil b hW N : MeasurableSpace Ω)) N) le_rfl
    exact Finset.measurable_fun_sum _ fun i _ => (coord_measurable hW N i).const_mul _
  have hXm : ∀ N, Measurable (X N) := fun N => Finset.measurable_fun_sum _ fun i _ => (hW.measurable _).const_mul _
  have hs : Tendsto s atTop (𝓝 v) := by
    have h1 := (hb v).tendsto_sum_nat
    refine h1.congr fun N => ?_
    exact (Fin.sum_univ_eq_sum_range (fun i => ⟪v, b i⟫ • b i) N).symm
  have h2 : ∀ N, eLpNorm (X N - W v) 2 P = ENNReal.ofReal ‖s N - v‖ := fun N => by
    rw [← eLpNorm_W hW]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hW.sum_smul_ae (fb b N) fun i => ⟪v, fb b N i⟫, hW.sub_ae (s N) v] with ω h3 h4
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

/-- the indicator of an event of the noise is the limit in `L¹` of functions `φ_N(W(b_0), …, W(b_{N-1}))`, `0 ≤ φ_N ≤ 1`, with the same mean -/
theorem approx_event (hb : ∀ x : WhiteNoiseIndex d, HasSum (fun i => ⟪x, b i⟫ • b i) x) (hW : IsWhiteNoise P W) {E : Set Ω} (hE : MeasurableSet[noiseBlockSigma P W univ] E) :
    ∃ φ : ∀ N : ℕ, GSpace N → ℝ, (∀ N, Measurable (φ N)) ∧ (∀ N x, φ N x ∈ Icc (0 : ℝ) 1) ∧ (∀ N, ∫ ω, φ N (xi W (fb b N) ω) ∂P = (P E).toReal) ∧
      Tendsto (fun N => ∫ ω, |φ N (xi W (fb b N) ω) - E.indicator 1 ω| ∂P) atTop (𝓝 0) := by
  have := hW.isProbabilityMeasure
  -- a version of the event which is determined by the coordinates
  obtain ⟨-, B, hB, hEB⟩ := hE
  have hB' : MeasurableSet[wnsComplete (⨆ N, (coordFil b hW N : MeasurableSpace Ω)) P] B := by
    refine (Measurable.comap_le ?_ : MeasurableSpace.comap (fullNoiseRestriction W univ) MeasurableSpace.pi ≤ _) B hB
    exact @measurable_pi_iff _ _ _ (_) _ _ |>.2 fun v => noise_measurable hb hW v.1
  obtain ⟨hBm, E₀, hE₀, hBE⟩ := hB'
  have hE₀m : MeasurableSet E₀ := (iSup_le fun N => (coordFil b hW).le N) _ hE₀
  have hEE : E =ᵐ[P] E₀ := hEB.trans hBE
  set g : Ω → ℝ := E₀.indicator 1 with hg
  have hgi : Integrable g P := (integrable_const (1 : ℝ)).indicator hE₀m
  have hgm : StronglyMeasurable[⨆ N, (coordFil b hW N : MeasurableSpace Ω)] g := stronglyMeasurable_const.indicator hE₀
  have hlim := hgi.tendsto_eLpNorm_condExp hgm
  choose h hhm hh using fun N => (stronglyMeasurable_condExp (μ := P) (m := coordFil b hW N) (f := g)).measurable.exists_eq_measurable_comp (f := xi W (fb b N))
  have hae : ∀ N, (fun ω => max 0 (min 1 (h N (xi W (fb b N) ω)))) =ᵐ[P] P[g | coordFil b hW N] := fun N => by
    have h1 : 0 ≤ᵐ[P] P[g | coordFil b hW N] := condExp_nonneg (ae_of_all _ fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω)
    have h2 : P[g | coordFil b hW N] ≤ᵐ[P] P[fun _ => (1 : ℝ) | coordFil b hW N] := condExp_mono hgi (integrable_const _)
      (ae_of_all _ fun ω => indicator_le_self' (fun _ _ => zero_le_one) ω)
    rw [condExp_const ((coordFil b hW).le N)] at h2
    filter_upwards [h1, h2] with ω h3 h4
    have h5 : P[g | coordFil b hW N] ω = h N (xi W (fb b N) ω) := congrFun (hh N) ω
    rw [← h5, min_eq_right h4, max_eq_right (show (0 : ℝ) ≤ _ from h3)]
  refine ⟨fun N x => max 0 (min 1 (h N x)), fun N => measurable_const.max (measurable_const.min (hhm N)), fun N x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    fun N => ?_, ?_⟩
  · rw [integral_congr_ae (hae N), integral_condExp ((coordFil b hW).le N), hg, integral_indicator_one hE₀m, measureReal_def, measure_congr hEE]
  · have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    rw [ENNReal.toReal_zero] at h1
    refine h1.congr fun N => ?_
    rw [Function.comp_apply, eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm (integrable_condExp.sub hgi).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hae N, indicator_ae_eq_of_ae_eq_set (f := (1 : Ω → ℝ)) hEE] with ω h2 h3
    rw [h2, h3, Pi.sub_apply, Real.norm_eq_abs]

end ChargeContinuity.C8
