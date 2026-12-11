import GMCTilings.Limit.Coupling

/-!
# (1.5) of Theorem 1.1: the conditional law given the field (T7, completion of the proof)

The law given the field is the mixture of the law given the field and the configuration. By the mixture inequality, `d^Pr(∫ κ dQ, ν) ≤ θ + Q(d^Pr(κ, ν) ≥ θ)`, and Fubini turns convergence in joint probability into convergence in probability of the conditional probabilities. `tendstoZeroInProb_bind`
is the general form, used again for the step paths.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric Limit

variable {d : ℕ}

section Cone

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} {G : Set (Config (Euc d))}

/-- The walk as a kernel. -/
noncomputable def trajKer (d : ℕ) (γ : ℝ) (G : Set (Config (Euc d))) (p : DistRd d × Config (Euc d)) : Measure (ℕ → Euc d) :=
  (walkKer d γ G p).map Prod.fst

instance (p : DistRd d × Config (Euc d)) : IsFiniteMeasure (trajKer d γ G p) := by
  unfold trajKer; infer_instance

/-- The interpolated walk law as a kernel. -/
noncomputable def interpKer (d : ℕ) (γ : ℝ) (G : Set (Config (Euc d))) (t₀ : ℝ≥0) (p : DistRd d × Config (Euc d)) : Measure (PathSpace d) :=
  (trajKer d γ G p).map (interpPath t₀)

instance (t₀ : ℝ≥0) (p : DistRd d × Config (Euc d)) : IsFiniteMeasure (interpKer d γ G t₀ p) := by
  unfold interpKer; infer_instance

namespace ConeData

variable (D : ConeData d γ P h G)

include D

lemma measurable_trajKer : Measurable (trajKer d γ G) :=
  (Measure.measurable_map _ measurable_fst).comp D.measurable_walkKer

lemma measurable_interpKer (t₀ : ℝ≥0) : Measurable (interpKer d γ G t₀) :=
  (Measure.measurable_map _ (measurable_interpPath t₀)).comp D.measurable_trajKer

lemma trajKer_of_mem {N : Config (Euc d)} (hN : N ∈ G) (f : DistRd d) : trajKer d γ G (f, N) = walkTrajLaw (nuclei N) := by
  classical
  have hae := D.aemeasurable_speed hN (gmc (alpha d γ) f)
  have hpair : AEMeasurable (fun x => (x, speedSeq (gmc (alpha d γ) f) (nuclei N) x)) (walkTrajLaw (nuclei N)) :=
    aemeasurable_id.prodMk hae
  simp only [trajKer, walkKer, hN, ite_true, walkSpeedLaw]
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair]
  exact Measure.map_id

lemma interpKer_of_mem {N : Config (Euc d)} (hN : N ∈ G) (f : DistRd d) (t₀ : ℝ≥0) :
    interpKer d γ G t₀ (f, N) = interpWalkLaw (nuclei N) t₀ := by
  rw [interpKer, D.trajKer_of_mem hN]
  rfl

/-- **The mixture step, with Fubini.** If the bad events of the conditional laws given `(h, N)` lie in measurable joint events of vanishing probability, then the mixtures over `N` converge in probability over `h`. -/
theorem tendstoZeroInProb_bind {E : Type*} [MeasurableSpace E] [PseudoEMetricSpace E] [OpensMeasurableSpace E] {pts : ℝ → Ω → Config (Euc d)}
    (hcox : ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P) {κ : ℝ → Config (Euc d) → Measure E} {K : Ω → Measure E}
    (hK : ∀ᵐ ω ∂P, IsProbabilityMeasure (K ω))
    (hκ : ∀ ε, 0 < ε → ∀ᵐ ω ∂P, AEMeasurable (κ ε) (pppLaw (poissonIntensity γ ε (h ω))))
    (hκ1 : ∀ ε, 0 < ε → ∀ᵐ ω ∂P, ∀ᵐ N ∂pppLaw (poissonIntensity γ ε (h ω)), κ ε N univ ≤ 1)
    (hB : ∀ θ : ℝ, 0 < θ → ∃ B : ℝ → Set (DistRd d × Config (Euc d)), (∀ ε, MeasurableSet (B ε)) ∧
      (∀ ε, 0 < ε → ∀ᵐ ω ∂P, ∀ᵐ N ∂pppLaw (poissonIntensity γ ε (h ω)), ENNReal.ofReal θ ≤ levyProkhorovEDist (κ ε N) (K ω) → (h ω, N) ∈ B ε) ∧
      Tendsto (fun ε => P {ω | (h ω, pts ε ω) ∈ B ε}) (𝓝[>] 0) (𝓝 0)) :
    TendstoZeroInProb P fun ε ω => levyProkhorovEDist ((pppLaw (poissonIntensity γ ε (h ω))).bind (κ ε)) (K ω) := by
  classical
  intro η hη
  have hθ : 0 < η / 2 := by positivity
  obtain ⟨B, hBm, hBsub, hBlim⟩ := hB (η / 2) hθ
  set x := ENNReal.ofReal (η / 2) with hx
  have hxpos : 0 < x := ENNReal.ofReal_pos.2 hθ
  have hlim : Tendsto (fun ε => P {ω | (h ω, pts ε ω) ∈ B ε} / x) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.div_const hBlim (Or.inr hxpos.ne')
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  have hk : Measurable fun f : DistRd d => pppLaw (poissonIntensity γ ε f) := D.measurable_pppLaw_smul _ ENNReal.ofReal_ne_top γ
  have hp : ∀ f : DistRd d, IsProbabilityMeasure (pppLaw (poissonIntensity γ ε f)) := fun f => D.pppLaw_prob _ ENNReal.ofReal_ne_top f γ
  let W : DistRd d → ℝ≥0∞ := fun f => pppLaw (poissonIntensity γ ε f) (Prod.mk f ⁻¹' B ε)
  have hWm : Measurable W := by
    let κ' : Kernel (DistRd d) (Config (Euc d)) := ⟨fun f => pppLaw (poissonIntensity γ ε f), hk⟩
    have : IsMarkovKernel κ' := ⟨hp⟩
    exact Kernel.measurable_kernel_prodMk_left (κ := κ') (hBm ε)
  have hint : ∫⁻ ω, W (h ω) ∂P = P {ω | (h ω, pts ε ω) ∈ B ε} := by
    have hc := hcox ε hε'
    have hg : Measurable ((B ε).indicator (1 : DistRd d × Config (Euc d) → ℝ≥0∞)) := measurable_one.indicator (hBm ε)
    have hdis := hc.lintegral_eq D.cone.measurable hk hp hg
    have hin : ∀ ω, ∫⁻ N', (B ε).indicator 1 (h ω, N') ∂pppLaw (poissonIntensity γ ε (h ω)) = W (h ω) := fun ω => by
      have : (fun N' => (B ε).indicator (1 : DistRd d × Config (Euc d) → ℝ≥0∞) (h ω, N')) = (Prod.mk (h ω) ⁻¹' B ε).indicator 1 := rfl
      rw [this, lintegral_indicator_one (measurable_prodMk_left (hBm ε))]
    simp_rw [hin] at hdis
    rw [← hdis]
    have hpm : Measurable fun ω => (h ω, pts ε ω) := D.cone.measurable.prodMk hc.measurable
    exact lintegral_indicator_one (hpm (hBm ε))
  rw [← hint]
  refine le_trans (measure_mono_ae ?_) (meas_ge_le_lintegral_div (hWm.comp D.cone.measurable).aemeasurable hxpos.ne' ENNReal.ofReal_ne_top)
  filter_upwards [hK, hκ ε hε', hκ1 ε hε', hBsub ε hε'] with ω h1 h2 h3 h4 hmem
  by_contra hcon
  have hlt : W (h ω) < x := not_le.1 hcon
  have hq : pppLaw (poissonIntensity γ ε (h ω)) {N | x ≤ levyProkhorovEDist (κ ε N) (K ω)} ≤ W (h ω) :=
    measure_mono_ae (h4.mono fun N hN hNmem => hN hNmem)
  have := hp (h ω)
  have hbd := Limit.levyProkhorovEDist_bind_le h2 h3 (K ω) (η := x) (q := W (h ω)) hq
  have hsum : x + x = ENNReal.ofReal η := by
    rw [hx, ← ENNReal.ofReal_add hθ.le hθ.le]
    congr 1
    ring
  have hmem' : ENNReal.ofReal η ≤ levyProkhorovEDist ((pppLaw (poissonIntensity γ ε (h ω))).bind (κ ε)) (K ω) := hmem
  have hlt2 : x + W (h ω) < ENNReal.ofReal η := by
    rw [← hsum]
    exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hlt
  exact absurd (hmem'.trans hbd) (not_le.2 hlt2)

/-- A version of the joint event `θ ≤ d^Pr(K_ε(N), K_h)`. -/
theorem exists_interp_event {pts : ℝ → Ω → Config (Euc d)} (hcox : ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P) {θ : ℝ} (hθ : 0 < θ) :
    ∃ B : ℝ → Set (DistRd d × Config (Euc d)), (∀ ε, MeasurableSet (B ε)) ∧
      (∀ ε, 0 < ε → ∀ᵐ ω ∂P, ∀ᵐ N ∂pppLaw (poissonIntensity γ ε (h ω)),
        ENNReal.ofReal θ ≤ levyProkhorovEDist (interpWalkLaw (nuclei N) (stepTime d γ (normalizer d γ (P.map h)) ε)) (lbmLaw (gmc (alpha d γ) (h ω))) → (h ω, N) ∈ B ε) ∧
      Tendsto (fun ε => P {ω | (h ω, pts ε ω) ∈ B ε}) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨L₁, hL₁m, hL₁f, hL₁⟩ := D.exists_lbmVersion
  set t := fun ε => stepTime d γ (normalizer d γ (P.map h)) ε with ht
  refine ⟨fun ε => {q | ENNReal.ofReal θ ≤ levyProkhorovEDist (interpKer d γ G (t ε) q) (L₁ q.1)}, fun ε => ?_, fun ε hε => ?_, ?_⟩
  · exact measurableSet_le measurable_const (measurable_levyProkhorovEDist (D.measurable_interpKer _) (hL₁m.comp measurable_fst)
      (fun _ => inferInstance) fun _ => hL₁f _)
  · filter_upwards [D.good_full, hL₁] with ω h1 h2
    have hGN : ∀ᵐ N ∂pppLaw (poissonIntensity γ ε (h ω)), N ∈ G :=
      measure_eq_zero_iff_ae_notMem.1 (h1 ε⁻¹ (inv_pos.2 hε)) |>.mono fun _ hN => not_not.1 hN
    filter_upwards [hGN] with N hN hmem
    change ENNReal.ofReal θ ≤ levyProkhorovEDist (interpKer d γ G (t ε) (h ω, N)) (L₁ (h ω))
    rw [D.interpKer_of_mem hN, h2]
    exact hmem
  · have hmain := D.tendstoZeroInProb_interp hcox θ hθ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmain (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine measure_mono_ae ?_
    filter_upwards [D.ae_pts_mem hε (hcox ε hε), hL₁] with ω h1 h2 hmem
    have hmem' : ENNReal.ofReal θ ≤ levyProkhorovEDist (interpKer d γ G (t ε) (h ω, pts ε ω)) (L₁ (h ω)) := hmem
    rw [D.interpKer_of_mem h1, h2] at hmem'
    exact hmem'

/-- **(1.5) of Theorem 1.1**, clause (c). -/
theorem tendstoZeroInProb_annealed {pts : ℝ → Ω → Config (Euc d)} (hcox : ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P) :
    TendstoZeroInProb P fun ε ω => levyProkhorovEDist (annealedWalkLaw (poissonIntensity γ ε (h ω)) (stepTime d γ (normalizer d γ (P.map h)) ε)) (lbmLaw (gmc (alpha d γ) (h ω))) := by
  have hGN : ∀ ε, 0 < ε → ∀ᵐ ω ∂P, ∀ᵐ N ∂pppLaw (poissonIntensity γ ε (h ω)), N ∈ G := fun ε hε => by
    filter_upwards [D.good_full] with ω h1
    exact measure_eq_zero_iff_ae_notMem.1 (h1 ε⁻¹ (inv_pos.2 hε)) |>.mono fun _ hN => not_not.1 hN
  refine D.tendstoZeroInProb_bind hcox (ae_of_all _ fun ω => by unfold lbmLaw; infer_instance) (fun ε hε => ?_) (fun ε hε => ?_) fun θ hθ => D.exists_interp_event hcox hθ
  · filter_upwards [hGN ε hε] with ω hω
    have hm : Measurable fun N : Config (Euc d) => interpKer d γ G (stepTime d γ (normalizer d γ (P.map h)) ε) (h ω, N) :=
      (D.measurable_interpKer _).comp measurable_prodMk_left
    refine hm.aemeasurable.congr ?_
    filter_upwards [hω] with N hN
    exact D.interpKer_of_mem hN _ _
  · filter_upwards [hGN ε hε] with ω hω
    filter_upwards [hω] with N hN
    have := (D.isWalkLaw hN).prob
    rw [interpWalkLaw, Measure.map_apply (measurable_interpPath _) MeasurableSet.univ, preimage_univ, measure_univ]

end ConeData

end Cone

end GMCTilings
