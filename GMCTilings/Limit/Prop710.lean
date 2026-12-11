import GMCTilings.Limit.ClockCompare

/-!
# Proposition 7.10: natural-clock conditional convergence (T7)

`natKer` is the natural-clock law as a measurable kernel of the field and the configuration; `Ψ` is its `d^Pr` distance to the LBM law, measurable by Lemma 7.11.A(d). For almost every field, the Poisson rain of Lemma 7.9 realizes the processes at
intensities `m_n` on one space and, by `tendsto_natWalkLaw`, `Ψ → 0` almost surely along it. Since `Ψ` depends on one intensity at a time, this gives convergence in probability at each intensity, and Fubini ends the proof (T7, Steps 0–3 and Remark 7.10.B).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric Limit

variable {d : ℕ}

instance (S : Set (Euc d)) : IsFiniteMeasure (walkTrajLaw S) := by
  classical
  unfold walkTrajLaw
  split_ifs with h
  · have := h.choose_spec.prob
    infer_instance
  · infer_instance

instance : Nonempty (PathSpace d) := ⟨⟨ContinuousMap.const _ 0⟩⟩

/-- The map from the walk, its speed ratios and the marks to the natural-clock path. -/
noncomputable def natTheta (q : ((ℕ → Euc d) × (ℕ → ℝ≥0∞)) × (ℕ → ℝ)) : PathSpace d :=
  natPath (jumpTimes fun j => 2 * (q.1.2 j).toReal * q.2 j) q.1.1

lemma measurable_natTheta : Measurable (natTheta (d := d)) := by
  have h1 : Measurable fun q : ((ℕ → Euc d) × (ℕ → ℝ≥0∞)) × (ℕ → ℝ) => fun j => 2 * (q.1.2 j).toReal * q.2 j := by
    refine measurable_pi_iff.2 fun j => ?_
    have ha : Measurable fun q : ((ℕ → Euc d) × (ℕ → ℝ≥0∞)) × (ℕ → ℝ) => (q.1.2 j).toReal :=
      ENNReal.measurable_toReal.comp ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))
    exact (measurable_const.mul ha).mul ((measurable_pi_apply j).comp measurable_snd)
  exact measurable_natPath.comp ((measurable_jumpTimes.comp h1).prodMk (measurable_fst.comp measurable_fst))

section Cone

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} {G : Set (Config (Euc d))}

instance (p : DistRd d × Config (Euc d)) : IsFiniteMeasure (walkKer d γ G p) := by
  classical
  unfold walkKer walkSpeedLaw
  split_ifs <;> infer_instance

/-- The natural-clock law as a kernel. -/
noncomputable def natKer (d : ℕ) (γ : ℝ) (G : Set (Config (Euc d))) (p : DistRd d × Config (Euc d)) : Measure (PathSpace d) :=
  ((walkKer d γ G p).prod expIid).map natTheta

instance (p : DistRd d × Config (Euc d)) : IsFiniteMeasure (natKer d γ G p) := by
  unfold natKer
  infer_instance

namespace ConeData

variable (D : ConeData d γ P h G)

include D

lemma measurable_natKer : Measurable (natKer d γ G) :=
  (Measure.measurable_map _ measurable_natTheta).comp (measurable_prod_const D.measurable_walkKer expIid)

lemma natKer_of_mem {N : Config (Euc d)} (hN : N ∈ G) (f : DistRd d) :
    natKer d γ G (f, N) = natWalkLaw (gmc (alpha d γ) f) (nuclei N) := by
  classical
  have hL := D.isWalkLaw hN
  have := hL.prob
  set ν := gmc (alpha d γ) f
  have hae := D.aemeasurable_speed hN ν
  have hpair : AEMeasurable (fun x => (x, speedSeq ν (nuclei N) x)) (walkTrajLaw (nuclei N)) := aemeasurable_id.prodMk hae
  simp only [natKer, walkKer, hN, ite_true, walkSpeedLaw, natWalkLaw, natLaw]
  rw [map_prod_eq_of_aemeasurable hpair expIid]
  have hm : AEMeasurable (Prod.map (fun x => (x, speedSeq ν (nuclei N) x)) id : (ℕ → Euc d) × (ℕ → ℝ) → _)
      ((walkTrajLaw (nuclei N)).prod expIid) :=
    (hpair.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable
  rw [AEMeasurable.map_map_of_aemeasurable measurable_natTheta.aemeasurable hm]
  rfl

/-- A measurable version of the LBM kernel, with finite values. -/
lemma exists_lbmVersion : ∃ L₁ : DistRd d → Measure (PathSpace d), Measurable L₁ ∧ (∀ f, IsFiniteMeasure (L₁ f)) ∧
    ∀ᵐ ω ∂P, L₁ (h ω) = lbmLaw (gmc (alpha d γ) (h ω)) := by
  classical
  have hL := D.inputs.clock.aemeasurable_lbmLaw d γ D.range Ω _ P inferInstance h D.cone
  have hm := hL.measurable_mk
  set L₀ := hL.mk _ with hL₀
  have hA : MeasurableSet {f : DistRd d | L₀ f univ ≤ 1} :=
    measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hm) measurable_const
  refine ⟨fun f => if L₀ f univ ≤ 1 then L₀ f else 0, Measurable.ite hA hm measurable_const, fun f => ?_, ?_⟩
  · by_cases hf : L₀ f univ ≤ 1
    · simp only [hf, ite_true]
      exact ⟨hf.trans_lt ENNReal.one_lt_top⟩
    · simp only [hf, ite_false]
      infer_instance
  · have h1 : ∀ᵐ ω ∂P, lbmLaw (gmc (alpha d γ) (h ω)) = L₀ (h ω) := ae_of_ae_map D.cone.measurable.aemeasurable hL.ae_eq_mk
    filter_upwards [h1] with ω hω
    rw [← hω]
    have hone : lbmLaw (gmc (alpha d γ) (h ω)) univ ≤ 1 := by
      have : IsProbabilityMeasure (lbmLaw (gmc (alpha d γ) (h ω))) := by
        unfold lbmLaw; infer_instance
      rw [measure_univ]
    simp [hone]

/-- The clock inputs at almost every field. -/
lemma ae_clockAt : ∀ᵐ ω ∂P, ClockAt (gmc (alpha d γ) (h ω)) := by
  have hγ := D.range
  filter_upwards [D.inputs.clock.aemeasurable_lbmPath d γ hγ Ω _ P inferInstance h D.cone,
    D.inputs.clock.full_support d γ hγ Ω _ P inferInstance h D.cone,
    D.inputs.clock.target_eq d γ hγ Ω _ P inferInstance h D.cone] with ω h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The sequences of configurations produced by the Poisson rain at a fixed field: good, with retained tilings around every ball. -/
structure IsRainPath (G : Set (Config (Euc d))) (ν : Measure (Euc d)) (R : ℕ → Config (Euc d)) : Prop where
  good : ∀ n, R n ∈ G ∧ GoodChain ν (nuclei (R n))
  retained : ∀ R₀ : ℕ, 1 ≤ R₀ → ∃ (n₀ : ℕ) (T : ℕ → OrthogonalTiling d),
    IsTilingSequenceFor T (Metric.ball 0 (R₀ + 1)) ∧ (∀ n, Finite (T n).V) ∧ ShapeCondition T ∧
    ∀ n, IsCompletePatch (nuclei (R (n₀ + n))) (T n) (Metric.ball 0 R₀) (Metric.ball 0 (R₀ + 1))

/-- **From the rain to convergence in probability** (T7, Proposition 7.10, Steps 1–3). A measurable functional of the field and the configuration that tends to `0` along the rain, for almost every field, tends to `0` in probability under the joint law at each
intensity: the coupling across intensities is only a device. -/
theorem tendstoZeroInProb_of_rain {Φ : DistRd d × Config (Euc d) → ℝ≥0∞} (hΦ : Measurable Φ)
    (hrain : ∀ᵐ ω ∂P, ∀ R : ℕ → Config (Euc d), IsRainPath G (gmc (alpha d γ) (h ω)) R → Tendsto (fun n => Φ (h ω, R n)) atTop (𝓝 0))
    {pts : ℝ → Ω → Config (Euc d)} (hcox : ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P) :
    TendstoZeroInProb P fun ε ω => Φ (h ω, pts ε ω) := by
  classical
  intro η hη
  set η' := ENNReal.ofReal η with hη'
  have hη'pos : 0 < η' := ENNReal.ofReal_pos.2 hη
  let C : Set (DistRd d × Config (Euc d)) := {q | η' ≤ Φ q}
  have hC : MeasurableSet C := measurableSet_le measurable_const hΦ
  refine tendsto_iff_seq_tendsto.2 fun u hu => ?_
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hu.eventually self_mem_nhdsWithin)
  refine (tendsto_add_atTop_iff_nat n₀).1 ?_
  set v : ℕ → ℝ := fun n => u (n + n₀) with hv
  have hvpos : ∀ n, 0 < v n := fun n => hn₀ _ (Nat.le_add_left _ _)
  have hvlim : Tendsto v atTop (𝓝[>] 0) := hu.comp (tendsto_add_atTop_nat n₀)
  let m : ℕ → ℝ := fun n => (v n)⁻¹
  have hmpos : ∀ n, 0 < m n := fun n => inv_pos.2 (hvpos n)
  have hmlim : Tendsto m atTop atTop := tendsto_inv_nhdsGT_zero.comp hvlim
  -- each probability as an integral over the field
  let W : ℕ → DistRd d → ℝ≥0∞ := fun n f => pppLaw (poissonIntensity γ (v n) f) (Prod.mk f ⁻¹' C)
  have hker : ∀ n, Measurable fun f : DistRd d => pppLaw (poissonIntensity γ (v n) f) := fun n =>
    D.measurable_pppLaw_smul _ ENNReal.ofReal_ne_top γ
  have hprob : ∀ n (f : DistRd d), IsProbabilityMeasure (pppLaw (poissonIntensity γ (v n) f)) := fun n f =>
    D.pppLaw_prob _ ENNReal.ofReal_ne_top f γ
  have hWm : ∀ n, Measurable (W n) := fun n => by
    let κ : Kernel (DistRd d) (Config (Euc d)) := ⟨fun f => pppLaw (poissonIntensity γ (v n) f), hker n⟩
    have : IsMarkovKernel κ := ⟨hprob n⟩
    exact Kernel.measurable_kernel_prodMk_left (κ := κ) hC
  have hrep : ∀ n, P {ω | η' ≤ Φ (h ω, pts (v n) ω)} = ∫⁻ ω, W n (h ω) ∂P := by
    intro n
    have hc := hcox (v n) (hvpos n)
    have hg : Measurable (C.indicator (1 : DistRd d × Config (Euc d) → ℝ≥0∞)) := measurable_one.indicator hC
    have hdis := hc.lintegral_eq D.cone.measurable (hker n) (hprob n) hg
    have hin : ∀ ω, ∫⁻ N', C.indicator 1 (h ω, N') ∂pppLaw (poissonIntensity γ (v n) (h ω)) = W n (h ω) := fun ω => by
      have : (fun N' => C.indicator (1 : DistRd d × Config (Euc d) → ℝ≥0∞) (h ω, N')) = (Prod.mk (h ω) ⁻¹' C).indicator 1 := rfl
      rw [this, lintegral_indicator_one (measurable_prodMk_left hC)]
    simp_rw [hin] at hdis
    rw [← hdis]
    have hpm : Measurable fun ω => (h ω, pts (v n) ω) := D.cone.measurable.prodMk hc.measurable
    have hsetm : MeasurableSet ((fun ω => (h ω, pts (v n) ω)) ⁻¹' C) := hpm hC
    exact (lintegral_indicator_one hsetm).symm
  -- the integrand tends to `0` for almost every field
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n => W n (h ω)) atTop (𝓝 0) := by
    have hgc : ∀ᵐ ω ∂P, ∀ n, ∀ᵐ N ∂pppLaw (poissonIntensity γ (v n) (h ω)), N ∈ G ∧ GoodChain (gmc (alpha d γ) (h ω)) (nuclei N) :=
      ae_all_iff.2 fun n => D.ae_ae_goodChain hcox (hvpos n)
    filter_upwards [D.hmass, hgc, hrain] with ω h1 h4 h5
    set f := h ω with hf
    obtain ⟨Ω', mΩ', P', hP', R, hRm, hRlaw, hret⟩ :=
      D.inputs.retained D.range.three_le (gmc γ f) (gmc (alpha d γ) f) h1 m hmpos hmlim
    have hSect : MeasurableSet (Prod.mk f ⁻¹' C) := measurable_prodMk_left hC
    have hrw : ∀ n, W n f = P' (R n ⁻¹' (Prod.mk f ⁻¹' C)) := fun n => by
      change pppLaw (ENNReal.ofReal (m n) • gmc γ f) _ = _
      rw [← hRlaw n, Measure.map_apply (hRm n) hSect]
    simp_rw [hrw]
    refine tendsto_measure_of_ae_eventually (fun n => hRm n hSect) ?_
    have hgw : ∀ᵐ w ∂P', ∀ n, R n w ∈ G ∧ GoodChain (gmc (alpha d γ) f) (nuclei (R n w)) := by
      refine ae_all_iff.2 fun n => ?_
      have := h4 n
      change ∀ᵐ N ∂pppLaw (ENNReal.ofReal (m n) • gmc γ f), _ at this
      rw [← hRlaw n] at this
      exact ae_of_ae_map (hRm n).aemeasurable this
    filter_upwards [hret, hgw] with w hw1 hw2
    have hlim := h5 (fun n => R n w) ⟨hw2, hw1⟩
    rw [ENNReal.tendsto_nhds_zero] at hlim
    obtain ⟨c, hc0, hcη⟩ := exists_between hη'pos
    filter_upwards [hlim c hc0] with n hn hmem
    exact absurd ((show η' ≤ Φ (f, R n w) from hmem).trans hn) (not_le.2 hcη)
  have hdct : Tendsto (fun n => ∫⁻ ω, W n (h ω) ∂P) atTop (𝓝 (∫⁻ _, 0 ∂P)) :=
    tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => (hWm n).comp D.cone.measurable)
      (fun n => ae_of_all _ fun ω => by
        have := hprob n (h ω)
        exact prob_le_one) (by simp) hae
  rw [lintegral_zero] at hdct
  exact hdct.congr fun n => (hrep n).symm

/-- **Proposition 7.10.** -/
theorem tendstoZeroInProb_nat {pts : ℝ → Ω → Config (Euc d)} (hcox : ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P) :
    TendstoZeroInProb P fun ε ω => levyProkhorovEDist (natWalkLaw (gmc (alpha d γ) (h ω)) (nuclei (pts ε ω))) (lbmLaw (gmc (alpha d γ) (h ω))) := by
  classical
  obtain ⟨L₁, hL₁m, hL₁f, hL₁⟩ := D.exists_lbmVersion
  have hΦ : Measurable fun q : DistRd d × Config (Euc d) => levyProkhorovEDist (natKer d γ G q) (L₁ q.1) :=
    measurable_levyProkhorovEDist D.measurable_natKer (hL₁m.comp measurable_fst) (fun _ => inferInstance) fun _ => hL₁f _
  have hrain : ∀ᵐ ω ∂P, ∀ R : ℕ → Config (Euc d), IsRainPath G (gmc (alpha d γ) (h ω)) R →
      Tendsto (fun n => levyProkhorovEDist (natKer d γ G (h ω, R n)) (L₁ (h ω))) atTop (𝓝 0) := by
    filter_upwards [D.hmass, D.ae_clockAt, hL₁] with ω h1 h2 h3 R hR
    have hlim := tendsto_natWalkLaw D.hd2 h1 h2 (S := fun n => nuclei (R n)) (fun n => (hR.good n).2) hR.retained
    refine hlim.congr fun n => ?_
    rw [D.natKer_of_mem (hR.good n).1, h3]
  have hmain := D.tendstoZeroInProb_of_rain hΦ hrain hcox
  intro η hη
  refine (hmain η hη).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine measure_congr ?_
  filter_upwards [D.ae_pts_mem hε (hcox ε hε), hL₁] with ω h1 h2
  refine propext ?_
  rw [D.natKer_of_mem h1, h2]

end ConeData

end Cone

end GMCTilings
