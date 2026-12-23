import NonposCharge.Proofs.S10LocH
import NonposCharge.Proofs.S10LocI

/-!
# Theorem 10.1 (`thm:local`), tenth part: subsequences, and (c)

`exists_subseq`: laws of `(W,X_n)` with values in a compact metrizable space have a convergent subsequence. `shift_limit`: for a limit law `μ` of `(W, (d_{t_n}^F)_F, (e^{ξTv}·d_{t_n})^F)_F)`
the law of `(W+v,M')` has the density `exp(W(v)-½‖v‖²)` with respect to the law of `(W,M)`. `local_c` is (c).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped NNReal ENNReal RealInnerProductSpace BoundedContinuousFunction

namespace NonposCharge.Proofs.S10Loc
open S10Lim (co measurable_co lawSet noiseLaw)

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem exists_subseq {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [BorelSpace X] (S : Setup K P)
    {f : ℕ → Ω → X} (hf : ∀ n, Measurable (f n)) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν ∈ lawSet (noiseLaw S) X,
      Tendsto (fun n => S.lawWith (f (φ n))) atTop (𝓝 ν) := by
  obtain ⟨u, N, h⟩ := S10Lim.exists_isCoded S
  obtain ⟨h1, h2⟩ := S10Lim.lawSet_compact_metrizable (X := X) h
  obtain ⟨ν, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq fun n => (⟨S.lawWith (f n), S10Lim.lawWith_mem S (hf n)⟩ : lawSet (noiseLaw S) X)
  exact ⟨φ, hφ, ν.1, ν.2, (continuous_subtype_val.tendsto ν).comp hlim⟩

theorem noise_shift (S : Setup K P) (v : WhiteNoiseIndex d) :
    P.map (fun ω => shiftNoise v fun u => S.W u ω) = (noiseLaw S).withDensity (cmDensity v) := whiteNoise_cameronMartin S.whiteNoise v

theorem lintegral_cmDensity (S : Setup K P) (v : WhiteNoiseIndex d) : ∫⁻ w, cmDensity v w ∂noiseLaw S = 1 := by
  have := S.isProbabilityMeasure
  have hm : Measurable fun ω => shiftNoise v fun u => S.W u ω := (measurable_shiftNoise _).comp (S10Lim.measurable_noise S)
  have h := congrArg (fun m : Measure _ => m univ) (noise_shift S v)
  beta_reduce at h
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ] at h
  exact h.symm

theorem integrable_density (S : Setup K P) (v : WhiteNoiseIndex d) :
    Integrable (fun w : Noise d => Real.exp (w v - ‖v‖ ^ 2 / 2)) (noiseLaw S) := by
  have hv : Measurable fun w : Noise d => w v := measurable_pi_apply v
  refine ⟨(Real.measurable_exp.comp (hv.sub measurable_const)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w => (Real.exp_pos _).le)]
  exact (lintegral_cmDensity S v).trans_lt ENNReal.one_lt_top

theorem isFinite_density (S : Setup K P) {X : Type*} [MeasurableSpace X] {ν : NoiseLaw d X} (hν : ν ∈ lawSet (noiseLaw S) X) (v : WhiteNoiseIndex d) :
    IsFiniteMeasure (ν.toMeasure.withDensity fun p => cmDensity v p.1) := by
  refine ⟨?_⟩
  have h1 : ν.toMeasure.map Prod.fst = noiseLaw S := hν
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← lintegral_map (measurable_cmDensity v) measurable_fst, h1, lintegral_cmDensity]
  exact ENNReal.one_lt_top

omit [NeZero d] in
theorem integral_density {X : Type*} [MeasurableSpace X] (ρ : Measure (Noise d × X)) (v : WhiteNoiseIndex d) (f : Noise d × X → ℝ) :
    ∫ p, f p ∂(ρ.withDensity fun p => cmDensity v p.1) = ∫ p, f p * Real.exp (p.1 v - ‖v‖ ^ 2 / 2) ∂ρ := by
  have hm : Measurable fun p : Noise d × X => cmDensity v p.1 := (measurable_cmDensity v).comp measurable_fst
  rw [integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun p => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change (ENNReal.ofReal _).toReal • f p = _
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

theorem map_withDensity_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {f : α → β} (hf : AEMeasurable f μ)
    {g : β → ℝ≥0∞} (hg : Measurable g) : (μ.withDensity fun a => g (f a)).map f = (μ.map f).withDensity g := by
  have h := hf.ae_eq_mk
  rw [withDensity_congr_ae (h.mono fun a ha => congrArg g ha), Measure.map_congr h,
    Measure.map_congr ((withDensity_absolutelyContinuous μ _).ae_le h)]
  exact map_withDensity_comp μ hf.measurable_mk hg

/-- The Cameron–Martin formula passes to the limit. -/
theorem shift_limit {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [BorelSpace X] (S : Setup K P)
    {f f' : ℕ → Ω → X} (hf : ∀ n, Measurable (f n)) (hf' : ∀ n, Measurable (f' n)) {μ : NoiseLaw d (X × X)} [IsFiniteMeasure μ.toMeasure]
    (h : Tendsto (fun n => S.lawWith fun ω => (f n ω, f' n ω)) atTop (𝓝 μ)) {ν : NoiseLaw d X} (hν : Tendsto (fun n => S.lawWith (f n)) atTop (𝓝 ν))
    (v : WhiteNoiseIndex d) (hcm : ∀ᶠ n in atTop, P.map (fun ω => (shiftNoise v fun u => S.W u ω, f' n ω)) =
      (S.lawWith (f n)).toMeasure.withDensity fun p => cmDensity v p.1) :
    μ.toMeasure.map (fun p => (shiftNoise v p.1, p.2.2)) = ν.toMeasure.withDensity fun p => cmDensity v p.1 := by
  have := S10Lim.secondCountable_of_compact X
  have hmem : ∀ n, S.lawWith (f n) ∈ lawSet (noiseLaw S) X := fun n => S10Lim.lawWith_mem S (hf n)
  have := isFinite_density S (S10Lim.mem_lawSet_of_tendsto hmem hν) v
  have hW := S10Lim.measurable_noise S
  have hA : Measurable fun p : Noise d × (X × X) => (shiftNoise v p.1, p.2.2) :=
    ((measurable_shiftNoise v).comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  refine ext_of_integrals fun m u Φ => ?_
  have hΦ : Measurable fun p : Noise d × X => Φ (co u p) := Φ.continuous.measurable.comp (measurable_co u)
  let Φ' : (Fin m → ℝ) × (X × X) →ᵇ ℝ := Φ.compContinuous ⟨fun q => (fun i => q.1 i + ⟪v, u i⟫, q.2.2), by fun_prop⟩
  rw [integral_map hA.aemeasurable hΦ.aestronglyMeasurable, integral_density]
  have l1 := noiseLaw_tendsto_iff.1 h m u Φ'
  have l2 := tendsto_weighted hmem hν v _ (integrable_density S v) u Φ
  refine tendsto_nhds_unique l1 (l2.congr' ?_)
  filter_upwards [hcm] with n hn
  have hB : Measurable fun ω => (shiftNoise v fun u => S.W u ω, f' n ω) := ((measurable_shiftNoise v).comp hW).prodMk (hf' n)
  rw [← integral_density, ← hn, integral_map hB.aemeasurable hΦ.aestronglyMeasurable]
  exact (integral_map (hW.prodMk ((hf n).prodMk (hf' n))).aemeasurable (Φ'.continuous.measurable.comp (measurable_co u)).aestronglyMeasurable).symm

omit [NeZero d] in
/-- The last step: `M'` is replaced by `famMet M' = w · famMet M`. -/
theorem final_step {k : ℕ} {μ : Measure (Noise d × ((Fin k → FamLSC d) × (Fin k → FamLSC d)))} [IsFiniteMeasure μ]
    {ν : Measure (Noise d × (Fin k → FamLSC d))} (hf1 : Measurable (Prod.map id Prod.fst :
      Noise d × ((Fin k → FamLSC d) × (Fin k → FamLSC d)) → Noise d × (Fin k → FamLSC d)))
    (hmarg : ν = μ.map (Prod.map id Prod.fst)) {s : Noise d → Noise d} (hs : Measurable s) {D : Noise d → ℝ≥0∞} (hD : Measurable D)
    (hshift : μ.map (fun p => (s p.1, p.2.2)) = ν.withDensity fun p => D p.1) {w : Space d → ℝ}
    (hb : ∀ᵐ p ∂μ, ∀ i, famMet (p.2.2 i) = weylMet (famMet (p.2.1 i)) w)
    (hnu : ∀ᵐ q ∂ν, ∀ i, IsLocallyRegular (famMet (q.2 i)) ∧ (famMet (q.2 i)).fam = psi (q.2 i))
    (hreg : ∀ᵐ p ∂μ, ∀ i, (weylMet (famMet (p.2.1 i)) w).fam = psi (p.2.2 i)) (hw0 : Continuous w) (hw1 : ∀ x, 0 < w x) :
    ν.map (fun p => (s p.1, fun i => weylMet (famMet (p.2 i)) w)) = (ν.map fun p => (p.1, fun i => famMet (p.2 i))).withDensity fun p => D p.1 := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  let _ := metrizableSpaceMetric (FamLSC d)
  have : PolishSpace (FamLSC d) := inferInstance
  have : Nonempty (FamLSC d) := ⟨(pathMet 1 0).fam⟩
  have hfm : AEMeasurable (fun q : Noise d × (Fin k → FamLSC d) => (q.1, fun i => famMet (q.2 i))) ν :=
    measurable_fst.aemeasurable.prodMk (aemeasurable_pi_iff.2 fun i =>
      aemeasurable_famMet ((measurable_pi_apply i).comp measurable_snd) (hnu.mono fun q hq => hq i))
  have hw : AEMeasurable (fun q : Noise d × (Fin k → FamLSC d) => (s q.1, fun i => weylMet (famMet (q.2 i)) w)) ν := by
    refine (hs.comp measurable_fst).aemeasurable.prodMk (aemeasurable_pi_iff.2 fun i => aemeasurable_of_fam ?_
      (hnu.mono fun q hq => weylMet_isLocallyRegular (hq i).1 hw0 hw1))
    let e : Noise d × ((Fin k → FamLSC d) × (Fin k → FamLSC d)) ≃ᵐ (Noise d × (Fin k → FamLSC d)) × (Fin k → FamLSC d) := MeasurableEquiv.prodAssoc.symm
    have h1 : ∀ᵐ p ∂μ.map e, psi (p.2 i) = (weylMet (famMet (p.1.2 i)) w).fam :=
      e.measurableEmbedding.ae_map_iff.2 (hreg.mono fun p hp => (hp i).symm)
    have h2 := aemeasurable_of_graph (ψ := fun b : Fin k → FamLSC d => psi (b i)) (measurable_psi.comp (measurable_pi_apply i))
      (g := fun q : Noise d × (Fin k → FamLSC d) => (weylMet (famMet (q.2 i)) w).fam) h1
    rw [Measure.map_map measurable_fst e.measurable] at h2
    rw [hmarg]
    exact h2
  have hA : Measurable fun p : Noise d × ((Fin k → FamLSC d) × (Fin k → FamLSC d)) => (s p.1, p.2.2) :=
    (hs.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have hD' : Measurable fun p : Noise d × (Fin k → ExtMetric (Space d)) => D p.1 := hD.comp measurable_fst
  rw [← map_withDensity_ae hfm hD']
  change _ = (ν.withDensity fun p => D p.1).map _
  have hfm' := hfm.mono_ac (withDensity_absolutelyContinuous ν fun p => D p.1)
  rw [← hshift] at hfm' ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hfm' hA.aemeasurable]
  rw [hmarg] at hw ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hw hf1.aemeasurable]
  exact Measure.map_congr (hb.mono fun p hp => Prod.ext rfl (funext fun i => (hp i).symm))

/-- **(c)** -/
theorem local_c (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) {k : ℕ} {t : Fin k → ℕ → ℝ≥0}
    (ht : ∀ i, Tendsto (t i) atTop atTop) {ν : NoiseLaw d (Fin k → FamLSC d)}
    (h : Tendsto (fun n => S.lawWith fun ω i => (S.dMet ξ (t i n) ω).fam) atTop (𝓝 ν)) (v : TestNoise d) :
    ν.toMeasure.map (fun p => (shiftNoise v.toL2 p.1, fun i => weylMet (famMet (p.2 i)) fun x => Real.exp (ξ * v.T K x))) =
      (ν.toMeasure.map fun p => (p.1, fun i => famMet (p.2 i))).withDensity fun p => cmDensity v.toL2 p.1 := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  let _ := metrizableSpaceMetric (FamLSC d)
  have : Nonempty (FamLSC d) := ⟨(pathMet 1 0).fam⟩
  let F : ℕ → Ω → Fin k → FamLSC d := fun n ω i => (S.dMet ξ (t i n) ω).fam
  let F' : ℕ → Ω → Fin k → FamLSC d := fun n ω i => (weylMet (S.dMet ξ (t i n) ω) fun x => Real.exp (ξ * v.T K x)).fam
  have hF : ∀ n, Measurable (F n) := fun n => measurable_pi_iff.2 fun i => measurable_dMet_fam S hξ.le (t i n)
  have hF' : ∀ n, Measurable (F' n) := fun n => measurable_pi_iff.2 fun i =>
    measurable_weyl_dMet_fam S hξ.le (t i n) (f := fun _ => TC v K) measurable_const
  obtain ⟨φ, hφ, μ, hμmem, hμ⟩ := exists_subseq S (f := fun n ω => (F n ω, F' n ω)) fun n => (hF n).prodMk (hF' n)
  have hμP := S10Lim.isProbabilityMeasure_of_mem hμmem
  have hνP : IsProbabilityMeasure ν.toMeasure := isProbabilityMeasure_of_tendsto (fun n => S.isProbabilityMeasure_lawWith (hF n).aemeasurable) h
  have hνφ : Tendsto (fun n => S.lawWith (F (φ n))) atTop (𝓝 ν) := h.comp hφ.tendsto_atTop
  have hW := S10Lim.measurable_noise S
  -- the marginal
  have hf1 : Measurable (Prod.map id Prod.fst : Noise d × ((Fin k → FamLSC d) × (Fin k → FamLSC d)) → Noise d × (Fin k → FamLSC d)) :=
    measurable_id.prodMap measurable_fst
  have hmarg : ν.toMeasure = μ.toMeasure.map (Prod.map id Prod.fst) := by
    have h1 := tendsto_map hμ (g := Prod.fst) continuous_fst measurable_fst
    have : IsFiniteMeasure (μ.toMeasure.map (Prod.map id (Prod.fst : (Fin k → FamLSC d) × (Fin k → FamLSC d) → _))) := inferInstance
    refine limit_unique (ν' := ⟨μ.toMeasure.map (Prod.map id Prod.fst)⟩) hνφ (h1.congr fun n => NoiseLaw.ext ?_)
    exact Measure.map_map hf1 (hW.prodMk ((hF _).prodMk (hF' _)))
  -- the shift
  have hshift := shift_limit S (fun n => hF (φ n)) (fun n => hF' (φ n)) hμ hνφ v.toL2 (by
    obtain ⟨s, hs⟩ := v.exists_scale
    have h1 : ∀ᶠ n in atTop, ∀ i, s.toNNReal + 1 ≤ t i (φ n) :=
      eventually_all.2 fun i => ((ht i).comp hφ.tendsto_atTop).eventually (eventually_ge_atTop _)
    filter_upwards [h1] with n hn
    refine cm_fam S hξ.le v (t := fun i => t i (φ n)) (fun i => lt_of_lt_of_le (by positivity) (hn i)) fun i p hp => hs p (hp.trans ?_)
    refine Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ?_)
    have h2 : ((s.toNNReal + 1 : ℝ≥0) : ℝ) ≤ t i (φ n) := by exact_mod_cast hn i
    push_cast at h2
    linarith [Real.le_coe_toNNReal s])
  -- the weights
  obtain ⟨hb, hb'⟩ : (∀ᵐ p ∂μ.toMeasure, ∀ i, famMet (p.2.2 i) = weylMet (famMet (p.2.1 i)) fun x => Real.exp (ξ * v.T K x)) ∧
      ∀ᵐ p ∂μ.toMeasure, ∀ i, IsOuterLimit (famMet (p.2.2 i)) (p.2.2 i) := by
    let g : (Fin k → FamLSC d) × (Fin k → FamLSC d) → Fin k → C(Space d, ℝ) × FamLSC d × FamLSC d := fun q i => (TC v K, q.1 i, q.2 i)
    have hg : Continuous g := by fun_prop
    have hgm : Measurable g := by fun_prop
    have h1 := tendsto_map hμ hg hgm
    have h2 := local_b hd hξ hq S (t := fun i n => t i (φ n)) (fun i => (ht i).comp hφ.tendsto_atTop) (f := fun _ _ _ => TC v K)
      (fun _ _ => measurable_const) (ν := ⟨μ.toMeasure.map (Prod.map id g)⟩) (h1.congr fun n => NoiseLaw.ext
        (Measure.map_map (measurable_id.prodMap hgm) (hW.prodMk ((hF _).prodMk (hF' _)))))
    have h3 := ae_of_ae_map (measurable_id.prodMap hgm).aemeasurable h2
    exact ⟨h3.mono fun p hp i => (hp i).2.1, h3.mono fun p hp i => (hp i).2.2⟩
  have ha := local_a hd hξ hq S ht h
  have hnu : ∀ᵐ q ∂ν.toMeasure, ∀ i, IsLocallyRegular (famMet (q.2 i)) ∧ (famMet (q.2 i)).fam = psi (q.2 i) :=
    ha.mono fun q hq i => ⟨(hq i).2.1, famMet_fam (hq i).2.1 (hq i).2.2⟩
  have hreg : ∀ᵐ p ∂μ.toMeasure, ∀ i, (weylMet (famMet (p.2.1 i)) fun x => Real.exp (ξ * v.T K x)).fam = psi (p.2.2 i) := by
    rw [hmarg] at ha
    filter_upwards [ae_of_ae_map hf1.aemeasurable ha, hb, hb'] with p h1 h2 h3 i
    have h4 := weylMet_isLocallyRegular (h1 i).2.1 (ew_cont (ξ • TC v K)) (ew_pos (ξ • TC v K))
    have h5 : famMet (p.2.2 i) = weylMet (famMet (p.2.1 i)) (ew (ξ • TC v K)) := h2 i
    rw [← h2 i]
    exact famMet_fam (h5 ▸ h4) (h3 i)
  exact final_step hf1 hmarg (measurable_shiftNoise _) (measurable_cmDensity _) hshift hb hnu hreg
    (Real.continuous_exp.comp ((v.continuous_T K).const_mul ξ)) fun x => Real.exp_pos _

end NonposCharge.Proofs.S10Loc
