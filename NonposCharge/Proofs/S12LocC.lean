import NonposCharge.Proofs.S12LocB

/-!
# Theorem 12.4 (`thm:localconv`), third part: the existence of `D_∞`

`dtk S hξ t` is the conditional law of `(d_t^F)_F` given `W`, a point mass.
* `psi_eq_cpl`: two limits along `t_n` and `s_n` have the same internal metrics `ψ` under the conditionally independent coupling (Proposition 12.3).
* `exists_localLimit`: the function `D_∞`, with the property `IsLocalLimitMetric`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped NNReal ENNReal BoundedContinuousFunction

namespace NonposCharge.Proofs.Loc12
open S10Lim S10Loc S10Can S10Scl

variable {d : ℕ}

/-! ### A locally regular metric is determined by its internal metrics -/

theorem famInf_fam {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (p : Space d × Space d) : famInf D.fam p = D p := by
  obtain ⟨x, y⟩ := p
  apply le_antisymm
  · rw [← hD.isLength x y]
    refine le_iInf fun γ => ?_
    have hc : IsCompact (D.val '' range γ.1) := (isCompact_range γ.1.continuous).image hD.continuous_val
    obtain ⟨m, hsub⟩ := exists_bigPoly hc
    have hx : x ∈ (bigPoly d m).1 := hsub ⟨_, ⟨0, rfl⟩, by simp⟩
    have hy : y ∈ (bigPoly d m).1 := hsub ⟨_, ⟨1, rfl⟩, by simp⟩
    refine (iInf_le_of_le (bigPoly d m) (iInf_le_of_le hx (iInf_le _ hy))).trans ?_
    rw [hD.fam_apply]
    exact internalEDist_le_pathLength γ.1 fun t => ⟨D.val (γ.1 t), hsub ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
  · refine le_iInf fun F => le_iInf fun h1 => le_iInf fun h2 => ?_
    rw [hD.fam_apply]
    exact le_intDist D F x y

theorem famMet_of_fam {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) : famMet D.fam = D := by
  have h : famInf D.fam = D.dist := funext fun p => famInf_fam hD p
  refine ExtMetric.ext fun p => ?_
  rw [famMet_apply (h ▸ D.isExtMetric), famInf_fam hD]

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `(d_t^F)_F` as a function of the noise. -/
def dt (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (w : Noise d) : FamLSC d := ((setup₀ S).dMet ξ t w).fam

theorem measurable_dt (S : Setup K P) (hξ : 0 ≤ ξ) (t : ℝ≥0) : Measurable (dt S ξ t) := measurable_dMet_fam (setup₀ S) hξ t

/-- The conditional law of `(d_t^F)_F` given the noise. -/
def dtk (S : Setup K P) (hξ : 0 ≤ ξ) (t : ℝ≥0) : Kernel (Noise d) (FamLSC d) := Kernel.deterministic (dt S ξ t) (measurable_dt S hξ t)

instance (S : Setup K P) (hξ : 0 ≤ ξ) (t : ℝ≥0) : IsMarkovKernel (dtk S hξ t) := by unfold dtk; infer_instance

theorem lawWith_pair (S : Setup K P) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} (S' : Setup K P') (hξ : 0 ≤ ξ) (t s : ℝ≥0) :
    S'.lawWith (fun ω => ((S'.dMet ξ t ω).fam, (S'.dMet ξ s ω).fam)) = cpl (noiseLaw S) (dtk S hξ t) (dtk S hξ s) := by
  rw [S10Cmp.lawWith_eq S S' hξ t s, cpl, dtk, dtk, Kernel.deterministic_prod_deterministic, Measure.compProd_deterministic]
  rfl

theorem lawWith_one (S : Setup K P) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} (S' : Setup K P') (hξ : 0 ≤ ξ) (t : ℝ≥0) :
    S'.lawWith (fun ω => (S'.dMet ξ t ω).fam) = ⟨noiseLaw S ⊗ₘ dtk S hξ t⟩ := by
  have h := lawWith_map S' ((measurable_dMet_fam S' hξ t).prodMk (measurable_dMet_fam S' hξ t)) (g := Prod.fst) measurable_fst
  refine h.symm.trans (NoiseLaw.ext ?_)
  have h1 := congrArg NoiseLaw.toMeasure (S10Cmp.lawWith_eq S S' hξ t t)
  refine (congrArg (Measure.map (Prod.map id Prod.fst)) h1).trans ((Measure.map_map (measurable_id.prodMap measurable_fst)
    (measurable_id.prodMk ((measurable_dt S hξ t).prodMk (measurable_dt S hξ t)))).trans ?_)
  rw [dtk, Measure.compProd_deterministic]
  rfl

/-- **The conditionally independent coupling of two limits.** -/
theorem psi_eq_cpl (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) {t s : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop)
    (hs : Tendsto s atTop atTop) {κ κ' : Kernel (Noise d) (FamLSC d)} [IsMarkovKernel κ] [IsMarkovKernel κ']
    (h : Tendsto (fun n => (⟨noiseLaw S ⊗ₘ dtk S hξ.le (t n)⟩ : NoiseLaw d (FamLSC d))) atTop (𝓝 ⟨noiseLaw S ⊗ₘ κ⟩))
    (h' : Tendsto (fun n => (⟨noiseLaw S ⊗ₘ dtk S hξ.le (s n)⟩ : NoiseLaw d (FamLSC d))) atTop (𝓝 ⟨noiseLaw S ⊗ₘ κ'⟩)) :
    ∀ᵐ p ∂(cpl (noiseLaw S) κ κ').toMeasure, psi p.2.1 = psi p.2.2 := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  obtain ⟨u, N, hc⟩ := exists_isCoded S
  have := (lawSet_compact_metrizable (X := FamLSC d × FamLSC d) hc).2
  obtain ⟨m, hm, hlim⟩ := exists_diagonal
    (f := fun n m => (⟨cpl (noiseLaw S) (dtk S hξ.le (t n)) (dtk S hξ.le (s m)), cpl_mem _ _ _⟩ : lawSet (noiseLaw S) (FamLSC d × FamLSC d)))
    (g := fun n => ⟨cpl (noiseLaw S) (dtk S hξ.le (t n)) κ', cpl_mem _ _ _⟩) (l := ⟨cpl (noiseLaw S) κ κ', cpl_mem _ _ _⟩)
    (fun n => tendsto_subtype_rng.2 (tendsto_cpl_right hc h')) (tendsto_subtype_rng.2 (tendsto_cpl_left hc h))
  have hs' : Tendsto (fun n => s (m n)) atTop atTop := hs.comp (tendsto_atTop_mono hm tendsto_id)
  obtain ⟨φ, hφ, e, he, hlim'⟩ := (limitSet_compact hd hξ hq S).2.2.2.2.2 t (fun n => s (m n)) ht hs'
  have h1 : Tendsto (fun n => cpl (noiseLaw S) (dtk S hξ.le (t (φ n))) (dtk S hξ.le (s (m (φ n))))) atTop (𝓝 (e.2.2 0)) := by
    have h2 := (((continuous_apply 0).comp (continuous_snd.comp continuous_snd)).tendsto e).comp hlim'
    refine h2.congr fun n => ?_
    simp only [Setup.env, Function.comp_def, Nat.cast_zero, tsub_zero]
    exact lawWith_pair S S hξ.le _ _
  have h3 := ((continuous_subtype_val.tendsto _).comp hlim).comp hφ.tendsto_atTop
  have := isProbabilityMeasure_of_mem (cpl_mem (noiseLaw S) κ κ')
  have := isProbabilityMeasure_of_mem (mem_lawSet_of_tendsto (fun n => cpl_mem _ _ _) h1)
  have e1 : (e.2.2 0).toMeasure = (cpl (noiseLaw S) κ κ').toMeasure := limit_unique h1 h3
  rw [← e1]
  have h4 := ae_of_ae_map (aemeasurable_canon hd hξ hq S he) (all_limits_agree hd hξ hq S ⟨e, he⟩)
  filter_upwards [h4, ae_limit_law hd hξ hq S he] with p hp hr
  have hp' : famMet p.2.1 = famMet p.2.2 := hp
  rw [← hr.1.2, ← hr.2.2, hp']

/-- Limits of the laws of `(W,(d_{t_n}^F)_F)`. -/
theorem ae_regular.{v} (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {t : ℕ → ℝ≥0}
    (ht : Tendsto t atTop atTop) {ν : NoiseLaw d (FamLSC d)} (h : Tendsto (fun n => S.lawWith fun ω => (S.dMet ξ (t n) ω).fam) atTop (𝓝 ν)) :
    ∀ᵐ p ∂ν.toMeasure, IsLocallyRegular (famMet p.2) ∧ (famMet p.2).fam = psi p.2 := by
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  filter_upwards [ae_good hd K hξ hq S ht (fun n => measurable_dMet_fam S hξ.le (t n)) h (g := id) continuous_id measurable_id] with p hp
  obtain ⟨n, ω, hD, hlim⟩ := hp
  have hM := tendsto_pi_nhds.1 hlim
  exact ⟨hD.isLocallyRegular hM, S10Loc.famMet_fam (hD.isLocallyRegular hM) (hD.isOuterLimit hM)⟩

omit [NeZero d] in
/-- A metric which is a Borel function of `W` almost surely is given by a Borel function with values in the locally regular metrics. -/
theorem exists_Dinf {ν : Measure (Noise d × FamLSC d)} [IsFiniteMeasure ν] {φ : Noise d → FamLSC d} (hφ : Measurable φ)
    (h : ∀ᵐ p ∂ν, IsLocallyRegular (famMet p.2) ∧ (famMet p.2).fam = φ p.1) :
    ∃ Dinf : Noise d → ExtMetric (Space d), Measurable Dinf ∧ (∀ w, IsLocallyRegular (Dinf w)) ∧ ∀ᵐ p ∂ν, famMet p.2 = Dinf p.1 := by
  classical
  have := std (d := d)
  have hreg0 : IsLocallyRegular (pathMet (d := d) 1 0) := pathMet_isLocallyRegular 1 0
  have : Nonempty (FamLSC d) := ⟨(pathMet 1 0).fam⟩
  let G : Set (Noise d) := {w | IsLocallyRegular (famMet (φ w)) ∧ (famMet (φ w)).fam = φ w}
  have h1 : ∀ᵐ p ∂ν, p.1 ∈ G := by
    filter_upwards [h] with p hp
    have e : famMet (φ p.1) = famMet p.2 := by rw [← hp.2, famMet_of_fam hp.1]
    exact ⟨e ▸ hp.1, by rw [e]; exact hp.2⟩
  have h2 : ∀ᵐ w ∂ν.fst, w ∈ G := by
    have h3 : ∀ᵐ p ∂(ν.fst ⊗ₘ ν.condKernel), p.1 ∈ G := by rwa [ν.disintegrate ν.condKernel]
    filter_upwards [Measure.ae_ae_of_ae_compProd h3] with w hw
    exact hw.exists.choose_spec
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h2)
  have hG : ∀ w, w ∉ N → w ∈ G := fun w hw => by_contra fun h => hw (hN h)
  refine ⟨fun w => if w ∈ N then pathMet 1 0 else famMet (φ w), ?_, fun w => ?_, ?_⟩
  · refine measurable_extMetric_of_regular (fun w => ?_) ?_
    · split_ifs with hw
      · exact hreg0
      · exact (hG w hw).1
    · have e : (fun w => ExtMetric.fam (if w ∈ N then pathMet 1 0 else famMet (φ w))) = fun w => if w ∈ N then (pathMet 1 0).fam else φ w := by
        funext w; split_ifs with hw
        · rfl
        · exact (hG w hw).2
      rw [e]; exact Measurable.ite hNm measurable_const hφ
  · dsimp only; split_ifs with hw
    · exact hreg0
    · exact (hG w hw).1
  · have h4 : ∀ᵐ p ∂ν, p.1 ∉ N := by
      have : ν.fst N = 0 := hN0
      rw [Measure.fst_apply hNm] at this
      exact measure_eq_zero_iff_ae_notMem.1 this
    filter_upwards [h, h4] with p hp hw
    rw [ite_eq_right hw, ← hp.2, famMet_of_fam hp.1]

omit [NeZero d] in
/-- A law with the noise marginal `γ` as `γ ⊗ κ`. -/
theorem exists_kernel {γ : Measure (Noise d)} [IsProbabilityMeasure γ] {ν : NoiseLaw d (FamLSC d)} (h : ν ∈ lawSet γ (FamLSC d)) :
    ∃ κ : Kernel (Noise d) (FamLSC d), IsMarkovKernel κ ∧ ν = ⟨γ ⊗ₘ κ⟩ := by
  have := std (d := d)
  have : Nonempty (FamLSC d) := ⟨(pathMet 1 0).fam⟩
  have := isProbabilityMeasure_of_mem h
  refine ⟨ν.toMeasure.condKernel, inferInstance, NoiseLaw.ext ?_⟩
  have e : ν.toMeasure.fst = γ := h
  exact e ▸ (ν.toMeasure.disintegrate ν.toMeasure.condKernel).symm

/-- **Theorem 12.4**, first assertion. -/
theorem exists_localLimit (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ Dinf : Noise d → ExtMetric (Space d), IsLocalLimitMetric K ξ Dinf := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := std (d := d)
  have : Nonempty (FamLSC d) := ⟨(pathMet 1 0).fam⟩
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (by omega : 1 ≤ d) K
  have ht₀ : Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨φ, hφ, ν₀, hν₀, hlim⟩ := exists_subseq S₀ (f := fun n ω => (S₀.dMet ξ (n : ℝ≥0) ω).fam) fun n => measurable_dMet_fam S₀ hξ.le _
  have hs := ht₀.comp hφ.tendsto_atTop
  have hreg := ae_regular hd hξ hq S₀ hs hlim
  obtain ⟨κ₀, _, rfl⟩ := exists_kernel hν₀
  simp only [lawWith_one S₀ S₀ hξ.le] at hlim
  obtain ⟨f, hf, hf'⟩ := exists_function measurable_psi (psi_eq_cpl hd hξ hq S₀ hs hs hlim hlim)
  have := isProbabilityMeasure_of_mem hν₀
  obtain ⟨Dinf, h1, h2, h3⟩ := exists_Dinf (ν := noiseLaw S₀ ⊗ₘ κ₀) hf (by
    filter_upwards [hreg, hf'] with p hp hp'
    exact ⟨hp.1, hp.2.trans hp'⟩)
  refine ⟨Dinf, h1, h2, fun S t ν ht hν => ?_⟩
  have hreg' := ae_regular hd hξ hq S ht hν
  simp only [lawWith_one S₀ S hξ.le] at hν
  obtain ⟨κ, _, rfl⟩ := exists_kernel (mem_lawSet_of_tendsto (fun n => one_mem _ _) hν)
  have h4 := psi_eq_cpl hd hξ hq S₀ ht hs hν hlim
  have hfam : Measurable fun w => (Dinf w).fam := measurable_fam.comp h1
  -- both marginals of the coupling
  have e1 : (cpl (noiseLaw S₀) κ κ₀).toMeasure.map (Prod.map id Prod.fst) = noiseLaw S₀ ⊗ₘ κ := by
    rw [cpl, ← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod]
  have e2 : (cpl (noiseLaw S₀) κ κ₀).toMeasure.map (Prod.map id Prod.snd) = noiseLaw S₀ ⊗ₘ κ₀ := by
    rw [cpl, ← Measure.compProd_map measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod]
  have h5 : ∀ᵐ p ∂(cpl (noiseLaw S₀) κ κ₀).toMeasure, psi p.2.2 = (Dinf p.1).fam := by
    have h6 : ∀ᵐ p ∂noiseLaw S₀ ⊗ₘ κ₀, psi p.2 = (Dinf p.1).fam := by
      filter_upwards [hreg, h3] with p hp hp'
      rw [← hp.2, hp']
    rw [← e2] at h6
    exact ae_of_ae_map (measurable_id.prodMap measurable_snd).aemeasurable h6
  have h7 : ∀ᵐ p ∂noiseLaw S₀ ⊗ₘ κ, psi p.2 = (Dinf p.1).fam := by
    rw [← e1]
    refine (ae_map_iff (measurable_id.prodMap measurable_fst).aemeasurable
      (measurableSet_eq_fun (measurable_psi.comp measurable_snd) (hfam.comp measurable_fst))).2 ?_
    filter_upwards [h4, h5] with p hp hp'
    exact hp.trans hp'
  filter_upwards [hreg', h7] with p hp hp'
  rw [← famMet_of_fam hp.1, hp.2, hp', famMet_of_fam (h2 _)]

end NonposCharge.Proofs.Loc12
