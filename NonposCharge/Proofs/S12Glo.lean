import NonposCharge.Proofs.S12GloC
import NonposCharge.Proofs.S12Con
import NonposCharge.Proofs.S12Cnf

/-!
# Theorem 12.10 (`thm:global`), convergence: `global_convergence`

Along a subsequence of a given sequence of times all limits of `(d_t^F)_F` are almost surely in `𝒦(D_∞(W))` (`exists_limit_subseq`). For each outcome in the good events of Theorem 10.1 the weights are treated by
`exists_weyl_limit`, and the confinement by `exists_approx_limit`. `tendsto_of_outcomes` gives the convergence in probability.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs
namespace Glo12
open S10Loc S10Lim

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem measurable_G (S : Setup K P) : Measurable S.G := S.measurable_Gp .sphere

/-- The good events for a sequence of times. -/
theorem exists_good_events (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop) {δ : ℝ≥0∞}
    (hδ : 0 < δ) : ∃ G : ℕ → Set Ω, (∀ n, P (G n)ᶜ ≤ δ) ∧ ∀ (ω : Ω) (φ : ℕ → ℕ), StrictMono φ → (∀ n, ω ∈ G (φ n)) → Good fun n => S.dMet ξ (t (φ n)) ω := by
  obtain ⟨Lc, Λ, hLc, h⟩ := goodEvt_prob.{0} hd K hξ hq
  obtain ⟨J₀, v, h⟩ := h δ hδ.ne'
  exact ⟨fun n => goodEvt S ξ Lc Λ J₀ v (t n), fun n => h S (t n), fun ω φ hφ hω =>
    good_of_mem hd hξ hLc S (ht.comp hφ.tendsto_atTop) (ω := fun _ => ω) hω⟩

/-- The events of the confinement: for each of countably many conditions from some index on. -/
theorem exists_confine_events (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop) {δ : ℝ≥0∞}
    (hδ : 0 < δ) : ∃ G : ℕ → Set Ω, (∀ n, P (G n)ᶜ ≤ δ) ∧ ∀ (ω : Ω) (φ : ℕ → ℕ), StrictMono φ → (∀ n, ω ∈ G (φ n)) →
      ∀ R A k : ℕ, ∃ m : ℕ, ∀ᶠ n in atTop, ω ∈ S.confineEvent ξ (t (φ n)) R A (1 / ((k : ℝ) + 1)) m := by
  obtain ⟨η, hη, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hδ.ne' (ℕ × ℕ × ℕ)
  have h1 : ∀ i : ℕ × ℕ × ℕ, ∃ (m N : ℕ), ∀ n, N ≤ n → P (S.confineEvent ξ (t n) i.1 i.2.1 (1 / ((i.2.2 : ℝ) + 1)) m)ᶜ ≤ η i := fun i => by
    obtain ⟨m, hm⟩ := Cnf12.confinement_bound hd hξ hq S i.1 i.2.1 (Nat.one_div_pos_of_nat (α := ℝ) (n := i.2.2)) (hη i)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (hm m le_rfl))
    exact ⟨m, N, hN⟩
  choose m N hmN using h1
  refine ⟨fun n => ⋂ i : ℕ × ℕ × ℕ, {ω | N i ≤ n → ω ∈ S.confineEvent ξ (t n) i.1 i.2.1 (1 / ((i.2.2 : ℝ) + 1)) (m i)}, fun n => ?_, fun ω φ hφ hω R A k => ?_⟩
  · rw [compl_iInter]
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun i => ?_).trans hsum.le)
    by_cases hi : N i ≤ n
    · refine (measure_mono fun ω hω h => ?_).trans (hmN i n hi)
      exact hω fun _ => h
    · have : {ω | N i ≤ n → ω ∈ S.confineEvent ξ (t n) i.1 i.2.1 (1 / ((i.2.2 : ℝ) + 1)) (m i)}ᶜ = ∅ := by
        rw [compl_empty_iff]; exact eq_univ_of_forall fun ω h => absurd h hi
      rw [this, measure_empty]; exact bot_le
  · refine ⟨m (R, A, k), ?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (N (R, A, k)))] with n hn
    exact mem_iInter.1 (hω n) (R, A, k) hn

/-! ### Weights -/

omit [NeZero d] in
theorem ew_smul (ξ : ℝ) (f : C(Space d, ℝ)) : ew (ξ • f) = fun x => Real.exp (ξ * f x) := rfl

omit [NeZero d] in
theorem weyl_weyl {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (ξ : ℝ) (g f : C(Space d, ℝ)) :
    weylMet (weylMet D fun x => Real.exp (ξ * f x)) (fun x => Real.exp (ξ * g x)) = weylMet D (ew (ξ • (g + f))) := by
  rw [← ew_smul ξ f, ← ew_smul ξ g, weylMet_weylMet hD (ew_cont _) (ew_pos _) (ew_cont _) (ew_pos _)]
  congr 1
  funext x
  simp only [ew, ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul, ← Real.exp_add, mul_add]

theorem dTilde_eq (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (ω : Ω) : S.dTilde ξ t ω = weylMet (S.dMet ξ t ω) (ew (ξ • S.G ω)) := by
  rw [Cnf12.dTilde_eq_weylMet]; simp only [one_mul]; rfl

theorem weyl_dTilde (S : Setup K P) (ξ : ℝ) (g : C(Space d, ℝ)) (t : ℝ≥0) (ω : Ω) :
    weylMet (S.dTilde ξ t ω) (fun x => Real.exp (ξ * g x)) = weylMet (S.dMet ξ t ω) (ew (ξ • (g + S.G ω))) := by
  rw [dTilde_eq, ew_smul]; exact weyl_weyl (Apx.dMet_isLocallyRegular S ξ t ω) ξ g (S.G ω)

variable {Dinf : Noise d → ExtMetric (Space d)}

theorem weyl_metD (hDinf : IsLocalLimitMetric K ξ Dinf) (S : Setup K P) (g : C(Space d, ℝ)) (ω : Ω) :
    weylMet (S.metD ξ Dinf ω) (fun x => Real.exp (ξ * g x)) = weylMet (Dinf fun v => S.W v ω) (ew (ξ • (g + S.G ω))) :=
  weyl_weyl (hDinf.regular _) ξ g (S.G ω)

theorem aemeasurable_weyl_Dinf (hξ : 0 < ξ) (hDinf : IsLocalLimitMetric K ξ Dinf) (S : Setup K P) {f : Ω → C(Space d, ℝ)} (hf : Measurable f) :
    AEMeasurable (fun ω => weylMet (Dinf fun v => S.W v ω) (ew (ξ • f ω))) P :=
  Win.aemeasurable_tilt hξ.le hf.aemeasurable (hDinf.measurable.comp (measurable_noise S)).aemeasurable (Eventually.of_forall fun _ => hDinf.regular _)

theorem measurable_weyl_fam (hξ : 0 < ξ) (S : Setup K P) (t : ℝ≥0) {f : Ω → C(Space d, ℝ)} (hf : Measurable f) :
    Measurable fun ω => (weylMet (S.dMet ξ t ω) (ew (ξ • f ω))).fam := measurable_weyl_dMet_fam S hξ.le t hf

theorem weyl_Dinf_regular (hDinf : IsLocalLimitMetric K ξ Dinf) (S : Setup K P) (f : C(Space d, ℝ)) (ω : Ω) :
    IsLocallyRegular (weylMet (Dinf fun v => S.W v ω) (ew (ξ • f))) := weylMet_isLocallyRegular (hDinf.regular _) (ew_cont _) (ew_pos _)

/-! ### Part (b) -/

theorem part_b (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hDinf : IsLocalLimitMetric K ξ Dinf) (S : Setup K P) (m : MetricSpace (FamLSC d))
    (hm : m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace) (g : C(Space d, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℝ≥0 => P {ω | ε ≤ @Metric.infDist _ m.toPseudoMetricSpace (weylMet (S.dTilde ξ t ω) fun x => Real.exp (ξ * g x)).fam
      (sandwichSet (weylMet (S.metD ξ Dinf ω) fun x => Real.exp (ξ * g x)))}) atTop (𝓝 0) := by
  have := S.isProbabilityMeasure
  have := compactSpace_famLSC (d := d)
  simp only [weyl_dTilde, weyl_metD hDinf]
  have hf : Measurable fun ω => g + S.G ω := measurable_const.add (measurable_G S)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, hφ, hcl⟩ := exists_limit_subseq hd hξ hq hDinf S hns
  have ht := hns.comp hφ.tendsto_atTop
  refine ⟨φ, tendsto_of_outcomes (fun n => aemeasurable_dist_sandwich m hm (aemeasurable_weyl_Dinf hξ hDinf S hf) (fun ω => weyl_Dinf_regular hDinf S _ ω)
    (measurable_weyl_fam hξ S (ns (φ n)) hf).aemeasurable) (fun n ω => @Metric.infDist_nonneg _ m.toPseudoMetricSpace _ _) (fun δ hδ => ?_) hε⟩
  obtain ⟨G, hG, hgood⟩ := exists_good_events hd hξ hq S ht hδ
  refine ⟨G, hG, hcl.mono fun ω hω χ hχ hωG => ?_⟩
  obtain ⟨ψ, -, M', hM', hlim⟩ := exists_weyl_limit (hgood ω χ hχ hωG) (hDinf.regular fun v => S.W v ω)
    (fun χ' M hχ' hM => hω (fun n => χ (χ' n)) M (hχ.comp hχ') hM) (ξ • (g + S.G ω))
  exact ⟨ψ, tendsto_infDist_compatible m hm hlim hM'⟩

/-! ### Part (a) -/

theorem ae_lsc_metD (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hDinf : IsLocalLimitMetric K ξ Dinf) (S : Setup K P) :
    ∀ᵐ ω ∂P, LowerSemicontinuous fun p : Space d × Space d => S.metD ξ Dinf ω p := by
  obtain ⟨h1, h2, h3⟩ := contact_property (K := K) hd hξ hq
  filter_upwards [h1 Dinf hDinf S] with ω hω
  exact h3 _ (weyl_Dinf_regular hDinf S (S.G ω) ω) (h2 _ (hDinf.regular _) hω _ (ew_cont (ξ • S.G ω)) (ew_pos (ξ • S.G ω)))

theorem hullE_dTilde (hξ : 0 < ξ) (S : Setup K P) (t : ℝ≥0) (ω : Ω) : hullE (S.dTilde ξ t ω).fam = S.approx ξ t ω := by
  have h : (fun p : Space d × Space d => S.dTilde ξ t ω p) = fun p => S.approx ξ t ω p := funext fun p => S.dTilde_apply hξ t ω p
  refine Appendix.EpigraphFun.ext fun p => ?_
  rw [hullE_fam (Cnf12.dTilde_isLocallyRegular S ξ t ω) (h ▸ (S.approx ξ t ω).2), S.dTilde_apply hξ]

theorem part_a (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hDinf : IsLocalLimitMetric K ξ Dinf) (S : Setup K P) :
    TendstoInProb P (fun t : ℝ≥0 => S.approx ξ t) atTop fun ω => hullE (S.metD ξ Dinf ω).fam := by
  have := S.isProbabilityMeasure
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  have := secondCountable_of_compact (LSC d)
  let _ : MeasurableSpace (LSC d) := borel _
  have : BorelSpace (LSC d) := ⟨rfl⟩
  let _ : MetricSpace (LSC d) := metrizableSpaceMetric (LSC d)
  have hY : AEMeasurable (fun ω => hullE (S.metD ξ Dinf ω).fam) P :=
    (measurable_hullE.comp measurable_fam).comp_aemeasurable (aemeasurable_weyl_Dinf hξ hDinf S (measurable_G S))
  have hX : ∀ t, Measurable (S.approx ξ t) := fun t => by
    have h := measurable_hullE.comp (measurable_weyl_fam hξ S t (measurable_G S))
    refine (congrArg Measurable (funext fun ω => ?_)).mp h
    change hullE (weylMet (S.dMet ξ t ω) (ew (ξ • S.G ω))).fam = _
    rw [← dTilde_eq, hullE_dTilde hξ]
  refine (tendstoInProb_iff P _ _ _).2 (tendstoInMeasure_iff_dist.2 fun ε hε => tendsto_of_subseq_tendsto fun ns hns => ?_)
  obtain ⟨φ, hφ, hcl⟩ := exists_limit_subseq hd hξ hq hDinf S hns
  have ht := hns.comp hφ.tendsto_atTop
  refine ⟨φ, tendsto_of_outcomes (fun n => (hX (ns (φ n))).aemeasurable.dist hY) (fun n ω => dist_nonneg) (fun δ hδ => ?_) hε⟩
  obtain ⟨G, hG, hgood⟩ := exists_good_events hd hξ hq S ht (ENNReal.half_pos hδ.ne')
  obtain ⟨G', hG', hconf⟩ := exists_confine_events hd hξ hq S ht (ENNReal.half_pos hδ.ne')
  refine ⟨fun n => G n ∩ G' n, fun n => ?_, ?_⟩
  · rw [compl_inter]
    exact (measure_union_le _ _).trans ((add_le_add (hG n) (hG' n)).trans_eq (ENNReal.add_halves δ))
  filter_upwards [hcl, ae_lsc_metD hd hξ hq hDinf S] with ω hω hlsc χ hχ hωG
  obtain ⟨ψ, hψ, M', hM', hlim⟩ := exists_weyl_limit (hgood ω χ hχ fun n => (hωG n).1) (hDinf.regular fun v => S.W v ω)
    (fun χ' M hχ' hM => hω (fun n => χ (χ' n)) M (hχ.comp hχ') hM) (ξ • S.G ω)
  have hreg : IsLocallyRegular (S.metD ξ Dinf ω) := weyl_Dinf_regular hDinf S (S.G ω) ω
  have hlim' : Tendsto (fun n => (S.dTilde ξ (ns (φ (χ (ψ n)))) ω).fam) atTop (𝓝 M') := by
    simp only [dTilde_eq]; exact hlim
  obtain ⟨θ, -, h⟩ := exists_approx_limit (D := fun n => S.dTilde ξ (ns (φ (χ (ψ n)))) ω) (fun n => Cnf12.dTilde_isLocallyRegular S ξ _ ω) hreg hlim' hM'
    (fun R A k => by
      obtain ⟨m, hm⟩ := hconf ω χ hχ (fun n => (hωG n).2) R A k
      exact ⟨m, (hψ.tendsto_atTop.eventually hm).mono fun n hn => hn⟩)
    (X := fun n => S.approx ξ (ns (φ (χ (ψ n)))) ω) (Y := hullE (S.metD ξ Dinf ω).fam) (fun n p => (S.dTilde_apply hξ _ ω p).symm) fun p => hullE_fam hreg hlsc p
  exact ⟨fun n => ψ (θ n), tendsto_iff_dist_tendsto_zero.1 h⟩

end Glo12

open Glo12

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- **Theorem 12.10** (`thm:global`), convergence. -/
theorem global_convergence (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (Dinf : Noise d → ExtMetric (Space d))
    (hDinf : IsLocalLimitMetric K ξ Dinf) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    (∃ Y : Ω → LSC d, (∀ᵐ ω ∂P, ∀ p : Space d × Space d, Y ω p = S.metD ξ Dinf ω p) ∧ TendstoInProb P (fun t : ℝ≥0 => S.approx ξ t) atTop Y) ∧
    ∀ m : MetricSpace (FamLSC d), m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace →
      ∀ g : Space d → ℝ, Continuous g → ∀ ε : ℝ, 0 < ε →
        Tendsto (fun t : ℝ≥0 => P {ω | ε ≤ @Metric.infDist _ m.toPseudoMetricSpace (weylMet (S.dTilde ξ t ω) fun x => Real.exp (ξ * g x)).fam
          (sandwichSet (weylMet (S.metD ξ Dinf ω) fun x => Real.exp (ξ * g x)))}) atTop (𝓝 0) :=
  ⟨⟨fun ω => hullE (S.metD ξ Dinf ω).fam,
      (ae_lsc_metD hd hξ hq hDinf S).mono fun ω hω p => hullE_fam (weyl_Dinf_regular hDinf S (S.G ω) ω) hω p, part_a hd hξ hq hDinf S⟩,
    fun m hm g hg _ hε => part_b hd hξ hq hDinf S m hm ⟨g, hg⟩ hε⟩

end NonposCharge.Proofs
