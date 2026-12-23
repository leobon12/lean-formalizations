import NonposCharge.Proofs.S10LocC
import NonposCharge.Proofs.S10LocE
import NonposCharge.Proofs.S10LimD
import NonposCharge.Proofs.S09LocP

/-!
# Theorem 10.1 (`thm:local`), sixth part: from outcomes to laws

`ae_limit`: if `(W,X_n)` converges in law, and `X_n` is restricted to events with probability at least `1-ε`, then up to `ε` every point of the limit law is a limit of values `X_{n_k}(ω_k)` with `ω_k` in the
events. This replaces the representation theorem of Skorokhod in the text. `local_a`, `local_b` are the first properties in (a), and (b).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped NNReal ENNReal BoundedContinuousFunction

namespace NonposCharge.Proofs.S10Loc

section General

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [TopologicalSpace E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [MetrizableSpace E]

theorem compl_limit_le {X : ℕ → Ω → E} (hX : ∀ n, Measurable (X n)) {m : Measure E} [IsProbabilityMeasure m]
    (h : ∀ φ : E →ᵇ ℝ, Tendsto (fun n => ∫ ω, φ (X n ω) ∂P) atTop (𝓝 (∫ x, φ x ∂m))) {G : ℕ → Set Ω} {ε : ℝ≥0∞} (hG : ∀ n, P (G n)ᶜ ≤ ε) :
    m {x | ¬ ∃ (n : ℕ → ℕ) (ω : ℕ → Ω), (∀ k, k ≤ n k) ∧ (∀ k, ω k ∈ G (n k)) ∧ Tendsto (fun k => X (n k) (ω k)) atTop (𝓝 x)} ≤ ε := by
  let _ := metrizableSpaceMetric E
  let μ : ℕ → ProbabilityMeasure E := fun n => ⟨P.map (X n), (Measure.isProbabilityMeasure_map_iff (hX n).aemeasurable).2 inferInstance⟩
  have hlim : Tendsto μ atTop (𝓝 (⟨m, inferInstance⟩ : ProbabilityMeasure E)) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun φ => (h φ).congr fun n => ?_
    exact (integral_map (hX n).aemeasurable φ.continuous.measurable.aestronglyMeasurable).symm
  let C : ℕ → Set E := fun N => closure (⋃ n ≥ N, X n '' G n)
  have hC : ∀ N, m (C N)ᶜ ≤ ε := fun N => by
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim isClosed_closure.isOpen_compl).trans ?_
    have h1 : ∀ᶠ n in atTop, (μ n : Measure E) (C N)ᶜ ≤ ε := by
      filter_upwards [eventually_ge_atTop N] with n hn
      change P.map (X n) (C N)ᶜ ≤ ε
      rw [Measure.map_apply (hX n) isClosed_closure.isOpen_compl.measurableSet]
      have h2 : X n ⁻¹' (C N)ᶜ ⊆ (G n)ᶜ := fun ω (hω : X n ω ∉ C N) hg => hω (subset_closure (mem_iUnion₂.2 ⟨n, hn, ω, hg, rfl⟩))
      exact (measure_mono h2).trans (hG n)
    exact (liminf_le_liminf h1).trans_eq (liminf_const (f := atTop) ε)
  have hmono : Monotone fun N => (C N)ᶜ := fun N N' hN => compl_subset_compl.2
    (closure_mono (biUnion_subset_biUnion_left fun n (hn : N' ≤ n) => hN.trans hn))
  have hU : m (⋃ N, (C N)ᶜ) ≤ ε := by rw [hmono.measure_iUnion]; exact iSup_le hC
  refine (measure_mono fun x hx => ?_).trans hU
  by_contra hn
  have hx' : ∀ N, x ∈ C N := fun N => by_contra fun h' => hn (mem_iUnion.2 ⟨N, h'⟩)
  have key : ∀ k : ℕ, ∃ (n : ℕ) (ω : Ω), k ≤ n ∧ ω ∈ G n ∧ dist (X n ω) x < 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (hx' k) (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
    obtain ⟨n, hkn, ω, hω, rfl⟩ := mem_iUnion₂.1 hy
    exact ⟨n, ω, hkn, hω, by rwa [dist_comm]⟩
  choose n ω h1 h2 h3 using key
  exact hx ⟨n, ω, h1, h2, tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun k => (h3 k).le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩

end General

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Almost every point of a limit law is a limit of values at outcomes in good events. `g` is a coordinate. -/
theorem ae_limit {E E' : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [MetrizableSpace E]
    [TopologicalSpace E'] [MeasurableSpace E'] (S : Setup K P) {X : ℕ → Ω → E'} (hX : ∀ n, Measurable (X n)) {ν : NoiseLaw d E'}
    (h : Tendsto (fun n => S.lawWith (X n)) atTop (𝓝 ν)) {g : E' → E} (hg : Continuous g) (hgm : Measurable g) {𝒢 : Set (ℕ → Set Ω)}
    (hG : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ G ∈ 𝒢, ∀ n, P (G n)ᶜ ≤ ε) :
    ∀ᵐ p ∂ν.toMeasure, ∃ G ∈ 𝒢, ∃ (n : ℕ → ℕ) (ω : ℕ → Ω), (∀ k, k ≤ n k) ∧ (∀ k, ω k ∈ G (n k)) ∧
      Tendsto (fun k => g (X (n k) (ω k))) atTop (𝓝 (g p.2)) := by
  have := S.isProbabilityMeasure
  have hν : IsProbabilityMeasure ν.toMeasure :=
    isProbabilityMeasure_of_tendsto (fun n => S.isProbabilityMeasure_lawWith (hX n).aemeasurable) h
  have hW : Measurable fun ω v => S.W v ω := measurable_pi_iff.2 fun v => S.whiteNoise.measurable v
  have hgs : Measurable fun p : Noise d × E' => g p.2 := hgm.comp measurable_snd
  have hm : IsProbabilityMeasure (ν.toMeasure.map fun p => g p.2) := (Measure.isProbabilityMeasure_map_iff hgs.aemeasurable).2 inferInstance
  have hlim : ∀ φ : E →ᵇ ℝ, Tendsto (fun n => ∫ ω, φ (g (X n ω)) ∂P) atTop (𝓝 (∫ x, φ x ∂ν.toMeasure.map fun p => g p.2)) := fun φ => by
    have h1 := noiseLaw_tendsto_iff.1 h 0 Fin.elim0 (φ.compContinuous ⟨fun q => g q.2, hg.comp continuous_snd⟩)
    rw [integral_map hgs.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
    refine h1.congr fun n => ?_
    exact integral_map (hW.prodMk (hX n)).aemeasurable (φ.continuous.measurable.comp hgs).aestronglyMeasurable
  rw [ae_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) zero_le
  rw [zero_add]
  obtain ⟨G, hG1, hG2⟩ := hG ε hε.ne'
  have h2 := compl_limit_le (fun n => hgm.comp (hX n)) hlim hG2
  refine le_trans (measure_mono fun p hp => ?_) ((Measure.le_map_apply hgs.aemeasurable _).trans h2)
  exact fun ⟨n, ω, h3⟩ => hp ⟨G, hG1, n, ω, h3⟩

/-- Every subset of the good events has the probability in `goodEvt_prob`. -/
theorem ae_good.{u} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} (S : Setup K P) {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop) {E E' : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MetrizableSpace E] [TopologicalSpace E'] [MeasurableSpace E'] {X : ℕ → Ω → E'} (hX : ∀ n, Measurable (X n))
    {ν : NoiseLaw d E'} (h : Tendsto (fun n => S.lawWith (X n)) atTop (𝓝 ν)) {g : E' → E} (hg : Continuous g) (hgm : Measurable g) :
    ∀ᵐ p ∂ν.toMeasure, ∃ (n : ℕ → ℕ) (ω : ℕ → Ω), Good (fun k => S.dMet ξ (t (n k)) (ω k)) ∧
      Tendsto (fun k => g (X (n k) (ω k))) atTop (𝓝 (g p.2)) := by
  obtain ⟨Lc, Λ, hLc, hG⟩ := goodEvt_prob.{u} hd K hξ hq
  have h1 := ae_limit S hX h hg hgm (𝒢 := {G | ∃ J₀ v, G = fun n => goodEvt S ξ Lc Λ J₀ v (t n)}) fun ε hε => by
    obtain ⟨J₀, v, h⟩ := hG ε hε
    exact ⟨_, ⟨J₀, v, rfl⟩, fun n => h S (t n)⟩
  filter_upwards [h1] with p hp
  obtain ⟨_, ⟨J₀, v, rfl⟩, n, ω, h1, h2, h3⟩ := hp
  exact ⟨n, ω, good_of_mem hd hξ hLc S (ht.comp (tendsto_atTop_mono h1 tendsto_id)) h2, h3⟩

theorem measurable_dMet_fam (S : Setup K P) {ξ : ℝ} (hξ : 0 ≤ ξ) (t : ℝ≥0) : Measurable fun ω => (S.dMet ξ t ω).fam :=
  measurable_fam.comp (S.measurable_dMet hξ t)

/-- `e^{ξ g} · d_t` is the metric of the field `h_t^♯ + g`. -/
theorem weyl_dMet (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (ω : Ω) (g : C(Space d, ℝ)) :
    weylMet (S.dMet ξ t ω) (fun x => Real.exp (ξ * g x)) = smulMet (toPos (S.a ξ t))⁻¹ (pathMet ξ (S.sharp t ω + g)) := by
  rw [Setup.dMet, Nor.weylMet_smulMet, pathMet_add]

theorem measurable_weyl_dMet_fam (S : Setup K P) {ξ : ℝ} (hξ : 0 ≤ ξ) (t : ℝ≥0) {f : Ω → C(Space d, ℝ)} (hf : Measurable f) :
    Measurable fun ω => (weylMet (S.dMet ξ t ω) fun x => Real.exp (ξ * f ω x)).fam := by
  simp only [weyl_dMet]
  exact (continuous_dMet_fam _ hξ).measurable.comp ((S.measurable_sharp t).add hf)

/-- The first three properties in (a). -/
theorem local_a (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) {k : ℕ} {t : Fin k → ℕ → ℝ≥0}
    (ht : ∀ i, Tendsto (t i) atTop atTop) {ν : NoiseLaw d (Fin k → FamLSC d)}
    (h : Tendsto (fun n => S.lawWith fun ω i => (S.dMet ξ (t i n) ω).fam) atTop (𝓝 ν)) :
    ∀ᵐ p ∂ν.toMeasure, ∀ i, SupercriticalLQGUniqueness.IsExtMetric (famInf (p.2 i)) ∧ IsLocallyRegular (famMet (p.2 i)) ∧
      IsOuterLimit (famMet (p.2 i)) (p.2 i) := by
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  refine ae_all_iff.2 fun i => ?_
  have h1 := ae_good hd K hξ hq S (ht i) (fun n => measurable_pi_iff.2 fun i => measurable_dMet_fam S hξ.le (t i n)) h
    (g := fun q : Fin k → FamLSC d => q i) (continuous_apply i) (measurable_pi_apply i)
  filter_upwards [h1] with p hp
  obtain ⟨n, ω, hD, hlim⟩ := hp
  have hM := tendsto_pi_nhds.1 hlim
  exact ⟨hD.isExt hM, hD.isLocallyRegular hM, hD.isOuterLimit hM⟩

/-- **(b)**. The assumption that `f_n` converges almost surely is not needed. -/
theorem local_b (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) {k : ℕ} {t : Fin k → ℕ → ℝ≥0}
    (ht : ∀ i, Tendsto (t i) atTop atTop) {f : Fin k → ℕ → Ω → C(Space d, ℝ)} (hf : ∀ i n, Measurable (f i n))
    {ν : NoiseLaw d (Fin k → C(Space d, ℝ) × FamLSC d × FamLSC d)}
    (h : Tendsto (fun n => S.lawWith fun ω i => (f i n ω, (S.dMet ξ (t i n) ω).fam,
          (weylMet (S.dMet ξ (t i n) ω) fun x => Real.exp (ξ * f i n ω x)).fam)) atTop (𝓝 ν)) :
    ∀ᵐ p ∂ν.toMeasure, ∀ i, SupercriticalLQGUniqueness.IsExtMetric (famInf (p.2 i).2.2) ∧
          famMet (p.2 i).2.2 = weylMet (famMet (p.2 i).2.1) (fun x => Real.exp (ξ * (p.2 i).1 x)) ∧
          IsOuterLimit (famMet (p.2 i).2.2) (p.2 i).2.2 := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  refine ae_all_iff.2 fun i => ?_
  have h1 := ae_good hd K hξ hq S (ht i) (fun n => measurable_pi_iff.2 fun i => (hf i n).prodMk
      ((measurable_dMet_fam S hξ.le (t i n)).prodMk (measurable_weyl_dMet_fam S hξ.le (t i n) (hf i n)))) h
    (g := fun q : Fin k → C(Space d, ℝ) × FamLSC d × FamLSC d => q i) (continuous_apply i) (measurable_pi_apply i)
  filter_upwards [h1] with p hp
  obtain ⟨n, ω, hD, hlim⟩ := hp
  have hg : Tendsto (fun j => ξ • f i (n j) (ω j)) atTop (𝓝 (ξ • (p.2 i).1)) := ((continuous_fst.tendsto _).comp hlim).const_smul ξ
  have hM := tendsto_pi_nhds.1 (((continuous_fst.comp continuous_snd).tendsto _).comp hlim)
  have hM' := tendsto_pi_nhds.1 (((continuous_snd.comp continuous_snd).tendsto _).comp hlim)
  have hD' := hD.weyl hg
  exact ⟨hD'.isExt hM', hD.famMet_weyl hM hg hM', hD'.isOuterLimit hM'⟩

end NonposCharge.Proofs.S10Loc
