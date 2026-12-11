import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The extended continuous mapping theorem

The blueprint's proof of Paper Lemma 7.A uses the Skorokhod representation, which is not in Mathlib. It is used only for the
following fact, proved here from the portmanteau theorem: if `Lₙ → L` weakly and the uniformly bounded functions `Φₙ` converge
continuously to `Φ` off an `L`-null set, then `∫ Φₙ dLₙ → ∫ Φ dL`
(van der Vaart–Wellner, *Weak convergence and empirical processes*, Theorem 1.11.1).

* `WeakTendsto`: weak convergence, in terms of integrals of bounded continuous functions;
* `tendsto_map_of_continuous_convergence`, `tendsto_integral_of_continuous_convergence`: the theorem;
  the functions need only be defined on a set `S n` of full `Lₙ`-measure.
-/

open MeasureTheory Filter Topology Set BoundedContinuousFunction TopologicalSpace
open scoped ENNReal

namespace ParameterizedWalk

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Weak convergence of measures, as convergence of the integrals of bounded continuous functions. -/
def WeakTendsto {ι : Type*} (F : Filter ι) (μs : ι → Measure X) (μ : Measure X) : Prop :=
  ∀ g : X →ᵇ ℝ, Tendsto (fun i => ∫ x, g x ∂μs i) F (𝓝 (∫ x, g x ∂μ))

lemma WeakTendsto.comp {ι ι' : Type*} {F : Filter ι} {μs : ι → Measure X} {μ : Measure X} (h : WeakTendsto F μs μ)
    {F' : Filter ι'} {u : ι' → ι} (hu : Tendsto u F' F) : WeakTendsto F' (fun i => μs (u i)) μ :=
  fun g => (h g).comp hu

lemma weakTendsto_const {ι : Type*} (F : Filter ι) (μ : Measure X) : WeakTendsto F (fun _ => μ) μ :=
  fun _ => tendsto_const_nhds

/-- The bridge to the topology of `ProbabilityMeasure`. -/
lemma WeakTendsto.tendsto_probabilityMeasure [OpensMeasurableSpace X] {ι : Type*} {F : Filter ι} {μs : ι → Measure X}
    {μ : Measure X} [hμs : ∀ i, IsProbabilityMeasure (μs i)] [hμ : IsProbabilityMeasure μ] (h : WeakTendsto F μs μ) :
    @Tendsto ι (ProbabilityMeasure X) (fun i => ⟨μs i, hμs i⟩) F (𝓝 ⟨μ, hμ⟩) := by
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr h

variable [PseudoMetrizableSpace X] [OpensMeasurableSpace X]

/-- The key inequality: `limsup Lₙ(Φₙ ∈ F) ≤ L(Φ ∈ F)` for closed `F`, under continuous convergence off a null set. -/
theorem limsup_measure_preimage_le_of_continuous_convergence {Y : Type*} [TopologicalSpace Y]
    {Ls : ℕ → Measure X} {L : Measure X} [hLs : ∀ n, IsProbabilityMeasure (Ls n)] [hL : IsProbabilityMeasure L]
    (hweak : WeakTendsto atTop Ls L) {S : ℕ → Set X} (hS : ∀ n, Ls n (S n)ᶜ = 0)
    {Φs : ℕ → X → Y} {Φ : X → Y} {N : Set X} (hN : L N = 0)
    (hconv : ∀ y ∉ N, ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ∀ yk : ℕ → X, (∀ k, yk k ∈ S (u k)) →
      Tendsto yk atTop (𝓝 y) → Tendsto (fun k => Φs (u k) (yk k)) atTop (𝓝 (Φ y)))
    {F : Set Y} (hF : IsClosed F) :
    limsup (fun n => Ls n (Φs n ⁻¹' F)) atTop ≤ L (Φ ⁻¹' F) := by
  classical
  have hPM := hweak.tendsto_probabilityMeasure
  -- closed envelopes
  let A : ℕ → Set X := fun k => closure (⋃ n ∈ Ici k, Φs n ⁻¹' F ∩ S n)
  have hAclosed : ∀ k, IsClosed (A k) := fun k => isClosed_closure
  have hAanti : Antitone A := by
    intro k l hkl
    refine closure_mono (iUnion₂_mono' fun n hn => ⟨n, ?_, subset_rfl⟩)
    exact (mem_Ici.mp hn |> hkl.trans)
  have hbound : ∀ k, limsup (fun n => Ls n (Φs n ⁻¹' F)) atTop ≤ L (A k) := by
    intro k
    have h₁ := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hPM (hAclosed k)
    refine le_trans (limsup_le_limsup ?_) h₁
    filter_upwards [eventually_ge_atTop k] with n hn
    have hsub : Φs n ⁻¹' F ⊆ A k ∪ (S n)ᶜ := by
      intro y hy
      by_cases hyS : y ∈ S n
      · exact Or.inl (subset_closure (mem_iUnion₂.mpr ⟨n, hn, hy, hyS⟩))
      · exact Or.inr hyS
    calc Ls n (Φs n ⁻¹' F) ≤ Ls n (A k ∪ (S n)ᶜ) := measure_mono hsub
      _ ≤ Ls n (A k) + Ls n (S n)ᶜ := measure_union_le _ _
      _ = Ls n (A k) := by rw [hS n, add_zero]
  have hinter : (⋂ k, A k) ⊆ Φ ⁻¹' F ∪ N := by
    intro y hy
    by_cases hyN : y ∈ N
    · exact Or.inr hyN
    refine Or.inl ?_
    obtain ⟨W, hW⟩ := (𝓝 y).exists_antitone_basis
    have hchoice : ∀ k, ∃ n, k ≤ n ∧ ∃ z, z ∈ S n ∧ Φs n z ∈ F ∧ z ∈ W k := by
      intro k
      have hyk : y ∈ A k := mem_iInter.mp hy k
      obtain ⟨z, hzW, hz⟩ := mem_closure_iff_nhds.mp hyk (W k) (hW.1.mem_of_mem trivial)
      obtain ⟨n, hzF, hn, hzS⟩ := by simpa using hz
      exact ⟨n, hn, z, hzS, hzF, hzW⟩
    choose u hu yk hykS hykF hykW using hchoice
    have hyk : Tendsto yk atTop (𝓝 y) := hW.tendsto hykW
    have hul : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
    exact hF.mem_of_tendsto (hconv y hyN u hul yk hykS hyk) (Eventually.of_forall hykF)
  have hAmeas : ∀ k, MeasurableSet (A k) := fun k => (hAclosed k).measurableSet
  have hlim : Tendsto (fun k => L (A k)) atTop (𝓝 (L (⋂ k, A k))) :=
    tendsto_measure_iInter_atTop (fun k => (hAmeas k).nullMeasurableSet) hAanti ⟨0, measure_ne_top _ _⟩
  have hle : limsup (fun n => Ls n (Φs n ⁻¹' F)) atTop ≤ L (⋂ k, A k) :=
    ge_of_tendsto' hlim hbound
  calc limsup (fun n => Ls n (Φs n ⁻¹' F)) atTop ≤ L (⋂ k, A k) := hle
    _ ≤ L (Φ ⁻¹' F ∪ N) := measure_mono hinter
    _ ≤ L (Φ ⁻¹' F) + L N := measure_union_le _ _
    _ = L (Φ ⁻¹' F) := by rw [hN, add_zero]

/-- The extended continuous mapping theorem, in terms of laws: if `Lₙ → L` weakly and `Φₙ` converges continuously to `Φ` off an
`L`-null set, then the law of `Φₙ` under `Lₙ` tends to the law of `Φ` under `L`. -/
theorem weakTendsto_map_of_continuous_convergence {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [PseudoMetrizableSpace Y]
    {Ls : ℕ → Measure X} {L : Measure X} [hLs : ∀ n, IsProbabilityMeasure (Ls n)] [hL : IsProbabilityMeasure L]
    (hweak : WeakTendsto atTop Ls L) {S : ℕ → Set X} (hS : ∀ n, Ls n (S n)ᶜ = 0)
    {Φs : ℕ → X → Y} {Φ : X → Y} (hΦs : ∀ n, Measurable (Φs n)) (hΦ : Measurable Φ) {N : Set X} (hN : L N = 0)
    (hconv : ∀ y ∉ N, ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ∀ yk : ℕ → X, (∀ k, yk k ∈ S (u k)) →
      Tendsto yk atTop (𝓝 y) → Tendsto (fun k => Φs (u k) (yk k)) atTop (𝓝 (Φ y))) :
    WeakTendsto atTop (fun n => (Ls n).map (Φs n)) (L.map Φ) := by
  have : ∀ n, IsProbabilityMeasure ((Ls n).map (Φs n)) :=
    fun n => (Measure.isProbabilityMeasure_map_iff (hΦs n).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (L.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance
  have hPM : @Tendsto ℕ (ProbabilityMeasure Y) (fun n => ⟨(Ls n).map (Φs n), inferInstance⟩) atTop
      (𝓝 ⟨L.map Φ, inferInstance⟩) := by
    refine tendsto_of_forall_isClosed_limsup_le' fun F hF => ?_
    simp only [ProbabilityMeasure.coe_mk]
    rw [Measure.map_apply hΦ hF.measurableSet]
    simp_rw [Measure.map_apply (hΦs _) hF.measurableSet]
    exact limsup_measure_preimage_le_of_continuous_convergence hweak hS hN hconv hF
  intro g
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hPM) g

/-- The extended continuous mapping theorem, for integrals of uniformly bounded functions. -/
theorem tendsto_integral_of_continuous_convergence
    {Ls : ℕ → Measure X} {L : Measure X} [hLs : ∀ n, IsProbabilityMeasure (Ls n)] [hL : IsProbabilityMeasure L]
    (hweak : WeakTendsto atTop Ls L) {S : ℕ → Set X} (hS : ∀ n, Ls n (S n)ᶜ = 0)
    {Φs : ℕ → X → ℝ} {Φ : X → ℝ} (hΦs : ∀ n, Measurable (Φs n)) (hΦ : Measurable Φ) {C : ℝ}
    (hCs : ∀ n x, |Φs n x| ≤ C) (hC : ∀ x, |Φ x| ≤ C) {N : Set X} (hN : L N = 0)
    (hconv : ∀ y ∉ N, ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ∀ yk : ℕ → X, (∀ k, yk k ∈ S (u k)) →
      Tendsto yk atTop (𝓝 y) → Tendsto (fun k => Φs (u k) (yk k)) atTop (𝓝 (Φ y))) :
    Tendsto (fun n => ∫ x, Φs n x ∂Ls n) atTop (𝓝 (∫ x, Φ x ∂L)) := by
  have hmap := weakTendsto_map_of_continuous_convergence hweak hS hΦs hΦ hN hconv
  have hC0 : 0 ≤ C := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure L
    exact (abs_nonneg _).trans (hC x)
  -- clamp the identity to `[-C, C]`
  let clamp : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun r => max (-C) (min C r))
    (by fun_prop) C (fun r => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  have hclamp : ∀ r, |r| ≤ C → clamp r = r := by
    intro r hr
    have hr' := abs_le.mp hr
    change max (-C) (min C r) = r
    rw [min_eq_right hr'.2, max_eq_right hr'.1]
  have hint : ∀ {μ : Measure X} {f : X → ℝ}, Measurable f → (∀ x, |f x| ≤ C) →
      ∫ r, clamp r ∂(μ.map f) = ∫ x, f x ∂μ := by
    intro μ f hf hb
    rw [integral_map hf.aemeasurable clamp.continuous.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x => hclamp _ (hb x))
  have h := hmap clamp
  simp only [hint (hΦs _) (hCs _), hint hΦ hC] at h
  exact h

end ParameterizedWalk
