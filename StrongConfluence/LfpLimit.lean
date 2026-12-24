import StrongConfluence.LfpAlg
import StrongConfluence.LfpShift

/-!
# Limits of LFPP: a measurable version of the limit as a function of the field

`approx ξ a reg ε g = D_ε(g)`. `limD ξ a reg u g` is the limit of `D_{u_n}(g)` if there is one which is a metric; it is a function of the field `g`, defined for every distribution.
`Good`: what holds for the law `μ` of the pinned field. `exists_good`: convergence in probability along a sequence of cutoffs gives a sequence `u` with `Good` and `limD (h ω) = X ω` almost surely.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge AllChargeCovariance
open scoped ENNReal

namespace StrongConfluence.Lfp

variable {d : ℕ}

/-- `D_ε(g)` of the normalized approximation -/
def approx (ξ : ℝ) (a : ℝ → ℝ) (reg : ℝ → Dist (Space d) → C(Space d, ℝ)) (ε : ℝ) (g : Dist (Space d)) : Epi d := lfppEpi ξ (a ε) (reg ε g)

/-- the limit along `u`, as a function of the field -/
def limD (ξ : ℝ) (a : ℝ → ℝ) (reg : ℝ → Dist (Space d) → C(Space d, ℝ)) (u : ℕ → ℝ) (g : Dist (Space d)) : LSCMetric (Space d) := by
  classical
  exact if h : ∃ D : LSCMetric (Space d), Tendsto (fun n => approx ξ a reg (u n) g) atTop (𝓝 D.toEpigraph) then h.choose else S12.infiniteDiscreteMetric (Space d)

variable {ξ : ℝ} {a : ℝ → ℝ} {reg : ℝ → Dist (Space d) → C(Space d, ℝ)} {u : ℕ → ℝ}

theorem limD_eq {g : Dist (Space d)} {D : LSCMetric (Space d)} (h : Tendsto (fun n => approx ξ a reg (u n) g) atTop (𝓝 D.toEpigraph)) : limD ξ a reg u g = D := by
  have he : ∃ D : LSCMetric (Space d), Tendsto (fun n => approx ξ a reg (u n) g) atTop (𝓝 D.toEpigraph) := ⟨D, h⟩
  unfold limD
  simp only [he, dite_true]
  exact metric_unique he.choose_spec h

theorem tendsto_limD {g : Dist (Space d)} (h : ∃ D : LSCMetric (Space d), Tendsto (fun n => approx ξ a reg (u n) g) atTop (𝓝 D.toEpigraph)) :
    Tendsto (fun n => approx ξ a reg (u n) g) atTop (𝓝 (limD ξ a reg u g).toEpigraph) := by
  obtain ⟨D, hD⟩ := h
  rw [limD_eq hD]; exact hD

/-- What holds for the law `μ` of the pinned field. -/
structure Good (ξ : ℝ) (a : ℝ → ℝ) (reg : ℝ → Dist (Space d) → C(Space d, ℝ)) (u : ℕ → ℝ) (μ : Measure (Dist (Space d))) : Prop where
  pos : ∀ n, 0 < u n
  zero : Tendsto u atTop (𝓝[>] 0)
  conv : ∀ᵐ g ∂μ, Tendsto (fun n => approx ξ a reg (u n) g) atTop (𝓝 (limD ξ a reg u g).toEpigraph)
  meas : AEMeasurable (limD ξ a reg u) μ
  meas_approx : ∀ ε, 0 < ε → AEMeasurable (approx ξ a reg ε) μ
  length : ∀ᵐ g ∂μ, (limD ξ a reg u g).toExtMetric.IsLength
  comp : ∀ᵐ g ∂μ, OneFiniteComponent (limD ξ a reg u g).toExtMetric
  prob : TendstoInProb μ (approx ξ a reg) (𝓝[>] 0) fun g => (limD ξ a reg u g).toEpigraph

/-- Convergence in probability depends only on the law. -/
theorem prob_map_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Type*} [MeasurableSpace S] {h : Ω → S} (hh : Measurable h) {F : ℝ → S → Epi d} {G : S → Epi d}
    (hF : ∀ ε, 0 < ε → AEMeasurable (F ε) (P.map h)) (hG : AEMeasurable G (P.map h)) : TendstoInProb (P.map h) F (𝓝[>] 0) G ↔ TendstoInProb P (fun ε ω => F ε (h ω)) (𝓝[>] 0) fun ω => G (h ω) := by
  refine forall₃_congr fun U hU _ => ?_
  refine tendsto_congr' (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  have h1 : NullMeasurableSet {s | (F ε s, G s) ∉ U} (P.map h) := ((hF ε hε).prodMk hG).nullMeasurableSet_preimage hU.measurableSet.compl
  exact Measure.map_apply₀ hh.aemeasurable h1

/-- a sequence of positive numbers along which convergence in probability is almost sure -/
theorem exists_seq_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : ℝ → Ω → Epi d} {G : Ω → Epi d} (h : TendstoInProb P F (𝓝[>] 0) G) :
    ∃ u : ℕ → ℝ, (∀ n, 0 < u n) ∧ Tendsto u atTop (𝓝[>] 0) ∧ ∀ᵐ ω ∂P, Tendsto (fun n => F (u n) ω) atTop (𝓝 (G ω)) := by
  let _ : MetricSpace (Epi d) := metrizableSpaceMetric _
  obtain ⟨u, hu, hae⟩ := ((tendstoInProb_iff P _ _ _).1 h).exists_seq_tendsto_ae'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually self_mem_nhdsWithin)
  have hs := tendsto_add_atTop_nat N
  exact ⟨fun n => u (n + N), fun n => hN _ (Nat.le_add_left _ _), hu.comp hs, hae.mono fun ω hω => hω.comp hs⟩

/-- along a given sequence there is a subsequence with almost sure convergence -/
theorem exists_subseq_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : ℝ → Ω → Epi d} {G : Ω → Epi d} (h : TendstoInProb P F (𝓝[>] 0) G) {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝[>] 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, Tendsto (fun n => F (v (φ n)) ω) atTop (𝓝 (G ω)) := by
  let _ : MetricSpace (Epi d) := metrizableSpaceMetric _
  have h1 : TendstoInMeasure P (fun n => F (v n)) atTop G := fun ε hε => ((tendstoInProb_iff P _ _ _).1 h ε hε).comp hv
  exact h1.exists_seq_tendsto_ae

variable {ρ : PinDensity (Space d)} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Dist (Space d)}

omit [IsProbabilityMeasure P] in
theorem measurable_field (hh : IsPinnedField ρ h P) : Measurable h := (Pin.field_iff.1 hh.field).measurable

theorem isProb_map (hh : IsPinnedField ρ h P) : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff (measurable_field hh).aemeasurable).2 inferInstance

omit [IsProbabilityMeasure P] in
/-- the law of the pinned field, as a pinned field on the space of distributions -/
theorem pinned_id (hh : IsPinnedField ρ h P) : IsPinnedField ρ id (P.map h) :=
  ⟨Pin.field_iff.2 (Pin.field_iff.1 hh.field).map_id, (ae_map_iff (measurable_field hh).aemeasurable (HigherDimLQGMetric.measurable_distOn_apply ρ.toFun (measurableSet_singleton 0))).2 hh.pinned⟩

theorem exists_good (hreg : IsRegularization reg) (hh : IsPinnedField ρ h P) (X : Ω → LSCMetric (Space d))
    (hconv : TendstoInProb P (fun ε ω => lfppEpi ξ (a ε) (reg ε (h ω))) (𝓝[>] 0) fun ω => (X ω).toEpigraph) (hlength : ∀ᵐ ω ∂P, (X ω).toExtMetric.IsLength)
    (hcomp : ∀ᵐ ω ∂P, OneFiniteComponent (X ω).toExtMetric) : ∃ u : ℕ → ℝ, Good ξ a reg u (P.map h) ∧ ∀ᵐ ω ∂P, limD ξ a reg u (h ω) = X ω := by
  have hm := measurable_field hh
  have := isProb_map hh
  obtain ⟨u, hu, hu0, hae⟩ := exists_seq_ae hconv
  have hX : ∀ᵐ ω ∂P, limD ξ a reg u (h ω) = X ω := hae.mono fun ω hω => limD_eq hω
  have hma : ∀ ε, 0 < ε → AEMeasurable (approx ξ a reg ε) (P.map h) := fun ε hε => (measurable_lfppEpi ξ (a ε)).comp_aemeasurable (hreg.measurable ε hε (P.map h) id (pinned_id hh).field)
  -- convergence for the law
  have hma' : ∀ n, AEMeasurable (approx ξ a reg (u n)) (P.map h) := fun n => hma _ (hu n)
  have hcv : ∀ᵐ g ∂(P.map h), ∃ e, Tendsto (fun n => approx ξ a reg (u n) g) atTop (𝓝 e) := by
    let _ : MetricSpace (Epi d) := metrizableSpaceMetric _
    have h1 : ∀ᵐ g ∂(P.map h), ∀ n, approx ξ a reg (u n) g = (hma' n).mk _ g := ae_all_iff.2 fun n => (hma' n).ae_eq_mk
    have h2 : MeasurableSet {g | ∃ e, Tendsto (fun n => (hma' n).mk _ g) atTop (𝓝 e)} := measurableSet_exists_tendsto fun n => (hma' n).measurable_mk
    have h3 : ∀ᵐ g ∂(P.map h), ∃ e, Tendsto (fun n => (hma' n).mk _ g) atTop (𝓝 e) := by
      refine (ae_map_iff hm.aemeasurable h2).2 ?_
      filter_upwards [hae, ae_of_ae_map hm.aemeasurable h1] with ω h4 h5
      exact ⟨_, h4.congr h5⟩
    filter_upwards [h1, h3] with g h4 ⟨e, he⟩
    exact ⟨e, he.congr fun n => (h4 n).symm⟩
  obtain ⟨L, hL, hLt⟩ := measurable_limit_of_tendsto_metrizable_ae hma' hcv
  have hLr : ∀ᵐ g ∂(P.map h), L g ∈ range (LSCMetric.toEpigraph (α := Space d)) := by
    refine ae_map_of_nullMeasurable hm.aemeasurable (p := fun g => L g ∈ range (LSCMetric.toEpigraph (α := Space d))) ?_ ?_
    · exact (nullMeasurableSet_range ((P.map h).map L)).preimage ⟨hL, Measure.AbsolutelyContinuous.rfl⟩
    · filter_upwards [hae, ae_of_ae_map hm.aemeasurable hLt] with ω h1 h2
      exact ⟨X ω, tendsto_nhds_unique h1 h2⟩
  have hconvD : ∀ᵐ g ∂(P.map h), Tendsto (fun n => approx ξ a reg (u n) g) atTop (𝓝 (limD ξ a reg u g).toEpigraph) := by
    filter_upwards [hLt, hLr] with g h1 ⟨D, hD⟩
    exact tendsto_limD ⟨D, hD ▸ h1⟩
  have hmD : AEMeasurable (limD ξ a reg u) (P.map h) := by
    refine aemeasurable_of_toEpi ⟨L, hL, ?_⟩
    filter_upwards [hLt, hconvD] with g h1 h2 using tendsto_nhds_unique h2 h1
  refine ⟨u, ⟨hu, hu0, hconvD, hmD, hma, ?_, ?_, ?_⟩, hX⟩
  · have h1 := ae_map_of_metric hm hmD (p := fun D => ¬ BadLen D) (fun μ _ => (nullMeasurableSet_badLen μ).compl) (by
      filter_upwards [hX, hlength, hae] with ω h1 h2 h3
      rw [h1]; exact (isLength_iff (barrier h3)).1 h2)
    filter_upwards [h1, hconvD] with g h2 h3
    exact (isLength_iff (barrier h3)).2 h2
  · exact ae_map_of_metric hm hmD (p := fun D => OneFiniteComponent D.toExtMetric) (fun μ _ => nullMeasurableSet_oneFiniteComponent μ) (by
      filter_upwards [hX, hcomp] with ω h1 h2
      rw [h1]; exact h2)
  · refine (prob_map_iff hm hma (measurable_toEpi.comp_aemeasurable hmD)).2 fun U hU hd => ?_
    refine (hconv U hU hd).congr fun ε => measure_congr ?_
    filter_upwards [hX] with ω hω
    refine propext ?_
    change (_, (X ω).toEpigraph) ∉ U ↔ (_, (limD ξ a reg u (h ω)).toEpigraph) ∉ U
    rw [hω]; rfl

end StrongConfluence.Lfp
