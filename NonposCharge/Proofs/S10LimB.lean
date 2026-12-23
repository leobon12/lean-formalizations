import NonposCharge.Proofs.S10LimA

/-!
# Lemma 10.12, second part: laws with a fixed noise marginal form a compact metrizable space

Let `X` be compact and metrizable, `γ` a law of noises for which `w(v) = lim_k w(u_{N v k})` almost surely for every `v` (`IsCoded`). Then `lawSet γ X` is homeomorphic to the set `codeSet` of the probability
measures on `(ℕ → ℝ) × X` whose first marginal is the law of `(w(u_n))_n`. Here: the bijection `dec`, the image under `(y,x) ↦ (recon N y, x)`, and the compactness of `codeSet` (Prokhorov's theorem).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal BoundedContinuousFunction

namespace NonposCharge.Proofs.S10Lim

variable {d : ℕ} {X : Type*} [MeasurableSpace X]

/-- The coordinates `(w(u_n))_n`. -/
def rest (u : ℕ → WhiteNoiseIndex d) (w : Noise d) : ℕ → ℝ := fun n => w (u n)

/-- The noise computed from the coordinates. -/
def recon (N : WhiteNoiseIndex d → ℕ → ℕ) (y : ℕ → ℝ) : Noise d := fun v => limsup (fun k => y (N v k)) atTop

/-- `w(v) = lim_k w(u_{N v k})` almost surely, for every `v`. -/
def IsCoded (γ : Measure (Noise d)) (u : ℕ → WhiteNoiseIndex d) (N : WhiteNoiseIndex d → ℕ → ℕ) : Prop :=
  ∀ v, ∀ᵐ w ∂γ, Tendsto (fun k => w (u (N v k))) atTop (𝓝 (w v))

theorem measurable_rest (u : ℕ → WhiteNoiseIndex d) : Measurable (rest u) := measurable_pi_iff.2 fun n => measurable_pi_apply (u n)

theorem measurable_recon (N : WhiteNoiseIndex d → ℕ → ℕ) : Measurable (recon N) :=
  measurable_pi_iff.2 fun v => Measurable.limsup fun k => measurable_pi_apply (N v k)

variable {γ : Measure (Noise d)} {u : ℕ → WhiteNoiseIndex d} {N : WhiteNoiseIndex d → ℕ → ℕ}

theorem IsCoded.ae_recon (h : IsCoded γ u N) (v : WhiteNoiseIndex d) : ∀ᵐ w ∂γ, recon N (rest u w) v = w v :=
  (h v).mono fun _ hw => hw.limsup_eq

theorem IsCoded.ae_tendsto (h : IsCoded γ u N) (v : WhiteNoiseIndex d) :
    ∀ᵐ y ∂γ.map (rest u), Tendsto (fun k => y (N v k)) atTop (𝓝 (recon N y v)) := by
  have hm : MeasurableSet {y : ℕ → ℝ | Tendsto (fun k => y (N v k)) atTop (𝓝 (recon N y v))} :=
    measurableSet_tendsto_fun (fun k => measurable_pi_apply (N v k)) ((measurable_pi_apply v).comp (measurable_recon N))
  refine (ae_map_iff (measurable_rest u).aemeasurable hm).2 ?_
  filter_upwards [h v, h.ae_recon v] with w h1 h2
  rw [h2]; exact h1

theorem IsCoded.ae_rest (h : IsCoded γ u N) : ∀ᵐ y ∂γ.map (rest u), rest u (recon N y) = y := by
  have h1 : ∀ᵐ y ∂γ.map (rest u), ∀ n, recon N y (u n) = y n := ae_all_iff.2 fun n => by
    have hm : MeasurableSet {y : ℕ → ℝ | recon N y (u n) = y n} :=
      measurableSet_eq_fun ((measurable_pi_apply (u n)).comp (measurable_recon N)) (measurable_pi_apply n)
    exact (ae_map_iff (measurable_rest u).aemeasurable hm).2 (h.ae_recon (u n))
  exact h1.mono fun y hy => funext hy

theorem IsCoded.map_recon [IsProbabilityMeasure γ] (h : IsCoded γ u N) : (γ.map (rest u)).map (recon N) = γ := by
  refine ext_noise fun m v => ?_
  have hm : Measurable fun (w : Noise d) i => w (v i) := measurable_pi_iff.2 fun i => measurable_pi_apply (v i)
  rw [Measure.map_map (measurable_recon N) (measurable_rest u), Measure.map_map hm ((measurable_recon N).comp (measurable_rest u))]
  refine Measure.map_congr ?_
  filter_upwards [ae_all_iff.2 fun i => h.ae_recon (v i)] with w hw
  exact funext hw

/-- The probability measures on `(ℕ → ℝ) × X` whose first marginal is the law of the coordinates. -/
def codeSet (γ : Measure (Noise d)) (u : ℕ → WhiteNoiseIndex d) (X : Type*) [MeasurableSpace X] : Set (ProbabilityMeasure ((ℕ → ℝ) × X)) :=
  {m | (m : Measure ((ℕ → ℝ) × X)).map Prod.fst = γ.map (rest u)}

/-- The law of the noise and `X` which belongs to a measure on the coordinates. -/
def dec (N : WhiteNoiseIndex d → ℕ → ℕ) (m : ProbabilityMeasure ((ℕ → ℝ) × X)) : NoiseLaw d X :=
  ⟨(m : Measure ((ℕ → ℝ) × X)).map (Prod.map (recon N) id)⟩

theorem measurable_recon_id : Measurable (Prod.map (recon N) (id : X → X)) := (measurable_recon N).prodMap measurable_id

theorem measurable_rest_id : Measurable (Prod.map (rest u) (id : X → X)) := (measurable_rest u).prodMap measurable_id

theorem dec_mem [IsProbabilityMeasure γ] (h : IsCoded γ u N) {m : ProbabilityMeasure ((ℕ → ℝ) × X)} (hm : m ∈ codeSet γ u X) :
    dec N m ∈ lawSet γ X := by
  change ((m : Measure ((ℕ → ℝ) × X)).map (Prod.map (recon N) id)).map Prod.fst = γ
  rw [Measure.map_map measurable_fst measurable_recon_id]
  change (m : Measure ((ℕ → ℝ) × X)).map (recon N ∘ Prod.fst) = γ
  rw [← Measure.map_map (measurable_recon N) measurable_fst, show (m : Measure ((ℕ → ℝ) × X)).map Prod.fst = _ from hm, h.map_recon]

theorem dec_injOn (h : IsCoded γ u N) : InjOn (dec (X := X) N) (codeSet γ u X) := by
  have key : ∀ m ∈ codeSet γ u X, (dec N m).toMeasure.map (Prod.map (rest u) id) = m := fun m hm => by
    change ((m : Measure ((ℕ → ℝ) × X)).map (Prod.map (recon N) id)).map (Prod.map (rest u) id) = m
    rw [Measure.map_map measurable_rest_id measurable_recon_id]
    have h1 := h.ae_rest
    rw [← show (m : Measure ((ℕ → ℝ) × X)).map Prod.fst = _ from hm] at h1
    refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1] with p hp
    exact Prod.ext hp rfl
  intro m hm m' hm' e
  exact Subtype.ext ((key m hm).symm.trans ((congrArg (fun ν : NoiseLaw d X => ν.toMeasure.map (Prod.map (rest u) id)) e).trans (key m' hm')))

theorem dec_surjOn [IsProbabilityMeasure γ] (h : IsCoded γ u N) : SurjOn (dec (X := X) N) (codeSet γ u X) (lawSet γ X) := by
  intro ν hν
  have := isProbabilityMeasure_of_mem hν
  refine ⟨⟨ν.toMeasure.map (Prod.map (rest u) id), inferInstance⟩, ?_, ?_⟩
  · change (ν.toMeasure.map (Prod.map (rest u) id)).map Prod.fst = _
    rw [Measure.map_map measurable_fst measurable_rest_id]
    change ν.toMeasure.map (rest u ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_rest u) measurable_fst, show ν.toMeasure.map Prod.fst = γ from hν]
  · refine NoiseLaw.ext (ext_of_co fun m v => ?_).symm
    change _ = ((ν.toMeasure.map (Prod.map (rest u) id)).map (Prod.map (recon N) id)).map (co v)
    rw [Measure.map_map measurable_recon_id measurable_rest_id, Measure.map_map (measurable_co v) (measurable_recon_id.comp measurable_rest_id)]
    refine (Measure.map_congr ?_).symm
    have h1 := ae_all_iff.2 fun i => h.ae_recon (v i)
    rw [← show ν.toMeasure.map Prod.fst = γ from hν] at h1
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1] with p hp
    exact Prod.ext (funext hp) rfl

variable [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [BorelSpace X]

theorem secondCountable_of_compact (X : Type*) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] : SecondCountableTopology X := by
  let _ := metrizableSpaceMetric X
  infer_instance

theorem isCompact_codeSet [IsProbabilityMeasure γ] : IsCompact (codeSet γ u X) := by
  have := secondCountable_of_compact X
  have hc : IsClosed (codeSet γ u X) := by
    have h := (ProbabilityMeasure.continuous_map (Ω := (ℕ → ℝ) × X) (Ω' := ℕ → ℝ) continuous_fst)
    have h1 : codeSet γ u X = (fun m : ProbabilityMeasure ((ℕ → ℝ) × X) => m.map Prod.fst) ⁻¹' {⟨γ.map (rest u), inferInstance⟩} := by
      ext m; exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [h1]; exact isClosed_singleton.preimage h
  rw [← hc.closure_eq]
  refine isCompact_closure_of_isTightMeasureSet (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_)
  obtain ⟨K, hK, hKε⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (isTightMeasureSet_singleton (μ := γ.map (rest u))) ε hε
  refine ⟨K ×ˢ univ, hK.prod isCompact_univ, ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  refine le_trans (le_of_eq ?_) (hKε _ rfl)
  rw [← show (m : Measure ((ℕ → ℝ) × X)).map Prod.fst = _ from hm, Measure.map_apply measurable_fst hK.measurableSet.compl]
  congr 1
  ext p; simp

end NonposCharge.Proofs.S10Lim
