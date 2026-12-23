import NonposCharge.Proofs.S10LimD

/-!
# Lemma 10.12 (`lem:limitset`): `limitSet_compact`

`limL S` is the set of the limits of the sequences `ω^{t_n,s_n}`, `t_n, s_n → ∞`, in the metrizable space `EnvL`. It is the set of cluster points of `(t,s) ↦ ω^{t,s}` (`mem_limL_iff`), so it is closed, and it is
contained in a compact set. `𝔒_*` is its image in `Env d` (`image_limL`), since limits in `Env d` have the same noise marginal.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs
namespace S10Lim

variable {d : ℕ}

/-- Short cuts for Lean's instance search. -/
local instance : MeasurableSpace (NoiseLaw d (FamLSC d × FamLSC d)) := borel _

local instance : BorelSpace (NoiseLaw d (FamLSC d × FamLSC d)) := ⟨rfl⟩

/-- Cluster points of a function of two large real parameters are the limits along sequences. -/
theorem mapClusterPt_iff_seq {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] (f : ℝ≥0 → ℝ≥0 → Y) (e : Y) :
    MapClusterPt e (atTop ×ˢ atTop) (fun q : ℝ≥0 × ℝ≥0 => f q.1 q.2) ↔
      ∃ t s : ℕ → ℝ≥0, Tendsto t atTop atTop ∧ Tendsto s atTop atTop ∧ Tendsto (fun n => f (t n) (s n)) atTop (𝓝 e) := by
  constructor
  · intro h
    have h1 : NeBot (comap (fun q : ℝ≥0 × ℝ≥0 => f q.1 q.2) (𝓝 e) ⊓ (atTop ×ˢ atTop)) := neBot_inf_comap_iff_map'.2 h
    obtain ⟨x, hx⟩ := exists_seq_tendsto (comap (fun q : ℝ≥0 × ℝ≥0 => f q.1 q.2) (𝓝 e) ⊓ (atTop ×ˢ atTop))
    obtain ⟨h2, h3⟩ := tendsto_inf.1 hx
    exact ⟨fun n => (x n).1, fun n => (x n).2, tendsto_fst.comp h3, tendsto_snd.comp h3, tendsto_comap_iff.1 h2⟩
  · rintro ⟨t, s, ht, hs, h⟩
    exact MapClusterPt.of_comp (ht.prodMk hs) h.mapClusterPt

/-- A continuous map into `Env d` is measurable. -/
theorem measurable_of_continuous_env {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {f : Y → Env d}
    (hf : Continuous f) : Measurable f := by
  have h1 : Measurable fun y => (f y).1 := measurable_pi_iff.2 fun j => ((continuous_apply j).comp (continuous_fst.comp hf)).measurable
  have h2 : Measurable fun y => (f y).2.1 := measurable_pi_iff.2 fun j =>
    ((continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp hf))).measurable
  have h3 : Measurable fun y => (f y).2.2 := measurable_pi_iff.2 fun j =>
    ((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp hf))).measurable
  exact h1.prodMk (h2.prodMk h3)

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The set `𝔒_*` in `EnvL`. -/
def limL (S : Setup K P) (hξ : 0 ≤ ξ) : Set (EnvL (noiseLaw S)) :=
  {e | ∃ t s : ℕ → ℝ≥0, Tendsto t atTop atTop ∧ Tendsto s atTop atTop ∧ Tendsto (fun n => envL S hξ (t n) (s n)) atTop (𝓝 e)}

/-- The laws in a limit of elements `ω^{t,s}` have the first marginal of the noise. -/
theorem snd_mem_of_mem_limitSet (S : Setup K P) (hξ : 0 ≤ ξ) {e : Env d} (he : e ∈ S.limitSet ξ) (j : ℕ) :
    e.2.2 j ∈ lawSet (noiseLaw S) (FamLSC d × FamLSC d) := by
  obtain ⟨t, s, -, -, h⟩ := he
  have h1 := (((continuous_apply j).comp (continuous_snd.comp continuous_snd)).tendsto e).comp h
  exact mem_lawSet_of_tendsto (fun n => ((envL S hξ (t n) (s n)).2.2 j).2) h1

theorem image_limL (S : Setup K P) (hξ : 0 ≤ ξ) : EnvL.toEnv '' limL S hξ = S.limitSet ξ := by
  ext e
  constructor
  · rintro ⟨e, ⟨t, s, ht, hs, h⟩, rfl⟩
    exact ⟨t, s, ht, hs, (isEmbedding_toEnv.continuous.tendsto e).comp h⟩
  · intro he
    let e' : EnvL (noiseLaw S) := (e.1, e.2.1, fun j => ⟨e.2.2 j, snd_mem_of_mem_limitSet S hξ he j⟩)
    obtain ⟨t, s, ht, hs, h⟩ := he
    exact ⟨e', ⟨t, s, ht, hs, isEmbedding_toEnv.isInducing.tendsto_nhds_iff.2 h⟩, rfl⟩

/-- `𝔒_* → EnvL`. -/
def lift (S : Setup K P) (hξ : 0 ≤ ξ) (e : S.limitSet ξ) : EnvL (noiseLaw S) :=
  (e.1.1, e.1.2.1, fun j => ⟨e.1.2.2 j, snd_mem_of_mem_limitSet S hξ e.2 j⟩)

theorem isEmbedding_lift (S : Setup K P) (hξ : 0 ≤ ξ) : IsEmbedding (lift S hξ) := by
  have h : IsEmbedding (EnvL.toEnv ∘ lift S hξ) := IsEmbedding.subtypeVal
  exact isEmbedding_toEnv.of_comp_iff.1 h

theorem measurable_lift (S : Setup K P) (hξ : 0 ≤ ξ) : Measurable (lift S hξ) := by
  have h : Measurable fun e : S.limitSet ξ => e.1 := measurable_subtype_coe
  exact (measurable_fst.comp h).prodMk ((measurable_fst.comp (measurable_snd.comp h)).prodMk
    (measurable_pi_iff.2 fun j => Measurable.subtype_mk ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp h)))))

theorem borelSpace_limitSet (S : Setup K P) (hξ : 0 ≤ ξ) [SecondCountableTopology (LawL (noiseLaw S))] : BorelSpace (S.limitSet ξ) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · refine measurable_iff_comap_le.1 ?_
    exact @measurable_of_continuous_env d (S.limitSet ξ) _ (borel _) (@BorelSpace.opensMeasurable _ _ (borel _) (@BorelSpace.mk _ _ (borel _) rfl)) _
      continuous_subtype_val
  · rw [(isEmbedding_lift S hξ).isInducing.eq_induced, borel_comap, ← BorelSpace.measurable_eq (α := EnvL (noiseLaw S))]
    exact measurable_iff_comap_le.1 (measurable_lift S hξ)

/-- `θ`, `κ_j`, `κ'_j` are continuous. -/
theorem canon_continuous (S : Setup K P) : Continuous (S.canon ξ).shift ∧ (∀ j, Continuous ((S.canon ξ).kD j)) ∧ ∀ j, Continuous ((S.canon ξ).kE j) :=
  ⟨continuous_envShift.restrict (S.mapsTo_envShift ξ), fun j => (continuous_apply j).comp (continuous_fst.comp continuous_subtype_val),
    fun j => (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))⟩

end S10Lim

open S10Lim

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- **Lemma 10.12** (`lem:limitset`). -/
theorem limitSet_compact (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (S : Setup K P) :
    (S.limitSet ξ).Nonempty ∧ CompactSpace (S.limitSet ξ) ∧ MetrizableSpace (S.limitSet ξ) ∧ BorelSpace (S.limitSet ξ) ∧
      (Continuous (S.canon ξ).shift ∧ (∀ j, Continuous ((S.canon ξ).kD j)) ∧ ∀ j, Continuous ((S.canon ξ).kE j)) ∧
      ∀ t s : ℕ → ℝ≥0, Tendsto t atTop atTop → Tendsto s atTop atTop →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e ∈ S.limitSet ξ, Tendsto (fun n => S.env ξ (t (φ n)) (s (φ n))) atTop (𝓝 e) := by
  obtain ⟨u, N, h⟩ := exists_isCoded S
  have := (lawL_compact_metrizable h).1
  have := (lawL_compact_metrizable h).2
  have := secondCountable_of_compact (LawL (noiseLaw S))
  obtain ⟨C, hC, hSC⟩ := exists_compact_envL hd hξ hq S
  have hsub : ∀ t s : ℕ → ℝ≥0, Tendsto t atTop atTop → Tendsto s atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e ∈ S.limitSet ξ, Tendsto (fun n => S.env ξ (t (φ n)) (s (φ n))) atTop (𝓝 e) := fun t s ht hs => by
    obtain ⟨e, -, φ, hφ, hlim⟩ := hC.tendsto_subseq fun n => hSC (t n) (s n)
    have h1 : Tendsto (fun n => S.env ξ (t (φ n)) (s (φ n))) atTop (𝓝 e.toEnv) := (isEmbedding_toEnv.continuous.tendsto e).comp hlim
    exact ⟨φ, hφ, e.toEnv, ⟨_, _, ht.comp hφ.tendsto_atTop, hs.comp hφ.tendsto_atTop, h1⟩, h1⟩
  refine ⟨?_, ?_, (isEmbedding_lift S hξ.le).metrizableSpace, borelSpace_limitSet S hξ.le, canon_continuous S, hsub⟩
  · have ht : Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
    obtain ⟨-, -, e, he, -⟩ := hsub _ _ ht ht
    exact ⟨e, he⟩
  · refine isCompact_iff_compactSpace.1 ?_
    rw [← image_limL S hξ.le]
    refine IsCompact.image (hC.of_isClosed_subset ?_ ?_) isEmbedding_toEnv.continuous
    · have e : limL S hξ.le = {e | MapClusterPt e (atTop ×ˢ atTop) fun q : ℝ≥0 × ℝ≥0 => envL S hξ.le q.1 q.2} :=
        Set.ext fun e => (mapClusterPt_iff_seq _ e).symm
      rw [e]; exact isClosed_setOfPred_clusterPt
    · rintro e ⟨t, s, -, -, hlim⟩
      exact hC.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun n => hSC _ _)

end NonposCharge.Proofs
