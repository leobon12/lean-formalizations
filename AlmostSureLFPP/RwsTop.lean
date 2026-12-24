import AlmostSureLFPP.RwsRow

/-!
# C7: the space of limits of rows

`rowSet` is compact, metrizable, and its σ-algebra is the Borel σ-algebra (`top_rowSet`); the data are continuous (`cont_rowSys`) and the law is a measurable function (`meas_law`).
Compactness: a limit of limits of rows is a limit of rows (diagonal sequence), and rows have convergent subsequences by C6.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open NonposCharge.Proofs.S10Loc NonposCharge.Proofs.S10Scl NonposCharge.Proofs.S10Lcl NonposCharge.Proofs.S10Lim NonposCharge.Proofs.S10Can
open scoped NNReal ENNReal

namespace AlmostSureLFPP.Rws
variable {d : ℕ}

/-- short cuts for the instance search -/
local instance : MeasurableSpace (NoiseLaw d (FamLSC d × FamLSC d)) := borel _

local instance : BorelSpace (NoiseLaw d (FamLSC d × FamLSC d)) := ⟨rfl⟩

section Set
variable {γ : Measure (Noise d)} {L : Set (Env d)} (hL : ∀ e ∈ L, ∀ j, e.2.2 j ∈ lawSet γ (FamLSC d × FamLSC d))
include hL

/-- a point of `L` as a point of `EnvL` -/
def lft (e : L) : EnvL γ := (e.1.1, e.1.2.1, fun j => ⟨e.1.2.2 j, hL e.1 e.2 j⟩)

theorem isEmbedding_lft : IsEmbedding (lft hL) := by
  have h : IsEmbedding (EnvL.toEnv ∘ lft hL) := IsEmbedding.subtypeVal
  exact isEmbedding_toEnv.of_comp_iff.1 h

theorem measurable_lft : Measurable (lft hL) := by
  have h : Measurable fun e : L => e.1 := measurable_subtype_coe
  exact (measurable_fst.comp h).prodMk ((measurable_fst.comp (measurable_snd.comp h)).prodMk
    (measurable_pi_iff.2 fun j => Measurable.subtype_mk ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp h)))))

theorem borel_of [SecondCountableTopology (LawL γ)] : BorelSpace L := by
  refine ⟨le_antisymm ?_ ?_⟩
  · refine measurable_iff_comap_le.1 ?_
    exact @measurable_of_continuous_env d L _ (borel _) (@BorelSpace.opensMeasurable _ _ (borel _) (@BorelSpace.mk _ _ (borel _) rfl)) _ continuous_subtype_val
  · rw [(isEmbedding_lft hL).isInducing.eq_induced, borel_comap, ← BorelSpace.measurable_eq (α := EnvL γ)]
    exact measurable_iff_comap_le.1 (measurable_lft hL)

/-- the law as a function of the limit -/
theorem meas_law [IsProbabilityMeasure γ] [BorelSpace L] (hlo : ∀ e ∈ L, ∀ᵐ p ∂(e.2.2 0).toMeasure, LimO p.2.1 ∧ LimO p.2.2) : Measurable fun e : L => law (e.1.2.2 0) := by
  have := compactSpace_famLSC (d := d)
  have := metrizableSpace_famLSC (d := d)
  have := borelSpace_famLSC (d := d)
  have := secondCountable_of_compact (FamLSC d)
  have hreg : ∀ e : L, ∀ᵐ p ∂law (e.1.2.2 0), IsLocallyRegular p.2.1 ∧ IsLocallyRegular p.2.2 := fun e => by
    have hm : MeasurableSet {p : Triple d | IsLocallyRegular p.2.1 ∧ IsLocallyRegular p.2.2} :=
      ((measurable_fst.comp measurable_snd) measurableSet_isLocallyRegular).inter ((measurable_snd.comp measurable_snd) measurableSet_isLocallyRegular)
    exact (ae_map_iff (aemeasurable_T3 (hlo e.1 e.2)) hm).2 ((hlo e.1 e.2).mono fun p hp => ⟨hp.1.reg, hp.2.reg⟩)
  refine (measurable_law_iff hreg).2 ?_
  have hg : Measurable fun p : Noise d × FamLSC d × FamLSC d => (p.1, psi p.2.1, psi p.2.2) :=
    measurable_fst.prodMk ((measurable_psi.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_psi.comp (measurable_snd.comp measurable_snd)))
  have e : (fun e : L => (law (e.1.2.2 0)).map trip) = fun e : L => (e.1.2.2 0).toMeasure.map fun p => (p.1, psi p.2.1, psi p.2.2) := funext fun e => by
    rw [law, AEMeasurable.map_map_of_aemeasurable measurable_trip.aemeasurable (aemeasurable_T3 (hlo e.1 e.2))]
    refine Measure.map_congr ?_
    filter_upwards [hlo e.1 e.2] with p hp
    exact Prod.ext rfl (Prod.ext hp.1.psi.2 hp.2.psi.2)
  rw [e]
  have hp : ∀ e : L, IsProbabilityMeasure (e.1.2.2 0).toMeasure := fun e => isProbabilityMeasure_of_mem (hL e.1 e.2 0)
  refine (Measure.measurable_map _ hg).comp (measurable_toMeasure (ν := fun e : L => e.1.2.2 0) fun m v Φ => Continuous.measurable ?_)
  have hc : Continuous fun e : L => e.1.2.2 0 := (continuous_apply 0).comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  exact continuous_iff_continuousAt.2 fun e => noiseLaw_tendsto_iff.1 (hc.tendsto e) m v Φ

end Set

variable [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem row_mem (S : Setup K P) {ψ : ℝ} (hψ : 0 ≤ ψ) {D : Distribution d → LSCMetric (Space d)} {B : Noise d → ExtMetric (Space d)} (hB : Sys14.IsBar S D B) (θ : Bool) (o : Option (Mollifier d)) (a : Scale → ℝ) (t : ℝ≥0) (j : ℕ) :
    (row S θ ψ D o a t).2.2 j ∈ lawSet (noiseLaw S) (FamLSC d × FamLSC d) := by
  have h := lawWith_mem (setup₀ S) (f := fun w => ((B w).fam, (pathMet ψ (nfld ψ (a (dep (t - j : ℝ≥0))) (finF (setup₀ S) θ o (t - j) w))).fam))
    ((measurable_fam.comp hB.measurable).prodMk (((continuous_pathFam hψ).comp (continuous_nfld ψ _)).measurable.comp ((fin_low (setup₀ S) θ o (t - j)).mono (HigherDimLQGMetric.wnsComplete_le _ _) le_rfl)))
  rw [noiseLaw_self (setup₀_W S)] at h
  change S.lawWith _ ∈ _
  rw [row_law S hψ hB]; exact h

theorem rowSet_mem (S : Setup K P) {ψ : ℝ} (hψ : 0 ≤ ψ) {D : Distribution d → LSCMetric (Space d)} {B : Noise d → ExtMetric (Space d)} (hB : Sys14.IsBar S D B) (θ : Bool) (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (ρ v : ℕ → ℝ) :
    ∀ e ∈ rowSet S θ ψ D o a ρ v, ∀ j, e.2.2 j ∈ lawSet (noiseLaw S) (FamLSC d × FamLSC d) := by
  rintro e ⟨m, t, -, -, -, -, h⟩ j
  exact mem_lawSet_of_tendsto (fun n => row_mem S hψ hB θ (o (m n)) (a (m n)) (t n) j) ((((continuous_apply j).comp (continuous_snd.comp continuous_snd)).tendsto e).comp h)

theorem top_rowSet (S : Setup K P) {ψ : ℝ} (hψ : 0 ≤ ψ) {D : Distribution d → LSCMetric (Space d)} {B : Noise d → ExtMetric (Space d)} (hB : Sys14.IsBar S D B) (θ : Bool) (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (ρ v : ℕ → ℝ)
    (hsub : ∀ (m : ℕ → ℕ) (t : ℕ → ℝ≥0), Tendsto m atTop atTop → Tendsto t atTop atTop → Tendsto (fun n => vk (ρ (m n)) / t n) atTop (𝓝 0) → (∀ n, (t n : ℝ) ≤ v (m n)) →
      ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ e ∈ rowSet S θ ψ D o a ρ v, Tendsto (fun n => row S θ ψ D (o (m (r n))) (a (m (r n))) (t (r n))) atTop (𝓝 e)) :
    CompactSpace (rowSet S θ ψ D o a ρ v) ∧ MetrizableSpace (rowSet S θ ψ D o a ρ v) ∧ BorelSpace (rowSet S θ ψ D o a ρ v) := by
  obtain ⟨u, N, h⟩ := exists_isCoded S
  have := (lawL_compact_metrizable h).1
  have := (lawL_compact_metrizable h).2
  have := secondCountable_of_compact (LawL (noiseLaw S))
  have hL := rowSet_mem S hψ hB θ o a ρ v
  have hemb := isEmbedding_lft hL
  have hmet : MetrizableSpace (rowSet S θ ψ D o a ρ v) := hemb.metrizableSpace
  refine ⟨?_, hmet, borel_of hL⟩
  let _ : MetricSpace (EnvL (noiseLaw S)) := metrizableSpaceMetric _
  let _ : MetricSpace (rowSet S θ ψ D o a ρ v) := metrizableSpaceMetric _
  let R : ℕ → ℝ≥0 → EnvL (noiseLaw S) := fun m t => ((row S θ ψ D (o m) (a m) t).1, (row S θ ψ D (o m) (a m) t).2.1, fun j => ⟨(row S θ ψ D (o m) (a m) t).2.2 j, row_mem S hψ hB θ (o m) (a m) t j⟩)
  have hR : ∀ m t, (R m t).toEnv = row S θ ψ D (o m) (a m) t := fun _ _ => rfl
  have hlim : ∀ (e : rowSet S θ ψ D o a ρ v) (m : ℕ → ℕ) (t : ℕ → ℝ≥0), Tendsto (fun n => row S θ ψ D (o (m n)) (a (m n)) (t n)) atTop (𝓝 e.1) → Tendsto (fun n => R (m n) (t n)) atTop (𝓝 (lft hL e)) := fun e m t h => by
    refine isEmbedding_toEnv.tendsto_nhds_iff.2 ?_
    exact h
  refine isCompact_univ_iff.1 (IsSeqCompact.isCompact fun e _ => ?_)
  have hk : ∀ k : ℕ, ∃ (M : ℕ) (s : ℝ≥0), k ≤ M ∧ (k : ℝ≥0) ≤ s ∧ vk (ρ M) / s < 1 / ((k : ℝ) + 1) ∧ (s : ℝ) ≤ v M ∧ dist (R M s) (lft hL (e k)) < 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨m, t, hm, ht, hr, hv, h⟩ := (e k).2
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨n, h1, h2, h3, h4⟩ := ((hm.eventually_ge_atTop k).and ((ht.eventually_ge_atTop (k : ℝ≥0)).and ((hr.eventually (gt_mem_nhds hpos)).and (Metric.tendsto_nhds.1 (hlim (e k) m t h) _ hpos)))).exists
    exact ⟨m n, t n, h1, h2, h3, hv n, h4⟩
  choose M s h1 h2 h3 h4 h5 using hk
  have hz : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨r, hr, e₀, he₀, hlim₀⟩ := hsub M s (tendsto_atTop_mono h1 tendsto_id) (tendsto_atTop_mono h2 tendsto_natCast_atTop_atTop)
    (squeeze_zero (fun k => div_nonneg (vk_nonneg _) (s k).2) (fun k => (h3 k).le) hz) h4
  refine ⟨⟨e₀, he₀⟩, mem_univ _, r, hr, hemb.tendsto_nhds_iff.2 ?_⟩
  refine tendsto_of_tendsto_of_dist (hlim ⟨e₀, he₀⟩ _ _ hlim₀) ?_
  exact squeeze_zero (fun k => dist_nonneg) (fun k => (h5 (r k)).le) (hz.comp hr.tendsto_atTop)

theorem cont_rowSys (S : Setup K P) (θ : Bool) (ψ : ℝ) (D : Distribution d → LSCMetric (Space d)) (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (ρ v : ℕ → ℝ) :
    Continuous (rowSys S θ ψ D o a ρ v).shift ∧ ∀ j, Continuous ((rowSys S θ ψ D o a ρ v).kD j) ∧ Continuous ((rowSys S θ ψ D o a ρ v).kE j) :=
  ⟨continuous_envShift.restrict (mapsTo_rowSet S θ ψ D o a ρ v), fun j => ⟨(continuous_apply j).comp (continuous_fst.comp continuous_subtype_val), (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))⟩⟩

end AlmostSureLFPP.Rws
