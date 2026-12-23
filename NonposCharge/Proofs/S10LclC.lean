import NonposCharge.Proofs.S10LclB
import NonposCharge.Proofs.S10CanC
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Proposition 10.5 (`prop:canonsystem`), (S4), third part: the joint limit

The fields `H_{j_i}` are included in the joint limit through an embedding `e` of `C(ℝ^d)` in the Hilbert cube. `XX d m` is the compact space of the values of
`((e(H_{j_i}))_i, (d_{t_n}, d_{s_n}), (e^{-ξH_{j_i}}·d_{t_n}, e^{-ξH_{j_i}}·d_{s_n})_i)`. `ae_tilt` identifies the limits of the metrics `e^{-ξH_j}·d_{t_n}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace unitInterval
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Lcl
open S10Loc S10Lim S10Can Sys

variable {d : ℕ}

theorem exists_eH (d : ℕ) : ∃ F : C(Space d, ℝ) → ℕ → I, IsEmbedding F := by
  let _ := metrizableSpaceMetric C(Space d, ℝ)
  exact Metric.PiNatEmbed.exists_embedding_to_hilbert_cube

/-- An embedding of `C(ℝ^d)` in the Hilbert cube. -/
def eH (d : ℕ) : C(Space d, ℝ) → ℕ → I := (exists_eH d).choose

theorem isEmbedding_eH : IsEmbedding (eH d) := (exists_eH d).choose_spec

theorem exists_eL (F : Polycube d) : ∃ e : LSCOn F.1 → ℕ → I, IsEmbedding e := by
  have := (lscOn_compact_metrizable F.1).1
  have := (lscOn_compact_metrizable F.1).2
  let _ := metrizableSpaceMetric (LSCOn F.1)
  have := secondCountable_of_compact (LSCOn F.1)
  exact Metric.PiNatEmbed.exists_embedding_to_hilbert_cube

/-- An embedding of `LSC(F)` in the Hilbert cube. -/
def eL (F : Polycube d) : LSCOn F.1 → ℕ → I := (exists_eL F).choose

theorem isEmbedding_eL (F : Polycube d) : IsEmbedding (eL F) := (exists_eL F).choose_spec

theorem measurableEmbedding_eL (F : Polycube d) : MeasurableEmbedding (eL F) := by
  have := (lscOn_compact_metrizable F.1).1
  exact ((isEmbedding_eL F).continuous.isClosedEmbedding (isEmbedding_eL F).injective).measurableEmbedding

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The limits of the metrics `e^{-ξH_j}·d_{t_n}` on polycubes in `U`. `c`, `a`, `b` are the coordinates of the limit which belong to `H_j`, `d_{t_n}` and `e^{-ξH_j}·d_{t_n}`. -/
theorem ae_tilt (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop)
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {f : ℕ → Ω → X} (hf : ∀ n, Measurable (f n)) {ν : NoiseLaw d X}
    (hlim : Tendsto (fun n => S.lawWith (f n)) atTop (𝓝 ν)) (j : ℕ) {c : X → ℕ → I} {a b : X → FamLSC d} (hc : Continuous c) (hcm : Measurable c)
    (ha : Continuous a) (ham : Measurable a) (hb : Continuous b) (hbm : Measurable b) (hcf : ∀ n ω, c (f n ω) = eH d (S.sharp (j : ℝ≥0) ω))
    (haf : ∀ n ω, a (f n ω) = (S.dMet ξ (t n) ω).fam) (hbf : ∀ n ω, b (f n ω) = (tl S ξ j (t n) ω).fam)
    (hν : ∀ᵐ p ∂ν.toMeasure, c p.2 = eH d (lev S p.1 j)) :
    ∀ᵐ p ∂ν.toMeasure, ∀ (U : Set (Space d)) (F : Polycube d), IsOpen U → (F : Set (Space d)) ⊆ U →
      (weylMet (famMet (a p.2)) fun x => Real.exp (-ξ * lev S p.1 j x)).fam F = resPsi U F fun G => b p.2 G.1 := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  filter_upwards [ae_good hd K hξ hq S ht hf hlim (g := fun x => (c x, a x, b x)) (hc.prodMk (ha.prodMk hb)) (hcm.prodMk (ham.prodMk hbm)), hν] with p hp hp'
  obtain ⟨n, ω, hD, h⟩ := hp
  intro U F hU hF
  have h1 : Tendsto (fun k => c (f (n k) (ω k))) atTop (𝓝 (c p.2)) := (continuous_fst.tendsto _).comp h
  have h2 : Tendsto (fun k => a (f (n k) (ω k))) atTop (𝓝 (a p.2)) := ((continuous_fst.comp continuous_snd).tendsto _).comp h
  have h3 : Tendsto (fun k => b (f (n k) (ω k))) atTop (𝓝 (b p.2)) := ((continuous_snd.comp continuous_snd).tendsto _).comp h
  simp only [hcf, haf, hbf] at h1 h2 h3
  rw [hp'] at h1
  have h4 : Tendsto (fun k => S.sharp (j : ℝ≥0) (ω k)) atTop (𝓝 (lev S p.1 j)) := isEmbedding_eH.tendsto_nhds_iff.2 h1
  have hg : Tendsto (fun k => ξ • (-S.sharp (j : ℝ≥0) (ω k))) atTop (𝓝 (ξ • (-lev S p.1 j))) := h4.neg.const_smul ξ
  have hM := tendsto_pi_nhds.1 h2
  have hM' := tendsto_pi_nhds.1 h3
  have e1 : (weylMet (famMet (a p.2)) fun x => Real.exp (-ξ * lev S p.1 j x)) = weylMet (famMet (a p.2)) (ew (ξ • (-lev S p.1 j))) :=
    congrArg _ (funext fun x => congrArg Real.exp (by
      change _ = ξ * -(lev S p.1 j x); ring))
  rw [e1, ← hD.famMet_weyl hM hg hM']
  exact resPsi_eq (hD.weyl hg) hM' hU hF

/-! ### The space of the joint limit -/

/-- `((e(H_{j_i}))_i, (d_t, d_s), (e^{-ξH_{j_i}}·d_t, e^{-ξH_{j_i}}·d_s)_i)` -/
abbrev XX (d m : ℕ) := (Fin m → ℕ → I) × (FamLSC d × FamLSC d) × (Fin m → FamLSC d × FamLSC d)

instance topFF : TopologicalSpace (FamLSC d × FamLSC d) := instTopologicalSpaceProd
instance topFFm {m : ℕ} : TopologicalSpace (Fin m → FamLSC d × FamLSC d) := Pi.topologicalSpace
instance topR {m : ℕ} : TopologicalSpace ((FamLSC d × FamLSC d) × (Fin m → FamLSC d × FamLSC d)) := instTopologicalSpaceProd
instance topXX {m : ℕ} : TopologicalSpace (XX d m) := instTopologicalSpaceProd

/-- The approximations. -/
def app (S : Setup K P) (ξ : ℝ) {m : ℕ} (j : Fin m → ℕ) (t s : ℝ≥0) (ω : Ω) : XX d m :=
  (fun i => eH d (S.sharp (j i : ℝ≥0) ω), ((S.dMet ξ t ω).fam, (S.dMet ξ s ω).fam), fun i => ((tl S ξ (j i) t ω).fam, (tl S ξ (j i) s ω).fam))

theorem measurable_cube (S : Setup K P) {m : ℕ} (j : Fin m → ℕ) : Measurable fun (ω : Ω) i => eH d (S.sharp (j i : ℝ≥0) ω) :=
  measurable_pi_iff.2 fun _ => isEmbedding_eH.continuous.measurable.comp (S.measurable_sharp _)

theorem measurable_app (S : Setup K P) {ξ : ℝ} (hξ : 0 ≤ ξ) {m : ℕ} (j : Fin m → ℕ) (t s : ℝ≥0) : Measurable (app S ξ j t s) :=
  (measurable_cube S j).prodMk (((measurable_dMet_fam S hξ t).prodMk (measurable_dMet_fam S hξ s)).prodMk
    (measurable_pi_iff.2 fun _ => (measurable_tl S hξ _ t).prodMk (measurable_tl S hξ _ s)))

/-- The joint limit law and its properties. -/
theorem exists_joint (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) (ω : S.limitSet ξ) {m : ℕ} (j : Fin m → ℕ) :
    ∃ (t s : ℕ → ℝ≥0) (ν : NoiseLaw d (XX d m)), Tendsto t atTop atTop ∧ Tendsto s atTop atTop ∧ IsProbabilityMeasure ν.toMeasure ∧
      Tendsto (fun n => S.lawWith (app S ξ j (t n) (s n))) atTop (𝓝 ν) ∧ (ω.1.2.2 0).toMeasure = ν.toMeasure.map (fun p => (p.1, p.2.2.1)) ∧
      ∀ i, ∀ᵐ p ∂ν.toMeasure, ∀ (U : Set (Space d)) (F : Polycube d), IsOpen U → (F : Set (Space d)) ⊆ U →
        (weylMet (famMet p.2.2.1.1) fun x => Real.exp (-ξ * lev S p.1 (j i) x)).fam F = resPsi U F (fun G => (p.2.2.2 i).1 G.1) ∧
        (weylMet (famMet p.2.2.1.2) fun x => Real.exp (-ξ * lev S p.1 (j i) x)).fam F = resPsi U F (fun G => (p.2.2.2 i).2 G.1) := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  obtain ⟨t, s, ht, hs, h⟩ := ω.2
  have h0 : Tendsto (fun n => S.lawWith fun ω => ((S.dMet ξ (t n) ω).fam, (S.dMet ξ (s n) ω).fam)) atTop (𝓝 (ω.1.2.2 0)) := by
    have h1 := (((continuous_apply 0).comp (continuous_snd.comp continuous_snd)).tendsto ω.1).comp h
    simpa only [Setup.env, Function.comp_def, Nat.cast_zero, tsub_zero] using h1
  have hA : ∀ n, Measurable (app S ξ j (t n) (s n)) := fun n => measurable_app S hξ.le j _ _
  obtain ⟨φ, hφ, ν, hνm, hν⟩ := exists_subseq S hA
  have hνP := isProbabilityMeasure_of_mem hνm
  have hP0 : IsProbabilityMeasure (ω.1.2.2 0).toMeasure := isProbabilityMeasure_of_mem (snd_mem_of_mem_limitSet S hξ.le ω.2 0)
  have hW := measurable_noise S
  -- the marginal
  have g1 : Continuous fun x : XX d m => x.2.1 := continuous_fst.comp continuous_snd
  have hm1 : (ω.1.2.2 0).toMeasure = ν.toMeasure.map (Prod.map id fun x : XX d m => x.2.1) := by
    have h1 := tendsto_map hν g1 g1.measurable
    exact limit_unique (ν' := ⟨ν.toMeasure.map (Prod.map id fun x : XX d m => x.2.1)⟩) (h0.comp hφ.tendsto_atTop) (h1.congr fun n => NoiseLaw.ext
      (Measure.map_map (measurable_id.prodMap g1.measurable) (hW.prodMk (hA _))))
  -- the fields
  have hq0 := measurable_cube S j
  have hP1 := S.isProbabilityMeasure_lawWith hq0.aemeasurable
  have hm2 : (S.lawWith fun ω i => eH d (S.sharp (j i : ℝ≥0) ω)).toMeasure = ν.toMeasure.map (Prod.map id (Prod.fst : XX d m → _)) := by
    have h1 := tendsto_map hν (g := (Prod.fst : XX d m → _)) continuous_fst measurable_fst
    exact limit_unique (ν' := ⟨ν.toMeasure.map (Prod.map id (Prod.fst : XX d m → _))⟩) tendsto_const_nhds (h1.congr fun n => NoiseLaw.ext
      (Measure.map_map (measurable_id.prodMap measurable_fst) (hW.prodMk (hA _))))
  have hlev : ∀ i, ∀ᵐ p ∂ν.toMeasure, p.2.1 i = eH d (lev S p.1 (j i)) := fun i => by
    have hms : MeasurableSet {r : Noise d × (Fin m → ℕ → I) | r.2 i = eH d (lev S r.1 (j i))} :=
      measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
        (isEmbedding_eH.continuous.measurable.comp ((measurable_pi_apply (j i)).comp ((measurable_lev S).comp measurable_fst)))
    have h1 : ∀ᵐ r ∂(S.lawWith fun ω i => eH d (S.sharp (j i : ℝ≥0) ω)).toMeasure, r.2 i = eH d (lev S r.1 (j i)) := by
      refine (ae_map_iff (hW.prodMk hq0).aemeasurable hms).2 ?_
      filter_upwards [ae_lev S] with o ho
      exact congrArg (eH d) (ContinuousMap.ext fun x => congrFun (congrFun ho (j i)) x)
    rw [hm2] at h1
    exact ae_of_ae_map (measurable_id.prodMap measurable_fst).aemeasurable h1
  refine ⟨t ∘ φ, s ∘ φ, ν, ht.comp hφ.tendsto_atTop, hs.comp hφ.tendsto_atTop, hνP, hν, hm1, fun i => ?_⟩
  have c1 : Continuous fun x : XX d m => x.1 i := by fun_prop
  have c2 : Continuous fun x : XX d m => x.2.1.1 := by fun_prop
  have c3 : Continuous fun x : XX d m => x.2.1.2 := by fun_prop
  have c4 : Continuous fun x : XX d m => (x.2.2 i).1 := by fun_prop
  have c5 : Continuous fun x : XX d m => (x.2.2 i).2 := by fun_prop
  filter_upwards [ae_tilt hd hξ hq S (ht.comp hφ.tendsto_atTop) (fun n => hA (φ n)) hν (j i) c1 c1.measurable c2 c2.measurable c4 c4.measurable
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (hlev i),
    ae_tilt hd hξ hq S (hs.comp hφ.tendsto_atTop) (fun n => hA (φ n)) hν (j i) c1 c1.measurable c3 c3.measurable c5 c5.measurable
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (hlev i)] with p h1 h2 U F hU hF
  exact ⟨h1 U F hU hF, h2 U F hU hF⟩

end NonposCharge.Proofs.S10Lcl
