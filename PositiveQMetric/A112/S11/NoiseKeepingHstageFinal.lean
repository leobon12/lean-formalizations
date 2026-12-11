import PositiveQMetric.S11.NoiseKeepingHstageFinal
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.S11.CubeCoordinates
import PositiveQMetric.A112.S11.FieldPairings
import PositiveQMetric.A112.S11.FieldPairingsAssembly
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization
import PositiveQMetric.A112.S11.NoiseKeeping
import PositiveQMetric.A112.S11.NoiseKeepingHstage
import PositiveQMetric.A112.S11.NoiseKeepingStage
import PositiveQMetric.A112.S12.BridgedLFPP
import PositiveQMetric.A112.S12.BridgedLFPPProbability

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.S11.NoiseKeepingHstageFinal` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly

attribute [local instance] epigraphBorel lscMetricTopology lscMetricMeasurable

attribute [local irreducible] stagePhi coarseIdx

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}

namespace SrcCouplingA

variable (C : SrcCouplingA p ε I2 I8)

/-- **Conditional independence of a valid rational stage given the limiting noise.** -/
theorem ratStage_iCondIndepFunA (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p) (I3 : S11PointMomentLFPP p)
    (st : RatStage p.d) (hst : StageValid st) :
    iCondIndepFun (MeasurableSpace.comap C.noiseLim inferInstance)
      C.measurable_noiseLim.comap_le
      (fun i x => S12.Backward.intrinsicRationalArray
        (C.toPairing.base.lfppBorelMetric x).toExtMetric (st.2.1 i).openSet) C.P := by
  obtain ⟨k₀, hk₀⟩ := C.toPairing.base.ae_good hQ hε I1 I2c I3
  choose Nb hNb using fun i : Fin st.1 => exists_nat_bound_polycube (st.2.1 i)
  obtain ⟨Rρ, hRρ⟩ := exists_mollifier_radius p.ρ
  have hεt : Tendsto (fun n => (ε n).1 * Rρ) atTop (𝓝 0) := by
    simpa using (tendsto_comap_iff.mp hε).mul_const Rρ
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hεt.eventually (gt_mem_nhds st.b_pos))
  obtain ⟨G, hGm, hrel⟩ := stage_noise_rel st hst
  have hindep := fun n (hn : N0 ≤ n) => stage_prelimit_independence p ε st hst hRρ (hN0 n hn)
  have hH : Measurable fun y : ℕ → ℝ =>
      ((fun i => stageBx p.d st i y), stageX0 p.d st y) :=
    (measurable_pi_iff.mpr fun i => (continuous_stageBx p.d st i).measurable).prodMk
      (continuous_stageX0 p.d st).measurable
  have hrelLim : ∀ᵐ x ∂C.P, C.noiseLim x =
      G ((fun i => stageBx p.d st i (C.noiseLim x)), stageX0 p.d st (C.noiseLim x)) :=
    C.ae_noiseLim (R := fun y => y = G ((fun i => stageBx p.d st i y), stageX0 p.d st y))
      (measurableSet_eq_fun measurable_id (hGm.comp hH)) hrel
  refine stage_iCondIndepFun_noiseLimA (S := fun _ => ℕ → ℝ)
    (T := fun i => BlockIdx p.d st i → ℝ≥0∞) (Zc := fun _ => S12.RationalPairArray p.d)
    (Cs := ℕ → ℝ) C (fun i => stageBx p.d st i)
    (fun i => continuous_stageBx p.d st i) (fun i => stageBf p.d st i)
    (fun i => continuous_stageBf p.d st i) (stageX0 p.d st) (continuous_stageX0 p.d st) N0
    (fun n hn => (hindep n hn).1) (fun n hn => (hindep n hn).2) G hGm hrel
    (fun i (x : ((Fin st.1 → ℕ → ℝ) × (ℕ → ℝ)) × (BlockIdx p.d st i → ℝ≥0∞)) =>
      stagePhi st i (Nb i) (G x.1) x.2)
    (fun i => (measurable_stagePhi st i (Nb i)).comp
      ((hGm.comp measurable_fst).prodMk measurable_snd))
    _ (fun i => C.toPairing.base.measurable_lfpp_intrinsic_bounded (st.2.1 i).isOpen
      (st.2.1 i).isBounded) (fun i => ?_)
  filter_upwards [C.ae_codeA hε k₀ hk₀ st i (hNb i), hrelLim] with x h1 h2
  rw [h1]
  rw [← h2]

/-- An enumeration of the rational cubes. -/
def ratCubeEnumA (d : ℕ) : ℕ → RationalCube d :=
  (exists_surjective_nat (RationalCube d)).choose

theorem ratCubeEnum_surjectiveA (d : ℕ) : Function.Surjective (ratCubeEnumA d) :=
  (exists_surjective_nat (RationalCube d)).choose_spec

/-- The `k`-th rational exhaustion of an open set: the first `k` rational cubes whose closed cube
lies inside it. -/
def ratExhaustA {d : ℕ} (U : Set (Space d)) (k : ℕ) : RationalPolycube d := by
  classical
  exact ((Finset.range k).image (ratCubeEnumA d)).filter fun c => c.closedSet ⊆ U

theorem closure_ratExhaust_subsetA {d : ℕ} (U : Set (Space d)) (k : ℕ) :
    closure (ratExhaustA U k).openSet ⊆ U := by
  classical
  exact RationalPolycube.closure_subset fun c hc =>
    (c.closure_subset_closedSet).trans (Finset.mem_filter.mp hc).2

theorem monotone_ratExhaustA {d : ℕ} (U : Set (Space d)) :
    Monotone fun k => (ratExhaustA U k).openSet := by
  classical
  intro k k' hkk' x hx
  simp only [RationalPolycube.openSet, mem_iUnion] at hx ⊢
  obtain ⟨c, hc, hxc⟩ := hx
  refine ⟨c, ?_, hxc⟩
  simp only [ratExhaustA, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hc ⊢
  obtain ⟨⟨m, hm, rfl⟩, hcU⟩ := hc
  exact ⟨⟨m, lt_of_lt_of_le hm hkk', rfl⟩, hcU⟩

theorem iUnion_ratExhaustA {d : ℕ} {U : Set (Space d)} (hU : IsOpen U) :
    ⋃ k, (ratExhaustA U k).openSet = U := by
  classical
  apply subset_antisymm
  · exact iUnion_subset fun k => subset_closure.trans (closure_ratExhaust_subsetA U k)
  · intro x hx
    obtain ⟨c, hxc, hcU⟩ := exists_rationalCube_closedSubset hU hx
    obtain ⟨m, rfl⟩ := ratCubeEnum_surjectiveA d c
    refine mem_iUnion.mpr ⟨m + 1, ?_⟩
    simp only [RationalPolycube.openSet, mem_iUnion]
    refine ⟨ratCubeEnumA d m, ?_, hxc⟩
    simp only [ratExhaustA, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    exact ⟨⟨m, Nat.lt_succ_self m, rfl⟩, hcU⟩

/-- **Bounded open sets with pairwise disjoint closures have conditionally independent intrinsic
codes given the limiting noise.** -/
theorem boundedOpen_iCondIndepFunA (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p) (I3 : S11PointMomentLFPP p)
    {ι : Type*} [Fintype ι] (V : ι → Set (Space p.d)) (hVo : ∀ i, IsOpen (V i))
    (hVd : Pairwise fun i j => Disjoint (closure (V i)) (closure (V j))) :
    iCondIndepFun (MeasurableSpace.comap C.noiseLim inferInstance)
      C.measurable_noiseLim.comap_le
      (fun i x => S12.Backward.intrinsicRationalArray
        (C.toPairing.base.lfppBorelMetric x).toExtMetric (V i)) C.P := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Pk : ℕ → Fin (Fintype.card ι) → RationalPolycube p.d := fun k a => ratExhaustA (V (e.symm a)) k
  have hstage : ∀ k, iCondIndepFun (MeasurableSpace.comap C.noiseLim inferInstance)
      C.measurable_noiseLim.comap_le
      (fun i x => S12.Backward.intrinsicRationalArray
        (C.toPairing.base.lfppBorelMetric x).toExtMetric (ratExhaustA (V i) k).openSet) C.P := by
    intro k
    have hdisj : Pairwise fun a b => Disjoint (closure (Pk k a).openSet) (closure (Pk k b).openSet) :=
      fun a b hab => (hVd (e.symm.injective.ne hab)).mono
        ((closure_ratExhaust_subsetA _ k).trans subset_closure)
        ((closure_ratExhaust_subsetA _ k).trans subset_closure)
    obtain ⟨s, hs⟩ := exists_stageValid (Pk k) hdisj
    have h := C.ratStage_iCondIndepFunA hQ hε I1 I2c I3 ⟨Fintype.card ι, Pk k, s⟩ hs
    have h' := (Kernel.iIndepFun_precomp_of_bijective (g := e) e.bijective).mpr h
    have hfun : (fun i x => S12.Backward.intrinsicRationalArray
        (C.toPairing.base.lfppBorelMetric x).toExtMetric (ratExhaustA (V i) k).openSet) =
        fun i x => S12.Backward.intrinsicRationalArray
          (C.toPairing.base.lfppBorelMetric x).toExtMetric
          ((⟨Fintype.card ι, (Pk k, s)⟩ : RatStage p.d).2.1 (e i)).openSet := by
      funext i x
      simp only [Pk, Equiv.symm_apply_apply]
    unfold iCondIndepFun
    convert h' using 1
    funext i x
    simp only [Pk, Equiv.symm_apply_apply]
  exact intrinsic_iCondIndepFun_of_ae_continuous C.P
    (fun x => (C.toPairing.base.lfppBorelMetric x).toExtMetric)
    (C.toPairing.base.ae_continuous_lfppBorelMetric hQ hε I1 I2c I3) V
    (fun i k => (ratExhaustA (V i) k).openSet) (fun i k => (ratExhaustA (V i) k).isOpen)
    (fun i => monotone_ratExhaustA (V i)) (fun i => iUnion_ratExhaustA (hVo i))
    (fun i k => C.toPairing.base.measurable_lfpp_intrinsic_bounded (ratExhaustA (V i) k).isOpen
      (ratExhaustA (V i) k).isBounded)
    _ C.measurable_noiseLim.comap_le hstage

/-- **S15's `StageConditionalProductInput` for the actual LFPP limit**, with `W` the limiting noise
and `X` the Borel limit metric. -/
theorem lfpp_stageConditionalProductInputA (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p) (I3 : S11PointMomentLFPP p) :
    S15.StageConditionalProductInput C.P C.noiseLim C.measurable_noiseLim
      C.toPairing.base.lfppBorelMetric (fun m => m.toExtMetric) := by
  intro ι _ V hVo _ hVd
  exact C.boundedOpen_iCondIndepFunA hQ hε I1 I2c I3 V hVo hVd

end SrcCouplingA

end PositiveQMetric.S11

