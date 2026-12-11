import PositiveQMetric.S11.NoiseKeepingHstage
import PositiveQMetric.S15.BridgedProducts

/-!
# `hstage`, `StageConditionalProductInput` and Proposition 12.17 on the noise-keeping coupling

Part B of SV-12.16/12.17 (Proposition 12.17, paper pp. 49–50) on the noise-keeping coupling of the
white-noise source model.

* `exists_stageValid`: finitely many rational polycube buffers with pairwise disjoint closures form
  a valid stage at some dyadic fine scale.
* `ratStage_iCondIndepFun`: the intrinsic codes of a valid rational stage are conditionally
  independent given the limiting noise. This combines `hcode` (`SrcCoupling.ae_code`), the
  prelimit block independence and `hrel` with `stage_iCondIndepFun_noiseLim`.
* `boundedOpen_iCondIndepFun`: the same for finitely many **bounded open** sets with pairwise
  disjoint closures, by exhaustion with rational polycubes and S12's antitone limit.
* `lfpp_stageConditionalProductInput`: S15's `StageConditionalProductInput` for the actual LFPP limit
  (`W` = limiting noise, `X` = Borel limit metric).
* `lfpp_hstage`: PR-SV-12's `hstage` in the exact form of `lfpp_intrinsic_iCondIndepFun`, for stage
  buffers with pairwise disjoint closures at each stage, with `m' = σ(limiting noise)`.
* `lfpp_disjointOpen_iCondIndepFun`: **Proposition 12.17 on the coupling.** For any pairwise
  disjoint open sets (touching boundaries allowed), the actual intrinsic codes of the limit are
  conditionally independent given the limiting noise.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly

attribute [local instance] epigraphBorel lscMetricTopology lscMetricMeasurable

-- The stage transform contains a `Nat.find`; unification must never unfold it.
attribute [local irreducible] stagePhi coarseIdx

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

/-! ### Valid stages -/

/-- Buffers with pairwise disjoint closures form a valid stage at some dyadic scale. -/
theorem exists_stageValid {d : ℕ} [NeZero d] {n : ℕ} (P : Fin n → RationalPolycube d)
    (hP : Pairwise fun i j => Disjoint (closure (P i).openSet) (closure (P j).openSet)) :
    ∃ s : ℕ, StageValid (⟨n, P, s⟩ : RatStage d) := by
  classical
  have hr : ∀ i j : Fin n, ∃ r : ℝ, 0 < r ∧ (i ≠ j → ∀ x ∈ closure (P i).openSet,
      ∀ y ∈ closure (P j).openSet, r ≤ dist x y) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun h => absurd hij h⟩
    · obtain ⟨r, hr0, hrlt⟩ := Metric.exists_pos_forall_lt_edist (P i).isCompact_closure
        isClosed_closure (hP hij)
      refine ⟨r, by exact_mod_cast hr0, fun _ x hx y hy => ?_⟩
      have h := hrlt x hx y hy
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.2).mp h).le
  choose r hr0 hsep using hr
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i j, δ ≤ r i j := by
    by_cases hn : Nonempty (Fin n × Fin n)
    · obtain ⟨ij, -, hmin⟩ := Finset.univ.exists_min_image (fun ij : Fin n × Fin n => r ij.1 ij.2)
        (Finset.univ_nonempty_iff.mpr hn)
      exact ⟨r ij.1 ij.2, hr0 _ _, fun i j => hmin (i, j) (Finset.mem_univ _)⟩
    · refine ⟨1, one_pos, fun i j => absurd ⟨(i, j)⟩ hn⟩
  have hR := srcR_pos d
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (2 * (srcR d + 1)) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨s, δ, ?_, fun i j hij x hx y hy => (hδ i j).trans (hsep i j hij x hx y hy)⟩
  change 2 * (srcR d * (1 / 2 : ℝ) ^ s + (1 / 2 : ℝ) ^ s) < δ
  rw [lt_div_iff₀ (by positivity)] at hs
  nlinarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) s]

namespace SrcCoupling

variable (C : SrcCoupling p ε I2 I8)

/-- **Conditional independence of a valid rational stage given the limiting noise.** -/
theorem ratStage_iCondIndepFun (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales)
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
  refine stage_iCondIndepFun_noiseLim (S := fun _ => ℕ → ℝ)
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
  filter_upwards [C.ae_code hε k₀ hk₀ st i (hNb i), hrelLim] with x h1 h2
  rw [h1]
  rw [← h2]

/-! ### Exhaustion by rational polycubes -/

/-- An enumeration of the rational cubes. -/
def ratCubeEnum (d : ℕ) : ℕ → RationalCube d :=
  (exists_surjective_nat (RationalCube d)).choose

theorem ratCubeEnum_surjective (d : ℕ) : Function.Surjective (ratCubeEnum d) :=
  (exists_surjective_nat (RationalCube d)).choose_spec

/-- The `k`-th rational exhaustion of an open set: the first `k` rational cubes whose closed cube
lies inside it. -/
def ratExhaust {d : ℕ} (U : Set (Space d)) (k : ℕ) : RationalPolycube d := by
  classical
  exact ((Finset.range k).image (ratCubeEnum d)).filter fun c => c.closedSet ⊆ U

theorem closure_ratExhaust_subset {d : ℕ} (U : Set (Space d)) (k : ℕ) :
    closure (ratExhaust U k).openSet ⊆ U := by
  classical
  exact RationalPolycube.closure_subset fun c hc =>
    (c.closure_subset_closedSet).trans (Finset.mem_filter.mp hc).2

theorem monotone_ratExhaust {d : ℕ} (U : Set (Space d)) :
    Monotone fun k => (ratExhaust U k).openSet := by
  classical
  intro k k' hkk' x hx
  simp only [RationalPolycube.openSet, mem_iUnion] at hx ⊢
  obtain ⟨c, hc, hxc⟩ := hx
  refine ⟨c, ?_, hxc⟩
  simp only [ratExhaust, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hc ⊢
  obtain ⟨⟨m, hm, rfl⟩, hcU⟩ := hc
  exact ⟨⟨m, lt_of_lt_of_le hm hkk', rfl⟩, hcU⟩

theorem iUnion_ratExhaust {d : ℕ} {U : Set (Space d)} (hU : IsOpen U) :
    ⋃ k, (ratExhaust U k).openSet = U := by
  classical
  apply subset_antisymm
  · exact iUnion_subset fun k => subset_closure.trans (closure_ratExhaust_subset U k)
  · intro x hx
    obtain ⟨c, hxc, hcU⟩ := exists_rationalCube_closedSubset hU hx
    obtain ⟨m, rfl⟩ := ratCubeEnum_surjective d c
    refine mem_iUnion.mpr ⟨m + 1, ?_⟩
    simp only [RationalPolycube.openSet, mem_iUnion]
    refine ⟨ratCubeEnum d m, ?_, hxc⟩
    simp only [ratExhaust, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    exact ⟨⟨m, Nat.lt_succ_self m, rfl⟩, hcU⟩

/-- **Bounded open sets with pairwise disjoint closures have conditionally independent intrinsic
codes given the limiting noise.** -/
theorem boundedOpen_iCondIndepFun (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p) (I3 : S11PointMomentLFPP p)
    {ι : Type*} [Fintype ι] (V : ι → Set (Space p.d)) (hVo : ∀ i, IsOpen (V i))
    (hVd : Pairwise fun i j => Disjoint (closure (V i)) (closure (V j))) :
    iCondIndepFun (MeasurableSpace.comap C.noiseLim inferInstance)
      C.measurable_noiseLim.comap_le
      (fun i x => S12.Backward.intrinsicRationalArray
        (C.toPairing.base.lfppBorelMetric x).toExtMetric (V i)) C.P := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Pk : ℕ → Fin (Fintype.card ι) → RationalPolycube p.d := fun k a => ratExhaust (V (e.symm a)) k
  have hstage : ∀ k, iCondIndepFun (MeasurableSpace.comap C.noiseLim inferInstance)
      C.measurable_noiseLim.comap_le
      (fun i x => S12.Backward.intrinsicRationalArray
        (C.toPairing.base.lfppBorelMetric x).toExtMetric (ratExhaust (V i) k).openSet) C.P := by
    intro k
    have hdisj : Pairwise fun a b => Disjoint (closure (Pk k a).openSet) (closure (Pk k b).openSet) :=
      fun a b hab => (hVd (e.symm.injective.ne hab)).mono
        ((closure_ratExhaust_subset _ k).trans subset_closure)
        ((closure_ratExhaust_subset _ k).trans subset_closure)
    obtain ⟨s, hs⟩ := exists_stageValid (Pk k) hdisj
    have h := C.ratStage_iCondIndepFun hQ hε I1 I2c I3 ⟨Fintype.card ι, Pk k, s⟩ hs
    have h' := (Kernel.iIndepFun_precomp_of_bijective (g := e) e.bijective).mpr h
    have hfun : (fun i x => S12.Backward.intrinsicRationalArray
        (C.toPairing.base.lfppBorelMetric x).toExtMetric (ratExhaust (V i) k).openSet) =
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
    (fun i k => (ratExhaust (V i) k).openSet) (fun i k => (ratExhaust (V i) k).isOpen)
    (fun i => monotone_ratExhaust (V i)) (fun i => iUnion_ratExhaust (hVo i))
    (fun i k => C.toPairing.base.measurable_lfpp_intrinsic_bounded (ratExhaust (V i) k).isOpen
      (ratExhaust (V i) k).isBounded)
    _ C.measurable_noiseLim.comap_le hstage

/-- **S15's `StageConditionalProductInput` for the actual LFPP limit**, with `W` the limiting noise
and `X` the Borel limit metric. -/
theorem lfpp_stageConditionalProductInput (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p) (I3 : S11PointMomentLFPP p) :
    S15.StageConditionalProductInput C.P C.noiseLim C.measurable_noiseLim
      C.toPairing.base.lfppBorelMetric (fun m => m.toExtMetric) := by
  intro ι _ V hVo _ hVd
  exact C.boundedOpen_iCondIndepFun hQ hε I1 I2c I3 V hVo hVd

/-- **PR-SV-12's `hstage`** (`lfpp_intrinsic_iCondIndepFun`) on the coupling, with
`m' = σ(limiting noise)`: at every stage, buffers with pairwise disjoint closures. -/
theorem lfpp_hstage (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p) (I3 : S11PointMomentLFPP p)
    {ι : Type*} (V : ι → ℕ → Set (Space p.d)) (hVopen : ∀ i k, IsOpen (V i k))
    (hVd : ∀ k, Pairwise fun i j => Disjoint (closure (V i k)) (closure (V j k))) :
    ∀ k, iCondIndepFun (MeasurableSpace.comap C.noiseLim inferInstance)
      C.measurable_noiseLim.comap_le
      (fun i ω => S12.Backward.intrinsicRationalArray
        (C.toPairing.base.lfppBorelMetric ω).toExtMetric (V i k)) C.P := by
  intro k
  exact @S15.kernel_iIndepFun_of_finset _ _ ι (MeasurableSpace.comap C.noiseLim inferInstance)
    _ _ _ _ _ _ fun s => C.boundedOpen_iCondIndepFun hQ hε I1 I2c I3 (fun i : s => V i k)
      (fun i => hVopen i k) fun i j hij => hVd k (Subtype.coe_injective.ne hij)

/-- **Proposition 12.17 for the actual LFPP limit on the noise-keeping coupling.** For pairwise
disjoint open sets (touching boundaries allowed), the actual intrinsic codes of the limit are
conditionally independent given the limiting noise. -/
theorem lfpp_disjointOpen_iCondIndepFun (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p) (I3 : S11PointMomentLFPP p)
    {ι : Type*} (U : ι → Set (Space p.d)) (hUo : ∀ i, IsOpen (U i))
    (hUd : Pairwise fun i j => Disjoint (U i) (U j)) :
    iCondIndepFun (MeasurableSpace.comap C.noiseLim inferInstance)
      C.measurable_noiseLim.comap_le
      (fun i x => S12.Backward.intrinsicRationalArray
        (C.toPairing.base.lfppBorelMetric x).toExtMetric (U i)) C.P := by
  have hVd : ∀ k, Pairwise fun i j => Disjoint (closure (S15.stageBuffer (U i) k))
      (closure (S15.stageBuffer (U j) k)) := fun k i j hij =>
    (hUd hij).mono (S15.closure_stageBuffer_subset (U i) k) (S15.closure_stageBuffer_subset (U j) k)
  exact lfpp_intrinsic_iCondIndepFun C.toPairing.base hQ hε I1 I2c I3 U
    (fun i k => S15.stageBuffer (U i) k) (fun i k => S15.isOpen_stageBuffer (U i) k)
    (fun i k => S15.isBounded_stageBuffer (U i) k) (fun i => S15.monotone_stageBuffer (U i))
    (fun i => S15.iUnion_stageBuffer (hUo i)) _ C.measurable_noiseLim.comap_le
    (C.lfpp_hstage hQ hε I1 I2c I3 (fun i k => S15.stageBuffer (U i) k)
      (fun i k => S15.isOpen_stageBuffer (U i) k) hVd)

end SrcCoupling

/-- **§§12.1–12.4 with SV-12.16/12.17 for the actual LFPP.** For every cutoff sequence, the
noise-keeping coupling of the white-noise source model exists on a standard Borel space. On it:
* S15's `StageConditionalProductInput` holds (`W` = limiting noise, `X` = Borel limit metric);
* PR-SV-12's `hstage` holds for every family of stage buffers with pairwise disjoint closures;
* Proposition 12.17 holds: intrinsic codes of pairwise disjoint open sets are conditionally
  independent given the limiting noise.
Hypotheses: `0 < Q` and the five inputs owned by §§8, 10–11. -/
theorem s11_lfpp_noise_prop_12_17 (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p) (I3 : S11PointMomentLFPP p)
    (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) :
    ∃ C : SrcCoupling p ε I2 I8,
      StandardBorelSpace C.toPairing.base.Ω ∧
      S15.StageConditionalProductInput C.P C.noiseLim C.measurable_noiseLim
        C.toPairing.base.lfppBorelMetric (fun m => m.toExtMetric) ∧
      (∀ {ι : Type} (V : ι → ℕ → Set (Space p.d)), (∀ i k, IsOpen (V i k)) →
        (∀ k, Pairwise fun i j => Disjoint (closure (V i k)) (closure (V j k))) →
        ∀ k, iCondIndepFun (MeasurableSpace.comap C.noiseLim inferInstance)
          C.measurable_noiseLim.comap_le
          (fun i ω => S12.Backward.intrinsicRationalArray
            (C.toPairing.base.lfppBorelMetric ω).toExtMetric (V i k)) C.P) ∧
      ∀ {ι : Type} (U : ι → Set (Space p.d)), (∀ i, IsOpen (U i)) →
        Pairwise (fun i j => Disjoint (U i) (U j)) →
        iCondIndepFun (MeasurableSpace.comap C.noiseLim inferInstance)
          C.measurable_noiseLim.comap_le
          (fun i x => S12.Backward.intrinsicRationalArray
            (C.toPairing.base.lfppBorelMetric x).toExtMetric (U i)) C.P := by
  obtain ⟨C⟩ := exists_lfppNoiseCoupling I2 I8 (srcModel p ε)
  exact ⟨C, inferInstance, SrcCoupling.lfpp_stageConditionalProductInput C hQ hε I1 I2c I3,
    fun V hVo hVd => SrcCoupling.lfpp_hstage C hQ hε I1 I2c I3 V hVo hVd,
    fun U hUo hUd => SrcCoupling.lfpp_disjointOpen_iCondIndepFun C hQ hε I1 I2c I3 U hUo hUd⟩

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.exists_stageValid
#print axioms PositiveQMetric.S11.SrcCoupling.ratStage_iCondIndepFun
#print axioms PositiveQMetric.S11.SrcCoupling.boundedOpen_iCondIndepFun
#print axioms PositiveQMetric.S11.SrcCoupling.lfpp_stageConditionalProductInput
#print axioms PositiveQMetric.S11.SrcCoupling.lfpp_hstage
#print axioms PositiveQMetric.S11.SrcCoupling.lfpp_disjointOpen_iCondIndepFun
#print axioms PositiveQMetric.S11.s11_lfpp_noise_prop_12_17
