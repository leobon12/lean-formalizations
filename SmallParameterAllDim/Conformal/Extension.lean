import SmallParameterAllDim.Conformal.LawInvariance
import SmallParameterAllDim.Conformal.Sigma0
import SmallGammaGeodesics.CC.Extension
import HigherDimLQGMetric.Field.StandardBorel
import HigherDimLQGMetric.Field.StandardBorelDist
import HigherDimLQGMetric.Modulus.Tilt
import HigherDimLQGMetric.LGF.Law
import HigherDimLQGMetric.Frozen.IsNormalizedLGF
import HigherDimLQGMetric.Field.SphereAvgBasic
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The Möbius coupling on an extension of the probability space (packet C4 of `blueprint/C.md`)

Sources: website note [C] (`source/inputs/refC-website-higher-dimensional-conformal-covariance.pdf`), Lemma 3.1 (p. 8:
local Möbius invariance of the whole-space LGF, which says that `h∘ψ` is, on `ϕ(V)`, a whole-space LGF modulo
constants); G (`source/transverse-geodesics-every-dimension-2026-10-26.pdf`) §9 Step 4 (p. 29) and Prop 9.2 (p. 30),
where `h∘ψ_u + Q log σ_{ψ_u}` is compared on `U_R` with a whole-space field (G normalizes `h∘ψ_u` by a sphere average;
here, as recommended by AUD-C0's SIMPLER note, the coupled whole-space field `h̄` is constructed directly).

Port of SmallGammaGeodesics' planar `SGG/CC/Extension.lean` (`exists_extension_of_map_eq` :91) and
`SGG/CC/ExtensionPull.lean` (`exists_extension_confPull` :201, `exists_confCoupling_extension` :344), with `DistC`
replaced by `DistRd d`, `IsWholePlaneGFF` by `IsWholeSpaceLGF`, the conformal pullback by the Möbius pullback of C2
(`mobPullTest`, `mobPullOnCLM`) and the local Möbius law (GA4 A3) by C3 (`map_mobPull_eq_family`):

* `exists_extension_of_map_eqRd` (T2): for a countable family `e i` of mean-zero test functions and a measurable `Y` with
  the law of `(h₀(e i))_i`, on `Ω × DistRd d` there is `P' = P ⊗ₘ (condDistrib id r ν ∘ Y)` (`ν = law h₀`, standard Borel
  by `HigherDimLQGMetric.standardBorelSpace_distOn`) with first marginal `P`, second marginal `ν`, `snd` a whole-space
  LGF, and `snd(e i) = Y_i ∘ fst` a.s.;
* `apply_eq_apply_mobPull_of_distGen` (deterministic step): agreement on the countable recentred family
  `m_j = ι(φ_j) − (∫ φ_j) ρ` (`φ_j = distGen (ϕ V) j`) gives agreement on every mean-zero test function supported in
  `ϕ(V)` (`injective_distOn_pairings` + continuity of the pullback, `mobPullOnCLM`);
* `exists_extension_mobPull` (T4, core): on `Ω × DistRd d`, `h̄ := snd` is a whole-space LGF with the law of `h` and a.s.
  `h̄(g) = h(τg)` for every mean-zero `g` supported in `ϕ(V)` simultaneously;
* **`exists_mobCoupling_extension`** (T4, coupling form): moreover there is a measurable `f : Ω × DistRd d → C(ℝ^d, ℝ)`
  with `IsMobCoupling Q ϕ σ W V (h ∘ fst) h̄ f` a.s.; `exists_mobCoupling_extension'` exposes `f = G − c`, `G` a test
  function equal to `Q log σ_ψ = −Q log σ∘ψ` on `ϕ(V)`, `c` a measurable random constant;
* `isNormalizedLGF_snd_of_map_eq`: if `h` is a normalized LGF (`IsNormalizedLGF`, sphere average over `∂B(0,1)` zero),
  so is `h̄ = snd` (its law is that of `h`), so no re-pinning of `h̄` is needed by G §9;
* `ae_internal_eq_mobMetric_extension`: the consumer form — combined with `MobCovRd d ξ Q D`, a.s. on the extension
  `D_h(z, w; V) = D_{h̄+f}(ϕ z, ϕ w; ϕ(V))` for all `z, w ∈ V`.

Every statement holds in every dimension `d`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Function TopologicalSpace Metric
open scoped Distributions

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ## 1. T2: the coordinate extension -/

section T2

/-- **T2 in `ℝ^d`** (port of `SmallGammaGeodesics.CC.exists_extension_of_map_eq`). Let `(e_i)_{i ∈ ι}` be a countable
family of mean-zero test functions and `Y : Ω → ι → ℝ` measurable with the law of the coordinates `(h₀(e_i))_i` of a
whole-space LGF `h₀`. Then on `Ω × DistRd d` there is a probability measure `P'` with first marginal `P` (a.s.
statements about the first coordinate transfer back to `P`) and second marginal `law(h₀)`, under which `snd` is a
whole-space LGF and a.s. `snd(e_i) = Y_i ∘ fst` for all `i`. -/
theorem exists_extension_of_map_eqRd {ι : Type} [Countable ι] (e : ι → TestRd0 d)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ι → ℝ} (hY : Measurable Y)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {h₀ : Ω₀ → DistRd d}
    (hh₀ : IsWholeSpaceLGF h₀ P₀)
    (hlaw : P.map Y = P₀.map (fun ω i => h₀ ω (e i).1)) :
    ∃ P' : Measure (Ω × DistRd d), IsProbabilityMeasure P' ∧ P'.map Prod.fst = P ∧
      (∀ q : Ω → Prop, (∀ᵐ p ∂P', q p.1) → ∀ᵐ ω ∂P, q ω) ∧
      P'.map Prod.snd = P₀.map h₀ ∧
      IsWholeSpaceLGF (fun p : Ω × DistRd d => p.2) P' ∧
      ∀ᵐ p ∂P', ∀ i, p.2 (e i).1 = Y p.1 i := by
  have hP₀ : IsProbabilityMeasure P₀ := hh₀.gaussian.isProbabilityMeasure
  set ν : Measure (DistRd d) := P₀.map h₀ with hν
  have hνp : IsProbabilityMeasure ν := inferInstance
  set r : DistRd d → ι → ℝ := fun x i => x (e i).1 with hr
  have hrm : Measurable r := measurable_pi_iff.2 fun i => measurable_distOn_apply (e i).1
  have hrid : Measurable fun x : DistRd d => (r x, x) := hrm.prodMk measurable_id
  set κ : Kernel (ι → ℝ) (DistRd d) := condDistrib id r ν with hκ
  have hdis : (ν.map r) ⊗ₘ κ = ν.map (fun x => (r x, x)) :=
    compProd_map_condDistrib hrm.aemeasurable aemeasurable_id
  have hYr : P.map Y = ν.map r := by
    rw [hlaw, hν, Measure.map_map hrm hh₀.measurable]
    rfl
  set P' : Measure (Ω × DistRd d) := P ⊗ₘ κ.comap Y hY with hP'
  have hm : Measurable fun p : Ω × DistRd d => (Y p.1, p.2) :=
    (hY.comp measurable_fst).prodMk measurable_snd
  have hjoint : P'.map (fun p => (Y p.1, p.2)) = ν.map (fun x => (r x, x)) := by
    rw [hP', SmallGammaGeodesics.CC.map_compProd_comap P κ hY, hYr, hdis]
  have hsnd : P'.map Prod.snd = ν := by
    have h1 : P'.map Prod.snd = (P'.map (fun p => (Y p.1, p.2))).map Prod.snd := by
      rw [Measure.map_map measurable_snd hm]
      rfl
    rw [h1, hjoint, Measure.map_map measurable_snd hrid]
    exact Measure.map_id
  refine ⟨P', inferInstance, Measure.fst_compProd P _,
    fun q hq => SmallGammaGeodesics.CC.ae_of_ae_compProd_fst hq, hsnd, ?_, ?_⟩
  · -- `snd` is a whole-space LGF: its law is that of `h₀`
    refine w3b_isWholeSpaceLGF_of_map_pairProc_eq hh₀ measurable_snd ?_
    have e1 : pairProc (fun p : Ω × DistRd d => p.2) = pairProc (id : DistRd d → DistRd d) ∘ Prod.snd := rfl
    rw [e1, ← Measure.map_map (measurable_pairProc measurable_id) measurable_snd, hsnd, hν,
      Measure.map_map (measurable_pairProc measurable_id) hh₀.measurable]
    rfl
  · -- the diagonal has full measure
    have hAm : MeasurableSet {q : (ι → ℝ) × DistRd d | ∀ i, q.2 (e i).1 = q.1 i} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        measurableSet_eq_fun ((measurable_distOn_apply (e i).1).comp measurable_snd)
          ((measurable_pi_apply i).comp measurable_fst)
    have hfull : ∀ᵐ q ∂(ν.map (fun x => (r x, x))), ∀ i, q.2 (e i).1 = q.1 i :=
      (ae_map_iff hrid.aemeasurable hAm).2 (ae_of_all _ fun x i => rfl)
    rw [← hjoint] at hfull
    exact (ae_map_iff hm.aemeasurable hAm).1 hfull

end T2

/-! ## 2. Recentred test functions and the deterministic step -/

section Deterministic

variable {ϕ : Rd d → Rd d} {σ : Rd d → ℝ} {W V : Set (Rd d)}

/-- `ι φ − (∫ φ) ρ` for a test function `φ` on an open `O`. -/
def recTestRd (O : Opens (Rd d)) (ρ : TestRd d) (φ : TestOn O) : TestRd d :=
  testIncl O φ - (∫ x, φ x) • ρ

theorem coe_recTestRd (O : Opens (Rd d)) (ρ : TestRd d) (φ : TestOn O) :
    ⇑(recTestRd O ρ φ) = ⇑φ - (∫ x, φ x) • ⇑ρ := by
  funext y
  show testIncl O φ y - (∫ x, φ x) • ρ y = _
  rw [testIncl_apply]
  rfl

theorem integral_recTestRd (O : Opens (Rd d)) {ρ : TestRd d} (hρ : ∫ x, ρ x = 1) (φ : TestOn O) :
    ∫ x, recTestRd O ρ φ x = 0 := by
  have h := integral_sub_smul_eq_zero hρ (testIncl O φ)
  have e : ∫ x, testIncl O φ x = ∫ x, φ x := by simp only [coe_testIncl]
  rw [e] at h
  exact h

theorem tsupport_recTestRd_subset (O : Opens (Rd d)) {ρ : TestRd d} (hρ : tsupport (ρ : Rd d → ℝ) ⊆ O)
    (φ : TestOn O) : tsupport (recTestRd O ρ φ : Rd d → ℝ) ⊆ O := by
  rw [coe_recTestRd]
  exact (tsupport_sub_smul_subsetRd _ _ _).trans (union_subset φ.tsupport_subset hρ)

/-- The open set `ϕ(V)`. -/
def imOpensMob (hϕ : IsMobNbhd ϕ σ W V) : Opens (Rd d) := ⟨ϕ '' V, hϕ.isOpen_image hϕ.isOpen_V hϕ.subset⟩

theorem coe_imOpensMob (hϕ : IsMobNbhd ϕ σ W V) : (imOpensMob hϕ : Set (Rd d)) = ϕ '' V :=
  rfl

/-- `τ(g₁ − c g₂) = τg₁ − c τg₂`. -/
theorem mobPullTest_sub_smul (hϕ : IsMobNbhd ϕ σ W V) {g₁ g₂ : TestRd d} (c : ℝ)
    (h₁ : tsupport (g₁ : Rd d → ℝ) ⊆ ϕ '' W) (h₂ : tsupport (g₂ : Rd d → ℝ) ⊆ ϕ '' W)
    (h₃ : tsupport ((g₁ - c • g₂ : TestRd d) : Rd d → ℝ) ⊆ ϕ '' W) :
    mobPullTest hϕ (g₁ - c • g₂) h₃ = mobPullTest hϕ g₁ h₁ - c • mobPullTest hϕ g₂ h₂ := by
  ext x
  show mobPullFun ϕ σ W ⇑(g₁ - c • g₂) x = mobPullFun ϕ σ W g₁ x - c • mobPullFun ϕ σ W g₂ x
  by_cases hx : x ∈ W
  · rw [mobPullFun_of_mem hx, mobPullFun_of_mem hx, mobPullFun_of_mem hx]
    show σ x ^ d * (g₁ (ϕ x) - c * g₂ (ϕ x)) = _
    simp only [smul_eq_mul]
    ring
  · rw [mobPullFun_of_notMem hx, mobPullFun_of_notMem hx, mobPullFun_of_notMem hx]
    simp

/-- The pullback on `𝓓(O)` is the pullback of the included test function. -/
theorem mobPullOnCLM_eq (hϕ : IsMobNbhd ϕ σ W V) (O : Opens (Rd d)) (hO : (O : Set (Rd d)) ⊆ ϕ '' W)
    (φ : TestOn O) (hφ : tsupport (testIncl O φ : Rd d → ℝ) ⊆ ϕ '' W) :
    mobPullOnCLM hϕ O hO φ = mobPullTest hϕ (testIncl O φ) hφ := by
  ext x
  rw [coe_mobPullOnCLM, coe_mobPullTest, coe_testIncl]

/-- **T4, deterministic step.** Let `m_j = ι φ_j − (∫ φ_j) ρ` for the countable generating family
`φ_j = distGen (ϕ(V)) j` of `𝓓(ϕ(V))`. If `x̄(m_j) = x(τ m_j)` for all `j`, then `x̄(g) = x(τ g)` for every mean-zero
test function `g` supported in `ϕ(V)`. -/
theorem apply_eq_apply_mobPull_of_distGen (hϕ : IsMobNbhd ϕ σ W V) {ρ : TestRd d}
    (hρU : tsupport (ρ : Rd d → ℝ) ⊆ ϕ '' V) {xbar x : DistRd d}
    (hj : ∀ j, xbar (recTestRd (imOpensMob hϕ) ρ (distGen (imOpensMob hϕ) j)) =
      x (mobPullTest hϕ (recTestRd (imOpensMob hϕ) ρ (distGen (imOpensMob hϕ) j))
        ((tsupport_recTestRd_subset _ hρU _).trans hϕ.image_subset)))
    (g : TestRd d) (hg : tsupport (g : Rd d → ℝ) ⊆ ϕ '' V) (hg0 : ∫ y, g y = 0) :
    xbar g = x (mobPullTest hϕ g (hg.trans hϕ.image_subset)) := by
  set O := imOpensMob hϕ with hOdef
  have hO : (O : Set (Rd d)) ⊆ ϕ '' W := hϕ.image_subset
  set τ := mobPullOnCLM hϕ O hO with hτdef
  have hρW : tsupport (ρ : Rd d → ℝ) ⊆ ϕ '' W := hρU.trans hϕ.image_subset
  set τρ := mobPullTest hϕ ρ hρW with hτρ
  -- the two distributions on `O`
  set A : DistOn O := restrictTo O (recenter ρ xbar) with hAdef
  set B : DistOn O := (show DistOn O from x.comp τ) - x τρ • restrictTo O (ofCont (ContinuousMap.const (Rd d) 1))
    with hBdef
  have hA : ∀ φ : TestOn O, A φ = xbar (recTestRd O ρ φ) := fun φ => by
    rw [hAdef, restrictTo_apply, recenter_apply]
    congr 1
    show testIncl O φ - (∫ y, testIncl O φ y) • ρ = testIncl O φ - (∫ y, φ y) • ρ
    simp only [coe_testIncl]
  have hB : ∀ φ : TestOn O, B φ = x (mobPullTest hϕ (recTestRd O ρ φ)
      ((tsupport_recTestRd_subset _ hρU _).trans hϕ.image_subset)) := fun φ => by
    have hφW : tsupport (testIncl O φ : Rd d → ℝ) ⊆ ϕ '' W := by
      rw [coe_testIncl]
      exact φ.tsupport_subset.trans hO
    have e1 : mobPullTest hϕ (recTestRd O ρ φ) ((tsupport_recTestRd_subset _ hρU _).trans hϕ.image_subset) =
        τ φ - (∫ y, φ y) • τρ := by
      rw [hτdef, mobPullOnCLM_eq hϕ O hO φ hφW]
      exact mobPullTest_sub_smul hϕ _ hφW hρW _
    rw [e1, map_sub, map_smul, smul_eq_mul, hBdef]
    show x (τ φ) - x τρ * restrictTo O (ofCont (ContinuousMap.const (Rd d) 1)) φ = _
    rw [restrictTo_ofCont_apply]
    simp only [ContinuousMap.const_apply, mul_one]
    ring
  have hAB : A = B :=
    injective_distOn_pairings O (funext fun j => by
      show A (distGen O j) = B (distGen O j)
      rw [hA, hB]
      exact hj j)
  have key := DFunLike.congr_fun hAB (testOnOf O g hg)
  rw [hA, hB] at key
  have e2 : recTestRd O ρ (testOnOf O g hg) = g := by
    ext y
    rw [coe_recTestRd]
    show g y - (∫ x, g x) • ρ y = g y
    rw [hg0, zero_smul, sub_zero]
  have e3 : ∀ (k : TestRd d) (hk : tsupport (k : Rd d → ℝ) ⊆ ϕ '' W), k = g →
      mobPullTest hϕ k hk = mobPullTest hϕ g (hg.trans hϕ.image_subset) := by
    rintro k hk rfl
    rfl
  rw [e3 _ _ e2] at key
  rw [← key, e2]

end Deterministic

/-! ## 3. T4, core: the extension -/

section Core

variable {ϕ : Rd d → Rd d} {σ : Rd d → ℝ} {W V : Set (Rd d)}

/-- A test function supported in the empty set is zero. -/
theorem testRd_eq_zero_of_tsupport_subset_empty {U : Set (Rd d)} (hU : U = ∅) {g : TestRd d}
    (hg : tsupport (g : Rd d → ℝ) ⊆ U) : g = 0 :=
  TestFunction.ext fun y => image_eq_zero_of_notMem_tsupport fun hy => by
    have := hg hy
    rw [hU] at this
    exact this

/-- **T4, core** (port of `SmallGammaGeodesics.CC.exists_extension_confPull`, with C3 in place of the law hypothesis).
For every whole-space LGF `h` on `(Ω, P)` and every map of the Möbius class, on `Ω × DistRd d` there is a probability
measure `P'` with first marginal `P` (a.s. statements about the first coordinate transfer back to `P`) and second marginal
`law(h)`, under which `h̄ = snd` is a whole-space LGF and, almost surely, `h̄(g) = h(τ g)` for **every** mean-zero test
function `g` supported in `ϕ(V)` simultaneously. -/
theorem exists_extension_mobPull (hϕ : IsMobNbhd ϕ σ W V)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsWholeSpaceLGF h P) :
    ∃ P' : Measure (Ω × DistRd d), IsProbabilityMeasure P' ∧ P'.map Prod.fst = P ∧
      (∀ q : Ω → Prop, (∀ᵐ p ∂P', q p.1) → ∀ᵐ ω ∂P, q ω) ∧
      P'.map Prod.snd = P.map h ∧
      IsWholeSpaceLGF (fun p : Ω × DistRd d => p.2) P' ∧
      ∀ᵐ p ∂P', ∀ (g : TestRd d) (hg : tsupport (g : Rd d → ℝ) ⊆ ϕ '' V), ∫ y, g y = 0 →
        p.2 g = h p.1 (mobPullTest hϕ g (hg.trans hϕ.image_subset)) := by
  rcases (ϕ '' V).eq_empty_or_nonempty with hU | hU
  · -- `ϕ(V) = ∅`: every test function supported in `ϕ(V)` is zero
    have hY : Measurable fun (_ : Ω) (i : Empty) => (i.elim : ℝ) :=
      measurable_pi_iff.2 fun i => i.elim
    have hlaw' : P.map (fun (_ : Ω) (i : Empty) => (i.elim : ℝ)) =
        P.map (fun ω (i : Empty) => h ω (i.elim : TestRd0 d).1) :=
      congrArg (Measure.map · P) (funext fun _ => funext fun i => i.elim)
    obtain ⟨P', hP', hfst, htr, hsndl, hsnd, -⟩ :=
      exists_extension_of_map_eqRd (fun i : Empty => i.elim) P hY hh hlaw'
    refine ⟨P', hP', hfst, htr, hsndl, hsnd, ae_of_all _ fun p g hg _ => ?_⟩
    have hg0 : g = 0 := testRd_eq_zero_of_tsupport_subset_empty hU hg
    subst hg0
    have e : mobPullTest hϕ (0 : TestRd d) ((hg.trans hϕ.image_subset)) = 0 := by
      ext x
      show mobPullFun ϕ σ W (⇑(0 : TestRd d)) x = 0
      by_cases hx : x ∈ W
      · rw [mobPullFun_of_mem hx]
        simp
      · rw [mobPullFun_of_notMem hx]
    rw [e, map_zero, map_zero]
  · obtain ⟨ρ, hρU, hρ⟩ := exists_testRd_integral_eq_one (hϕ.isOpen_image hϕ.isOpen_V hϕ.subset) hU
    set O := imOpensMob hϕ with hOdef
    set m : ℕ × ℕ → TestRd d := fun j => recTestRd O ρ (distGen O j) with hmdef
    have hmU : ∀ j, tsupport (m j : Rd d → ℝ) ⊆ ϕ '' V := fun j => tsupport_recTestRd_subset O hρU _
    have hmW : ∀ j, tsupport (m j : Rd d → ℝ) ⊆ ϕ '' W := fun j => (hmU j).trans hϕ.image_subset
    have hm0 : ∀ j, ∫ x, m j x = 0 := fun j => integral_recTestRd O hρ _
    set τ : ℕ × ℕ → TestRd d := fun j => mobPullTest hϕ (m j) (hmW j) with hτdef
    set Y : Ω → ℕ × ℕ → ℝ := fun ω j => h ω (τ j) with hYdef
    have hY : Measurable Y :=
      measurable_pi_iff.2 fun j => (measurable_distOn_apply _).comp hh.measurable
    have hlawY : P.map Y = P.map (fun ω j => h ω (⟨m j, hm0 j⟩ : TestRd0 d).1) :=
      map_mobPull_eq_family hϕ m τ hmW hm0 (fun j => isMobPull_mobPullTest hϕ _ _) hh
    obtain ⟨P', hP', hfst, htr, hsndl, hsnd, hae⟩ :=
      exists_extension_of_map_eqRd (fun j => (⟨m j, hm0 j⟩ : TestRd0 d)) P hY hh hlawY
    refine ⟨P', hP', hfst, htr, hsndl, hsnd, ?_⟩
    filter_upwards [hae] with p hp g hg hg0
    exact apply_eq_apply_mobPull_of_distGen hϕ hρU hp g hg hg0

end Core

/-! ## 4. T4, coupling form -/

section Coupling

variable {ϕ : Rd d → Rd d} {σ : Rd d → ℝ} {W V : Set (Rd d)}

/-- A smooth cutoff on `ℝ^d`: `C^∞`, compactly supported in the open set `O`, equal to `1` on the compact `K ⊆ O`
(port of `SmallGammaGeodesics.CC.exists_smooth_cutoff`). -/
theorem exists_smooth_cutoffRd {K O : Set (Rd d)} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ β : Rd d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β ∧ HasCompactSupport β ∧ tsupport β ⊆ O ∧
      ∀ x ∈ K, β x = 1 := by
  obtain ⟨η, hη, hηO⟩ := hK.exists_cthickening_subset_open hO hKO
  obtain ⟨f, hfd, -, hfs, hf1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) (isOpen_thickening (δ := η) (E := K))
    (isClosed_cthickening (δ := η / 2) (E := K))
    (cthickening_subset_thickening' hη (by linarith) K)
  have hts : tsupport f ⊆ cthickening η K := by
    rw [tsupport, hfs]
    exact closure_thickening_subset_cthickening η K
  exact ⟨f, hfd, (hK.cthickening (r := η)).of_isClosed_subset (isClosed_tsupport f) hts,
    hts.trans hηO, fun x hx => (hf1 x).1 (self_subset_cthickening K hx)⟩

/-- `log σ∘ψ` (`ψ` a left inverse of `ϕ` on `W`) is smooth on `ϕ(W)`. -/
theorem contDiffOn_log_scale_leftInv (hϕ : IsMobNbhd ϕ σ W V) {ψ : Rd d → Rd d} (hψ : ∀ x ∈ W, ψ (ϕ x) = x) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => Real.log (σ (ψ y))) (ϕ '' W) := by
  have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => σ (ψ y)) (ϕ '' W) :=
    hϕ.contDiffOn_scale.comp (hϕ.contDiffOn_leftInverse hψ) fun _ hy => leftInv_mem hψ hy
  exact h1.log fun y hy => (hϕ.scale_pos _ (leftInv_mem hψ hy)).ne'

/-- Two left inverses of `ϕ` on `W` agree on `ϕ(W)`. -/
theorem leftInv_eq_leftInv {ψ ψ' : Rd d → Rd d} (hψ : ∀ x ∈ W, ψ (ϕ x) = x) (hψ' : ∀ x ∈ W, ψ' (ϕ x) = x)
    {y : Rd d} (hy : y ∈ ϕ '' W) : ψ y = ψ' y := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [hψ x hx, hψ' x hx]

/-- **The drift**: a test function `G` with `tsupport G ⊆ ϕ(W)` and `G = −a log σ∘ψ` on `ϕ(V)` for every left inverse
`ψ` of `ϕ` on `W` (that is, `G = a log σ_ψ`, `σ_ψ = 1/σ∘ψ`). -/
theorem exists_testRd_eq_neg_log_scale (hϕ : IsMobNbhd ϕ σ W V) (a : ℝ) :
    ∃ G : TestRd d, tsupport (G : Rd d → ℝ) ⊆ ϕ '' W ∧
      ∀ ψ : Rd d → Rd d, (∀ x ∈ W, ψ (ϕ x) = x) → ∀ y ∈ ϕ '' V, G y = -a * Real.log (σ (ψ y)) := by
  set ψ₀ := invFunOn ϕ W with hψ₀def
  have hψ₀ : ∀ x ∈ W, ψ₀ (ϕ x) = x := fun _ hx => hϕ.injOn.leftInvOn_invFunOn hx
  have hWo : IsOpen (ϕ '' W) := hϕ.isOpen_image hϕ.isOpen_W subset_rfl
  have hKW : ϕ '' closure V ⊆ ϕ '' W := image_mono hϕ.closure_subset
  obtain ⟨β, hβd, hβc, hβW, hβ1⟩ := exists_smooth_cutoffRd hϕ.isCompact_image_closure hWo hKW
  set L : Rd d → ℝ := fun y => Real.log (σ (ψ₀ y)) with hLdef
  have hL := contDiffOn_log_scale_leftInv hϕ hψ₀
  have hzero : ∀ z ∉ tsupport β, -a * (β z * L z) = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, mul_zero]
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z => -a * (β z * L z) :=
    contDiff_of_contDiffOn_of_eq_zero hWo hβc.isCompact hβW
      (contDiffOn_const.mul (hβd.contDiffOn.mul hL)) hzero
  have hsupp : tsupport (fun z => -a * (β z * L z)) ⊆ tsupport β :=
    (tsupport_mul_subset_right (f := fun _ => -a)).trans (tsupport_mul_subset_left)
  refine ⟨⟨fun z => -a * (β z * L z), hcd, HasCompactSupport.intro hβc.isCompact hzero, subset_univ _⟩,
    hsupp.trans hβW, fun ψ hψ y hy => ?_⟩
  show -a * (β y * L y) = _
  rw [hβ1 y (image_mono subset_closure hy), one_mul, hLdef]
  simp only
  rw [leftInv_eq_leftInv hψ₀ hψ (hϕ.image_subset hy)]

theorem testContRd_apply' (G : TestRd d) (y : Rd d) : testContRd G y = G y := rfl

/-- **The coupling identity, deterministic form.** If `x(τg) = x̄(g) − c ∫ g` for all `g` supported in `ϕ(V)`, and
`G = −Q log σ∘ψ` on `ϕ(V)`, then `(x, x̄, G − c)` is a Möbius coupling. -/
theorem isMobCoupling_of_apply_eq (hϕ : IsMobNbhd ϕ σ W V) (Q : ℝ) {G : TestRd d}
    (hG : ∀ y ∈ ϕ '' V, G y = -Q * Real.log (σ (invFunOn ϕ W y))) {x xbar : DistRd d} (c : ℝ)
    (hx : ∀ (g : TestRd d) (hg : tsupport (g : Rd d → ℝ) ⊆ ϕ '' V),
      x (mobPullTest hϕ g (hg.trans hϕ.image_subset)) = xbar g - c * ∫ y, g y) :
    IsMobCoupling Q ϕ σ W V x xbar (testContRd G - ContinuousMap.const (Rd d) c) := by
  intro g τg hg hτ
  have hψ : ∀ x ∈ W, invFunOn ϕ W (ϕ x) = x := fun _ hx => hϕ.injOn.leftInvOn_invFunOn hx
  have hτg : τg = mobPullTest hϕ g (hg.trans hϕ.image_subset) := hτ.eq (isMobPull_mobPullTest hϕ _ _)
  rw [hτ.integral_log_mul hϕ hψ (hg.trans hϕ.image_subset), hτg, hx g hg]
  have hGg : -Q * ∫ y, Real.log (σ (invFunOn ϕ W y)) * g y = ∫ y, G y * g y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ ϕ '' V
    · simp only [hG y hy]
      ring
    · have : g y = 0 := image_eq_zero_of_notMem_tsupport fun h' => hy (hg h')
      simp only [this, mul_zero]
  have hgG : Integrable fun y => G y * g y :=
    (G.continuous.mul g.continuous).integrable_of_hasCompactSupport g.hasCompactSupport.mul_left
  have hgc : Integrable fun y => c * g y :=
    (continuous_const.mul g.continuous).integrable_of_hasCompactSupport g.hasCompactSupport.mul_left
  have hR : ∫ y, (testContRd G - ContinuousMap.const (Rd d) c) y * g y = (∫ y, G y * g y) - c * ∫ y, g y := by
    have e : (fun y => (testContRd G - ContinuousMap.const (Rd d) c) y * g y) =
        fun y => G y * g y - c * g y := by
      funext y
      simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, testContRd_apply']
      ring
    rw [e, integral_sub hgG hgc, integral_const_mul]
  rw [hR, ← hGg]
  ring

/-- **T4, coupling form, detailed** (port of `SmallGammaGeodesics.CC.exists_confCoupling_extension`). For every
whole-space LGF `h` on `(Ω, P)`, every map of the Möbius class and every `Q`, on `Ω × DistRd d` there are a probability
measure `P'` (first marginal `P`, transfer of a.s. statements back to `P`, second marginal `law(h)`), a test function `G`
with `tsupport G ⊆ ϕ(W)` and `G = −Q log σ∘ψ = Q log σ_ψ` on `ϕ(V)` (every left inverse `ψ`), and a measurable random
constant `c`, such that `h ∘ fst` and `h̄ = snd` are whole-space LGFs and `(h ∘ fst, h̄, G − c)` is a.s. a Möbius
coupling. -/
theorem exists_mobCoupling_extension' (hϕ : IsMobNbhd ϕ σ W V) (Q : ℝ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsWholeSpaceLGF h P) :
    ∃ (P' : Measure (Ω × DistRd d)) (G : TestRd d) (c : Ω × DistRd d → ℝ),
      IsProbabilityMeasure P' ∧ P'.map Prod.fst = P ∧
      (∀ q : Ω → Prop, (∀ᵐ p ∂P', q p.1) → ∀ᵐ ω ∂P, q ω) ∧
      IsWholeSpaceLGF (fun p : Ω × DistRd d => h p.1) P' ∧
      IsWholeSpaceLGF (fun p : Ω × DistRd d => p.2) P' ∧ P'.map Prod.snd = P.map h ∧ Measurable c ∧
      tsupport (G : Rd d → ℝ) ⊆ ϕ '' W ∧
      (∀ ψ : Rd d → Rd d, (∀ x ∈ W, ψ (ϕ x) = x) → ∀ y ∈ ϕ '' V, G y = -Q * Real.log (σ (ψ y))) ∧
      ∀ᵐ p ∂P', IsMobCoupling Q ϕ σ W V (h p.1) p.2 (testContRd G - ContinuousMap.const (Rd d) (c p)) := by
  obtain ⟨P', hP', hfst, htr, hsndl, hsnd, hae⟩ := exists_extension_mobPull hϕ P hh
  obtain ⟨G, hGW, hG⟩ := exists_testRd_eq_neg_log_scale hϕ Q
  have hψ₀ : ∀ x ∈ W, invFunOn ϕ W (ϕ x) = x := fun _ hx => hϕ.injOn.leftInvOn_invFunOn hx
  have hG₀ := hG _ hψ₀
  -- `h ∘ fst` is a whole-space LGF under `P'`
  have hfstG : IsWholeSpaceLGF (fun p : Ω × DistRd d => h p.1) P' := by
    refine w3b_isWholeSpaceLGF_of_map_pairProc_eq hh (hh.measurable.comp measurable_fst) ?_
    have e1 : pairProc (fun p : Ω × DistRd d => h p.1) = pairProc h ∘ Prod.fst := rfl
    rw [e1, ← Measure.map_map (measurable_pairProc hh.measurable) measurable_fst, hfst]
  rcases (ϕ '' V).eq_empty_or_nonempty with hU | hU
  · refine ⟨P', G, fun _ => 0, hP', hfst, htr, hfstG, hsnd, hsndl, measurable_const, hGW, hG,
      ae_of_all _ fun p => isMobCoupling_of_apply_eq hϕ Q hG₀ _ fun g hg => ?_⟩
    have hg0 : g = 0 := testRd_eq_zero_of_tsupport_subset_empty hU hg
    subst hg0
    have e : mobPullTest hϕ (0 : TestRd d) ((hg.trans hϕ.image_subset)) = 0 := by
      ext x
      show mobPullFun ϕ σ W (⇑(0 : TestRd d)) x = 0
      by_cases hx : x ∈ W
      · rw [mobPullFun_of_mem hx]
        simp
      · rw [mobPullFun_of_notMem hx]
    rw [e, map_zero, map_zero]
    simp
  · obtain ⟨ρ, hρU, hρ⟩ := exists_testRd_integral_eq_one (hϕ.isOpen_image hϕ.isOpen_V hϕ.subset) hU
    have hρW : tsupport (ρ : Rd d → ℝ) ⊆ ϕ '' W := hρU.trans hϕ.image_subset
    set c : Ω × DistRd d → ℝ := fun p => p.2 ρ - h p.1 (mobPullTest hϕ ρ hρW) with hcdef
    have hcm : Measurable c :=
      ((measurable_distOn_apply ρ).comp measurable_snd).sub
        ((measurable_distOn_apply _).comp (hh.measurable.comp measurable_fst))
    refine ⟨P', G, c, hP', hfst, htr, hfstG, hsnd, hsndl, hcm, hGW, hG, ?_⟩
    filter_upwards [hae] with p hp
    refine isMobCoupling_of_apply_eq hϕ Q hG₀ _ fun g hg => ?_
    -- split `g = g₀ + (∫ g) ρ` with `g₀` mean-zero
    set a : ℝ := ∫ y, g y with hadef
    set g₀ : TestRd d := g - a • ρ with hg₀def
    have hg₀0 : ∫ y, g₀ y = 0 := integral_sub_smul_eq_zero hρ g
    have hg₀U : tsupport (g₀ : Rd d → ℝ) ⊆ ϕ '' V :=
      (tsupport_sub_smul_subsetRd _ _ _).trans (union_subset hg hρU)
    have h₀ := hp g₀ hg₀U hg₀0
    have hsplit : mobPullTest hϕ g₀ (hg₀U.trans hϕ.image_subset) =
        mobPullTest hϕ g (hg.trans hϕ.image_subset) - a • mobPullTest hϕ ρ hρW :=
      mobPullTest_sub_smul hϕ a _ _ _
    have hτg : mobPullTest hϕ g (hg.trans hϕ.image_subset) =
        mobPullTest hϕ g₀ (hg₀U.trans hϕ.image_subset) + a • mobPullTest hϕ ρ hρW := by
      rw [hsplit, sub_add_cancel]
    rw [hτg, map_add, map_smul, ← h₀, hg₀def, map_sub, map_smul]
    simp only [hcdef, smul_eq_mul]
    ring

/-- **C4: the Möbius coupling on an extension of the probability space** ([C] Lemma 3.1, p. 8; G §9 Step 4, p. 29).
For every map of the Möbius class `IsMobNbhd ϕ σ W V`, every `Q` and every whole-space LGF `h` on `(Ω, P)`, there are a
probability measure `P'` on `Ω × DistRd d` with first marginal `P` (and transfer of a.s. statements about the first
coordinate back to `P`) and a measurable `f : Ω × DistRd d → C(ℝ^d, ℝ)` such that, under `P'`, `h ∘ fst` and
`h̄ := snd` are whole-space LGFs, `h̄` has the law of `h`, and almost surely
`(h∘ψ + Q log σ_ψ)|_{ϕ(V)} = (h̄ + f)|_{ϕ(V)}` (`IsMobCoupling Q ϕ σ W V (h ∘ fst) h̄ f`). -/
theorem exists_mobCoupling_extension (hϕ : IsMobNbhd ϕ σ W V) (Q : ℝ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsWholeSpaceLGF h P) :
    ∃ (P' : Measure (Ω × DistRd d)) (f : Ω × DistRd d → C(Rd d, ℝ)),
      IsProbabilityMeasure P' ∧ P'.map Prod.fst = P ∧
      (∀ q : Ω → Prop, (∀ᵐ p ∂P', q p.1) → ∀ᵐ ω ∂P, q ω) ∧
      IsWholeSpaceLGF (fun p : Ω × DistRd d => h p.1) P' ∧
      IsWholeSpaceLGF (fun p : Ω × DistRd d => p.2) P' ∧ P'.map Prod.snd = P.map h ∧
      Measurable f ∧ ∀ᵐ p ∂P', IsMobCoupling Q ϕ σ W V (h p.1) p.2 (f p) := by
  obtain ⟨P', G, c, hP', hfst, htr, hfstG, hsnd, hsndl, hcm, -, -, hcoup⟩ :=
    exists_mobCoupling_extension' hϕ Q P hh
  refine ⟨P', fun p => testContRd G - ContinuousMap.const (Rd d) (c p), hP', hfst, htr, hfstG, hsnd, hsndl,
    ?_, hcoup⟩
  have hcont : Continuous fun r : ℝ => testContRd G - ContinuousMap.const (Rd d) r :=
    continuous_const.sub ContinuousMap.continuous_const'
  exact hcont.measurable.comp hcm

/-- **The consumer form** (G §9 Step 4 and Prop 9.2): given the covariance `MobCovRd d ξ Q D`, on the extension of
`exists_mobCoupling_extension`, almost surely `D_h(z, w; V) = D_{h̄+f}(ϕ z, ϕ w; ϕ(V))` for all `z, w ∈ V`. -/
theorem ae_internal_eq_mobMetric_extension {ξ Q : ℝ} {D : DistRd d → ContMetric d} (hD : MobCovRd d ξ Q D)
    (hϕ : IsMobNbhd ϕ σ W V) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) :
    ∃ (P' : Measure (Ω × DistRd d)) (f : Ω × DistRd d → C(Rd d, ℝ)),
      IsProbabilityMeasure P' ∧ P'.map Prod.fst = P ∧
      (∀ q : Ω → Prop, (∀ᵐ p ∂P', q p.1) → ∀ᵐ ω ∂P, q ω) ∧
      IsWholeSpaceLGF (fun p : Ω × DistRd d => p.2) P' ∧ P'.map Prod.snd = P.map h ∧ Measurable f ∧
      ∀ᵐ p ∂P', ∀ z ∈ V, ∀ w ∈ V, (D (h p.1)).internal V z w = mobMetric D ϕ V p.2 (f p) z w := by
  obtain ⟨P', f, hP', hfst, htr, hfstG, hsnd, hsndl, hfm, hcoup⟩ := exists_mobCoupling_extension hϕ Q P hh
  exact ⟨P', f, hP', hfst, htr, hsnd, hsndl, hfm, hD ϕ σ W V hϕ P' _ _ f hfstG hsnd hfm hcoup⟩

/-- **The coupled field is already pinned** (AUD-C0's SIMPLER note on G §9 Step 4): on the extension, `h̄ = snd` has the
law of `h`, so if `h` is a normalized LGF (sphere average over `∂B(0, 1)` zero a.s.), so is `h̄`. -/
theorem isNormalizedLGF_snd_of_map_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) {P' : Measure (Ω × DistRd d)}
    (hsnd : IsWholeSpaceLGF (fun p : Ω × DistRd d => p.2) P') (hmap : P'.map Prod.snd = P.map h) :
    IsNormalizedLGF (fun p : Ω × DistRd d => p.2) P' := by
  refine ⟨hsnd, ?_⟩
  have hS : MeasurableSet {x : DistRd d | sphereAvg x 1 0 = 0} :=
    measurableSet_eq_fun (measurable_sphereAvg_left 1 0) measurable_const
  have h1 : ∀ᵐ x ∂(P.map h), sphereAvg x 1 0 = 0 := (ae_map_iff hh.1.measurable.aemeasurable hS).2 hh.2
  rw [← hmap] at h1
  exact (ae_map_iff measurable_snd.aemeasurable hS).1 h1

end Coupling

end SmallParameterAllDim.Mob
