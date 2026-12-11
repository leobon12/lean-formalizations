import LBMHigherDim.Sphere.Unique
import LBMHigherDim.Sphere.TwoDim
import LBMHigherDim.Prototype.TierC
import GMCTilings.Field.RadialLaw
import Mathlib

/-!
# Theorem A (blueprint L4, Theorem A, Steps 0–5)

* `exists_drivingBM` (Step 3): if `S` has the law of `S_d(B)`, then `W := ι(S)` is a two-sided Brownian motion with `S = S_d(W)`
  a.s., where `ι` is a measurable left inverse of `S_d` on `𝔅 = {w(0) = 0, polynomial growth}` (`S_d` is injective on `𝔅`
  since `𝒲 ∘ S_d = id` there, Prop. L4.15(c); Lusin–Souslin: `Measurable.measurableEmbedding` on the standard Borel set `𝔅`);
* `BMHolderProp`: a.s. local `δ`-Hölder continuity of two-sided Brownian motion for every `δ < 1/2`;
* `theoremA_of_holder`: Theorem A from `BMHolderProp` (proved in `Sphere/Holder.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Real Set Matrix

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **Theorem A, Step 3**: the driving Brownian motion, as a measurable function of `S`. -/
theorem exists_drivingBM (hd : Even d) (hd4 : 4 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → C(ℝ, ℝ)} (hS : AEMeasurable S P)
    (hlaw : P.map S = Copy.twoSidedWienerLaw.map (Copy.maPath d)) :
    ∃ W : Ω → C(ℝ, ℝ), GMCTilings.IsBMPath W P ∧ ∀ᵐ ω ∂P, S ω = Copy.maPath d (W ω) := by
  set B : Set C(ℝ, ℝ) := {w | w 0 = 0 ∧ GMCTilings.PolyGrowth w}
  have hBm : MeasurableSet B :=
    (measurableSet_eq_fun (continuous_eval_const 0).measurable measurable_const).inter
      GMCTilings.measurableSet_polyGrowth
  have := hBm.standardBorel
  let e : B → C(ℝ, ℝ) := fun w => Copy.maPath d w
  have hem : Measurable e := (Copy.measurable_maPath d).comp measurable_subtype_coe
  have hinj : Function.Injective e := fun w₁ w₂ h12 => Subtype.ext (by
    have h1 := drivingPath_maPath hd hd4 w₁.2.2 w₁.2.1
    have h2 := drivingPath_maPath hd hd4 w₂.2.2 w₂.2.1
    rw [← h1, ← h2]; exact congrArg (drivingPath d) h12)
  have he : MeasurableEmbedding e := hem.measurableEmbedding hinj
  obtain ⟨inv, hinvm, hinv⟩ := he.exists_measurable_extend (g := Subtype.val) measurable_subtype_coe
    fun _ => ⟨0⟩
  have hinvB : ∀ w ∈ B, inv (Copy.maPath d w) = w := fun w hw => congrFun hinv ⟨w, hw⟩
  have hBM : ∀ᵐ w ∂Copy.twoSidedWienerLaw, w ∈ B :=
    (GMCTilings.isBMPath_id.zero.and GMCTilings.isBMPath_id.ae_polyGrowth).mono fun w hw => hw
  set S' := hS.mk S
  have hS'm : Measurable S' := hS.measurable_mk
  have hlaw' : P.map S' = Copy.twoSidedWienerLaw.map (Copy.maPath d) := by
    rw [← Measure.map_congr hS.ae_eq_mk, hlaw]
  refine ⟨fun ω => inv (S' ω), ?_, ?_⟩
  · refine isBMPath_of_map_eq (hinvm.comp hS'm) ?_
    show P.map (inv ∘ S') = _
    rw [← Measure.map_map hinvm hS'm, hlaw', Measure.map_map hinvm (Copy.measurable_maPath d),
      Measure.map_congr (f := inv ∘ Copy.maPath d) (g := id) (hBM.mono fun w hw => hinvB w hw), Measure.map_id]
    rfl
  · have hD : MeasurableSet {f : C(ℝ, ℝ) | f = Copy.maPath d (inv f)} :=
      measurableSet_eq_fun measurable_id ((Copy.measurable_maPath d).comp hinvm)
    have h1 : ∀ᵐ f ∂(P.map S'), f = Copy.maPath d (inv f) := by
      rw [hlaw', ae_map_iff (Copy.measurable_maPath d).aemeasurable hD]
      filter_upwards [hBM] with w hw
      rw [hinvB w hw]
    rw [ae_map_iff hS'm.aemeasurable hD] at h1
    filter_upwards [h1, hS.ae_eq_mk] with ω h1 h2
    rw [h2]; exact h1

/-- A.s. local `δ`-Hölder continuity of two-sided Brownian motion for every `δ ∈ (0, 1/2)` (on the canonical law). -/
def BMHolderProp : Prop :=
  ∀ᵐ w ∂GMCTilings.twoSidedWienerLaw, ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ T : ℝ, ∃ C : ℝ,
    ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T, |w s - w t| ≤ C * |s - t| ^ δ

theorem IsBMPath.ae_holder (hHol : BMHolderProp) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → C(ℝ, ℝ)} (hW : GMCTilings.IsBMPath W P) :
    ∀ᵐ ω ∂P, ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ T : ℝ, ∃ C : ℝ,
      ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T, |W ω s - W ω t| ≤ C * |s - t| ^ δ := by
  have h : ∀ᵐ w ∂(P.map W), (fun w : C(ℝ, ℝ) => ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ T : ℝ, ∃ C : ℝ,
      ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T, |w s - w t| ≤ C * |s - t| ^ δ) w := by
    rw [hW.map_eq GMCTilings.isBMPath_id, Measure.map_id]; exact hHol
  exact ae_of_ae_map hW.measurable.aemeasurable h

/-- The driving Brownian motion of the spherical average process (Theorem A, Steps 1 and 3). -/
theorem exists_drivingBM_sphPath (hd : Even d) (hd4 : 4 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) (x : Rd d) :
    ∃ W : Ω → C(ℝ, ℝ), GMCTilings.IsBMPath W P ∧
      ∀ᵐ ω ∂P, sphPath (h ω) x = Copy.maPath d (W ω) ∧ W ω 0 = 0 ∧ GMCTilings.PolyGrowth (W ω) := by
  have hS := aemeasurable_sphPath' (by omega) hh x
  have hlaw : P.map (fun ω => sphPath (h ω) x) = Copy.twoSidedWienerLaw.map (Copy.maPath d) := by
    rw [map_sphPath (by omega) hh x, Copy.twoSidedWienerLaw_eq, Copy.maPath_eq,
      GMCTilings.map_twoSidedWienerLaw_maPath (by omega)]
  obtain ⟨W, hW, hSW⟩ := exists_drivingBM hd hd4 hS hlaw
  exact ⟨W, hW, (hSW.and (hW.zero.and hW.ae_polyGrowth)).mono fun ω hω => hω⟩

/-- **Theorem A** (LBM-A (A1)–(A5)), from the Hölder continuity of Brownian motion. The statement is the prototype's. -/
theorem theoremA_of_holder (hHol : BMHolderProp) (hd : Even d) (hd4 : 4 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) (x : Rd d) :
    -- (A1) `S ∈ C^𝔠`, `S^{(𝔠)}` locally `δ`-Hölder for every `δ < 1/2`
    (∀ᵐ ω ∂P, ContDiff ℝ (cD d) (sphPath (h ω) x) ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ T : ℝ, ∃ C : ℝ,
      ∀ s ∈ Set.Icc (-T) T, ∀ t ∈ Set.Icc (-T) T,
        |iteratedDeriv (cD d) (sphPath (h ω) x) s - iteratedDeriv (cD d) (sphPath (h ω) x) t| ≤ C * |s - t| ^ δ) ∧
    -- (A2) the moving-average law (2.4), with the a.e.-measurability of the left map (SV#03)
    AEMeasurable (fun ω => sphPath (h ω) x) P ∧
    P.map (fun ω => sphPath (h ω) x) = Copy.twoSidedWienerLaw.map (Copy.maPath d) ∧
    -- (A3)
    IsGaussianProcess (fun (p : ℝ × Fin (cD d)) ω => derivVec d (sphPath (h ω) x) p.1 p.2) P ∧
    (∀ t i, ∫ ω, derivVec d (sphPath (h ω) x) t i ∂P = 0) ∧
    (∀ r : ℝ, P.map (fun ω t => derivVec d (sphPath (h ω) x) (t + r)) = P.map (fun ω t => derivVec d (sphPath (h ω) x) t)) ∧
    (∀ t u : ℝ, 0 ≤ u → ∀ i j, cov[fun ω => derivVec d (sphPath (h ω) x) (t + u) i,
      fun ω => derivVec d (sphPath (h ω) x) t j; P] = (NormedSpace.exp (u • matA d) * sigmaInf d) i j) ∧
    (∀ t r : ℝ, 0 ≤ r →
      IndepFun (fun ω => derivVec d (sphPath (h ω) x) (t + r) -
          (NormedSpace.exp (r • matA d)).mulVec (derivVec d (sphPath (h ω) x) t))
        (fun ω (u : Set.Iic t) => derivVec d (sphPath (h ω) x) u) P ∧
      ∀ i j, cov[fun ω => (derivVec d (sphPath (h ω) x) (t + r) -
          (NormedSpace.exp (r • matA d)).mulVec (derivVec d (sphPath (h ω) x) t)) i,
        fun ω => (derivVec d (sphPath (h ω) x) (t + r) -
          (NormedSpace.exp (r • matA d)).mulVec (derivVec d (sphPath (h ω) x) t)) j; P] = sigmaR d r i j) ∧
    (∀ t r : ℝ, 0 ≤ r →
      IndepFun (fun ω => derivVec d (sphPath (h ω) x) (t + r) -
          (NormedSpace.exp (r • matA d)).mulVec (xiFlat d (drivingPath d (sphPath (h ω) x)) t))
        (fun ω (p : Set.Iic t × Set.Iic t) =>
          drivingPath d (sphPath (h ω) x) p.1 - drivingPath d (sphPath (h ω) x) p.2) P ∧
      ∀ i j, cov[fun ω => (derivVec d (sphPath (h ω) x) (t + r) -
          (NormedSpace.exp (r • matA d)).mulVec (xiFlat d (drivingPath d (sphPath (h ω) x)) t)) i,
        fun ω => (derivVec d (sphPath (h ω) x) (t + r) -
          (NormedSpace.exp (r • matA d)).mulVec (xiFlat d (drivingPath d (sphPath (h ω) x)) t)) j; P] = sigmaR d r i j) ∧
    -- (A4)
    (∃ W : Ω → C(ℝ, ℝ), Copy.IsBMPath W P ∧ ∀ᵐ ω ∂P, W ω = drivingPath d (sphPath (h ω) x)) ∧
    (∀ᵐ ω ∂P, SolvesLangevin d (derivVec d (sphPath (h ω) x)) (drivingPath d (sphPath (h ω) x)) ∧
      sphPath (h ω) x = Copy.maPath d (drivingPath d (sphPath (h ω) x)) ∧
      ∀ t, derivVec d (sphPath (h ω) x) t = xiFlat d (drivingPath d (sphPath (h ω) x)) t) ∧
    -- (A5)
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (W : Ω' → C(ℝ, ℝ))
      (Y : Ω' → C(ℝ, Fin (cD d) → ℝ)), Copy.IsBMPath W P' → Measurable Y →
      (∀ᵐ ω ∂P', SolvesLangevin d (Y ω) (W ω)) →
      IsTightMeasureSet {μ | ∃ s ≤ (0 : ℝ), μ = P'.map fun ω => Y ω s} →
      (∀ᵐ ω ∂P', ∀ t, Y ω t = xiFlat d (W ω) t) ∧
      P'.map (fun ω t => Y ω t) = P.map (fun ω t => derivVec d (sphPath (h ω) x) t)) := by
  obtain ⟨W, hW, hgood⟩ := exists_drivingBM_sphPath hd hd4 hh x
  have hHolW := IsBMPath.ae_holder hHol hW
  have hdrv : ∀ᵐ ω ∂P, drivingPath d (sphPath (h ω) x) = W ω := hgood.mono fun ω hω => by
    rw [hω.1]; exact drivingPath_maPath hd hd4 hω.2.2 hω.2.1
  have hder : ∀ᵐ ω ∂P, ∀ t, derivVec d (sphPath (h ω) x) t = xiFlat d (W ω) t := hgood.mono fun ω hω t => by
    rw [hω.1]; exact derivVec_maPath hd hd4 hω.2.2 t
  have hderF : (fun ω t => derivVec d (sphPath (h ω) x) t) =ᵐ[P] fun ω t => xiFlat d (W ω) t :=
    hder.mono fun ω hω => funext hω
  have hM : ∀ t r, (fun ω => derivVec d (sphPath (h ω) x) (t + r) -
      (NormedSpace.exp (r • matA d)).mulVec (derivVec d (sphPath (h ω) x) t)) =ᵐ[P] markovIncr d W t r :=
    fun t r => hder.mono fun ω hω => by simp only [markovIncr, hω]
  have hM' : ∀ t r, (fun ω => derivVec d (sphPath (h ω) x) (t + r) -
      (NormedSpace.exp (r • matA d)).mulVec (xiFlat d (drivingPath d (sphPath (h ω) x)) t)) =ᵐ[P] markovIncr d W t r :=
    fun t r => (hder.and hdrv).mono fun ω hω => by simp only [markovIncr, hω.1, hω.2]
  have hΦ : Measurable fun w : C(ℝ, ℝ) => fun t => xiFlat d w t :=
    measurable_pi_iff.2 fun t => measurable_xiFlat_apply d t
  refine ⟨?_, aemeasurable_sphPath' (by omega) hh x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (A1)
    filter_upwards [hgood, hHolW] with ω hω hH
    rw [hω.1]
    refine ⟨by rw [coe_maPath hd4 hω.2.2]; exact contDiff_Sd hd hd4 (W ω).continuous hω.2.2, fun δ hδ T => ?_⟩
    obtain ⟨Cω, hCω⟩ := hH δ hδ T
    exact holder_iteratedDeriv_maPath hd hd4 hω.2.2 hδ.1 (by linarith [hδ.2]) hCω
  · -- (A2)
    rw [map_sphPath (by omega) hh x, Copy.twoSidedWienerLaw_eq, Copy.maPath_eq,
      GMCTilings.map_twoSidedWienerLaw_maPath (by omega)]
  · -- Gaussian
    refine (isGaussianProcess_xiFlat hd hd4 hW).congr fun p => ?_
    filter_upwards [hder] with ω hω
    rw [hω]
  · -- centred
    intro t i
    rw [integral_congr_ae (hder.mono fun ω hω => by rw [hω t]), integral_xiFlat hd hd4 hW]
  · -- stationary
    intro r
    rw [Measure.map_congr (hder.mono fun ω hω => funext fun t => hω (t + r)), Measure.map_congr hderF]
    exact map_xiFlat_shift d hW r
  · -- covariance
    intro t u hu i j
    rw [covariance_congr_ae (hder.mono fun ω hω => by rw [hω (t + u)]) (hder.mono fun ω hω => by rw [hω t])]
    exact covariance_xiFlat_shift hd hd4 hW t hu i j
  · -- Markov, own past
    intro t r hr
    refine ⟨(indepFun_markov_past hd hd4 hW t hr).congr (hM t r).symm
      (hder.mono fun ω hω => funext fun u => (hω u).symm), fun i j => ?_⟩
    rw [covariance_congr_ae (X' := fun ω => markovIncr d W t r ω i) (Y' := fun ω => markovIncr d W t r ω j)
      ((hM t r).mono fun ω hω => congrFun hω i) ((hM t r).mono fun ω hω => congrFun hω j)]
    exact covariance_markov hd hd4 hW t hr i j
  · -- Markov, increment filtration
    intro t r hr
    refine ⟨(indepFun_markov_incr hd hd4 hW t hr).congr (hM' t r).symm
      (hdrv.mono fun ω hω => funext fun p => by beta_reduce; rw [hω]), fun i j => ?_⟩
    rw [covariance_congr_ae (X' := fun ω => markovIncr d W t r ω i) (Y' := fun ω => markovIncr d W t r ω j)
      ((hM' t r).mono fun ω hω => congrFun hω i) ((hM' t r).mono fun ω hω => congrFun hω j)]
    exact covariance_markov hd hd4 hW t hr i j
  · -- (A4) the driving Brownian motion
    exact ⟨W, (Copy.isBMPath_iff W P).2 hW, hdrv.mono fun ω hω => hω.symm⟩
  · -- (A4) the equation
    filter_upwards [hgood, hdrv] with ω hω hd'
    rw [hd', hω.1]
    exact ⟨solvesLangevin_derivVec_maPath hd hd4 hω.2.2, rfl, derivVec_maPath hd hd4 hω.2.2⟩
  · -- (A5)
    intro Ω' _ P' _ W' Y hW' hY hL htight
    have hW'' := (Copy.isBMPath_iff W' P').1 hW'
    have hU := langevin_tight_unique hd hd4 hW'' hY hL htight
    refine ⟨hU, ?_⟩
    rw [Measure.map_congr (hU.mono fun ω hω => funext hω), Measure.map_congr hderF]
    show P'.map ((fun w : C(ℝ, ℝ) => fun t => xiFlat d w t) ∘ W') = P.map ((fun w : C(ℝ, ℝ) => fun t => xiFlat d w t) ∘ W)
    rw [← Measure.map_map hΦ hW''.measurable, ← Measure.map_map hΦ hW.measurable, hW''.map_eq hW]

end LBMHigherDim
