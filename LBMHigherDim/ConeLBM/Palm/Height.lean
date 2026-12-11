import LBMHigherDim.ConeLBM.Palm.Main
import LBMHigherDim.Cone.RadialTwo
import GMCTilings.Cone.Measurable

/-!
# The height of the cone (blueprint L6, Lemma L6.12, Lemma L6.4 (f), for HigherDimLQGMetric's `sphereAvg`)

`ConeHeightInput d` (the last-passage radius of every dilate `a_τ h⋆` at `0` is `e^τ`, with a measurable height) is proved
from the definition of the `α`-quantum cone and ONE named input:

* `ConeSphereDilationInput d` — a.s. the cone lies in a measurable set `G` of fields `f` with a continuous radial profile such
  that for every `c, r > 0` the bump sphere averages of the dilate `f(c ·)` at `0` (HD's `sphereAvgSeq`, bumps at scales
  `2^{-(n+1)}`) converge to `f_{cr}(0)`. (For HD's `sphereAvg` this is exact for dyadic `c` only; for every `c` it holds on the
  event that the spherical part of the cone annihilates every radial test function — blueprint Lemma L6.5 (a) at `x = 0`,
  R2-L6#03's bridge `sphereAvg = 𝔞` at the origin.)

Proof (deterministic on `G ∩ T⁻¹(record paths)`, `T` GMCTilings' Borel version of `conePath`): the radial profile of `a_τ f`
is `t ↦ f_{e^{-(t+τ)}}(0) − Qτ`, so its cone path is GMCTilings' `movedPath κ τ S` (`S` the cone path of `f`), whose first
passage to `0` is `−τ` (`firstPassage_movedPath`); the level set of `a_τ f` at `0` is `{e^{τ−u} : S_u = κu}`, with largest
element `e^τ` because `S_0 = 0` and `S_u − κu > 0` for `u < 0`. The record properties hold a.s. by the cone's radial law
(`coneRadialLaw = palmLaw (lgfRadialLaw d) κ`, LBM-CONE's `recordLaw_lgfRadialLaw`, every `d ≥ 2`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings.Rerooting BouRabeeGwynne
open HigherDimLFPP (Rd)
open GMCTilings.Cone (IsSublinear fpM_of_sublinear)

variable {d : ℕ}

/-- **Named input (Lemma L6.5 (a) at the origin; R2-L6#03)** — see the module docstring. -/
def ConeSphereDilationInput.{u} (d : ℕ) : Prop :=
  Even d → ∀ {γ : ℝ}, Subcritical d γ → ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {hs : Ω → DistRd d},
    GMCTilings.IsAlphaQuantumCone d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ) hs P →
    ∃ G : Set (DistRd d), MeasurableSet G ∧ (∀ᵐ ω ∂P, hs ω ∈ G) ∧ ∀ f ∈ G, Continuous (GMCTilings.radialProfile f) ∧
      ∀ c : ℝ, 0 < c → ∀ r : ℝ, 0 < r →
        Tendsto (sphereAvgSeq (affineComp c 0 f) r 0) atTop (𝓝 (sphereAvg f (c * r) 0))

/-- The record paths: `S_0 = 0`, `S_u − κu > 0` for `u < 0`, sublinear. -/
def recordGood (κ : ℝ) : Set C(ℝ, ℝ) :=
  {S | S 0 = 0} ∩ ({S | ∀ u : ℝ, u < 0 → 0 < S u - κ * u} ∩ {S | IsSublinear S})

theorem measurableSet_recordGood (κ : ℝ) : MeasurableSet (recordGood κ) :=
  (measurableSet_eq_fun (GMCTilings.Cone.measurable_eval_real 0) measurable_const).inter
    ((GMCTilings.Cone.measurableSet_gamma κ).inter GMCTilings.Cone.measurableSet_isSublinear)

section Deterministic

variable {Q κ α : ℝ} {f : DistRd d}

/-- The sphere average of the dilate `a_τ f` at `0`, under the dilation property. -/
theorem sphereAvg_flowF (hd : 1 ≤ d)
    (hf : ∀ c : ℝ, 0 < c → ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq (affineComp c 0 f) r 0) atTop (𝓝 (sphereAvg f (c * r) 0)))
    (τ : ℝ) {r : ℝ} (hr : 0 < r) : sphereAvg (flowF Q τ f) r 0 = sphereAvg f (Real.exp (-τ) * r) 0 - Q * τ := by
  have h1 := hf _ (Real.exp_pos (-τ)) r hr
  show sphereAvg (addConst (affineComp (Real.exp (-τ)) 0 f) (Q * Real.log (Real.exp (-τ)) + 0)) r 0 = _
  rw [sphereAvg_addConst_of_tendsto hd h1, sphereAvg_eq_of_tendsto h1, Real.log_exp]
  ring

/-- The radial profile of the dilate: `t ↦ f_{e^{-(t+τ)}}(0) − Qτ`. -/
theorem radialProfile_flowF (hd : 1 ≤ d)
    (hf : ∀ c : ℝ, 0 < c → ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq (affineComp c 0 f) r 0) atTop (𝓝 (sphereAvg f (c * r) 0)))
    (τ t : ℝ) : GMCTilings.radialProfile (flowF Q τ f) t = GMCTilings.radialProfile f (t + τ) - Q * τ := by
  simp only [GMCTilings.radialProfile]
  rw [sphereAvg_flowF hd hf τ (Real.exp_pos _), ← Real.exp_add]
  congr 3
  ring

/-- The sphere average of `f` at `0` through its cone path. -/
theorem sphereAvg_eq_conePath (hc : Continuous (GMCTilings.radialProfile f)) {ρ : ℝ} (hρ : 0 < ρ) :
    sphereAvg f ρ 0 = GMCTilings.conePath α f (-Real.log ρ) + α * (-Real.log ρ) := by
  rw [GMCTilings.Cone.conePath_apply hc]
  simp only [GMCTilings.radialProfile, neg_neg, Real.exp_log hρ]
  ring

/-- **Lemma L6.4 (f) with Lemma L6.12**, deterministic: the last-passage radius of `a_τ f` at `0` is `e^τ`. -/
theorem isLevelAt_flowF (hd : 1 ≤ d) (hQ : Q = κ + α) (hc : Continuous (GMCTilings.radialProfile f))
    (hf : ∀ c : ℝ, 0 < c → ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq (affineComp c 0 f) r 0) atTop (𝓝 (sphereAvg f (c * r) 0)))
    (hS : GMCTilings.conePath α f ∈ recordGood κ) (τ : ℝ) : IsLevelAt Q (flowF Q τ f) (Real.exp τ) := by
  obtain ⟨h0, hpos, -⟩ := hS
  set S := GMCTilings.conePath α f with hSdef
  have h0' : S 0 = 0 := h0
  -- the level function in the variable `u = τ − log r`
  have key : ∀ r : ℝ, 0 < r → sphereAvg (flowF Q τ f) r 0 + Q * Real.log r =
      S (τ - Real.log r) - κ * (τ - Real.log r) := by
    intro r hr
    rw [sphereAvg_flowF hd hf τ hr, sphereAvg_eq_conePath (α := α) hc (by positivity)]
    have e : -Real.log (Real.exp (-τ) * r) = τ - Real.log r := by
      rw [Real.log_mul (Real.exp_pos _).ne' hr.ne', Real.log_exp]
      ring
    rw [e, hQ]
    ring
  have hmem : Real.exp τ ∈ embedLevelSet Q (flowF Q τ f) 0 := by
    refine ⟨Real.exp_pos _, ?_⟩
    rw [key _ (Real.exp_pos _), Real.log_exp, sub_self, h0']
    ring
  have hub : ∀ r ∈ embedLevelSet Q (flowF Q τ f) 0, r ≤ Real.exp τ := by
    rintro r ⟨hr, hr0⟩
    by_contra hlt
    rw [not_le] at hlt
    have hu : τ - Real.log r < 0 := by
      have := Real.log_lt_log (Real.exp_pos τ) hlt
      rw [Real.log_exp] at this
      linarith
    have := hpos _ hu
    rw [key r hr] at hr0
    linarith
  exact ⟨⟨_, hmem⟩, ⟨_, hub⟩, (IsGreatest.csSup_eq ⟨hmem, hub⟩)⟩

/-- **Lemma L6.12** (the height), deterministic: `Tm₀(a_τ f) = τ` for every `τ`, `Tm₀ = −(first passage of T)`. -/
theorem heightOf_flowF' (hd : 1 ≤ d) (hQ : Q = κ + α) {T : DistRd d → C(ℝ, ℝ)}
    (hTe : ∀ g, Continuous (GMCTilings.radialProfile g) → T g = GMCTilings.conePath α g)
    (hc : Continuous (GMCTilings.radialProfile f))
    (hf : ∀ c : ℝ, 0 < c → ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq (affineComp c 0 f) r 0) atTop (𝓝 (sphereAvg f (c * r) 0)))
    (hS : GMCTilings.conePath α f ∈ recordGood κ) (τ : ℝ) : heightOf κ T (flowF Q τ f) = τ := by
  obtain ⟨h0, hpos, hsub⟩ := hS
  set S := GMCTilings.conePath α f with hSdef
  have hprof : GMCTilings.radialProfile (flowF Q τ f) = fun t => GMCTilings.radialProfile f (t + τ) - Q * τ :=
    funext fun t => radialProfile_flowF hd hf τ t
  have hc' : Continuous (GMCTilings.radialProfile (flowF Q τ f)) := by
    rw [hprof]
    exact (hc.comp (continuous_id.add continuous_const)).sub continuous_const
  have hp : GMCTilings.conePath α (flowF Q τ f) = movedPath κ τ S := by
    ext t
    rw [GMCTilings.Cone.conePath_apply hc', hprof]
    simp only [movedPath, ContinuousMap.add_apply, ContinuousMap.const_apply, GMCTilings.Cone.pathShift_apply]
    have e := GMCTilings.Cone.conePath_apply (α := α) hc (t + τ)
    rw [← hSdef] at e
    rw [hQ, add_comm τ t]
    linarith
  have hsubm : IsSublinear (movedPath κ τ S) := isSublinear_add_const (hsub.pathShift τ) _
  rw [heightOf, hTe _ hc', hp, fpM_of_sublinear hsubm, firstPassage_movedPath h0 hpos τ, neg_neg]

end Deterministic

/-- **`ConeHeightInput d` from `ConeSphereDilationInput d`** (blueprint L6, Lemma L6.12 and Lemma L6.4 (f)). -/
theorem coneHeightInput_of_dilation.{u} (hD : ConeSphereDilationInput.{u} d) : ConeHeightInput.{u} d := by
  intro hd γ hγ Ω _ P _ hs hcone
  have hd2 := hγ.two_le
  have hd1 : 1 ≤ d := by omega
  set α := GMCTilings.alpha d γ with hα
  set Q := GMCTilings.coupling d γ with hQdef
  set κ := GMCTilings.coupling d γ - GMCTilings.alpha d γ with hκdef
  have hκ : 0 < κ := coupling_sub_alpha_pos hγ
  have hQ : Q = κ + α := by rw [hκdef]; ring
  obtain ⟨G, hGm, hGae, hG⟩ := hD hd hγ hcone
  obtain ⟨T, hTm, hTe⟩ := GMCTilings.Cone.exists_measurable_conePath (d := d) α
  -- the record properties of the cone path, a.s.
  have hP := recordLaw_lgfRadialLaw hd2 hκ
  have hrec : ∀ᵐ S ∂(GMCTilings.coneRadialLaw d κ), S ∈ recordGood κ := by
    rw [GMCTilings.Cone.coneRadialLaw_eq_palmLaw]
    filter_upwards [hP.ae_zero_palmLaw, hP.ae_pos_palmLaw, hP.ae_sublinear_palmLaw] with S h1 h2 h3 using ⟨h1, h2, h3⟩
  have hae_eq : (fun ω => GMCTilings.conePath α (hs ω)) =ᵐ[P] fun ω => T (hs ω) := by
    filter_upwards [hcone.continuous_radial] with ω hω
    exact (hTe _ hω).symm
  have hmeasC : AEMeasurable (fun ω => GMCTilings.conePath α (hs ω)) P :=
    ((hTm.comp hcone.measurable).aemeasurable).congr hae_eq.symm
  have h1 : ∀ᵐ ω ∂P, GMCTilings.conePath α (hs ω) ∈ recordGood κ := by
    refine ae_of_ae_map hmeasC ?_
    rw [hcone.radial_law]
    exact hrec
  -- the good set
  set G' : Set (DistRd d) := G ∩ T ⁻¹' recordGood κ with hG'
  have hG'm : MeasurableSet G' := hGm.inter (hTm (measurableSet_recordGood κ))
  have hG'ae : ∀ᵐ ω ∂P, hs ω ∈ G' := by
    filter_upwards [hGae, h1, hcone.continuous_radial] with ω hω hr hc
    refine ⟨hω, ?_⟩
    rw [Set.mem_preimage, hTe _ hc]
    exact hr
  have hG'prop : ∀ f ∈ G', Continuous (GMCTilings.radialProfile f) ∧
      (∀ c : ℝ, 0 < c → ∀ r : ℝ, 0 < r →
        Tendsto (sphereAvgSeq (affineComp c 0 f) r 0) atTop (𝓝 (sphereAvg f (c * r) 0))) ∧
      GMCTilings.conePath α f ∈ recordGood κ := by
    intro f hf
    obtain ⟨hc, hdil⟩ := hG f hf.1
    refine ⟨hc, hdil, ?_⟩
    have := hf.2
    rwa [Set.mem_preimage, hTe _ hc] at this
  refine ⟨⟨heightOf κ T, measurable_heightOf hκ hTm, ?_⟩, G', hG'm, hG'ae, fun f hf τ => ?_⟩
  · filter_upwards [hG'ae] with ω hω
    obtain ⟨hc, hdil, hS⟩ := hG'prop _ hω
    exact Eventually.of_forall fun τ => heightOf_flowF' hd1 hQ hTe hc hdil hS τ
  · obtain ⟨hc, hdil, hS⟩ := hG'prop f hf
    exact isLevelAt_flowF hd1 hQ hc hdil hS τ

end LBMHigherDim
