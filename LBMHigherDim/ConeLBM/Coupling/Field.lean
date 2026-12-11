import LBMHigherDim.ConeLBM.Main
import LBMHigherDim.Cone.RadialTwo
import LBMHigherDim.Field.FieldClass
import HigherDimLQGMetric.Thm13.Coupling

/-!
# The coupled cone (blueprint L6, Lemma L6.6 (a), (b))

On the coupled space `(h, S⋆) ∼ normLGFLaw d ⊗ P⋆_{d,κ}` (`cplLaw`), the field `h⋆ = 𝖵^β[S⋆] + h_sph` (`cplField`) is a
`β`-quantum cone: its law is `coneLaw d β κ` (`map_cplField`). A.s. `h⋆ = h − β log|·| + f` off `0` in the sense of sphere
averages: for every sphere `∂B(z, r)` at distance `≥ 2δ` from `0`, the sphere averages of `h⋆` are those of `h + Φ_δ`, with
`Φ_δ` the continuous cut-off of `φ = −β log|·| + f` at radius `δ` (`sphereAvg_cplField`).

* `sphereAvgSeq_ofFun_eventuallyEq`: locality of the mollified sphere averages.
* `radialCut`: `x ↦ 𝖵^β[S](max(|x|, δ))`, continuous.
* `radPathM`: a Borel version of the radial path `S` of `h` (GMCTilings `exists_measurable_radialPath`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings GMCTilings.Cone
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Locality of the sphere averages -/

/-- If a locally integrable `f` agrees with a continuous `F` at norms `≥ δ` and the sphere `∂B(z, r)` stays at norms `≥ 2δ`,
the mollified sphere averages of `f` and `F` agree for large `n`. -/
theorem sphereAvgSeq_ofFun_eventuallyEq {f : Rd d → ℝ} (hL : LocallyIntegrable f volume) (F : C(Rd d, ℝ)) {δ : ℝ}
    (hδ : 0 < δ) (hfF : ∀ x : Rd d, δ ≤ ‖x‖ → f x = F x) {r : ℝ} {z : Rd d}
    (hsph : ∀ u : Rd d, ‖u‖ = 1 → 2 * δ ≤ ‖z + r • u‖) :
    ∀ᶠ n : ℕ in atTop, sphereAvgSeq (Distribution.ofFun ⊤ f volume ⊤ : DistRd d) r z n =
      sphereAvgSeq (ofCont F) r z n := by
  have hLon : LocallyIntegrableOn f ((⊤ : TopologicalSpace.Opens (Rd d)) : Set (Rd d)) volume :=
    locallyIntegrableOn_top_iff.2 hL
  have hsmall : ∀ᶠ n : ℕ in atTop, ((2 : ℝ) ^ n)⁻¹ ≤ δ := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
    exact (h.eventually_lt_const hδ).mono fun _ hn => hn.le
  filter_upwards [hsmall] with n hn
  unfold sphereAvgSeq
  refine integral_congr_ae ?_
  filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
  rw [Distribution.ofFun_apply hLon, ofCont_apply]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  by_cases hy : ((2 : ℝ) ^ n)⁻¹ ≤ ‖y - (z + r • u)‖
  · rw [show (bumpTest n (z + r • u)) y = 0 from bumpTest_eq_zero hy]
    simp
  · have hyu : ‖y - (z + r • u)‖ < δ := lt_of_lt_of_le (not_le.1 hy) hn
    have h2 := hsph u hu
    have htri : ‖z + r • u‖ ≤ ‖y‖ + ‖y - (z + r • u)‖ := by
      calc ‖z + r • u‖ = ‖y - (y - (z + r • u))‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    show _ * f y = _ * F y
    rw [hfF y (by linarith)]

/-- `sphereAvg` only depends on the tail of the mollified sequence. -/
theorem sphereAvg_congr_of_eventuallyEq {g g' : DistRd d} {r : ℝ} {z : Rd d}
    (h : sphereAvgSeq g r z =ᶠ[atTop] sphereAvgSeq g' r z) : sphereAvg g r z = sphereAvg g' r z := by
  rw [sphereAvg_eq_limUnder, sphereAvg_eq_limUnder, limUnder, limUnder, Filter.map_congr h]

/-! ### Radial cut-offs -/

/-- `x ↦ 𝖵^α[S](max(|x|, δ)) = S(−log(|x| ∨ δ)) − α log(|x| ∨ δ)`, continuous for `δ > 0`. -/
def radialCut (α : ℝ) (S : C(ℝ, ℝ)) {δ : ℝ} (hδ : 0 < δ) : C(Rd d, ℝ) :=
  ⟨fun x => radialValue α S (max ‖x‖ δ),
    (continuousOn_radialValue α S).comp_continuous (by fun_prop) fun x => lt_of_lt_of_le hδ (le_max_right _ _)⟩

theorem radialCut_apply (α : ℝ) (S : C(ℝ, ℝ)) {δ : ℝ} (hδ : 0 < δ) (x : Rd d) :
    radialCut α S hδ x = radialValue α S (max ‖x‖ δ) := rfl

theorem radialCut_of_le (α : ℝ) (S : C(ℝ, ℝ)) {δ : ℝ} (hδ : 0 < δ) {x : Rd d} (hx : δ ≤ ‖x‖) :
    radialCut α S hδ x = radialValue α S ‖x‖ := by
  rw [radialCut_apply, max_eq_left hx]

theorem measurable_radialCut_uncurry {X : Type*} [MeasurableSpace X] {S : X → C(ℝ, ℝ)} (hS : Measurable S) (α : ℝ)
    {δ : ℝ} (hδ : 0 < δ) : Measurable fun p : X × Rd d => radialCut α (S p.1) hδ p.2 := by
  simp only [radialCut_apply]
  exact (measurable_radialValue_uncurry α).comp ((hS.comp measurable_fst).prodMk
    (measurable_snd.norm.max measurable_const))

/-- Locality for `𝖵^α[S]`: on spheres at norms `≥ 2δ` its mollified sphere averages are those of the cut-off. -/
theorem sphereAvgSeq_radialDist_eventuallyEq (hd : 1 ≤ d) (α : ℝ) {S : C(ℝ, ℝ)} (hS : IsSublinear S) {δ : ℝ}
    (hδ : 0 < δ) {r : ℝ} {z : Rd d} (hsph : ∀ u : Rd d, ‖u‖ = 1 → 2 * δ ≤ ‖z + r • u‖) :
    ∀ᶠ n : ℕ in atTop, sphereAvgSeq (radialDist α S : DistRd d) r z n =
      sphereAvgSeq (ofCont (radialCut α S hδ)) r z n :=
  sphereAvgSeq_ofFun_eventuallyEq (locallyIntegrable_radialFun hd α hS) _ hδ
    (fun _ hx => (radialCut_of_le α S hδ hx).symm) hsph

/-! ### A Borel radial path -/

/-- A Borel version of `radialPath` (GMCTilings `exists_measurable_radialPath`). -/
def radPathM : DistRd d → C(ℝ, ℝ) := Classical.choose (exists_measurable_radialPath (d := d))

theorem measurable_radPathM : Measurable (radPathM (d := d)) :=
  (Classical.choose_spec (exists_measurable_radialPath (d := d))).1

theorem radPathM_eq {f : DistRd d} (hf : Continuous (GMCTilings.radialProfile f)) : radPathM f = radialPath f :=
  (Classical.choose_spec (exists_measurable_radialPath (d := d))).2 f hf

theorem conePath_zero_eq (f : DistRd d) : conePath 0 f = radialPath f := by
  ext t; simp [conePath]

/-! ### The coupled space -/

/-- The law of the coupled pair `(h, S⋆)`: a normalized LGF and an independent `P⋆_{d,κ}` path (Lemma L6.6). -/
def cplLaw (d : ℕ) (κ : ℝ) : Measure (DistRd d × C(ℝ, ℝ)) := (normLGFLaw d).prod (coneRadialLaw d κ)

/-- The coupled cone `h⋆ = 𝖵^β[S⋆] + h_sph` (Lemma L6.6). -/
def cplField (β : ℝ) (ω : DistRd d × C(ℝ, ℝ)) : DistRd d := coneMap β (ω.2, sphericalPart ω.1)

theorem measurable_cplField (β : ℝ) : Measurable (cplField (d := d) β) :=
  (measurable_coneMap β).comp (measurable_snd.prodMk (measurable_sphericalPart.comp measurable_fst))

theorem isProbabilityMeasure_cplLaw (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) : IsProbabilityMeasure (cplLaw d κ) := by
  have := isProbabilityMeasure_normLGFLaw hd
  have := (radialInput_lgfRadialLaw' hd).isProbabilityMeasure_coneRadialLaw hκ
  unfold cplLaw; infer_instance

/-- **Lemma L6.6 (a)**: the coupled field is a `β`-quantum cone, i.e. has the law `coneLaw d β κ`. -/
theorem map_cplField (hd : 2 ≤ d) {β κ : ℝ} (hκ : 0 < κ) : (cplLaw d κ).map (cplField β) = coneLaw d β κ := by
  have := isProbabilityMeasure_normLGFLaw hd
  have := (radialInput_lgfRadialLaw' hd).isProbabilityMeasure_coneRadialLaw hκ
  have hpair : Measurable fun ω : DistRd d × C(ℝ, ℝ) => (ω.2, sphericalPart ω.1) :=
    measurable_snd.prodMk (measurable_sphericalPart.comp measurable_fst)
  have e1 : (cplLaw d κ).map (fun ω : DistRd d × C(ℝ, ℝ) => (ω.2, sphericalPart ω.1)) =
      (coneRadialLaw d κ).prod (sphericalLaw d) := by
    have e2 : (fun ω : DistRd d × C(ℝ, ℝ) => (ω.2, sphericalPart ω.1)) =
        Prod.map id sphericalPart ∘ Prod.swap := rfl
    rw [e2, ← Measure.map_map (measurable_id.prodMap measurable_sphericalPart) measurable_swap, cplLaw,
      Measure.prod_swap, ← Measure.map_prod_map _ _ measurable_id measurable_sphericalPart, Measure.map_id, sphericalLaw]
  have e3 : cplField (d := d) β = coneMap β ∘ fun ω : DistRd d × C(ℝ, ℝ) => (ω.2, sphericalPart ω.1) := rfl
  rw [e3, coneLaw, ← e1, Measure.map_map (measurable_coneMap β) hpair]

/-- The normalized LGF of the coupled space. -/
theorem isNormalizedLGF_cplLaw (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    IsNormalizedLGF (fun ω : DistRd d × C(ℝ, ℝ) => ω.1) (cplLaw d κ) := by
  have := isProbabilityMeasure_normLGFLaw hd
  have := (radialInput_lgfRadialLaw' hd).isProbabilityMeasure_coneRadialLaw hκ
  refine l8_isNormalizedLGF_of_map_eq measurable_fst (isNormalizedLGF_normLGFLaw hd) ?_
  rw [cplLaw, Measure.map_fst_prod (μ := normLGFLaw d) (ν := coneRadialLaw d κ), measure_univ, one_smul, Measure.map_id]

/-! ### The a.s. regularity of the coupled pair -/

/-- The regularity of `(h, S⋆)` used by the coupling: continuous radial profile of `h`, sublinear `S` and `S⋆`. -/
structure CplGood (ω : DistRd d × C(ℝ, ℝ)) : Prop where
  radial : Continuous (GMCTilings.radialProfile ω.1)
  sub : IsSublinear (radPathM ω.1)
  subStar : IsSublinear ω.2

theorem ae_cplGood (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) : ∀ᵐ ω ∂(cplLaw d κ), CplGood ω := by
  have := isProbabilityMeasure_normLGFLaw hd
  have hA := radialInput_lgfRadialLaw' hd
  have := hA.isProbabilityMeasure_coneRadialLaw hκ
  have h1 : ∀ᵐ f ∂(normLGFLaw d), Continuous (GMCTilings.radialProfile f) ∧ IsSublinear (radPathM f) := by
    filter_upwards [ae_isRegularField_normLGFLaw hd, ae_sublinear_radialPath hd (ae_isSublinear_lgfRadialLaw hd)]
      with f hf hs
    exact ⟨hf.continuous, by rwa [radPathM_eq hf.continuous]⟩
  have h2 : ∀ᵐ S ∂(coneRadialLaw d κ), IsSublinear S := hA.ae_sublinear_coneRadialLaw hκ
  have e1 : (cplLaw d κ).map Prod.fst = normLGFLaw d := by
    rw [cplLaw, Measure.map_fst_prod (μ := normLGFLaw d) (ν := coneRadialLaw d κ), measure_univ, one_smul]
  have e2 : (cplLaw d κ).map Prod.snd = coneRadialLaw d κ := by
    rw [cplLaw, Measure.map_snd_prod (μ := normLGFLaw d) (ν := coneRadialLaw d κ), measure_univ, one_smul]
  rw [← e1] at h1
  rw [← e2] at h2
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, ae_of_ae_map measurable_snd.aemeasurable h2]
    with ω h1 h2
  exact ⟨h1.1, h1.2, h2⟩

/-! ### Lemma L6.6 (b): `h⋆ = h − β log|·| + f` off `0` -/

/-- `φ(x) = 𝖵^β[S⋆](|x|) − 𝖵^0[S](|x|) = −β log|x| + f(x)`, `f(x) = S⋆(−log|x|) − S(−log|x|)`. -/
def cplPhi (β : ℝ) (ω : DistRd d × C(ℝ, ℝ)) (x : Rd d) : ℝ :=
  radialValue β ω.2 ‖x‖ - radialValue 0 (radPathM ω.1) ‖x‖

theorem measurable_cplPhi (β : ℝ) : Measurable fun p : (DistRd d × C(ℝ, ℝ)) × Rd d => cplPhi β p.1 p.2 := by
  unfold cplPhi
  exact ((measurable_radialValue_uncurry β).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd.norm)).sub
    ((measurable_radialValue_uncurry 0).comp ((measurable_radPathM.comp (measurable_fst.comp measurable_fst)).prodMk
      measurable_snd.norm))

theorem continuousOn_cplPhi (β : ℝ) (ω : DistRd d × C(ℝ, ℝ)) : ContinuousOn (cplPhi β ω) {0}ᶜ := by
  have hn : ContinuousOn (fun x : Rd d => ‖x‖) {0}ᶜ := continuous_norm.continuousOn
  have hmaps : MapsTo (fun x : Rd d => ‖x‖) {0}ᶜ (Ioi 0) := fun x hx => norm_pos_iff.2 hx
  exact ((continuousOn_radialValue β ω.2).comp hn hmaps).sub ((continuousOn_radialValue 0 _).comp hn hmaps)

/-- The continuous cut-off `Φ_δ` of `φ`. -/
def cplCut (β : ℝ) {δ : ℝ} (hδ : 0 < δ) (ω : DistRd d × C(ℝ, ℝ)) : C(Rd d, ℝ) :=
  radialCut β ω.2 hδ - radialCut 0 (radPathM ω.1) hδ

theorem cplCut_of_le (β : ℝ) {δ : ℝ} (hδ : 0 < δ) (ω : DistRd d × C(ℝ, ℝ)) {x : Rd d} (hx : δ ≤ ‖x‖) :
    cplCut β hδ ω x = cplPhi β ω x := by
  simp only [cplCut, ContinuousMap.sub_apply, radialCut_of_le _ _ hδ hx, cplPhi]

theorem measurable_cplCut_uncurry (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Measurable fun p : (DistRd d × C(ℝ, ℝ)) × Rd d => cplCut β hδ p.1 p.2 := by
  simp only [cplCut, ContinuousMap.sub_apply]
  exact (measurable_radialCut_uncurry measurable_snd β hδ).sub
    (measurable_radialCut_uncurry (measurable_radPathM.comp measurable_fst) 0 hδ)

/-- **Lemma L6.6 (b), sphere-average form**: on `CplGood`, for every sphere `∂B(z, r)` at norms `≥ 2δ`, the sphere average of
`h⋆` is that of `h + Φ_δ`. -/
theorem sphereAvg_cplField (hd : 1 ≤ d) (β : ℝ) {ω : DistRd d × C(ℝ, ℝ)} (hω : CplGood ω) {δ : ℝ} (hδ : 0 < δ)
    {r : ℝ} {z : Rd d} (hsph : ∀ u : Rd d, ‖u‖ = 1 → 2 * δ ≤ ‖z + r • u‖) :
    sphereAvg (cplField β ω) r z = sphereAvg (addFun ω.1 (cplCut β hδ ω)) r z := by
  have hsplit : ω.1 = radialDist 0 (radPathM ω.1) + sphericalPart ω.1 := by
    have := eq_radialDist_add_sphericalPart (α := 0) hd hω.radial
    rwa [conePath_zero_eq, ← radPathM_eq hω.radial] at this
  have hsph' : sphericalPart ω.1 = ω.1 - radialDist 0 (radPathM ω.1) := by
    nth_rewrite 2 [hsplit]; abel
  refine sphereAvg_congr_of_eventuallyEq ?_
  filter_upwards [sphereAvgSeq_radialDist_eventuallyEq hd β hω.subStar hδ hsph,
    sphereAvgSeq_radialDist_eventuallyEq hd 0 hω.sub hδ hsph] with n h1 h2
  have e : ofCont (cplCut β hδ ω) = ofCont (radialCut β ω.2 hδ) - ofCont (radialCut 0 (radPathM ω.1) hδ) :=
    (ofContLM d).map_sub _ _
  rw [cplField, coneMap, hsph', sphereAvgSeq_add, sphereAvgSeq_sub, addFun, sphereAvgSeq_add, e, sphereAvgSeq_sub,
    h1, h2]
  ring

/-- `f(y) = S⋆(−log|y|) − S(−log|y|)`, the continuous part of `h⋆ − h + β log|·|` (Lemma L6.6 (b)). -/
def cplF (ω : DistRd d × C(ℝ, ℝ)) (y : Rd d) : ℝ := ω.2 (-Real.log ‖y‖) - radPathM ω.1 (-Real.log ‖y‖)

theorem cplPhi_eq (β : ℝ) (ω : DistRd d × C(ℝ, ℝ)) (y : Rd d) :
    cplPhi β ω y = -β * Real.log ‖y‖ + cplF ω y := by
  simp only [cplPhi, cplF, radialValue]; ring

theorem continuousOn_cplF (ω : DistRd d × C(ℝ, ℝ)) : ContinuousOn (cplF ω) {0}ᶜ := by
  have h := (continuousOn_cplPhi 0 ω)
  refine h.congr fun y _ => ?_
  rw [cplPhi_eq]; ring

/-- **Lemma L6.6 (b), growth**: on `CplGood`, for every `ε > 0` there is `C` with `|f(y)| ≤ C + ε |log|y||` for `y ≠ 0`. -/
theorem abs_cplF_le {ω : DistRd d × C(ℝ, ℝ)} (hω : CplGood ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ y : Rd d, |cplF ω y| ≤ C + ε * |Real.log ‖y‖| := by
  obtain ⟨C₁, hC₁⟩ := hω.subStar (ε / 2) (half_pos hε)
  obtain ⟨C₂, hC₂⟩ := hω.sub (ε / 2) (half_pos hε)
  refine ⟨C₁ + C₂, fun y => ?_⟩
  have h1 := hC₁ (-Real.log ‖y‖)
  have h2 := hC₂ (-Real.log ‖y‖)
  rw [abs_neg] at h1 h2
  calc |cplF ω y| ≤ |ω.2 (-Real.log ‖y‖)| + |radPathM ω.1 (-Real.log ‖y‖)| := abs_sub _ _
    _ ≤ C₁ + C₂ + ε * |Real.log ‖y‖| := by linarith

end LBMHigherDim
