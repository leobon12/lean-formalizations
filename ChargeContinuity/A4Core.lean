import ChargeContinuity.SkelDef
import ChargeContinuity.A7Main
import StrongConfluence.LocMain
import StrongConfluence.SelInsert
import AllChargeCovariance.AdmLaw
import AllChargeCovariance.PlaneInternal

/-!
# `StA4`, part 1: from the clause `locality` to random elements of `LSC(F × F)`

The clause `locality` of Definition 1.1 gives a function of `g|_U` with values in `[0,∞]^{U×U}` and the PRODUCT `σ`-algebra. This says nothing directly about the Borel structure of the lsc functions on `F × F`.
The step in between is `factor`: on a Borel set `N` of full measure the restriction `g|_U` determines `D_g(·,·;U)`, hence `D_g(·,·;F)` for every `F ⊆ U` (`intDist_congr_subset`); for a Borel set `A` of codes the images of
`N ∩ {D_g(F) ∈ A}` and `N ∩ {D_g(F) ∉ A}` under the restriction are disjoint analytic sets, and a Borel set separates them. No Cameron–Martin shift is needed.

* `ae_code_apply`: almost surely the code has the values `D_g(x,y;F)`.
* `code_local`: for every admissible `g` and every `σ`-algebra `m` for which `g|_U` is measurable, the code of `D_g(·,·;F)` is a function measurable for `m`, up to a null set.
* `ae_intDist_add`: almost surely `D_{g+f}(·,·;F) = D_g(·,·;F)` for all continuous `f` and all sets `F` with `f = 0` on `F`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open AllChargeCovariance (IsAdmissible IsWholeSpaceField cylinder restr)
open NonposCharge (Setup intDist weylMet LSCOn)
open scoped Distributions ENNReal

namespace ChargeContinuity.A4
open Skel (LocF)

/-- **Metric-free form of the locality step.** If on the Borel set `N` the value `r a` determines `Z a`, then every event of `Z` is on `N` an event of `r`. -/
theorem factor {X R Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace R] [StandardBorelSpace R] [MeasurableSpace Y] {r : X → R} (hr : Measurable r) {Z : X → Y} (hZ : Measurable Z)
    {N : Set X} (hN : MeasurableSet N) (h : ∀ a ∈ N, ∀ b ∈ N, r a = r b → Z a = Z b) {A : Set Y} (hA : MeasurableSet A) : ∃ B : Set R, MeasurableSet B ∧ ∀ a ∈ N, (r a ∈ B ↔ Z a ∈ A) := by
  let _ := upgradeStandardBorel X
  let _ := upgradeStandardBorel R
  have h1 : AnalyticSet (r '' (N ∩ Z ⁻¹' A)) := (hN.inter (hZ hA)).analyticSet_image hr
  have h2 : AnalyticSet (r '' (N ∩ (Z ⁻¹' A)ᶜ)) := (hN.inter (hZ hA).compl).analyticSet_image hr
  have hd : Disjoint (r '' (N ∩ Z ⁻¹' A)) (r '' (N ∩ (Z ⁻¹' A)ᶜ)) := by
    rw [Set.disjoint_left]; rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩ ⟨b, ⟨hb, hb'⟩, hab⟩
    exact hb' (by have := h a ha b hb hab.symm; simpa [mem_preimage, ← this] using ha')
  obtain ⟨B, h3, h4, hB⟩ := h1.measurablySeparable h2 hd
  refine ⟨B, hB, fun a ha => ⟨fun hB' => ?_, fun hA' => h3 ⟨a, ⟨ha, hA'⟩, rfl⟩⟩⟩
  by_contra hn
  exact Set.disjoint_left.1 h4 ⟨a, ⟨ha, hn⟩, rfl⟩ hB'

variable {d : ℕ}

/-! ### One realization -/

theorem exp_zero_weight (M : ExtMetric (Space d)) (hM : Tkt.Reg M) : weylMet M (fun x => Real.exp ((0 : C(Space d, ℝ)) x)) = M := by
  have e : (fun x => Real.exp ((0 : C(Space d, ℝ)) x)) = fun _ : Space d => (1 : ℝ) := funext fun _ => Real.exp_zero
  rw [e, NonposCharge.Proofs.weylMet_one hM]

/-- the code of a regular metric, as a Borel function of the metric -/
theorem code_eq_wcode {F : Closeds (Space d)} {M : LSCMetric (Space d)} (hM : Tkt.Reg M.toExtMetric) : Lem.code F M.toExtMetric = Lem.wcode F (M, 0) := by
  rw [← Lem.code_exp hM, exp_zero_weight _ hM]

/-- the code of a regular metric has the values `M(x,y;F)` -/
theorem code_apply {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d))) {M : LSCMetric (Space d)} (hM : Tkt.Reg M.toExtMetric) (x : F × F) : Lem.code F M.toExtMetric x = intDist M.toExtMetric F x.1 x.2 := by
  have h := Lem.code_apply_exp hF hM 0 x
  rwa [exp_zero_weight _ hM] at h

/-- the internal distances in `U` determine the code on `F ⊆ U` -/
theorem code_congr_of_open {F : Closeds (Space d)} {U : Set (Space d)} (hFU : (F : Set (Space d)) ⊆ U) {M M' : ExtMetric (Space d)} (h : ∀ x ∈ U, ∀ y ∈ U, intDist M U x y = intDist M' U x y) :
    Lem.code F M = Lem.code F M' := by
  rw [Lem.code, Lem.code]; congr 1; funext p
  exact AllChargeCovariance.Plane.intDist_congr_subset hFU h p.1 p.2

/-! ### The field and its continuous part as one random element of a standard Borel space -/

/-- An admissible field `g` with its continuous part `f` can be moved to the law of `(g,f)` on the standard Borel space `𝓓' × C`. -/
theorem isAdmissible_fst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → Distr d} (hg : IsAdmissible g P) :
    ∃ f : Ω → C(Space d, ℝ), Measurable f ∧ IsAdmissible (Prod.fst : Distr d × C(Space d, ℝ) → Distr d) (P.map fun ω => (g ω, f ω)) := by
  obtain ⟨hm, f, hf, hw⟩ := hg
  have hsub : Measurable fun p : Distr d × C(Space d, ℝ) => (p.1 - Distribution.ofFun ⊤ p.2 volume ⊤ : Distr d) := by
    have h1 : Measurable fun p : Distr d × C(Space d, ℝ) => HigherDimLQGMetric.addFun p.1 (-p.2) := HigherDimLQGMetric.measurable_addFun.comp (measurable_fst.prodMk measurable_snd.neg)
    convert h1 using 2 with p
    change p.1 - HigherDimLQGMetric.ofCont p.2 = p.1 + HigherDimLQGMetric.ofCont (-p.2)
    rw [HigherDimLQGMetric.ofCont_neg, sub_eq_add_neg]
  refine ⟨f, hf, measurable_fst, Prod.snd, measurable_snd, Pin.field_iff.2 (NonposCharge.isWholeSpaceLGF_of_map_eq hsub (Pin.field_iff.1 hw) ?_)⟩
  rw [Measure.map_map hsub (hm.prodMk hf)]; rfl

/-! ### The three facts -/

variable [NeZero d] {K : NoiseKernel d} {t χ : ℝ} {D : Distr d → LSCMetric (Space d)}

/-- **Clause 0.** Almost surely, for ALL compact `F` at once, the code has the values `D_g(x,y;F)`. -/
theorem ae_code_apply (hD : IsMetricAssignment K t χ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → Distr d} (hg : IsAdmissible g P) :
    ∀ᵐ ω ∂P, ∀ F : Closeds (Space d), IsCompact (F : Set (Space d)) → ∀ x y : F, Lem.code F (D (g ω)).toExtMetric (x, y) = intDist (D (g ω)).toExtMetric F x y := by
  filter_upwards [A7.ae_reg hD P g hg] with ω h F hF x y using code_apply hF h (x, y)

/-- **Locality for the Borel structure of lsc functions**: `g` admissible, `F ⊆ U` compact, `m` a `σ`-algebra for which `g|_U` is measurable. -/
theorem code_local (hD : IsMetricAssignment K t χ D) {Ω : Type} (m : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → Distr d} (hg : IsAdmissible g P)
    {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d))) {U : Opens (Space d)} (hFU : (F : Set (Space d)) ⊆ U) (hm : Measurable[m, cylinder U] fun ω => restr U (g ω)) :
    LocF P m fun ω => Lem.code F (D (g ω)).toExtMetric := by
  obtain ⟨f, hf, hadm⟩ := isAdmissible_fst hg
  have hπ : Measurable fun ω => (g ω, f ω) := hg.1.prodMk hf
  set Q := P.map fun ω => (g ω, f ω) with hQ
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  have : StandardBorelSpace (Distr d) := HigherDimLQGMetric.standardBorelSpace_distOn (U := ⊤)
  have : StandardBorelSpace 𝓓'(U, ℝ) := HigherDimLQGMetric.standardBorelSpace_distOn (U := U)
  have := Loc.standardBorel_code F
  have : Nonempty (LSCOn F) := ⟨Lem.code F (D 0).toExtMetric⟩
  obtain ⟨Φ, -, hΦ⟩ := hD.locality Q Prod.fst hadm U
  have hgood := (A7.ae_reg hD Q Prod.fst hadm).and hΦ
  set good : Set (Distr d × C(Space d, ℝ)) := {p | Tkt.Reg (D p.1).toExtMetric ∧ ∀ x y : U, NonposCharge.intDist (D p.1).toExtMetric U x y = Φ (restr U p.1) (x, y)}
  let N : Set (Distr d × C(Space d, ℝ)) := (toMeasurable Q goodᶜ)ᶜ
  have hN : MeasurableSet N := (measurableSet_toMeasurable _ _).compl
  have hNg : N ⊆ good := compl_subset_comm.1 (subset_toMeasurable Q goodᶜ)
  have hNae : ∀ᵐ ω ∂P, (g ω, f ω) ∈ N := by
    refine ae_of_ae_map hπ.aemeasurable ?_
    refine mem_ae_iff.2 ?_
    change Q Nᶜ = 0
    rw [compl_compl, measure_toMeasurable]; exact hgood
  let Z : Distr d × C(Space d, ℝ) → LSCOn F := fun p => Lem.wcode F (D p.1, 0)
  have hZ : Measurable Z := (Lem.measurable_wcode hF).comp ((hD.measurable.comp measurable_fst).prodMk measurable_const)
  have hr : Measurable fun p : Distr d × C(Space d, ℝ) => restr U p.1 := AllChargeCovariance.ST.measurable_restr U measurable_fst
  have hdet : ∀ a ∈ N, ∀ b ∈ N, restr U a.1 = restr U b.1 → Z a = Z b := fun a ha b hb hab => by
    obtain ⟨ha1, ha2⟩ := hNg ha
    obtain ⟨hb1, hb2⟩ := hNg hb
    change Lem.wcode F (D a.1, 0) = Lem.wcode F (D b.1, 0)
    rw [← code_eq_wcode ha1, ← code_eq_wcode hb1]
    exact code_congr_of_open hFU fun x hx y hy => by rw [ha2 ⟨x, hx⟩ ⟨y, hy⟩, hb2 ⟨x, hx⟩ ⟨y, hy⟩, hab]
  obtain ⟨G, hG, hGe⟩ := Loc.exists_version m (P := P) (Z := fun ω => Z (g ω, f ω)) fun A hA => by
    obtain ⟨B, hB, hBe⟩ := factor hr hZ hN hdet hA
    refine ⟨(fun ω => restr U (g ω)) ⁻¹' B, hm hB, eventuallyEqSet_iff.2 ?_⟩
    filter_upwards [hNae] with ω hω using (hBe _ hω).symm
  refine ⟨G, hG, ?_⟩
  filter_upwards [hNae, hGe] with ω h1 h2
  rw [← h2]; exact code_eq_wcode (hNg h1).1

/-- **Clause (c).** Almost surely `D_{g+f}(·,·;F) = D_g(·,·;F)`, for all continuous `f` and all sets `F` on which `f = 0`. -/
theorem ae_intDist_add (hD : IsMetricAssignment K t χ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → Distr d} (hg : IsAdmissible g P) :
    ∀ᵐ ω ∂P, ∀ (f : C(Space d, ℝ)) (F : Set (Space d)), (∀ x ∈ F, f x = 0) → ∀ x y, intDist (D (addF (g ω) f)).toExtMetric F x y = intDist (D (g ω)).toExtMetric F x y := by
  filter_upwards [A7.ae_reg hD P g hg, hD.weyl P g hg] with ω h hw f F hf x y
  have hc : Continuous fun z => Real.exp (t * f z) := Real.continuous_exp.comp (f.continuous.const_mul t)
  have e : (D (addF (g ω) f)).toExtMetric = weylMet (D (g ω)).toExtMetric fun z => Real.exp (t * f z) := ExtMetric.ext fun p => by
    rw [h.weylMet_apply hc fun _ => Real.exp_pos _]; exact hw f p.1 p.2
  rw [e]
  exact Sel.intDist_weylMet_of_one h hc (fun _ => Real.exp_pos _) (fun z hz => by rw [hf z hz, mul_zero, Real.exp_zero]) x y

end ChargeContinuity.A4
