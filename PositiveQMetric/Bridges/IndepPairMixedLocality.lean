import PositiveQMetric.Bridges.IndepMixedLocality
import PositiveQMetric.Bridges.IndepMixedZero
import PositiveQMetric.S01.OpenInputs5

/-!
# INDEP-1: field 5 of `Theorem12OpenInputs5` (`pairMixedLocality`)

`asm5_pairMixedLocality_of_geometry`: `ASM5PairMixedLocalityInput p` holds, in exactly the form of
the field, with `a = 1/4`, `b = 3√d + 2`, from the named input `IndepCanonicalGeometry p` (bounded
balls, germ access and local intrinsic rational density for canonical rules), which
`indepCanonicalGeometry_of_xfer` derives from `XferS11Inputs p`. `asm5_pairMixedLocality_of_xfer`
states the result from `XferS11Inputs p`.

For each `(ε, A)`:

* `0 < A`: the test `MixedTest` (`mixedLocalTest_pos_r`);
* `A ≤ 0 < ε`: the two-coefficient test with connector reserve from `ε` and seed cost `0`;
* `A ≤ 0`, `ε ≤ 0`: the meeting test (both literal events coincide then; the test is exact).

The field modulo constants is handled as in E-24: everything is read from the field recentred by
its sphere average on a sphere inside the annulus (`HigherDimLQGMetric.exists_measurable_recentered_restrict`),
the rules' locality is applied to the recentred field, and the unknown factor `e^{-ξ h_r(z)}` is
invisible to the tests.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.Bridges

open Assembly S14 Interfaces

variable {d : ℕ}

/-! ### The identification hypotheses of (I) and (S) for decoded arrays -/

theorem arrIdent_le_band {M : ExtMetric (Fin d → ℝ)} {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    {κ : ℝ≥0∞} (h0 : κ ≠ 0) (ht : κ ≠ ⊤) {a : RatArr d} (hM : ArrIdent M z r κ a) :
    ∀ x ∈ testBand z r, ∀ y ∈ testBand z r,
      κ⁻¹ * decA a x y ≤ internalEDist (M.pt '' testBand z r) (M.pt x) (M.pt y) := by
  intro x hx y hy
  have hband := testBand_subset_workingAnnulus z hr
  change κ⁻¹ * envArr a x y ≤ _
  rw [hM x (hband hx) y (hband hy), ENNReal.inv_mul_cancel_left h0 ht]
  exact internalEDist_anti (image_mono hband) _ _

theorem arrIdent_ge_band {M : ExtMetric (Fin d → ℝ)} {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    {κ : ℝ≥0∞} (h0 : κ ≠ 0) (ht : κ ≠ ⊤) {a : RatArr d} (hM : ArrIdent M z r κ a) :
    ∀ x ∈ testBand z r, ∀ y ∈ testBand z r, M (x, y) ≤ κ⁻¹ * decA a x y := by
  intro x hx y hy
  have hband := testBand_subset_workingAnnulus z hr
  change _ ≤ κ⁻¹ * envArr a x y
  rw [hM x (hband hx) y (hband hy), ENNReal.inv_mul_cancel_left h0 ht]
  exact edist_le_internalEDist _ (M.pt x) (M.pt y)

theorem arrIdent_le_eK {E : ExtMetric (Fin d → ℝ)} {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    {κ : ℝ≥0∞} (h0 : κ ≠ 0) (ht : κ ≠ ⊤) {a : RatArr d} (hE : ArrIdent E z r κ a) :
    ∀ (j : ℕ) (x y : Fin d → ℝ),
      internalEDist (E.pt '' (fun _ : ℕ => workingAnnulus z r) j) (E.pt x) (E.pt y) ≤
        eKlim (fun j n x y => κ⁻¹ * mixK z r a j n x y) j x y := by
  intro j x y
  by_cases hxy : x ∈ workingExhaustion z r j ∧ y ∈ workingExhaustion z r j
  · rw [eKlim_mixK_inv hr h0 ht hE j hxy.1 hxy.2]
  · rw [eKlim_const_mul]
    unfold mixK
    rw [eKlim_decK, iSup_penK_of_not_mem (isClosed_workingExhaustion z r j) hxy, add_top,
      ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ht)]
    exact le_top

theorem arrIdent_ge_eK {E : ExtMetric (Fin d → ℝ)} {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    {κ : ℝ≥0∞} (h0 : κ ≠ 0) (ht : κ ≠ ⊤) {a : RatArr d} (hE : ArrIdent E z r κ a) :
    ∀ j, ∀ x ∈ workingExhaustion z r j, ∀ y ∈ workingExhaustion z r j,
      eKlim (fun j n x y => κ⁻¹ * mixK z r a j n x y) j x y ≤
        internalEDist (E.pt '' workingExhaustion z r j) (E.pt x) (E.pt y) := by
  intro j x hx y hy
  rw [eKlim_mixK_inv hr h0 ht hE j hx hy]
  exact internalEDist_anti (image_mono (workingExhaustion_subset z hr j)) _ _

/-! ### The zero-cost array tests -/

/-- Two-coefficient array test: connector at `(ε, 0)`, seed at `1`. -/
def MixedTest2 (z : Fin d → ℝ) (r : ℝ) (ε : ℝ) (s : RatArr d × RatArr d) : Prop :=
  IntrinsicSuccess2 (decA s.1) (decA s.2) (mixK z r s.2) ε 0 1 3 z r

/-- Meeting array test, seed at `1`. -/
def MixedMeet (z : Fin d → ℝ) (r : ℝ) (s : RatArr d × RatArr d) : Prop :=
  IntrinsicMeet (decA s.1) (decA s.2) (mixK z r s.2) 1 3 z r

/-- The measurability data of the decoded arrays. -/
theorem decoded_regularity (z : Fin d → ℝ) (r : ℝ) :
    (∀ (s : RatArr d × RatArr d), LowerSemicontinuous
      (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => decA s.1 xy.1 xy.2)) ∧
    Measurable (fun p : (RatArr d × RatArr d) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      decA p.1.1 p.2.1 p.2.2) ∧
    (∀ (s : RatArr d × RatArr d), LowerSemicontinuous
      (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => decA s.2 xy.1 xy.2)) ∧
    Measurable (fun p : (RatArr d × RatArr d) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      decA p.1.2 p.2.1 p.2.2) ∧
    (∀ (s : RatArr d × RatArr d) j n, Continuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) =>
      mixK z r s.2 j n xy.1 xy.2)) ∧
    (∀ j n, Measurable (fun p : (RatArr d × RatArr d) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      mixK z r p.1.2 j n p.2.1 p.2.2)) ∧
    (∀ (s : RatArr d × RatArr d) j x y, Monotone (fun n => mixK z r s.2 j n x y)) := by
  have hdec : ∀ (Φ : RatArr d × RatArr d → RatArr d), Measurable Φ →
      Measurable (fun p : (RatArr d × RatArr d) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        decA (Φ p.1) p.2.1 p.2.2) := by
    intro Φ hΦ
    have hm : Measurable (fun p : (RatArr d × RatArr d) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        (Φ p.1, p.2)) := (hΦ.comp measurable_fst).prodMk measurable_snd
    have h := (measurable_envArr (d := d)).comp hm
    exact h
  refine ⟨fun s => lowerSemicontinuous_envArr _, hdec Prod.fst measurable_fst,
    fun s => lowerSemicontinuous_envArr _, hdec Prod.snd measurable_snd,
    fun s j n => (continuous_lipArr _ n).add (continuous_penK _ n), fun j n => ?_,
    fun s j x y => (monotone_lipArr _ x y).add (monotone_penK _ x y)⟩
  have h1 : Measurable (fun p : (RatArr d × RatArr d) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      lipArr p.1.2 n p.2.1 p.2.2) :=
    (measurable_lipArr n).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable (fun p : (RatArr d × RatArr d) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      penK (workingExhaustion z r j) n p.2.1 p.2.2) :=
    (continuous_penK _ n).measurable.comp measurable_snd
  exact h1.add h2

theorem uMeasurableSet_mixedTest2_failure (z : Fin d → ℝ) (r ε : ℝ) :
    LQGMetric.UMeasurableSet {s : RatArr d × RatArr d | ¬ MixedTest2 z r ε s} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := decoded_regularity (d := d) z r
  have key := uMeasurableSet_intrinsicSuccess2 (S := RatArr d × RatArr d)
    (fun s => decA s.1) (fun s => decA s.2) (fun s => mixK z r s.2) h1 h2 h3 h4 h5 h6 h7
    ε 0 1 3 z r
  have key' : LQGMetric.UMeasurableSet {s : RatArr d × RatArr d | ¬ IntrinsicSuccess2 (decA s.1)
      (decA s.2) (mixK z r s.2) ε 0 1 3 z r} := fun μ hμ => (key μ hμ).compl
  unfold MixedTest2
  exact key'

theorem uMeasurableSet_mixedMeet_failure (z : Fin d → ℝ) (r : ℝ) :
    LQGMetric.UMeasurableSet {s : RatArr d × RatArr d | ¬ MixedMeet z r s} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := decoded_regularity (d := d) z r
  have key := uMeasurableSet_intrinsicMeet (S := RatArr d × RatArr d)
    (fun s => decA s.1) (fun s => decA s.2) (fun s => mixK z r s.2) h1 h2 h3 h4 h5 h6 h7
    1 3 z r
  have key' : LQGMetric.UMeasurableSet {s : RatArr d × RatArr d | ¬ IntrinsicMeet (decA s.1)
      (decA s.2) (mixK z r s.2) 1 3 z r} := fun μ hμ => (key μ hμ).compl
  unfold MixedMeet
  exact key'

/-! ### A generic sandwich from an array test -/

/-- **The sandwich from any array test** that is universally measurable, implies literal mixed
success at `(ε, A)` and is implied by literal mixed success at `(ε/2, A/2)`, for arrays decoding
to a common multiple of the two internal metrics. -/
theorem mixedLocal_of_test (p : Parameters) (hgeo : IndepCanonicalGeometry p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (ε A : ℝ) (z : Fin p.d → ℝ) {r : ℝ} (hr : 0 < r)
    (T : RatArr p.d × RatArr p.d → Prop)
    (hT : LQGMetric.UMeasurableSet {s : RatArr p.d × RatArr p.d | ¬ T s})
    (hI : ∀ (D' E' : ExtMetric (Fin p.d → ℝ)) (κ : ℝ≥0∞) (s : RatArr p.d × RatArr p.d),
      Continuous D'.val → Continuous E'.val → E'.IsLength → κ ≠ 0 → κ ≠ ⊤ →
      ArrIdent D' z r κ s.1 → ArrIdent E' z r κ s.2 → T s → MixedSuccess D' E' ε A 3 z r)
    (hS : ∀ (D' E' : ExtMetric (Fin p.d → ℝ)) (κ : ℝ≥0∞) (s : RatArr p.d × RatArr p.d),
      Continuous D'.val → Continuous E'.val → E'.IsLength → κ ≠ 0 → κ ≠ ⊤ →
      ArrIdent D' z r κ s.1 → ArrIdent E' z r κ s.2 →
      MixedSuccess D' E' (ε / 2) (A / 2) 3 z r → T s) :
    ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (fieldAnn z r : Set (Space p.d))] F ∧
      (∀ᵐ h ∂i11Law p, ¬ S14.MixedSuccess (S14.LSCMetric.toFin (D h)).toExtMetric
        (S14.LSCMetric.toFin (E h)).toExtMetric ε A 3 z r → h ∈ F) ∧
      (∀ᵐ h ∂i11Law p, h ∈ F → ¬ S14.MixedSuccess (S14.LSCMetric.toFin (D h)).toExtMetric
        (S14.LSCMetric.toFin (E h)).toExtMetric (ε / 2) (A / 2) 3 z r) := by
  obtain ⟨G, hGm, hGae⟩ := HigherDimLQGMetric.exists_measurable_recentered_restrict
    (i11_two_le_dim p) (i11_isNormalizedLGF_id p).1 (workOpen z r) (fieldAnn z r)
    (workOpen_le_fieldAnn z hr) (coordEquiv p.d z) hr (sphere_subset_fieldAnn z hr)
  obtain ⟨ΦD, hΦD, hidD⟩ := ae_arrIdent p hgeo hD hDpre z r G hGae
  obtain ⟨ΦE, hΦE, hidE⟩ := ae_arrIdent p hgeo hE hEpre z r G hGae
  have hκ : Measurable[restrictionSigma (id : Distribution p.d → Distribution p.d)
      (fieldAnn z r : Set (Space p.d))] (fun h => (ΦD (G h), ΦE (G h))) :=
    (hΦD.comp hGm).prodMk (hΦE.comp hGm)
  have hκamb : Measurable (fun h => (ΦD (G h), ΦE (G h))) :=
    hκ.mono (restrictionSigma_le_ambient measurable_id _) le_rfl
  obtain ⟨B, hBm, hBae, -⟩ := S14.allArm_success_local_version (i11Law p) _ hκamb hT
  have hid := (i11_isNormalizedLGF_id p).1.isLGFPlusCont
  refine ⟨(fun h => (ΦD (G h), ΦE (G h))) ⁻¹' B, hκ hBm, ?_, ?_⟩
  · filter_upwards [hBae, hidD, hidE, hgeo D hD, hgeo E hE, hEpre.length (i11Law p) id hid]
      with h hB hd he hgd hge hlE hns
    have hmem : ¬ T (ΦD (G h), ΦE (G h)) := fun ht =>
      hns (hI _ _ _ (ΦD (G h), ΦE (G h)) (continuous_val_toFin (D h) hgd.1)
        (continuous_val_toFin (E h) hge.1) (isLength_toFin (E h) hlE)
        (pinFactor_ne_zero p z r h) (pinFactor_ne_top p z r h) hd he ht)
    have e : (¬ T (ΦD (G h), ΦE (G h))) = ((ΦD (G h), ΦE (G h)) ∈ B) := hB
    rw [e] at hmem
    exact hmem
  · filter_upwards [hBae, hidD, hidE, hgeo D hD, hgeo E hE, hEpre.length (i11Law p) id hid]
      with h hB hd he hgd hge hlE hF hms
    have e : (¬ T (ΦD (G h), ΦE (G h))) = ((ΦD (G h), ΦE (G h)) ∈ B) := hB
    have hF' : (ΦD (G h), ΦE (G h)) ∈ B := hF
    rw [← e] at hF'
    exact hF' (hS _ _ _ (ΦD (G h), ΦE (G h)) (continuous_val_toFin (D h) hgd.1)
      (continuous_val_toFin (E h) hge.1) (isLength_toFin (E h) hlE)
      (pinFactor_ne_zero p z r h) (pinFactor_ne_top p z r h) hd he hms)

/-! ### All coefficients -/

theorem ofReal_eq_zero_of_nonpos' {x : ℝ} (hx : x ≤ 0) : ENNReal.ofReal x = 0 :=
  ENNReal.ofReal_of_nonpos hx

/-- **E-24's sandwich for one annulus, every `(ε, A)`.** -/
theorem mixedLocalTest_r (p : Parameters) (hgeo : IndepCanonicalGeometry p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (ε A : ℝ) (z : Fin p.d → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (fieldAnn z r : Set (Space p.d))] F ∧
      (∀ᵐ h ∂i11Law p, ¬ S14.MixedSuccess (S14.LSCMetric.toFin (D h)).toExtMetric
        (S14.LSCMetric.toFin (E h)).toExtMetric ε A 3 z r → h ∈ F) ∧
      (∀ᵐ h ∂i11Law p, h ∈ F → ¬ S14.MixedSuccess (S14.LSCMetric.toFin (D h)).toExtMetric
        (S14.LSCMetric.toFin (E h)).toExtMetric (ε / 2) (A / 2) 3 z r) := by
  rcases lt_or_ge 0 A with hA | hA
  · exact mixedLocalTest_pos_r p hgeo hD hDpre hE hEpre ε A hA z hr
  have hA2 : A / 2 ≤ 0 := by linarith
  have hK := fun S hS hSV => exists_workingExhaustion z hr S hS hSV
  rcases lt_or_ge 0 ε with hε | hε
  · refine mixedLocal_of_test p hgeo hD hDpre hE hEpre ε A z hr (MixedTest2 z r ε)
      (uMeasurableSet_mixedTest2_failure z r ε) ?_ ?_
    · intro D' E' κ s hvD hvE _ h0 ht hd he hT
      have h' := (intrinsicSuccess2_const_mul_iff (μ := κ⁻¹) (ENNReal.inv_ne_zero.mpr ht)
        (ENNReal.inv_ne_top.mpr h0)).mpr hT
      have hms := mixedSuccess_of_intrinsic2 D' E' hvD hvE hr (fun _ => workingAnnulus z r)
        (fun _ => subset_rfl) _ _ _ (arrIdent_le_band hr h0 ht hd) (arrIdent_le_band hr h0 ht he)
        (arrIdent_le_eK hr h0 ht he) (by norm_num) h'
      exact e24_mixedSuccess_mono hms le_rfl
        (by rw [ENNReal.ofReal_zero, ofReal_eq_zero_of_nonpos' hA])
    · intro D' E' κ s _ hvE hEL h0 ht hd he hms
      have h' := intrinsic2_of_mixedSuccess D' E' hvE hEL hr (workingExhaustion z r) hK
        (fun x y => κ⁻¹ * decA s.1 x y) (fun x y => κ⁻¹ * decA s.2 x y)
        (fun j n x y => κ⁻¹ * mixK z r s.2 j n x y) (arrIdent_ge_band hr h0 ht hd)
        (arrIdent_ge_band hr h0 ht he) (arrIdent_ge_eK hr h0 ht he) hε (by linarith) hA2
        le_rfl hms
      exact (intrinsicSuccess2_const_mul_iff (μ := κ⁻¹) (ENNReal.inv_ne_zero.mpr ht)
        (ENNReal.inv_ne_top.mpr h0)).mp h'
  · have hε2 : ε / 2 ≤ 0 := by linarith
    refine mixedLocal_of_test p hgeo hD hDpre hE hEpre ε A z hr (MixedMeet z r)
      (uMeasurableSet_mixedMeet_failure z r) ?_ ?_
    · intro D' E' κ s hvD hvE _ h0 ht hd he hT
      have h' := (intrinsicMeet_const_mul_iff (μ := κ⁻¹) (ENNReal.inv_ne_zero.mpr ht)
        (ENNReal.inv_ne_top.mpr h0)).mpr hT
      exact mixedSuccess_of_intrinsicMeet D' E' hvD hvE hr (fun _ => workingAnnulus z r)
        _ _ _ (arrIdent_le_band hr h0 ht hd) (arrIdent_le_band hr h0 ht he)
        (arrIdent_le_eK hr h0 ht he) (by norm_num) h'
    · intro D' E' κ s _ hvE hEL h0 ht hd he hms
      have h' := intrinsicMeet_of_mixedSuccess D' E' hvE hEL hr (workingExhaustion z r) hK
        (fun x y => κ⁻¹ * decA s.1 x y) (fun x y => κ⁻¹ * decA s.2 x y)
        (fun j n x y => κ⁻¹ * mixK z r s.2 j n x y) (arrIdent_ge_band hr h0 ht hd)
        (arrIdent_ge_band hr h0 ht he) (arrIdent_ge_eK hr h0 ht he) hε2 hA2 le_rfl hms
      exact (intrinsicMeet_const_mul_iff (μ := κ⁻¹) (ENNReal.inv_ne_zero.mpr ht)
        (ENNReal.inv_ne_top.mpr h0)).mp h'

/-- **E-24's sandwich-form locality input for one ordered pair**, `a = 1/4`, `b = 3√d + 2`. -/
theorem e24_mixedSuccessLocalTest_of_geometry (p : Parameters) (hgeo : IndepCanonicalGeometry p)
    {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E)
    (hEpre : PreStrong p E) : E24MixedSuccessLocalTestInput p D E (1 / 4) (mlB p.d) :=
  fun ε A z m => mixedLocalTest_r p hgeo hD hDpre hE hEpre ε A z (r := (2⁻¹ : ℝ) ^ m)
    (by positivity)

/-- **Field 5 of `Theorem12OpenInputs5`** (`pairMixedLocality`), in exactly its form, from the
canonical geometry. -/
theorem asm5_pairMixedLocality_of_geometry (p : Parameters) (hgeo : IndepCanonicalGeometry p) :
    S01.ASM5PairMixedLocalityInput p := by
  intro D E hD hDpre hE hEpre
  exact ⟨1 / 4, mlB p.d, by norm_num, mlB_gt p.d,
    e24_mixedSuccessLocalTest_of_geometry p hgeo hD hDpre hE hEpre,
    e24_mixedSuccessLocalTest_of_geometry p hgeo hE hEpre hD hDpre⟩

/-- **Field 5 of `Theorem12OpenInputs5` from `XferS11Inputs`** (which the assembly
`sv01_21_theorem_1_2_open5` builds from the fields `convBernstein` and `prop112`). -/
theorem asm5_pairMixedLocality_of_xfer (p : Parameters) (H : XferS11Inputs p) :
    S01.ASM5PairMixedLocalityInput p :=
  asm5_pairMixedLocality_of_geometry p (indepCanonicalGeometry_of_xfer H)

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.mixedLocal_of_test
#print axioms PositiveQMetric.Bridges.mixedLocalTest_r
#print axioms PositiveQMetric.Bridges.e24_mixedSuccessLocalTest_of_geometry
#print axioms PositiveQMetric.Bridges.asm5_pairMixedLocality_of_geometry
#print axioms PositiveQMetric.Bridges.asm5_pairMixedLocality_of_xfer
