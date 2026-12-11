import PositiveQMetric.Bridges.IndepMixedScale
import PositiveQMetric.Prelim.E24I11Density

/-!
# INDEP-1: the mixed-success test of a pair of rational arrays

A pair of rational arrays `s = (aD, aE)` (the codes of the two metrics' internal distances on the
working annulus `{r/2 < ‖x-z‖ < 3r}`) defines the intrinsic test `MixedTest z r ε A s`: S14's
mixed success, coded as in `IndepIntrinsic`, with arm data `envArr aD`, `envArr aE` and connector
data `envArr aE` penalized off the compact exhaustion `workingExhaustion z r j`.

* `uMeasurableSet_mixedTest_failure`: the failure set is universally measurable in `s`;
* `mixedSuccess_of_mixedTest` (I'): if both arrays decode to `κ` times the actual internal
  metrics on the working annulus (`ArrIdent`, any `κ ∈ (0,∞)`), the test at `(ε, A)` gives
  literal mixed success at `(ε, A)`;
* `mixedTest_of_mixedSuccess` (S'): under the same identification, literal mixed success at
  `(ε/2, A/2)` gives the test at `(ε, A)`, when `0 < A`.

The constant `κ` is not seen by the test (`intrinsicSuccess_const_mul_iff`); it is the factor
`e^{-ξ c}` of the field modulo constants.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.Bridges

open S14

variable {d : ℕ}

theorem isClosed_workingExhaustion (z : Fin d → ℝ) (r : ℝ) (j : ℕ) :
    IsClosed (workingExhaustion z r j) := by
  unfold workingExhaustion
  exact (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
    (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)

/-- The connector data of an array: Lipschitz regularizations, penalized off the exhaustion. -/
def mixK (z : Fin d → ℝ) (r : ℝ) (a : RatArr d) :
    ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞ :=
  decK (fun _ => a) (workingExhaustion z r)

/-- **The mixed-success test of a pair of arrays**, at coefficients `(max ε 0, A)`, seed range
`3`. -/
def MixedTest (z : Fin d → ℝ) (r : ℝ) (ε A : ℝ) (s : RatArr d × RatArr d) : Prop :=
  IntrinsicSuccess (decA s.1) (decA s.2) (mixK z r s.2) (max ε 0) A 3 z r

/-- The failure set of the test is universally measurable in the pair of arrays. -/
theorem uMeasurableSet_mixedTest_failure (z : Fin d → ℝ) (r ε A : ℝ) :
    LQGMetric.UMeasurableSet {s : RatArr d × RatArr d | ¬ MixedTest z r ε A s} := by
  have hdec : ∀ (Φ : RatArr d × RatArr d → RatArr d), Measurable Φ →
      Measurable (fun p : (RatArr d × RatArr d) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        decA (Φ p.1) p.2.1 p.2.2) := by
    intro Φ hΦ
    have hm : Measurable (fun p : (RatArr d × RatArr d) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        (Φ p.1, p.2)) := (hΦ.comp measurable_fst).prodMk measurable_snd
    have h := (measurable_envArr (d := d)).comp hm
    exact h
  have hKt : ∀ (s : RatArr d × RatArr d) j n, Continuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) =>
      mixK z r s.2 j n xy.1 xy.2) := fun s j n =>
    (continuous_lipArr _ n).add (continuous_penK _ n)
  have hKm : ∀ j n, Measurable (fun p : (RatArr d × RatArr d) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      mixK z r p.1.2 j n p.2.1 p.2.2) := by
    intro j n
    have h1 : Measurable (fun p : (RatArr d × RatArr d) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        lipArr p.1.2 n p.2.1 p.2.2) :=
      (measurable_lipArr n).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable (fun p : (RatArr d × RatArr d) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        penK (workingExhaustion z r j) n p.2.1 p.2.2) :=
      (continuous_penK _ n).measurable.comp measurable_snd
    exact h1.add h2
  have hKmono : ∀ (s : RatArr d × RatArr d) j x y, Monotone (fun n => mixK z r s.2 j n x y) :=
    fun s j x y => (monotone_lipArr _ x y).add (monotone_penK _ x y)
  have key := uMeasurableSet_intrinsicFailure (S := RatArr d × RatArr d)
    (fun s => decA s.1) (fun s => decA s.2)
    (fun s => mixK z r s.2) (fun s => lowerSemicontinuous_envArr _) (hdec Prod.fst measurable_fst)
    (fun s => lowerSemicontinuous_envArr _) (hdec Prod.snd measurable_snd) hKt hKm hKmono
    (max ε 0) A 3 z r
  unfold MixedTest
  exact key

/-- An array decodes to `κ` times the actual internal metric of `M` on the working annulus. -/
def ArrIdent (M : ExtMetric (Fin d → ℝ)) (z : Fin d → ℝ) (r : ℝ) (κ : ℝ≥0∞) (a : RatArr d) :
    Prop :=
  ∀ x ∈ workingAnnulus z r, ∀ y ∈ workingAnnulus z r,
    envArr a x y = κ * internalEDist (M.pt '' workingAnnulus z r) (M.pt x) (M.pt y)

theorem ofReal_max_zero_le (ε : ℝ) : ENNReal.ofReal (max ε 0) ≤ ENNReal.ofReal ε := by
  rcases le_total 0 ε with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, ENNReal.ofReal_zero]
    exact bot_le

/-- The rescaled connector limit on the exhaustion. -/
theorem eKlim_mixK_inv {E : ExtMetric (Fin d → ℝ)} {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    {κ : ℝ≥0∞} (h0 : κ ≠ 0) (ht : κ ≠ ⊤) {a : RatArr d} (hE : ArrIdent E z r κ a) (j : ℕ)
    {x y : Fin d → ℝ} (hx : x ∈ workingExhaustion z r j) (hy : y ∈ workingExhaustion z r j) :
    eKlim (fun j n x y => κ⁻¹ * mixK z r a j n x y) j x y =
      internalEDist (E.pt '' workingAnnulus z r) (E.pt x) (E.pt y) := by
  rw [eKlim_const_mul]
  unfold mixK
  rw [eKlim_decK, iSup_penK_of_mem hx hy, add_zero,
    hE x (workingExhaustion_subset z hr j hx) y (workingExhaustion_subset z hr j hy),
    ENNReal.inv_mul_cancel_left h0 ht]

/-- **(I') for the array test.** -/
theorem mixedSuccess_of_mixedTest (D E : ExtMetric (Fin d → ℝ)) (hvalD : Continuous D.val)
    (hvalE : Continuous E.val) {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r) {κ : ℝ≥0∞} (h0 : κ ≠ 0)
    (ht : κ ≠ ⊤) {s : RatArr d × RatArr d} (hD : ArrIdent D z r κ s.1)
    (hE : ArrIdent E z r κ s.2) {ε A : ℝ} (h : MixedTest z r ε A s) :
    MixedSuccess D E ε A 3 z r := by
  have h' := (intrinsicSuccess_const_mul_iff (μ := κ⁻¹) (ENNReal.inv_ne_zero.mpr ht)
    (ENNReal.inv_ne_top.mpr h0)).mpr h
  have hband := testBand_subset_workingAnnulus z hr
  have hms := mixedSuccess_of_intrinsic' D E hvalD hvalE hr (fun _ => workingAnnulus z r)
    (fun _ => subset_rfl) _ _ _ (fun x hx y hy => ?_) (fun x hx y hy => ?_) (fun j x y => ?_) h'
  · exact e24_mixedSuccess_mono hms (ofReal_max_zero_le ε) le_rfl
  · change κ⁻¹ * envArr s.1 x y ≤ _
    rw [hD x (hband hx) y (hband hy), ENNReal.inv_mul_cancel_left h0 ht]
    exact internalEDist_anti (image_mono hband) _ _
  · change κ⁻¹ * envArr s.2 x y ≤ _
    rw [hE x (hband hx) y (hband hy), ENNReal.inv_mul_cancel_left h0 ht]
    exact internalEDist_anti (image_mono hband) _ _
  · by_cases hxy : x ∈ workingExhaustion z r j ∧ y ∈ workingExhaustion z r j
    · rw [eKlim_mixK_inv hr h0 ht hE j hxy.1 hxy.2]
    · rw [eKlim_const_mul]
      unfold mixK
      rw [eKlim_decK, iSup_penK_of_not_mem (isClosed_workingExhaustion z r j) hxy, add_top,
        ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ht)]
      exact le_top

/-- **(S') for the array test**, with the halved constants of E-24's sandwich. -/
theorem mixedTest_of_mixedSuccess (D E : ExtMetric (Fin d → ℝ)) (hvalE : Continuous E.val)
    (hEL : E.IsLength) {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r) {κ : ℝ≥0∞} (h0 : κ ≠ 0)
    (ht : κ ≠ ⊤) {s : RatArr d × RatArr d} (hD : ArrIdent D z r κ s.1)
    (hE : ArrIdent E z r κ s.2) {ε A : ℝ} (hA : 0 < A)
    (h : MixedSuccess D E (ε / 2) (A / 2) 3 z r) : MixedTest z r ε A s := by
  have hband := testBand_subset_workingAnnulus z hr
  have h1 : MixedSuccess D E (max (ε / 2) 0) (A / 2) 3 z r :=
    e24_mixedSuccess_mono h (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl
  have hεle : max (ε / 2) 0 ≤ max ε 0 := by
    refine max_le ?_ (le_max_right _ _)
    rcases le_total 0 ε with hε | hε
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  have h2 := intrinsic_of_mixedSuccess' D E hvalE hEL hr (workingExhaustion z r)
    (fun S hS hSV => exists_workingExhaustion z hr S hS hSV)
    (fun x y => κ⁻¹ * decA s.1 x y) (fun x y => κ⁻¹ * decA s.2 x y)
    (fun j n x y => κ⁻¹ * mixK z r s.2 j n x y) (fun x hx y hy => ?_) (fun x hx y hy => ?_)
    (fun j x hx y hy => ?_) (ε := max ε 0) (ε' := max (ε / 2) 0) (A := A) (A' := A / 2)
    (C := 3) hεle (by linarith) (by linarith) le_rfl h1
  · exact (intrinsicSuccess_const_mul_iff (μ := κ⁻¹) (ENNReal.inv_ne_zero.mpr ht)
      (ENNReal.inv_ne_top.mpr h0)).mp h2
  · change _ ≤ κ⁻¹ * envArr s.1 x y
    rw [hD x (hband hx) y (hband hy), ENNReal.inv_mul_cancel_left h0 ht]
    exact edist_le_internalEDist _ (D.pt x) (D.pt y)
  · change _ ≤ κ⁻¹ * envArr s.2 x y
    rw [hE x (hband hx) y (hband hy), ENNReal.inv_mul_cancel_left h0 ht]
    exact edist_le_internalEDist _ (E.pt x) (E.pt y)
  · rw [eKlim_mixK_inv hr h0 ht hE j hx hy]
    exact internalEDist_anti (image_mono (workingExhaustion_subset z hr j)) _ _

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.uMeasurableSet_mixedTest_failure
#print axioms PositiveQMetric.Bridges.mixedSuccess_of_mixedTest
#print axioms PositiveQMetric.Bridges.mixedTest_of_mixedSuccess
