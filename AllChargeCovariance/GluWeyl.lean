import AllChargeCovariance.GluEq
import AllChargeCovariance.GluScale

/-!
# From Gaussian fields to fields with a continuous correction (every dimension)

* `WeylBound ψ D`: what is used of the Weyl law: if `f ≤ m` on `S`, then `D_{g+f}(·,·;S) ≤ e^{ψm} D_g(·,·;S)`, almost surely for all `f`, `S`, `m` at once.
* `Spans 𝒢`: every admissible field is a field of the class `𝒢` plus a continuous function, on the same space.
* `localBound_adm`: under these two, the local hypothesis for the class `𝒢` gives it for all admissible fields. The oscillation of the correction is made small on small pieces of paths.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set
open PositiveQMetric
open scoped Distributions ENNReal

namespace AllChargeCovariance.Glu

attribute [local instance] cylinder

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]

/-- The distribution of a continuous function on the whole space. -/
abbrev dist (f : C(E, ℝ)) : 𝓓'((⊤ : Opens E), ℝ) := Distribution.ofFun ⊤ f volume ⊤

/-- One-sided Weyl law for internal distances. -/
def WeylBound (ψ : ℝ) (D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → 𝓓'((⊤ : Opens E), ℝ)), IsAdmissible g P →
    ∀ᵐ ω ∂P, ∀ (f : C(E, ℝ)) (S : Set E) (m : ℝ), (∀ z ∈ S, f z ≤ m) → ∀ x y,
      intDist (D (g ω + dist f)).toExtMetric S x y ≤ ENNReal.ofReal (Real.exp (ψ * m)) * intDist (D (g ω)).toExtMetric S x y

/-- Every admissible field is a field of the class plus a continuous function. -/
def Spans (𝒢 : FieldClass E) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → 𝓓'((⊤ : Opens E), ℝ)), IsAdmissible g P →
    ∃ (g₀ : Ω → 𝓓'((⊤ : Opens E), ℝ)) (f : Ω → C(E, ℝ)), 𝒢 Ω g₀ P ∧ Measurable f ∧ ∀ ω, g ω = g₀ ω + dist (f ω)

variable [IsLocallyFiniteMeasure (volume : Measure E)]

theorem loc_int (W : Opens E) {u : E → ℝ} (hu : ContinuousOn u W) : LocallyIntegrableOn u W volume := by
  have := FiniteDimensional.proper ℝ E
  exact hu.locallyIntegrableOn W.isOpen.measurableSet

theorem restr_dist (W : Opens E) (u : C(E, ℝ)) : restr W (dist u) = Distribution.ofFun W u volume ⊤ := by
  ext ψ
  change dist u (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := W) (Ω₂ := ⊤) ψ) = _
  rw [Distribution.ofFun_apply (loc_int ⊤ u.continuous.continuousOn), Distribution.ofFun_apply (loc_int W u.continuous.continuousOn), ST.coe_mono le_top]

theorem dist_neg (u : C(E, ℝ)) : dist (-u) = -dist u := by
  ext ψ
  change dist (-u) ψ = -(dist u ψ)
  rw [Distribution.ofFun_apply (loc_int ⊤ (-u).continuous.continuousOn), Distribution.ofFun_apply (loc_int ⊤ u.continuous.continuousOn), ← integral_neg]
  simp

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)] in
/-- The deterministic step: comparison on `B` for `(D₀, D₁)`, and the two Weyl bounds with a function of small oscillation on small sets. -/
theorem comparison {D D₀ : ExtMetric E} {D' D₁ : ExtMetric E} (hD : Continuous D.val) {B : Set E} {V V₁ : Set E} (hV : V₁ ⊆ V) (e : E → E) (he : MapsTo e B V₁)
    {ψ c δ : ℝ} (hψ : 0 < ψ) (hc : 0 < c) (hδ : 0 < δ) (f f' : C(E, ℝ)) (hf : ∀ z ∈ B, f' (e z) = f z)
    (h : ∀ y ∈ B, ∀ z ∈ B, intDist D₁ V₁ (e y) (e z) ≤ ENNReal.ofReal c * intDist D₀ B y z)
    (hW : ∀ (S : Set E) (m : ℝ), (∀ z ∈ S, -f z ≤ m) → ∀ x y, intDist D₀ S x y ≤ ENNReal.ofReal (Real.exp (ψ * m)) * intDist D S x y)
    (hW' : ∀ (S : Set E) (m : ℝ), (∀ z ∈ S, f' z ≤ m) → ∀ x y, intDist D' S x y ≤ ENNReal.ofReal (Real.exp (ψ * m)) * intDist D₁ S x y) (y z : E) :
    intDist D' V (e y) (e z) ≤ ENNReal.ofReal (Real.exp δ * c) * intDist D B y z := by
  have hC : 0 < Real.exp δ * c := mul_pos (Real.exp_pos _) hc
  have hC0 : ENNReal.ofReal (Real.exp δ * c) ≠ 0 := (ENNReal.ofReal_pos.2 hC).ne'
  rw [← ENNReal.inv_mul_le_iff hC0 ENNReal.ofReal_ne_top]
  have hε : 0 < δ / (2 * ψ) := by positivity
  refine Plane.le_intDist_of_cover (T := fun p : E => f ⁻¹' Metric.ball (f p) (δ / (2 * ψ))) (E := fun y z => (ENNReal.ofReal (Real.exp δ * c))⁻¹ * intDist D' V (e y) (e z))
    (Plane.curvesCont_of_continuous hD B) (fun p => Metric.isOpen_ball.preimage f.continuous) (fun p _ => mem_iUnion.2 ⟨p, Metric.mem_ball_self hε⟩)
    (tri_mul (F := fun y z => intDist D' V (e y) (e z)) (fun x y z => Plane.intDist_tri D' V (e x) (e y) (e z)) _) (fun p y _ z _ => ?_) y z
  rw [ENNReal.inv_mul_le_iff hC0 ENNReal.ofReal_ne_top]
  set S : Set E := B ∩ f ⁻¹' Metric.ball (f p) (δ / (2 * ψ)) with hS
  have hSB : S ⊆ B := inter_subset_left
  have hosc : ∀ w ∈ S, |f w - f p| < δ / (2 * ψ) := fun w hw => by have := hw.2; rwa [mem_preimage, Metric.mem_ball, Real.dist_eq] at this
  have h1 : intDist D' V (e y) (e z) ≤ intDist D' (e '' S) (e y) (e z) :=
    Plane.intDist_anti D' ((image_mono hSB).trans (he.image_subset.trans hV)) _ _
  have h2 := hW' (e '' S) (f p + δ / (2 * ψ)) (by
    rintro _ ⟨w, hw, rfl⟩
    rw [hf w (hSB hw)]; linarith [(abs_lt.1 (hosc w hw)).2]) (e y) (e z)
  have h3 : intDist D₁ (e '' S) (e y) (e z) ≤ ENNReal.ofReal c * intDist D₀ S y z :=
    intDist_le_mul hSB e (mapsTo_image e S) hc (fun a ha b hb => (Plane.le_intDist_self D₁ V₁ _ _).trans (h a ha b hb)) y z
  have h4 := hW S (-f p + δ / (2 * ψ)) (fun w hw => by linarith [(abs_lt.1 (hosc w hw)).1]) y z
  refine h1.trans (h2.trans ?_)
  refine (mul_le_mul_right (h3.trans (mul_le_mul_right h4 _)) _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [mul_right_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- **The local hypothesis for Gaussian fields gives it for all admissible fields.** -/
theorem localBound_adm [(volume : Measure E).IsAddHaarMeasure] {D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E} (hD : Plane.NiceRule D) {ψ : ℝ} (hψ : 0 < ψ) (hW : WeylBound ψ D) {q : ℝ}
    {𝒢 : FieldClass E} (hG : Spans 𝒢) (HL : LocalBound D q 𝒢) : LocalBound D q admClass := by
  intro U V φ x hx c hc
  have hlog : 0 < Real.log c := Real.log_pos hc
  -- a ball around `φ x`, a cutoff, and the part `N` of `U` over the half ball
  obtain ⟨r, hr, hrV⟩ := ST.exists_ball (φ.mapsTo hx : φ.toFun x ∈ V)
  let b : ContDiffBump (φ.toFun x) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let χ : C(E, ℝ) := ⟨b, b.continuous⟩
  have hχ : tsupport χ ⊆ (V : Set E) := b.tsupport_eq.trans_subset hrV
  let O : Opens E := ⟨Metric.ball (φ.toFun x) (r / 2), Metric.isOpen_ball⟩
  let N : Opens E := img φ.symm O
  have hN : N ≤ U := img_le φ.symm O
  have hxN : x ∈ N := ⟨hx, Metric.mem_ball_self (half_pos hr)⟩
  have hNO : ∀ y ∈ img φ N, χ y = 1 := fun y hy => b.one_of_mem_closedBall (Metric.ball_subset_closedBall (by
    have h1 : φ.toFun (φ.invFun y) ∈ O := hy.2.2
    rwa [φ.right_inv y hy.1] at h1))
  have hc' : 1 < Real.exp (Real.log c / 2) := Real.one_lt_exp_iff.2 (half_pos hlog)
  obtain ⟨B, hxB, hBN, hL⟩ := HL (res φ N hN) x hxN _ hc'
  refine ⟨B, hxB, hBN.trans hN, fun {Ω} _ P _ g g' hg hg' he => ?_⟩
  obtain ⟨g₀, f, hg₀, hf, hgf⟩ := hG P g hg
  -- the correction in the coordinates of `V`
  have := FiniteDimensional.proper ℝ E
  have : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  let k : Ω → C(V, ℝ) := fun ω => ⟨fun v => f ω (φ.invFun v), (f ω).continuous.comp (φ.smooth_inv.continuousOn.domRestrict)⟩
  have hk : Measurable k := ContinuousMap.measurable_iff_eval.2 fun v => (ContinuousMap.measurable_eval (φ.invFun v)).comp hf
  let f' : Ω → C(E, ℝ) := fun ω => ST.cutFun χ hχ (k ω)
  have hf'm : Measurable f' := ST.measurable_cutFun χ hχ hk
  have hf' : ∀ ω, ∀ y ∈ img φ N, f' ω y = f ω (φ.invFun y) := fun ω y hy => by
    change χ y * Function.extend Subtype.val (k ω) 0 y = _
    rw [hNO y hy, one_mul]
    exact Subtype.val_injective.extend_apply (k ω) 0 (⟨y, hy.1⟩ : V)
  have hnm : Measurable fun ω => -f' ω := ContinuousMap.measurable_iff_eval.2 fun v => ((ContinuousMap.measurable_eval v).comp hf'm).neg
  have hg₁ : IsAdmissible (fun ω => g' ω + dist (-f' ω)) P := ST.IsAdmissible.add_cont hg' hnm
  have hid : ∀ᵐ ω ∂P, restr (img φ N) (g' ω + dist (-f' ω)) = confPush q (res φ N hN) (restr N (g₀ ω)) := by
    filter_upwards [he] with ω h1
    have e1 : restr (img φ N) (g' ω) = confPush q (res φ N hN) (restr N (g₀ ω)) + Distribution.ofFun (img φ N) (fun y => f ω (φ.invFun y)) volume ⊤ := by
      have h2 := confPush_add q (res φ N hN) (restr N (g₀ ω)) (f ω).continuous.continuousOn
      have h3 : restr N (g ω) = restr N (g₀ ω) + Distribution.ofFun N (f ω) volume ⊤ := by rw [hgf ω, ← restr_dist]; rfl
      rw [← ST.restr_restr (img_le φ N) le_top, h1, restr_confPush q φ hN, ST.restr_restr hN le_top, h3, h2]
      rfl
    have e2 : restr (img φ N) (dist (f' ω)) = Distribution.ofFun (img φ N) (fun y => f ω (φ.invFun y)) volume ⊤ := by
      rw [restr_dist]
      exact Distribution.ofFun_congr_ae ((ae_restrict_iff' (img φ N).isOpen.measurableSet).2 (Filter.Eventually.of_forall fun y hy => hf' ω y hy))
    have e3 : restr (img φ N) (g' ω + dist (-f' ω)) = restr (img φ N) (g' ω) - restr (img φ N) (dist (f' ω)) := by
      rw [dist_neg, ← sub_eq_add_neg]; rfl
    rw [e3, e1, e2, add_sub_cancel_right]
  filter_upwards [hL P g₀ _ hg₀ hg₁ hid, hD.cont P g hg, hW P g hg, hW P _ hg₁] with ω h1 h2 h3 h4 y _ z _
  have h5 := comparison (D := (D (g ω)).toExtMetric) (D₀ := (D (g₀ ω)).toExtMetric) (D' := (D (g' ω)).toExtMetric) (D₁ := (D (g' ω + dist (-f' ω))).toExtMetric) h2
    (B := B) (V := V) (V₁ := img φ N) (img_le φ N) φ.toFun (fun w hw => mem_img φ hN (hBN hw)) hψ (one_pos.trans hc') (half_pos hlog) (f ω) (f' ω)
    (fun w hw => by rw [hf' ω _ (mem_img φ hN (hBN hw)), φ.left_inv w (hN (hBN hw))]) h1
    (fun S m hm => by
      have h6 := h3 (-f ω) S m hm
      rw [hgf ω, dist_neg, add_neg_cancel_right] at h6
      rw [hgf ω]; exact h6)
    (fun S m hm => by
      have h6 := h4 (f' ω) S m hm
      rw [dist_neg, neg_add_cancel_right] at h6
      rw [dist_neg]; exact h6) y z
  rwa [← Real.exp_add, add_halves, Real.exp_log (one_pos.trans hc)] at h5

end AllChargeCovariance.Glu
