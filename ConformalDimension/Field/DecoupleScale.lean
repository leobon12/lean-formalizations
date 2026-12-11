import ConformalDimension.Field.DecoupleMain

/-!
# Scale invariance of the fine field and of the band fields (blueprint B Lemma B5.1(c), (d), packet PB6)

* **B5.1(c)** (`map_pairings_distDilate_fineField`): for a set `V ⊆ {‖x‖ ≥ 2 r₀}` and every `t`, the pairings of
  `G^f_t(e^t ·) = distDilate t (fineField P W (r₀ e^t))` with the tests supported in `V` have the same joint law as the
  pairings of `G^f_0 = fineField P' W' r₀` (on any other white noise `W'`); hence
  `E F(G^f_t(e^t ·)) = E F(G^f_0)` for every functional `F` measurable for the pairings with tests supported in `V`
  (`lintegral_distDilate_fineField`). (With `V = A⁺`: "the law of `G^f_t(e^t ·)|_{A⁺}` does not depend on `t`".)
* **B5.1(d), scale invariance of the bands** (`inner_bandResVec_dilate`, `map_bandField_dilate`): the band field of
  the dilated band `e^s S`, read at `e^s x`, has the law of the band field of `S` at `x`.

Proof: change of variables `(r, y) ↦ (e^s r, e^s y)` in the white-noise representatives (`wnsFn_dilTest`, the scaling
of `wnsConv`), Gram equality, and law transfer for white-noise families (`map_eq_of_ae_eq`, `wnMap_eq_of_inner_eq`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise scaleKernel)
open HigherDimLQGMetric (DistRd TestRd kappa0 ofCont)
open ConformalDimension.Radial (distDilate)

namespace ConformalDimension.Field

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## Scaling of the fine vectors -/

/-- `∫ K_r(z − y) φ(e^{-s} z) dz = e^{s(d−1)/2} ∫ K_{e^{-s} r}(u − e^{-s} y) φ(u) du` (`r > 0`). -/
theorem wnsConv_dilTest (s : ℝ) {r : ℝ} (hr : 0 < r) (φ : TestRd d) (y : Rd d) :
    HigherDimLQGMetric.wnsConv r y (dilTest s φ) = Real.exp (s * ((d : ℝ) - 1) / 2) *
      HigherDimLQGMetric.wnsConv (Real.exp (-s) * r) (Real.exp (-s) • y) φ := by
  rw [HigherDimLQGMetric.wnsConv, integral_eq_exp_mul_integral_comp s, HigherDimLQGMetric.wnsConv,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have e1 : Real.exp s • u - y = Real.exp s • (u - Real.exp (-s) • y) := by
    rw [smul_sub, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have e2 : dilTest s φ (Real.exp s • u) = φ u := by
    rw [dilTest_apply, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have e5 : Real.exp (d * s) * Real.exp (-(s * ((d : ℝ) + 1) / 2)) = Real.exp (s * ((d : ℝ) - 1) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  show Real.exp (d * s) * (scaleKernel (kappa0 d) r (Real.exp s • u - y) * dilTest s φ (Real.exp s • u)) =
    Real.exp (s * ((d : ℝ) - 1) / 2) * (scaleKernel (kappa0 d) (Real.exp (-s) * r) (u - Real.exp (-s) • y) * φ u)
  rw [e1, e2, scaleKernel_exp_smul s hr, ← e5]
  ring

/-- **Scaling of the fine representative**:
`wnsFn (0, e^s b) (φ(e^{-s}·)) (p) = e^{s(d−1)/2} wnsFn (0, b) φ (e^{-s} p)`. -/
theorem wnsFn_dilTest (s b : ℝ) (φ : TestRd d) (p : ℝ × Rd d) :
    HigherDimLQGMetric.wnsFn (Ioo 0 (Real.exp s * b)) (dilTest s φ) p =
      Real.exp (s * ((d : ℝ) - 1) / 2) * HigherDimLQGMetric.wnsFn (Ioo 0 b) φ (Real.exp (-s) • p) := by
  obtain ⟨r, y⟩ := p
  simp only [Prod.smul_mk, smul_eq_mul, HigherDimLQGMetric.wnsFn]
  have hiff : r ∈ Ioo 0 (Real.exp s * b) ↔ Real.exp (-s) * r ∈ Ioo 0 b := by
    have he : 0 < Real.exp (-s) := Real.exp_pos _
    have he' : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨mul_pos he h1, ?_⟩
      calc Real.exp (-s) * r < Real.exp (-s) * (Real.exp s * b) := mul_lt_mul_of_pos_left h2 he
        _ = b := by rw [← mul_assoc, he', one_mul]
    · rintro ⟨h1, h2⟩
      refine ⟨pos_of_mul_pos_right h1 he.le, ?_⟩
      calc r = Real.exp s * (Real.exp (-s) * r) := by rw [← mul_assoc, mul_comm (Real.exp s), he', one_mul]
        _ < Real.exp s * b := mul_lt_mul_of_pos_left h2 (Real.exp_pos s)
  by_cases hr : r ∈ Ioo 0 (Real.exp s * b)
  · rw [indicator_of_mem hr, indicator_of_mem (hiff.1 hr)]
    exact wnsConv_dilTest s hr.1 φ y
  · rw [indicator_of_notMem hr, indicator_of_notMem (fun h => hr (hiff.2 h)), mul_zero]

/-- **Dilation covariance of the fine Gram matrix**:
`⟪wnsFine (e^s b) (φ(e^{-s}·)), wnsFine (e^s b) (ψ(e^{-s}·))⟫ = e^{2ds} ⟪wnsFine b φ, wnsFine b ψ⟫`. -/
theorem inner_wnsFine_dilTest [NeZero d] (s : ℝ) {b : ℝ} (hb : 0 < b) (φ ψ : TestRd d) :
    ⟪HigherDimLQGMetric.wnsFine (Real.exp s * b) (dilTest s φ),
        HigherDimLQGMetric.wnsFine (Real.exp s * b) (dilTest s ψ)⟫ =
      Real.exp (2 * d * s) * ⟪HigherDimLQGMetric.wnsFine b φ, HigherDimLQGMetric.wnsFine b ψ⟫ := by
  have hb' : 0 < Real.exp s * b := by positivity
  have h1 : ⟪HigherDimLQGMetric.wnsFine (Real.exp s * b) (dilTest s φ),
      HigherDimLQGMetric.wnsFine (Real.exp s * b) (dilTest s ψ)⟫ =
      ∫ p, HigherDimLQGMetric.wnsFn (Ioo 0 (Real.exp s * b)) (dilTest s φ) p *
        HigherDimLQGMetric.wnsFn (Ioo 0 (Real.exp s * b)) (dilTest s ψ) p := by
    rw [HigherDimLQGMetric.wns_inner_eq_integral]
    exact integral_congr_ae (by
      filter_upwards [HigherDimLQGMetric.coeFn_wnsFine hb' (dilTest s φ),
        HigherDimLQGMetric.coeFn_wnsFine hb' (dilTest s ψ)] with p h1 h2
      rw [h1, h2])
  have h2 : ⟪HigherDimLQGMetric.wnsFine b φ, HigherDimLQGMetric.wnsFine b ψ⟫ =
      ∫ p, HigherDimLQGMetric.wnsFn (Ioo 0 b) φ p * HigherDimLQGMetric.wnsFn (Ioo 0 b) ψ p := by
    rw [HigherDimLQGMetric.wns_inner_eq_integral]
    exact integral_congr_ae (by
      filter_upwards [HigherDimLQGMetric.coeFn_wnsFine hb φ, HigherDimLQGMetric.coeFn_wnsFine hb ψ]
        with p h1 h2
      rw [h1, h2])
  rw [h1, h2]
  simp_rw [wnsFn_dilTest]
  have e : (fun p : ℝ × Rd d => Real.exp (s * ((d : ℝ) - 1) / 2) *
      HigherDimLQGMetric.wnsFn (Ioo 0 b) φ (Real.exp (-s) • p) *
      (Real.exp (s * ((d : ℝ) - 1) / 2) * HigherDimLQGMetric.wnsFn (Ioo 0 b) ψ (Real.exp (-s) • p))) =
      fun p => Real.exp (s * ((d : ℝ) - 1) / 2) * Real.exp (s * ((d : ℝ) - 1) / 2) *
        (fun q => HigherDimLQGMetric.wnsFn (Ioo 0 b) φ q * HigherDimLQGMetric.wnsFn (Ioo 0 b) ψ q)
          (Real.exp (-s) • p) := by
    funext p
    simp only
    ring
  have hcv := Measure.integral_comp_smul ((volume : Measure ℝ).prod (volume : Measure (Rd d)))
    (fun q => HigherDimLQGMetric.wnsFn (Ioo 0 b) φ q * HigherDimLQGMetric.wnsFn (Ioo 0 b) ψ q) (Real.exp (-s))
  rw [show (volume : Measure (ℝ × Rd d)) = (volume : Measure ℝ).prod (volume : Measure (Rd d)) from rfl]
  rw [e, integral_const_mul, hcv, Module.finrank_prod, Module.finrank_self,
    finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [abs_of_pos (by positivity), ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
  congr 1; push_cast; ring

/-! ## Lemma B5.1(c): scale invariance of the fine field -/

/-- The test functions supported in `V`. -/
abbrev TestsIn (V : Set (Rd d)) : Type := {φ : TestRd d // tsupport (φ : Rd d → ℝ) ⊆ V}

theorem dilTest_ne_zero {s : ℝ} {φ : TestRd d} {V : Set (Rd d)} (hφ : tsupport (φ : Rd d → ℝ) ⊆ V) {x : Rd d}
    (hx : dilTest s φ x ≠ 0) : Real.exp (-s) • x ∈ V := by
  rw [dilTest_apply] at hx
  exact hφ (subset_tsupport _ hx)

/-- **Lemma B5.1(c)**: for `V ⊆ {‖x‖ ≥ 2 r₀}` and every scale `t`, the pairings of `G^f_t(e^t ·)` with the tests
supported in `V` have the joint law of the pairings of `G^f_0` (computed on any white noise). -/
theorem map_pairings_distDilate_fineField [NeZero d] (hW : IsWhiteNoise P W) {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {W' : WN d → Ω' → ℝ} (hW' : IsWhiteNoise P' W') {r₀ : ℝ} (hr₀ : 0 < r₀)
    {V : Set (Rd d)} (hV : V ⊆ {x | 2 * r₀ ≤ ‖x‖}) (t : ℝ) :
    P.map (fun ω (ψ : TestsIn V) => distDilate t (fineField P W (r₀ * Real.exp t) ω) ψ.1) =
      P'.map (fun ω (ψ : TestsIn V) => fineField P' W' r₀ ω ψ.1) := by
  have hbt : 0 < r₀ * Real.exp t := by positivity
  set c : ℝ := (Real.exp t ^ d)⁻¹ with hc
  set F : TestsIn V → WN d := fun ψ => c • HigherDimLQGMetric.wnsFine (r₀ * Real.exp t) (dilTest t ψ.1) with hF
  set F' : TestsIn V → WN d := fun ψ => HigherDimLQGMetric.wnsFine r₀ ψ.1 with hF'
  have hsupp : ∀ ψ : TestsIn V, ∀ x, dilTest t ψ.1 x ≠ 0 → 2 * (r₀ * Real.exp t) ≤ ‖x‖ := by
    intro ψ x hx
    have h1 : 2 * r₀ ≤ ‖Real.exp (-t) • x‖ := hV (dilTest_ne_zero ψ.2 hx)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos t, Real.exp_pos (-t)]
  have hX : ∀ ψ : TestsIn V, (fun ω => distDilate t (fineField P W (r₀ * Real.exp t) ω) ψ.1) =ᵐ[P] W (F ψ) := by
    intro ψ
    filter_upwards [fineField_ae hW hbt (dilTest t ψ.1) (hsupp ψ),
      hW.smul_ae c (HigherDimLQGMetric.wnsFine (r₀ * Real.exp t) (dilTest t ψ.1))] with ω h1 h2
    rw [Radial.distDilate_apply, hF]
    dsimp only
    rw [h2, ← h1]
  have hXm : ∀ ψ : TestsIn V, Measurable fun ω => distDilate t (fineField P W (r₀ * Real.exp t) ω) ψ.1 :=
    fun ψ => (HigherDimLQGMetric.measurable_distOn_apply ψ.1).comp
      ((Radial.measurable_distDilate t).comp (measurable_fineField hW hbt))
  have hgram : ∀ ψ ψ' : TestsIn V, ⟪F ψ, F ψ'⟫ = ⟪F' ψ, F' ψ'⟫ := by
    intro ψ ψ'
    simp only [hF, hF']
    rw [inner_smul_left, inner_smul_right, mul_comm r₀ (Real.exp t), inner_wnsFine_dilTest t hr₀,
      conj_trivial, hc, ← mul_assoc, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add,
      ← Real.exp_add, show -(↑d * t) + -(↑d * t) + 2 * ↑d * t = (0 : ℝ) by ring, Real.exp_zero, one_mul]
  have hX' : ∀ ψ : TestsIn V, (fun ω => fineField P' W' r₀ ω ψ.1) =ᵐ[P'] W' (F' ψ) := fun ψ =>
    fineField_ae hW' hr₀ ψ.1 fun x hx => hV (ψ.2 (subset_tsupport _ hx))
  have h1 := hW.map_eq_of_ae_eq hW F (X := fun ψ ω => distDilate t (fineField P W (r₀ * Real.exp t) ω) ψ.1)
    (X' := fun ψ ω => W (F ψ) ω) hXm (fun ψ => hW.measurable _) hX (fun ψ => ae_of_all _ fun _ => rfl)
  have h2 := HigherDimLQGMetric.wnMap_eq_of_inner_eq hW hW' F F' hgram
  have h3 := hW'.map_eq_of_ae_eq hW' F' (X := fun ψ ω => W' (F' ψ) ω)
    (X' := fun ψ ω => fineField P' W' r₀ ω ψ.1) (fun ψ => hW'.measurable _)
    (fun ψ => (HigherDimLQGMetric.measurable_distOn_apply ψ.1).comp (measurable_fineField hW' hr₀))
    (fun ψ => ae_of_all _ fun _ => rfl) hX'
  exact (h1.trans h2).trans h3

/-- **Lemma B5.1(c), integral form**: for `V ⊆ {‖x‖ ≥ 2 r₀}` and every functional `F ≥ 0` measurable for the
pairings with tests supported in `V`, `E F(G^f_t(e^t ·)) = E' F(G'^f_0)` (any two white noises, every `t`). -/
theorem lintegral_distDilate_fineField [NeZero d] (hW : IsWhiteNoise P W) {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {W' : WN d → Ω' → ℝ} (hW' : IsWhiteNoise P' W') {r₀ : ℝ} (hr₀ : 0 < r₀)
    {V : Set (Rd d)} (hV : V ⊆ {x | 2 * r₀ ≤ ‖x‖}) (t : ℝ) {F : DistRd d → ℝ≥0∞}
    (hF : Measurable[HigherDimLQGMetric.fieldSigmaOn (fun g : DistRd d => g) V] F) :
    ∫⁻ ω, F (distDilate t (fineField P W (r₀ * Real.exp t) ω)) ∂P = ∫⁻ ω, F (fineField P' W' r₀ ω) ∂P' := by
  set e : DistRd d → (TestsIn V → ℝ) := fun g ψ => g ψ.1 with he
  have hem : Measurable e := measurable_pi_iff.2 fun ψ => HigherDimLQGMetric.measurable_distOn_apply ψ.1
  obtain ⟨F', hF'm, hFF'⟩ := Measurable.exists_eq_measurable_comp (f := e) (g := F) hF
  have hbt : 0 < r₀ * Real.exp t := by positivity
  have hm1 : Measurable fun ω => distDilate t (fineField P W (r₀ * Real.exp t) ω) :=
    (Radial.measurable_distDilate t).comp (measurable_fineField hW hbt)
  have hm2 : Measurable (fineField P' W' r₀) := measurable_fineField hW' hr₀
  have h := map_pairings_distDilate_fineField hW hW' hr₀ hV t
  calc ∫⁻ ω, F (distDilate t (fineField P W (r₀ * Real.exp t) ω)) ∂P
      = ∫⁻ ω, F' (e (distDilate t (fineField P W (r₀ * Real.exp t) ω))) ∂P := by rw [hFF']; rfl
    _ = ∫⁻ y, F' y ∂(P.map fun ω (ψ : TestsIn V) => distDilate t (fineField P W (r₀ * Real.exp t) ω) ψ.1) :=
        (lintegral_map hF'm (hem.comp hm1)).symm
    _ = ∫⁻ y, F' y ∂(P'.map fun ω (ψ : TestsIn V) => fineField P' W' r₀ ω ψ.1) := by rw [h]
    _ = ∫⁻ ω, F' (e (fineField P' W' r₀ ω)) ∂P' := lintegral_map hF'm (hem.comp hm2)
    _ = ∫⁻ ω, F (fineField P' W' r₀ ω) ∂P' := by rw [hFF']; rfl

/-! ## Lemma B5.1(d): scale invariance of the band fields -/

/-- The dilated scale set `e^s S = {r | e^{-s} r ∈ S}`. -/
def dilSet (s : ℝ) (S : Set ℝ) : Set ℝ := (fun r => Real.exp (-s) * r) ⁻¹' S

theorem measurableSet_dilSet (s : ℝ) {S : Set ℝ} (hS : MeasurableSet S) : MeasurableSet (dilSet s S) :=
  (measurable_const.mul measurable_id) hS

theorem dilSet_subset_Ici (s : ℝ) {S : Set ℝ} {b : ℝ} (hSb : S ⊆ Ici b) :
    dilSet s S ⊆ Ici (Real.exp s * b) := by
  intro r hr
  have h := hSb hr
  simp only [mem_Ici] at h ⊢
  have h2 : Real.exp s * (Real.exp (-s) * r) = r := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  calc Real.exp s * b ≤ Real.exp s * (Real.exp (-s) * r) := mul_le_mul_of_nonneg_left h (Real.exp_pos s).le
    _ = r := h2

theorem bandResCov_exp_smul (s : ℝ) (x z : Rd d) (r : ℝ) :
    bandResCov (Real.exp s • x) (Real.exp s • z) (Real.exp s * r) = Real.exp (-s) * bandResCov x z r := by
  unfold bandResCov
  have e : ∀ v : Rd d, (Real.exp s * r)⁻¹ • Real.exp s • v = r⁻¹ • v := fun v => by
    rw [smul_smul]
    congr 1
    rcases eq_or_ne r 0 with hr | hr
    · simp [hr]
    · field_simp
  rw [← smul_sub, e, e, e, Real.exp_neg]
  rcases eq_or_ne r 0 with hr | hr
  · simp [hr]
  · field_simp

/-- **Gram invariance of the bands under dilation**:
`⟪1_{e^s S} Π^⊥ k^{δ_{e^s x}}, 1_{e^s S} Π^⊥ k^{δ_{e^s z}}⟫ = ⟪1_S Π^⊥ k^{δ_x}, 1_S Π^⊥ k^{δ_z}⟫`. -/
theorem inner_bandResVec_dilate (s : ℝ) {S : Set ℝ} (hS : MeasurableSet S) {b : ℝ} (hb : 0 < b)
    (hSb : S ⊆ Ici b) (x z : Rd d) :
    ⟪bandResVec (dilSet s S) (Real.exp s • x), bandResVec (dilSet s S) (Real.exp s • z)⟫ =
      ⟪bandResVec S x, bandResVec S z⟫ := by
  have hb' : 0 < Real.exp s * b := by positivity
  rw [inner_bandResVec (measurableSet_dilSet s hS) (measurableSet_dilSet s hS) hb' hb' (dilSet_subset_Ici s hSb)
      (dilSet_subset_Ici s hSb), inner_bandResVec hS hS hb hb hSb hSb, inter_self, inter_self,
    ← integral_indicator (measurableSet_dilSet s hS), ← integral_indicator hS]
  have e : ∀ r, (dilSet s S).indicator (bandResCov (Real.exp s • x) (Real.exp s • z)) r =
      (fun u => Real.exp (-s) * S.indicator (bandResCov x z) u) (Real.exp (-s) * r) := by
    intro r
    have hr : Real.exp s * (Real.exp (-s) * r) = r := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    by_cases h : Real.exp (-s) * r ∈ S
    · have h' : r ∈ dilSet s S := h
      dsimp only
      rw [indicator_of_mem h', indicator_of_mem h, ← bandResCov_exp_smul, hr]
    · have h' : r ∉ dilSet s S := h
      dsimp only
      rw [indicator_of_notMem h', indicator_of_notMem h, mul_zero]
  simp_rw [e]
  rw [Measure.integral_comp_mul_left (fun u => Real.exp (-s) * S.indicator (bandResCov x z) u) (Real.exp (-s)),
    integral_const_mul, smul_eq_mul, ← mul_assoc, abs_of_pos (inv_pos.2 (Real.exp_pos _)),
    inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]

/-- **Lemma B5.1(d), scale invariance of the band laws**: the band field of `e^s S` read at `e^s x` has the law of the
band field of `S` at `x` (as processes indexed by `x ∈ ℝ^d`; any two white noises). For unit bands:
`law(H^⊥_{[e^j, e^{j+1})}(e^j ·)) = law(H^⊥_{[1, e)})`. -/
theorem map_bandField_dilate (hW : IsWhiteNoise P W) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {W' : WN d → Ω' → ℝ} (hW' : IsWhiteNoise P' W') (s : ℝ) {S : Set ℝ} (hS : MeasurableSet S) {b : ℝ}
    (hb : 0 < b) (hSb : S ⊆ Ici b) :
    P.map (fun ω (x : Rd d) => bandField P W (dilSet s S) ω (Real.exp s • x)) =
      P'.map (fun ω (x : Rd d) => bandField P' W' S ω x) := by
  have hb' : 0 < Real.exp s * b := by positivity
  have hS' := measurableSet_dilSet s hS
  have hS'b := dilSet_subset_Ici s hSb
  have h1 := hW.map_eq_of_ae_eq hW (fun x : Rd d => bandResVec (dilSet s S) (Real.exp s • x))
    (X := fun x ω => bandField P W (dilSet s S) ω (Real.exp s • x)) (X' := fun x ω => W (bandResVec (dilSet s S)
      (Real.exp s • x)) ω) (fun x => measurable_bandField_apply hW hS' hb' hS'b _) (fun x => hW.measurable _)
    (fun x => bandField_ae hW hS' hb' hS'b _) (fun x => ae_of_all _ fun _ => rfl)
  have h2 := HigherDimLQGMetric.wnMap_eq_of_inner_eq hW hW'
    (fun x : Rd d => bandResVec (dilSet s S) (Real.exp s • x)) (fun x : Rd d => bandResVec S x)
    fun x z => inner_bandResVec_dilate s hS hb hSb x z
  have h3 := hW'.map_eq_of_ae_eq hW' (fun x : Rd d => bandResVec S x) (X := fun x ω => W' (bandResVec S x) ω)
    (X' := fun x ω => bandField P' W' S ω x) (fun x => hW'.measurable _)
    (fun x => measurable_bandField_apply hW' hS hb hSb x) (fun x => ae_of_all _ fun _ => rfl)
    (fun x => bandField_ae hW' hS hb hSb x)
  exact (h1.trans h2).trans h3

/-! ## Lemma B5.1(d): the bands are independent of the radial Brownian motion -/

/-- The radial fibre of a residual kernel vanishes: `∫ (K_r(x − y) − k(x/r) K_r(−y)) K_r(−y) dy = 0`. -/
theorem integral_resKer_mul_scaleKernel_zero {r : ℝ} (hr : 0 < r) (x : Rd d) :
    ∫ y, resKer r x y * scaleKernel (kappa0 d) r (0 - y) = 0 := by
  have hi : ∀ u v : Rd d, Integrable fun y =>
      scaleKernel (kappa0 d) r (u - y) * scaleKernel (kappa0 d) r (v - y) := fun u v =>
    HigherDimLFPP.integrable_scaleKernel_mul isLFPPKernel_kappa0 hr u v
  have e : (fun y => resKer r x y * scaleKernel (kappa0 d) r (0 - y)) = fun y =>
      scaleKernel (kappa0 d) r (x - y) * scaleKernel (kappa0 d) r (0 - y) -
        kk d (r⁻¹ • x) * (scaleKernel (kappa0 d) r (0 - y) * scaleKernel (kappa0 d) r (0 - y)) := by
    funext y; simp only [resKer]; ring
  have I : ∀ u v : Rd d, ∫ y, scaleKernel (kappa0 d) r (u - y) * scaleKernel (kappa0 d) r (v - y) =
      kk d (r⁻¹ • (u - v)) / r := fun u v => HigherDimLFPP.integral_scaleKernel_mul hr u v
  rw [e, integral_sub (hi x 0) ((hi 0 0).const_mul _), integral_const_mul, I, I, sub_zero, sub_self,
    smul_zero, kk_zero]
  ring

/-- **The residual bands are orthogonal to the radial Brownian vectors**: `⟪1_S Π^⊥ k^{δ_x}, b_t⟫ = 0`. -/
theorem inner_bandResVec_bmVec {S : Set ℝ} (hS : MeasurableSet S) {b : ℝ} (hb : 0 < b) (hSb : S ⊆ Ici b)
    (x : Rd d) (t : ℝ) : ⟪bandResVec S x, bmVec (d := d) t⟫ = 0 := by
  have hint : Integrable (fun p => bandResFun S x p * bmFun t p) ((volume : Measure ℝ).prod (volume : Measure (Rd d))) :=
    (memLp_bandResFun hS hb hSb x).integrable_mul (memLp_bmFun t)
  rw [HigherDimLQGMetric.wns_inner_eq_integral, integral_congr_ae (g := fun p => bandResFun S x p * bmFun t p) (by
    filter_upwards [coeFn_bandResVec hS hb hSb x, coeFn_bmVec (d := d) t] with p h1 h2
    rw [h1, h2])]
  rw [show (volume : Measure (ℝ × Rd d)) = (volume : Measure ℝ).prod (volume : Measure (Rd d)) from rfl,
    integral_prod _ hint]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun r => ?_)
  show ∫ y, bandResFun S x (r, y) * bmFun t (r, y) = 0
  by_cases hr : r ∈ S
  · have hr0 : 0 < r := lt_of_lt_of_le hb (hSb hr)
    have e : ∀ y, bandResFun S x (r, y) * bmFun t (r, y) =
        bmSigma t r * (resKer r x y * scaleKernel (kappa0 d) r (0 - y)) := fun y => by
      simp only [bandResFun, bmFun, indicator_of_mem hr]; ring
    simp_rw [e]
    rw [integral_const_mul, integral_resKer_mul_scaleKernel_zero hr0, mul_zero]
  · simp only [bandResFun, indicator_of_notMem hr, zero_mul, integral_zero]

/-- **Lemma B5.1(d): every band field is independent of the radial Brownian motion `B`** (as processes). -/
theorem indepFun_radialBM_bandField (hW : IsWhiteNoise P W) {S : Set ℝ} (hS : MeasurableSet S) {b : ℝ}
    (hb : 0 < b) (hSb : S ⊆ Ici b) :
    IndepFun (fun ω (t : ℝ) => radialBM P W ω t) (fun ω (x : Rd d) => bandField P W S ω x) P :=
  hW.indepFun_of_ae_eq (fun t : ℝ => bmVec (d := d) t) (fun x : Rd d => bandResVec S x)
    (fun t x => by rw [real_inner_comm]; exact inner_bandResVec_bmVec hS hb hSb x t)
    (radialBM_ae hW) (fun x => bandField_ae hW hS hb hSb x)

end ConformalDimension.Field
