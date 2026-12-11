import PositiveQMetric.S17.Contract

/-!
# O1-Place, part 1: transport of metric data along a homeomorphism that scales distances

§N4.1 of QAUDIT-9 (ruling Q72) moves Lemma 13.28's events and certified sets between a placement `(w, r)` and unit
scale. Its deterministic content is the image of S17's wall certificate under the affine map `u ↦ w + r u`, with
every metric quantity multiplied by the unit `k = c(r)`. This file proves the metric half, for an arbitrary
homeomorphism `φ` of the ambient space and an arbitrary pair of extended metrics with

  `D'(φ x, φ y) = k · A(x, y)` for all `x, y`  (`k > 0`).

Under this hypothesis:
* lengths, curves, internal distances, weighted distances, path lengths and weighted path lengths transport, with
  the factor `k` (`o1pl_len_comp`, `o1pl_isCurve_comp_iff`, `o1pl_internal_image`, `o1pl_weightedDistOn_image`,
  `o1pl_pathLength_map`, `o1pl_pathWeightedLength_map`);
* constrained speed infima and speed bounds transport (`o1pl_constrainedSpeedInf_image_le`,
  `o1pl_speedBound_symm`);
* comparability `MetricComparable` is invariant (`o1pl_comparable`);
* S17's closed contact tests, gate-access charts and strict charts transport, with the cutoff and the closed
  threshold multiplied by `k` (`o1pl_closedGate_image`, `o1pl_gateAccess`, `o1pl_strictGateAccess`).

The generic dilation facts for `weightedLength` and `weylDistOn` (`o1pl_weightedLength_comp`,
`o1pl_weylDistOn_image`) are the weighted analogues of LQGMetric's `curveLength_comp_of_edist_eq` and
`internalEDist_image_of_edist_eq`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology LQGMetric.MetricGeometry HigherDimLQGMetric
open scoped ENNReal NNReal

namespace PositiveQMetric

/-! ## §1. Dilations of pseudo-emetric spaces: weighted length and weighted distance -/

section Dilation

variable {X Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Z]

/-- A map multiplying distances by `c` multiplies weighted lengths by `c`, for a weight transported along it. -/
theorem o1pl_weightedLength_comp {f : X → Z} {c : ℝ≥0∞}
    (hf : ∀ a b, edist (f a) (f b) = c * edist a b) (w : X → ℝ) (w' : Z → ℝ)
    (hw : ∀ x, w' (f x) = w x) (P : ℝ → X) (a b : ℝ) :
    HigherDimLQGMetric.weightedLength w' (f ∘ P) a b = c * HigherDimLQGMetric.weightedLength w P a b := by
  unfold HigherDimLQGMetric.weightedLength
  rw [← HigherDimLQGMetric.partitionSup_const_mul]
  congr 1
  funext u v
  have hinf : HigherDimLQGMetric.infAlong w' (f ∘ P) u v = HigherDimLQGMetric.infAlong w P u v := by
    simp only [HigherDimLQGMetric.infAlong, Function.comp_apply, hw]
  rw [curveLength_comp_of_edist_eq hf, hinf]
  ac_rfl

/-- Weighted path lengths of mapped paths. -/
theorem o1pl_pathWeightedLength_map' {f : X → Z} {c : ℝ≥0∞}
    (hf : ∀ a b, edist (f a) (f b) = c * edist a b) (hfc : Continuous f) (w : X → ℝ) (w' : Z → ℝ)
    (hw : ∀ x, w' (f x) = w x) {x y : X} (γ : Path x y) :
    HigherDimLQGMetric.pathWeightedLength w' (γ.map hfc) = c * HigherDimLQGMetric.pathWeightedLength w γ := by
  unfold HigherDimLQGMetric.pathWeightedLength
  rw [← o1pl_weightedLength_comp hf w w' hw]
  rfl

theorem o1pl_lipschitz_of_edist_eq {f : X → Z} {c : ℝ≥0∞} (hct : c ≠ ⊤)
    (hf : ∀ a b, edist (f a) (f b) = c * edist a b) : LipschitzWith c.toNNReal f :=
  fun a b => by rw [hf, ENNReal.coe_toNNReal hct]

theorem o1pl_edist_symm (e : X ≃ Z) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (he : ∀ a b, edist (e a) (e b) = c * edist a b) (a b : Z) :
    edist (e.symm a) (e.symm b) = c⁻¹ * edist a b := by
  have h := he (e.symm a) (e.symm b)
  rw [e.apply_symm_apply, e.apply_symm_apply] at h
  rw [h, ENNReal.inv_mul_cancel_left hc0 hct]

/-- **The weighted distance of an image set** under an equivalence multiplying distances by `c ∈ (0, ∞)`. -/
theorem o1pl_weylDistOn_image (e : X ≃ Z) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (he : ∀ a b, edist (e a) (e b) = c * edist a b) (w : X → ℝ) (w' : Z → ℝ)
    (hw : ∀ x, w' (e x) = w x) (S : Set X) (x y : X) :
    HigherDimLQGMetric.weylDistOn w' (e '' S) (e x) (e y) = c * HigherDimLQGMetric.weylDistOn w S x y := by
  have hlip := o1pl_lipschitz_of_edist_eq hct he
  have hsymm := o1pl_edist_symm e hc0 hct he
  have hlip' := o1pl_lipschitz_of_edist_eq (ENNReal.inv_ne_top.2 hc0) hsymm
  have hw' : ∀ z, w (e.symm z) = w' z := fun z => by rw [← hw, e.apply_symm_apply]
  refine le_antisymm ?_ ?_
  · -- push forward the competitors of the source
    have key : c⁻¹ * HigherDimLQGMetric.weylDistOn w' (e '' S) (e x) (e y) ≤ HigherDimLQGMetric.weylDistOn w S x y := by
      refine HigherDimLQGMetric.le_weylDistOn fun P hPc h0 h1 hS => ?_
      have hle := HigherDimLQGMetric.weylDistOn_le (w := w') (S := e '' S) (P := e ∘ P) (x := e x) (y := e y)
        (hlip.continuous.comp_continuousOn hPc) (by simp [h0]) (by simp [h1])
        (fun t ht => mem_image_of_mem e (hS ht))
      rw [o1pl_weightedLength_comp he w w' hw] at hle
      calc c⁻¹ * HigherDimLQGMetric.weylDistOn w' (e '' S) (e x) (e y) ≤ c⁻¹ * (c * HigherDimLQGMetric.weightedLength w P 0 1) :=
            mul_le_mul_right hle _
        _ = HigherDimLQGMetric.weightedLength w P 0 1 := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
    calc HigherDimLQGMetric.weylDistOn w' (e '' S) (e x) (e y)
        = c * (c⁻¹ * HigherDimLQGMetric.weylDistOn w' (e '' S) (e x) (e y)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul]
      _ ≤ c * HigherDimLQGMetric.weylDistOn w S x y := mul_le_mul_right key _
  · refine HigherDimLQGMetric.le_weylDistOn fun P hPc h0 h1 hS => ?_
    have hle := HigherDimLQGMetric.weylDistOn_le (w := w) (S := S) (P := e.symm ∘ P) (x := x) (y := y)
      (hlip'.continuous.comp_continuousOn hPc) (by simp [h0]) (by simp [h1])
      (fun t ht => by
        obtain ⟨s, hs, hse⟩ := hS ht
        show e.symm (P t) ∈ S
        rw [← hse, e.symm_apply_apply]
        exact hs)
    rw [o1pl_weightedLength_comp hsymm w' w hw'] at hle
    calc c * HigherDimLQGMetric.weylDistOn w S x y ≤ c * (c⁻¹ * HigherDimLQGMetric.weightedLength w' P 0 1) := mul_le_mul_right hle _
      _ = HigherDimLQGMetric.weightedLength w' P 0 1 := by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul]

end Dilation

/-! ## §2. Extended metrics related by `D'(φ x, φ y) = k · A(x, y)` -/

section Transport

variable {α : Type*}

/-- The ambient map, read between the two metric spaces. -/
def o1plEquiv (A D' : ExtMetric α) (φ : α ≃ α) : A.Space ≃ D'.Space := φ

theorem o1plEquiv_apply (A D' : ExtMetric α) (φ : α ≃ α) (x : A.Space) :
    o1plEquiv A D' φ x = D'.pt (φ (A.val x)) := rfl

variable {A D' : ExtMetric α} {φ : α ≃ α} {k : ℝ}

theorem o1pl_edist (hA : ∀ x y, D' (φ x, φ y) = ENNReal.ofReal k * A (x, y)) (a b : A.Space) :
    edist (o1plEquiv A D' φ a) (o1plEquiv A D' φ b) = ENNReal.ofReal k * edist a b :=
  hA a b

theorem o1pl_k0 (hk : 0 < k) : ENNReal.ofReal k ≠ 0 := (ENNReal.ofReal_pos.mpr hk).ne'

theorem o1pl_dist_symm (hA : ∀ x y, D' (φ x, φ y) = ENNReal.ofReal k * A (x, y))
    (x y : α) : D' (x, y) = ENNReal.ofReal k * A (φ.symm x, φ.symm y) := by
  rw [← hA, φ.apply_symm_apply, φ.apply_symm_apply]

/-- Lengths: `D'.len (φ ∘ P) = k · A.len P`. -/
theorem o1pl_len_comp (hA : ∀ x y, D' (φ x, φ y) = ENNReal.ofReal k * A (x, y)) (P : ℝ → α)
    (a b : ℝ) : D'.len (φ ∘ P) a b = ENNReal.ofReal k * A.len P a b :=
  curveLength_comp_of_edist_eq (f := o1plEquiv A D' φ) (o1pl_edist hA) (A.pt ∘ P) a b

theorem o1pl_lip (hA : ∀ x y, D' (φ x, φ y) = ENNReal.ofReal k * A (x, y)) :
    LipschitzWith (ENNReal.ofReal k).toNNReal (o1plEquiv A D' φ) :=
  o1pl_lipschitz_of_edist_eq ENNReal.ofReal_ne_top (o1pl_edist hA)

theorem o1pl_lip_symm (hk : 0 < k) (hA : ∀ x y, D' (φ x, φ y) = ENNReal.ofReal k * A (x, y)) :
    LipschitzWith (ENNReal.ofReal k)⁻¹.toNNReal (o1plEquiv A D' φ).symm :=
  o1pl_lipschitz_of_edist_eq (ENNReal.inv_ne_top.2 (o1pl_k0 hk))
    (o1pl_edist_symm _ (o1pl_k0 hk) ENNReal.ofReal_ne_top (o1pl_edist hA))

/-- Metric continuity of curves is unchanged. -/
theorem o1pl_isCurve_comp_iff (hk : 0 < k) (hA : ∀ x y, D' (φ x, φ y) = ENNReal.ofReal k * A (x, y))
    (P : ℝ → α) (a b : ℝ) : D'.IsCurve (φ ∘ P) a b ↔ A.IsCurve P a b := by
  unfold ExtMetric.IsCurve
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have := (o1pl_lip_symm hk hA).continuous.comp_continuousOn h
    convert this using 1
    funext t
    exact (φ.symm_apply_apply (P t)).symm
  · exact (o1pl_lip hA).continuous.comp_continuousOn h

/-- Curves of `D'` are images of curves of `A`. -/
theorem o1pl_isCurve_symm (hk : 0 < k) (hA : ∀ x y, D' (φ x, φ y) = ENNReal.ofReal k * A (x, y))
    {P : ℝ → α} {a b : ℝ} (h : D'.IsCurve P a b) : A.IsCurve (φ.symm ∘ P) a b := by
  rw [← o1pl_isCurve_comp_iff hk hA]
  convert h using 1
  funext t
  simp

theorem o1pl_len_symm (hA : ∀ x y, D' (φ x, φ y) = ENNReal.ofReal k * A (x, y)) (P : ℝ → α)
    (a b : ℝ) : D'.len P a b = ENNReal.ofReal k * A.len (φ.symm ∘ P) a b := by
  rw [← o1pl_len_comp hA]
  congr 1
  funext t
  simp

/-- Internal distances of image sets: `D'(φ x, φ y; φ U) = k · A(x, y; U)`. -/
theorem o1pl_internal_image (hk : 0 < k) (hA : ∀ x y, D' (φ x, φ y) = ENNReal.ofReal k * A (x, y))
    (U : Set α) (x y : U) (x' y' : φ '' U) (hx : (x' : α) = φ x) (hy : (y' : α) = φ y) :
    D'.internal (φ '' U) (x', y') = ENNReal.ofReal k * A.internal U (x, y) := by
  have key := internalEDist_image_of_edist_eq (o1plEquiv A D' φ) (o1pl_k0 hk) ENNReal.ofReal_ne_top
    (o1pl_edist hA) (A.pt '' U) (A.pt x) (A.pt y)
  have himage : o1plEquiv A D' φ '' (A.pt '' U) = D'.pt '' (φ '' U) := by
    rw [image_image, image_image]
    rfl
  rw [himage] at key
  unfold ExtMetric.internal
  rw [show D'.pt (x' : α) = o1plEquiv A D' φ (A.pt x) from hx,
    show D'.pt (y' : α) = o1plEquiv A D' φ (A.pt y) from hy, key]

/-- Weighted distances of image sets, for the transported weight. -/
theorem o1pl_weightedDistOn_image (hk : 0 < k)
    (hA : ∀ x y, D' (φ x, φ y) = ENNReal.ofReal k * A (x, y)) (w w' : α → ℝ)
    (hw : ∀ x, w' (φ x) = w x) (U : Set α) (x y : α) :
    D'.weightedDistOn w' (φ '' U) (φ x, φ y) = ENNReal.ofReal k * A.weightedDistOn w U (x, y) := by
  unfold ExtMetric.weightedDistOn
  have key := o1pl_weylDistOn_image (o1plEquiv A D' φ) (o1pl_k0 hk) ENNReal.ofReal_ne_top
    (o1pl_edist hA) (w ∘ A.val) (w' ∘ D'.val) (fun z => hw z) (A.pt '' U) (A.pt x) (A.pt y)
  have himage : o1plEquiv A D' φ '' (A.pt '' U) = D'.pt '' (φ '' U) := by
    rw [image_image, image_image]
    rfl
  rw [himage] at key
  exact key

/-- The ambient map as a map of metric spaces (continuous, `k`-Lipschitz). -/
theorem o1pl_cont (hA : ∀ x y, D' (φ x, φ y) = ENNReal.ofReal k * A (x, y)) :
    Continuous (o1plEquiv A D' φ) := (o1pl_lip hA).continuous

/-- A path of `A` mapped to a path of `D'`. -/
def o1plPath (hA : ∀ x y, D' (φ x, φ y) = ENNReal.ofReal k * A (x, y)) {x y : α}
    (γ : Path (A.pt x) (A.pt y)) : Path (D'.pt (φ x)) (D'.pt (φ y)) :=
  γ.map (o1pl_cont hA)

theorem o1plPath_apply (hA : ∀ x y, D' (φ x, φ y) = ENNReal.ofReal k * A (x, y)) {x y : α}
    (γ : Path (A.pt x) (A.pt y)) (t : unitInterval) :
    D'.val (o1plPath hA γ t) = φ (A.val (γ t)) := rfl

theorem o1pl_pathLength_map (hA : ∀ x y, D' (φ x, φ y) = ENNReal.ofReal k * A (x, y)) {x y : α}
    (γ : Path (A.pt x) (A.pt y)) :
    pathLength (o1plPath hA γ) = ENNReal.ofReal k * pathLength γ :=
  pathLength_map_of_edist_eq (o1pl_edist hA) (o1pl_cont hA) γ

theorem o1pl_pathWeightedLength_map (hA : ∀ x y, D' (φ x, φ y) = ENNReal.ofReal k * A (x, y))
    (w w' : α → ℝ) (hw : ∀ x, w' (φ x) = w x) {x y : α} (γ : Path (A.pt x) (A.pt y)) :
    HigherDimLQGMetric.pathWeightedLength (w' ∘ D'.val) (o1plPath hA γ) =
      ENNReal.ofReal k * HigherDimLQGMetric.pathWeightedLength (w ∘ A.val) γ :=
  o1pl_pathWeightedLength_map' (o1pl_edist hA) (o1pl_cont hA) (w ∘ A.val) (w' ∘ D'.val)
    (fun z => hw z) γ

/-- Path images in an image set. -/
theorem o1plPath_mem_image (hA : ∀ x y, D' (φ x, φ y) = ENNReal.ofReal k * A (x, y)) {x y : α}
    (γ : Path (A.pt x) (A.pt y)) {S : Set α} (hS : ∀ t, γ t ∈ A.pt '' S) (t : unitInterval) :
    o1plPath hA γ t ∈ D'.pt '' (φ '' S) := by
  obtain ⟨s, hs, hst⟩ := hS t
  refine ⟨φ s, mem_image_of_mem φ hs, ?_⟩
  show D'.pt (φ s) = o1plEquiv A D' φ (γ t)
  rw [← hst]
  rfl

/-- Length bounds `≤ ofReal L` scale to `≤ ofReal (k L)`. -/
theorem o1pl_ofReal_mul_le (hk : 0 < k) {x : ℝ≥0∞} {L : ℝ} (h : x ≤ ENNReal.ofReal L) :
    ENNReal.ofReal k * x ≤ ENNReal.ofReal (k * L) := by
  rw [ENNReal.ofReal_mul hk.le]
  exact mul_le_mul_right h _

/-- And conversely. -/
theorem o1pl_le_of_ofReal_mul_le (hk : 0 < k) {x : ℝ≥0∞} {L : ℝ}
    (h : ENNReal.ofReal k * x ≤ ENNReal.ofReal (k * L)) : x ≤ ENNReal.ofReal L := by
  rw [ENNReal.ofReal_mul hk.le] at h
  exact (ENNReal.mul_le_mul_iff_right (o1pl_k0 hk) ENNReal.ofReal_ne_top).mp h

/-- Lower bounds `ofReal a ≤ x` scale to `ofReal (k a) ≤ k x`. -/
theorem o1pl_ofReal_le_mul (hk : 0 < k) {x : ℝ≥0∞} {a : ℝ} (h : ENNReal.ofReal a ≤ x) :
    ENNReal.ofReal (k * a) ≤ ENNReal.ofReal k * x := by
  rw [ENNReal.ofReal_mul hk.le]
  exact mul_le_mul_right h _

end Transport

/-! ## §3. Speed bounds, comparability, contact tests and gate charts -/

section Charts

variable {α : Type*}

/-- **Constrained speed infima** (A.2's coordinate) of image sets: at most `k` times the source's. -/
theorem o1pl_constrainedSpeedInf_image_le {δ δ' : α → α → ℝ≥0∞} {φ : α ≃ α} {k : ℝ} (hk : 0 < k)
    (hδ : ∀ x y, δ' (φ x) (φ y) = ENNReal.ofReal k * δ x y) (K : Set α) (x y : α) :
    Appendix.constrainedSpeedInf δ' (φ '' K) (φ x) (φ y) ≤
      ENNReal.ofReal k * Appendix.constrainedSpeedInf δ K x y := by
  unfold Appendix.constrainedSpeedInf
  simp_rw [ENNReal.mul_iInf_of_ne (o1pl_k0 hk) ENNReal.ofReal_ne_top]
  refine le_iInf fun c => le_iInf fun P => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hs => ?_
  let P' : unitInterval → φ '' K := fun t => ⟨φ (P t), mem_image_of_mem φ (P t).2⟩
  refine iInf_le_of_le (Real.toNNReal k * c) (iInf_le_of_le P' (iInf_le_of_le (by simp [P', h0])
    (iInf_le_of_le (by simp [P', h1]) (iInf_le_of_le (fun s t => ?_) ?_))))
  · show δ' (φ (P s)) (φ (P t)) ≤ ((Real.toNNReal k * c : ℝ≥0) : ℝ≥0∞) * edist s t
    rw [hδ, ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right (hs s t) _
  · rw [ENNReal.coe_mul, ENNReal.ofReal]

/-- **Speed bounds transport back**: a `C`-speed bound of `φ ∘ P` for `δ'` is a `C/k`-speed bound of `P` for `δ`. -/
theorem o1pl_speedBound_symm {δ δ' : α → α → ℝ≥0∞} {φ : α ≃ α} {k : ℝ} (hk : 0 < k)
    (hδ : ∀ x y, δ' (φ x) (φ y) = ENNReal.ofReal k * δ x y) {P : ℝ → α} {C : ℝ} {a b : ℝ}
    (h : Appendix.MetricSpeedBound δ' (φ ∘ P) C.toNNReal a b) :
    Appendix.MetricSpeedBound δ P (C / k).toNNReal a b := by
  intro s hs t ht
  have h1 := h s hs t ht
  simp only [Function.comp_apply, hδ] at h1
  have hk' : (Real.toNNReal C : ℝ) * dist s t = k * ((Real.toNNReal (C / k) : ℝ) * dist s t) := by
    have hmax : max (C / k) 0 = max C 0 / k := by rw [← max_div_div_right hk.le, zero_div]
    rw [Real.coe_toNNReal', Real.coe_toNNReal', hmax]
    field_simp
  rw [hk'] at h1
  exact o1pl_le_of_ofReal_mul_le hk h1

/-- Comparability is invariant. -/
theorem o1pl_comparable {A B D' E' : ExtMetric α} {φ : α ≃ α} {k : ℝ}
    (hA : ∀ x y, D' (φ x, φ y) = ENNReal.ofReal k * A (x, y))
    (hB : ∀ x y, E' (φ x, φ y) = ENNReal.ofReal k * B (x, y)) {c C : ℝ}
    (h : MetricComparable A B c C) : MetricComparable D' E' c C := by
  refine ⟨h.lower_pos, h.constants_le, fun x y => ?_, fun x y => ?_⟩
  · rw [o1pl_dist_symm hA, o1pl_dist_symm hB, mul_left_comm]
    exact mul_le_mul_right (h.lower _ _) _
  · rw [o1pl_dist_symm hA, o1pl_dist_symm hB, mul_left_comm]
    exact mul_le_mul_right (h.upper _ _) _

variable [TopologicalSpace α]

/-- The image of a closed contact test lies in the closed contact test of the images, at threshold `k δ₀`. -/
theorem o1pl_closedGate_image {B E' : ExtMetric α} {φ : α ≃ₜ α} {k : ℝ} (hk : 0 < k)
    (hB : ∀ x y, E' (φ x, φ y) = ENNReal.ofReal k * B (x, y)) (K J H : Set α) (δ₀ : ℝ) :
    φ '' S17.closedGateAccessSet B K J H δ₀ ⊆
      S17.closedGateAccessSet E' (φ '' K) (φ '' J) (φ '' H) (k * δ₀) := by
  rintro _ ⟨x, ⟨hxJ, y, hyH, hxy⟩, rfl⟩
  refine ⟨mem_image_of_mem φ hxJ, φ y, mem_image_of_mem φ hyH, ?_⟩
  have := o1pl_constrainedSpeedInf_image_le (δ := fun x y => B (x, y)) (δ' := fun x y => E' (x, y))
    (φ := φ.toEquiv) hk (fun x y => hB x y) K x y
  exact this.trans (o1pl_ofReal_mul_le hk hxy)

/-- **Gate-access charts transport**, with the cutoff multiplied by `k`. -/
theorem o1pl_gateAccess {B E' : ExtMetric α} {φ : α ≃ₜ α} {k : ℝ} (hk : 0 < k)
    (hB : ∀ x y, E' (φ x, φ y) = ENNReal.ofReal k * B (x, y)) {outer hole Γ Γ' : Set α} {T : ℝ}
    (hΓ : φ '' Γ ⊆ Γ') (h : S17.GateAccessProperty B outer hole Γ T) :
    S17.GateAccessProperty E' (φ '' outer) (φ '' hole) Γ' (k * T) := by
  intro P a b hab hPc hP hlen hcase
  have hB' : ∀ x y, E' (φ.toEquiv x, φ.toEquiv y) = ENNReal.ofReal k * B (x, y) := hB
  have hmem : ∀ (S : Set α) (t : ℝ), P t ∈ φ '' S ↔ φ.symm (P t) ∈ S := fun S t =>
    by rw [← φ.preimage_symm, mem_preimage]
  have hQc : ContinuousOn (φ.symm ∘ P) (Icc a b) := φ.symm.continuous.comp_continuousOn hPc
  have hQ : B.IsCurve (φ.symm ∘ P) a b := o1pl_isCurve_symm (φ := φ.toEquiv) hk hB' hP
  have hQlen : B.len (φ.symm ∘ P) a b ≤ ENNReal.ofReal T := by
    rw [o1pl_len_symm (φ := φ.toEquiv) hB'] at hlen
    exact o1pl_le_of_ofReal_mul_le hk hlen
  have hcase' : ((φ.symm ∘ P) a ∉ outer ∧ (φ.symm ∘ P) b ∈ hole ∧ MapsTo (φ.symm ∘ P) (Ioc a b) outer) ∨
      ((φ.symm ∘ P) a ∈ hole ∧ (φ.symm ∘ P) b ∉ outer ∧ MapsTo (φ.symm ∘ P) (Ico a b) outer) := by
    simp only [Function.comp_apply]
    rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨(hmem _ _).not.mp h1, (hmem _ _).mp h2, fun t ht => (hmem _ _).mp (h3 ht)⟩
    · exact Or.inr ⟨(hmem _ _).mp h1, (hmem _ _).not.mp h2, fun t ht => (hmem _ _).mp (h3 ht)⟩
  obtain ⟨s, hs, hsΓ⟩ := h (φ.symm ∘ P) a b hab hQc hQ hQlen hcase'
  refine ⟨s, hs, hΓ ⟨_, hsΓ, ?_⟩⟩
  simp

/-- **Strict gate-access charts transport**, with the cutoff multiplied by `k`. -/
theorem o1pl_strictGateAccess {B E' : ExtMetric α} {φ : α ≃ₜ α} {k : ℝ} (hk : 0 < k)
    (hB : ∀ x y, E' (φ x, φ y) = ENNReal.ofReal k * B (x, y)) {outer hole Γ Γ' : Set α} {T : ℝ}
    (hΓ : φ '' Γ ⊆ Γ') (h : S17.StrictGateAccess B outer hole Γ T) :
    S17.StrictGateAccess E' (φ '' outer) (φ '' hole) Γ' (k * T) := by
  intro P a b hab hPc hP hlen
  have hB' : ∀ x y, E' (φ.toEquiv x, φ.toEquiv y) = ENNReal.ofReal k * B (x, y) := hB
  have hmem : ∀ (S : Set α) (t : ℝ), P t ∈ φ '' S ↔ φ.symm (P t) ∈ S := fun S t =>
    by rw [← φ.preimage_symm, mem_preimage]
  have hQc : ContinuousOn (φ.symm ∘ P) (Icc a b) := φ.symm.continuous.comp_continuousOn hPc
  have hQ : B.IsCurve (φ.symm ∘ P) a b := o1pl_isCurve_symm (φ := φ.toEquiv) hk hB' hP
  have hQlen : B.len (φ.symm ∘ P) a b ≤ ENNReal.ofReal T := by
    rw [o1pl_len_symm (φ := φ.toEquiv) hB'] at hlen
    exact o1pl_le_of_ofReal_mul_le hk hlen
  obtain ⟨h1, h2⟩ := h (φ.symm ∘ P) a b hab hQc hQ hQlen
  have hback : ∀ s, (φ.symm ∘ P) s ∈ Γ → P s ∈ Γ' := fun s hs => hΓ ⟨_, hs, by simp⟩
  refine ⟨fun ⟨c1, c2, c3⟩ => ?_, fun ⟨c1, c2, c3⟩ => ?_⟩
  · obtain ⟨s, hs, hsΓ⟩ := h1 ⟨(hmem _ _).not.mp c1, (hmem _ _).mp c2,
      fun t ht => (hmem _ _).mp (c3 ht)⟩
    exact ⟨s, hs, hback s hsΓ⟩
  · obtain ⟨s, hs, hsΓ⟩ := h2 ⟨(hmem _ _).mp c1, (hmem _ _).not.mp c2,
      fun t ht => (hmem _ _).mp (c3 ht)⟩
    exact ⟨s, hs, hback s hsΓ⟩

end Charts

end PositiveQMetric

#print axioms PositiveQMetric.o1pl_weightedLength_comp
#print axioms PositiveQMetric.o1pl_weylDistOn_image
#print axioms PositiveQMetric.o1pl_len_comp
#print axioms PositiveQMetric.o1pl_isCurve_comp_iff
#print axioms PositiveQMetric.o1pl_internal_image
#print axioms PositiveQMetric.o1pl_weightedDistOn_image
#print axioms PositiveQMetric.o1pl_pathLength_map
#print axioms PositiveQMetric.o1pl_pathWeightedLength_map
#print axioms PositiveQMetric.o1pl_constrainedSpeedInf_image_le
#print axioms PositiveQMetric.o1pl_speedBound_symm
#print axioms PositiveQMetric.o1pl_comparable
#print axioms PositiveQMetric.o1pl_closedGate_image
#print axioms PositiveQMetric.o1pl_gateAccess
#print axioms PositiveQMetric.o1pl_strictGateAccess
