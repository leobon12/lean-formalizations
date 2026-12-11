import PositiveQMetric.S11.E24SourceProp112

/-!
# Covariance of S11's events under dilations (S11 form)

If two extended metrics are related by `D(Φ x, Φ y) = λ D'(x, y)` for a bijection `Φ` and a constant
`λ > 0`, S11's attachment and connector events for `D'` at a template transport to `D` at the
`Φ`-image template, with the same constant (`s11_attachment_dilate`, `s11_connector_dilate`). For the
normalized prelimit metric, `x ↦ r x + z` is such a map with `D' = ` the prelimit metric of the
pulled-back field at cutoff `ε / r` (`contExtMetric_prelimit_affine`, from S11's exact LFPP scaling
`lfppDistance_affine`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd ratPt)
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S11

variable {d : ℕ}

/-! ### Dilations between extended metrics -/

section Dilation

variable (D D' : ExtMetric (Space d)) (Φ : Space d ≃ Space d)

/-- The dilation from `D'`-points to `D`-points. -/
def dilMap : D'.Space → D.Space := fun x => D.pt (Φ (D'.val x))

/-- Its inverse, from `D`-points to `D'`-points. -/
def dilInv : D.Space → D'.Space := fun x => D'.pt (Φ.symm (D.val x))

variable {D D' Φ} {lam : ℝ}

theorem edist_dilMap (hΦ : ∀ x y, D (Φ x, Φ y) = ENNReal.ofReal lam * D' (x, y))
    (x y : D'.Space) :
    edist (dilMap D D' Φ x) (dilMap D D' Φ y) = ENNReal.ofReal lam * edist x y :=
  hΦ x y

theorem edist_dilInv (hlam : 0 < lam)
    (hΦ : ∀ x y, D (Φ x, Φ y) = ENNReal.ofReal lam * D' (x, y)) (x y : D.Space) :
    edist (dilInv D D' Φ x) (dilInv D D' Φ y) = ENNReal.ofReal lam⁻¹ * edist x y := by
  have h := hΦ (Φ.symm (D.val x)) (Φ.symm (D.val y))
  rw [Φ.apply_symm_apply, Φ.apply_symm_apply] at h
  have hc0 : ENNReal.ofReal lam ≠ 0 := ENNReal.ofReal_pos.mpr hlam |>.ne'
  have hct : ENNReal.ofReal lam ≠ ∞ := ENNReal.ofReal_ne_top
  change D' (Φ.symm (D.val x), Φ.symm (D.val y)) = ENNReal.ofReal lam⁻¹ * D (D.val x, D.val y)
  rw [h, ENNReal.ofReal_inv_of_pos hlam, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]

theorem continuous_dilMap (hΦ : ∀ x y, D (Φ x, Φ y) = ENNReal.ofReal lam * D' (x, y)) :
    Continuous (dilMap D D' Φ) := by
  have hl : LipschitzWith (Real.toNNReal lam) (dilMap D D' Φ) := fun x y =>
    (edist_dilMap hΦ x y).le
  exact hl.continuous

theorem continuous_dilInv (hlam : 0 < lam)
    (hΦ : ∀ x y, D (Φ x, Φ y) = ENNReal.ofReal lam * D' (x, y)) :
    Continuous (dilInv D D' Φ) := by
  have hl : LipschitzWith (Real.toNNReal lam⁻¹) (dilInv D D' Φ) := fun x y =>
    (edist_dilInv hlam hΦ x y).le
  exact hl.continuous

/-- Lengths multiply by `λ`. -/
theorem len_dilate (hΦ : ∀ x y, D (Φ x, Φ y) = ENNReal.ofReal lam * D' (x, y))
    (P : ℝ → Space d) (a b : ℝ) :
    D.len P a b = ENNReal.ofReal lam * D'.len (Φ.symm ∘ P) a b := by
  have he : D.pt ∘ P = dilMap D D' Φ ∘ (D'.pt ∘ (Φ.symm ∘ P)) := by
    funext t
    simp only [Function.comp, dilMap, ExtMetric.val_pt, Equiv.apply_symm_apply]
  unfold ExtMetric.len
  rw [he]
  exact curveLength_comp_of_edist_eq (edist_dilMap hΦ) _ a b

/-- Arms pull back along `Φ`. -/
theorem B_IsArm_dilate (hlam : 0 < lam)
    (hΦ : ∀ x y, D (Φ x, Φ y) = ENNReal.ofReal lam * D' (x, y))
    {inner outer inner' outer' : RationalCube d}
    (hband : ∀ x ∈ B_band inner outer, Φ.symm x ∈ B_band inner' outer')
    (hfi : ∀ x ∈ frontier inner.openSet, Φ.symm x ∈ frontier inner'.openSet)
    (hfo : ∀ x ∈ frontier outer.openSet, Φ.symm x ∈ frontier outer'.openSet)
    {P : ℝ → Space d} {a b : ℝ} (hP : B_IsArm D inner outer P a b) :
    B_IsArm D' inner' outer' (Φ.symm ∘ P) a b := by
  obtain ⟨⟨hab, hc⟩, hlen, hmaps, hends⟩ := hP
  refine ⟨⟨hab, ?_⟩, ?_, fun t ht => hband _ (hmaps ht), ?_⟩
  · have : D'.pt ∘ (Φ.symm ∘ P) = dilInv D D' Φ ∘ (D.pt ∘ P) := rfl
    rw [this]
    exact (continuous_dilInv hlam hΦ).comp_continuousOn hc
  · have h := len_dilate hΦ P a b
    have hc0 : ENNReal.ofReal lam ≠ 0 := ENNReal.ofReal_pos.mpr hlam |>.ne'
    by_contra hinf
    rw [not_lt, top_le_iff] at hinf
    rw [hinf, ENNReal.mul_top hc0] at h
    exact (h ▸ hlen).ne rfl
  · rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hfi _ h1, hfo _ h2⟩
    · exact Or.inr ⟨hfi _ h1, hfo _ h2⟩

/-- A `D'`-path, carried to `D`. -/
def pathDilate (hΦ : ∀ x y, D (Φ x, Φ y) = ENNReal.ofReal lam * D' (x, y)) {x y : D'.Space}
    (γ : Path x y) : Path (dilMap D D' Φ x) (dilMap D D' Φ y) :=
  γ.map (continuous_dilMap hΦ)

theorem pathLength_pathDilate (hΦ : ∀ x y, D (Φ x, Φ y) = ENNReal.ofReal lam * D' (x, y))
    {x y : D'.Space} (γ : Path x y) :
    pathLength (pathDilate hΦ γ) = ENNReal.ofReal lam * pathLength γ :=
  pathLength_map_of_edist_eq (edist_dilMap hΦ) _ γ

theorem pathLength_cast {X : Type*} [PseudoEMetricSpace X] {x y x' y' : X} (γ : Path x y)
    (hx : x' = x) (hy : y' = y) : pathLength (γ.cast hx hy) = pathLength γ := rfl

theorem ennreal_dilate_bound (hlam : 0 < lam) (C0 : ℝ≥0) (L A : ℝ≥0∞) {ε : ℝ} (hε : 0 < ε)
    (h : A ≤ (C0 : ℝ≥0∞) * L + ENNReal.ofReal (ε / lam)) :
    ENNReal.ofReal lam * A ≤ (C0 : ℝ≥0∞) * (ENNReal.ofReal lam * L) + ENNReal.ofReal ε := by
  calc ENNReal.ofReal lam * A
      ≤ ENNReal.ofReal lam * ((C0 : ℝ≥0∞) * L + ENNReal.ofReal (ε / lam)) := by gcongr
    _ = (C0 : ℝ≥0∞) * (ENNReal.ofReal lam * L) + ENNReal.ofReal lam * ENNReal.ofReal (ε / lam) := by
        rw [mul_add, mul_left_comm]
    _ = (C0 : ℝ≥0∞) * (ENNReal.ofReal lam * L) + ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul hlam.le]
        congr 2
        field_simp

/-- **S11's attachment event transports along a dilation.** -/
theorem s11_attachment_dilate (hlam : 0 < lam)
    (hΦ : ∀ x y, D (Φ x, Φ y) = ENNReal.ofReal lam * D' (x, y))
    {inner outer inner' outer' : RationalCube d} {K K' : Set (Space d)}
    {F F' : Finset (Fin d → ℚ)} {C0 : ℝ≥0}
    (hband : ∀ x ∈ B_band inner outer, Φ.symm x ∈ B_band inner' outer')
    (hfi : ∀ x ∈ frontier inner.openSet, Φ.symm x ∈ frontier inner'.openSet)
    (hfo : ∀ x ∈ frontier outer.openSet, Φ.symm x ∈ frontier outer'.openSet)
    (hK : ∀ x ∈ K', Φ x ∈ K)
    (hF : ∀ q' ∈ F', ∃ q ∈ F, Φ (ratPt q') = ratPt q)
    (hA : S11PrelimitAttachmentEvent D' inner' outer' K' F' C0) :
    S11PrelimitAttachmentEvent D inner outer K F C0 := by
  intro P a b hP ε hε
  have hP' := B_IsArm_dilate hlam hΦ hband hfi hfo hP
  obtain ⟨t, ht, q', hq', γ', hγK, hγlen⟩ := hA (Φ.symm ∘ P) a b hP' (ε / lam)
    (div_pos hε hlam)
  obtain ⟨q, hq, hΦq⟩ := hF q' hq'
  have e0 : D.pt (P t) = dilMap D D' Φ (D'.pt ((Φ.symm ∘ P) t)) := by
    simp only [dilMap, Function.comp, ExtMetric.val_pt, Equiv.apply_symm_apply]
  have e1 : D.pt (ratPt q) = dilMap D D' Φ (D'.pt (ratPt q')) := by
    simp only [dilMap, ExtMetric.val_pt, hΦq]
  refine ⟨t, ht, q, hq, (pathDilate hΦ γ').cast e0 e1, fun u => ?_, ?_⟩
  · exact hK _ (hγK u)
  · rw [pathLength_cast, pathLength_pathDilate, len_dilate hΦ P a b]
    exact ennreal_dilate_bound hlam C0 _ _ hε hγlen

/-- **S11's connector event transports along a dilation.** -/
theorem s11_connector_dilate (hlam : 0 < lam)
    (hΦ : ∀ x y, D (Φ x, Φ y) = ENNReal.ofReal lam * D' (x, y))
    {inner outer inner' outer' : RationalCube d} {K K' : Set (Space d)} {C0 : ℝ≥0}
    (hband : ∀ x ∈ B_band inner outer, Φ.symm x ∈ B_band inner' outer')
    (hfi : ∀ x ∈ frontier inner.openSet, Φ.symm x ∈ frontier inner'.openSet)
    (hfo : ∀ x ∈ frontier outer.openSet, Φ.symm x ∈ frontier outer'.openSet)
    (hK : ∀ x ∈ K', Φ x ∈ K)
    (hC : S11PrelimitConnectorEvent D' inner' outer' K' C0) :
    S11PrelimitConnectorEvent D inner outer K C0 := by
  intro P R a b c e hP hR ε hε
  have hP' := B_IsArm_dilate hlam hΦ hband hfi hfo hP
  have hR' := B_IsArm_dilate hlam hΦ hband hfi hfo hR
  obtain ⟨s, hs, t, ht, γ', hγK, hγlen⟩ := hC (Φ.symm ∘ P) (Φ.symm ∘ R) a b c e hP' hR'
    (ε / lam) (div_pos hε hlam)
  have e0 : D.pt (P s) = dilMap D D' Φ (D'.pt ((Φ.symm ∘ P) s)) := by
    simp only [dilMap, Function.comp, ExtMetric.val_pt, Equiv.apply_symm_apply]
  have e1 : D.pt (R t) = dilMap D D' Φ (D'.pt ((Φ.symm ∘ R) t)) := by
    simp only [dilMap, Function.comp, ExtMetric.val_pt, Equiv.apply_symm_apply]
  refine ⟨s, hs, t, ht, (pathDilate hΦ γ').cast e0 e1, fun u => hK _ (hγK u), ?_⟩
  rw [pathLength_cast, pathLength_pathDilate, len_dilate hΦ P a b, len_dilate hΦ R c e,
    ← mul_add]
  exact ennreal_dilate_bound hlam C0 _ _ hε hγlen

end Dilation

/-! ### The prelimit metric under `x ↦ r x + z` -/

open Assembly in
/-- **Exact covariance of the normalized prelimit metric.** -/
theorem contExtMetric_prelimit_affine (p : Parameters) (ε r : Scale) (z : Space p.d)
    (h : Distribution p.d) (x y : Space p.d) :
    contExtMetric (prelimitMetric p ε h) (r.1 • x + z, r.1 • y + z) =
      ENNReal.ofReal (r.1 * a p (divScale ε r) / a p ε) *
        contExtMetric (prelimitMetric p (divScale ε r) (HigherDimLQGMetric.affineComp r.1 z h))
          (x, y) := by
  rw [contExtMetric_apply, contExtMetric_apply, ofReal_prelimitMetric, ofReal_prelimitMetric]
  unfold normalizedLFPP
  rw [lfppDistance_affine p.ξ.1 p.ρ ε r h z 0 x y, neg_zero, HigherDimLQGMetric.addConst_zero,
    mul_zero, Real.exp_zero, mul_one]
  have ha := a_pos p ε
  have ha' := a_pos p (divScale ε r)
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),
    ← ENNReal.ofReal_mul (by have := r.2; positivity)]
  congr 2
  field_simp

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.s11_attachment_dilate
#print axioms PositiveQMetric.S11.s11_connector_dilate
#print axioms PositiveQMetric.S11.contExtMetric_prelimit_affine
