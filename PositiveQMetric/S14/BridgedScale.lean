import PositiveQMetric.S14.BridgedRational

/-!
# PR-SV-14 round 6: mixed success is invariant under a common positive scaling

ASM-5's finding A1 (PR-SV-14's F13): the fine-edge labels of the pinned limit metric all carry
the shared pin factor `e^{-ξπ}`, so they are not independent. The repair is to run SV-14.11–14
for the pin-free metrics `e^{ξπ}·D`, `e^{ξπ}·E` (whose labels are the pin-free factors `F_b`)
and to come back: SV-14.14's mixed success (`MixedSuccess`) compares lengths of the two metrics
linearly, so it is invariant when both metrics are multiplied by the same positive number.

* `ExtMetric.scaleR`, `LSCMetric.scaleR`: `l·D` for `l > 0`;
* curves, lengths (`len_scaleR`), arms (`RectArm.scaleR`, `RectArm.ofScaleR`), connectors and
  nonsingularity transfer;
* `MixedSuccess.scaleR`, `mixedSuccess_of_scaleR`;
* `FullMixedEventBoundOn.of_scaleR`: SV-14.14's event bound for a common random positive
  scaling of both metrics gives it for the metrics themselves.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

namespace ExtMetric

variable {α : Type*}

/-- The metric `l·D`, for `l > 0`. -/
def scaleR (D : ExtMetric α) {l : ℝ} (hl : 0 < l) : ExtMetric α where
  dist q := ENNReal.ofReal l * D q
  isExtMetric := by
    refine ⟨fun x => by simp, fun x y h => ?_, fun x y => ?_, fun x y z => ?_⟩
    · rcases mul_eq_zero.mp h with h0 | h0
      · exact absurd h0 (ENNReal.ofReal_pos.mpr hl).ne'
      · exact (D.eq_zero_iff x y).mp h0
    · show ENNReal.ofReal l * D (x, y) = ENNReal.ofReal l * D (y, x)
      rw [D.comm]
    · show ENNReal.ofReal l * D (x, z) ≤ ENNReal.ofReal l * D (x, y) + ENNReal.ofReal l * D (y, z)
      rw [← mul_add]
      gcongr
      exact D.triangle x y z

theorem scaleR_apply (D : ExtMetric α) {l : ℝ} (hl : 0 < l) (q : α × α) :
    D.scaleR hl q = ENNReal.ofReal l * D q := rfl

theorem scaleR_scaleR_inv (D : ExtMetric α) {l : ℝ} (hl : 0 < l) :
    (D.scaleR hl).scaleR (inv_pos.mpr hl) = D := by
  ext q
  rw [scaleR_apply, scaleR_apply, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hl).le,
    inv_mul_cancel₀ hl.ne', ENNReal.ofReal_one, one_mul]

/-- The identity `D.Space → (l·D).Space` is `l`-Lipschitz. -/
theorem lipschitz_toScaleR (D : ExtMetric α) {l : ℝ} (hl : 0 < l) :
    LipschitzWith (Real.toNNReal l) (fun x : D.Space => (D.scaleR hl).pt (D.val x)) :=
  fun _ _ => le_of_eq rfl

/-- The identity `(l·D).Space → D.Space` is `l⁻¹`-Lipschitz. -/
theorem lipschitz_ofScaleR (D : ExtMetric α) {l : ℝ} (hl : 0 < l) :
    LipschitzWith (Real.toNNReal l⁻¹) (fun x : (D.scaleR hl).Space => D.pt ((D.scaleR hl).val x)) := by
  intro x y
  change D (x, y) ≤ ENNReal.ofReal l⁻¹ * (ENNReal.ofReal l * D (x, y))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hl).le, inv_mul_cancel₀ hl.ne',
    ENNReal.ofReal_one, one_mul]

theorem isCurve_scaleR {D : ExtMetric α} {l : ℝ} (hl : 0 < l) {P : ℝ → α} {a b : ℝ}
    (h : D.IsCurve P a b) : (D.scaleR hl).IsCurve P a b :=
  ⟨h.1, (lipschitz_toScaleR D hl).continuous.comp_continuousOn h.2⟩

theorem isCurve_of_scaleR {D : ExtMetric α} {l : ℝ} (hl : 0 < l) {P : ℝ → α} {a b : ℝ}
    (h : (D.scaleR hl).IsCurve P a b) : D.IsCurve P a b :=
  ⟨h.1, (lipschitz_ofScaleR D hl).continuous.comp_continuousOn h.2⟩

/-- Lengths scale linearly. -/
theorem len_scaleR (D : ExtMetric α) {l : ℝ} (hl : 0 < l) (P : ℝ → α) (a b : ℝ) :
    (D.scaleR hl).len P a b = ENNReal.ofReal l * D.len P a b := by
  have h1 : (D.scaleR hl).len P a b ≤ ENNReal.ofReal l * D.len P a b := by
    have := ((lipschitz_toScaleR D hl).lipschitzOnWith (s := univ)).comp_eVariationOn_le
      (g := D.pt ∘ P) (s := Icc a b) (mapsTo_univ _ _)
    exact this
  have h2 : D.len P a b ≤ ENNReal.ofReal l⁻¹ * (D.scaleR hl).len P a b := by
    have := ((lipschitz_ofScaleR D hl).lipschitzOnWith (s := univ)).comp_eVariationOn_le
      (g := (D.scaleR hl).pt ∘ P) (s := Icc a b) (mapsTo_univ _ _)
    exact this
  refine le_antisymm h1 ?_
  calc ENNReal.ofReal l * D.len P a b
      ≤ ENNReal.ofReal l * (ENNReal.ofReal l⁻¹ * (D.scaleR hl).len P a b) := by gcongr
    _ = (D.scaleR hl).len P a b := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hl.le, mul_inv_cancel₀ hl.ne', ENNReal.ofReal_one,
          one_mul]

theorem nonsingular_scaleR {D : ExtMetric α} {l : ℝ} (hl : 0 < l) {x : α}
    (h : D.Nonsingular x) : (D.scaleR hl).Nonsingular x := by
  obtain ⟨y, hyx, hy⟩ := h
  exact ⟨y, hyx, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hy⟩

theorem continuous_val_scaleR [TopologicalSpace α] {D : ExtMetric α} {l : ℝ} (hl : 0 < l)
    (h : Continuous D.val) : Continuous (D.scaleR hl).val :=
  h.comp (lipschitz_ofScaleR D hl).continuous

end ExtMetric

namespace LSCMetric

variable {α : Type*} [TopologicalSpace α]

/-- The lower semicontinuous metric `l·D`, for `l > 0`. -/
def scaleR (M : LSCMetric α) {l : ℝ} (hl : 0 < l) : LSCMetric α :=
  ⟨fun q => ENNReal.ofReal l * M q, (M.toExtMetric.scaleR hl).isExtMetric,
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous M.2.2
      fun a b hab => by
        show ENNReal.ofReal l * a ≤ ENNReal.ofReal l * b
        gcongr⟩

theorem toExtMetric_scaleR (M : LSCMetric α) {l : ℝ} (hl : 0 < l) :
    (M.scaleR hl).toExtMetric = M.toExtMetric.scaleR hl := rfl

end LSCMetric

namespace S14

variable {d : ℕ}

/-- An arm of `D` is an arm of `l·D`. -/
def RectArm.scaleR {D : ExtMetric (Fin d → ℝ)} {z : Fin d → ℝ} {r : ℝ} (A : RectArm D z r)
    {l : ℝ} (hl : 0 < l) : RectArm (D.scaleR hl) z r where
  duration := A.duration
  duration_pos := A.duration_pos
  curve := A.curve
  metric_curve := ExtMetric.isCurve_scaleR hl A.metric_curve
  euclidean_continuous := A.euclidean_continuous
  contained := A.contained
  inner := A.inner
  outer := A.outer
  finite_length := by
    rw [ExtMetric.len_scaleR]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top A.finite_length

/-- An arm of `l·D` is an arm of `D`. -/
def RectArm.ofScaleR {D : ExtMetric (Fin d → ℝ)} {z : Fin d → ℝ} {r : ℝ} {l : ℝ} {hl : 0 < l}
    (A : RectArm (D.scaleR hl) z r) : RectArm D z r where
  duration := A.duration
  duration_pos := A.duration_pos
  curve := A.curve
  metric_curve := ExtMetric.isCurve_of_scaleR hl A.metric_curve
  euclidean_continuous := A.euclidean_continuous
  contained := A.contained
  inner := A.inner
  outer := A.outer
  finite_length := by
    have h := A.finite_length
    rw [ExtMetric.len_scaleR] at h
    rw [lt_top_iff_ne_top]
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hl).ne'] at h
    exact lt_irrefl _ h

theorem ActualConnector.scaleR {E : ExtMetric (Fin d → ℝ)} {z u v : Fin d → ℝ} {r : ℝ}
    {c : ℝ≥0∞} (h : ActualConnector E z r u v c) {l : ℝ} (hl : 0 < l) :
    ActualConnector (E.scaleR hl) z r u v (ENNReal.ofReal l * c) := by
  obtain ⟨σ, a, b, hσ, h0, h1, hV, hlen⟩ := h
  refine ⟨σ, a, b, ExtMetric.isCurve_scaleR hl hσ, h0, h1, hV, ?_⟩
  rw [ExtMetric.len_scaleR]
  gcongr

/-- **Mixed success is invariant under a common positive scaling** (one direction). -/
theorem MixedSuccess.scaleR {D E : ExtMetric (Fin d → ℝ)} {ε A C : ℝ} {z : Fin d → ℝ} {r : ℝ}
    (h : MixedSuccess D E ε A C z r) {l : ℝ} (hl : 0 < l) :
    MixedSuccess (D.scaleR hl) (E.scaleR hl) ε A C z r := by
  refine ⟨fun AD AE => ?_, fun AD => ?_⟩
  · obtain ⟨u, hu, v, hv, hc⟩ := h.1 AD.ofScaleR AE.ofScaleR
    refine ⟨u, hu, v, hv, (hc.scaleR hl).mono_cost (le_of_eq ?_)⟩
    change ENNReal.ofReal l * (ENNReal.ofReal ε * E.len AE.curve 0 AE.duration +
        ENNReal.ofReal A * D.len AD.curve 0 AD.duration) =
      ENNReal.ofReal ε * (E.scaleR hl).len AE.curve 0 AE.duration +
        ENNReal.ofReal A * (D.scaleR hl).len AD.curve 0 AD.duration
    rw [ExtMetric.len_scaleR, ExtMetric.len_scaleR]
    ring
  · obtain ⟨q, hq, hqz, u, hu, hc⟩ := h.2 AD.ofScaleR
    refine ⟨q, ExtMetric.nonsingular_scaleR hl hq, hqz, u, hu,
      (hc.scaleR hl).mono_cost (le_of_eq ?_)⟩
    change ENNReal.ofReal l * (ENNReal.ofReal A * D.len AD.curve 0 AD.duration) =
      ENNReal.ofReal A * (D.scaleR hl).len AD.curve 0 AD.duration
    rw [ExtMetric.len_scaleR]
    ring

/-- **Mixed success is invariant under a common positive scaling** (the converse). -/
theorem mixedSuccess_of_scaleR {D E : ExtMetric (Fin d → ℝ)} {ε A C : ℝ} {z : Fin d → ℝ}
    {r : ℝ} {l : ℝ} (hl : 0 < l) (h : MixedSuccess (D.scaleR hl) (E.scaleR hl) ε A C z r) :
    MixedSuccess D E ε A C z r := by
  have h' := h.scaleR (inv_pos.mpr hl)
  rwa [ExtMetric.scaleR_scaleR_inv, ExtMetric.scaleR_scaleR_inv] at h'

/-- **SV-14.14's event bound comes back from a common random positive scaling.** -/
theorem FullMixedEventBoundOn.of_scaleR {Ω : Type*} [MeasurableSpace Ω]
    {A : (Fin d → ℝ) → ℝ → Prop} {P : Measure Ω} {D E : Ω → LSCMetric (Fin d → ℝ)}
    {R : ℝ → ℝ} (l : Ω → ℝ) (hl : ∀ ω, 0 < l ω)
    (h : FullMixedEventBoundOn A P (fun ω => (D ω).scaleR (hl ω))
      (fun ω => (E ω).scaleR (hl ω)) R) :
    FullMixedEventBoundOn A P D E R := by
  intro ε p₀ hε hp₀
  obtain ⟨K, hK, hev⟩ := h ε p₀ hε hp₀
  refine ⟨K, hK, fun z r hA hr => ?_⟩
  obtain ⟨ev, hP, hS⟩ := hev z r hA hr
  exact ⟨ev, hP, fun ω hω => mixedSuccess_of_scaleR (hl ω) (hS ω hω)⟩

end S14

end PositiveQMetric

#print axioms PositiveQMetric.ExtMetric.len_scaleR
#print axioms PositiveQMetric.S14.MixedSuccess.scaleR
#print axioms PositiveQMetric.S14.FullMixedEventBoundOn.of_scaleR
