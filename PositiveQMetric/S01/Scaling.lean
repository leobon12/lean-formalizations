import PositiveQMetric.Metric.Internal
import PositiveQMetric.Metric.Weighted

/-!
# Positive scalars and actual arclength distances

SV-01.2; paper §1, text lines 88–96 and (1.3), lines 125–127.
The length, internal metric, and raw weighted distance are V-0's actual
partition/arclength operations. Scaling a metric does not first internalize it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry HigherDimLQGMetric

namespace PositiveQMetric.ExtMetric
variable {α : Type*}

/-- Literal multiplication of the original distance by a positive finite scalar. -/
def scale (D : ExtMetric α) (c : ℝ) (hc : 0 < c) : ExtMetric α where
  dist p := ENNReal.ofReal c * D p
  isExtMetric := by
    refine ⟨fun x => by simp, ?_,
      fun x y => congrArg (fun r => ENNReal.ofReal c * r) (D.comm x y), ?_⟩
    · intro x y h
      exact (D.eq_zero_iff x y).mp
        ((mul_eq_zero.mp h).resolve_left (ENNReal.ofReal_pos.mpr hc).ne')
    · intro x y z
      exact (mul_le_mul' le_rfl (D.triangle x y z)).trans_eq (mul_add _ _ _)

@[simp] theorem scale_apply (D : ExtMetric α) (c : ℝ) (hc : 0 < c) (p : α × α) :
    D.scale c hc p = ENNReal.ofReal c * D p := rfl

/-- Identity on the points, between the two distinct distance topologies. -/
def scaleEquiv (D : ExtMetric α) (c : ℝ) (hc : 0 < c) : D.Space ≃ (D.scale c hc).Space :=
  { toFun := fun x => (D.scale c hc).pt (D.val x)
    invFun := fun x => D.pt ((D.scale c hc).val x)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem scaleEquiv_lipschitz (D : ExtMetric α) (c : ℝ) (hc : 0 < c) :
    LipschitzWith (Real.toNNReal c) (D.scaleEquiv c hc) := by
  intro x y
  exact le_rfl

theorem scaleEquiv_symm_lipschitz (D : ExtMetric α) (c : ℝ) (hc : 0 < c) :
    LipschitzWith (Real.toNNReal c⁻¹) (D.scaleEquiv c hc).symm := by
  intro x y
  change D ((D.scale c hc).val x, (D.scale c hc).val y) ≤ ENNReal.ofReal c⁻¹ *
    (ENNReal.ofReal c * D ((D.scale c hc).val x, (D.scale c hc).val y))
  rw [ENNReal.ofReal_inv_of_pos hc,
    ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]

theorem continuousOn_scale_iff (D : ExtMetric α) (c : ℝ) (hc : 0 < c)
    (P : ℝ → α) (S : Set ℝ) :
    ContinuousOn ((D.scale c hc).pt ∘ P) S ↔ ContinuousOn (D.pt ∘ P) S :=
  ⟨fun h => (D.scaleEquiv_symm_lipschitz c hc).continuous.comp_continuousOn h,
    fun h => (D.scaleEquiv_lipschitz c hc).continuous.comp_continuousOn h⟩

/-- Every partition sum, hence its supremum, scales by the same scalar. -/
theorem len_scale (D : ExtMetric α) (c : ℝ) (hc : 0 < c)
    (P : ℝ → α) (a b : ℝ) :
    (D.scale c hc).len P a b = ENNReal.ofReal c * D.len P a b :=
  curveLength_comp_of_edist_eq (f := D.scaleEquiv c hc) (fun _ _ => rfl) _ _ _

/-- Scaling commutes with the actual internal metric, including empty infima. -/
theorem internal_scale (D : ExtMetric α) (c : ℝ) (hc : 0 < c)
    (U : Set α) (p : U × U) :
    (D.scale c hc).internal U p = ENNReal.ofReal c * D.internal U p := by
  have h := internalEDist_image_of_edist_eq (D.scaleEquiv c hc)
    (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top (fun _ _ => rfl)
    (D.pt '' U) (D.pt p.1) (D.pt p.2)
  have himage : D.scaleEquiv c hc '' (D.pt '' U) = (D.scale c hc).pt '' U := by
    rw [← image_comp]
    rfl
  rw [himage] at h
  exact h

/-- Scaling the distance scales the arclength measure in the raw weighted cost. -/
theorem weightedLen_scale (D : ExtMetric α) (c : ℝ) (hc : 0 < c)
    (w : α → ℝ) (P : ℝ → α) (a b : ℝ) :
    (D.scale c hc).weightedLen w P a b = ENNReal.ofReal c * D.weightedLen w P a b := by
  change partitionSup (fun u v => infAlong w P u v * (D.scale c hc).len P u v) a b =
    ENNReal.ofReal c * partitionSup (fun u v => infAlong w P u v * D.len P u v) a b
  simp_rw [D.len_scale c hc]
  rw [← partitionSup_const_mul]
  congr 1
  funext u v
  ac_rfl

/-- Raw weighted distance is exactly the infimum of V-0's weighted path costs. -/
theorem weightedDistOn_eq_iInf_weightedLen (D : ExtMetric α) (w : α → ℝ)
    (U : Set α) (x y : α) :
    D.weightedDistOn w U (x, y) =
      ⨅ (P : ℝ → α) (_ : ContinuousOn (D.pt ∘ P) (Icc 0 1))
        (_ : P 0 = x) (_ : P 1 = y) (_ : MapsTo P (Icc 0 1) U),
        D.weightedLen w P 0 1 := by
  unfold weightedDistOn weylDistOn
  have himage : D.pt '' U = {z : D.Space | D.val z ∈ U} := by
    ext z
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hz => ⟨D.val z, hz, rfl⟩⟩
  rw [himage]
  rfl

/-- Constant positive metric scaling commutes with raw Weyl weighting. The
weight need not be continuous for this algebraic identity. -/
theorem weightedDistOn_scale (D : ExtMetric α) (c : ℝ) (hc : 0 < c)
    (w : α → ℝ) (U : Set α) (x y : α) :
    (D.scale c hc).weightedDistOn w U (x, y) =
      ENNReal.ofReal c * D.weightedDistOn w U (x, y) := by
  rw [(D.scale c hc).weightedDistOn_eq_iInf_weightedLen,
    D.weightedDistOn_eq_iInf_weightedLen]
  simp_rw [D.continuousOn_scale_iff c hc, D.weightedLen_scale c hc,
    ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]

#print axioms len_scale
#print axioms internal_scale
#print axioms weightedLen_scale
#print axioms weightedDistOn_scale

end PositiveQMetric.ExtMetric
