import PositiveQMetric.S14.Geometry
import PositiveQMetric.S14.PrefixComparison
import PositiveQMetric.Metric.Weighted

/-!
# A common bounded Weyl weight

SV-14.17, Proposition 13.8, paper text lines 3213–3225. All bounds concern
actual path lengths in the fixed working annulus; the shared scalar cancels.
-/
set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric.S14

/-- Bounds on a weight along a contained curve give bounds on the actual
weighted metric length, including infinite values. -/
theorem weighted_length_bounds {X : Type*} (D : ExtMetric X) (w : X → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x)
    {U : Set X} {m M : ℝ} (hlo : ∀ x ∈ U, m ≤ w x) (hhi : ∀ x ∈ U, w x ≤ M)
    {P : ℝ → X} {a b : ℝ} (hP : D.IsCurve P a b) (hU : MapsTo P (Icc a b) U) :
    ENNReal.ofReal m * D.len P a b ≤ (D.weighted w hw hpos).len P a b ∧
      (D.weighted w hw hpos).len P a b ≤ ENNReal.ofReal M * D.len P a b := by
  rw [D.len_weighted w hw hpos hP.2]
  exact ⟨HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength hP.1
      (fun t ht => hlo (P t) (hU ht)),
    HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
      (fun t ht => hhi (P t) (hU ht))⟩

/-- The lower weight bound controls an original length by its weighted length. -/
theorem original_length_le_weighted {X : Type*} (D : ExtMetric X) (w : X → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x)
    {U : Set X} {m : ℝ} (hm : 0 < m) (hlo : ∀ x ∈ U, m ≤ w x)
    {P : ℝ → X} {a b : ℝ} (hP : D.IsCurve P a b) (hU : MapsTo P (Icc a b) U) :
    D.len P a b ≤ ENNReal.ofReal (1/m) * (D.weighted w hw hpos).len P a b := by
  have hlower : ENNReal.ofReal m * D.len P a b ≤ (D.weighted w hw hpos).len P a b := by
    rw [D.len_weighted w hw hpos hP.2]
    exact HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength hP.1
      (fun t ht => hlo (P t) (hU ht))
  have h := mul_le_mul' (le_rfl : ENNReal.ofReal (1/m) ≤ ENNReal.ofReal (1/m)) hlower
  simpa only [← mul_assoc, ← ENNReal.ofReal_mul (one_div_pos.mpr hm).le,
    one_div_mul_cancel hm.ne', ENNReal.ofReal_one, one_mul] using h

/-- Positive continuous weighting preserves precisely the original finite
arm class. This adapter preserves the actual curve and its ambient continuity. -/
def RectArm.unweight {d : ℕ} (D : ExtMetric (Fin d → ℝ)) (w : (Fin d → ℝ) → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x)
    {z : Fin d → ℝ} {r : ℝ} (P : RectArm (D.weighted w hw hpos) z r) :
    RectArm D z r where
  duration := P.duration
  duration_pos := P.duration_pos
  curve := P.curve
  metric_curve := ⟨P.metric_curve.1,
    ((D.rectifiable_weighted_iff w hw hpos P.metric_curve.1).mp
      ⟨P.metric_curve.2, P.finite_length.ne⟩).1⟩
  euclidean_continuous := P.euclidean_continuous
  contained := P.contained
  inner := P.inner
  outer := P.outer
  finite_length := lt_top_iff_ne_top.mpr
    (((D.rectifiable_weighted_iff w hw hpos P.metric_curve.1).mp
      ⟨P.metric_curve.2, P.finite_length.ne⟩).2)

/-- A finite actual connector remains the same actual path after weighting;
only its cost changes. -/
theorem ActualConnector.weighted {d : ℕ} {E : ExtMetric (Fin d → ℝ)}
    (w : (Fin d → ℝ) → ℝ) (hw : Continuous (w ∘ E.val))
    (hpos : ∀ x, 0 < w x) {z u v : Fin d → ℝ} {r M : ℝ} {cost : ℝ≥0∞}
    (h : ActualConnector E z r u v cost) (hcost : cost ≠ ∞)
    (hhi : ∀ x ∈ workingAnnulus z r, w x ≤ M) :
    ActualConnector (E.weighted w hw hpos) z r u v (ENNReal.ofReal M * cost) := by
  obtain ⟨σ,a,b,hσ,h0,h1,hV,hlen⟩ := h
  have hfin : E.len σ a b ≠ ∞ := ne_top_of_le_ne_top hcost hlen
  refine ⟨σ,a,b,⟨hσ.1,E.continuousOn_weighted_of_len_ne_top w hw hpos
    hσ.1 hσ.2 hfin⟩,h0,h1,hV,?_⟩
  exact (weighted_length_bounds E w hw hpos (m := 0)
    (fun x _ => (hpos x).le) hhi hσ hV).2.trans (mul_le_mul' le_rfl hlen)

/-- The two metric lengths acquire the same factor `M/m`. The arm contacts,
the connecting path and the determining annulus are unchanged. -/
theorem mixedArmConnectors_of_bounded_common_weight {d : ℕ}
    (D E : ExtMetric (Fin d → ℝ)) (w : (Fin d → ℝ) → ℝ)
    (hwD : Continuous (w ∘ D.val)) (hwE : Continuous (w ∘ E.val))
    (hpos : ∀ x, 0 < w x) {successful : (Fin d → ℝ) → ℝ → Prop}
    {ε A m M : ℝ} (_hε : 0 ≤ ε) (_hA : 0 ≤ A) (hm : 0 < m)
    (hr : ∀ z r, successful z r → 0 < r)
    (hlo : ∀ z r, successful z r → ∀ x ∈ workingAnnulus z r, m ≤ w x)
    (hhi : ∀ z r, successful z r → ∀ x ∈ workingAnnulus z r, w x ≤ M)
    (h : MixedArmConnectors D E successful ε A) :
    MixedArmConnectors (D.weighted w hwD hpos) (E.weighted w hwE hpos)
      successful (M/m*ε) (M/m*A) := by
  intro z r hs AD AE
  let PD := AD.unweight D w hwD hpos
  let PE := AE.unweight E w hwE hpos
  obtain ⟨u,hu,v,hv,hconn⟩ := h z r hs PD PE
  have hband : testBand z r ⊆ workingAnnulus z r := by
    intro x hx
    exact ⟨by linarith [hx.1,hr z r hs],by linarith [hx.2,hr z r hs]⟩
  have hDlen := original_length_le_weighted D w hwD hpos hm (hlo z r hs)
    PD.metric_curve (fun t ht => hband (PD.contained ht))
  have hElen := original_length_le_weighted E w hwE hpos hm (hlo z r hs)
    PE.metric_curve (fun t ht => hband (PE.contained ht))
  have hM : 0 ≤ M := (hpos (AD.curve 0)).le.trans
    (hhi z r hs _ (hband (AD.contained ⟨le_rfl,AD.duration_pos.le⟩)))
  have hcost : ENNReal.ofReal ε * E.len PE.curve 0 PE.duration +
      ENNReal.ofReal A * D.len PD.curve 0 PD.duration ≠ ∞ := by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top PE.finite_length.ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top PD.finite_length.ne⟩
  have hwconn := hconn.weighted w hwE hpos hcost (hhi z r hs)
  refine ⟨u,hu,v,hv,?_⟩
  obtain ⟨σ,a,b,hσ,h0,h1,hV,hlen⟩ := hwconn
  refine ⟨σ,a,b,hσ,h0,h1,hV,hlen.trans ?_⟩
  have hbound := mul_le_mul' (le_rfl : ENNReal.ofReal M ≤ ENNReal.ofReal M)
    (add_le_add (mul_le_mul' (le_rfl : ENNReal.ofReal ε ≤ _) hElen)
      (mul_le_mul' (le_rfl : ENNReal.ofReal A ≤ _) hDlen))
  have hcoeff (c : ℝ) : ENNReal.ofReal (M/m*c) =
      ENNReal.ofReal M * (ENNReal.ofReal c * ENNReal.ofReal (1/m)) := by
    rw [div_eq_mul_inv,ENNReal.ofReal_mul (mul_nonneg hM (inv_nonneg.mpr hm.le)),
      ENNReal.ofReal_mul hM,one_div]
    ac_rfl
  rw [hcoeff ε,hcoeff A]
  simpa only [PD,PE,RectArm.unweight,mul_add,mul_comm,mul_left_comm,mul_assoc] using hbound

/-- The same bounded common weight preserves nonsingular menu seeds, with
the same coefficient as the mixed connector estimate. -/
theorem armSeeds_of_bounded_common_weight {d : ℕ}
    (D E : ExtMetric (Fin d → ℝ)) (hEL : E.IsLength) (w : (Fin d → ℝ) → ℝ)
    (hwD : Continuous (w ∘ D.val)) (hwE : Continuous (w ∘ E.val))
    (hpos : ∀ x, 0 < w x) {successful : (Fin d → ℝ) → ℝ → Prop}
    {A C m M : ℝ} (hm : 0 < m)
    (hr : ∀ z r, successful z r → 0 < r)
    (hlo : ∀ z r, successful z r → ∀ x ∈ workingAnnulus z r, m ≤ w x)
    (hhi : ∀ z r, successful z r → ∀ x ∈ workingAnnulus z r, w x ≤ M)
    (h : ArmSeeds D E successful A C) :
    ArmSeeds (D.weighted w hwD hpos) (E.weighted w hwE hpos)
      successful (M/m*A) C := by
  intro z r hs AD
  let PD := AD.unweight D w hwD hpos
  obtain ⟨q,hq,hqz,u,hu,hconn⟩ := h z r hs PD
  have hband : testBand z r ⊆ workingAnnulus z r := by
    intro x hx
    exact ⟨by linarith [hx.1,hr z r hs],by linarith [hx.2,hr z r hs]⟩
  have hDlen := original_length_le_weighted D w hwD hpos hm (hlo z r hs)
    PD.metric_curve (fun t ht => hband (PD.contained ht))
  have hM : 0 ≤ M := (hpos (AD.curve 0)).le.trans
    (hhi z r hs _ (hband (AD.contained ⟨le_rfl,AD.duration_pos.le⟩)))
  have hcost : ENNReal.ofReal A * D.len PD.curve 0 PD.duration ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top PD.finite_length.ne
  obtain ⟨σ,a,b,hσ,h0,h1,hV,hlen⟩ := hconn.weighted w hwE hpos hcost (hhi z r hs)
  refine ⟨q,(E.nonsingular_weighted_iff hEL w hwE hpos q).mpr hq,hqz,u,hu,
    σ,a,b,hσ,h0,h1,hV,hlen.trans ?_⟩
  have hbound := mul_le_mul' (le_rfl : ENNReal.ofReal M ≤ ENNReal.ofReal M)
    (mul_le_mul' (le_rfl : ENNReal.ofReal A ≤ _) hDlen)
  have hcoeff : ENNReal.ofReal (M/m*A) =
      ENNReal.ofReal M * (ENNReal.ofReal A * ENNReal.ofReal (1/m)) := by
    rw [div_eq_mul_inv,ENNReal.ofReal_mul (mul_nonneg hM (inv_nonneg.mpr hm.le)),
      ENNReal.ofReal_mul hM,one_div]
    ac_rfl
  rw [hcoeff]
  simpa only [PD,RectArm.unweight,mul_comm,mul_left_comm,mul_assoc] using hbound

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.weighted_length_bounds
#print axioms PositiveQMetric.S14.original_length_le_weighted
#print axioms PositiveQMetric.S14.ActualConnector.weighted
#print axioms PositiveQMetric.S14.mixedArmConnectors_of_bounded_common_weight
#print axioms PositiveQMetric.S14.armSeeds_of_bounded_common_weight
