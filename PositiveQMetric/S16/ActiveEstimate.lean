import PositiveQMetric.Metric.Weighted

/-!
# The analytic estimate after actual ordered cut contacts

This file proves the analytic implication in blueprint SV-16.14, in the proof of
Proposition 13.19 (§13.6, text lines 3662–3671). It uses an actual shortcut curve
with its endpoints, local range, finite original length, and the cost furnished
by the two cut accesses and tree route. Constructing those accesses and that
curve is the geometric obligation of SV-16.12 and is not asserted here.

All lengths use the metric's own `Space`, through the shared `ExtMetric` API.
-/

namespace PositiveQMetric

open Set
open scoped ENNReal

/-- SV-16.14, analytic implication only: an actual local shortcut with the
cut-route cost bound beats the original interval by ratio strictly below `c₁`.
The theorem retains the original parameter interval and actual path witness. -/
theorem s16_active_estimate_of_ordered_contact_cost
    {X : Type*} (D E : ExtMetric X) (w : X → ℝ) (U : Set X)
    (P Q : ℝ → X) (s t q₀ q₁ : ℝ)
    (lam a' b B δ ℓ ηcut cprime c₁ : ℝ)
    (hP : D.IsCurve P s t) (hPU : MapsTo P (Icc s t) U)
    (hPfinite : D.weightedLen w P s t ≠ ∞)
    (hQ : E.IsCurve Q q₀ q₁) (hQU : MapsTo Q (Icc q₀ q₁) U)
    (hQfinite : E.len Q q₀ q₁ ≠ ∞)
    (hQleft : Q q₀ = P s) (hQright : Q q₁ = P t)
    (hlam : 0 < lam) (ha' : 0 < a') (_hb : 0 < b)
    (hbsmall : b < lam * a')
    (hw : ∀ u ∈ Icc s t, lam ≤ w (P u))
    (hendpoints : ENNReal.ofReal a' < D (P s, P t))
    (hcprime : 0 < cprime) (hc₁ : cprime < c₁)
    (hslack : 2 * B * δ + lam * (ℓ + 2 * ηcut) < cprime * lam * a')
    (hQcost : E.weightedLen w Q q₀ q₁ <
      ENNReal.ofReal (2 * B * δ + lam * (ℓ + 2 * ηcut))) :
    s < t ∧ MapsTo P (Icc s t) U ∧
      ENNReal.ofReal b < D.weightedLen w P s t ∧ D.weightedLen w P s t ≠ ∞ ∧
      ∃ R : ℝ → X, E.IsCurve R q₀ q₁ ∧ MapsTo R (Icc q₀ q₁) U ∧
        E.len R q₀ q₁ ≠ ∞ ∧ R q₀ = P s ∧ R q₁ = P t ∧
        E.weightedLen w R q₀ q₁ <
          ENNReal.ofReal c₁ * D.weightedLen w P s t := by
  have hst : s < t := by
    apply lt_of_le_of_ne hP.1
    intro heq
    rw [heq, D.self] at hendpoints
    exact (not_lt_of_ge bot_le) hendpoints
  have hweighted : ENNReal.ofReal lam * D.len P s t ≤ D.weightedLen w P s t :=
    HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength hP.1 hw
  have hlower : ENNReal.ofReal (lam * a') < D.weightedLen w P s t := by
    rw [ENNReal.ofReal_mul hlam.le]
    exact (ENNReal.mul_lt_mul_right
      (ne_of_gt (ENNReal.ofReal_pos.mpr hlam)) ENNReal.ofReal_ne_top hendpoints).trans_le
      ((mul_le_mul' le_rfl (D.le_len P hP.1)).trans hweighted)
  have hthreshold : ENNReal.ofReal b < D.weightedLen w P s t :=
    ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hlam ha')).mpr hbsmall).trans hlower
  have hprimepos : 0 < cprime * lam * a' := mul_pos (mul_pos hcprime hlam) ha'
  have hroute : E.weightedLen w Q q₀ q₁ <
      ENNReal.ofReal c₁ * D.weightedLen w P s t := by
    calc
      E.weightedLen w Q q₀ q₁ <
          ENNReal.ofReal (2 * B * δ + lam * (ℓ + 2 * ηcut)) := hQcost
      _ < ENNReal.ofReal (cprime * lam * a') :=
        (ENNReal.ofReal_lt_ofReal_iff hprimepos).mpr hslack
      _ = ENNReal.ofReal cprime * ENNReal.ofReal (lam * a') := by
        rw [mul_assoc, ENNReal.ofReal_mul hcprime.le]
      _ ≤ ENNReal.ofReal c₁ * D.weightedLen w P s t :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hc₁.le) hlower.le
  exact ⟨hst, hPU, hthreshold, hPfinite, Q, hQ, hQU, hQfinite, hQleft, hQright, hroute⟩

end PositiveQMetric
