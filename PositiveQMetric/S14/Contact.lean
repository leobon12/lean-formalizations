import PositiveQMetric.S14.ShellCharge
import PositiveQMetric.S14.ContactAverage

/-!
# One actual arm contact for all mesh scales

SV-14.6–8, Lemma 13.5, displays (13.4)–(13.5), paper text lines
2929–2974. This assembly chooses the first-hit section once, proves the
shell estimate on that section at every scale, and only then uses Tonelli.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
attribute [local instance] Measure.Subtype.measureSpace

namespace PositiveQMetric.S14

/-- SV-14.8 in its geometric form: a single actual point of the arm pays
all charge scales. No per-scale choice of a contact is used. -/
theorem exists_actual_contact_summable_charges {d : ℕ} (hd : 0 < d)
    (D : ExtMetric (Fin d → ℝ)) {z : Fin d → ℝ} {r : ℝ}
    (arm : RectArm D z r) (hr : 0 < r) (L₀ : ℕ)
    (ρ B : ℕ → ℝ) (U L : ℕ → (Fin d → ℝ) → ℝ)
    (hρ : ∀ k, 0 < ρ (L₀+k) ∧ ρ (L₀+k) ≤ r/32)
    (hB : ∀ k, 0 ≤ B (L₀+k))
    (hU : ∀ k i, 0 ≤ U (L₀+k) (meshCenter z (ρ (L₀+k)) i))
    (hcharge : ∀ k i, U (L₀+k) (meshCenter z (ρ (L₀+k)) i) ≤
      B (L₀+k) * L (L₀+k) (meshCenter z (ρ (L₀+k)) i))
    (hlower : ∀ (k : ℕ) (i : Fin d → ℤ) (P : ℝ → Fin d → ℝ) (a b : ℝ),
      D.IsCurve P a b → ContinuousOn P (Icc a b) → D.len P a b < ∞ →
      ‖P a - meshCenter z (ρ (L₀+k)) i‖ = ρ (L₀+k) →
      ‖P b - meshCenter z (ρ (L₀+k)) i‖ = 2*ρ (L₀+k) →
      MapsTo P (Icc a b) (testBand (meshCenter z (ρ (L₀+k)) i) (ρ (L₀+k))) →
      ENNReal.ofReal (L (L₀+k) (meshCenter z (ρ (L₀+k)) i)) ≤ D.len P a b)
    (harc : ∀ a ∈ Icc (0 : ℝ) arm.duration, ∀ b ∈ Icc (0 : ℝ) arm.duration,
      a ≤ b → D.len arm.curve a b = ENNReal.ofReal (b-a))
    (hsum : Summable (fun k => ρ (L₀+k) * B (L₀+k))) :
    ∃ t ∈ Icc (0 : ℝ) arm.duration,
      Summable (fun k => U (L₀+k) (cellCenter z (ρ (L₀+k)) (arm.curve t))) ∧
      (∑' k, U (L₀+k) (cellCenter z (ρ (L₀+k)) (arm.curve t))) ≤
        (2 * (5 : ℝ)^d * arm.duration / (r/2)) *
          ∑' k, ρ (L₀+k) * B (L₀+k) := by
  obtain ⟨j, e, τ, he, _, hend, _, _, hτ, hx, _⟩ :=
    exists_coordinate_firstHit_section hd hr arm.duration_pos arm.euclidean_continuous
      arm.inner arm.outer
  have hend' : e * (arm.curve arm.duration j-z j) = 2*r := by
    have hnorm := norm_le_pi_norm (arm.curve arm.duration-z) j
    simp only [Pi.sub_apply, Real.norm_eq_abs, arm.outer] at hnorm
    have heabs : e*(arm.curve arm.duration j-z j) ≤
        |arm.curve arm.duration j-z j| := by
      rcases he with rfl | rfl
      · simpa using le_abs_self (arm.curve arm.duration j-z j)
      · simpa using neg_le_abs (arm.curve arm.duration j-z j)
    linarith
  let I := Icc (5*r/4) (7*r/4)
  let Q : ℕ → I → ℝ := fun k a =>
    U (L₀+k) (cellCenter z (ρ (L₀+k)) (arm.curve (τ a)))
  have hbound (k : ℕ) : ∫⁻ a : I, ENNReal.ofReal (Q k a) ≤
      ENNReal.ofReal (((5 : ℝ)^d * arm.duration) * (ρ (L₀+k) * B (L₀+k))) := by
    convert integral_cell_charge_le_of_section D arm hr (hρ k).1 (hρ k).2 (hB k)
      (U (L₀+k)) (L (L₀+k)) (hU k) (hcharge k) (hlower k) harc
      j e he hend' τ (fun a => ⟨(hτ a).1, (hτ a).2.1⟩) hx using 1 <;> first | rfl | skip
    congr 1
    ring
  have hvol : (volume : Measure I) univ = ENNReal.ofReal (r/2) := by
    rw [Measure.Subtype.volume_def, comap_subtype_coe_apply measurableSet_Icc]
    simp only [image_univ, Subtype.range_coe_subtype, ofPred_mem_eq, Real.volume_Icc]
    congr 1
    ring
  have hm (k : ℕ) : Measurable (Q k) :=
    measurable_cell_charge_of_section hx z (hρ k).1 he (fun a => (hτ a).2.1) _
  obtain ⟨a, _, haSum, ha⟩ := exists_summable_charges_of_lintegral_bound
    (volume : Measure I) univ (by rw [hvol]; positivity)
    (by rw [hvol]; exact ENNReal.ofReal_ne_top) Q
    (fun k => ρ (L₀+k) * B (L₀+k)) ((5 : ℝ)^d * arm.duration)
    (fun k a _ => hU k (cellIndex z (ρ (L₀+k)) (arm.curve (τ a))))
    (fun k => ((hm k).ennreal_ofReal).aemeasurable)
    (fun k => mul_nonneg (hρ k).1.le (hB k)) hsum (mul_nonneg (by positivity) arm.duration_pos.le)
    (fun k => by simpa using hbound k)
  refine ⟨τ a, (hτ a).1, haSum, ?_⟩
  simpa only [hvol, ENNReal.toReal_ofReal (by positivity : 0 ≤ r/2), mul_assoc] using ha

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.exists_actual_contact_summable_charges
