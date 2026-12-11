import ConformalDimension.Rooting.SingularWeylIdent

/-!
# Cut-off approximation of a singular Weyl scaling (packet PC4b, item 1: complement)

Two-sided comparison of `D₁ = e^{ξ φ}·M` (local Weyl model at `x`) with ordinary Weyl scalings `e^{ξ ψ}·M` by
continuous weights `ψ` that agree with `φ` at distance `≥ r` from `x`:

* `weylScale_le_singWeylScale`: if `ξ ψ ≤ ξ φ` off `x`, then `e^{ξ ψ}·M ≤ e^{ξ φ}·M`;
* `IsLocalWeylModel.ofReal_le_weylScale_add`: if `ψ = φ` at distance `≥ r` from `x` and `D₁(·, x) ≤ B` on `B̄(x, r)`, then
  `D₁ ≤ e^{ξ ψ}·M + 2B` (cut an admissible path at its first and last visits of `B̄(x, r)`).

With the identification theorem, `D₁` is therefore the UNIFORM limit of `e^{ξ ψ_n}·M` for cut-offs `ψ_n ↑ φ` at radii
`r_n → 0` (`RootApprox`): a representation of the rooted metric by Weyl scalings with continuous weights.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Rooting

open HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP (Rd)

variable {d : ℕ} {ξ : ℝ} {φ : Rd d → ℝ} {x : Rd d} {M D₁ : ContMetric d}

/-- First and last visits of a closed set by a continuous curve. -/
theorem exists_first_last_mem {P : ℝ → Rd d} {a b : ℝ} {K : Set (Rd d)} (hK : IsClosed K)
    (hc : ContinuousOn P (Icc a b)) (hT : ∃ t ∈ Icc a b, P t ∈ K) :
    ∃ t₁ t₂, a ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ b ∧ P t₁ ∈ K ∧ P t₂ ∈ K ∧ (∀ t ∈ Ico a t₁, P t ∉ K) ∧
      ∀ t ∈ Ioc t₂ b, P t ∉ K := by
  set T := Icc a b ∩ P ⁻¹' K with hTdef
  have hTc : IsClosed T := hc.preimage_isClosed_of_isClosed isClosed_Icc hK
  obtain ⟨t₀, ht₀, hPt₀⟩ := hT
  have hne : T.Nonempty := ⟨t₀, ht₀, hPt₀⟩
  have hbb : BddBelow T := ⟨a, fun t ht => ht.1.1⟩
  have hba : BddAbove T := ⟨b, fun t ht => ht.1.2⟩
  have h1 := hTc.csInf_mem hne hbb
  have h2 := hTc.csSup_mem hne hba
  refine ⟨sInf T, sSup T, h1.1.1, csInf_le_csSup hne hbb hba, h2.1.2, h1.2, h2.2, ?_, ?_⟩
  · intro t ht hPt
    exact absurd (csInf_le hbb ⟨⟨ht.1, ht.2.le.trans h1.1.2⟩, hPt⟩) (not_le.2 ht.2)
  · intro t ht hPt
    exact absurd (le_csSup hba ⟨⟨h2.1.1.trans ht.1.le, ht.2⟩, hPt⟩) (not_le.2 ht.1)

/-- Continuous weights below the singular one give smaller Weyl scalings. -/
theorem weylScale_le_singWeylScale {ψ : C(Rd d, ℝ)} (hψ : ∀ y, y ≠ x → ξ * ψ y ≤ ξ * φ y)
    (z w : Rd d) : weylScale ξ ψ M z w ≤ singWeylScale ξ φ x M z w := by
  refine le_singWeylScale fun L P hL hc hu h0 h1 => (weylScale_le hL hc hu h0 h1).trans ?_
  refine setLIntegral_mono' measurableSet_Icc fun t _ => ?_
  by_cases hPt : P t = x
  · rw [hPt, singWeight_self]; exact le_top
  · rw [singWeight_of_ne hPt]; exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hψ _ hPt))

namespace IsLocalWeylModel

/-- **Cut-off approximation, lower bound.** If `ψ = φ` at distance `≥ r` from `x` and `D₁(·, x) ≤ B` on `B̄(x, r)`, then
`D₁ ≤ e^{ξ ψ}·M + 2B`. -/
theorem ofReal_le_weylScale_add (hloc : IsLocalWeylModel ξ φ x M D₁) {ψ : C(Rd d, ℝ)} {r : ℝ}
    (hr : 0 < r) (hψ : ∀ y, r ≤ dist y x → ψ y = φ y) {B : ℝ}
    (hB : ∀ u, dist u x ≤ r → D₁.1 (u, x) ≤ B) (z w : Rd d) :
    ENNReal.ofReal (D₁.1 (z, w)) ≤ weylScale ξ ψ M z w + ENNReal.ofReal (2 * B) := by
  rw [← tsub_le_iff_right]
  refine le_weylScale fun L P hL hc hu h0 h1 => ?_
  rw [tsub_le_iff_right]
  have hcP : ContinuousOn P (Icc 0 L) := M.continuousOn_pt_comp_iff.1 hc
  have hwt : ∀ t, r < dist (P t) x →
      singWeight ξ φ x (P t) = ENNReal.ofReal (Real.exp (ξ * ψ (P t))) := fun t ht => by
    have hne : P t ≠ x := fun h => by rw [h, dist_self] at ht; linarith
    rw [singWeight_of_ne hne, hψ _ ht.le]
  have hK : IsClosed (Metric.closedBall x r) := Metric.isClosed_closedBall
  by_cases hT : ∃ t ∈ Icc 0 L, P t ∈ Metric.closedBall x r
  · obtain ⟨t₁, t₂, h0t₁, ht₁₂, ht₂L, hP₁, hP₂, hb₁, hb₂⟩ := exists_first_last_mem hK hcP hT
    have hfar₁ : ∀ t ∈ Ico 0 t₁, r < dist (P t) x := fun t ht => not_le.1 (hb₁ t ht)
    have hfar₂ : ∀ t ∈ Ioc t₂ L, r < dist (P t) x := fun t ht => not_le.1 (hb₂ t ht)
    have hB0 : 0 ≤ B := (D₁.nonneg _ _).trans (hB _ hP₁)
    have c1 : ENNReal.ofReal (D₁.1 (z, P t₁)) ≤
        ∫⁻ t in Icc 0 t₁, ENNReal.ofReal (Real.exp (ξ * ψ (P t))) := by
      calc ENNReal.ofReal (D₁.1 (z, P t₁)) = edist (D₁.pt (P 0)) (D₁.pt (P t₁)) := by
            rw [ContMetric.edist_pt, h0]
        _ ≤ curveLength (D₁.pt ∘ P) 0 t₁ := edist_le_curveLength _ h0t₁
        _ = ∫⁻ t in Icc 0 t₁, singWeight ξ φ x (P t) := hloc.curveLength_eq_lintegral_of_Ioo
            (hasUnitSpeedOn_mono_Icc hu le_rfl (ht₁₂.trans ht₂L))
            (hcP.mono (Icc_subset_Icc le_rfl (ht₁₂.trans ht₂L))) fun t ht h' => by
              have := hfar₁ t ⟨ht.1.le, ht.2⟩
              rw [h', dist_self] at this; linarith
        _ = ∫⁻ t in Icc 0 t₁, ENNReal.ofReal (Real.exp (ξ * ψ (P t))) := by
            rw [← setLIntegral_congr Ico_ae_eq_Icc, ← setLIntegral_congr Ico_ae_eq_Icc]
            exact setLIntegral_congr_fun measurableSet_Ico fun t ht => hwt t (hfar₁ t ht)
    have c2 : ENNReal.ofReal (D₁.1 (P t₂, w)) ≤
        ∫⁻ t in Icc t₂ L, ENNReal.ofReal (Real.exp (ξ * ψ (P t))) := by
      calc ENNReal.ofReal (D₁.1 (P t₂, w)) = edist (D₁.pt (P t₂)) (D₁.pt (P L)) := by
            rw [ContMetric.edist_pt, h1]
        _ ≤ curveLength (D₁.pt ∘ P) t₂ L := edist_le_curveLength _ ht₂L
        _ = ∫⁻ t in Icc t₂ L, singWeight ξ φ x (P t) := hloc.curveLength_eq_lintegral_of_Ioo
            (hasUnitSpeedOn_mono_Icc hu (h0t₁.trans ht₁₂) le_rfl)
            (hcP.mono (Icc_subset_Icc (h0t₁.trans ht₁₂) le_rfl)) fun t ht h' => by
              have := hfar₂ t ⟨ht.1, ht.2.le⟩
              rw [h', dist_self] at this; linarith
        _ = ∫⁻ t in Icc t₂ L, ENNReal.ofReal (Real.exp (ξ * ψ (P t))) := by
            rw [← setLIntegral_congr Ioc_ae_eq_Icc, ← setLIntegral_congr Ioc_ae_eq_Icc]
            exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => hwt t (hfar₂ t ht)
    have htri : D₁.1 (z, w) ≤ D₁.1 (z, P t₁) + D₁.1 (P t₂, w) + 2 * B := by
      have e1 := D₁.apply_triangle z (P t₁) w
      have e2 := D₁.apply_triangle (P t₁) x w
      have e3 := D₁.apply_triangle x (P t₂) w
      have e4 := hB _ hP₁
      have e5 := hB _ hP₂
      rw [D₁.apply_comm x (P t₂)] at e3
      linarith
    calc ENNReal.ofReal (D₁.1 (z, w))
        ≤ ENNReal.ofReal (D₁.1 (z, P t₁)) + ENNReal.ofReal (D₁.1 (P t₂, w)) +
            ENNReal.ofReal (2 * B) := by
          rw [← ENNReal.ofReal_add (D₁.nonneg _ _) (D₁.nonneg _ _),
            ← ENNReal.ofReal_add (add_nonneg (D₁.nonneg _ _) (D₁.nonneg _ _)) (by linarith)]
          exact ENNReal.ofReal_le_ofReal htri
      _ ≤ (∫⁻ t in Icc 0 t₁, ENNReal.ofReal (Real.exp (ξ * ψ (P t)))) +
            (∫⁻ t in Icc t₂ L, ENNReal.ofReal (Real.exp (ξ * ψ (P t)))) + ENNReal.ofReal (2 * B) :=
          add_le_add (add_le_add c1 c2) le_rfl
      _ ≤ (∫⁻ t in Icc 0 t₁, ENNReal.ofReal (Real.exp (ξ * ψ (P t)))) +
            (∫⁻ t in Icc t₁ L, ENNReal.ofReal (Real.exp (ξ * ψ (P t)))) + ENNReal.ofReal (2 * B) :=
          add_le_add (add_le_add le_rfl (lintegral_mono_set (Icc_subset_Icc ht₁₂ le_rfl))) le_rfl
      _ = (∫⁻ t in Icc 0 L, ENNReal.ofReal (Real.exp (ξ * ψ (P t)))) + ENNReal.ofReal (2 * B) := by
          rw [← setLIntegral_Icc_add _ h0t₁ (ht₁₂.trans ht₂L)]
  · push Not at hT
    have hfar : ∀ t ∈ Icc 0 L, r < dist (P t) x := fun t ht => not_le.1 (hT t ht)
    have hx : ∀ t ∈ Icc 0 L, P t ≠ x := fun t ht h' => by
      have := hfar t ht
      rw [h', dist_self] at this; linarith
    calc ENNReal.ofReal (D₁.1 (z, w)) = edist (D₁.pt (P 0)) (D₁.pt (P L)) := by
          rw [ContMetric.edist_pt, h0, h1]
      _ ≤ curveLength (D₁.pt ∘ P) 0 L := edist_le_curveLength _ hL
      _ = ∫⁻ t in Icc 0 L, singWeight ξ φ x (P t) := hloc.curveLength_eq_lintegral hL hu hcP hx
      _ = ∫⁻ t in Icc 0 L, ENNReal.ofReal (Real.exp (ξ * ψ (P t))) :=
          setLIntegral_congr_fun measurableSet_Icc fun t ht => hwt t (hfar t ht)
      _ ≤ _ := le_self_add

end IsLocalWeylModel

end ConformalDimension.Rooting
