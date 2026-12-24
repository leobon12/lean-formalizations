import ChargeContinuity.A6Ex
import ChargeContinuity.A6Lim
import ChargeContinuity.A6Log
import NonposCharge.Proofs.S09LocP

/-!
# `StA6`: weights which blow up at the boundary

`main` is the statement of the step: `U` a ball or a round annulus, `w` as in (1.3), `D` locally regular with `D(x,y) ≥ m (|x-y| ∧ 1)^{b₁}` on `U`, `p > b₁`.
* (a) `clearance_compact`; the explicit forms are `clearance`, `clearance'` (formula (1.4), any starting clearance);
* (b) `lowerSemicontinuousOn_wdist`, `locMet_isLength`, `locMet_len`, `exists_isMin`;
* (c) `equicontinuous`; compactness and limits: `exists_limit_path`, `exists_limit_min`.

The hypotheses hold for the Euclidean metric with every `p > 1` (`std_eucl`); at the boundary the distance is `∞` also on the diagonal, so (b) is a statement about `U × U` and not about the closure (`wdist_boundary`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry StrongConfluence
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel (IsPath wlen wdist IsBdyWeight IsMin IsDom)
open scoped ENNReal

namespace ChargeContinuity.A6
variable {d : ℕ} {U : Set (Space d)} {w : Space d → ℝ} {p b₁ : ℝ} {Pl : Set (Space d)}

theorem Std.of_dom {D : ExtMetric (Space d)} {m : ℝ} (hU : IsDom U) (hw : IsBdyWeight U w p Pl) (hb : 0 ≤ b₁) (hbp : b₁ < p) (hD : Reg D) (hm : 0 < m) (hlow : LowB D U m b₁) : Std D U w p Pl m b₁ :=
  ⟨(isDom_isOpen hU).1, (isDom_isOpen hU).2, hw, hb, hbp, hD, hm, hlow⟩

/-- **`StA6`.** -/
theorem main (hU : IsDom U) (hw : IsBdyWeight U w p Pl) (hb : 0 ≤ b₁) (hbp : b₁ < p) :
    -- (a) clearance
    (∀ K₀ : Set (Space d), IsCompact K₀ → K₀ ⊆ U → ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : ExtMetric (Space d)) (m : ℝ), Reg D → 0 < m → LowB D U m b₁ →
      ∀ (P : ℝ → Space d) (u v M : ℝ), IsPath D P u v → MapsTo P (Icc u v) U → 0 ≤ M → wlen D w P u v ≤ ENNReal.ofReal M → (∃ s ∈ Icc u v, P s ∈ K₀) →
        ∀ t ∈ Icc u v, (C * (1 + M / m) ^ C)⁻¹ ≤ Metric.infDist (P t) Uᶜ) ∧
    -- (b) the metric `M = (w·D)(·,·;U)`
    (∀ (D : ExtMetric (Space d)) (m : ℝ), Reg D → 0 < m → LowB D U m b₁ →
      LowerSemicontinuousOn (fun q : Space d × Space d => wdist D w U q.1 q.2) (U ×ˢ U) ∧
      (∃ M : LSCMetric U, (∀ x y : U, M (x, y) = wdist D w U x y) ∧ M.toExtMetric.IsLength ∧
        ∀ (P : ℝ → U) (u v : ℝ), IsPath D (fun s => (P s : Space d)) u v → M.toExtMetric.len P u v = wlen D w (fun s => (P s : Space d)) u v) ∧
      ∀ x y, wdist D w U x y < ∞ → ∃ P : ℝ → Space d, IsMin D w U P 0 1 ∧ P 0 = x ∧ P 1 = y) ∧
    -- (c) equicontinuity, uniform in `D` for given `m`
    ∀ (m B ε : ℝ), 0 < m → 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ D : ExtMetric (Space d), Reg D → LowB D U m b₁ → ∀ (P : ℝ → Space d) (L : ℝ), IsCS D w U P L → L ≤ B →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| < δ → ‖P s - P t‖ < ε := by
  refine ⟨fun K₀ hK hKU => clearance_compact (isDom_isOpen hU).1 hw hb hbp hK hKU, fun D m hD hm hlow => ?_, fun m B ε hm hε => ?_⟩
  · have h := Std.of_dom hU hw hb hbp hD hm hlow
    exact ⟨h.lsc, ⟨locMet h, locMet_apply h, locMet_isLength h, fun P u v hP => locMet_len h hP⟩, fun x y hxy => exists_isMin h.isOpen h.bounded hw hb hbp hD hm hlow hxy⟩
  · rcases hb.eq_or_lt with h0 | h0
    · -- `b₁ = 0`: there is no such `D`, since `U ≠ ∅` if there is a path
      refine ⟨1, one_pos, fun D hD hlow P L hP => absurd (b_pos hb hm hlow ⟨P 0, hP.mapsTo (left_mem_Icc.2 zero_le_one)⟩) (by rw [← h0]; exact lt_irrefl _)⟩
    · obtain ⟨δ, hδ, h⟩ := equicontinuous (d := d) h0 hm B hε
      exact ⟨δ, hδ, fun D hD hlow P L hP hL => h D U w p Pl hD hw hlow P L hP hL⟩

/-! ### Tests of the statement -/

/-- the Euclidean metric satisfies the hypotheses with `m = b₁ = 1`, for every ball or annulus, every compact plateau and every `p > 1`, and the weight exists -/
theorem std_eucl [NeZero d] (hU : IsDom U) (hPl : IsCompact Pl) (hsub : Pl ⊆ U) (hp : 1 < p) : ∃ w : Space d → ℝ, Std (S04.euclideanExtMetric d) U w p Pl 1 1 := by
  obtain ⟨w, hw⟩ := exists_weight hU (by linarith) hPl hsub
  refine ⟨w, Std.of_dom hU hw zero_le_one hp eucl_isLocallyRegular one_pos fun x _ y _ => ?_⟩
  change _ ≤ edist x y
  rw [one_mul, Real.rpow_one, edist_dist, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

/-- outside `U` the distance is `∞`, also on the diagonal, while it is `0` on the diagonal of `U`: no lower semicontinuity at `(x,x)`, `x ∈ ∂U` -/
theorem wdist_boundary (D : ExtMetric (Space d)) (w : Space d → ℝ) {x : Space d} (hx : x ∉ U) (y : Space d) : wdist D w U x y = ∞ := by
  by_contra h
  exact hx (mem_of_wdist_lt_top (lt_top_iff_ne_top.2 h)).1

end ChargeContinuity.A6
