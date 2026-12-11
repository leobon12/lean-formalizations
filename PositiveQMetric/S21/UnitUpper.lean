import PositiveQMetric.S21.GoodTimeShells

/-!
# SV-21.9: the upper unit range of a visited label

Blueprint SV-21.9: "occupation plus the untouched own-region charge gives the
upper bound" (`q ≤ ε^{θ₀}`, `s_i ≤ 2qS`). Deterministic, for one realization:

* `s21_ownRegion_crossing_le_span`: if the label's own region (the cube of radius
  `3r` about the site `z`) has the crossing lower bound `a·s_r(z)` between
  `{ρ(·-z) ≤ r/2}` and `{ρ(·-z) ≥ 3r}`, and the competitor path visits
  `{ρ(·-z) ≤ r/2}` with both endpoints outside the open cube, then the visit span
  of the cube is at least `a·s_r(z)`;
* `s21_unit_upper_of_occupation`: with SV-21.3's good-time occupation bound on
  nested canonical all-arm annuli about `z` (`s21_goodTime_nested_span_bound`),
  `a·s_r(z) ≤ q^{#successes} L`; with `#successes ≥ κ log(1/ρ)` this is
  `≤ L ρ^β` (`s21_goodTime_occupation_power`), i.e. the upper unit range.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open S15

/-- **Own-region charge**: the visit span of the label's cube is at least its
crossing lower bound. -/
theorem s21_ownRegion_crossing_le_span {d : ℕ} (D : ExtMetric (Space d)) (K : Set (Space d))
    (P : ℝ → K) {L r a sz τ : ℝ}
    (hP : D.IsCurve (fun t => (P t : Space d)) 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : Space d)) (Icc 0 L))
    (hambient : ContinuousOn (fun t => (P t : Space d)) (Icc 0 L)) (hτ : τ ∈ Icc 0 L)
    (z : Space d) (hr : 0 < r)
    (hτin : cubicalRadius ((P τ : Space d) - z) ≤ r / 2)
    (hstart : (P 0 : Space d) ∉ HigherDimLFPP.DGZ.obox z (3 * r))
    (hend : (P L : Space d) ∉ HigherDimLFPP.DGZ.obox z (3 * r))
    (hcross : ∀ x y : Space d, cubicalRadius (x - z) ≤ r / 2 → 3 * r ≤ cubicalRadius (y - z) →
      ENNReal.ofReal (a * sz) ≤ D (x, y)) :
    a * sz ≤ visitSpan (fun t => (P t : Space d)) L (HigherDimLFPP.DGZ.cbox z (3 * r)) := by
  classical
  set Pc : ℝ → Space d := fun t => (P t : Space d) with hPc
  have hcoord : ∀ (v : Space d) (i : Fin d), |v i| ≤ cubicalRadius v := fun v i =>
    norm_le_pi_norm (fun j : Fin d => v j) i
  have hτbox : Pc τ ∈ HigherDimLFPP.DGZ.cbox z (3 * r) := by
    intro i
    have h := hcoord (Pc τ - z) i
    simp only [PiLp.sub_apply] at h
    linarith
  have hin : (visitTimes Pc L (HigherDimLFPP.DGZ.cbox z (3 * r))).Nonempty := ⟨τ, hτ, hτbox⟩
  obtain ⟨a₀, b₀, ha₀, hb₀, hab, hspan, hlast⟩ := visitSpan_attained hambient
    (HigherDimLFPP.DGZ.isClosed_cbox z (3 * r)) hin
  have hclosure : closure (HigherDimLFPP.DGZ.obox z (3 * r)) ⊆
      HigherDimLFPP.DGZ.cbox z (3 * r) :=
    closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox z (3 * r))
      (HigherDimLFPP.DGZ.isClosed_cbox z (3 * r))
  have havoid := HigherDimLQGMetric.s7b_first_last_avoid_open_closed hambient
    (HigherDimLFPP.DGZ.isOpen_obox z (3 * r)) ⟨ha₀.1.1, hab, hb₀.1.2⟩
    hstart hend (fun u hu hPu => hlast u ⟨hu, hclosure hPu⟩)
  have hPa : Pc a₀ ∉ HigherDimLFPP.DGZ.obox z (3 * r) := havoid.1 a₀ ⟨ha₀.1.1, le_rfl⟩
  have hfar : 3 * r ≤ cubicalRadius (Pc a₀ - z) := by
    by_contra hlt
    push_neg at hlt
    apply hPa
    intro i
    have h := hcoord (Pc a₀ - z) i
    simp only [PiLp.sub_apply] at h
    exact h.trans_lt hlt
  have hτa : a₀ ≤ τ := (hlast τ ⟨hτ, hτbox⟩).1
  have hτb : τ ≤ b₀ := (hlast τ ⟨hτ, hτbox⟩).2
  have hD : D (Pc a₀, Pc τ) ≤ ENNReal.ofReal (τ - a₀) := by
    calc D (Pc a₀, Pc τ) ≤ D.internal K (P a₀, P τ) := D.le_internal K (P a₀, P τ)
      _ ≤ D.len Pc a₀ τ :=
          D.internal_le_len K ⟨hτa, hP.2.mono (Icc_subset_Icc ha₀.1.1 hτ.2)⟩
            (fun t _ => (P t).property)
      _ = ENNReal.ofReal (τ - a₀) :=
          curveLength_of_hasUnitSpeedOn hunit ⟨ha₀.1.1, hτa.trans hτ.2⟩ hτ
  have h1 := (hcross (Pc τ) (Pc a₀) hτin hfar).trans
    (by rw [D.comm]; exact hD : D (Pc τ, Pc a₀) ≤ ENNReal.ofReal (τ - a₀))
  have h2 : a * sz ≤ τ - a₀ := by
    by_contra hlt
    push_neg at hlt
    have : ENNReal.ofReal (τ - a₀) < ENNReal.ofReal (a * sz) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt
    exact absurd h1 (not_le.mpr this)
  rw [hspan]
  linarith

/-- **SV-21.9, upper unit range** (deterministic): own-region crossing plus the
good-time occupation bound on nested canonical all-arm annuli about the site. -/
theorem s21_unit_upper_of_occupation {d : ℕ} (D E : ExtMetric (Space d))
    (K : Set (Space d)) (P : ℝ → K) {L C α ε outerRatio τ r a sz : ℝ}
    (hC : 0 < C) (hα : α < C) (hε : 0 ≤ ε) (hratio : 1 ≤ outerRatio) (hr : 0 < r)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve (fun t => (P t : Space d)) 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : Space d)) (Icc 0 L))
    (hambient : ContinuousOn (fun t => (P t : Space d)) (Icc 0 L))
    (hτ : τ ∈ Icc 0 L)
    (hgood : τ ∉ s21_badTimes E K P L
      (fun _ hx _ hy => s21_subarc_internal_ne_top D E K P hC hCE hP hunit hx hy) C α)
    (z : Space d) (hτin : cubicalRadius ((P τ : Space d) - z) ≤ r / 2)
    (radius : ℕ → ℝ) (hradius : ∀ k, 0 ≤ radius k)
    (hnested : ∀ k, outerRatio * radius (k + 1) ≤ radius k)
    (good : ℕ → Bool) (buffer : ℕ → Set (Space d))
    (hsuccess : ∀ k, good k → AllArmAnnulus E (HigherDimLFPP.DGZ.cbox z (radius k))
      (HigherDimLFPP.DGZ.obox z (outerRatio * radius k)) (buffer k) K (ε / C))
    (hendpoints : ∀ k, (P 0 : Space d) ∉ HigherDimLFPP.DGZ.obox z (outerRatio * radius k) ∧
      (P L : Space d) ∉ HigherDimLFPP.DGZ.obox z (outerRatio * radius k))
    (n N : ℕ) (hinner : radius (n + N) = 3 * r)
    (hcross : ∀ x y : Space d, cubicalRadius (x - z) ≤ r / 2 → 3 * r ≤ cubicalRadius (y - z) →
      ENNReal.ofReal (a * sz) ≤ D (x, y)) :
    a * sz ≤ (ε / (C - α + ε)) ^ ((Finset.range N).filter (fun k => good (n + k))).card * L := by
  have hcoord : ∀ (v : Space d) (i : Fin d), |v i| ≤ cubicalRadius v := fun v i =>
    norm_le_pi_norm (fun j : Fin d => v j) i
  have hτbox : (P τ : Space d) ∈ HigherDimLFPP.DGZ.cbox z (radius (n + N)) := by
    rw [hinner]
    intro i
    have h := hcoord ((P τ : Space d) - z) i
    simp only [PiLp.sub_apply] at h
    linarith
  have hobox : HigherDimLFPP.DGZ.obox z (3 * r) ⊆
      HigherDimLFPP.DGZ.obox z (outerRatio * radius (n + N)) := by
    intro y hy i
    have : 3 * r ≤ outerRatio * radius (n + N) := by
      rw [hinner]; nlinarith
    exact (hy i).trans_le this
  have hspan := s21_goodTime_nested_span_bound D E K P hC hα hε hratio hCE hP hunit hambient hτ
    hgood z radius hradius hnested good buffer hsuccess hendpoints n N hτbox
  rw [hinner] at hspan
  have hlow := s21_ownRegion_crossing_le_span D K P hP hunit hambient hτ z hr hτin
    (fun h => (hendpoints (n + N)).1 (hobox h)) (fun h => (hendpoints (n + N)).2 (hobox h)) hcross
  exact hlow.trans hspan

end PositiveQMetric

#print axioms PositiveQMetric.s21_ownRegion_crossing_le_span
#print axioms PositiveQMetric.s21_unit_upper_of_occupation
