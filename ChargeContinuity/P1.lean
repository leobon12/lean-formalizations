import ChargeContinuity.SkelPDef
import ChargeContinuity.P1Core
import NonposCharge.Proofs.S11CntN

/-!
# `StP1`: the rough comparison, deterministic (paper, pages 24, 25)

* `rough_comparison`: for `D`, `E` locally regular, with explicit constants `θ = th C₇ = e^{-8(2C₇+1)}`, `η ≤ θ`, `C₀ = (1+C)(B/θ+2)`, `n ≥ 4`, `B/θ + 1 ≤ e^n`.
* `p1`: the statement `Skel.StP1` (`SkelP.lean`).

The weight is continuous and positive on `V` only: it is extended to the space (`exists_ext`), and `w·D`, `w·E` are again locally regular; then `core`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric NonposCharge LQGMetric.MetricGeometry StrongConfluence
open StrongConfluence.Tkt (Reg IsArc)
open ChargeContinuity.Skel (Sh gau cband IsPath IsArm wlen wdist MixLvl)
open scoped ENNReal

namespace ChargeContinuity.P1
variable {d : ℕ} {D E : ExtMetric (Space d)} {V : Set (Space d)} {w w' : Space d → ℝ} {P : ℝ → Space d} {u v : ℝ}

/-! ### Weights on a compact set -/

theorem exists_ext (hV : IsCompact V) (hw : ContinuousOn w V) (hpos : ∀ p ∈ V, 0 < w p) : ∃ w' : Space d → ℝ, Continuous w' ∧ (∀ p, 0 < w' p) ∧ EqOn w w' V := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hV.isClosed (⟨fun x : V => Real.log (w x), (hw.log fun p hp => (hpos p hp).ne').domRestrict⟩ : C(V, ℝ))
  refine ⟨fun x => Real.exp (g x), Real.continuous_exp.comp g.continuous, fun x => Real.exp_pos _, fun x hx => ?_⟩
  have h1 : g x = Real.log (w x) := congrArg (fun f : C(V, ℝ) => f ⟨x, hx⟩) hg
  change w x = Real.exp (g x)
  rw [h1, Real.exp_log (hpos x hx)]

theorem isPath_weyl (hD : Reg D) (hw : Continuous w') (hpos : ∀ p, 0 < w' p) : IsPath (weylMet D w') P u v ↔ IsPath D P u v :=
  ⟨fun h => (fun h1 => ⟨h1.1, h1.2⟩) ((Tkt.weylMet_curve hD hw hpos).1 ⟨h.1, h.2⟩), fun h => (fun h1 => ⟨h1.1, h1.2⟩) ((Tkt.weylMet_curve hD hw hpos).2 ⟨h.1, h.2⟩)⟩

theorem isArm_weyl (hD : Reg D) (hw : Continuous w') (hpos : ∀ p, 0 < w' p) {σ : Sh} {z : Space d} {r a b : ℝ} (h : IsArm σ (weylMet D w') z r a b P u v) : IsArm σ D z r a b P u v :=
  ⟨(isPath_weyl hD hw hpos).1 h.toIsPath, h.mapsTo, h.ends⟩

theorem wlen_ext (hD : Reg D) (hw : Continuous w') (hpos : ∀ p, 0 < w' p) (he : EqOn w w' V) (hP : IsPath D P u v) (hPV : MapsTo P (Icc u v) V) : wlen D w P u v = (weylMet D w').len P u v := by
  rw [wlen, dite_eq_left hP, Tkt.len_weylMet hD hw hpos hP.curve hP.finite]
  exact NonposCharge.Proofs.Cnt.arcIntegral_congr hP.curve hP.finite fun t ht => he (hPV ht)

theorem wdist_ext (hD : Reg D) (hw : Continuous w') (hpos : ∀ p, 0 < w' p) (he : EqOn w w' V) (x y : Space d) : wdist D w V x y = intDist (weylMet D w') V x y := by
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h1 => ?_)
  · obtain ⟨P, L, hP, h0, h1, hL⟩ := Tkt.exists_arc_lt hc
    have hp := (isPath_weyl hD hw hpos).1 (A7.isPath_of_arc hP)
    refine lt_of_le_of_lt (iInf₂_le_of_le P 0 <| iInf₂_le_of_le L hp <| iInf₂_le_of_le hP.mapsTo h0 <| iInf_le_of_le h1 le_rfl) ?_
    rwa [wlen_ext hD hw hpos he hp hP.mapsTo, hP.len]
  · rw [wlen_ext hD hw hpos he hP hm, ← h0, ← h1]
    exact Tkt.intDist_le_len' ((isPath_weyl hD hw hpos).2 hP).curve hm le_rfl hP.curve.1 le_rfl

theorem mix_of_mixLvl (hD : Reg D) (hE : Reg E) (hw : Continuous w') (hpos : ∀ p, 0 < w' p) (he : EqOn w w' V) {z : Space d} {r η B : ℝ} (h : MixLvl D E w V z r η B) :
    Mix (weylMet D w') (weylMet E w') V z r η B := fun P u v Q u' v' hP hQ hPV hQV => by
  have hP' := isArm_weyl hD hw hpos hP
  have hQ' := isArm_weyl hE hw hpos hQ
  obtain ⟨q, hq, q', hq', h1⟩ := h P u v Q u' v' hP' hQ'
  rw [wdist_ext hE hw hpos he, wlen_ext hE hw hpos he hQ'.toIsPath hQV, wlen_ext hD hw hpos he hP'.toIsPath hPV] at h1
  exact ⟨q, hq, q', hq', h1⟩

/-! ### The theorem -/

open Classical in
/-- **Rough comparison** with explicit constants. -/
theorem rough_comparison {A C₇ B C η ζ L : ℝ} {n : ℕ} {z : ℕ → Space d → Space d} (hA : 2 ≤ A) (hC₇ : 0 ≤ C₇) (hB : 0 ≤ B) (hC : 0 ≤ C) (hη : 0 ≤ η) (hηθ : η ≤ th C₇)
    (hn : 4 ≤ n) (hn' : B / th C₇ + 1 ≤ Real.exp n) (hD : Reg D) (hE : Reg E) (hV : IsCompact V) (hw : ContinuousOn w V) (hpos : ∀ p ∈ V, 0 < w p)
    (hP : IsPath D P u v) (hPV : MapsTo P (Icc u v) V) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hL0 : 0 ≤ L) (hL : L ≤ Real.exp (C₇ * n)) (hPL : wlen D w P u v ≤ ENNReal.ofReal L)
    (hz : ∀ i, ∀ q ∈ Icc u v, ‖z i (P q) - P q‖ ≤ A⁻¹ ^ i / 1000)
    (h1 : ∀ q ∈ Icc u v, 3 / 4 * (n : ℝ) ≤ ((Finset.Icc n (2 * n)).filter fun i => MixLvl D E w V (z i (P q)) (A⁻¹ ^ i) η B).card)
    (h2 : ∃ i ∈ Finset.Icc (n / 2) (3 * n / 4), MixLvl E E w V (z i (P v)) (A⁻¹ ^ i) C C)
    (h3 : ∀ q ∈ Icc u v, ∀ y ∈ V, A⁻¹ ^ (2 * n) ≤ ‖y - P q‖ → ENNReal.ofReal (Real.exp (-(C₇ * n))) ≤ wdist D w V (P q) y ∧ ENNReal.ofReal (Real.exp (-(C₇ * n))) ≤ wdist E w V (P q) y)
    (h4 : ∀ q ∈ ({u, v} : Set ℝ), ∃ y, 10 * A⁻¹ ^ (n / 2) ≤ ‖y - P q‖ ∧ wdist E w V (P q) y ≤ ENNReal.ofReal (ζ / 3))
    (h5 : ‖P u - P v‖ ≤ 10 * A⁻¹ ^ (n / 2) → wdist E w V (P u) (P v) ≤ ENNReal.ofReal ζ) :
    wdist E w V (P u) (P v) ≤ ENNReal.ofReal ((1 + C) * (B / th C₇ + 2) * (L + ζ)) := by
  obtain ⟨w', hw', hpos', he⟩ := exists_ext hV hw hpos
  rw [wlen_ext hD hw' hpos' he hP hPV] at hPL
  simp only [wdist_ext hD hw' hpos' he, wdist_ext hE hw' hpos' he] at h3 h4 h5 ⊢
  have hP' := (isPath_weyl hD hw' hpos').2 hP
  obtain ⟨Q, σ, hQ, -, -, -, -, -, -, hQ0, hQ1, himg⟩ := A7.exists_arclength hP'.curve hP'.finite hPV
  set ℓ := ((weylMet D w').len P u v).toReal with hℓ
  have hℓL : ℓ ≤ L := ENNReal.toReal_le_of_le_ofReal hL0 hPL
  have hsur : ∀ q ∈ Icc 0 ℓ, ∃ q' ∈ Icc u v, P q' = Q q := fun q hq => by
    have h : Q q ∈ P '' Icc u v := himg ▸ mem_image_of_mem Q hq
    exact h
  rw [← hQ0, ← hQ1] at h5 ⊢
  refine core (D := weylMet D w') (E := weylMet E w') (z := z) (hD.weyl hw' hpos') (hE.weyl hw' hpos') hV hA hC₇ hB hC hη hηθ hQ hℓL hL hζ hζ1 hn hn' (fun i q hq => ?_) (fun q hq => ?_) ?_ (fun q hq => ?_) ?_ ?_ h5
  · obtain ⟨q', hq', h⟩ := hsur q hq
    rw [← h]; exact hz i q' hq'
  · obtain ⟨q', hq', h⟩ := hsur q hq
    rw [← h]
    exact ⟨_, Finset.filter_subset _ _, h1 q' hq', fun i hi => mix_of_mixLvl hD hE hw' hpos' he (Finset.mem_filter.1 hi).2⟩
  · obtain ⟨i, hi, h⟩ := h2
    rw [hQ1]
    exact ⟨i, hi, mix_of_mixLvl hE hE hw' hpos' he h⟩
  · obtain ⟨q', hq', h⟩ := hsur q hq
    rw [← h]; exact h3 q' hq'
  · rw [hQ0]; exact h4 u (Or.inl rfl)
  · rw [hQ1]; exact h4 v (Or.inr rfl)

open Classical in
/-- **`StP1`**, the statement `Skel.StP1 d`. `η = th C₇`, `C₀ = (1+C)(B/η+2)`. -/
theorem p1 (d : ℕ) : ∀ A C₇ : ℝ, 2 ≤ A → 1 ≤ C₇ → ∃ η : ℝ, 0 < η ∧ ∀ B C : ℝ, 0 ≤ B → 0 ≤ C → ∃ (C₀ : ℝ) (n₀ : ℕ), 1 ≤ C₀ ∧
  ∀ (D E : LSCMetric (Space d)) (V : Set (Space d)) (w : Space d → ℝ) (P : ℝ → Space d) (u v L ζ : ℝ) (n : ℕ) (z : ℕ → Space d → Space d),
    Tkt.Reg D.toExtMetric → Tkt.Reg E.toExtMetric → IsCompact V → ContinuousOn w V → (∀ p ∈ V, 0 < w p) →
    IsPath D.toExtMetric P u v → MapsTo P (Icc u v) V → n₀ ≤ n → 0 < ζ → ζ ≤ 1 → 0 ≤ L → L ≤ Real.exp (C₇ * n) → wlen D.toExtMetric w P u v ≤ ENNReal.ofReal L →
    (∀ i, ∀ q ∈ Icc u v, ‖z i (P q) - P q‖ ≤ A⁻¹ ^ i / 1000) →
    (∀ q ∈ Icc u v, 3 / 4 * (n : ℝ) ≤ ((Finset.Icc n (2 * n)).filter fun i => MixLvl D.toExtMetric E.toExtMetric w V (z i (P q)) (A⁻¹ ^ i) η B).card) →
    (∃ i ∈ Finset.Icc (n / 2) (3 * n / 4), MixLvl E.toExtMetric E.toExtMetric w V (z i (P v)) (A⁻¹ ^ i) C C) →
    (∀ q ∈ Icc u v, ∀ y ∈ V, A⁻¹ ^ (2 * n) ≤ ‖y - P q‖ → ENNReal.ofReal (Real.exp (-(C₇ * n))) ≤ wdist D.toExtMetric w V (P q) y ∧ ENNReal.ofReal (Real.exp (-(C₇ * n))) ≤ wdist E.toExtMetric w V (P q) y) →
    (∀ q ∈ ({u, v} : Set ℝ), ∃ y, 10 * A⁻¹ ^ (n / 2) ≤ ‖y - P q‖ ∧ wdist E.toExtMetric w V (P q) y ≤ ENNReal.ofReal (ζ / 3)) →
    (‖P u - P v‖ ≤ 10 * A⁻¹ ^ (n / 2) → wdist E.toExtMetric w V (P u) (P v) ≤ ENNReal.ofReal ζ) →
      wdist E.toExtMetric w V (P u) (P v) ≤ ENNReal.ofReal (C₀ * (L + ζ)) := by
  intro A C₇ hA hC₇
  have hC₇0 : 0 ≤ C₇ := zero_le_one.trans hC₇
  refine ⟨th C₇, th_pos _, fun B C hB hC => ⟨(1 + C) * (B / th C₇ + 2), max 4 ⌈Real.log (B / th C₇ + 1)⌉₊, ?_, ?_⟩⟩
  · have h1 : 0 ≤ B / th C₇ := div_nonneg hB (th_pos _).le
    nlinarith [mul_nonneg hC h1]
  · intro D E V w P u v L ζ n z hD hE hV hw hpos hP hPV hn hζ hζ1 hL0 hL hPL hz h1 h2 h3 h4 h5
    have h6 : 0 < B / th C₇ + 1 := by have := div_nonneg hB (th_pos C₇).le; linarith
    refine rough_comparison hA hC₇0 hB hC (th_pos _).le le_rfl ((le_max_left _ _).trans hn) ?_ hD hE hV hw hpos hP hPV hζ hζ1 hL0 hL hPL hz h1 h2 h3 h4 h5
    exact (Real.log_le_iff_le_exp h6).1 ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn))

end ChargeContinuity.P1
