import PositiveQMetric.S18.CappedToBuffered
import PositiveQMetric.S18.NearMax

/-!
# SV-18.14: a capped upper witness gives a near-maximal menu endpoint problem

Proposition 13.31, (13.25), paper text lines 4396–4404 (PDF p. 83), blueprint
SV-18.14, for one realization at the macro radius `R`, centre `0`,
`K = K_{0,R}`. A capped upper witness at ratio `u` (a unit-speed
`D[K]`-geodesic parent whose middle crossing `[u',v']` from `ρ = R` to
`ρ = 2R` has `E[K](P u', P v') > u·len_D`) and rational menus at the two
collars (SV-18.3: every nonsingular contact on `{ρ = R}` resp. `{ρ = 2R}` has a
`D`-access of cost `≤ ηs` in its collar `U₁`, `U₂ ⊆ K`, to a menu point; the menus are
finite index sets `V₁`, `V₂` read as points by `pt₁`, `pt₂`, e.g. rational points
`ratPt` or their dilations by `R`) give a menu pair with

* `D[K](q₁,q₂) ≤ (A_H + 2η) s` (cap);
* `C·D[K](q₁,q₂) ≤ E[K](q₁,q₂) + ((C-u)A_H + 4Cη) s` (near-maximality: with
  `(C-u)A_H + 4Cη ≤ δ` this is (13.25)'s `E[K] ≥ C L - δS`, `S = s`).

Both distances are constrained to the same compact `K`, as the blueprint
requires; `E ≤ C D` is the upper comparison.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- SV-18.14, pointwise menu transfer of a capped upper witness. -/
theorem capped_to_menu_nearmax {d : ℕ} {G₁ G₂ : Type*} (D E : ExtMetric (Space d))
    {R u C s η AH : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hu : 0 ≤ u) (huC : u ≤ C) (hs : 0 ≤ s) (hη : 0 ≤ η)
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (U₁ U₂ : Set (Space d)) (hU₁ : U₁ ⊆ cappedConstraint 0 R) (hU₂ : U₂ ⊆ cappedConstraint 0 R)
    (V₁ : Finset G₁) (V₂ : Finset G₂) (pt₁ : G₁ → Space d) (pt₂ : G₂ → Space d)
    (hacc₁ : ∀ x, cubicalRadius (x - 0) = R → D.Nonsingular x →
      ∃ q ∈ V₁, ∃ (hx : x ∈ U₁) (hq : pt₁ q ∈ U₁),
        D.internal U₁ (⟨x, hx⟩, ⟨pt₁ q, hq⟩) ≤ ENNReal.ofReal (η * s))
    (hacc₂ : ∀ x, cubicalRadius (x - 0) = 2 * R → D.Nonsingular x →
      ∃ q ∈ V₂, ∃ (hx : x ∈ U₂) (hq : pt₂ q ∈ U₂),
        D.internal U₂ (⟨x, hx⟩, ⟨pt₂ q, hq⟩) ≤ ENNReal.ofReal (η * s))
    (hcap : CappedWitness D E 0 R u s AH) :
    ∃ q₁ ∈ V₁, ∃ q₂ ∈ V₂, ∃ (h₁ : pt₁ q₁ ∈ cappedConstraint 0 R)
      (h₂ : pt₂ q₂ ∈ cappedConstraint 0 R),
      D.internal (cappedConstraint 0 R) (⟨_, h₁⟩, ⟨_, h₂⟩) ≤ ENNReal.ofReal ((AH + 2 * η) * s) ∧
      ENNReal.ofReal C * D.internal (cappedConstraint 0 R) (⟨_, h₁⟩, ⟨_, h₂⟩) ≤
        E.internal (cappedConstraint 0 R) (⟨_, h₁⟩, ⟨_, h₂⟩) +
          ENNReal.ofReal (((C - u) * AH + 4 * C * η) * s) := by
  set K := cappedConstraint (0 : Space d) R
  obtain ⟨a, b, P, u', v', hab, hgeo, hunit, hcont, hlen, hPa, hPb, hau, huv, hvb, hPu, hPv,
    hmid, hratio⟩ := hcap
  -- the middle length
  set L₀ := v' - u' with hL₀
  have hL₀len : D.len (fun t => (P t : Space d)) u' v' = ENNReal.ofReal L₀ :=
    curveLength_of_hasUnitSpeedOn_Icc hunit ⟨hau, huv.le.trans hvb⟩ ⟨hau.trans huv.le, hvb⟩
      huv.le
  have hL₀AH : L₀ ≤ AH * s := by rw [hL₀]; linarith
  have hL₀0 : 0 ≤ L₀ := by rw [hL₀]; linarith
  have hηs : 0 ≤ η * s := mul_nonneg hη hs
  have hCu : 0 ≤ C - u := by linarith
  have hDmid : D.internal K (P u', P v') ≤ ENNReal.ofReal L₀ := by
    have hcurve : D.IsCurve (fun t => (P t : Space d)) u' v' :=
      ⟨huv.le, hgeo.1.2.mono (Icc_subset_Icc hau hvb)⟩
    rw [← hL₀len]
    exact D.internal_le_len K hcurve (fun t _ => (P t).2)
  -- nonsingularity of the middle endpoints
  have hDuv : D ((P u' : Space d), (P v' : Space d)) ≤ ENNReal.ofReal L₀ :=
    (D.le_internal K (P u', P v')).trans hDmid
  have hne : (P u' : Space d) ≠ (P v' : Space d) := by
    intro h; rw [h] at hPu; rw [hPu] at hPv; linarith
  have hnsu : D.Nonsingular (P u' : Space d) :=
    ⟨P v', hne.symm, lt_of_le_of_lt hDuv ENNReal.ofReal_lt_top⟩
  have hnsv : D.Nonsingular (P v' : Space d) :=
    ⟨P u', hne, by change D (_, _) < ∞; rw [D.comm]; exact lt_of_le_of_lt hDuv ENNReal.ofReal_lt_top⟩
  obtain ⟨q₁, hq₁V, hx₁, hv₁, hacc1⟩ := hacc₁ (P u') hPu hnsu
  obtain ⟨q₂, hq₂V, hx₂, hv₂, hacc2⟩ := hacc₂ (P v') hPv hnsv
  set Q₁ : K := ⟨pt₁ q₁, hU₁ hv₁⟩
  set Q₂ : K := ⟨pt₂ q₂, hU₂ hv₂⟩
  -- accesses in K, for D and for E
  have hD1 : D.internal K (P u', Q₁) ≤ ENNReal.ofReal (η * s) := by
    have := D.internal_anti hU₁ ⟨_, hx₁⟩ ⟨_, hv₁⟩
    exact this.trans hacc1
  have hD2 : D.internal K (P v', Q₂) ≤ ENNReal.ofReal (η * s) := by
    have := D.internal_anti hU₂ ⟨_, hx₂⟩ ⟨_, hv₂⟩
    exact this.trans hacc2
  have hCnn : Real.toNNReal C ≠ 0 := (Real.toNNReal_pos.mpr hC).ne'
  have hEint : ∀ p : K × K, E.internal K p ≤ ENNReal.ofReal C * D.internal K p :=
    fun p => ExtMetric.internal_le_mul_of_dist_le hCnn hcomp K p
  have hE1 : E.internal K (P u', Q₁) ≤ ENNReal.ofReal (C * (η * s)) := by
    rw [ENNReal.ofReal_mul hC.le]
    exact (hEint _).trans (mul_le_mul' le_rfl hD1)
  have hE2 : E.internal K (P v', Q₂) ≤ ENNReal.ofReal (C * (η * s)) := by
    rw [ENNReal.ofReal_mul hC.le]
    exact (hEint _).trans (mul_le_mul' le_rfl hD2)
  -- the menu endpoint problem
  have hL : D.internal K (Q₁, Q₂) ≤ ENNReal.ofReal (L₀ + 2 * (η * s)) := by
    calc D.internal K (Q₁, Q₂) ≤ D.internal K (Q₁, P u') + D.internal K (P u', P v') +
          D.internal K (P v', Q₂) :=
          (D.internal_triangle K _ (P v') _).trans (add_le_add (D.internal_triangle K _ _ _) le_rfl)
      _ ≤ ENNReal.ofReal (η * s) + ENNReal.ofReal L₀ + ENNReal.ofReal (η * s) := by
          refine add_le_add (add_le_add ?_ hDmid) hD2
          rw [D.internal_comm]; exact hD1
      _ = ENNReal.ofReal (L₀ + 2 * (η * s)) := by
          rw [← ENNReal.ofReal_add hηs hL₀0, ← ENNReal.ofReal_add (by linarith) hηs]
          congr 1; ring
  refine ⟨q₁, hq₁V, q₂, hq₂V, hU₁ hv₁, hU₂ hv₂, ?_, ?_⟩
  · refine hL.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [hL₀AH]
  · -- C L ≤ C L₀ + 2Cηs ≤ E[K](P u',P v') + (C-u)L₀ + 2Cηs ≤ E[K](Q₁,Q₂) + ...
    have hEmid : E.internal K (P u', P v') ≤
        E.internal K (P u', Q₁) + E.internal K (Q₁, Q₂) + E.internal K (Q₂, P v') :=
      (E.internal_triangle K _ Q₂ _).trans (add_le_add (E.internal_triangle K _ Q₁ _) le_rfl)
    have hwit : ENNReal.ofReal (u * L₀) < E.internal K (P u', P v') := by
      rw [ENNReal.ofReal_mul hu, ← hL₀len]; exact hratio
    have hE2' : E.internal K (Q₂, P v') ≤ ENNReal.ofReal (C * (η * s)) := by
      rw [E.internal_comm]; exact hE2
    calc ENNReal.ofReal C * D.internal K (Q₁, Q₂)
        ≤ ENNReal.ofReal C * ENNReal.ofReal (L₀ + 2 * (η * s)) := mul_le_mul' le_rfl hL
      _ = ENNReal.ofReal (u * L₀) + ENNReal.ofReal ((C - u) * L₀ + 2 * (C * (η * s))) := by
          rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_add (mul_nonneg hu hL₀0)
            (by positivity)]
          congr 1; ring
      _ ≤ E.internal K (P u', P v') + ENNReal.ofReal ((C - u) * L₀ + 2 * (C * (η * s))) :=
          add_le_add hwit.le le_rfl
      _ ≤ (ENNReal.ofReal (C * (η * s)) + E.internal K (Q₁, Q₂) + ENNReal.ofReal (C * (η * s))) +
            ENNReal.ofReal ((C - u) * L₀ + 2 * (C * (η * s))) :=
          add_le_add (hEmid.trans (add_le_add (add_le_add hE1 le_rfl) hE2')) le_rfl
      _ = E.internal K (Q₁, Q₂) + ENNReal.ofReal ((C - u) * L₀ + 4 * (C * (η * s))) := by
          have hCηs : 0 ≤ C * (η * s) := mul_nonneg hC.le hηs
          have hR0 : 0 ≤ (C - u) * L₀ + 2 * (C * (η * s)) :=
            add_nonneg (mul_nonneg hCu hL₀0) (by linarith)
          rw [show (C - u) * L₀ + 4 * (C * (η * s)) =
              C * (η * s) + C * (η * s) + ((C - u) * L₀ + 2 * (C * (η * s))) by ring,
            ENNReal.ofReal_add (add_nonneg hCηs hCηs) hR0, ENNReal.ofReal_add hCηs hCηs]
          ring
      _ ≤ E.internal K (Q₁, Q₂) + ENNReal.ofReal (((C - u) * AH + 4 * C * η) * s) := by
          refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
          have : (C - u) * L₀ ≤ (C - u) * (AH * s) :=
            mul_le_mul_of_nonneg_left hL₀AH hCu
          nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.capped_to_menu_nearmax
