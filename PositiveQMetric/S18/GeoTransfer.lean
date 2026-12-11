import PositiveQMetric.S18.PathTransfer
import PositiveQMetric.S08.PathAttachGeodesic

/-!
# SV-18.3 transfer with access asked only at geodesic (two-sided) contacts

Copies of `capped_to_menu_nearmax_path`, `upper_capped_menu_transfer_path` and
`s18_suppressionPredecessors_assembled_off_path` (suffix `_geo`) whose menu access hypotheses are
asked only at `S08GeodesicContact` points (T08-PA, ruling Q34): points of a `K_{0,R}`-geodesic of
length `≤ A_H s` running from `{ρ = R/2}` to `{ρ = 3R}`. The two collar crossings that the transfer
accesses lie inside the parent of the capped witness, so they belong to this class
(`s08pa_geodesicContact_of_parent`). One-sided path contacts can be thick points, and attachment
there fails when `Q² < d − 1` (`s08pa_not_collarPathMenuInput_of_thick`).
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

section
open Set LQGMetric.MetricGeometry
open scoped _root_.ENNReal

/-- SV-18.14, pointwise menu transfer of a capped upper witness, with access only at path
contacts (`capped_to_menu_nearmax` with the access premise `S08GeodesicContact D R (A_H s)`). -/
theorem capped_to_menu_nearmax_geo {d : ℕ} {G₁ G₂ : Type*} (D E : ExtMetric (Space d))
    {R u C s η AH : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hu : 0 ≤ u) (huC : u ≤ C) (hs : 0 ≤ s) (hη : 0 ≤ η)
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (U₁ U₂ : Set (Space d)) (hU₁ : U₁ ⊆ cappedConstraint 0 R) (hU₂ : U₂ ⊆ cappedConstraint 0 R)
    (V₁ : Finset G₁) (V₂ : Finset G₂) (pt₁ : G₁ → Space d) (pt₂ : G₂ → Space d)
    (hacc₁ : ∀ x, cubicalRadius (x - 0) = R → S08GeodesicContact D R (AH * s) x →
      ∃ q ∈ V₁, ∃ (hx : x ∈ U₁) (hq : pt₁ q ∈ U₁),
        D.internal U₁ (⟨x, hx⟩, ⟨pt₁ q, hq⟩) ≤ ENNReal.ofReal (η * s))
    (hacc₂ : ∀ x, cubicalRadius (x - 0) = 2 * R → S08GeodesicContact D R (AH * s) x →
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
  -- the two crossings lie inside the capped witness's parent (from `ρ = R/2` to `ρ = 3R`)
  have hpcu : S08GeodesicContact D R (AH * s) (P u' : Space d) :=
    s08pa_geodesicContact_of_parent D hab hgeo hunit hcont hlen hPa hPb ⟨hau, huv.le.trans hvb⟩
  have hpcv : S08GeodesicContact D R (AH * s) (P v' : Space d) :=
    s08pa_geodesicContact_of_parent D hab hgeo hunit hcont hlen hPa hPb ⟨hau.trans huv.le, hvb⟩
  obtain ⟨q₁, hq₁V, hx₁, hv₁, hacc1⟩ := hacc₁ (P u') hPu hpcu
  obtain ⟨q₂, hq₂V, hx₂, hv₂, hacc2⟩ := hacc₂ (P v') hPv hpcv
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

end

section
open Set MeasureTheory
open scoped _root_.ENNReal

/-- SV-18.14, event level, with access only at geodesic (two-sided) contacts (`upper_capped_menu_transfer`). -/
theorem upper_capped_menu_transfer_geo {d : ℕ} {Ω G₁ G₂ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric (Space d)) (s : ℝ → Ω → ℝ) {C AH εMax : ℝ}
    (hC : 0 < C) (hAH : 0 < AH) (hs : ∀ R ω, 0 ≤ s R ω)
    (V₁ : ℝ → Finset G₁) (V₂ : ℝ → Finset G₂) (pt₁ : ℝ → G₁ → Space d)
    (pt₂ : ℝ → G₂ → Space d) (U₁ U₂ : ℝ → Set (Space d))
    (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space d) R)
    (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space d) R)
    (δ η : ℝ → ℝ) (hδ : ∀ ε ∈ Ioo 0 εMax, 0 < δ ε ∧ δ ε ≤ C * AH ∧ 4 * C * η ε ≤ δ ε / 2)
    (hη : ∀ ε, 0 ≤ η ε) (bad : ℝ → ℝ → Set Ω)
    (hgood : ∀ ε ∈ Ioo 0 εMax, ∀ R : ℝ, 0 < R → ∀ ω, ω ∉ bad ε R →
      (∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y)) ∧
      (∀ x, cubicalRadius (x - 0) = R → S08GeodesicContact (D ω) R (AH * s R ω) x →
        ∃ q ∈ V₁ ε, ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
          (D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤ ENNReal.ofReal (η ε * s R ω)) ∧
      (∀ x, cubicalRadius (x - 0) = 2 * R → S08GeodesicContact (D ω) R (AH * s R ω) x →
        ∃ q ∈ V₂ ε, ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
          (D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤ ENNReal.ofReal (η ε * s R ω))) :
    S18UpperCappedMenuTransferInput P D E s C AH εMax
      (fun ε R => menuNearMaxEvent D E s C AH V₁ V₂ pt₁ pt₂ δ η ε R) bad := by
  intro ε hε
  obtain ⟨hδ0, hδC, hηδ⟩ := hδ ε hε
  refine ⟨C - δ ε / (2 * AH), ?_, ?_, ?_⟩
  · have : δ ε / (2 * AH) ≤ C / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  · have : 0 < δ ε / (2 * AH) := by positivity
    linarith
  intro R hR ω hω
  by_cases hb : ω ∈ bad ε R
  · exact Or.inl hb
  right
  obtain ⟨hcomp, hacc₁, hacc₂⟩ := hgood ε hε R hR ω hb
  have hu0 : 0 ≤ C - δ ε / (2 * AH) := by
    have : δ ε / (2 * AH) ≤ C / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨q₁, hq₁, q₂, hq₂, h₁, h₂, hcap, hnear⟩ := capped_to_menu_nearmax_geo (D ω) (E ω) hR hC
    hu0 (by linarith [show 0 < δ ε / (2 * AH) by positivity]) (hs R ω) (hη ε) hcomp
    (U₁ R) (U₂ R) (hU₁ R) (hU₂ R) (V₁ ε) (V₂ ε) (pt₁ R) (pt₂ R) hacc₁ hacc₂ hω
  refine ⟨q₁, hq₁, q₂, hq₂, h₁, h₂, hcap, hnear.trans (add_le_add le_rfl
    (ENNReal.ofReal_le_ofReal ?_))⟩
  have hsR := hs R ω
  have h1 : (C - (C - δ ε / (2 * AH))) * AH = δ ε / 2 := by field_simp; ring
  have h2 : ((C - (C - δ ε / (2 * AH))) * AH + 4 * C * η ε) ≤ δ ε := by linarith
  exact mul_le_mul_of_nonneg_right h2 hsR

end

section
open Set MeasureTheory
open HigherDimLQGMetric
open scoped _root_.ENNReal

open Classical in
/-- **SV-18.23's predecessors, assembled, survivors off the common failure, access only at path
contacts** (`s18_suppressionPredecessors_assembled_off` with `hgood`'s access clauses asked at
`S08GeodesicContact (D ω) R (AUp · s R ω)`). -/
theorem s18_suppressionPredecessors_assembled_off_geo {d : ℕ} (hd : 2 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) (hhm : Measurable h)
    (D E : Ω → ExtMetric (Space d)) (s : ℝ → Ω → ℝ) (hs : ∀ R ω, 0 ≤ s R ω)
    {C AUp pUp ARev pRev b₂ : ℝ} (hC : 0 < C) (hAUp : 0 < AUp)
    -- SV-18.3: menus at accuracy δ, their size, and the collars
    {G₁ G₂ : Type} (W₁ : ℝ → Finset G₁) (W₂ : ℝ → Finset G₂)
    (pt₁ : ℝ → G₁ → Space d) (pt₂ : ℝ → G₂ → Space d) (U₁ U₂ : ℝ → Set (Space d))
    (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space d) R)
    (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space d) R)
    {Cm K₀ δ₀ B₀ : ℝ} (hCm : 0 ≤ Cm) (hδ₀ : 0 < δ₀) (hB₀ : 0 ≤ B₀)
    (hW₁ : ∀ δ ∈ Ioo 0 δ₀, ((W₁ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hW₂ : ∀ δ ∈ Ioo 0 δ₀, ((W₂ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    -- SV-18.14: accuracy and access cost of the transfer
    (δacc η : ℝ → ℝ) (hη : ∀ ε, 0 ≤ η ε) {εMax₀ : ℝ} (hεMax₀ : 0 < εMax₀)
    (hδacc : ∀ ε ∈ Ioo 0 εMax₀, 0 < δacc ε ∧ δacc ε ≤ C * AUp ∧ 4 * C * η ε ≤ δacc ε / 2)
    -- SV-18.3/.14/.15 common failures with fixed budgets
    {κF : Type} (Fk : Finset κF) (badk : κF → ℝ → ℝ → Set Ω) (ζ : κF → ℝ)
    (hbadk : ∀ i ∈ Fk, ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → P.real (badk i ε R) ≤ ζ i)
    (hζ : ∑ i ∈ Fk, ζ i ≤ pUp / 8)
    (hgood : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ ω, ω ∉ ⋃ i ∈ Fk, badk i ε R →
      (∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y)) ∧
      (∀ x, cubicalRadius (x - 0) = R → S08GeodesicContact (D ω) R (AUp * s R ω) x →
        ∃ q ∈ W₁ (ε ^ (B₀ + 1)), ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
          (D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤ ENNReal.ofReal (η ε * s R ω)) ∧
      (∀ x, cubicalRadius (x - 0) = 2 * R → S08GeodesicContact (D ω) R (AUp * s R ω) x →
        ∃ q ∈ W₂ (ε ^ (B₀ + 1)), ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
          (D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤ ENNReal.ofReal (η ε * s R ω)))
    -- SV-18.15: bins and label grids
    (nc J : ℕ) {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀) {Lab : Type} [DecidableEq Lab]
    (grid : ℝ → ℝ → G₁ × G₂ → ℕ × Fin nc × Fin J × ℕ → Finset Lab) {H : ℝ} (hH : 1 ≤ H)
    (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ W₁ (ε ^ (B₀ + 1)) ×ˢ W₂ (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (d : ℝ)))
    -- SV-18.19: completed output events and their null-measurability (13.26/A.2/A.9)
    (A : ℝ → ℝ → G₁ × G₂ → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → Set (Distribution d))
    (hA : ∀ ε R e b m Z, NullMeasurableSet (A ε R e b m Z) (P.map h))
    -- SV-18.22: summed profiles and their CM bound
    (F : ℝ → ℝ → G₁ × G₂ → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → C(Space d, ℝ))
    {M : ℝ} (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
    (hinv : ∀ ε R e b m Z, ∀ᵐ ω ∂P, ∀ c : ℝ,
      addConst (addFun (h ω) (F ε R e b m Z)) c ∈ A ε R e b m Z ↔
        addFun (h ω) (F ε R e b m Z) ∈ A ε R e b m Z)
    -- constants
    {Gprof : Set ℤ} {σ : ℤ} {r k : ℕ} (hk : 1 ≤ k) {θ v₀ cCount α κ : ℝ}
    (hθ : θ < 3 / 4) (hv₀ : 0 < v₀) (hv₀1 : v₀ ≤ 1) (hcCount : 0 < cCount) (hα0 : 0 < α) (hα1 : α < 1)
    (hκ : 0 ≤ κ) (hγ : 0 ≤ α * κ * θ₀ - 2 * (d : ℝ) * (1 - α))
    (hdecay : 0 < (α * κ * θ₀ - 2 * (d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
    (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
    -- SV-18.10–.12 at the trial radius (XR-F04; `capped_levels_transport`)
    (htransport : ∀ j ∈ S18CappedGoodLevels P E D s ARev pRev b₂, j + σ ∈ Gprof)
    -- SV-18.15–.18: survivor structure on the near-maximal event
    (hsurv : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent D E s C AUp (fun ε => W₁ (ε ^ (B₀ + 1)))
          (fun ε => W₂ (ε ^ (B₀ + 1))) pt₁ pt₂ δacc η ε R, ω ∉ ⋃ i ∈ Fk, badk i ε R →
        ∃ e ∈ W₁ (ε ^ (B₀ + 1)) ×ˢ W₂ (ε ^ (B₀ + 1)), ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ (S0 : Finset Lab) (I : Finset (Finset Lab)) (out : Finset Lab → Finset Lab),
          S0 ⊆ grid ε R e b ∧ I ⊆ S0.powersetCard k ∧ (∀ t ∈ I, out t ⊆ t) ∧
          (∀ t ∈ I, r ≤ (out t).card) ∧
          (∀ t ∈ I, h ω ∈ A ε R e b (out t).card (out t)) ∧
          v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧ 0 < S0.card ∧
          cCount * (S0.card : ℝ) ^ k ≤ I.card)
    -- SV-18.20–.21: ledgers at the shifted fields
    {H₀ Cl c₁ bl Arest : ℝ} (hCc : c₁ < Cl) (hbl : 0 < bl)
    (hgeom : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ W₁ (ε ^ (B₀ + 1)) ×ˢ W₂ (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε,
      ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂P,
        ∃ (visited : Finset Lab) (activeOf : Finset Lab → Finset Lab) (S : ℝ), 0 < S ∧
          (visited.card : ℝ) ≤ H₀ / assemblyQ b ∧
          ∀ Z ∈ ((grid ε R e b).powersetCard m).filter (fun Z =>
              addFun (h ω) (F ε R e b m Z) ∈ A ε R e b m Z),
            Z ⊆ visited ∧ activeOf Z ⊆ Z ∧ ⌈κ * (m : ℝ)⌉₊ ≤ (activeOf Z).card ∧
            (Cl - c₁) * bl * (((((grid ε R e b).powersetCard m).filter (fun Z =>
                addFun (h ω) (F ε R e b m Z) ∈ A ε R e b m Z)).biUnion activeOf \
                  Z).card : ℝ) * assemblyQ b * S ≤
              2 * Arest * k * assemblyQ b * S + ε ^ (B₀ + 1) * S) :
    S18SuppressionPredecessors (G₁ × G₂) (ℕ × Fin nc × Fin J × ℕ) (Finset Lab) P h D E s
      C AUp pUp ARev pRev b₂ := by
  -- Borel representatives of all completed events
  obtain ⟨Ev, Nrep, hEvN⟩ := s18b2_exists_borel_representatives (P := P) hhm
    (fun i : ℝ × ℝ × (G₁ × G₂) × (ℕ × Fin nc × Fin J × ℕ) × ℕ × Finset Lab =>
      A i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2)
    (fun i => hA _ _ _ _ _ _)
  let Ev' : ℝ → ℝ → G₁ × G₂ → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → Set (Distribution d) :=
    fun ε R e b m Z => Ev (ε, R, e, b, m, Z)
  let N' : ℝ → ℝ → G₁ × G₂ → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → Set (Distribution d) :=
    fun ε R e b m Z => Nrep (ε, R, e, b, m, Z)
  -- the cutoff
  set εMax := min (min 1 (δ₀ ^ (1 / (B₀ + 1)))) (min (Real.exp (-1)) εMax₀) with hεMaxdef
  have hεMaxpos : 0 < εMax :=
    lt_min (lt_min one_pos (Real.rpow_pos_of_pos hδ₀ _)) (lt_min (Real.exp_pos _) hεMax₀)
  have hεMax₀ : εMax ≤ εMax₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hεMax1 : εMax ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hres : ∀ ε ∈ Ioo 0 εMax, ε ∈ Ioo 0 εMax₀ := fun ε hε => ⟨hε.1, hε.2.trans_le hεMax₀⟩
  -- the menus, label universes and the null set of each (ε, R)
  let menu : ℝ → Finset (G₁ × G₂) := fun ε => W₁ (ε ^ (B₀ + 1)) ×ˢ W₂ (ε ^ (B₀ + 1))
  let bins : ℝ → Finset (ℕ × Fin nc × Fin J × ℕ) := assemblyBins nc J B₀ θ₀
  let U : ℝ → ℝ → G₁ × G₂ → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset (Finset Lab) :=
    fun ε R e b m => (grid ε R e b).powersetCard m
  let N0 : ℝ → ℝ → Set Ω := fun ε R =>
    ⋃ e ∈ menu ε, ⋃ b ∈ bins ε, ⋃ m ∈ Finset.Icc r k, ⋃ Z ∈ U ε R e b m,
      {ω | h ω ∈ N' ε R e b m Z}
  have hN0 : ∀ ε R, P (N0 ε R) = 0 := by
    intro ε R
    apply le_antisymm _ bot_le
    refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_eq_zero fun e _ => le_antisymm ?_ bot_le
    refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_eq_zero fun b _ => le_antisymm ?_ bot_le
    refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_eq_zero fun m _ => le_antisymm ?_ bot_le
    refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_eq_zero fun Z _ => (hEvN (ε, R, e, b, m, Z)).2.2.2
  let near : ℝ → ℝ → Set Ω := fun ε R =>
    menuNearMaxEvent D E s C AUp (fun ε => W₁ (ε ^ (B₀ + 1))) (fun ε => W₂ (ε ^ (B₀ + 1)))
      pt₁ pt₂ δacc η ε R
  let bad : ℝ → ℝ → Set Ω := fun ε R => (⋃ i ∈ Fk, badk i ε R) ∪ N0 ε R
  let event : ℝ → ℝ → Set Ω := fun ε R => near ε R \ bad ε R
  -- the pinned-count constant
  set K := 2 ^ ⌈(1 + (2 * Arest + 2) / ((Cl - c₁) * bl)) * k⌉₊ * max 1 H₀ ^ k with hKdef
  refine ⟨menu, bins, event, bad, U, Ev', F, fun ε R b => assemblyQ b,
    fun m => ⌈κ * (m : ℝ)⌉₊, Gprof, σ, r, k, 2, εMax, θ, v₀, cCount, Cm ^ 2,
    nc * J * (1 / Real.log 64 + 1) * (B₀ / Real.log 2 + 2), 2 * K₀ * (B₀ + 1), M, α, H, K, κ,
    θ₀, hεMaxpos, hθ, hv₀, hcCount, sq_nonneg _, by positivity, hα0, hα1, hH, by positivity,
    hκ, hθ₀, fun m => Nat.le_ceil _, hγ, hdecay, ?_, hF, ?_, htransport, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- Borel representatives are measurable
    intro ε R e b m Z
    exact (hEvN (ε, R, e, b, m, Z)).1
  · -- dyadic units
    intro ε _ R _ b hb
    exact ⟨assemblyQ_pos b, assemblyQ_le_one b, (Finset.mem_filter.mp hb).2⟩
  · -- SV-18.14 menu cardinality
    exact menuCard_mono (s18b2_endpoint_menu_cardinality W₁ W₂ hCm hδ₀ hB₀ hW₁ hW₂)
      ((min_le_left _ _))
  · -- SV-18.15 bins
    exact binCard_mono (assemblyBins_cardinality nc J hB₀)
      ((min_le_right _ _).trans (min_le_left _ _))
  · -- SV-18.15 label universes
    intro ε hε R hR
    exact s18b2_label_universe_card d (menu ε) (bins ε) r k (grid ε R)
      (fun e he b hb => hgrid ε (hres ε hε) R hR e he b hb)
  · -- SV-18.19 weighted count on the near-maximal event (null set removed)
    intro ε hε R hR hdens
    have hlogpos : 0 < Real.log ε⁻¹ :=
      Real.log_pos (one_lt_inv_iff₀.mpr ⟨hε.1, hε.2.trans_le hεMax1⟩)
    have hvpos : 0 < v₀ / (Real.log ε⁻¹) ^ 2 := by positivity
    refine s18b2_weighted_output_count_input h (event ε R) (menu ε) (bins ε) (U ε R)
      (Ev' ε R) (fun b => assemblyQ b) r k hvpos ?_ ?_
    · -- v ≤ 1
      have hε1 : ε < 1 := hε.2.trans_le hεMax1
      have hlog : 1 ≤ Real.log ε⁻¹ := by
        have h1 : ε < Real.exp (-1) := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        rw [Real.log_inv, le_neg]
        have := Real.log_lt_log hε.1 h1
        rw [Real.log_exp] at this
        linarith
      have hsq : 1 ≤ (Real.log ε⁻¹) ^ 2 := one_le_pow₀ hlog
      calc v₀ / (Real.log ε⁻¹) ^ 2 ≤ v₀ / 1 :=
            div_le_div_of_nonneg_left hv₀.le one_pos hsq
        _ = v₀ := div_one _
        _ ≤ 1 := hv₀1
    · intro ω hω
      obtain ⟨hωnear, hωbad⟩ := hω
      have hωN0 : ω ∉ N0 ε R := fun h => hωbad (Or.inr h)
      have hωU : ω ∉ ⋃ i ∈ Fk, badk i ε R := fun h => hωbad (Or.inl h)
      obtain ⟨e, he, b, hb, S0, I, out, hS0, hI, hout, hmin, hA', hunit, hpos, hlarge⟩ :=
        hsurv ε (hres ε hε) R hR hdens ω hωnear hωU
      refine ⟨e, he, b, hb, (assemblyQ_pos b).le, S0, I, out,
        hI, hout, hmin, ?_, ?_, hunit, hpos, hlarge⟩
      · intro t ht
        have htS := Finset.mem_powersetCard.mp (hI ht)
        exact Finset.mem_powersetCard.mpr ⟨(hout t ht).trans (htS.1.trans hS0), rfl⟩
      · intro t ht
        have htS := Finset.mem_powersetCard.mp (hI ht)
        have hcardle : (out t).card ≤ k := (Finset.card_le_card (hout t ht)).trans htS.2.le
        have hU : out t ∈ U ε R e b (out t).card :=
          Finset.mem_powersetCard.mpr ⟨(hout t ht).trans (htS.1.trans hS0), rfl⟩
        have hnotN : h ω ∉ N' ε R e b (out t).card (out t) := by
          intro hN
          apply hωN0
          exact mem_iUnion₂.mpr ⟨e, he, mem_iUnion₂.mpr ⟨b, hb, mem_iUnion₂.mpr
            ⟨(out t).card, Finset.mem_Icc.mpr ⟨hmin t ht, hcardle⟩,
              mem_iUnion₂.mpr ⟨out t, hU, hN⟩⟩⟩⟩
        by_contra hnotEv
        exact hnotN ((hEvN (ε, R, e, b, (out t).card, out t)).2.2.1
          (Or.inl ⟨hA' t ht, hnotEv⟩))
  · -- SV-18.21/.22 pinned shifted count, B2's route
    intro ε hε R hR hdens
    have hε1 : ε < 1 := hε.2.trans_le hεMax1
    exact pinnedShiftedCount_of_ledgers_completed hd P h hh (menu ε) (bins ε) r k hk
      (U ε R) (A ε R) (Ev' ε R) (N' ε R) (fun e b m Z => (hEvN (ε, R, e, b, m, Z)).2.1)
      (fun e b m Z => (hEvN (ε, R, e, b, m, Z)).2.2.1)
      (fun e b m Z => (hEvN (ε, R, e, b, m, Z)).2.2.2) (F ε R) (hF ε R)
      (hinv ε R) (fun b => assemblyQ b) (fun m => ⌈κ * (m : ℝ)⌉₊) (δ := ε ^ (B₀ + 1))
      hCc hbl hε1.le
      (fun b hb => ⟨assemblyQ_pos b, assemblyBin_ratio hB₀ hε.1 hε1 hb⟩)
      (fun e b m Z hZ => (Finset.mem_powersetCard.mp hZ).2) hrk
      (hgeom ε (hres ε hε) R hR hdens)
  · -- common failure
    intro ε hε R hR
    have h1 := s18b2_common_environment_failure P Fk badk ζ
      (fun i hi ε' hε' R' hR' => hbadk i hi ε' ⟨hε'.1, hε'.2.trans_le hεMax₀⟩ R' hR') hζ
      ε hε R hR
    calc P.real (bad ε R) ≤ P.real (⋃ i ∈ Fk, badk i ε R) + P.real (N0 ε R) :=
          measureReal_union_le _ _
      _ = P.real (⋃ i ∈ Fk, badk i ε R) := by
          rw [measureReal_def (s := N0 ε R), hN0, ENNReal.toReal_zero, add_zero]
      _ ≤ pUp / 8 := h1
  · -- SV-18.14 capped-to-menu transfer
    have htr := upper_capped_menu_transfer_geo P D E s hC hAUp hs (fun ε => W₁ (ε ^ (B₀ + 1)))
      (fun ε => W₂ (ε ^ (B₀ + 1))) pt₁ pt₂ U₁ U₂ hU₁ hU₂ δacc η hδacc hη
      (fun ε R => ⋃ i ∈ Fk, badk i ε R) hgood
    intro ε hε
    obtain ⟨u, hu1, hu2, hincl⟩ := htr ε (hres ε hε)
    refine ⟨u, hu1, hu2, fun R hR ω hω => ?_⟩
    rcases hincl R hR hω with hb | hn
    · exact Or.inl (Or.inl hb)
    · by_cases hN : ω ∈ bad ε R
      · exact Or.inl hN
      · exact Or.inr ⟨hn, hN⟩

end

end PositiveQMetric

#print axioms PositiveQMetric.capped_to_menu_nearmax_geo
#print axioms PositiveQMetric.upper_capped_menu_transfer_geo
#print axioms PositiveQMetric.s18_suppressionPredecessors_assembled_off_geo
