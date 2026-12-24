import AlmostSureLFPP.SkelVocC
import NonposCharge.Proofs.S10LocC
import NonposCharge.Proofs.S11BindMark
import NonposCharge.Proofs.S15AtoQua

/-!
# Step B10, first part: weights, sub-curves, confinement by a weight (one realization)

`Wt ψ E g = e^{ψg}·E`. `lcon_core`: a curve in `Q_R` is replaced by a minimizer for a weighted metric; the weight is large on the layer `Q_m \ Q_{m-1}`, so the minimizer stays in `Q_m` and `GeoPart` applies.
`cross_of_geo`: a lower bound for the crossing cost of the layer passes from one metric to the other through `GeoPart`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Gri
open Skel
variable {d : ℕ}

/-! ### Weights -/

/-- `e^{ψg}·E` -/
def Wt (ψ : ℝ) (E : ExtMetric (Space d)) (g : C(Space d, ℝ)) : ExtMetric (Space d) := weylMet E (expW ψ g)

variable {ψ : ℝ} {E F G : ExtMetric (Space d)}

theorem Wt_reg (hE : IsLocallyRegular E) (g : C(Space d, ℝ)) : IsLocallyRegular (Wt ψ E g) := weylMet_isLocallyRegular hE (continuous_expW ψ g) (expW_pos ψ g)

theorem Wt_Wt (hE : IsLocallyRegular E) (g g' : C(Space d, ℝ)) : Wt ψ (Wt ψ E g) g' = Wt ψ E (g + g') := by
  rw [Wt, Wt, Wt, weylMet_weylMet hE (continuous_expW ψ g) (expW_pos ψ g) (continuous_expW ψ g') (expW_pos ψ g')]
  congr 1
  funext x
  simp only [expW, ContinuousMap.add_apply]
  rw [← Real.exp_add]; congr 1; ring

theorem Wt_zero (hE : IsLocallyRegular E) : Wt ψ E 0 = E := by
  have h : expW (d := d) ψ 0 = fun _ => ((1 : PosReal) : ℝ) := funext fun x => by simp [expW]
  rw [Wt, h, Nor.weylMet_const hE, Nor.smulMet_one]

theorem Wt_neg (hE : IsLocallyRegular E) (g : C(Space d, ℝ)) : Wt ψ (Wt ψ E g) (-g) = E := by rw [Wt_Wt hE, add_neg_cancel, Wt_zero hE]

theorem pathMet_Wt (ψ : ℝ) (φ g : C(Space d, ℝ)) : pathMet ψ (φ + g) = Wt ψ (pathMet ψ φ) g := pathMet_add ψ φ g

/-- the length for the weighted metric, if the weight is `≤ e^{ψη}` on the trace -/
theorem Wt_len (hψ : 0 < ψ) (hE : IsLocallyRegular E) (g : C(Space d, ℝ)) {S : Set (Space d)} {P : ℝ → Space d} {a b η : ℝ} (hP : FinCurve E S P a b) (hη : ∀ x ∈ S, g x ≤ η) :
    FinCurve (Wt ψ E g) S P a b ∧ (Wt ψ E g).len P a b ≤ ENNReal.ofReal (Real.exp (ψ * η)) * E.len P a b := by
  have h1 := (weylMet_curve_iff hE (continuous_expW ψ g) (expW_pos ψ g) P a b).2 ⟨hP.1, hP.2⟩
  refine ⟨⟨h1.1, h1.2, hP.3⟩, ?_⟩
  rw [Wt, weylMet_len_eq hE (continuous_expW ψ g) (expW_pos ψ g) hP.1]
  exact HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength fun t ht => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hη _ (hP.3 ht)) hψ.le)

/-- back from the weighted metric, if the weight is `≥ e^{-ψη}` on the trace -/
theorem Wt_len' (hψ : 0 < ψ) (hE : IsLocallyRegular E) (g : C(Space d, ℝ)) {S : Set (Space d)} {P : ℝ → Space d} {a b η : ℝ} (hP : FinCurve (Wt ψ E g) S P a b) (hη : ∀ x ∈ S, -η ≤ g x) :
    FinCurve E S P a b ∧ E.len P a b ≤ ENNReal.ofReal (Real.exp (ψ * η)) * (Wt ψ E g).len P a b := by
  have h := Wt_len hψ (Wt_reg hE g) (-g) hP (η := η) fun x hx => by have := hη x hx; simp only [ContinuousMap.neg_apply]; linarith
  rwa [Wt_neg hE] at h

/-! ### Curves -/

theorem FinCurve_sub {S : Set (Space d)} {P : ℝ → Space d} {a b s t : ℝ} (h : FinCurve F S P a b) (h1 : a ≤ s) (h2 : s ≤ t) (h3 : t ≤ b) : FinCurve F S P s t :=
  ⟨Bind.isCurve_sub h.1 h1 h2 h3, ne_top_of_le_ne_top h.2 (Bind.len_mono F P h1 h3), fun _ hu => h.3 ⟨h1.trans hu.1, hu.2.trans h3⟩⟩

/-- an interval of a geodesic is a geodesic -/
theorem IsGeod_sub {S : Set (Space d)} {P : ℝ → Space d} {a b s t : ℝ} (h : IsGeod F S P a b) (h1 : a ≤ s) (h2 : s ≤ t) (h3 : t ≤ b) : IsGeod F S P s t := by
  have h4 := FinCurve_sub h.1 h1 h2 h3
  have h5 := FinCurve_sub h.1 le_rfl h1 (h2.trans h3)
  have h6 := FinCurve_sub h.1 (h1.trans h2) h3 le_rfl
  refine ⟨h4, le_antisymm ?_ (Proofs.intDist_le_len h4.1 h4.3)⟩
  have h7 : F.len P a s + (F.len P s t + F.len P t b) ≤ F.len P a s + (NonposCharge.intDist F S (P s) (P t) + F.len P t b) := by
    rw [F.len_add P h2 h3, F.len_add P h1 (h2.trans h3), h.len_eq]
    refine (Bind.intDist_triangle F S _ (P s) _).trans (add_le_add (Proofs.intDist_le_len h5.1 h5.3) ?_)
    exact (Bind.intDist_triangle F S _ (P t) _).trans (add_le_add le_rfl (Proofs.intDist_le_len h6.1 h6.3))
  exact (ENNReal.add_le_add_iff_right h6.2).1 ((ENNReal.add_le_add_iff_left h5.2).1 h7)

/-- a minimizer among the curves in a compact set -/
theorem exists_isGeod (hF : IsLocallyRegular F) {S : Set (Space d)} (hS : IsCompact S) {P : ℝ → Space d} {a b : ℝ} (hP : FinCurve F S P a b) :
    ∃ (Q : ℝ → Space d) (a' b' : ℝ), IsGeod F S Q a' b' ∧ Q a' = P a ∧ Q b' = P b ∧ F.len Q a' b' ≤ F.len P a b := by
  have h1 := Proofs.intDist_le_len hP.1 hP.3
  obtain ⟨Q, a', b', h2, h3, h4, h5, h6⟩ := exists_geodesic_compact hF hS (h1.trans_lt (lt_top_iff_ne_top.2 hP.2))
  exact ⟨Q, a', b', ⟨⟨h2, h6 ▸ ne_top_of_le_ne_top hP.2 h1, h3⟩, by rw [h6, h4, h5]⟩, h4, h5, h6.trans_le h1⟩

/-- the crossing cost of the layer `Q_m \ Q_{m-1}` is `≥ c`, for curves in the layer -/
def Cr (F : ExtMetric (Space d)) (m c : ℝ) : Prop := ∀ (P : ℝ → Space d) (a b : ℝ), FinCurve F {x | m - 1 ≤ ‖WithLp.ofLp x‖ ∧ ‖WithLp.ofLp x‖ ≤ m} P a b → ‖WithLp.ofLp (P a)‖ = m - 1 → ‖WithLp.ofLp (P b)‖ = m → ENNReal.ofReal c ≤ F.len P a b

end AlmostSureLFPP.Gri
