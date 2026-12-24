import AlmostSureLFPP.LowMain
import AlmostSureLFPP.JonMain
import AlmostSureLFPP.StatementCheckMetric
import AlmostSureLFPP.NzrMetric
import AlmostSureLFPP.SlfLevel
import AlmostSureLFPP.SkelB5

/-!
# Step B5, part 1: crossing costs of shells

`cr F z r = F(Q_r(z), ∂Q_{2r}(z))`, without a domain. For a length metric whose finite curves are Euclidean continuous it is the crossing cost of the closed shell `A_r(z)` (`cross_le_cr`), and it is a Borel function of the metric.
`cr_le_len`: a curve which meets `Q_r(z)` and leaves `Q_{2r}(z)` is at least so long. `cr_level`: the cost in the units of the level.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs NonposCharge.Proofs.Bind AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Mso
variable {d : ℕ} {F : ExtMetric (Space d)}

/-- the cost to go from `Q_r(z)` to `∂Q_{2r}(z)` -/
def cr (F : Space d × Space d → ℝ≥0∞) (z : Space d) (r : ℝ) : ℝ≥0∞ := setDist F (cbox z r) (lsph z (2 * r))

theorem psi_pos {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) : 0 < ψ := by
  cases hD with
  | plane h _ => exact h
  | higher h _ _ => exact h

theorem le_int (F : ExtMetric (Space d)) (V : Set (Space d)) (x y : Space d) : F (x, y) ≤ intDist F V x y := LQGMetric.MetricGeometry.edist_le_internalEDist (F.pt '' V) (F.pt x) (F.pt y)

theorem dist_le_len {Q : ℝ → Space d} {a b s t : ℝ} (hQ : F.IsCurve Q a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : F (Q s, Q t) ≤ F.len Q a b :=
  (le_int F univ _ _).trans (intDist_le_len_sub hQ (fun _ _ => mem_univ _) hs ht)

theorem cr_le_len {z : Space d} {r : ℝ} (hr : 0 < r) {Q : ℝ → Space d} {a b : ℝ} (hQ : F.IsCurve Q a b) (hc : ContinuousOn Q (Icc a b)) (h₁ : ∃ t ∈ Icc a b, Q t ∈ cbox z r) (h₂ : ∃ t ∈ Icc a b, Q t ∉ obox z (2 * r)) :
    cr F z r ≤ F.len Q a b := by
  obtain ⟨a', ha', b', hb', hab, hin, hends⟩ := Proofs.exists_arm hc z hr (by linarith : r < 2 * r) h₁ h₂
  rcases hends with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact (iInf₂_le_of_le _ h.1 (iInf₂_le _ h')).trans (dist_le_len hQ ha' hb')
  · exact (iInf₂_le_of_le _ h'.1 (iInf₂_le _ h)).trans (dist_le_len hQ hb' ha')

theorem cross_le_cr (hF : F.IsLength) (hE : EucCont F) {z : Space d} {r : ℝ} (hr : 0 < r) : intSetDist F (shl z r) (lsph z r) (lsph z (2 * r)) ≤ cr F z r := by
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => le_of_forall_gt fun c hc => ?_
  rw [← ST.intDist_univ hF x y] at hc
  obtain ⟨Q, s, t, hQ, rfl, rfl, -, hL⟩ := Jon.exists_curve (V := univ) hc
  have hc' := hE Q s t hQ hL.ne_top
  obtain ⟨a', ha', b', hb', hab, hin, hends⟩ := Proofs.exists_arm hc' z hr (by linarith : r < 2 * r) ⟨s, left_mem_Icc.2 hQ.1, hx⟩ ⟨t, right_mem_Icc.2 hQ.1, hy.2⟩
  have hcur := isCurve_sub hQ ha'.1 hab.le hb'.2
  have hl : a' ∈ Icc a' b' := left_mem_Icc.2 hab.le
  have hr' : b' ∈ Icc a' b' := right_mem_Icc.2 hab.le
  refine lt_of_le_of_lt ?_ hL
  refine le_trans ?_ (len_mono _ Q ha'.1 hb'.2)
  rcases hends with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact (iInf₂_le_of_le _ h (iInf₂_le _ h')).trans (intDist_le_len_sub hcur (fun t ht => hin t ht) hl hr')
  · exact (iInf₂_le_of_le _ h' (iInf₂_le _ h)).trans (intDist_le_len_sub hcur (fun t ht => hin t ht) hr' hl)

theorem cr_le_cross (z : Space d) {r : ℝ} : cr F z r ≤ intSetDist F (shl z r) (lsph z r) (lsph z (2 * r)) :=
  le_iInf₂ fun x hx => le_iInf₂ fun y hy => (iInf₂_le_of_le x hx.1 (iInf₂_le y hy)).trans (le_int F _ x y)

/-- the cost in other coordinates and units -/
theorem cr_aff (c ϱ : PosReal) (z : Space d) : cr (affMet c ϱ z F) 0 1 = ENNReal.ofReal c * cr F z ϱ := by
  have h0 : affE ϱ z 0 = z := by rw [affE_apply, smul_zero, add_zero]
  have hA : cbox z (ϱ : ℝ) = affE ϱ z '' cbox 0 1 := Set.ext fun y => by
    obtain ⟨x, rfl⟩ := (affE ϱ z).surjective y
    have h := Skel.affE_mem_cbox (ϱ := ϱ) (z := z) (w := 0) (x := x) (t := 1)
    rw [h0, mul_one] at h
    rw [(affE ϱ z).injective.mem_set_image, h]
  have hB : lsph z (2 * (ϱ : ℝ)) = affE ϱ z '' lsph 0 (2 * 1) := Set.ext fun y => by
    obtain ⟨x, rfl⟩ := (affE ϱ z).surjective y
    have h := Skel.affE_mem_lsph (ϱ := ϱ) (z := z) (w := 0) (x := x) (t := 2)
    rw [h0, mul_comm] at h
    rw [(affE ϱ z).injective.mem_set_image, mul_one, h]
  have hc : ENNReal.ofReal (c : ℝ) ≠ 0 := (ENNReal.ofReal_pos.2 c.2).ne'
  rw [cr, cr, hA, hB]
  simp only [setDist, iInf_image, ENNReal.mul_iInf_of_ne hc ENNReal.ofReal_ne_top]
  rfl

/-! ### Measurability -/

theorem measurable_cr_D {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (z : Space d) (r : ℝ) : Measurable fun g => cr (D g) z r :=
  Nzr.measurable_setDist hD (isCompact_cbox _ _) (isCompact_lsph _ _)

theorem measurable_cr_T (ψ a : ℝ) (z : Space d) (r : ℝ) : Measurable fun φ : C(Space d, ℝ) => cr (pathMet ψ (nfld ψ a φ)) z r := by
  have h1 : Continuous fun φ : C(Space d, ℝ) => nfld ψ a φ := continuous_id.sub continuous_const
  have h2 : (fun φ : C(Space d, ℝ) => cr (pathMet ψ (nfld ψ a φ)) z r) = fun φ => setDist (lfppDist ψ (nfld ψ a φ)) (cbox z r) (lsph z (2 * r)) := funext fun φ => by
    have h3 : (pathMet ψ (nfld ψ a φ) : Space d × Space d → ℝ≥0∞) = lfppDist ψ (nfld ψ a φ) := funext fun p => pathMet_apply ψ _ p.1 p.2
    rw [h3]; rfl
  rw [h2]
  exact (ST.measurable_setDist_lfppDist ψ _ _).comp h1.measurable

theorem eucCont_T (ψ : ℝ) (φ : C(Space d, ℝ)) : EucCont (pathMet ψ φ) := eucCont_of (NonposCharge.Proofs.pathMet_isLocallyRegular ψ φ).continuous_val

end AlmostSureLFPP.Mso
