import PositiveQMetric.Prelim.E24Geometry
import PositiveQMetric.Field.WhiteNoise
import HigherDimLFPP.Field.OscBlock

noncomputable section

open Set Classical HigherDimLFPP

namespace PositiveQMetric

/-- Exactly the source spatial footprint `z+rU+B^Eucl_(δr)`. -/
def e24Footprint {d : ℕ} (U : Set (Rd d)) (δ : ℝ) (z : Rd d) (r : Scale) : Set (Rd d) :=
  {y | ∃ u ∈ U, ∃ v : Rd d, ‖v‖ < δ*r.1 ∧ y = z+r.1 • u+v}

theorem e24_footprint_shell {d : ℕ} {U : Set (Rd d)} {a b δ κ : ℝ}
    (hU : ∀ u ∈ U, a < ‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖ < b)
    {r : Scale} {x z y : Rd d} (hz : ‖WithLp.ofLp (z-x)‖ ≤ κ*r.1)
    (hy : y ∈ e24Footprint U δ z r) :
    (a-δ-κ)*r.1 < ‖WithLp.ofLp (y-x)‖ ∧
      ‖WithLp.ofLp (y-x)‖ < (b+δ+κ)*r.1 := by
  obtain ⟨u, hu, v, hv, rfl⟩ := hy
  have hv' : ‖WithLp.ofLp v‖ ≤ δ*r.1 := by
    have h := Osc.norm_ofLp_sub_le v (0 : Rd d)
    simp only [sub_zero, WithLp.ofLp_zero] at h
    exact h.trans hv.le
  simpa only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub] using
    e24_buffered_shell (E := Fin d → ℝ) (x := WithLp.ofLp x) (z := WithLp.ofLp z)
      (u := WithLp.ofLp u) (v := WithLp.ofLp v) r.2 (hU u hu)
      (by simpa only [WithLp.ofLp_sub] using hz) hv'

/-- Choose the source proximity κ and one separation L from geometry alone,
before selecting any probability exponent. -/
theorem e24_annular_parameters {a b δ : ℝ} (ha : 0 < a) (hab : a < b)
    (hδ : 0 ≤ δ) (hsmall : δ < a/8) :
    ∃ κ : ℝ, 0 < κ ∧ κ < a/8 ∧ ∃ L : ℕ, 1 ≤ L ∧
      0 < a-δ-κ ∧ (b+δ+κ)*(1/2:ℝ)^L < a-δ-κ := by
  let κ := a/16
  have hk : 0 < κ := by dsimp [κ]; positivity
  have hA : 0 < a-δ-κ := by dsimp [κ]; linarith
  have hB : 0 < b+δ+κ := by linarith
  obtain ⟨L, hL, hsep⟩ := e24_exists_scale_separation hA hB
  exact ⟨κ, hk, by dsimp [κ]; linarith, L, hL, hA, hsep⟩

/-- The actual fine-noise footprints are pairwise disjoint. Centers may
shift at each radius, as long as they remain near a common surrounded point. -/
theorem e24_footprints_disjoint {d N : ℕ} {U : Set (Rd d)} {a b δ κ : ℝ} {L : ℕ}
    (hU : ∀ u ∈ U, a < ‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖ < b)
    (hB : 0 ≤ b+δ+κ) (hsep : (b+δ+κ)*(1/2:ℝ)^L ≤ a-δ-κ)
    (r : Fin N → Scale) (z : Fin N → Rd d) (x : Rd d)
    (hclose : ∀ i, ‖WithLp.ofLp (z i-x)‖ ≤ κ*(r i).1)
    (hstep : ∀ i j, i<j → (r j).1 ≤ (1/2:ℝ)^L*(r i).1) :
    Pairwise (fun i j => Disjoint (e24Footprint U δ (z i) (r i))
      (e24Footprint U δ (z j) (r j))) := by
  have ho (i j : Fin N) (hij : i<j) :
      Disjoint (e24Footprint U δ (z i) (r i)) (e24Footprint U δ (z j) (r j)) := by
    apply Set.disjoint_left.2
    intro y hy hy'
    have h₁ := (e24_footprint_shell hU (hclose i) hy).1
    have h₂ := (e24_footprint_shell hU (hclose j) hy').2
    have hs := mul_le_mul_of_nonneg_left (hstep i j hij) hB
    have ht := mul_le_mul_of_nonneg_right hsep (r i).2.le
    nlinarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact ho i j h
  · exact (ho j i h).symm

end PositiveQMetric
