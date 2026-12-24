import ChargeContinuity.SkelQ
import ChargeContinuity.P2Det
import ChargeContinuity.P4

/-!
# `StQ5c`, the opening radius: the part for one realization

* `isRun_vis`: a visiting path for `w·M`, `1/X ≤ w ≤ X`, is a guarded path with length `X·time` and constant `X²` in every ball inside `𝓥`.
* `contact_reg`: so by `StD4`(b) its contacts are regular, with margin `c₁/X²`.
* `snap_of`: `Snap` for one realization, from `StD4`(b) at `t` and `StD1`(b) at `s`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Q5c
variable {d : ℕ} {M N : ExtMetric (Space d)} {w : Space d → ℝ} {Q : ℝ → Space d} {p q a b X u : ℝ} {x : Space d}

theorem isRun_vis (hX : 1 ≤ X) (hw : ∀ z ∈ insp (0 : Space d) 1, X⁻¹ ≤ w z ∧ w z ≤ X) (hQ : IsVis M w 0 1 Q p q) (hB : Metric.ball x u ⊆ insp 0 1) (ha : p ≤ a) (hab : a ≤ b) (hb : b ≤ q) :
    IsRun M (Metric.ball x u) (Metric.ball x u) (X ^ 2) Q (fun s => X * s) a b where
  le := hab
  cont := hQ.cont.mono (Icc_subset_Icc ha hb)
  mono := fun _ _ _ _ h => mul_le_mul_of_nonneg_left h (by linarith)
  arc := fun s s' h1 h2 h3 h4 => by
    have hX0 : 0 < X := by linarith
    have ht := hQ.time s s' (ha.trans h1) h2 (h3.trans hb) (h4.mono_right hB)
    have hP : IsPath M Q s s' := by
      by_contra hP
      rw [wlen, dite_eq_right hP] at ht
      exact ENNReal.ofReal_ne_top ht.symm
    refine ⟨hP, ?_⟩
    have h5 := (P2.le_wlen (w := w) hP fun r hr => (hw _ (hB (h4 hr))).1).trans_eq ht
    calc M.len Q s s' = ENNReal.ofReal X * (ENNReal.ofReal X⁻¹ * M.len Q s s') := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hX0.le, mul_inv_cancel₀ hX0.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal X * ENNReal.ofReal (s' - s) := mul_le_mul_right h5 _
      _ = ENNReal.ofReal (X * s' - X * s) := by rw [← ENNReal.ofReal_mul hX0.le, mul_sub]
  cmp := fun s s' h1 h2 h3 h4 h5 => by
    have hX0 : 0 < X := by linarith
    have h6 := (hQ.geo s s' (ha.trans h1) h2 (h3.trans hb) (hB h4) (hB h5)).trans ((P2.wdist_anti hB _ _).trans (P2.wdist_le_mul hX0 (fun r hr => (hw r (hB hr)).2) _ _))
    calc ENNReal.ofReal (X * s' - X * s) = ENNReal.ofReal X * ENNReal.ofReal (s' - s) := by rw [← ENNReal.ofReal_mul hX0.le, mul_sub]
      _ ≤ ENNReal.ofReal X * (ENNReal.ofReal X * intDist M (Metric.ball x u) (Q s) (Q s')) := mul_le_mul_right h6 _
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hX0.le, sq]

/-- between two times on the sphere `|z| = 5` about a contact at most the time `A` elapses -/
theorem exists_window {A τ : ℝ} (hQ : IsVis M w 0 1 Q p q) (hs : SpanLe Q p q 0 1 A) (hτ : τ ∈ Icc p q) (hn : ‖Q τ‖ ≤ 5) :
    ∃ a b, p ≤ a ∧ a ≤ τ ∧ τ ≤ b ∧ b ≤ q ∧ ‖Q a‖ = 5 ∧ ‖Q b‖ = 5 ∧ b - a ≤ A := by
  have h1 := hQ.left
  have h2 := hQ.right
  simp only [mul_one, sub_zero] at h1 h2
  obtain ⟨a, ha, ha'⟩ := intermediate_value_Icc' hτ.1 (hQ.cont.mono (Icc_subset_Icc le_rfl hτ.2)).norm ⟨hn, h1⟩
  obtain ⟨b, hb, hb'⟩ := intermediate_value_Icc hτ.2 (hQ.cont.mono (Icc_subset_Icc hτ.1 le_rfl)).norm ⟨hn, h2⟩
  simp only at ha' hb'
  exact ⟨a, b, ha.1, ha.2, hb.1, hb.2, ha', hb', hs a ⟨⟨ha.1, ha.2.trans hτ.2⟩, by simp [ha']⟩ b ⟨⟨hτ.1.trans hb.1, hb.2⟩, by simp [hb']⟩⟩

/-- `StD4`(b) for one realization, at `u = 1/2`, `K' = X²`, cap `X²` -/
def RegIn (M : ExtMetric (Space d)) (φ : PinDensity (Space d)) (g : Distr d) (q₁ δ k₀ X : ℝ) : Prop :=
  ∀ x ∈ Metric.closedBall (0 : Space d) 2, ∀ (γ : ℝ → Space d) (ℓ : ℝ → ℝ) (s₀ s₁ : ℝ), IsRun M (Metric.ball x (1 / 2)) (Metric.ball x (1 / 2)) (X ^ 2) γ ℓ s₀ s₁ → 1 / 2 ≤ ‖γ s₀ - x‖ → 1 / 2 ≤ ‖γ s₁ - x‖ →
    ℓ s₁ - ℓ s₀ ≤ X ^ 2 → x ∈ γ '' Icc s₀ s₁ → RegPt φ g q₁ δ 0 k₀ x

/-- **the contacts are regular** -/
theorem contact_reg {φ : PinDensity (Space d)} {g : Distr d} {q₁ δ k₀ τ : ℝ} (h4 : RegIn M φ g q₁ δ k₀ X) (hX : 1 ≤ X) (hw : ∀ z ∈ insp (0 : Space d) 1, X⁻¹ ≤ w z ∧ w z ≤ X) (hQ : IsVis M w 0 1 Q p q) (hs : SpanLe Q p q 0 1 X)
    (hτ : τ ∈ Icc p q) (h1 : 9 / 10 ≤ ‖Q τ‖) (h2 : ‖Q τ‖ ≤ 1) : RegPt φ g q₁ δ 0 k₀ (Q τ) := by
  obtain ⟨a, b, ha, haτ, hτb, hb, ha5, hb5, hab⟩ := exists_window hQ hs hτ (by linarith)
  have hB : Metric.ball (Q τ) (1 / 2) ⊆ insp 0 1 := fun z hz => by
    have h3 : ‖z - Q τ‖ < 1 / 2 := mem_ball_iff_norm.1 hz
    have h4 := norm_sub_norm_le (Q τ) z
    have h5 := norm_sub_norm_le z (Q τ)
    rw [norm_sub_rev] at h4
    constructor <;> simp only [gau, sub_zero] <;> linarith
  have far : ∀ y : Space d, ‖y‖ = 5 → 1 / 2 ≤ ‖y - Q τ‖ := fun y hy => by linarith [norm_sub_norm_le y (Q τ)]
  refine h4 (Q τ) (by rw [mem_closedBall_zero_iff]; linarith) Q _ a b (isRun_vis hX hw hQ hB ha (haτ.trans hτb) hb) (far _ ha5) (far _ hb5) ?_ (mem_image_of_mem Q ⟨haτ, hτb⟩)
  rw [← mul_sub, sq]
  exact mul_le_mul_of_nonneg_left hab (by linarith)

/-- **`Snap` for one realization**: `M = D_t^g`, `N = D_s^g`; `h4` is `StD4`(b) at `t`, `hj` is `StD1`(b) at `s` at the level `k`. -/
theorem snap_of {φ : PinDensity (Space d)} {gg : Distr d} {χ : ℝ → ℝ} {t s ρ δ k₀ ι F : ℝ} {k : ℕ} (hX : 1 ≤ X) (hρ1 : ρ ≤ 1 / 100)
    (h4 : RegIn M φ gg (chg χ t) (2 * δ) k₀ X) (hq : |chg χ t - chg χ s| ≤ δ) (hδ : 0 < δ) (hδX : δ ≤ X⁻¹) (hk₀ : X ≤ k₀)
    (hj : ∀ x ∈ Metric.closedBall (0 : Space d) 2, ∀ y ∈ Metric.closedBall (0 : Space d) 2, RegPt φ gg (chg χ s) δ X k₀ x → RegPt φ gg (chg χ s) δ X k₀ y → ‖x - y‖ ≤ msh k → intDist N (Metric.ball x (5 * msh k)) x y ≤ ENNReal.ofReal X⁻¹)
    (hkρ : 6 * msh k ≤ ρ / 8) (hι : 0 < ι) (hιk : 2 * ι ≤ msh k) (hιX : ι ≤ X⁻¹ / 10) (hFδ : F⁻¹ ≤ δ) (hF0 : 0 ≤ F) (hFk : k₀ ≤ F)
    {g : Space d} {s₀ w₀ : ℝ} {γ : ℝ → Space d} (hs₀ : 1 - 10 * ρ ≤ s₀) (hs₀' : s₀ ≤ 1 - 9 * ρ) (hw₀ : X⁻¹ ≤ w₀) (hw₀' : w₀ ≤ ρ / 100) (hγ : MapsTo γ (Icc 0 1) (Metric.closedBall g (ρ / 8)))
    (hreg : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ ‖γ τ‖ - s₀ → ‖γ τ‖ - s₀ ≤ 3 * w₀ → Reg2 φ gg χ t s X (γ τ)) : Snap M N (Reg2 φ gg χ t s F) g s₀ ρ w₀ X X⁻¹ X ι X⁻¹ γ := fun w _ hb Q p q hQ hsp τ hτ h1 h2 h3 => by
  have hx : RegPt φ gg (chg χ t) (2 * δ) 0 k₀ (Q τ) := contact_reg h4 hX hb hQ hsp hτ (by linarith [inv_pos.2 (zero_lt_one.trans_le hX)]) (by linarith)
  have hq' := abs_le.1 hq
  have hxs : RegPt φ gg (chg χ s) δ 0 k₀ (Q τ) := P4.regPt_move hx (by linarith)
  refine ⟨⟨hx.mono (by linarith) hF0 hFk, hxs.mono hFδ hF0 hFk⟩, ?_⟩
  obtain ⟨y, ⟨τ', hτ', rfl⟩, hy⟩ := (Metric.infDist_lt_iff ((nonempty_Icc.2 zero_le_one).image γ)).1 (h3.trans_lt (by linarith : ι < 2 * ι))
  have h5 : ‖Q τ - γ τ'‖ < 2 * ι := by rwa [← dist_eq_norm]
  have h6 := norm_sub_norm_le (Q τ) (γ τ')
  have h7 := norm_sub_norm_le (γ τ') (Q τ)
  rw [norm_sub_rev] at h7
  have h8 : 0 < w₀ := (inv_pos.2 (zero_lt_one.trans_le hX)).trans_le hw₀
  have hyr := (hreg τ' hτ' (by linarith) (by linarith)).2
  refine ⟨τ', hτ', le_trans (LQGMetric.MetricGeometry.internalEDist_anti (image_mono fun z hz => ?_) _ _)
    (hj (Q τ) (by rw [mem_closedBall_zero_iff]; linarith) (γ τ') (by rw [mem_closedBall_zero_iff]; linarith) (hxs.mono le_rfl (by linarith) le_rfl) (hyr.mono hδX le_rfl hk₀) (h5.le.trans hιk))⟩
  have h9 : dist z (Q τ) < 5 * msh k := hz
  have h10 : dist (γ τ') g ≤ ρ / 8 := hγ hτ'
  rw [Metric.mem_closedBall]
  linarith [dist_triangle z (Q τ) g, dist_triangle (Q τ) (γ τ') g]

end ChargeContinuity.Q5c
