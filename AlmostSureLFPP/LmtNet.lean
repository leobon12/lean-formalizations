import AlmostSureLFPP.LmtReg

/-!
# Step B7, third part: all weights at once

* `exists_net`: finitely many of the directions `f_i` are uniformly close on `Q_3` to every weight in `Wgt d B`.
* `match_change`: the local match for the weight `f` gives the one for a close weight `g`, with slightly worse accuracies.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Lmt
open Skel
variable {d : ℕ}

/-- **Finite net of weights** -/
theorem exists_net {f : ℕ → C(Space d, ℝ)} (hf : IsDir f) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 < t) : ∃ F : Finset ℕ, ∀ g ∈ Wgt d B, ∃ i ∈ F, ∀ x ∈ cbox (0 : Space d) 3, |f i x - g x| ≤ t := by
  set e : ℝ := t / (4 * (2 * B + 1)) with he
  have he0 : 0 < e := by positivity
  have he1 : B * e ≤ t / 8 := by
    rw [he, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨X, hX, hXf, hcov⟩ := (isCompact_cbox (0 : Space d) 3).finite_cover_balls he0
  have : Fintype X := hXf.fintype
  let G : C(Space d, ℝ) → (X → ℝ) := fun g x => g x
  have h380 : cbox (0 : Space d) 3 ⊆ cbox 0 80 := fun x hx i => (hx i).trans (by norm_num)
  have hG : TotallyBounded (G '' Wgt d B) := by
    refine (isCompact_closedBall (0 : X → ℝ) B).totallyBounded.subset ?_
    rintro _ ⟨g, hg, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB]
    exact fun x => hg.1 _ (h380 (hX x.2))
  obtain ⟨T, hT, hTf, hTc⟩ := Metric.finite_approx_of_totallyBounded hG (t / 4) (by positivity)
  have hT' : ∀ y ∈ T, ∃ g : C(Space d, ℝ), g ∈ Wgt d B ∧ G g = y := fun y hy => hT hy
  choose! γ hγ hγ' using hT'
  choose i hi using fun g : C(Space d, ℝ) => hf g 3 (t / 4) (by positivity)
  refine ⟨hTf.toFinset.image fun y => i (γ y), fun g hg => ?_⟩
  obtain ⟨y, hy, hgy⟩ := mem_iUnion₂.1 (hTc (mem_image_of_mem G hg))
  refine ⟨i (γ y), Finset.mem_image_of_mem _ (hTf.mem_toFinset.2 hy), fun x hx => ?_⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcov hx)
  rw [← hγ' y hy, Metric.mem_ball, dist_pi_lt_iff (by positivity)] at hgy
  have h1 : |g z - γ y z| < t / 4 := hgy ⟨z, hz⟩
  have h2 : ‖x - z‖ ≤ e := by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hxz).le
  have h3 : B * ‖x - z‖ ≤ t / 8 := (mul_le_mul_of_nonneg_left h2 hB).trans he1
  have h4 := (hg.2 x (h380 hx) z (h380 (hX hz))).trans h3
  have h5 := ((hγ y hy).2 x (h380 hx) z (h380 (hX hz))).trans h3
  have h6 := hi (γ y) x hx
  rw [abs_le] at h4 h5 h6 ⊢
  rw [abs_lt] at h1
  constructor <;> linarith [h1.1, h1.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

/-- accuracies which are lost under a small change of the weight -/
theorem exists_small (ψ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) : ∃ t : ℝ, 0 < t ∧ Real.exp (ψ * t) ≤ 2 ∧ Real.exp (ψ * t) * Real.exp (ψ * t) * (1 + ζ / 2) ≤ 1 + ζ := by
  have h1 : Continuous fun t : ℝ => Real.exp (ψ * t) := by fun_prop
  have h2 : Continuous fun t : ℝ => Real.exp (ψ * t) * Real.exp (ψ * t) * (1 + ζ / 2) := by fun_prop
  have e1 := (h1.tendsto 0).eventually (Iio_mem_nhds (show Real.exp (ψ * 0) < 2 by norm_num))
  have e2 := (h2.tendsto 0).eventually (Iio_mem_nhds (show Real.exp (ψ * 0) * Real.exp (ψ * 0) * (1 + ζ / 2) < 1 + ζ by simp; linarith))
  obtain ⟨t, ⟨h3, h4⟩, h5⟩ := (((e1.and e2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨t, h5, le_of_lt h3, le_of_lt h4⟩

theorem shl_sub : shl (0 : Space d) 1 ⊆ cbox 0 3 := fun x hx i => (hx.1 i).trans (by norm_num)

theorem buf_sub : buf (0 : Space d) 1 ⊆ cbox 0 3 := fun x hx i => (hx.1 i).le.trans (by norm_num)

/-- **Change of the weight in the local match** -/
theorem match_change {ψ : ℝ} (hψ : 0 < ψ) {E E' : ExtMetric (Space d)} (hE : IsLocallyRegular E) (hE' : IsLocallyRegular E') {f g : C(Space d, ℝ)} {t cap η ζ : ℝ} (hcap : 0 < cap) (hζ : 0 < ζ)
    (hfg : ∀ x ∈ cbox (0 : Space d) 3, |f x - g x| ≤ t) (h1 : Real.exp (ψ * t) ≤ 2) (h2 : Real.exp (ψ * t) * Real.exp (ψ * t) * (1 + ζ / 2) ≤ 1 + ζ)
    (h : LocalMatch (wt ψ E f) (wt ψ E' f) 1 1 0 1 (2 * cap) η (ζ / 2)) : LocalMatch (wt ψ E g) (wt ψ E' g) 1 1 0 1 cap η ζ := by
  intro P a b hP hl
  have hx := Real.exp_pos (ψ * t)
  obtain ⟨hc, hc'⟩ := len_change hψ hE g f hP.toFinCurve fun x hx => (le_abs_self _).trans (hfg x (shl_sub hx))
  obtain ⟨P', a', b', hP', ha, hb, hlen⟩ := h P a b ⟨hc, hP.left, hP.right⟩ (by
    refine hc'.trans ((mul_le_mul_right hl _).trans ?_)
    rw [← ENNReal.ofReal_mul hx.le]
    exact ENNReal.ofReal_le_ofReal (by nlinarith))
  obtain ⟨hd, hd'⟩ := len_change hψ hE' f g hP' fun x hx => (neg_le_abs _).trans' (by linarith) |>.trans (hfg x (buf_sub hx))
  refine ⟨P', a', b', hd, ha, hb, hd'.trans ?_⟩
  simp only [mul_one, div_one] at hlen ⊢
  calc ENNReal.ofReal (Real.exp (ψ * t)) * (wt ψ E' f).len P' a' b'
      ≤ ENNReal.ofReal (Real.exp (ψ * t)) * (ENNReal.ofReal (1 + ζ / 2) * (ENNReal.ofReal (Real.exp (ψ * t)) * (wt ψ E g).len P a b) + ENNReal.ofReal (ζ / 2)) := by gcongr; exact hlen.trans (by gcongr)
    _ = ENNReal.ofReal (Real.exp (ψ * t) * Real.exp (ψ * t) * (1 + ζ / 2)) * (wt ψ E g).len P a b + ENNReal.ofReal (Real.exp (ψ * t) * (ζ / 2)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hx.le, ENNReal.ofReal_mul hx.le]; ring
    _ ≤ _ := by gcongr; nlinarith

end AlmostSureLFPP.Lmt
