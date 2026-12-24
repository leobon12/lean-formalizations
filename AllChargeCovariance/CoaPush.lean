import AllChargeCovariance.CoaVec
import AllChargeCovariance.CoaLowDefs
import AllChargeCovariance.ChaFinal
import AllChargeCovariance.CloPush
import AllChargeCovariance.AdmFinal

/-!
# The transported bump, and the constant of the transported field

* `near8`, `chart_escape`: a chart with `|p| ≥ 4096 d` moves the points of `cbox 0 8` by at most `1/16`.
* `exists_bump`: one bump `ρ₀` on the unit ball; `isBumpAt_push`: the transported bump `|det Dψ_p| · (ρ₀ ∘ ψ_p)` is a bump at `0` of scale `1`, with one constant for all charts.
* `pairing_rep`: `⟨g', ρ₀⟩ = ⟨η, χ⟩ + ∫ ρ₀ q log λ` for a field `g'` which represents `η^φ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal Distributions

namespace AllChargeCovariance.Coa

attribute [local instance] cylinder

variable {d : ℕ}

theorem near8 (hd : 0 < d) {p x : Space d} (hp : 4096 * (d : ℝ) ≤ ‖p‖) (hx : x ∈ cbox (0 : Space d) 8) :
    16 * ‖x‖ ≤ ‖p‖ ∧ ‖Cha.psi p x - x‖ ≤ 1 / 16 ∧ |Real.log (Cha.lamP p x)| ≤ 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hp0 : 0 < ‖p‖ := by linarith
  have h0 : p ≠ 0 := norm_pos_iff.1 hp0
  have h1 := Cha.norm_le_of_cbox (by norm_num) hx
  have h2 := Cha.norm_sq_le_of_cbox hx
  have h3 : 16 * ‖x‖ ≤ ‖p‖ := by linarith
  refine ⟨h3, (Cha.norm_psi_sub_le h0 h3).trans ?_, (Cha.abs_log_lamP_le h0 h3).trans ?_⟩
  · rw [div_le_iff₀ hp0]; linarith
  · rw [← mul_div_assoc, div_le_iff₀ hp0]; linarith

theorem ne_zero_of_big (hd : 0 < d) {p : Space d} (hp : 4096 * (d : ℝ) ≤ ‖p‖) : p ≠ 0 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  exact norm_pos_iff.1 (by linarith)

theorem cbox8_subset_away (hd : 0 < d) {p : Space d} (hp : 4096 * (d : ℝ) ≤ ‖p‖) : cbox (0 : Space d) 8 ⊆ Cha.away p :=
  fun _ hx => Cha.near_ne (ne_zero_of_big hd hp) (near8 hd hp hx).1

theorem psi_mem_cbox (hd : 0 < d) {p : Space d} (hp : 4096 * (d : ℝ) ≤ ‖p‖) {r : ℝ} (hr : r ≤ 8) {x : Space d} (hx : x ∈ cbox (0 : Space d) r) :
    Cha.psi p x ∈ cbox (0 : Space d) (r + 1 / 16) := fun i => by
  have h1 := Cha.mem_cbox_of_norm (near8 hd hp fun i => (hx i).trans hr).2.1 i
  have h2 := hx i
  have h3 := abs_sub_le (Cha.psi p x i) (x i) ((0 : Space d) i)
  linarith

/-- `ψ_p(cbox 0 8) ⊇ cbox 0 5`. -/
theorem cbox5_subset (hd : 0 < d) {p : Space d} (hp : 4096 * (d : ℝ) ≤ ‖p‖) : cbox (0 : Space d) 5 ⊆ Cha.psi p '' cbox (0 : Space d) 8 := fun y hy => by
  have hp' : 4096 * (d : ℝ) ≤ ‖-p‖ := by rwa [norm_neg]
  refine ⟨Cha.psi (-p) y, fun i => (psi_mem_cbox hd hp' (by norm_num) hy i).trans (by norm_num), ?_⟩
  have h := Cha.psi_neg_psi (neg_ne_zero.2 (ne_zero_of_big hd hp)) (x := y) (cbox8_subset_away hd hp' fun i => (hy i).trans (by norm_num))
  rwa [neg_neg] at h

/-- Points at distance `1/4` from `x ∈ cbox 0 3` have images at distance `1/8`, also the far ones. -/
theorem chart_escape (hd : 0 < d) {p : Space d} (hp : 4096 * (d : ℝ) ≤ ‖p‖) {x y : Space d} (hx : x ∈ cbox (0 : Space d) 3) (hyp : y ≠ p) (hy : y ∉ obox x (1 / 4)) :
    Cha.psi p x ∈ cbox (0 : Space d) 4 ∧ Cha.psi p y ∉ obox (Cha.psi p x) (1 / 8) := by
  have hp' : 4096 * (d : ℝ) ≤ ‖-p‖ := by rwa [norm_neg]
  have h1 : Cha.psi p x ∈ cbox (0 : Space d) 4 := fun i => (psi_mem_cbox hd hp (by norm_num) hx i).trans (by norm_num)
  refine ⟨h1, fun h => hy fun i => ?_⟩
  have h2 : Cha.psi p y ∈ cbox (0 : Space d) 8 := fun i => by
    have := abs_sub_le (Cha.psi p y i) (Cha.psi p x i) ((0 : Space d) i)
    have := (h i).le; have := h1 i; linarith
  have h3 := Cha.mem_cbox_of_norm (near8 hd hp' h2).2.1 i
  rw [Cha.psi_neg_psi (ne_zero_of_big hd hp) hyp] at h3
  have h4 := Cha.mem_cbox_of_norm (near8 hd hp fun i => (hx i).trans (by norm_num)).2.1 i
  have h5 := h i
  have e : y i - x i = (y i - Cha.psi p y i) + (Cha.psi p y i - Cha.psi p x i) + (Cha.psi p x i - x i) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans_lt ?_
  linarith

/-- One bump for all charts. -/
theorem exists_bump (d : ℕ) : ∃ (ρ₀ : Test d) (A : ℝ), 0 ≤ A ∧ ∫ x, ρ₀ x = 1 ∧ (∀ y, 0 ≤ ρ₀ y) ∧ (∀ y, ρ₀ y ≠ 0 → ‖y‖ ≤ 1) ∧ (∀ y, ρ₀ y ≤ A) ∧
    ∀ B : Opens (Space d), Metric.closedBall 0 1 ⊆ (B : Set (Space d)) → ∃ ρ : 𝓓(B, ℝ), ∀ y, ρ y = ρ₀ y := by
  let b : ContDiffBump (0 : Space d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let F : ∀ B : Opens (Space d), Metric.closedBall 0 1 ⊆ (B : Set (Space d)) → 𝓓(B, ℝ) := fun B hB =>
    ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, (b.tsupport_normed_eq (μ := volume)).trans_subset hB⟩
  obtain ⟨A, hA⟩ := b.continuous_normed (μ := volume) |>.bounded_above_of_compact_support b.hasCompactSupport_normed
  refine ⟨F ⊤ (subset_univ _), A, (norm_nonneg _).trans (hA 0), b.integral_normed, b.nonneg_normed, fun y hy => ?_, fun y => (le_abs_self _).trans (hA y),
    fun B hB => ⟨F B hB, fun _ => rfl⟩⟩
  have h1 : y ∈ tsupport (b.normed volume) := subset_tsupport _ hy
  rw [b.tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right] at h1
  exact h1

section Push
variable {ρ₀ : Test d} {A : ℝ}

/-- The transported bump `|det Dφ| (ρ ∘ φ)` as a test function on `ℝ^d`. -/
def back {U V : Opens (Space d)} (φ : ConformalDiffeo U V) {B : Opens (Space d)} (hB : B ≤ V) (ρ : 𝓓(B, ℝ)) : Test d := Adm.ext (Adm.preB φ B) ((Adm.invOn φ hB).pushTest ρ)

/-- **`IsBumpAt` for the transported bump**, uniformly in the chart. -/
theorem isBumpAt_push (hd : 0 < d) (hA : 0 ≤ A) (h1 : ∫ x, ρ₀ x = 1) (h0 : ∀ y, 0 ≤ ρ₀ y) (hs : ∀ y, ρ₀ y ≠ 0 → ‖y‖ ≤ 1) (hh : ∀ y, ρ₀ y ≤ A)
    {p : Space d} (hp0 : p ≠ 0) (hp : 4096 * (d : ℝ) ≤ ‖p‖) {B : Opens (Space d)} (hB : B ≤ Cha.away (-p)) {ρ : 𝓓(B, ℝ)} (hρ : ∀ y, ρ y = ρ₀ y) :
    IsBumpAt (2 + (8 / 7) ^ d * A) 1 0 (back (Cha.chart hp0) hB ρ) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK : 0 ≤ (8 / 7 : ℝ) ^ d * A := by positivity
  set φ := Cha.chart hp0 with hφ
  have hval : ∀ y, back φ hB ρ y = (Adm.invOn φ hB).pushFun ρ y := fun y => by
    rw [back, Adm.ext_coe]; rfl
  have hint : ∫ y, back φ hB ρ y = 1 := by
    rw [back, Adm.ext_coe, Adm.integral_push_one, ← h1]
    exact integral_congr_ae (ae_of_all _ hρ)
  have hcase : ∀ y, back φ hB ρ y = 0 ∨ (y ∈ Cha.away p ∧ back φ hB ρ y = |(fderiv ℝ φ.toFun y).det| * ρ₀ (Cha.psi p y)) := fun y => by
    by_cases hy : y ∈ Adm.preB φ B
    · right
      refine ⟨hy.1, ?_⟩
      rw [hval, ConformalDiffeo.pushFun_of_mem _ _ hy, hρ]; rfl
    · left
      rw [hval, ConformalDiffeo.pushFun_of_notMem _ _ hy]
  have hpos : ∀ y, 0 ≤ back φ hB ρ y := fun y => by
    rcases hcase y with h | ⟨-, h⟩
    · rw [h]
    · rw [h]; exact mul_nonneg (abs_nonneg _) (h0 _)
  have hsup : ∀ y, back φ hB ρ y ≠ 0 → y ∈ Cha.away p ∧ ‖y‖ ≤ 2 := fun y hy => by
    rcases hcase y with h | ⟨h2, h⟩
    · exact absurd h hy
    · have h3 := hs _ (right_ne_zero_of_mul (h ▸ hy))
      have hp' : 4096 * (d : ℝ) ≤ ‖-p‖ := by rwa [norm_neg]
      have h4 := (near8 hd hp' (x := Cha.psi p y) fun i => ((Cha.mem_cbox_of_norm (x := 0) (r := 1) (by rwa [sub_zero])) i).trans (by norm_num)).2.1
      rw [Cha.psi_neg_psi hp0 h2] at h4
      have h5 := norm_add_le (y - Cha.psi p y) (Cha.psi p y)
      rw [sub_add_cancel] at h5
      exact ⟨h2, by linarith⟩
  refine ⟨fun y hy => ?_, fun y => ?_, ?_, hint⟩
  · rw [sub_zero, mul_one]; linarith [(hsup y hy).2]
  · rw [one_pow, inv_one, mul_one, abs_of_nonneg (hpos y)]
    by_cases hy : back φ hB ρ y = 0
    · rw [hy]; positivity
    · obtain ⟨h2, h3⟩ := hsup y hy
      obtain ⟨-, h⟩ := (hcase y).resolve_left hy
      have h4 := Cha.lamP_le hp0 (x := y) (by linarith)
      have h5 := (Cha.lamP_pos hp0 h2).le
      rw [h, Clo.jac_eq hd, hφ, Cha.chart_lam hd hp0 h2]
      calc _ ≤ (8 / 7 : ℝ) ^ d * A := mul_le_mul (pow_le_pow_left₀ h5 h4 d) (hh _) (h0 _) (by positivity)
        _ ≤ _ := by linarith
  · have e : ∫ y, |back φ hB ρ y| = 1 := by
      rw [← hint]; exact integral_congr_ae (ae_of_all _ fun y => abs_of_nonneg (hpos y))
    rw [e]; linarith

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The average of a field which represents `η^φ`. -/
theorem pairing_rep {U V : Opens (Space d)} {φ : ConformalDiffeo U V} {q : ℝ} {N : Opens (Space d)} {η : Ω → Distribution d} {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {π : Ω' → Ω}
    {g' : Ω' → Distribution d} (h : Pul.IsRep q φ N P η P' π g') {ρ : 𝓓(Glu.img φ N, ℝ)} (hρ : ∀ y, ρ y = ρ₀ y) :
    ∀ᵐ ω' ∂P', g' ω' ρ₀ = η (π ω') (back φ (Glu.img_le φ N) ρ) + ∫ x, ρ₀ x * (q * Real.log (φ.symm.lam x)) := by
  filter_upwards [h.eq] with ω' he
  have h1 := congrArg (fun T : 𝓓'(Glu.img φ N, ℝ) => T ρ) he
  rw [Adm.restr_confPush_apply q φ (Glu.img_le φ N)] at h1
  have e : Adm.ext (Glu.img φ N) ρ = ρ₀ := by ext y; rw [Adm.ext_coe]; exact hρ y
  have h2 : restr (Glu.img φ N) (g' ω') ρ = g' ω' ρ₀ := by rw [← e]; rfl
  have hle : Adm.preB φ (Glu.img φ N) ≤ U := fun _ hx => hx.1
  rw [ST.restr_restr hle le_top, h2] at h1
  rw [h1]
  refine congrArg₂ (· + ·) rfl ?_
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [hρ])

end Push
end AllChargeCovariance.Coa
