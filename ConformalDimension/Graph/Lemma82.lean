import ConformalDimension.Graph.Weights

/-!
# Lemma 8.2: `τ_27 ≤ v_j` and the comparison of `τ` at nearby points (blueprint A Node A8.L82; packet PA-2)

Standing hypotheses (SH): `D.IsLength`, `[ProperSpace D.Space]`; parameters (PA), `R₀ > 0` (the paper: `R₀ = 1`).

* **Lemma 8.2 (i)** (`tau27_le_vWeight`): `τ_27(x, j) ≤ v_j(x)` (`b = 1`); also `≤ v_j^{(b)}(x)` for `b ≥ 1`
  (`tau27_le_vWeight_of_one_le`).
  Proof: if `¬F_*(x, j)`, `v_j = 1`. Otherwise, for `D(x, y) ≤ 27 r ≤ R/16`, (2.2) gives `F̃(y, j)`; with
  `U = out_x H•_{64r}(x)`, `V = in_x H°_{u/2}(x) > 0`: `B_{4r}(y) ⊆ B̄_{31r}(x) ⊆ H•_{64r}(x)` so
  `diam_E B_{4r}(y) ≤ 2U` and `|y − x| ≤ U`; `H°_{u/2}(x) ⊆ H°_u(y)` (as `27r ≤ u/2`) so `in_y H°_u(y) ≥ V − |y − x|`;
  hence `σ(y, j) ≤ 4U/V` (two cases `V > 2U`, `V ≤ 2U`), and `τ_27 ≤ min(1, η + 8U/V) ≤ v_j`.
* **Lemma 8.2 (ii)** (`tau26_le_tau27`): `τ_26(x, j) ≤ τ_27(z, j)` when `D(x, z) ≤ r_N/3` and `j ≤ N`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory

namespace ConformalDimension.Graph

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull

variable {d : ℕ} {D : ContMetric d}

/-- `F_*(x, j)` forces `d ≥ 1`: a hull sphere of positive `D`-diameter has two distinct points. -/
theorem pos_of_fStar {α ζ R₀ : ℝ} {j : ℤ} {x : Rd d} (hα : 0 < α) (hR₀ : 0 < R₀) (hF : FStar D α ζ R₀ j x) :
    0 < d := by
  obtain ⟨v, -, hv⟩ := nonempty_of_measure_ne_zero hF.ne'
  have hv' : 32 * uScale α ζ R₀ j < dDiam D (hullSphere D x v) := hv
  have hu := uScale_pos (ζ := ζ) hα hR₀ j
  have hpos : 0 < dDiam D (hullSphere D x v) := lt_trans (by linarith) hv'
  obtain ⟨z, -, w, -, hzw⟩ := exists_lt_metric_of_lt_dDiam D le_rfl hpos
  exact pos_of_ne (x := z) (y := w) fun h => by rw [h, D.apply_self] at hzw; exact lt_irrefl _ hzw

/-- **Lemma 8.2 (i)**: `τ_27(x, j) ≤ v_j(x)` (the weight `v_j` of (5.1) centred at `x`, `b = 1`; the paper's case is
`R₀ = 1`). -/
theorem tau27_le_vWeight (hL : D.IsLength) [ProperSpace D.Space] {α ζ η R₀ : ℝ} (hP : ParamsA α ζ η)
    (hR₀ : 0 < R₀) (j : ℤ) (x : Rd d) : tauW D α ζ η R₀ 27 j x ≤ vWeight D α ζ η R₀ 1 j x := by
  set r := rScale α R₀ j with hrdef
  set u := uScale α ζ R₀ j with hudef
  have hr : 0 < r := hP.r_pos hR₀ j
  have hu : 0 < u := hP.u_pos hR₀ j
  have h54 : 54 * r ≤ u := hP.r54_le_u hR₀ j
  by_cases hF : FStar D α ζ R₀ j x
  swap
  · rw [vWeight_eq_one_of_not hP.eta_pos.le fun h => hF (fStarB_one_iff.1 h)]
    exact tauW_le_one _ _
  have hd : 0 < d := pos_of_fStar hP.alpha_pos hR₀ hF
  rw [vWeight_of_fStarB (fStarB_one_iff.2 hF)]
  set U := outRad x (hullClosed D x (64 * 1 * r)) with hUdef
  set V := inRad x (hullOpen D x (u / 2)) with hVdef
  have hV : 0 < V := inRad_hullOpen_pos hd hL x (by linarith)
  have hU : 0 ≤ U := outRad_nonneg _ _
  have hHb : Bornology.IsBounded (hullClosed D x (64 * 1 * r)) := isBounded_hullClosed x _
  have hbound : ∀ y, D.1 (x, y) ≤ 27 * r → sigmaW D α ζ R₀ j y ≤ 4 * U / V := by
    intro y hy
    have hFy : FTilde D α ζ R₀ j y :=
      fTilde_of_fStar hL hP.alpha_pos hR₀ hP.C1 hF (hy.trans (hP.r27_le hR₀.le j))
    rw [sigmaW_of_fTilde hFy]
    have hball : ∀ z, D.1 (y, z) < 4 * r → ‖z - x‖ ≤ U := fun z hz => by
      refine norm_sub_le_outRad hHb (closedBallD_subset_hullClosed x _ ?_)
      show D.1 (x, z) ≤ 64 * 1 * r
      have := D.apply_triangle x y z
      linarith
    have hdiam : Metric.diam {z | D.1 (y, z) < 4 * r} ≤ 2 * U := by
      refine Metric.diam_le_of_forall_dist_le (by linarith) fun z hz z' hz' => ?_
      rw [dist_eq_norm]
      calc ‖z - z'‖ = ‖(z - x) - (z' - x)‖ := by congr 1; abel
        _ ≤ ‖z - x‖ + ‖z' - x‖ := norm_sub_le _ _
        _ ≤ U + U := add_le_add (hball z hz) (hball z' hz')
        _ = 2 * U := by ring
    have hxy : ‖y - x‖ ≤ U := hball y (by rw [D.apply_self]; linarith)
    have hin : V - ‖y - x‖ ≤ inRad y (hullOpen D y u) := by
      obtain ⟨q, hq⟩ := exists_notMem_hullClosed (D := D) hd y u
      have hq' : q ∉ hullOpen D y u := fun h => hq (hullOpen_subset_hullClosed y u h)
      refine le_of_forall_nonneg_lt_le (inRad_nonneg _ _) fun c hc0 hc => ?_
      have h1 : Metric.ball x (c + ‖y - x‖) ⊆ hullOpen D x (u / 2) := ball_subset_of_lt_inRad (by linarith)
      have h2 : hullOpen D x (u / 2) ⊆ hullOpen D y u := hullOpen_subset_hullOpen_center (by linarith)
      refine le_inRad hq' hc0 fun z hz => h2 (h1 ?_)
      rw [Metric.mem_ball] at hz ⊢
      calc dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
        _ < c + ‖y - x‖ := by rw [dist_eq_norm y x]; linarith
    rcases le_or_gt V (2 * U) with hV2 | hV2
    · calc min 1 _ ≤ 1 := min_le_left _ _
        _ ≤ 4 * U / V := by rw [le_div_iff₀ hV]; linarith
    · have hpos : 0 < V - U := by linarith
      have hin' : V - U ≤ inRad y (hullOpen D y u) := by linarith
      calc min 1 _ ≤ Metric.diam {z | D.1 (y, z) < 4 * r} / inRad y (hullOpen D y u) := min_le_right _ _
        _ ≤ 2 * U / (V - U) := div_le_div₀ (by linarith) hdiam hpos hin'
        _ ≤ 4 * U / V := by rw [div_le_div_iff₀ hpos hV]; nlinarith
  have hsup : sSup (sigmaW D α ζ R₀ j '' {y | D.1 (x, y) ≤ 27 * r}) ≤ 4 * U / V :=
    Real.sSup_le (by rintro _ ⟨y, hy, rfl⟩; exact hbound y hy) (div_nonneg (by linarith) hV.le)
  unfold tauW
  refine min_le_min_left 1 ?_
  have hUV : 0 ≤ U / V := div_nonneg hU hV.le
  have e1 : 4 * U / V = 4 * (U / V) := mul_div_assoc _ _ _
  have e2 : 128 * U / V = 128 * (U / V) := mul_div_assoc _ _ _
  rw [e2]
  rw [e1] at hsup
  linarith

/-- **Lemma 8.2 (i)** for the multiplier form: `τ_27(x, j) ≤ v_j^{(b)}(x)` for every `b ≥ 1`. -/
theorem tau27_le_vWeight_of_one_le (hL : D.IsLength) [ProperSpace D.Space] {α ζ η R₀ : ℝ} (hP : ParamsA α ζ η)
    (hR₀ : 0 < R₀) {b : ℝ} (hb : 1 ≤ b) (j : ℤ) (x : Rd d) :
    tauW D α ζ η R₀ 27 j x ≤ vWeight D α ζ η R₀ b j x :=
  (tau27_le_vWeight hL hP hR₀ j x).trans (vWeight_mono_b hP.alpha_pos hR₀.le hb x)

/-- **Lemma 8.2 (ii)**: if `D(x, z) ≤ r_N/3` and `j ≤ N` then `τ_26(x, j) ≤ τ_27(z, j)`. -/
theorem tau26_le_tau27 {α ζ η R₀ : ℝ} (hP : ParamsA α ζ η) (hR₀ : 0 ≤ R₀) {j N : ℤ} (hjN : j ≤ N)
    {x z : Rd d} (hxz : D.1 (x, z) ≤ rScale α R₀ N / 3) :
    tauW D α ζ η R₀ 26 j x ≤ tauW D α ζ η R₀ 27 j z := by
  refine tauW_le_tauW fun y hy => ?_
  have hy' : D.1 (x, y) ≤ 26 * rScale α R₀ j := hy
  show D.1 (z, y) ≤ 27 * rScale α R₀ j
  have h1 := hP.rScale_anti hR₀ hjN
  have h2 := D.apply_triangle z x y
  rw [D.apply_comm z x] at h2
  have hr : 0 ≤ rScale α R₀ j := mul_nonneg hR₀ (Real.rpow_nonneg hP.alpha_pos.le _)
  linarith

end ConformalDimension.Graph
