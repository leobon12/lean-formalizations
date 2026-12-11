import ParameterizedWalk.Joint.WindowLaplace
import ParameterizedWalk.Joint.BallExitTime

/-!
# Convergence of the Laplace transform at the sampling time (Paper Lemma 6.12, Prop 6.5)

Blueprint W4 §6.1.2. The walk `𝓧 n` is a parameterized walk on the reference graph of the outer set `U₀`, `B = B_R(x₀)` a
ball with closure in `U₀`, `δ n > 0` time meshes and `r n ≥ 0` window thresholds with `δ n, r n → 0` and the window bound
(6.2′) (Paper Cor 6.11: PW-WP8A's `exists_windowSequence_of_steps` under (A), `exists_windowSequence_finite` under (B)).
The sampling time and position are PW-WP9A's `walkVal`.

* `eventually_abs_ballMinimizer_sub_walkSample_le`: **Paper Lemma 6.12, (6.27)**;
* `eventually_abs_walkSample_sub_ballExitLaplace_le`: **Paper Prop 6.5, (6.3)**,
  `sup_{v ∈ V_n[B]} |E_v[g(X_S) e^{-λ S}] - E_v[g(B_{T_B}) e^{-λ A_{T_B}}]| → 0`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ} {D U₀ : Set (Euc d)} {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0}
  {G : ℕ → OrthogonalTiling d}

/-- A smooth function with compact support is Lipschitz and bounded. -/
lemma exists_lipschitz_bound_of_contDiff {g : Euc d → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ (∀ a b, |g a - g b| ≤ L * dist a b) ∧ ∀ a, |g a| ≤ M := by
  obtain ⟨K, hK⟩ := hg.lipschitzWith_of_hasCompactSupport hgc (by simp)
  obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hgc
  refine ⟨K, max M 0, K.coe_nonneg, le_max_right _ _, fun a b => ?_, fun a => ?_⟩
  · rw [← Real.dist_eq]
    exact hK.dist_le_mul a b
  · exact (Real.norm_eq_abs _ ▸ hM a).trans (le_max_left _ _)

/-- **Paper Lemma 6.12, (6.27)**: for the minimiser `u_n` with killing `λ μ(P_v)`, boundary `∂V_n[B]` and data `g ∈ C_c^∞`,
`sup_{v ∈ V_n[B]} |u_n(v) - E_v[g(X_{S^n}) e^{-λ S^n}]| → 0`, given the window bound (6.2′) along `δ_n, r_n → 0`. -/
theorem eventually_abs_ballMinimizer_sub_walkSample_le (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (hU₀o : IsOpen U₀) (hU₀c : IsConnected U₀) (hU₀D : closure U₀ ⊆ D)
    (hμD : μ Dᶜ = 0) {δd Cd : ℝ} (hdec : DecayCondition D μ δd Cd)
    (𝓧 : ∀ n, ProcessFamily (closedCellsMeeting (G n) U₀))
    (h𝓧 : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U₀ μ (𝓧 n)) {x₀ : Euc d} {R : ℝ} (hR : 0 < R)
    (hB : closure (ball x₀ R) ⊆ U₀) (δ : ℕ → ℝ≥0) (hδpos : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0)) (r : ℕ → ℝ)
    (hr0 : ∀ n, 0 ≤ r n) (hr : Tendsto r atTop (𝓝 0))
    (hwin : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U₀ (ball x₀ R),
      (𝓧 n).P v {ζ | WindowExceeds (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
        (ballBoundary (G n) U₀ (ball x₀ R)) (δ n) (r n) ((𝓧 n).trajectory ζ)} ≤ ε)
    {g : Euc d → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (lam : ℝ≥0)
    (u : ∀ n, closedCellsMeeting (G n) U₀ → ℝ)
    (hu : ∀ᶠ n in atTop, IsKilledMinimizer (refGraph (G n) (hG.locallyFinite n) U₀)
      (fun v => lam * refKilling (G n) U₀ μ v) (ballBoundary (G n) U₀ (ball x₀ R)) (fun v => g ((G n).pos v)) (u n)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U₀ (ball x₀ R),
      |u n v - ∫ q, g q.1 * Real.exp (-lam * q.2) ∂(((𝓧 n).law v).map
        (walkVal (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v) (ballBoundary (G n) U₀ (ball x₀ R)) (δ n)))| ≤
        η := by
  intro η hη
  obtain ⟨L, M, hL, hM, hgL, hgM⟩ := exists_lipschitz_bound_of_contDiff hg hgc
  have hU₀D' : U₀ ⊆ D := subset_closure.trans hU₀D
  have hBU : ball x₀ R ⊆ U₀ := subset_closure.trans hB
  have hBD : closure (ball x₀ R) ⊆ D := hB.trans hU₀D'
  -- the deterministic part of the bound is small
  have hsmall : ∀ᶠ n in atTop, 2 * L * r n + M * lam * δ n ≤ η / 2 := by
    have hcont : Tendsto (fun n => 2 * L * r n + M * lam * (δ n : ℝ)) atTop (𝓝 (2 * L * 0 + M * lam * 0)) := by
      have hδ' : Tendsto (fun n => (δ n : ℝ)) atTop (𝓝 0) := by
        simpa using (NNReal.tendsto_coe.2 hδ)
      exact ((hr.const_mul (2 * L)).add (hδ'.const_mul (M * lam)))
    rw [mul_zero, mul_zero, add_zero] at hcont
    exact hcont.eventually (ge_mem_nhds (by positivity))
  have hε : (0 : ℝ≥0∞) < ENNReal.ofReal (η / (4 * (M + 1))) := ENNReal.ofReal_pos.2 (by positivity)
  have hbd := hG.eventually_ballBoundary_nonempty hd hDo hR hBD hBU
  filter_upwards [hsmall, hwin _ hε, h𝓧, hu, hbd] with n hn hwn hX hun hbn v hv
  have hconn := hG.connected_refGraph hd hU₀o hU₀c hU₀D' n
  have hs := summable_cellMass_refGraph hdec hμD (by omega) hDb (G n) U₀
  have := hX.nontrivial v
  have hw := hX.refRate_pos
  have hsum := hX.summable_pi_div_refRate hconn hs
  obtain ⟨hmin, hrw⟩ := hX
  have hcore := abs_killedMinimizer_sub_integral_walkVal_le hconn hw hsum hrw
    (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v) hbn (notMem_ballBoundary_of_mem hv) (hδpos n) (hr0 n) hL hgL
    hgM lam (c := fun v => lam * refKilling (G n) U₀ μ v) (fun x => by
      rw [NNReal.coe_mul, mul_div_assoc, pi_div_refRate hconn x]
      rfl) hun
  have hF : Continuous fun q : Euc d × ℝ≥0 => g q.1 * Real.exp (-lam * q.2) := by
    have := hg.continuous
    fun_prop
  rw [integral_map (measurable_walkVal _ _ _).aemeasurable hF.aestronglyMeasurable]
  refine hcore.trans ?_
  have hP : ((𝓧 n).P v {ζ | WindowExceeds (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
      (ballBoundary (G n) U₀ (ball x₀ R)) (δ n) (r n) ((𝓧 n).trajectory ζ)}).toReal ≤ η / (4 * (M + 1)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hwn v hv)
  have h2 : 2 * M * ((𝓧 n).P v {ζ | WindowExceeds (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
      (ballBoundary (G n) U₀ (ball x₀ R)) (δ n) (r n) ((𝓧 n).trajectory ζ)}).toReal ≤ η / 2 := by
    calc _ ≤ 2 * M * (η / (4 * (M + 1))) := mul_le_mul_of_nonneg_left hP (by positivity)
      _ ≤ η / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  linarith

/-- **Paper Prop 6.5, (6.3)**: for `g ∈ C_c^∞` and `λ ≥ 0`,
`sup_{v ∈ V_n[B]} |E_v[g(X_{S^n}) e^{-λ S^n}] - E_v[g(B_{T_B}) e^{-λ A_{T_B}}]| → 0`, given the window bound (6.2′) along
`δ_n, r_n → 0`. Inputs: (L), (C1), (C2) (through Paper Lemma 6.6). -/
theorem eventually_abs_walkSample_sub_ballExitLaplace_le (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (hU₀o : IsOpen U₀) (hU₀c : IsConnected U₀) (hU₀b : Bornology.IsBounded U₀)
    (hU₀D : closure U₀ ⊆ D) (hμD : μ Dᶜ = 0) {δd Cd : ℝ} (hdec : DecayCondition D μ δd Cd) {α : ℝ≥0}
    (hL : LInftyOnBalls G hG.locallyFinite U₀ μ α) (hC1 : FeynmanKacOnBalls D μ A α) (hC2 : ExitLaplaceStability D A)
    (𝓧 : ∀ n, ProcessFamily (closedCellsMeeting (G n) U₀))
    (h𝓧 : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U₀ μ (𝓧 n)) {x₀ : Euc d} {R : ℝ} (hR : 0 < R)
    (hB : closure (ball x₀ R) ⊆ U₀) (δ : ℕ → ℝ≥0) (hδpos : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0)) (r : ℕ → ℝ)
    (hr0 : ∀ n, 0 ≤ r n) (hr : Tendsto r atTop (𝓝 0))
    (hwin : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U₀ (ball x₀ R),
      (𝓧 n).P v {ζ | WindowExceeds (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
        (ballBoundary (G n) U₀ (ball x₀ R)) (δ n) (r n) ((𝓧 n).trajectory ζ)} ≤ ε)
    {g : Euc d → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (lam : ℝ≥0) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U₀ (ball x₀ R),
      |∫ q, g q.1 * Real.exp (-lam * q.2) ∂(((𝓧 n).law v).map
          (walkVal (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v) (ballBoundary (G n) U₀ (ball x₀ R)) (δ n))) -
        ballExitLaplace A (ball x₀ R) g lam ((G n).pos v)| ≤ η := by
  intro η hη
  obtain ⟨L, M, hL0, hM, hgL, hgM⟩ := exists_lipschitz_bound_of_contDiff hg hgc
  have hU₀D' : U₀ ⊆ D := subset_closure.trans hU₀D
  have hBU : ball x₀ R ⊆ U₀ := subset_closure.trans hB
  have hBD : closure (ball x₀ R) ⊆ D := hB.trans hU₀D'
  classical
  -- the minimisers with data `g`
  let u : ∀ n, closedCellsMeeting (G n) U₀ → ℝ := fun n =>
    if h : ∃ u, IsKilledMinimizer (refGraph (G n) (hG.locallyFinite n) U₀) (fun v => lam * refKilling (G n) U₀ μ v)
      (ballBoundary (G n) U₀ (ball x₀ R)) (fun v => g ((G n).pos v)) u then h.choose else 0
  have hconn := hG.connected_refGraph hd hU₀o hU₀c hU₀D'
  have hu : ∀ᶠ n in atTop, IsKilledMinimizer (refGraph (G n) (hG.locallyFinite n) U₀)
      (fun v => lam * refKilling (G n) U₀ μ v) (ballBoundary (G n) U₀ (ball x₀ R)) (fun v => g ((G n).pos v)) (u n) := by
    filter_upwards [hG.eventually_ballBoundary_nonempty hd hDo hR hBD hBU] with n hn
    have hex := exists_isKilledMinimizer_of_lipschitz (by omega) (hG.locallyFinite n) (hG.bounded n) (hconn n) hn
      (summable_mul_refKilling hdec hμD (by omega) hDb (G n) U₀ lam) hgL hgM
    simp only [u, dite_eq_left hex]
    exact hex.choose_spec
  have h66 := eventually_abs_ballMinimizer_sub_le hG hd hDo hDb hU₀o hU₀c hU₀b hU₀D hμD hdec hL hC1 hC2 hR hB hg hgc
    lam u hu (η / 2) (by positivity)
  have h612 := eventually_abs_ballMinimizer_sub_walkSample_le hG hd hDo hDb hU₀o hU₀c hU₀D hμD hdec 𝓧 h𝓧 hR hB δ hδpos hδ
    r hr0 hr hwin hg hgc lam u hu (η / 2) (by positivity)
  filter_upwards [h66, h612] with n hn66 hn612 v hv
  have h₁ := hn66 v hv
  have h₂ := hn612 v hv
  calc _ ≤ |∫ q, g q.1 * Real.exp (-lam * q.2) ∂(((𝓧 n).law v).map
          (walkVal (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v) (ballBoundary (G n) U₀ (ball x₀ R)) (δ n))) -
        u n v| + |u n v - ballExitLaplace A (ball x₀ R) g lam ((G n).pos v)| := abs_sub_le _ _ _
    _ ≤ η / 2 + η / 2 := by
        rw [abs_sub_comm] at h₂
        exact add_le_add h₂ h₁
    _ = η := by ring

end ParameterizedWalk
