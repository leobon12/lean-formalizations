import ParameterizedWalk.Joint.BallInputs
import ParameterizedWalk.Joint.LaplaceTail
import ParameterizedWalk.Glue.RefGraphGeometry
import ParameterizedWalk.Glue.WalkRegularity
import ParameterizedWalk.Walk.LaplaceTransform
import ParameterizedWalk.Path.WalkVersion
import ParameterizedWalk.Tiling.Boundary

/-!
# The Laplace transform of the exit from a ball (Paper Lemma 6.6, Cor 6.7)

Blueprint W4 §6.1. The walk lives on the reference graph of an outer set `U₀` (the outer graph `\overline{V_n[U₀]}` of the
blueprint), the balls `B = B_R(x₀)` have closure in `U₀`, and `T^n_B` is the hitting time of `∂V_n[B]` (ruling W12).

* `IsKilledMinimizer.congr_data`: a minimiser only depends on the data on the boundary set;
* `exists_lipschitz_bounded_eqOn`, `exists_isKilledMinimizer_of_lipschitz`: Paper Lemma 6.C(a) on the outer graph;
* `eventually_abs_ballMinimizer_sub_le`: **Paper Lemma 6.6** (as repaired: the `L^∞` input (L) is applied on `B` itself to
  the solution of the larger ball `B^{2η}`, so that no decoupling Lemma 6.C(c) is needed);
* `IsParamWalk.eq_integral_laplaceTop_hitT`, `IsParamWalk.eq_integral_hitFunctional`: Paper Lemma 2.18 for the parameterized
  walk (PW-WP3B's theorems with their inputs discharged);
* `eventually_abs_integral_laplaceTop_sub_le`: **Paper Cor 6.7, (6.12)**;
* `exists_eventually_measure_hitT_ge_le`: **Paper Cor 6.7, (6.12′)**.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ}

/-! ## Minimisers -/

/-- A minimiser only depends on the data on the boundary set. -/
lemma IsKilledMinimizer.congr_data {V : Type*} {G : ConductanceGraph V} {b : V → ℝ≥0} {B : Set V} {φ φ' u : V → ℝ}
    (hu : IsKilledMinimizer G b B φ u) (h : EqOn φ φ' B) : IsKilledMinimizer G b B φ' u :=
  ⟨fun _ hx => (hu.eqOn hx).trans (h hx), hu.lt_top, fun f hf => hu.le f fun _ hx => (hf hx).trans (h hx).symm⟩

/-- A function `C¹` on an open ball agrees on a smaller closed ball with a bounded Lipschitz function on `ℝ^d`. -/
lemma exists_lipschitz_bounded_eqOn {u : Euc d → ℝ} {x₀ : Euc d} {r r' : ℝ} (hr : r < r')
    (hu : ContDiffOn ℝ 1 u (ball x₀ r')) :
    ∃ F : Euc d → ℝ, ∃ K M : ℝ, (∀ x y, |F x - F y| ≤ K * dist x y) ∧ (∀ x, |F x| ≤ M) ∧
      EqOn F u (closedBall x₀ r) := by
  have hsub : closedBall x₀ r ⊆ ball x₀ r' := closedBall_subset_ball hr
  obtain ⟨K, hK⟩ := (hu.mono hsub).exists_lipschitzOnWith one_ne_zero (convex_closedBall x₀ r) (isCompact_closedBall x₀ r)
  obtain ⟨F₀, hF₀, hEq⟩ := hK.extend_real
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn (hu.continuousOn.mono hsub)
  set M : ℝ := max M₀ 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  refine ⟨fun x => max (-M) (min M (F₀ x)), K, M, fun x y => ?_, fun x => ?_, fun x hx => ?_⟩
  · have h₁ : |max (-M) (min M (F₀ x)) - max (-M) (min M (F₀ y))| ≤ |min M (F₀ x) - min M (F₀ y)| := by
      rw [max_comm (-M), max_comm (-M)]
      exact abs_max_sub_max_le_abs _ _ _
    have h₂ : |min M (F₀ x) - min M (F₀ y)| ≤ |F₀ x - F₀ y| := by
      have := abs_min_sub_min_le_max M (F₀ x) M (F₀ y)
      rwa [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at this
    have h₃ : |F₀ x - F₀ y| ≤ K * dist x y := by
      rw [← Real.dist_eq]
      exact hF₀.dist_le_mul x y
    exact h₁.trans (h₂.trans h₃)
  · rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · have hux : |u x| ≤ M := (Real.norm_eq_abs _ ▸ hM₀ x hx).trans (le_max_left _ _)
    show max (-M) (min M (F₀ x)) = u x
    rw [← hEq hx]
    rw [abs_le] at hux
    rw [min_eq_right hux.2, max_eq_right hux.1]

/-- **Paper Lemma 6.C(a)** on the reference graph of `U₀`: data given by a bounded Lipschitz function of the position have
a finite-energy minimiser, for a summable killing. -/
theorem exists_isKilledMinimizer_of_lipschitz (hd : 1 ≤ d) {T : OrthogonalTiling d} (hfin : GraphLocallyFinite T)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) {U₀ : Set (Euc d)}
    (hconn : (refGraph T hfin U₀).toSimpleGraph.Connected) {B : Set (closedCellsMeeting T U₀)} (hB : B.Nonempty)
    {κ : closedCellsMeeting T U₀ → ℝ≥0} (hκ : Summable fun v => (κ v : ℝ)) {F : Euc d → ℝ} {K M : ℝ}
    (hF : ∀ x y, |F x - F y| ≤ K * dist x y) (hFM : ∀ x, |F x| ≤ M) :
    ∃ u, IsKilledMinimizer (refGraph T hfin U₀) κ B (fun v => F (T.pos v)) u := by
  refine exists_isKilledMinimizer hconn hB ⟨fun v => F (T.pos v), fun _ _ => rfl, ?_⟩
  refine killedEnergy_lt_top_of_lipschitz (fun v : closedCellsMeeting T U₀ => T.pos v) (M := max K M) ?_
    (summable_refGraph_c_mul_norm_sq hfin U₀ hd hb) (fun v _ => (hFM _).trans (le_max_right _ _))
    (hκ.indicator _)
  intro x y _
  calc |F (T.pos y) - F (T.pos x)| ≤ K * dist (T.pos y) (T.pos x) := hF _ _
    _ ≤ max K M * ‖T.pos y - T.pos x‖ := by
        rw [dist_eq_norm]
        refine mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

/-! ## Geometry of the balls in the outer graph -/

section Geometry

variable {T : OrthogonalTiling d} {U₀ B : Set (Euc d)}

lemma pos_notMem_of_mem_ballBoundary {v : closedCellsMeeting T U₀} (hv : v ∈ ballBoundary T U₀ B) :
    T.pos v ∉ B := fun hB => hv.1 ⟨T.pos v, interior_subset (T.pos_mem_interior v), hB⟩

lemma exists_dist_le_of_mem_ballBoundary (hmesh : T.mesh ≠ ⊤) {v : closedCellsMeeting T U₀}
    (hv : v ∈ ballBoundary T U₀ B) : ∃ x ∈ B, dist (T.pos v) x ≤ 2 * T.mesh.toReal :=
  exists_dist_le_two_mesh_of_mem_closedCellsMeeting T (Or.inr hv) hmesh (interior_subset (T.pos_mem_interior v))

lemma exists_dist_le_of_mem_ballCells (hmesh : T.mesh ≠ ⊤) {v : closedCellsMeeting T U₀}
    (hv : v ∈ ballCells T U₀ B) : ∃ x ∈ B, dist (T.pos v) x ≤ 2 * T.mesh.toReal :=
  exists_dist_le_two_mesh_of_mem_closedCellsMeeting T (Or.inl hv) hmesh (interior_subset (T.pos_mem_interior v))

lemma mem_closedBall_of_exists_dist_le {x₀ y : Euc d} {R ε : ℝ} (h : ∃ x ∈ ball x₀ R, dist y x ≤ ε) :
    y ∈ closedBall x₀ (R + ε) := by
  obtain ⟨x, hx, hyx⟩ := h
  rw [mem_closedBall]
  have := mem_ball.1 hx
  calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle _ _ _
    _ ≤ ε + R := add_le_add hyx this.le
    _ = R + ε := add_comm _ _

lemma mem_cthickening_of_exists_dist_le {S : Set (Euc d)} {y : Euc d} {ε : ℝ} (h : ∃ x ∈ S, dist y x ≤ ε) :
    y ∈ cthickening ε S := by
  obtain ⟨x, hx, hyx⟩ := h
  exact mem_cthickening_of_dist_le y x ε S hx hyx

end Geometry

section Sequence

variable {D U₀ : Set (Euc d)} {G : ℕ → OrthogonalTiling d}

/-- Eventually the mesh is finite and smaller than any given `ε > 0`. -/
lemma IsTilingSequenceFor.eventually_mesh_lt (hG : IsTilingSequenceFor G D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (G n).mesh ≠ ⊤ ∧ (G n).mesh.toReal < ε := by
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
  filter_upwards [(show Tendsto (fun n => (G n).mesh) atTop (𝓝 0) from hG.mesh).eventually_lt_const hpos] with n hn
  have hne : (G n).mesh ≠ ⊤ := (hn.trans ENNReal.ofReal_lt_top).ne
  refine ⟨hne, ?_⟩
  have := (ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top).2 hn
  rwa [ENNReal.toReal_ofReal hε.le] at this

/-- For a ball `B ⊆ U₀`, eventually `∂V_n[B]` is non-empty in the outer graph. -/
lemma IsTilingSequenceFor.eventually_ballBoundary_nonempty (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d)
    (hDo : IsOpen D) {x₀ : Euc d} {R : ℝ} (hR : 0 < R) (hBD : closure (ball x₀ R) ⊆ D) (hBU : ball x₀ R ⊆ U₀) :
    ∀ᶠ n in atTop, (ballBoundary (G n) U₀ (ball x₀ R)).Nonempty := by
  filter_upwards [hG.eventually_boundaryCellsMeeting_nonempty hd hDo isOpen_ball (nonempty_ball.2 hR) isBounded_ball
    hBD] with n hn
  exact ballBoundary_nonempty hBU hn

end Sequence

/-! ## Paper Lemma 2.18 for the parameterized walk -/

section Walk

variable {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {U₀ : Set (Euc d)} {μ : Measure (Euc d)}
  {𝓧 : ProcessFamily (closedCellsMeeting T U₀)}

/-- **Paper Lemma 2.18, (2.42)** for the parameterized walk: the minimiser with killing `λ μ(P_v)` and data `1` on `B` is
`E_z[e^{-λ T_B}]`. -/
theorem IsParamWalk.eq_integral_laplaceTop_hitT (h : IsParamWalk T hfin U₀ μ 𝓧)
    (hconn : (refGraph T hfin U₀).toSimpleGraph.Connected)
    (hs : Summable fun v : closedCellsMeeting T U₀ => cellMass T μ v) (lam : ℝ≥0)
    {B : Set (closedCellsMeeting T U₀)} (hB : B.Nonempty) {u : closedCellsMeeting T U₀ → ℝ}
    (hu : IsKilledMinimizer (refGraph T hfin U₀) (fun v => lam * refKilling T U₀ μ v) B (fun _ => 1) u)
    (z : closedCellsMeeting T U₀) :
    u z = ∫ ζ, laplaceTop lam (hitT B (𝓧.trajectory ζ)) ∂𝓧.P z := by
  have := h.nontrivial z
  have hw := h.refRate_pos
  have hsum := h.summable_pi_div_refRate hconn hs
  obtain ⟨hmin, h'⟩ := h
  refine ParameterizedWalk.eq_integral_laplaceTop_hitT hconn hw hsum h' lam.coe_nonneg (fun v => ?_) hB hu z
  rw [NNReal.coe_mul, mul_div_assoc, pi_div_refRate hconn v]
  rfl

/-- **Paper Lemma 2.18, (2.41)** for the parameterized walk and a finite boundary set: the minimiser with killing
`λ μ(P_v)` and data `g` on `B` is `E_z[g(X_T) e^{-λ T}]`. -/
theorem IsParamWalk.eq_integral_hitFunctional (h : IsParamWalk T hfin U₀ μ 𝓧)
    (hconn : (refGraph T hfin U₀).toSimpleGraph.Connected)
    (hs : Summable fun v : closedCellsMeeting T U₀ => cellMass T μ v) (lam : ℝ≥0)
    {B : Finset (closedCellsMeeting T U₀)} (hB : B.Nonempty) {g u : closedCellsMeeting T U₀ → ℝ}
    (hu : IsKilledMinimizer (refGraph T hfin U₀) (fun v => lam * refKilling T U₀ μ v) (↑B) g u)
    (z : closedCellsMeeting T U₀) :
    u z = ∫ ζ, hitFunctional (↑B : Set (closedCellsMeeting T U₀)) g lam (𝓧.trajectory ζ) ∂𝓧.P z := by
  have := h.nontrivial z
  have hw := h.refRate_pos
  have hsum := h.summable_pi_div_refRate hconn hs
  obtain ⟨hmin, h'⟩ := h
  refine ParameterizedWalk.eq_integral_hitFunctional hconn hw hsum h' lam.coe_nonneg (fun v => ?_) hB hu z
  rw [NNReal.coe_mul, mul_div_assoc, pi_div_refRate hconn v]
  rfl

end Walk

/-! ## Paper Lemma 6.6 -/

section Main

variable {D U₀ : Set (Euc d)} {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0}
  {G : ℕ → OrthogonalTiling d}

/-- The killing `c μ(P_v)` is summable on the outer graph. -/
lemma summable_mul_refKilling {δd Cd : ℝ} (hdec : DecayCondition D μ δd Cd) (hμD : μ Dᶜ = 0) (hd : 1 ≤ d)
    (hDb : Bornology.IsBounded D) (T : OrthogonalTiling d) (U₀ : Set (Euc d)) (c : ℝ≥0) :
    Summable fun v : closedCellsMeeting T U₀ => ((c * refKilling T U₀ μ v : ℝ≥0) : ℝ) := by
  have h := (summable_cellMass_refGraph hdec hμD hd hDb T U₀).mul_left (c : ℝ)
  refine h.congr fun v => ?_
  rw [NNReal.coe_mul]
  rfl

/-- **Paper Lemma 6.6** (as repaired). Let `u_n` minimise the energy with killing `c μ(P_v)` on the outer graph, with
boundary `∂V_n[B]` and data `g ∈ C_c^∞`, and let `u = E_·[g(B_{T_B}) e^{-c A_{T_B}}]`. Then
`sup_{v ∈ V_n[B]} |u_n(v) - u(v)| → 0`.

Proof (blueprint, simplified): for small `s > 0` the solution `u'` of the ball `B^{2s}` is `C^{1,α}` and solves the PDE on
`D' = B^s ⊇ \overline B` (C1); the minimiser `w_n` with data `u'` is uniformly close to `u'` on `V_n[B]` by (L); the
comparison principle (Paper Lemma 6.C(b), Prop 2.4) gives `|u_n - w_n| ≤ sup_{∂V_n[B]} |g - u'| ≤ κ(2s)`, positions of
`∂V_n[B]` lying outside `B`; and `|u' - u| ≤ κ(2s)` (C2). -/
theorem eventually_abs_ballMinimizer_sub_le (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (hU₀o : IsOpen U₀) (hU₀c : IsConnected U₀) (hU₀b : Bornology.IsBounded U₀)
    (hU₀D : closure U₀ ⊆ D) (hμD : μ Dᶜ = 0) {δd Cd : ℝ} (hdec : DecayCondition D μ δd Cd) {α : ℝ≥0}
    (hL : LInftyOnBalls G hG.locallyFinite U₀ μ α) (hC1 : FeynmanKacOnBalls D μ A α) (hC2 : ExitLaplaceStability D A)
    {x₀ : Euc d} {R : ℝ} (hR : 0 < R) (hB : closure (ball x₀ R) ⊆ U₀) {g : Euc d → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (c : ℝ≥0) (u : ∀ n, closedCellsMeeting (G n) U₀ → ℝ)
    (hu : ∀ᶠ n in atTop, IsKilledMinimizer (refGraph (G n) (hG.locallyFinite n) U₀)
      (fun v => c * refKilling (G n) U₀ μ v) (ballBoundary (G n) U₀ (ball x₀ R)) (fun v => g ((G n).pos v)) (u n)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U₀ (ball x₀ R),
      |u n v - ballExitLaplace A (ball x₀ R) g c ((G n).pos v)| ≤ η := by
  intro η hη
  have hε : 0 < η / 3 := by positivity
  have hU₀D' : U₀ ⊆ D := subset_closure.trans hU₀D
  have hBD : closure (ball x₀ R) ⊆ D := hB.trans hU₀D'
  have hBU : ball x₀ R ⊆ U₀ := subset_closure.trans hB
  -- room around the closed ball inside `U₀`
  obtain ⟨r₁, hr₁, hsub₁⟩ : ∃ r₁, 0 < r₁ ∧ closedBall x₀ (R + r₁) ⊆ U₀ := by
    have hB' := hB
    rw [closure_ball x₀ hR.ne'] at hB'
    obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall x₀ R).exists_cthickening_subset_open hU₀o hB'
    refine ⟨δ, hδ, ?_⟩
    rw [add_comm, ← cthickening_closedBall hδ.le hR.le]
    exact hδsub
  -- (C2)
  obtain ⟨η₀, hη₀, hstab⟩ := hC2 x₀ R hR hBD g hg hgc c (η / 3) hε
  set s : ℝ := min (η₀ / 2) (r₁ / 2) with hs_def
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hs₀ : 2 * s ≤ η₀ := by
    have := min_le_left (η₀ / 2) (r₁ / 2)
    linarith
  have hs₁ : 2 * s ≤ r₁ := by
    have := min_le_right (η₀ / 2) (r₁ / 2)
    linarith
  obtain ⟨hstab₁, hstab₂⟩ := hstab (2 * s) (by positivity) hs₀
  set u' : Euc d → ℝ := ballExitLaplace A (ball x₀ (R + 2 * s)) g c with hu'
  have hcl2 : closure (ball x₀ (R + 2 * s)) ⊆ U₀ := by
    rw [closure_ball x₀ (by positivity : R + 2 * s ≠ 0)]
    exact (closedBall_subset_closedBall (by linarith)).trans hsub₁
  -- (C1) on the ball of radius `R + 2s`, restricted to `D' = B_{R+s}(x₀)`
  obtain ⟨hreg, hweak⟩ := hC1 x₀ (R + 2 * s) (by positivity) (hcl2.trans hU₀D') g hg hgc c
  have hreg' : IsC1HolderOn u' (ball x₀ (R + s)) α := hreg.mono (ball_subset_ball (by linarith))
  have hweak' : IsWeakSolution (ball x₀ (R + s)) ((c : ℝ≥0∞) • μ) 0 0 u' :=
    hweak.mono_zero (ball_subset_ball (by linarith)) measurableSet_ball
  -- bounded Lipschitz data equal to `u'` on `\overline{B_{R + s/2}(x₀)}`
  obtain ⟨F, K, M, hFK, hFM, hFeq⟩ := exists_lipschitz_bounded_eqOn (u := u') (x₀ := x₀) (r := R + s / 2)
    (r' := R + 2 * s) (by linarith) hreg.1
  -- the comparison minimisers `w_n`, with data `F` (equal to `u'` on `∂V_n[B]` for large `n`)
  classical
  let w : ∀ n, closedCellsMeeting (G n) U₀ → ℝ := fun n =>
    if h : ∃ w, IsKilledMinimizer (refGraph (G n) (hG.locallyFinite n) U₀) (fun v => c * refKilling (G n) U₀ μ v)
      (ballBoundary (G n) U₀ (ball x₀ R)) (fun v => F ((G n).pos v)) w then h.choose else 0
  have hconn : ∀ n, (refGraph (G n) (hG.locallyFinite n) U₀).toSimpleGraph.Connected :=
    hG.connected_refGraph hd hU₀o hU₀c hU₀D'
  have hbdne := hG.eventually_ballBoundary_nonempty hd hDo hR hBD hBU
  have hmesh := hG.eventually_mesh_lt (ε := s / 4) (by positivity)
  have hcells := hG.eventually_cell_subset hDo hU₀b hU₀D
  have hwF : ∀ᶠ n in atTop, IsKilledMinimizer (refGraph (G n) (hG.locallyFinite n) U₀)
      (fun v => c * refKilling (G n) U₀ μ v) (ballBoundary (G n) U₀ (ball x₀ R)) (fun v => F ((G n).pos v)) (w n) := by
    filter_upwards [hbdne] with n hn
    have hex := exists_isKilledMinimizer_of_lipschitz (by omega) (hG.locallyFinite n) (hG.bounded n) (hconn n) hn
      (summable_mul_refKilling hdec hμD (by omega) hDb (G n) U₀ c) hFK hFM
    simp only [w, dite_eq_left hex]
    exact hex.choose_spec
  -- on `∂V_n[B]`, the data `F` is `u'`
  have hFu' : ∀ᶠ n in atTop, ∀ x ∈ ballBoundary (G n) U₀ (ball x₀ R), F ((G n).pos x) = u' ((G n).pos x) := by
    filter_upwards [hmesh] with n hn x hx
    refine hFeq ?_
    have h₁ := mem_closedBall_of_exists_dist_le (exists_dist_le_of_mem_ballBoundary hn.1 hx)
    exact closedBall_subset_closedBall (by linarith [hn.2]) h₁
  have hwu' : ∀ᶠ n in atTop, IsKilledMinimizer (refGraph (G n) (hG.locallyFinite n) U₀)
      (fun v => c * refKilling (G n) U₀ μ v) (ballBoundary (G n) U₀ (ball x₀ R)) (fun v => u' ((G n).pos v)) (w n) := by
    filter_upwards [hwF, hFu'] with n hn hn'
    exact hn.congr_data fun x hx => hn' x hx
  -- (L) for `w_n`
  have hclD' : closure (ball x₀ R) ⊆ ball x₀ (R + s) := by
    rw [closure_ball x₀ hR.ne']
    exact closedBall_subset_ball (by linarith)
  have hclU : closure (ball x₀ (R + s)) ⊆ U₀ := by
    rw [closure_ball x₀ (by positivity : R + s ≠ 0)]
    exact (closedBall_subset_closedBall (by linarith)).trans hsub₁
  have hLw := hL x₀ R (ball x₀ (R + s)) hR isOpen_ball hclD' hclU c u' hreg' hweak' w hwu' (η / 3) hε
  -- combination
  filter_upwards [hu, hwF, hFu', hLw, hbdne, hcells] with n hun hwn hFn hLn hbn hcn v hv
  have hposD : ∀ x : closedCellsMeeting (G n) U₀, (G n).pos x ∈ D := fun x =>
    hcn x x.2 (interior_subset ((G n).pos_mem_interior x))
  have h₁ : |u n v - w n v| ≤ η / 3 := by
    refine IsKilledMinimizer.abs_sub_le (hconn n) hbn hun hwn (fun x hx => ?_) v
    rw [hFn x hx, abs_sub_comm]
    exact hstab₂ _ (hposD x) (pos_notMem_of_mem_ballBoundary hx)
  have h₂ : |w n v - u' ((G n).pos v)| ≤ η / 3 := hLn v hv
  have h₃ : |u' ((G n).pos v) - ballExitLaplace A (ball x₀ R) g c ((G n).pos v)| ≤ η / 3 := hstab₁ _ (hposD v)
  calc |u n v - ballExitLaplace A (ball x₀ R) g c ((G n).pos v)|
      ≤ |u n v - w n v| + |w n v - ballExitLaplace A (ball x₀ R) g c ((G n).pos v)| := abs_sub_le _ _ _
    _ ≤ |u n v - w n v| + (|w n v - u' ((G n).pos v)| +
          |u' ((G n).pos v) - ballExitLaplace A (ball x₀ R) g c ((G n).pos v)|) := by
        gcongr
        exact abs_sub_le _ _ _
    _ ≤ η / 3 + (η / 3 + η / 3) := by gcongr
    _ = η := by ring

end Main

end ParameterizedWalk
