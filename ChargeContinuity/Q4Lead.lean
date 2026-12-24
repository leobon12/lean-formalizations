import ChargeContinuity.Q4Cone

/-!
# `StQ4`, part 4: the leads (deterministic)

`route`: a route `q → q₀ → c → p` of three segments on `[0,1]`.
`lead_path`: from `p₋` in a thin tube about the lead to `y_{J+5} ≈ g + 2^{-J-5}e` (`StD3`(b)), `e` the direction of the first segment of the lead, then the connections of `StD3`(a) in the cone with vertex `g`; the path is reversed at the end. `ρ = 2^{-J}`.
The other lead is the same statement in the frame `-e₁` (`Q3.Config.symm`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal RealInnerProductSpace

namespace ChargeContinuity.Q4

variable {d : ℕ} {M : ExtMetric (Space d)}

/-- the clamp to `[0,1]` -/
def cl (t : ℝ) : ℝ := max 0 (min 1 t)

theorem cl_mem (t : ℝ) : 0 ≤ cl t ∧ cl t ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem cl_lip (u v : ℝ) : |cl u - cl v| ≤ |u - v| := (abs_max_sub_max_le_max 0 (min 1 u) 0 (min 1 v)).trans (by simpa using (abs_min_sub_min_le_max 1 u 1 v))
theorem cl_low {t : ℝ} (h : t ≤ 0) : cl t = 0 := max_eq_left ((min_le_right _ _).trans h)
theorem cl_high {t : ℝ} (h : 1 ≤ t) : cl t = 1 := by rw [cl, min_eq_left h, max_eq_right zero_le_one]

/-- **A route of three segments** -/
theorem route (q q₀ c p : Space d) : ∃ σ : ℝ → Space d, (∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ‖σ s - σ s'‖ ≤ 3 * (‖q₀ - q‖ + ‖c - q₀‖ + ‖p - c‖) * |s - s'|) ∧ σ 0 = q ∧ σ 1 = p ∧
    ∀ s, σ s ∈ segment ℝ q q₀ ∨ σ s ∈ segment ℝ q₀ c ∨ σ s ∈ segment ℝ c p := by
  refine ⟨fun s => q + cl (3 * s) • (q₀ - q) + cl (3 * s - 1) • (c - q₀) + cl (3 * s - 2) • (p - c), fun s _ s' _ => ?_, ?_, ?_, fun s => ?_⟩
  · have h1 : q + cl (3 * s) • (q₀ - q) + cl (3 * s - 1) • (c - q₀) + cl (3 * s - 2) • (p - c) - (q + cl (3 * s') • (q₀ - q) + cl (3 * s' - 1) • (c - q₀) + cl (3 * s' - 2) • (p - c)) =
        (cl (3 * s) - cl (3 * s')) • (q₀ - q) + (cl (3 * s - 1) - cl (3 * s' - 1)) • (c - q₀) + (cl (3 * s - 2) - cl (3 * s' - 2)) • (p - c) := by simp only [sub_smul]; abel
    have h2 : ∀ u : ℝ, |cl (3 * s - u) - cl (3 * s' - u)| ≤ 3 * |s - s'| := fun u => (cl_lip _ _).trans_eq (by rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)])
    have h3 := h2 0
    rw [sub_zero, sub_zero] at h3
    dsimp only
    rw [h1]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have e1 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (q₀ - q))
    have e2 := mul_le_mul_of_nonneg_right (h2 1) (norm_nonneg (c - q₀))
    have e3 := mul_le_mul_of_nonneg_right (h2 2) (norm_nonneg (p - c))
    linarith
  · dsimp only; rw [cl_low (by norm_num), cl_low (by norm_num), cl_low (by norm_num)]; simp
  · dsimp only; rw [cl_high (by norm_num), cl_high (by norm_num), cl_high (by norm_num)]; simp
  · have seg : ∀ (u v : Space d) (t : ℝ), u + cl t • (v - u) ∈ segment ℝ u v := fun u v t => by
      rw [segment_eq_image']; exact ⟨_, cl_mem t, rfl⟩
    rcases le_total (3 * s) 1 with h1 | h1
    · left
      have := seg q q₀ (3 * s)
      dsimp only; rwa [cl_low (t := 3 * s - 1) (by linarith), cl_low (t := 3 * s - 2) (by linarith), zero_smul, zero_smul, add_zero, add_zero]
    · right
      rcases le_total (3 * s) 2 with h2 | h2
      · left
        have := seg q₀ c (3 * s - 1)
        dsimp only; rwa [cl_high h1, cl_low (t := 3 * s - 2) (by linarith), zero_smul, one_smul, add_zero, add_sub_cancel]
      · right
        have := seg c p (3 * s - 2)
        dsimp only; rwa [cl_high h1, cl_high (t := 3 * s - 1) (by linarith), one_smul, one_smul, add_sub_cancel, add_sub_cancel]

variable {e₁ e₂ x y gm gp o pm pp : Space d} {a₁ s₀ r' Λ : ℝ} {J : ℕ}

/-- the region of a lead -/
def LeadF (e₁ gm pm : Space d) (s₀ ρ Λ : ℝ) : Set (Space d) :=
  {z | (z ∈ Metric.ball gm (ρ / 8) ∨ Metric.infDist z (Q3.lead e₁ gm pm) ≤ Q3.width Λ⁻¹ Λ⁻¹ ρ / 2) ∧ ‖z‖ - s₀ ≤ -(1 / 6) * dist z gm}

/-- the first segment of the lead: its direction and length -/
theorem lead_dir (H : Q3.Config e₁ e₂ a₁ (msh J) s₀ x y gm gp o pm pp r' Λ⁻¹ Λ⁻¹) : ∃ e : Space d, ‖e‖ = 1 ∧ ∃ D : ℝ, 2 / 5 ≤ D ∧ gm + D • e = Q3.corner e₁ pm ∧ ∀ s, 0 ≤ s → s ≤ D → gm + s • e ∈ Q3.lead e₁ gm pm := by
  have hc := H.corner_coord.2.2
  have h1 := norm_sub_norm_le gm (Q3.corner e₁ pm)
  rw [H.norm_gm, norm_sub_rev] at h1
  have hD : 2 / 5 ≤ ‖Q3.corner e₁ pm - gm‖ := by linarith [H.le_s₀, H.ρ_le]
  have hD0 : 0 < ‖Q3.corner e₁ pm - gm‖ := by linarith
  refine ⟨‖Q3.corner e₁ pm - gm‖⁻¹ • (Q3.corner e₁ pm - gm), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hD0.ne'], _, hD, by rw [smul_smul, mul_inv_cancel₀ hD0.ne', one_smul, add_sub_cancel], fun s h2 h3 => Or.inl ?_⟩
  rw [segment_eq_image', smul_smul]
  exact ⟨s * ‖Q3.corner e₁ pm - gm‖⁻¹, ⟨by positivity, by rw [← div_eq_mul_inv]; exact (div_le_one hD0).2 h3⟩, rfl⟩

/-- the cone at `g` lies in the region -/
theorem cone_sub (H : Q3.Config e₁ e₂ a₁ (msh J) s₀ x y gm gp o pm pp r' Λ⁻¹ Λ⁻¹) {e : Space d} {D : ℝ} (he : ‖e‖ = 1) (hD : 2 / 5 ≤ D) (hl : ∀ s, 0 ≤ s → s ≤ D → gm + s • e ∈ Q3.lead e₁ gm pm) {j : ℕ} (hj : J + 5 ≤ j) :
    Cone gm e (1 / 256) ∩ {z | msh (j + 1) / 4 ≤ ‖z - gm‖ ∧ ‖z - gm‖ ≤ 2 * msh j} ⊆ Off' (LeadF e₁ gm pm s₀ (msh J) Λ) gm (j + 1) := fun z hz => by
  obtain ⟨s, h1, h2, h3⟩ := cone_coord he le_rfl hz.1 hz.2.2
  have e5 : msh (J + 5) = msh J / 32 := by rw [msh_add]; norm_num [msh]; ring
  have h4 := msh_anti hj
  rw [e5] at h4
  have hρ := H.ρ_pos
  have hρ1 := H.ρ_le
  refine ⟨⟨Or.inl ?_, H.inner_cone_m (hl s h1 (by linarith)) ?_⟩, hz.2.1⟩
  · rw [mem_ball_iff_norm]; linarith [hz.2.2]
  · rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_of_nonneg h1]; linarith

/-- a thin tube about the route `q → q₀ → corner → pm` lies in the region, away from `g` -/
theorem tube_sub (H : Q3.Config e₁ e₂ a₁ (msh J) s₀ x y gm gp o pm pp r' Λ⁻¹ Λ⁻¹) {e q : Space d} {D : ℝ} (he : ‖e‖ = 1) (hD : 2 / 5 ≤ D) (hc : gm + D • e = Q3.corner e₁ pm) (hl : ∀ s, 0 ≤ s → s ≤ D → gm + s • e ∈ Q3.lead e₁ gm pm)
    (hq : ‖q - (gm + msh (J + 5) • e)‖ ≤ 1 / 256 * msh (J + 5)) {u z : Space d} (hu : u ∈ segment ℝ q (gm + msh (J + 5) • e) ∨ u ∈ segment ℝ (gm + msh (J + 5) • e) (Q3.corner e₁ pm) ∨ u ∈ segment ℝ (Q3.corner e₁ pm) pm)
    (hz : dist z u ≤ Q3.width Λ⁻¹ Λ⁻¹ (msh J) / 16) : z ∈ Off' (LeadF e₁ gm pm s₀ (msh J) Λ) gm (J + 5) := by
  have e5 : msh (J + 5) = msh J / 32 := by rw [msh_add]; norm_num [msh]; ring
  have hρ := H.ρ_pos
  have hρ1 := H.ρ_le
  have hw := Q3.width_le_ρ (h₀ := Λ⁻¹) (aS := Λ⁻¹) (ρ := msh J)
  have hw0 := H.width_pos
  set m := msh (J + 5) with hm
  have hm0 : 0 < m := msh_pos _
  -- points of the lead at distance `≥ m`
  have key : ∀ u', u' ∈ Q3.lead e₁ gm pm → m ≤ dist u' gm → dist z u' ≤ m / 10 → (z ∈ Metric.ball gm (msh J / 8) ∨ Metric.infDist z (Q3.lead e₁ gm pm) ≤ Q3.width Λ⁻¹ Λ⁻¹ (msh J) / 2) → z ∈ Off' (LeadF e₁ gm pm s₀ (msh J) Λ) gm (J + 5) := fun u' h1 h2 h3 h4 => by
    refine ⟨⟨h4, H.inner_cone_m h1 (by linarith)⟩, ?_⟩
    change m / 4 ≤ ‖z - gm‖
    rw [← dist_eq_norm]
    linarith [dist_triangle u' z gm, dist_comm u' z]
  have key2 : u ∈ Q3.lead e₁ gm pm → m ≤ dist u gm → z ∈ Off' (LeadF e₁ gm pm s₀ (msh J) Λ) gm (J + 5) := fun h1 h2 =>
    key u h1 h2 (by linarith) (Or.inr ((Metric.infDist_le_dist_of_mem h1).trans (by linarith)))
  have hray : ∀ s, 0 ≤ s → dist (gm + s • e) gm = s := fun s hs => by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_of_nonneg hs]
  rcases hu with hu | hu | hu
  · have h1 : dist u (gm + m • e) ≤ 1 / 256 * m :=
      Metric.mem_closedBall.1 ((convex_closedBall (gm + m • e) (1 / 256 * m)).segment_subset (mem_closedBall_iff_norm.2 hq) (Metric.mem_closedBall_self (by positivity)) hu)
    have h2 := dist_triangle z u (gm + m • e)
    refine key _ (hl m hm0.le (by linarith)) (hray m hm0.le).ge (by linarith) (Or.inl ?_)
    rw [Metric.mem_ball]
    linarith [dist_triangle z (gm + m • e) gm, hray m hm0.le]
  · rw [← hc, segment_eq_image'] at hu
    obtain ⟨θ, hθ, rfl⟩ := hu
    have h1 : gm + m • e + θ • (gm + D • e - (gm + m • e)) = gm + (m + θ * (D - m)) • e := by rw [add_sub_add_left_eq_sub, ← sub_smul, smul_smul, add_smul, add_assoc]
    have h2 : 0 ≤ θ * (D - m) := mul_nonneg hθ.1 (by linarith)
    have h3 : θ * (D - m) ≤ 1 * (D - m) := mul_le_mul_of_nonneg_right hθ.2 (by linarith)
    dsimp only at hz key2
    rw [h1] at hz key2
    exact key2 (hl _ (by linarith) (by linarith)) (by rw [hray _ (by linarith)]; linarith)
  · refine key2 (Or.inr hu) ?_
    have h1 : ‖u‖ ≤ 48 / 100 := mem_closedBall_zero_iff.1 ((convex_closedBall (0 : Space d) (48 / 100)).segment_subset (mem_closedBall_zero_iff.2 H.corner_coord.2.2) (mem_closedBall_zero_iff.2 (by linarith [(H.ball_coord H.pm_mem).2.2.2.2])) hu)
    have h2 := norm_sub_norm_le gm u
    rw [H.norm_gm, norm_sub_rev, ← dist_eq_norm] at h2
    linarith [H.le_s₀]

/-- **The lead** on the side of `x`. -/
theorem lead_path (hM : Tkt.Reg M) {Good : Space d → Prop} (H : Q3.Config e₁ e₂ a₁ (msh J) s₀ x y gm gp o pm pp r' Λ⁻¹ Λ⁻¹) {T cT : ℝ} {a : ℕ → ℝ} (hcone : Cones M Good gm J a) (hcT : 0 ≤ cT)
    (htube : ∀ σ : ℝ → Space d, (∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ‖σ s - σ s'‖ ≤ 12 * |s - s'|) → MapsTo σ (Icc 0 1) (Metric.closedBall 0 2) → Good (σ 0) → σ 1 = pm →
      intDist M (Metric.cthickening (Q3.width Λ⁻¹ Λ⁻¹ (msh J) / 16) (σ '' Icc 0 1)) (σ 0) (σ 1) ≤ ENNReal.ofReal cT)
    (ha : ∀ n, 0 ≤ a (J + 5 + n)) (has : Summable fun n => a (J + 5 + n)) (hT : cT + ∑' n, a (J + 5 + n) + 1 ≤ T) (hT0 : 0 < T) (hTJ : T⁻¹ ≤ msh (J + 5)) :
    ∃ β, LeadPath M Good e₁ gm pm s₀ (msh J) Λ T β := by
  have hρ := H.ρ_pos
  have hρ1 := H.ρ_le
  have hm5 : msh (J + 5) ≤ msh J := msh_anti (by omega)
  obtain ⟨e, he, D, hD, hc, hl⟩ := lead_dir H
  obtain ⟨y', hy0⟩ := hcone e he
  have hy : ∀ j, J + 5 ≤ j → _ := fun j hj => hy0 j (by omega)
  obtain ⟨hy1, hy2⟩ := tendsto_of_near he fun j hj => (hy j hj).1
  set F := LeadF e₁ gm pm s₀ (msh J) Λ with hF
  have hgF : gm ∈ F := ⟨Or.inl (Metric.mem_ball_self (by linarith)), by rw [dist_self, H.norm_gm]; simp⟩
  have hw0 := H.width_pos
  have hgn : ‖gm‖ ≤ 1 := by rw [H.norm_gm]; linarith [H.s₀_le]
  have hcn := H.corner_coord.2.2
  have hpn : ‖pm‖ ≤ 48 / 100 := by linarith [(H.ball_coord H.pm_mem).2.2.2.2]
  have hqn := (hy (J + 5) le_rfl).1
  -- the tube
  obtain ⟨σ, h1, h2, h3, h4⟩ := route (y' (J + 5)) (gm + msh (J + 5) • e) (Q3.corner e₁ pm) pm
  have hq0 : ‖gm + msh (J + 5) • e‖ ≤ 11 / 10 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (msh_pos _).le]; linarith
  have hqn' : ‖y' (J + 5)‖ ≤ 2 := by
    have := norm_sub_norm_le (y' (J + 5)) (gm + msh (J + 5) • e)
    linarith
  have h5 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ‖σ s - σ s'‖ ≤ 12 * |s - s'| := fun s hs s' hs' => (h1 s hs s' hs').trans (mul_le_mul_of_nonneg_right (by
    rw [norm_sub_rev] at hqn
    linarith [norm_sub_le (Q3.corner e₁ pm) (gm + msh (J + 5) • e), norm_sub_le pm (Q3.corner e₁ pm)]) (abs_nonneg _))
  have hB : Convex ℝ (Metric.closedBall (0 : Space d) 2) := convex_closedBall _ _
  have b1 : y' (J + 5) ∈ Metric.closedBall (0 : Space d) 2 := mem_closedBall_zero_iff.2 hqn'
  have b2 : gm + msh (J + 5) • e ∈ Metric.closedBall (0 : Space d) 2 := mem_closedBall_zero_iff.2 (by linarith)
  have b3 : Q3.corner e₁ pm ∈ Metric.closedBall (0 : Space d) 2 := mem_closedBall_zero_iff.2 (by linarith)
  have b4 : pm ∈ Metric.closedBall (0 : Space d) 2 := mem_closedBall_zero_iff.2 (by linarith)
  have h6 : MapsTo σ (Icc 0 1) (Metric.closedBall 0 2) := fun s _ => by
    rcases h4 s with h | h | h
    exacts [hB.segment_subset b1 b2 h, hB.segment_subset b2 b3 h, hB.segment_subset b3 b4 h]
  have hσc : ContinuousOn σ (Icc 0 1) := (LipschitzOnWith.of_dist_le_mul (K := 12) fun s hs s' hs' => by rw [dist_eq_norm, Real.dist_eq]; exact h5 s hs s' hs').continuousOn
  have h7 : Metric.cthickening (Q3.width Λ⁻¹ Λ⁻¹ (msh J) / 16) (σ '' Icc 0 1) ⊆ Off' F gm (J + 5) := fun z hz => by
    rw [(isCompact_Icc.image_of_continuousOn hσc).cthickening_eq_biUnion_closedBall (by linarith)] at hz
    obtain ⟨_, ⟨s, _, rfl⟩, hz⟩ := mem_iUnion₂.1 hz
    exact tube_sub H he hD hc hl hqn (h4 s) hz
  have h8 := (Tkt.intDist_anti h7 _ _).trans (htube σ h5 h6 (by rw [h2]; exact (hy (J + 5) le_rfl).2.1) h3)
  rw [h2, h3, Tkt.intDist_comm] at h8
  obtain ⟨R, L, g1, g2, g3, g4, g5⟩ := assemble hM hgF hy2 hcT ha has h8 (fun n => (Tkt.intDist_anti (cone_sub H he hD hl (Nat.le_add_right (J + 5) n)) _ _).trans (hy (J + 5 + n) (Nat.le_add_right _ _)).2.2) one_pos
  obtain ⟨g6, g7⟩ := unit_path g1.reverse
  have hin : ∀ τ ∈ Icc (0 : ℝ) 1, R (L - L * τ) ∈ F := fun τ hτ => g1.mapsTo ⟨by linarith [mul_le_of_le_one_right g1.1 hτ.2], by linarith [mul_nonneg g1.1 hτ.1]⟩
  refine ⟨fun τ => R (L - L * τ), g6, by simpa using g3, by simpa using g2, g7.trans (ENNReal.ofReal_le_ofReal (g4.trans hT)), fun τ hτ => (hin τ hτ).1, fun τ hτ => (hin τ hτ).2, fun ℓ hℓ hℓ' => ?_⟩
  obtain ⟨n, k1, k2⟩ := exists_scale hℓ (hℓ'.trans hTJ)
  obtain ⟨τ, hτ, k3, k4⟩ := g5 n
  have hyn := hy1 (J + 5 + n) (Nat.le_add_right _ _)
  have hL : 0 < L := by
    refine g1.1.lt_of_ne fun h => ?_
    rw [g2.symm.trans ((congrArg R h).trans g3), H.norm_gm] at hpn
    linarith [H.le_s₀]
  have k5 : L - L * (1 - τ / L) = τ := by field_simp; ring
  refine ⟨1 - τ / L, ⟨by linarith [(div_le_one hL).2 hτ.2], by linarith [div_nonneg hτ.1 hL.le]⟩, ?_, ?_, fun τ' hτ' => ?_⟩
  · change Good (R (L - L * (1 - τ / L))); rw [k5, k3]; exact (hy (J + 5 + n) (Nat.le_add_right _ _)).2.1
  · change dist (R (L - L * (1 - τ / L))) gm ≤ ℓ; rw [k5, k3, dist_eq_norm]; linarith
  · rw [dist_eq_norm]
    refine k2.trans (k4 _ ⟨by linarith [mul_le_of_le_one_right hL.le hτ'.2], ?_⟩)
    linarith [mul_le_mul_of_nonneg_left hτ'.1 hL.le]

end ChargeContinuity.Q4
