import ChargeContinuity.B2Core

/-!
# `StB2`, part (a): exits

`StB1` in the coordinates `z + 2^{-k}·` for the centres `z` of `C 2^{dk}` cells (the zoomed noise is again a noise, with the same constants), then the Weyl rule for `H_k` (and `G`), whose oscillation at distance `2^{-k}` is at most `εk/(3 max(b,1))`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open HigherDimLFPP.DGZ (cbox latPt)
open NonposCharge.Proofs.S05Mta (bigBox card_bigBox)
open NonposCharge.Proofs (mem_cbox_zero)
open StrongConfluence.Gbd (exists_cell exists_cbox_of_isBounded)
open AllChargeCovariance (IsAdmissible)
open ChargeContinuity.Skel
open scoped ENNReal NNReal

namespace ChargeContinuity.B2
variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

omit [NeZero d] in
theorem norm_le_of_cbox {w : Space d} (hw : w ∈ cbox (0 : Space d) 1) : ‖w‖ ≤ d := by
  have h2 : ‖w‖ ≤ ∑ i, |w i| := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    simp only [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  refine h2.trans ((Finset.sum_le_sum fun i _ => mem_cbox_zero.1 hw i).trans_eq ?_)
  simp

/-- `g = X_k + H_k + G'`, `G' = 0` or `G` -/
theorem exists_dec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {g : Ω → Distr d} (hg : IsXh S g) (k : ℕ) :
    ∃ G' : Ω → C(Space d, ℝ), (∀ ω, g ω = addF (A2.Xk S k ω) (S.sharp k ω + G' ω : C(Space d, ℝ))) ∧ ∀ ω x, |G' ω x| ≤ |S.G ω x| := by
  rcases hg with rfl | rfl
  · exact ⟨fun _ => 0, fun ω => by rw [add_zero]; exact A2.Hfine_eq S k ω, fun ω x => by simp⟩
  · refine ⟨S.G, fun ω => ?_, fun _ _ => le_rfl⟩
    rw [A2.h_eq, A2.Hfine_eq S k ω]
    change A2.Xk S k ω + HigherDimLQGMetric.ofCont (S.sharp k ω) + HigherDimLQGMetric.ofCont (S.G ω) = A2.Xk S k ω + HigherDimLQGMetric.ofCont (S.sharp k ω + S.G ω)
    rw [HigherDimLQGMetric.ofCont_add, add_assoc]

theorem isAdmissible_g (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {g : Ω → Distr d} (hg : IsXh S g) : IsAdmissible (E := Space d) g P := by
  rcases hg with rfl | rfl
  · exact ST.isAdmissible_X S
  · exact ST.isAdmissible_of_field (A2.isSpherePinnedField_h hd S).field

/-- the number `θ e^{-εk} u_k(t,x)` is below the bound of `exit_core` -/
theorem num_le {t θ b' ε H χ : ℝ} (k : ℕ) (_ht : 0 ≤ t) (htb : t ≤ b') (hb' : 1 ≤ b') (hθ : 0 < θ) (hε : 0 < ε) :
    ENNReal.ofReal (θ * Real.exp (-ε * k) * (msh k ^ χ * Real.exp (t * H))) ≤
      ENNReal.ofReal (Real.exp (t * (H - ε * k / (3 * b') - ε * k / (3 * b')))) * (ENNReal.ofReal (msh k ^ χ) * ENNReal.ofReal (θ * Real.exp (-(ε * k / 3)))) := by
  have hr : 0 < msh k ^ χ := Real.rpow_pos_of_pos (msh_pos k) _
  rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : t * (ε * k / (3 * b')) ≤ ε * k / 3 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 0 ≤ ε * k := by positivity
    nlinarith
  have h2 : Real.exp (-ε * k) * Real.exp (t * H) ≤ Real.exp (t * (H - ε * k / (3 * b') - ε * k / (3 * b'))) * Real.exp (-(ε * k / 3)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc _ = (θ * msh k ^ χ) * (Real.exp (-ε * k) * Real.exp (t * H)) := by ring
    _ ≤ (θ * msh k ^ χ) * (Real.exp (t * (H - ε * k / (3 * b') - ε * k / (3 * b'))) * Real.exp (-(ε * k / 3))) := by gcongr
    _ = _ := by ring

/-- **`StB2`(a)** -/
theorem exits (hd : 2 ≤ d) {pm b Λ : ℝ} (h1 : ∀ (V : Set (Space d)) (ρ : ℝ), IsCompact V → 0 < ρ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (T : Set ℝ) (θ : ℝ), IsPar K χ D b Λ T → 0 < θ → θ ≤ 1 → Low K D T θ pm →
        ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (u : ℝ), 1 ≤ u → Off P (C * Real.exp (-c * u ^ 2 / Real.log (2 + u))) fun ω =>
          ∀ t ∈ T, ∀ (Q : ℝ → Space d) (v v' : ℝ), IsPath (D t (S.Hfine ω)).toExtMetric Q v v' → MapsTo Q (Icc v v') V → ρ ≤ Metric.diam (Q '' Icc v v') → ENNReal.ofReal (θ * Real.exp (-u)) ≤ (D t (S.Hfine ω)).toExtMetric.len Q v v')
    {F : Set (Space d)} (hF : Bornology.IsBounded F) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (T : Set ℝ) (θ : ℝ), IsPar K χ D b Λ T → 0 < θ → θ ≤ 1 → Low K D T θ pm →
        ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (g : Ω → Distr d), IsXh S g → ∀ (ε : ℝ) (k : ℕ), 0 < ε → ε ≤ 1 → 3 * (1 / ε) ≤ k →
          Off P (C * Real.exp (C * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2))) fun ω => ∀ t ∈ T, ∀ x ∈ F, ∀ (Q : ℝ → Space d) (v v' : ℝ), IsPath (D t (g ω)).toExtMetric Q v v' → Q v = x → msh k ≤ ‖Q v' - x‖ →
            ENNReal.ofReal (θ * Real.exp (-ε * k) * uk S χ k t x ω) ≤ (D t (g ω)).toExtMetric.len Q v v' := by
  set b' : ℝ := max b 1
  have hb1 : 1 ≤ b' := le_max_right _ _
  have hb0 : 0 < b' := by linarith
  obtain ⟨N, hN, -⟩ := exists_cbox_of_isBounded hF
  obtain ⟨c₁, C₁, hc₁, hC₁, g₁⟩ := h1 (Metric.closedBall 0 (d + 1)) 1 (isCompact_closedBall _ _) one_pos
  obtain ⟨c₂, C₂, hc₂, hC₂, g₂⟩ := A2.H_osc_tail K hd (pinA d) hF 1
  obtain ⟨c₃, C₃, hc₃, hC₃, g₃⟩ := A2.G_tail K hd (hF.cthickening (δ := 1))
  have hlog := Real.log_nonneg one_le_two
  set M : ℝ := (2 * N + 5) ^ d with hM
  have hM0 : 0 < M := by positivity
  set β : ℝ := 1 / (3 * b') with hβ
  have hβ0 : 0 < β := by positivity
  have hdl : 0 ≤ d * Real.log 2 := by positivity
  refine ⟨min (c₁ * (1 / 3) ^ 2) (min (c₂ * β ^ 2) (c₃ * β ^ 2 / 2)), (M * C₁ + d * Real.log 2) + (C₂ + (C₃ + 0)), by positivity, by positivity, fun χ D T θ hT hθ hθ1 hlow {Ω _ P} S g hg ε k hε hε1 hk => ?_⟩
  have := S.isProbabilityMeasure
  have hk3 : 1 ≤ ε * k / 3 := by
    rw [mul_one_div, div_le_iff₀ hε] at hk; linarith
  have hr : 0 < msh k := msh_pos k
  have hl := A2.log_ge k
  have hεk : 0 ≤ ε * k := by positivity
  obtain ⟨G', hG, hG'⟩ := exists_dec S hg k
  choose S' hS' _ _ _ using fun n : Fin d → ℤ => A2.exists_zoom S k (latPt ((2 : ℝ)⁻¹ ^ k) n)
  let E₁ : (Fin d → ℤ) → Set Ω := fun n => {ω | ¬ ∀ t ∈ T, ∀ (Q : ℝ → Space d) (v v' : ℝ), IsPath (D t ((S' n).Hfine ω)).toExtMetric Q v v' → MapsTo Q (Icc v v') (Metric.closedBall 0 (d + 1)) → 1 ≤ Metric.diam (Q '' Icc v v') →
    ENNReal.ofReal (θ * Real.exp (-(ε * k / 3))) ≤ (D t ((S' n).Hfine ω)).toExtMetric.len Q v v'}
  let E₂ : Set Ω := {ω | ∃ x ∈ F, ∃ y : Space d, ‖x - y‖ ≤ (1 : Polynomial ℝ).eval (k : ℝ) * 2⁻¹ ^ k ∧ ε * k / (3 * b') < |S.H 0 k x ω - S.H 0 k y ω| + |smoothAvg (pinA d) (S.h ω) k x - S.H 0 k x ω|}
  let E₃ : Set Ω := {ω | ∃ x ∈ Metric.cthickening 1 F, ε * k / (3 * b') < |S.G ω x|}
  have eβ : ε * k / (3 * b') = β * (ε * k) := by rw [hβ]; ring
  have p₁ : P (⋃ n ∈ bigBox d N k, E₁ n) ≤ ENNReal.ofReal (A2.oscB (c₁ * (1 / 3) ^ 2) (M * C₁ + d * Real.log 2) k (ε * k)) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun n _ => g₁ χ D T θ hT hθ hθ1 hlow (S' n) _ hk3).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (card_bigBox d N k) (by positivity)).trans ?_)
    rw [mul_mul_mul_comm, ← Real.exp_add]
    refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    have q1 : Real.log (2 + ε * k / 3) ≤ Real.log (k + 2) := Real.log_le_log (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    have q2 : 0 < Real.log (2 + ε * k / 3) := Real.log_pos (by linarith)
    have q3 : c₁ * (1 / 3) ^ 2 * (ε * k) ^ 2 / Real.log (k + 2) ≤ c₁ * (ε * k / 3) ^ 2 / Real.log (2 + ε * k / 3) := by
      rw [show c₁ * (1 / 3) ^ 2 * (ε * k) ^ 2 = c₁ * (ε * k / 3) ^ 2 by ring]
      exact div_le_div_of_nonneg_left (by positivity) q2 q1
    have q4 : 0 ≤ M * C₁ * k := by positivity
    have q5 : -c₁ * (ε * k / 3) ^ 2 / Real.log (2 + ε * k / 3) = -(c₁ * (ε * k / 3) ^ 2 / Real.log (2 + ε * k / 3)) := by ring
    rw [q5]; linarith
  have p₂ : P E₂ ≤ ENNReal.ofReal (A2.oscB (c₂ * β ^ 2) C₂ k (ε * k)) := (g₂ S k _ (by positivity)).trans (ENNReal.ofReal_le_ofReal (by
    rw [eβ, A2.oscB, mul_pow, ← mul_assoc]))
  have p₃ : P E₃ ≤ ENNReal.ofReal (A2.oscB (c₃ * β ^ 2 / 2) (C₃ + 0) k (ε * k)) := (g₃ S _ (by positivity)).trans (ENNReal.ofReal_le_ofReal (by
    refine le_trans (le_of_eq ?_) (A2.le_oscB (c := c₃ * β ^ 2) (by positivity) hC₃.le le_rfl k (ε * k))
    rw [eβ, show -c₃ * (β * (ε * k)) ^ 2 = -(c₃ * β ^ 2) * (ε * k) ^ 2 by ring]; simp))
  have e : ∀ c C : ℝ, C * Real.exp (C * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2)) = A2.oscB c C k (ε * k) := fun c C => by rw [A2.oscB, mul_pow, ← mul_assoc]
  rw [e]
  refine A2.oscB_union (by positivity) (by positivity) k _ (p₁ := P (⋃ n ∈ bigBox d N k, E₁ n)) (p₂ := P (E₂ ∪ E₃)) (le_trans (measure_mono_ae ?_) (measure_union_le _ _)) p₁
    (A2.oscB_union (by positivity) (by positivity) k _ (measure_union_le _ _) p₂ p₃)
  have hadm := A2.isAdmissible_Xk S k
  have a1 : ∀ᵐ ω ∂P, ∀ t ∈ T, Tkt.Reg (D t (A2.Xk S k ω)).toExtMetric := (ae_ball_iff hT.countable).2 fun t ht => A7.ae_reg (hT.fam t (hT.pos t ht)) P _ hadm
  have a2 := (ae_ball_iff hT.countable).2 fun t ht => (hT.fam t (hT.pos t ht)).weyl P _ hadm
  have a3 : ∀ᵐ ω ∂P, ∀ n : Fin d → ℤ, ∀ t ∈ T, ∀ x y : Space d, D t (A2.Xk S k ω) (latPt ((2 : ℝ)⁻¹ ^ k) n + msh k • x, latPt ((2 : ℝ)⁻¹ ^ k) n + msh k • y) = ENNReal.ofReal (msh k ^ χ t) * D t ((S' n).Hfine ω) (x, y) :=
    ae_all_iff.2 fun n => (ae_ball_iff hT.countable).2 fun t ht => by
      filter_upwards [(hT.fam t (hT.pos t ht)).similarity P _ hadm (latPt ((2 : ℝ)⁻¹ ^ k) n) (msh k) hr (LinearIsometryEquiv.refl ℝ _)] with ω h x y
      have h2 := h x y
      rw [A2.similarO_refl] at h2
      rw [hS' n ω]; exact h2
  filter_upwards [a1, a2, a3] with ω b1 b2 b3 hbad
  by_contra hn
  have hn' : ω ∉ (⋃ n ∈ bigBox d N k, E₁ n) ∪ (E₂ ∪ E₃) := hn
  simp only [E₁, E₂, E₃, mem_union, mem_iUnion₂, mem_ofPred_eq, not_or, not_exists, not_and, not_lt, not_not, Polynomial.eval_one, one_mul] at hn'
  obtain ⟨c1, c2, c3⟩ := hn'
  refine hbad fun t ht x hx Q v v' hQ h0 hv' => ?_
  obtain ⟨n, hnb, w, hw, hxw⟩ := exists_cell N k (hN hx)
  refine (num_le k (hT.pos t ht).le ((hT.le t ht).trans (le_max_left _ _)) hb1 hθ hε).trans ?_
  refine exit_core (M := (D t ((S' n).Hfine ω)).toExtMetric) (z := latPt ((2 : ℝ)⁻¹ ^ k) n) (c := msh k ^ χ t) (a := S.H 0 k x ω - ε * k / (3 * b') - ε * k / (3 * b')) (b1 t ht) (f := S.sharp k ω + G' ω) (fun p => ?_) (hT.pos t ht).le hr (Real.rpow_pos_of_pos hr _) (b3 n t ht) (N := d) ?_ (c1 n hnb t ht) (fun y hy => ?_) hQ h0 hv'
  · rw [hG ω]; exact b2 t ht _ p.1 p.2
  · rw [hxw, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_le_of_cbox hw) (by positivity)
  · have d1 := c2 x hx y hy
    have d2 := c3 y (Metric.mem_cthickening_of_dist_le y x 1 F hx (by rw [dist_eq_norm, norm_sub_rev]; exact hy.trans (msh_le_one k)))
    have d3 := (hG' ω y).trans d2
    have d4 := (le_add_of_nonneg_right (abs_nonneg (smoothAvg (pinA d) (S.h ω) k x - S.H 0 k x ω))).trans d1
    rw [abs_le] at d3 d4
    change _ ≤ S.H 0 k y ω + G' ω y
    linarith [d3.1, d4.2]

end ChargeContinuity.B2
