import ChargeContinuity.C4Det

/-!
# `StC4`, part 4: the weight near a point of the graph; numbers

* `near`: every point `y₀` of a graph of `w`-mass `≤ M` which meets the plateau has clearance `≥ 2κ`, `κ = c₁(m₀/(1+M))^e`, so `w` varies by a fixed factor at most in the ball of radius `κ` about `y₀`.
* `numbers`: the choice of the depth `⌊ηk⌋` in the Hölder lower bound and of the scales, for `k ≥ C(S+1)`.
* `mass_eq_zero`: a set which does not meet the graph has mass `0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric StrongConfluence
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped ENNReal NNReal

namespace ChargeContinuity.C4
variable {d : ℕ}

theorem mass_eq_zero {D : ExtMetric (Space d)} (hD : Reg D) (w : Space d → ℝ) {V : Set (Space d)} {G : Gr d} (hG : IsGr D V G) {A : Set (Space d)} (hA : MeasurableSet A) (h : Disjoint A G.im) : G.mass D w A = 0 := by
  rw [C3.mass_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hB : MeasurableSet (G.P i '' Icc (G.u i) (G.v i)) := (isCompact_Icc.image_of_continuousOn (hG.cont i)).isClosed.measurableSet
  have h1 : A ∩ G.P i '' Icc (G.u i) (G.v i) = ∅ := disjoint_iff_inter_eq_empty.1 (h.mono_right fun y hy => mem_iUnion.2 ⟨i, hy⟩)
  rw [C3.pathMeas_inter hD (hG.path i) hA hB (mapsTo_image _ _), h1, measure_empty]

theorem clr_plateau [NeZero d] {p : Space d} (hp : ‖p‖ ≤ 3 * √d) : 1 ≤ A6.clr (V3 d) p := by
  have hd : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hne : ((V3 d)ᶜ).Nonempty := by
    let j : Fin d := ⟨0, NeZero.pos d⟩
    refine ⟨EuclideanSpace.single j (6 * √d), fun h => ?_⟩
    rw [V3, mem_ball_zero_iff] at h
    simp [abs_of_nonneg (Real.sqrt_nonneg _)] at h
  refine (Metric.le_infDist hne).2 fun y hy => ?_
  have h1 : 6 * √d ≤ ‖y‖ := by
    rw [V3, mem_compl_iff, mem_ball_zero_iff, not_lt] at hy; exact hy
  rw [dist_eq_norm, norm_sub_rev]
  linarith [norm_sub_norm_le y p]

/-- **The weight near a point of the graph.** -/
theorem near [NeZero d] {w : Space d → ℝ} {p b₁ : ℝ} (hw : IsBdyWeight (V3 d) w p (Pl3 d)) (hb : 0 ≤ b₁) (hbp : b₁ < p) : ∃ c₁ cw : ℝ, 0 < c₁ ∧ 0 < cw ∧ ∀ (D : ExtMetric (Space d)) (m₀ M : ℝ), Reg D → 0 < m₀ → m₀ ≤ 1 → A6.LowB D (V3 d) m₀ b₁ → 0 ≤ M →
    ∀ G : Gr d, IsGr D (V3 d) G → G.mass D w univ ≤ ENNReal.ofReal M → (∃ q ∈ G.im, ‖q‖ ≤ 3 * √d) → ∀ y₀ ∈ G.im, ∀ y, ‖y - y₀‖ ≤ c₁ * (m₀ / (1 + M)) ^ (1 / (p - b₁)) → y ∈ V3 d ∧ w y ≤ cw * w y₀ ∧ w y₀ ≤ cw * w y := by
  have hU : IsOpen (V3 d) := Metric.isOpen_ball
  obtain ⟨c₁, hc₁, -, h⟩ := A6.clearance' hU hw hb hbp
  obtain ⟨C, hC, hlip⟩ := A6.log_weight_lip hU Metric.isBounded_ball hw (hb.trans_lt hbp)
  refine ⟨c₁ / 2, Real.exp C, by positivity, Real.exp_pos _, fun D m₀ M hD hm hm1 hlow hM G hG hmass ⟨q, hq, hq'⟩ y₀ hy₀ y hy => ?_⟩
  obtain ⟨S, e, e', h1, h2, h3, h4, h5⟩ := exists_path hD w hG hq hy₀
  have h6 := h D m₀ hD hm hlow S e e' M h1 (h4.mono_right hG.sub) hM (h5.trans hmass) e (left_mem_Icc.2 h1.curve.1) e' (right_mem_Icc.2 h1.curve.1)
  have hb1 : (m₀ / (1 + M)) ^ (1 / (p - b₁)) ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).2 (by linarith)) (by have := sub_pos.2 hbp; positivity)
  have hb0 : 0 < (m₀ / (1 + M)) ^ (1 / (p - b₁)) := Real.rpow_pos_of_pos (by positivity) _
  rw [h2, h3, min_eq_right (clr_plateau hq'), min_eq_right hb1] at h6
  have hcl : 0 < A6.clr (V3 d) y₀ := (mul_pos hc₁ hb0).trans_le h6
  have hy' : ‖y₀ - y‖ ≤ A6.clr (V3 d) y₀ / 2 := by rw [norm_sub_rev]; linarith
  have hyV : y ∈ V3 d := A6.mem_of_clr_pos (U := V3 d) (by linarith [A6.clr_le_add (V3 d) y₀ y])
  have h7 := hlip y₀ (hG.sub hy₀) y hy'
  have h8 : C * ‖y₀ - y‖ / A6.clr (V3 d) y₀ ≤ C := by
    rw [div_le_iff₀ hcl]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have w0 := A6.bdy_pos hw _ (hG.sub hy₀)
  have w1 := A6.bdy_pos hw _ hyV
  obtain ⟨h9, h10⟩ := abs_le.1 (h7.trans h8)
  refine ⟨hyV, ?_, ?_⟩
  · rw [← Real.log_le_log_iff w1 (by positivity), Real.log_mul (Real.exp_pos _).ne' w0.ne', Real.log_exp]; linarith
  · rw [← Real.log_le_log_iff w0 (by positivity), Real.log_mul (Real.exp_pos _).ne' w1.ne', Real.log_exp]; linarith

theorem two_rpow (x : ℝ) : (2 : ℝ) ^ x = Real.exp (Real.log 2 * x) := Real.rpow_def_of_pos two_pos x

/-- **Numbers.** `e = 1/(p-b₁)`, `C₀` the constant of the Hölder lower bound. -/
theorem numbers {e C₀ c₁ C' : ℝ} (he : 0 < e) (hC₀ : 0 < C₀) (hc₁ : 0 < c₁) (hC' : 0 < C') : ∃ η Cs : ℝ, 0 < η ∧ 0 < Cs ∧ ∀ (S : ℝ) (k : ℕ), 0 ≤ S → Cs * (S + 1) ≤ k →
    4 * (2 : ℝ) ^ (-(k / 4 : ℝ)) ≤ c₁ * (Real.exp (-(C₀ * (⌊η * k⌋₊ : ℝ))) / (1 + 2 * Real.exp (S / 2))) ^ e ∧ C' * msh k ≤ (2 : ℝ) ^ (-(k / 2 : ℝ)) / 4 := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  set L := Real.log 2
  refine ⟨L / (16 * e * C₀), 16 * (2 * e + |Real.log (4 / c₁)| + |Real.log (4 * C')|) / L, by positivity, by positivity, fun S k hS hk => ?_⟩
  have hk' : 16 * (2 * e + |Real.log (4 / c₁)| + |Real.log (4 * C')|) * (S + 1) ≤ k * L := by
    rwa [div_mul_eq_mul_div, div_le_iff₀ hL] at hk
  have p1 := abs_nonneg (Real.log (4 / c₁))
  have p2 := abs_nonneg (Real.log (4 * C'))
  have hk2 : 16 * (2 * e + |Real.log (4 / c₁)| + |Real.log (4 * C')| + 2 * e * S) ≤ k * L := by nlinarith [mul_nonneg p1 hS, mul_nonneg p2 hS]
  have hkL : 0 ≤ k * L := by positivity
  constructor
  · set n' : ℝ := (⌊L / (16 * e * C₀) * k⌋₊ : ℝ)
    have hn : n' ≤ L / (16 * e * C₀) * k := Nat.floor_le (by positivity)
    have hn2 : e * (C₀ * n') ≤ k * L / 16 := by
      calc e * (C₀ * n') ≤ e * (C₀ * (L / (16 * e * C₀) * k)) := by gcongr
        _ = _ := by field_simp
    have h1 : 1 + 2 * Real.exp (S / 2) ≤ Real.exp (2 + S / 2) := by
      rw [Real.exp_add]
      have := Real.add_one_le_exp (2 : ℝ)
      have := Real.one_le_exp (x := S / 2) (by linarith)
      nlinarith
    have h2 : Real.exp (-(C₀ * n') - (2 + S / 2)) ≤ Real.exp (-(C₀ * n')) / (1 + 2 * Real.exp (S / 2)) := by
      rw [Real.exp_sub]; exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) h1
    have h3 := Real.rpow_le_rpow (Real.exp_pos _).le h2 he.le
    rw [← Real.exp_mul] at h3
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 hc₁.le)
    have h4 : (4 : ℝ) = c₁ * Real.exp (Real.log (4 / c₁)) := by rw [Real.exp_log (by positivity)]; field_simp
    rw [two_rpow]
    nth_rewrite 1 [h4]
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc₁.le
    nlinarith [le_abs_self (Real.log (4 / c₁)), mul_nonneg he.le hS]
  · have h4 : C' = Real.exp (Real.log (4 * C')) / 4 := by rw [Real.exp_log (by positivity)]; field_simp
    have h5 : msh k = Real.exp (-(k * L)) := by
      rw [msh, ← Real.exp_log (show (0 : ℝ) < 2⁻¹ ^ k by positivity), Real.log_pow, Real.log_inv, mul_neg]
    rw [two_rpow, h5]
    nth_rewrite 1 [h4]
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (by norm_num)
    nlinarith [le_abs_self (Real.log (4 * C')), mul_nonneg he.le hS]

/-- the scales `r_j = (2^{J₀})^{-j}`, `n < j ≤ 2n`, `n = ⌊k/(4J₀)⌋`, are between `2^{-k/2}` and `2^{-k/4}` -/
theorem scales {J₀ k : ℕ} (hJ : 2 ≤ J₀) {j : ℤ} (hj : j ∈ Finset.Icc (((k / (4 * J₀) : ℕ) : ℤ) + 1) (2 * (k / (4 * J₀) : ℕ))) :
    (2 : ℝ) ^ (-(k / 2 : ℝ)) ≤ ((2 : ℝ) ^ J₀) ^ (-j) ∧ ((2 : ℝ) ^ J₀) ^ (-j) ≤ (2 : ℝ) ^ (-(k / 4 : ℝ)) := by
  set n := k / (4 * J₀) with hn
  have h1 : 4 * J₀ * n ≤ k := Nat.mul_div_le _ _
  have h2 : k < 4 * J₀ * (n + 1) := Nat.lt_mul_div_succ _ (by omega)
  obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 hj
  have e : ((2 : ℝ) ^ J₀) ^ (-j) = (2 : ℝ) ^ (-(J₀ * j : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring
  have r1 : (4 : ℝ) * J₀ * n ≤ k := by exact_mod_cast h1
  have r2 : (k : ℝ) < 4 * J₀ * (n + 1) := by exact_mod_cast h2
  have r3 : (n : ℝ) + 1 ≤ j := by exact_mod_cast h3
  have r4 : (j : ℝ) ≤ 2 * n := by exact_mod_cast h4
  have r5 : (0 : ℝ) < J₀ := by exact_mod_cast (by omega : 0 < J₀)
  rw [e]
  constructor <;> refine Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ?_)
  · nlinarith
  · nlinarith

end ChargeContinuity.C4
