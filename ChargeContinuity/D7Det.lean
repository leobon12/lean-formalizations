import ChargeContinuity.D8Det
import ChargeContinuity.A6Main

/-!
# `StD7`, part 1: the deterministic facts about `Z` (Lemma 4.5 without probability)

For a locally regular metric `M` with `M(x,y) ≥ e^{-E}(|x-y| ∧ 1)^{b₁}` in the unit ball and `Z ≤ e^E`, `P > b₁ + 1`, `p > P`:
* `near_width`: a path with `∫ w ds ≤ 2e^E Δ^P`, `Δ` its displacement in the first coordinate, has `Δ ≥ 2^{-b₁-1}e^{-2E}`;
* `near_clear`: it keeps clearance `≥ e^{-A(E+1)}`: it cannot stay in a thin layer at the sphere, and from a point of clearance `ζ` the clearance is controlled by `StA6`(a);
* `calEv_of`: so `Z` is attained (compactness and lower semicontinuity), and every optimizing path has these bounds: `CalEv M w P (A(E+1))`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric StrongConfluence
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel ChargeContinuity.A6
open scoped ENNReal

namespace ChargeContinuity.D7
variable {d : ℕ} [NeZero d] {M : ExtMetric (Space d)} {w : Space d → ℝ} {γ : ℝ → Space d} {u v E Pw p b₁ : ℝ} {Pl : Set (Space d)}

/-- a near optimizer: `∫ w ds ≤ 2 e^E Δ^P` -/
structure Near (M : ExtMetric (Space d)) (w : Space d → ℝ) (Pw E : ℝ) (γ : ℝ → Space d) (u v : ℝ) : Prop extends IsPath M γ u v where
  mapsTo : MapsTo γ (Icc u v) (Metric.ball 0 1)
  lt : γ u 0 < γ v 0
  le : wlen M w γ u v ≤ ENNReal.ofReal (Real.exp (E + Real.log 2) * (γ v 0 - γ u 0) ^ Pw)

theorem coord_le_two {x y : Space d} (hx : x ∈ Metric.ball (0 : Space d) 1) (hy : y ∈ Metric.ball (0 : Space d) 1) : y 0 - x 0 ≤ 2 := by
  rw [mem_ball_zero_iff] at hx hy
  exact D8.coord_sub_le.trans ((norm_sub_le _ _).trans (by linarith))

/-- the lower bound of the distance in terms of the first coordinates -/
theorem low_coord (hb : 0 < b₁) (hlow : LowB M (Metric.ball 0 1) (Real.exp (-E)) b₁) {x y : Space d} (hx : x ∈ Metric.ball (0 : Space d) 1) (hy : y ∈ Metric.ball (0 : Space d) 1) (h : x 0 < y 0) :
    ENNReal.ofReal (Real.exp (-E) * ((y 0 - x 0) / 2) ^ b₁) ≤ M (x, y) := by
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (le_min ?_ ?_) hb.le) (Real.exp_pos _).le)).trans (hlow x hx y hy)
  · rw [norm_sub_rev]; exact le_trans (by linarith) (D8.coord_sub_le (x := x) (y := y))
  · linarith [coord_le_two hx hy]

theorem low_len (hb : 0 < b₁) (hlow : LowB M (Metric.ball 0 1) (Real.exp (-E)) b₁) (hP : IsPath M γ u v) (hm : MapsTo γ (Icc u v) (Metric.ball 0 1)) (h : γ u 0 < γ v 0) :
    ENNReal.ofReal (Real.exp (-E) * ((γ v 0 - γ u 0) / 2) ^ b₁) ≤ M.len γ u v :=
  (low_coord hb hlow (hm (left_mem_Icc.2 hP.curve.1)) (hm (right_mem_Icc.2 hP.curve.1)) h).trans (M.le_len _ hP.curve.1)

/-- `(Δ/2)^{b₁} = Δ^{b₁} e^{-b₁ log 2}` -/
theorem half_rpow {Δ : ℝ} (h : 0 < Δ) (b : ℝ) : (Δ / 2) ^ b = Δ ^ b * Real.exp (-(b * Real.log 2)) := by
  rw [Real.div_rpow h.le two_pos.le, Real.rpow_def_of_pos two_pos, div_eq_mul_inv, ← Real.exp_neg, mul_comm (Real.log 2)]

theorem near_width (hw : IsBdyWeight (Metric.ball 0 1) w p Pl) (hb : 0 < b₁) (hP : b₁ + 1 < Pw) (hE : 0 ≤ E) (hlow : LowB M (Metric.ball 0 1) (Real.exp (-E)) b₁) (h : Near M w Pw E γ u v) :
    Real.exp (-(2 * E + (b₁ + 1) * Real.log 2)) ≤ γ v 0 - γ u 0 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 := ((low_len hb hlow h.toIsPath h.mapsTo h.lt).trans (D8.len_le_wlen hw h.toIsPath h.mapsTo)).trans h.le
  set Δ := γ v 0 - γ u 0
  have hΔ : 0 < Δ := sub_pos.2 h.lt
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), half_rpow hΔ, show Pw = b₁ + (Pw - b₁) by ring, Real.rpow_add hΔ] at h1
  rcases le_total 1 Δ with h2 | h2
  · exact (Real.exp_le_one_iff.2 (by have : 0 ≤ (b₁ + 1) * Real.log 2 := by positivity
                                     linarith)).trans h2
  have h3 : Δ ^ (Pw - b₁) ≤ Δ := by simpa using Real.rpow_le_rpow_of_exponent_ge hΔ h2 (show (1 : ℝ) ≤ Pw - b₁ by linarith)
  have h4 : 0 < Δ ^ b₁ := Real.rpow_pos_of_pos hΔ _
  have h5 : Real.exp (-E) * Real.exp (-(b₁ * Real.log 2)) ≤ Real.exp (E + Real.log 2) * Δ ^ (Pw - b₁) := le_of_mul_le_mul_left (by linarith) h4
  have h6 : Real.exp (E + Real.log 2) * Real.exp (-(2 * E + (b₁ + 1) * Real.log 2)) = Real.exp (-E) * Real.exp (-(b₁ * Real.log 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  exact (le_of_mul_le_mul_left (h6.trans_le h5) (Real.exp_pos _)).trans h3

/-- **clearance of a near optimizer**; `A` depends on `w`, `p`, `P`, `b₁` only -/
theorem near_clear (hw : IsBdyWeight (Metric.ball (0 : Space d) 1) w p Pl) (hb : 0 < b₁) (hP : b₁ + 1 < Pw) (hp : Pw < p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (M : ExtMetric (Space d)) (E : ℝ), Reg M → 0 ≤ E → LowB M (Metric.ball 0 1) (Real.exp (-E)) b₁ → ∀ (γ : ℝ → Space d) (u v : ℝ), Near M w Pw E γ u v →
      ∀ s ∈ Icc u v, Real.exp (-(A * (E + 1))) ≤ clr (Metric.ball 0 1) (γ s) := by
  obtain ⟨c₁, hc₁, hc₁1, hA6⟩ := clearance' Metric.isOpen_ball hw hb.le (show b₁ < p by linarith)
  obtain ⟨ε, hε, hbd⟩ := hw.boundary
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp0 : 0 < p := by linarith
  have hpb : 0 < p - b₁ := by linarith
  have hPw : 0 < Pw := by linarith
  obtain ⟨e₀, he₀, he₀ε⟩ : ∃ e₀ : ℝ, 0 ≤ e₀ ∧ Real.exp (-e₀) ≤ ε :=
    ⟨-Real.log (min ε 1), neg_nonneg.2 (Real.log_nonpos (by positivity) (min_le_right _ _)), by rw [neg_neg, Real.exp_log (by positivity)]; exact min_le_left _ _⟩
  obtain ⟨e₁, he₁, he₁c⟩ : ∃ e₁ : ℝ, 0 ≤ e₁ ∧ Real.exp (-e₁) = c₁ := ⟨-Real.log c₁, neg_nonneg.2 (Real.log_nonpos hc₁.le hc₁1), by rw [neg_neg, Real.exp_log hc₁]⟩
  set z₁ := (2 + 2 * b₁) / p
  set z₀ := ((b₁ * (b₁ + 2) + 1 + Pw) * Real.log 2 + 1) / p
  set y₁ := 2 / (p - b₁)
  set y₀ := (2 + Pw) * Real.log 2 / (p - b₁)
  have hz₁ : 0 ≤ z₁ := by positivity
  have hz₀ : 0 ≤ z₀ := by positivity
  have hy₁ : 0 ≤ y₁ := by positivity
  have hy₀ : 0 ≤ y₀ := by positivity
  refine ⟨e₁ + e₀ + z₁ + z₀ + y₁ + y₀, by positivity, fun M E hM hE hlow γ u v h s hs => ?_⟩
  set z := z₁ * E + z₀ + e₀ with hz
  have hz0 : 0 ≤ z := by positivity
  have hW := h.le.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_pos.2 h.lt).le (coord_le_two (h.mapsTo (left_mem_Icc.2 h.curve.1)) (h.mapsTo (right_mem_Icc.2 h.curve.1))) hPw.le) (Real.exp_pos _).le))
  have eW : Real.exp (E + Real.log 2) * 2 ^ Pw = Real.exp (E + Real.log 2 + Pw * Real.log 2) := by rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]; congr 1; ring
  rw [eW] at hW
  set W := Real.exp (E + Real.log 2 + Pw * Real.log 2) with hWd
  -- the path leaves the layer
  have key : ∃ r ∈ Icc u v, Real.exp (-z) ≤ clr (Metric.ball 0 1) (γ r) := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ r ∈ Icc u v, Real.exp (p * z) ≤ w (γ r) := fun r hr => by
      have h2 := hcon r hr
      have h3 : 0 < clr (Metric.ball (0 : Space d) 1) (γ r) := by
        rw [clr_ball 0 one_pos (h.mapsTo hr), sub_zero]
        have := mem_ball_zero_iff.1 (h.mapsTo hr); linarith
      rw [hbd _ (h.mapsTo hr) (h2.trans_le ((Real.exp_le_exp.2 (by rw [hz]; linarith [mul_nonneg hz₁ hE])).trans he₀ε))]
      refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_nonpos h3 h2.le (neg_nonpos.2 hp0.le))
      rw [← Real.exp_mul]; congr 1; ring
    have h4 := ((mul_le_mul' le_rfl (low_len hb hlow h.toIsPath h.mapsTo h.lt)).trans (le_wlen h.toIsPath h1)).trans hW
    have h5 := near_width hw hb hP hE hlow h
    have hΔ : 0 < γ v 0 - γ u 0 := sub_pos.2 h.lt
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, half_rpow hΔ] at h4
    have h6 : Real.exp (-(2 * E + (b₁ + 1) * Real.log 2) * b₁) ≤ (γ v 0 - γ u 0) ^ b₁ := by
      rw [Real.exp_mul]; exact Real.rpow_le_rpow (Real.exp_pos _).le h5 hb.le
    have h7 : Real.exp (p * z) * (Real.exp (-E) * (Real.exp (-(2 * E + (b₁ + 1) * Real.log 2) * b₁) * Real.exp (-(b₁ * Real.log 2)))) ≤ W := le_trans (by gcongr) h4
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hWd, Real.exp_le_exp] at h7
    have h8 : p * z = (2 + 2 * b₁) * E + ((b₁ * (b₁ + 2) + 1 + Pw) * Real.log 2 + 1) + p * e₀ := by
      rw [hz]; simp only [z₁, z₀]; field_simp
    rw [h8] at h7
    nlinarith [mul_nonneg hp0.le he₀]
  obtain ⟨r, hr, hr1⟩ := key
  have h1 := hA6 M _ hM (Real.exp_pos _) hlow γ u v W h.toIsPath h.mapsTo (Real.exp_pos _).le hW r hr s hs
  refine le_trans ?_ h1
  have hW1 : 1 ≤ W := Real.one_le_exp (by positivity)
  have h2 : Real.exp (-(y₁ * E + y₀)) ≤ (Real.exp (-E) / (1 + W)) ^ (1 / (p - b₁)) := by
    have h3 : Real.exp (-(2 * E + (2 + Pw) * Real.log 2)) ≤ Real.exp (-E) / (1 + W) := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.exp (-(2 * E + (2 + Pw) * Real.log 2)) * (1 + W) ≤ Real.exp (-(2 * E + (2 + Pw) * Real.log 2)) * (Real.exp (Real.log 2) * W) := by
            rw [Real.exp_log two_pos]; gcongr; linarith
        _ = Real.exp (-E) := by rw [hWd, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (Real.exp_pos _).le h3 (by positivity))
    rw [← Real.exp_mul]; congr 1; simp only [y₁, y₀]; field_simp
  have h3 : Real.exp (-(z + (y₁ * E + y₀))) ≤ min (min (clr (Metric.ball 0 1) (γ r)) 1) ((Real.exp (-E) / (1 + W)) ^ (1 / (p - b₁))) := by
    have hy : 0 ≤ y₁ * E + y₀ := by positivity
    refine le_min (le_min (le_trans (Real.exp_le_exp.2 (by linarith)) hr1) (Real.exp_le_one_iff.2 (by linarith))) (le_trans (Real.exp_le_exp.2 (by linarith)) h2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 hc₁.le)
  rw [← he₁c, ← Real.exp_add, Real.exp_le_exp, hz]
  nlinarith [mul_nonneg he₁ hE, mul_nonneg he₀ hE, mul_nonneg hz₀ hE, mul_nonneg hy₀ hE]

/-- the lower bound of `Z` -/
theorem le_Zt (hw : IsBdyWeight (Metric.ball 0 1) w p Pl) (hb : 0 < b₁) (hP : b₁ + 1 < Pw) (hlow : LowB M (Metric.ball 0 1) (Real.exp (-E)) b₁) : ENNReal.ofReal (Real.exp (-(E + Pw * Real.log 2))) ≤ Zt M w Pw := by
  refine le_iInf₂ fun x y => le_iInf fun h => ?_
  obtain ⟨hx, hy, h⟩ := h
  have hΔ : 0 < y 0 - x 0 := sub_pos.2 h
  have h1 : 0 < (y 0 - x 0) ^ Pw := Real.rpow_pos_of_pos hΔ _
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 h1).ne') (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((low_coord hb hlow hx hy h).trans (le_wdist hw.one_le x y))
  have h2 : ((y 0 - x 0) / 2) ^ Pw ≤ ((y 0 - x 0) / 2) ^ b₁ := Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith [coord_le_two hx hy]) (by linarith)
  calc Real.exp (-(E + Pw * Real.log 2)) * (y 0 - x 0) ^ Pw = Real.exp (-E) * ((y 0 - x 0) / 2) ^ Pw := by rw [half_rpow hΔ, neg_add, Real.exp_add]; ring
    _ ≤ _ := by gcongr

/-- an optimizing path is a near optimizer -/
theorem IsOpt.near (h : IsOpt M w Pw γ u v) (hZ : Zt M w Pw ≤ ENNReal.ofReal (Real.exp E)) : Near M w Pw E γ u v where
  toIsPath := h.toIsPath
  mapsTo := h.mapsTo
  lt := h.lt
  le := by
    rw [h.attained, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul' (hZ.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [Real.log_pos one_lt_two])))) le_rfl

/-- an optimizing path stays between the levels of its ends -/
theorem opt_between (hM : Reg M) (hw : IsBdyWeight (Metric.ball 0 1) w p Pl) (hP : 0 < Pw) (h0 : Zt M w Pw ≠ 0) (h1 : Zt M w Pw ≠ ∞) (h : IsOpt M w Pw γ u v) {s : ℝ} (hs : s ∈ Icc u v) : γ u 0 ≤ γ s 0 ∧ γ s 0 ≤ γ v 0 := by
  have hl := h.mapsTo (left_mem_Icc.2 h.curve.1)
  have hr := h.mapsTo (right_mem_Icc.2 h.curve.1)
  have key : ∀ a b : ℝ, u ≤ a → a ≤ b → b ≤ v → γ a 0 < γ b 0 → γ b 0 - γ a 0 ≤ γ v 0 - γ u 0 := fun a b ha hab hb hlt => by
    have hsub : MapsTo γ (Icc a b) (Metric.ball 0 1) := h.mapsTo.mono_left (Icc_subset_Icc ha hb)
    have h2 : Zt M w Pw * ENNReal.ofReal ((γ b 0 - γ a 0) ^ Pw) ≤ Zt M w Pw * ENNReal.ofReal ((γ v 0 - γ u 0) ^ Pw) :=
      ((Zt_mul_le M w Pw (hsub (left_mem_Icc.2 hab)) (hsub (right_mem_Icc.2 hab)) hlt).trans (wdist_le (A7.isPath_sub h.toIsPath ha hab hb) hsub)).trans
        ((wlen_sub_le hM (bdy_cont hw) (bdy_pos hw) h.toIsPath h.mapsTo ha hab hb).trans_eq h.attained)
    rw [ENNReal.mul_le_mul_iff_right h0 h1, ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (sub_pos.2 h.lt).le _)] at h2
    exact (Real.rpow_le_rpow_iff (sub_pos.2 hlt).le (sub_pos.2 h.lt).le hP).1 h2
  constructor
  · by_contra hc
    have := key s v hs.1 hs.2 le_rfl (by linarith [h.lt]); linarith
  · by_contra hc
    have := key u s le_rfl hs.1 hs.2 (by linarith [h.lt]); linarith

theorem isClosed_coord (δ : ℝ) : IsClosed {q : Space d × Space d | δ ≤ q.2 0 - q.1 0} := isClosed_le continuous_const (by fun_prop)

/-- **`Z` is attained.** -/
theorem exists_opt (hM : Reg M) (hw : IsBdyWeight (Metric.ball 0 1) w p Pl) (hb : 0 < b₁) (hP : b₁ + 1 < Pw) (hp : Pw < p) (hE : 0 ≤ E) (hlow : LowB M (Metric.ball 0 1) (Real.exp (-E)) b₁) (hZ : Zt M w Pw ≤ ENNReal.ofReal (Real.exp E)) :
    ∃ γ u v, IsOpt M w Pw γ u v := by
  obtain ⟨A, hA, hcl⟩ := near_clear hw hb hP hp
  have hbd : Bornology.IsBounded (Metric.ball (0 : Space d) 1) := Metric.isBounded_ball
  set Z := Zt M w Pw with hZd
  have hZt : Z ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ
  set κ := Real.exp (-(A * (E + 1)))
  set δ := Real.exp (-(2 * E + (b₁ + 1) * Real.log 2))
  have hκ : 0 < κ := Real.exp_pos _
  set S : Set (Space d × Space d) := (core (Metric.ball 0 1) κ ×ˢ core (Metric.ball 0 1) κ) ∩ {q | δ ≤ q.2 0 - q.1 0}
  have hS : IsCompact S := ((isCompact_core hbd hκ).prod (isCompact_core hbd hκ)).inter_right (isClosed_coord δ)
  have hcore : core (Metric.ball (0 : Space d) 1) κ ⊆ Metric.ball 0 1 := fun x hx => by
    by_contra h
    have h1 : clr (Metric.ball (0 : Space d) 1) x = 0 := Metric.infDist_zero_of_mem h
    have h2 : κ ≤ clr (Metric.ball (0 : Space d) 1) x := hx
    linarith
  have hseq : ∀ n : ℕ, ∃ q ∈ S, wdist M w (Metric.ball 0 1) q.1 q.2 ≤ (Z + ((n : ℝ≥0∞) + 1)⁻¹) * ENNReal.ofReal ((q.2 0 - q.1 0) ^ Pw) := fun n => by
    have hn0 : ((n : ℝ≥0∞) + 1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (by finiteness)
    have h1 : Z < Z + ((n : ℝ≥0∞) + 1)⁻¹ := ENNReal.lt_add_right hZt hn0
    obtain ⟨x, h2⟩ := iInf_lt_iff.1 (hZd ▸ h1 : Zt M w Pw < Z + ((n : ℝ≥0∞) + 1)⁻¹)
    obtain ⟨y, h3⟩ := iInf_lt_iff.1 h2
    obtain ⟨⟨hx, hy, hxy⟩, h4⟩ := iInf_lt_iff.1 h3
    have hΔ : 0 < (y 0 - x 0) ^ Pw := Real.rpow_pos_of_pos (sub_pos.2 hxy) _
    rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hΔ).ne') (Or.inl ENNReal.ofReal_ne_top)] at h4
    obtain ⟨Q, a, b, hQ, hm, rfl, rfl, hlen⟩ := wdist_lt_iff.1 h4
    have hnear : Near M w Pw E Q a b := ⟨hQ, hm, hxy, hlen.le.trans (by
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine mul_le_mul' ((add_le_add hZ (ENNReal.inv_le_one.2 le_add_self)).trans ?_) le_rfl
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Real.exp_pos _).le zero_le_one, Real.exp_add, Real.exp_log two_pos]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.one_le_exp hE]))⟩
    exact ⟨(Q a, Q b), ⟨⟨hcl M E hM hE hlow Q a b hnear a (left_mem_Icc.2 hQ.curve.1), hcl M E hM hE hlow Q a b hnear b (right_mem_Icc.2 hQ.curve.1)⟩, near_width hw hb hP hE hlow hnear⟩, h4.le⟩
  choose q hqS hq using hseq
  obtain ⟨⟨x, y⟩, hxyS, φ, hφ, hlim⟩ := hS.tendsto_subseq hqS
  have hx := hcore hxyS.1.1
  have hy := hcore hxyS.1.2
  have hδ : 0 < y 0 - x 0 := (Real.exp_pos _).trans_le hxyS.2
  have hPw : 0 < Pw := by linarith
  have hlsc := lowerSemicontinuousOn_wdist Metric.isOpen_ball hbd hw hb.le (show b₁ < p by linarith) hM (Real.exp_pos _) hlow (x, y) ⟨hx, hy⟩
  have hlimU : Tendsto (q ∘ φ) atTop (𝓝[Metric.ball 0 1 ×ˢ Metric.ball 0 1] (x, y)) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => ⟨hcore (hqS _).1.1, hcore (hqS _).1.2⟩⟩
  have hR : Tendsto (fun n => (Z + (((φ n : ℕ) : ℝ≥0∞) + 1)⁻¹) * ENNReal.ofReal (((q (φ n)).2 0 - (q (φ n)).1 0) ^ Pw)) atTop (𝓝 (Z * ENNReal.ofReal ((y 0 - x 0) ^ Pw))) := by
    have e1 : Tendsto (fun n : ℕ => Z + ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 Z) := by
      have h1 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa using h1.const_add Z
    have hc : Continuous fun q : Space d × Space d => (q.2 0 - q.1 0) ^ Pw := Continuous.rpow_const (by fun_prop) fun _ => Or.inr hPw.le
    have e2 := ENNReal.tendsto_ofReal ((hc.tendsto (x, y)).comp hlim)
    exact ENNReal.Tendsto.mul (e1.comp hφ.tendsto_atTop) (Or.inr ENNReal.ofReal_ne_top) e2 (Or.inr hZt)
  have hle : wdist M w (Metric.ball 0 1) x y ≤ Z * ENNReal.ofReal ((y 0 - x 0) ^ Pw) :=
    le_of_forall_lt_imp_le_of_dense fun c hc => ge_of_tendsto hR ((hlimU.eventually (hlsc c hc)).mono fun n hn => (le_of_lt hn).trans (hq (φ n)))
  obtain ⟨P, hmin, h0, h1⟩ := exists_isMin Metric.isOpen_ball hbd hw hb.le (show b₁ < p by linarith) hM (Real.exp_pos _) hlow (hle.trans_lt (ENNReal.mul_lt_top hZt.lt_top ENNReal.ofReal_lt_top))
  refine ⟨P, 0, 1, hmin.toIsPath, hmin.mapsTo, by rw [h0, h1]; exact sub_pos.1 hδ, ?_⟩
  rw [hmin.eq, h0, h1]
  exact le_antisymm hle (Zt_mul_le M w Pw hx hy (sub_pos.1 hδ))

/-- **Lemma 4.5 for one realization**; `A` depends on `w`, `p`, `P`, `b₁` only -/
theorem calEv_of (hw : IsBdyWeight (Metric.ball (0 : Space d) 1) w p Pl) (hb : 0 < b₁) (hP : b₁ + 1 < Pw) (hp : Pw < p) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (M : ExtMetric (Space d)) (E : ℝ), Reg M → 0 ≤ E → LowB M (Metric.ball 0 1) (Real.exp (-E)) b₁ → Zt M w Pw ≤ ENNReal.ofReal (Real.exp E) → CalEv M w Pw (A * (E + 1)) := by
  obtain ⟨A, hA, hcl⟩ := near_clear hw hb hP hp
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hPw : 0 < Pw := by linarith
  have h1 : 0 ≤ (b₁ + 1) * Real.log 2 := by positivity
  have h2 : 0 ≤ Pw * Real.log 2 := by positivity
  refine ⟨A + 2 + (b₁ + 1) * Real.log 2 + Pw * Real.log 2, by linarith, fun M E hM hE hlow hZ => ?_⟩
  have g0 := mul_nonneg hA hE
  have g1 := mul_nonneg h1 hE
  have g2 := mul_nonneg h2 hE
  have hlo := le_Zt hw hb hP hlow
  have hZ0 : Zt M w Pw ≠ 0 := ((ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le hlo).ne'
  have hZt : Zt M w Pw ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ
  exact
    { lower := (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))).trans hlo
      upper := hZ.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith)))
      exists_opt := exists_opt hM hw hb hP hp hE hlow hZ
      width := fun γ u v h => (Real.exp_le_exp.2 (by nlinarith)).trans (near_width hw hb hP hE hlow (IsOpt.near h hZ))
      clear := fun γ u v h s hs => by
        have h3 := hcl M E hM hE hlow γ u v (IsOpt.near h hZ) s hs
        rw [clr_ball 0 one_pos (h.mapsTo hs), sub_zero] at h3
        exact (Real.exp_le_exp.2 (by nlinarith)).trans h3
      between := fun γ u v h s hs => opt_between hM hw hPw hZ0 hZt h hs }

/-- a larger exponent -/
theorem calEv_mono {E' : ℝ} (h : CalEv M w Pw E) (hE : E ≤ E') : CalEv M w Pw E' where
  lower := (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg hE))).trans h.lower
  upper := h.upper.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hE))
  exists_opt := h.exists_opt
  width γ u v hO := (Real.exp_le_exp.2 (neg_le_neg hE)).trans (h.width γ u v hO)
  clear γ u v hO s hs := (Real.exp_le_exp.2 (neg_le_neg hE)).trans (h.clear γ u v hO s hs)
  between := h.between

end ChargeContinuity.D7
