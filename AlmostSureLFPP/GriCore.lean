import AlmostSureLFPP.GriLen

/-!
# Step B10, second part: comparison of all curves from the comparison of geodesics (one realization, one cutoff)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Gri
open Skel
variable {d : ℕ} {ψ : ℝ} {F G : ExtMetric (Space d)}

theorem norm_near {x y : Space d} {δ : ℝ} (hδ : 0 ≤ δ) (h : x ∈ cbox y δ) : ‖WithLp.ofLp x‖ ≤ ‖WithLp.ofLp y‖ + δ ∧ ‖WithLp.ofLp y‖ ≤ ‖WithLp.ofLp x‖ + δ := by
  have h1 : ‖WithLp.ofLp x - WithLp.ofLp y‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ).2 fun i => h i
  have h2 := norm_sub_norm_le (WithLp.ofLp x) (WithLp.ofLp y)
  have h3 := norm_sub_norm_le (WithLp.ofLp y) (WithLp.ofLp x)
  rw [norm_sub_rev] at h3
  constructor <;> linarith

theorem exp_mul_ofReal (x y : ℝ) (t : ℝ≥0∞) : ENNReal.ofReal (Real.exp x) * (ENNReal.ofReal (Real.exp y) * t) = ENNReal.ofReal (Real.exp (x + y)) * t := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

/-- **From geodesics to all curves.** `gF, gG` are close to `f - c` where `f` is `≥ -s` on `Q_{m+1}`, `≤ s` on `Q_{m-2}` and `≥ λ` on the layer. -/
theorem lcon_core (hψ : 0 < ψ) (hF : IsLocallyRegular F) (hG : IsLocallyRegular G) {m R M ρ c s lam c₀ u δ M' : ℝ} {gF gG : C(Space d, ℝ)} (hm : 2 ≤ m) (hR0 : 0 ≤ R) (hRm : R ≤ m - 2) (hmR : m ≤ R + 3)
    (h2 : ∀ x ∈ cbox (0 : Space d) (m - 2), gF x ≤ s - c) (h3 : ∀ x : Space d, m - 1 ≤ ‖WithLp.ofLp x‖ → ‖WithLp.ofLp x‖ ≤ m → lam - c ≤ gF x) (h4 : ∀ x ∈ cbox (0 : Space d) (m + 1), -(s + c) ≤ gG x)
    (hc₀ : 0 < c₀) (hcr : Cr F m c₀) (hlam : Real.exp (ψ * s) * M < Real.exp (ψ * lam) * c₀) (hM' : Real.exp (ψ * (s - c)) * M ≤ M')
    (hgeo : GeoPart (Wt ψ F gF) (Wt ψ G gG) m M' (1 + u) δ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ ρ) (hδ1 : δ ≤ 1) (hu : 0 ≤ u) (hfac : (1 + u) * Real.exp (ψ * (2 * s)) ≤ 1 + ρ) :
    LCon F G R M ρ := by
  intro P a b hP hM
  have hF' : IsLocallyRegular (Wt ψ F gF) := Wt_reg hF gF
  -- the length of `P` for the weighted metric
  obtain ⟨-, k1⟩ := Wt_len hψ hF gF hP fun x hx => h2 x (cbox_mono _ hRm hx)
  have k0 : FinCurve (Wt ψ F gF) (cbox 0 (m + 1)) P a b := by
    have h := (Wt_len hψ hF gF hP fun x hx => h2 x (cbox_mono _ hRm hx)).1
    exact ⟨h.1, h.2, fun t ht => cbox_mono _ (by linarith) (h.3 ht)⟩
  have k2 : (Wt ψ F gF).len P a b ≤ ENNReal.ofReal (Real.exp (ψ * (s - c)) * M) := by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; exact k1.trans (mul_le_mul_right hM _)
  -- the minimizer
  obtain ⟨Q, a', b', hQ, e1, e2, k3⟩ := exists_isGeod hF' (isCompact_cbox 0 (m + 1)) k0
  have hc := isCurve_continuousOn hF' hQ.curve
  have hn : ContinuousOn (fun t => ‖WithLp.ofLp (Q t)‖) (Icc a' b') := ((PiLp.continuous_ofLp 2 _).comp_continuousOn hc).norm
  have hstart : ‖WithLp.ofLp (Q a')‖ ≤ m - 2 := by
    rw [e1]; exact ((mem_cbox_zero_iff hR0).1 (hP.3 (left_mem_Icc.2 hP.1.1))).trans hRm
  have hin : MapsTo Q (Icc a' b') (cbox 0 m) := by
    intro t ht
    rw [mem_cbox_zero_iff (by linarith)]
    by_contra hcon
    push Not at hcon
    obtain ⟨s', t', g1, g2, g3, g4, g5, g6⟩ := exists_shell_piece (a := m - 1) (b := m) ht.1 (hn.mono (Icc_subset_Icc_right ht.2)) (by linarith) (by linarith) hcon.le
    have g7 : FinCurve (Wt ψ F gF) {x | m - 1 ≤ ‖WithLp.ofLp x‖ ∧ ‖WithLp.ofLp x‖ ≤ m} Q s' t' := by
      have := FinCurve_sub hQ.1 g1 g2 (g3.trans ht.2)
      exact ⟨this.1, this.2, fun v hv => g6 v hv⟩
    obtain ⟨g8, g9⟩ := Wt_len' hψ hF gF g7 (η := -(lam - c)) fun x hx => by rw [neg_neg]; exact h3 x hx.1 hx.2
    have g10 := (hcr Q s' t' g8 g4 g5).trans g9
    have g11 : (Wt ψ F gF).len Q s' t' ≤ ENNReal.ofReal (Real.exp (ψ * (s - c)) * M) := (Bind.len_mono _ Q g1 (g3.trans ht.2)).trans (k3.trans k2)
    have g12 := g10.trans (mul_le_mul_right g11 _)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add] at g12
    have g13 : Real.exp (ψ * -(lam - c) + ψ * (s - c)) * M < c₀ := by
      have e : ψ * -(lam - c) + ψ * (s - c) = -(ψ * lam) + ψ * s := by ring
      rw [e, Real.exp_add, mul_assoc]
      calc Real.exp (-(ψ * lam)) * (Real.exp (ψ * s) * M) < Real.exp (-(ψ * lam)) * (Real.exp (ψ * lam) * c₀) := mul_lt_mul_of_pos_left hlam (Real.exp_pos _)
        _ = c₀ := by rw [← mul_assoc, ← Real.exp_add]; simp
    exact absurd ((ENNReal.ofReal_lt_ofReal_iff hc₀).2 g13) (not_lt.2 g12)
  -- its partner
  obtain ⟨X, p, q, j1, j2, j3, j4, j5⟩ := hgeo Q a' b' hQ hin (k3.trans (k2.trans (ENNReal.ofReal_le_ofReal hM')))
  have j6 : MapsTo X (Icc p q) (cbox 0 (min (m + 1) (R + 4))) := fun t ht => by
    obtain ⟨y, ⟨t', ht', rfl⟩, hy⟩ := j4 (mem_image_of_mem X ht)
    refine (mem_cbox_zero_iff (le_min (by linarith) (by linarith))).2 (((norm_near hδ0 hy).1.trans (add_le_add ((mem_cbox_zero_iff (by linarith)).1 (hin ht')) hδ1)).trans (le_min le_rfl (by linarith)))
  have j7 : ENNReal.ofReal (1 + u) * (Wt ψ F gF).len Q a' b' ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ.finite
  obtain ⟨j8, j9⟩ := Wt_len' hψ hG gG ⟨j1, ne_top_of_le_ne_top j7 j5, j6⟩ (η := s + c) fun x hx => h4 x (cbox_mono _ (min_le_left _ _) hx)
  refine ⟨X, p, q, ⟨j8.1, j8.2, fun t ht => cbox_mono _ (min_le_right _ _) (j6 ht)⟩, ?_, ?_, ?_⟩
  · rw [← e1]; exact cbox_mono _ hδ j2
  · rw [← e2]; exact cbox_mono _ hδ j3
  · refine le_add_right (j9.trans ?_)
    calc ENNReal.ofReal (Real.exp (ψ * (s + c))) * (Wt ψ G gG).len X p q
        ≤ ENNReal.ofReal (Real.exp (ψ * (s + c))) * (ENNReal.ofReal (1 + u) * (ENNReal.ofReal (Real.exp (ψ * (s - c))) * F.len P a b)) := by
          gcongr; exact j5.trans (mul_le_mul_right (k3.trans k1) _)
      _ = ENNReal.ofReal ((1 + u) * Real.exp (ψ * (2 * s))) * F.len P a b := by
          rw [mul_left_comm, exp_mul_ofReal, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]; congr 4; ring
      _ ≤ _ := by gcongr

/-- **The crossing cost passes from `G` to `F`** through `GeoPart` in one direction with factor `2`. -/
theorem cross_of_geo (hψ : 0 < ψ) (hF : IsLocallyRegular F) (hG : IsLocallyRegular G) {m K c c₀ δ M' : ℝ} {gF gG : C(Space d, ℝ)} (hm : 2 ≤ m)
    (h1 : ∀ x ∈ cbox (0 : Space d) (m + 1), gF x ≤ K) (h2 : ∀ x ∈ cbox (0 : Space d) (m + 1), -K ≤ gG x)
    (hc : ∀ x y : Space d, ‖WithLp.ofLp x‖ ≤ m - 3 / 4 → m - 1 / 4 ≤ ‖WithLp.ofLp y‖ → ENNReal.ofReal c ≤ G (x, y)) (hc0 : 0 < c)
    (hgeo : GeoPart (Wt ψ F gF) (Wt ψ G gG) m M' (1 + 1) δ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) (hM' : Real.exp (ψ * K) * c₀ ≤ M') (h : 2 * Real.exp (ψ * (2 * K)) * c₀ < c) : Cr F m c₀ := by
  intro P a b hP ha hb
  by_contra hcon
  push Not at hcon
  have hF' : IsLocallyRegular (Wt ψ F gF) := Wt_reg hF gF
  have k0 : FinCurve F (cbox 0 (m + 1)) P a b := ⟨hP.1, hP.2, fun t ht => (mem_cbox_zero_iff (by linarith)).2 ((hP.3 ht).2.trans (by linarith))⟩
  obtain ⟨k1, k2⟩ := Wt_len hψ hF gF k0 h1
  have k2' : (Wt ψ F gF).len P a b ≤ ENNReal.ofReal (Real.exp (ψ * K) * c₀) := by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; exact k2.trans (mul_le_mul_right hcon.le _)
  obtain ⟨Q, a', b', hQ, e1, e2, k3⟩ := exists_isGeod hF' (isCompact_cbox 0 (m + 1)) k1
  have hcQ := isCurve_continuousOn hF' hQ.curve
  have hn : ContinuousOn (fun t => ‖WithLp.ofLp (Q t)‖) (Icc a' b') := ((PiLp.continuous_ofLp 2 _).comp_continuousOn hcQ).norm
  obtain ⟨s', t', g1, g2, g3, g4, g5, g6⟩ := exists_shell_piece (a := m - 1) (b := m) hQ.curve.1 hn (by linarith) (by simp only [e1, ha, le_refl]) (by simp only [e2, hb, le_refl])
  have g7 := IsGeod_sub hQ g1 g2 g3
  have g8 := ((Bind.len_mono (Wt ψ F gF) Q g1 g3).trans k3).trans k2'
  obtain ⟨X, p, q, j1, j2, j3, j4, j5⟩ := hgeo Q s' t' g7 (fun t ht => (mem_cbox_zero_iff (by linarith)).2 (g6 t ht).2) (g8.trans (ENNReal.ofReal_le_ofReal hM'))
  have j6 : MapsTo X (Icc p q) (cbox 0 (m + 1)) := fun t ht => by
    obtain ⟨y, ⟨t', ht', rfl⟩, hy⟩ := j4 (mem_image_of_mem X ht)
    exact (mem_cbox_zero_iff (by linarith)).2 ((norm_near hδ0 hy).1.trans (by linarith [(g6 t' ht').2]))
  have j7 : ENNReal.ofReal (1 + 1) * (Wt ψ F gF).len Q s' t' ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top g7.finite
  obtain ⟨j8, j9⟩ := Wt_len' hψ hG gG ⟨j1, ne_top_of_le_ne_top j7 j5, j6⟩ (η := K) h2
  have j10 : ENNReal.ofReal c ≤ G.len X p q := (hc _ _ (by linarith [(norm_near hδ0 j2).1]) (by linarith [(norm_near hδ0 j3).2])).trans (G.le_len X j1.1)
  have j11 : G.len X p q ≤ ENNReal.ofReal (2 * Real.exp (ψ * (2 * K)) * c₀) := by
    refine (j9.trans (mul_le_mul_right (j5.trans (mul_le_mul_right g8 _)) _)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [show ψ * (2 * K) = ψ * K + ψ * K by ring, Real.exp_add]; ring
  exact absurd ((ENNReal.ofReal_lt_ofReal_iff hc0).2 h) (not_lt.2 (j10.trans j11))

/-- a locally regular metric separates `Q_{m-3/4}` from the outside of `Q_{m-1/4}` -/
theorem exists_sep (hF : IsLocallyRegular F) (m : ℝ) (hm : 2 ≤ m) : ∃ c : ℝ, 0 < c ∧ ∀ x y : Space d, ‖WithLp.ofLp x‖ ≤ m - 3 / 4 → m - 1 / 4 ≤ ‖WithLp.ofLp y‖ → ENNReal.ofReal c ≤ F (x, y) := by
  have h := hF.escape_pos _ (isCompact_cbox (0 : Space d) (m - 3 / 4)) (1 / 2) (by norm_num)
  obtain ⟨t, h1, h2⟩ := exists_between h
  refine ⟨t.toReal, ENNReal.toReal_pos h1.ne' (ne_top_of_lt h2), fun x y hx hy => ?_⟩
  rw [ENNReal.ofReal_toReal (ne_top_of_lt h2)]
  refine h2.le.trans ((iInf₂_le x ((mem_cbox_zero_iff (by linarith)).2 hx)).trans (iInf₂_le y fun hy' => ?_))
  have h3 : ‖WithLp.ofLp y - WithLp.ofLp x‖ < 1 / 2 := (pi_norm_lt_iff (by norm_num)).2 fun i => hy' i
  have h4 := norm_sub_norm_le (WithLp.ofLp y) (WithLp.ofLp x)
  linarith

theorem Cr_of_sep {m c : ℝ} (h : ∀ x y : Space d, ‖WithLp.ofLp x‖ ≤ m - 3 / 4 → m - 1 / 4 ≤ ‖WithLp.ofLp y‖ → ENNReal.ofReal c ≤ F (x, y)) : Cr F m c := fun P a b hP ha hb =>
  (h _ _ (by linarith) (by linarith)).trans (F.le_len P hP.1.1)

end AlmostSureLFPP.Gri
