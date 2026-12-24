import ChargeContinuity.SkelRJoin6

/-!
# `StR8` from `StR1`, `StR2`, `StR2b`, `StR3`, `StR4`, `StR5`, `StR6`: the assembly

`stR8_of`; the plan and the constants are described in `SkelRJoin5.lean`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open HigherDimLQGMetric (IsCMBounded)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelR
open ChargeContinuity.Skel

/-- all constants are bounded by `W` -/
theorem exists_W (l : List ℝ) : ∃ W : ℝ, 1 ≤ W ∧ ∀ x ∈ l, x ≤ W := by
  induction l with
  | nil => exact ⟨1, le_rfl, by simp⟩
  | cons y l ih =>
    obtain ⟨W, h1, h2⟩ := ih
    refine ⟨max y W, h1.trans (le_max_right _ _), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact (h2 x hx).trans (le_max_right _ _)

theorem inv_le_of {W c : ℝ} (hW : 0 < W) (hc : 0 < c) (h : 1 / c ≤ W) : 1 / W ≤ c := by
  rw [div_le_iff₀ hW]; rw [div_le_iff₀ hc] at h; linarith

/-- the exponent `ζ` of (7.13) -/
theorem exists_zeta {D₃ θ' : ℝ} (hD₃ : 0 ≤ D₃) (hθ : 0 < θ') : ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 ∧ (1 - ζ) * D₃ ≤ θ' / 2 := by
  refine ⟨1 - min (1 / 2) (θ' / (2 * (D₃ + 1))), ?_, ?_, ?_⟩
  · linarith [min_le_left (1 / 2) (θ' / (2 * (D₃ + 1)))]
  · linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < θ' / (2 * (D₃ + 1)))]
  · rw [sub_sub_cancel]
    calc min (1 / 2) (θ' / (2 * (D₃ + 1))) * D₃ ≤ θ' / (2 * (D₃ + 1)) * (D₃ + 1) := by gcongr; exacts [min_le_right _ _, by linarith]
      _ = θ' / 2 := by field_simp

/-- **the size of `Y = Φ(x)`** and the separation: `Q` bounds the constants, `P = Ψ(x) ≥ n` -/
theorem num_Y {Q x Y₂ P Y₅ M B₁ v c τ₁ δ : ℝ} {n : ℕ} (hQ : 1 ≤ Q) (hv0 : 0 < v) (hx : x = 1 / v) (hY₂ : 1 ≤ Y₂) (hP : 0 < P) (hY₅ : 0 < Y₅) (hM : 1 ≤ M) (hB₁ : 0 ≤ B₁) (hc : 0 < c) (hτ : 0 < τ₁) (hδ : 0 < δ) (hn : (n : ℝ) ≤ P)
    (q1 : 1 / δ ≤ Q) (q4 : 1 / τ₁ ≤ Q) (q5 : 1 / c ≤ Q) (q6 : 4 * (M + 1) ≤ Q) (q7 : B₁ ≤ Q) {Y : ℝ} (hY : Y = Q + x + Y₂ + Y₅ + Q * (P * x) + Q * (x * Y₂ * Real.exp (Q * P))) :
    Q ≤ Y ∧ Y₅ ≤ Y ∧ 1 / Y ≤ 1 / Y₂ ∧ 1 / Y ≤ τ₁ ∧ 1 / Y ≤ δ ∧ 1 / Y * n ≤ c * v ∧ 1 / Y ≤ v * (1 / Y₂) * (2 : ℝ) ^ (-(B₁ * n)) / (4 * (M + 1)) := by
  have hQ0 : 0 < Q := by linarith
  have hY₂0 : 0 < Y₂ := by linarith
  have hx0 : 0 < x := by rw [hx]; positivity
  have p1 : 0 < Q * (P * x) := by positivity
  have p2 : 0 < Q * (x * Y₂ * Real.exp (Q * P)) := by positivity
  have hQY : Q ≤ Y := by linarith
  have hYQ := one_div_le_one_div_of_le hQ0 hQY
  refine ⟨hQY, by linarith, one_div_le_one_div_of_le hY₂0 (by linarith), hYQ.trans (inv_le_of hQ0 hτ q4), hYQ.trans (inv_le_of hQ0 hδ q1), ?_, ?_⟩
  · calc 1 / Y * n ≤ 1 / (Q * (P * x)) * P := mul_le_mul (one_div_le_one_div_of_le p1 (by linarith)) hn (Nat.cast_nonneg n) (by positivity)
      _ = 1 / Q * v * (P / P) := by rw [hx]; field_simp
      _ = 1 / Q * v := by rw [div_self hP.ne', mul_one]
      _ ≤ c * v := by gcongr; exact inv_le_of hQ0 hc q5
  · have hexp : (2 : ℝ) ^ (B₁ * n) ≤ Real.exp (Q * P) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.2 ?_
      have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      calc Real.log 2 * (B₁ * n) ≤ 1 * (Q * P) := by gcongr
        _ = _ := one_mul _
    have h7 : 4 * (M + 1) * (x * Y₂ * (2 : ℝ) ^ (B₁ * n)) ≤ Y := by
      calc 4 * (M + 1) * (x * Y₂ * (2 : ℝ) ^ (B₁ * n)) ≤ Q * (x * Y₂ * Real.exp (Q * P)) := by gcongr
        _ ≤ Y := by linarith
    refine (one_div_le_one_div_of_le (by positivity) h7).trans (le_of_eq ?_)
    rw [Real.rpow_neg (by norm_num), hx]; field_simp

variable {d : ℕ} [NeZero d]

open scoped Classical in
/-- **all counts are small** off probability `p/20` -/
theorem prob_total (hd : 2 ≤ d) {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) {D : ℝ → Distr d → LSCMetric (Space d)} {w₀ : Space d → ℝ} {φ : PinDensity (Space d)} {χ : ℝ → ℝ}
    {a b M p C₀ d₁ D₂ θ' B₁ D₃ c₁ C C₁ c ζ v Y₂ Y A t s c' : ℝ} {F : Fix} {k n m₀ m nb : ℕ} (N : Nums M p C₀ F d₁ D₂ θ' B₁ c₁ C C₁ c ζ v Y₂ Y k n m₀) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hζ : (1 - ζ) * D₃ ≤ θ' / 2) (hA : 2 ≤ A) (hn10 : 10 ≤ n) (hY₂ : 1 ≤ Y₂)
    {𝓛 : Finset C(Space d, ℝ)} (hL : IsList a b (1 / Y₂) Y₂ 𝓛) (hcard : (𝓛.card : ℝ) ≤ Y₂) {X Yp : Fin m → Distr d → Space d} {sel : Fin m → Distr d → ℝ → Space d} {i : Fin nb → ℕ} {u : Fin nb → ℝ} {cen : Fin nb → Finset (Space d)} (hbin : ∀ j, IsBin A B₁ θ' D₃ C n (i j) (u j) (cen j))
    (hm : (m : ℝ) ≤ C₁ * (2 : ℝ) ^ (D₂ * n)) (hnb : (nb : ℝ) ≤ C * (1 + n) ^ 2)
    (hnull : ∀ j j' Z, NullMeasurableSet {g : Distr d | AZ (mkq t s c' B₁ M v Y₂ Y F (rad A (i j')) (u j') k n) D w₀ (fun g => clsR φ g (chg χ t) (1 / Y) Y Y) (X j) (Yp j) (sel j) Z g} (μ.map S.h))
    (hout : ∀ j j', ∀ᵐ ω ∂μ, ∀ 𝒵 : Finset (Finset (Space d × C(Space d, ℝ))), (∀ Z ∈ 𝒵, Z.card ≤ k ∧ (∀ p ∈ Z, p.1 ∈ cen j' ∧ ∀ x, p.2 x ≠ 0 → 1 / 20 < ‖x‖ ∧ ‖x‖ < 1) ∧
      AZ (mkq t s c' B₁ M v Y₂ Y F (rad A (i j')) (u j') k n) D w₀ (fun g => clsR φ g (chg χ t) (1 / Y) Y Y) (X j) (Yp j) (sel j) Z (addF (S.h ω) (-(fsum Z (rad A (i j')))))) → ((𝒵.biUnion fun Z => Z.image Prod.fst).card : ℝ) ≤ Ubd C₀ F.A₀ v Y₂ k) :
    Off μ (p / 20) fun ω => ∀ j j', cnt (cen j') 𝓛 (rad A (i j')) (u j') m₀ k (fun Z => AZ (mkq t s c' B₁ M v Y₂ Y F (rad A (i j')) (u j') k n) D w₀ (fun g => clsR φ g (chg χ t) (1 / Y) Y Y) (X j) (Yp j) (sel j) Z (S.h ω)) < Thr c₁ k n := by
  have h1 : ∀ j j', Off μ (Bet c₁ D₂ ζ C₀ F.A₀ C v Y₂ k n) fun ω => cnt (cen j') 𝓛 (rad A (i j')) (u j') m₀ k (fun Z => AZ (mkq t s c' B₁ M v Y₂ Y F (rad A (i j')) (u j') k n) D w₀ (fun g => clsR φ g (chg χ t) (1 / Y) Y Y) (X j) (Yp j) (sel j) Z (S.h ω)) < Thr c₁ k n := fun j j' => by
    obtain ⟨r0, r1, r2, r3⟩ := radii hA hn10 (hbin j').depth.1
    have hu0 : 0 < u j' := lt_of_lt_of_le (by positivity) (hbin j').unit_ge
    exact prob_bin hd S r0 r3 hL hY₂ N.U_ge hζ0 hζ1 hu0.le N.thr_pos (le_max_right C 1) (hbin j').unit_le ((hbin j').card_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) hcard hζ N.le_m₀ _ (hnull j j') (hout j j')
  exact (off_fin fun j => off_fin fun j' => h1 j j').le (N.total m nb (Nat.cast_nonneg _) hm hnb)

/-- **`StR8` (Proposition 7.1) from the other steps of Section 7.** -/
theorem stR8_of (hd : 2 ≤ d) (h1 : StR1 d) (h2 : StR2 d) (h2b : StR2b d) (h3 : StR3 d) (h4 : StR4 d) (h5 : StR5 d) (h6 : StR6 d) : StR8 d := by
  refine rnode_imp (rnode_and h1 (rnode_and h2 (rnode_and h2b (rnode_and h3 (rnode_and h4 (rnode_and h5 h6)))))) ?_
  clear h1 h2 h2b h3 h4 h5 h6
  rintro K χ D a b φ w₀ β θ R p₀ p₁ hW ⟨r1, r2, r2b, r3, r4, r5, r6⟩ M p C₀ hM hp hC₀
  obtain ⟨A, B₁, θ', D₃, c₁, C, c, F, n₂, Φ₂, hA, hB₁, hθ, hD₃, hc₁, hc₁1, hC, hc, hFU, hFA, hFa, hFg, hΦ₂, r2⟩ := r2 (M + 1) (p / 20) (by linarith) (by positivity)
  obtain ⟨d₁, δ, H, k₀, τ₁, hd₁, hδ, hτ₁, r1⟩ := r1 M (p / 20) hM (by positivity)
  obtain ⟨D₂, C₁, n₁, hD₂, hC₁, r1⟩ := r1 (B₁ + 1) (by linarith)
  obtain ⟨Φ₃, hΦ₃, r3⟩ := r3 F A θ' c₁ (p / 20) (by linarith) (by linarith) hFa hA hθ hc₁ (by positivity)
  obtain ⟨Φ₅, hΦ₅, r2b⟩ := r2b (M + 1) (p / 20) (by linarith) (by positivity)
  obtain ⟨ζ, hζ0, hζ1, hζ⟩ := exists_zeta hD₃ hθ
  obtain ⟨W, hW1, hWl⟩ := exists_W [C₁, max C 1, 1 / c₁, D₂ + 1, 1 / θ', F.A₀, 1 / F.g₀, 1 + C₀, 20 / p, M + 1, 1 / d₁, 1 / c, 1 / (1 - ζ), n₁, n₂]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hWl
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩ := hWl
  have hp20 : 1 / W ≤ p / 20 := inv_le_of (by linarith) (by positivity) (by rwa [one_div_div])
  obtain ⟨Ψ, hΨ, hnum⟩ := Num.exists_numbers hW1 hΦ₂ hΦ₃
  obtain ⟨Q, hQ1, hQl⟩ := exists_W [1 / δ, H, k₀, 1 / τ₁, 1 / c, 4 * (M + 1), B₁]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hQl
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hQl
  have iE : A1.InT fun x => Real.exp (Q * Ψ x) := (hΨ.const_mul hQ1).exp
  refine ⟨fun x => Q + x + Φ₂ x + Φ₅ (Φ₂ x) + Q * (Ψ x * x) + Q * (x * Φ₂ x * Real.exp (Q * Ψ x)),
    ((((((A1.InT.const hQ1).add A1.InT.id).add hΦ₂).add (hΦ₅.comp hΦ₂)).add ((hΨ.mul A1.InT.id).const_mul hQ1)).add (((A1.InT.id.mul hΦ₂).mul iE).const_mul hQ1)), fun x hx => ?_, ?_⟩
  · have a1 := hΦ₂.pos hx
    have a2 := hΦ₅.pos (hΦ₂.one_le x hx)
    have a3 := hΨ.pos hx
    have a4 : 0 ≤ Q * (Ψ x * x) := by positivity
    have a5 : 0 ≤ Q * (x * Φ₂ x * Real.exp (Q * Ψ x)) := by positivity
    change x ≤ Q + x + Φ₂ x + Φ₅ (Φ₂ x) + Q * (Ψ x * x) + Q * (x * Φ₂ x * Real.exp (Q * Ψ x))
    linarith
  intro v hv0 hv1 t ht s hs hts c' hc'1 hc'2 hG Ω _ μ S
  beta_reduce at hts hG ⊢
  have hvx : (1 : ℝ) ≤ 1 / v := one_le_one_div hv0 (by linarith)
  obtain ⟨k, n, hk, hnΨ, hn10, hWn, hΦ₃n, hk1, hk2, hn3, hn4, hn5, hn6⟩ := hnum (1 / v) hvx
  have hY₂1 : 1 ≤ Φ₂ (1 / v) := hΦ₂.one_le _ hvx
  obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := num_Y (n := n) hQ1 hv0 rfl hY₂1 (hΨ.pos hvx) (hΦ₅.pos hY₂1) hM hB₁ hc hτ₁ hδ hnΨ q1 q4 q5 q6 q7 rfl
  set Y : ℝ := Q + 1 / v + Φ₂ (1 / v) + Φ₅ (Φ₂ (1 / v)) + Q * (Ψ (1 / v) * (1 / v)) + Q * (1 / v * Φ₂ (1 / v) * Real.exp (Q * Ψ (1 / v))) with hY
  clear_value Y
  have hΦ₅p := hΦ₅.pos hY₂1
  set Y₂ : ℝ := Φ₂ (1 / v) with hY₂
  clear_value Y₂
  have hY0 : 0 < Y := by linarith
  have hY₂0 : 0 < Y₂ := by linarith
  have hYi : 1 / Y ≤ 1 := (div_le_one hY0).2 (by linarith)
  have N := nums_of (F := F) hW1 hM hC₀ hd₁ hθ hB₁ hc₁ hc₁1 hC₁ hc hζ0 hζ1 hFA hFg hv0 (by linarith) rfl hY₂1 w1 w2 w3 w4 w5 w6 w7 w8 hp20 w10 w11 w12 w13 hk hk1 hk2 hn3 hn4 hn5 hn6 y7
  obtain ⟨m, X, Yp, hm, hmeas, hcol, hinv, e1⟩ := r1 n (by exact_mod_cast w14.trans hWn) t ht s hs (hts.trans y4) S
  obtain ⟨nb, i, u, cen, hnb, hbin, r2⟩ := r2 n (by exact_mod_cast w15.trans hWn)
  obtain ⟨𝓛, h𝓛c, hL, r2⟩ := r2 v hv0 hv1 t ht s hs (by rw [← hY₂]; exact hts.trans y3) ((mul_le_mul_of_nonneg_right hts (Nat.cast_nonneg n)).trans y6)
  rw [← hY₂] at h𝓛c hL
  have e2 := r2 S
  have e3 := r3 k n hk hΦ₃n t ht S
  have e2b := r2b Y₂ hY₂1 t ht S
  have e4 := r4 t ht s hs S
  choose sel hsel hnull using fun j => r5 t ht s hs (X j) (Yp j) (hmeas j).1 (hmeas j).2 (hcol j) S
  have hhm : Measurable S.h := (ST.isSpherePinnedField_iff.1 (A2.isSpherePinnedField_h hd S)).1.measurable
  have hlam0 : 0 < 1 / Y₂ := by positivity
  have hu0 : ∀ j', 0 < u j' := fun j' => lt_of_lt_of_le (by positivity) (hbin j').unit_ge
  have e7 := prob_total hd S (D := D) (w₀ := w₀) (φ := φ) (χ := χ) (t := t) (s := s) (c' := c') N hζ0 hζ1 hζ hA hn10 hY₂1 hL h𝓛c (X := X) (Yp := Yp) (sel := sel) hbin hm hnb (fun j j' Z => hnull j _ rfl rfl (1 / Y) Y Y Z) fun j j' => by
    obtain ⟨z0, z1, z2, z3⟩ := radii hA hn10 (hbin j').depth.1
    exact r6 (mkq t s c' B₁ M v Y₂ Y F (rad A (i j')) (u j') k n) C₀ ht hs hv0 hv1 hlam0 z0 (z1.trans z2) (hu0 j') hk (by change 0 ≤ M + 1; linarith) hFg.le (by change 0 ≤ 2 * F.A₀ / (1 / Y₂); positivity) hc'1 hc'2 N.gam_nonneg
      (N.gam_u _ (hbin j').unit_ge) (by change 0 ≤ 1 / Y; positivity) (N.eps_u _ (hbin j').unit_ge) (N.c₆ _ (hbin j').unit_le) _ (X j) (Yp j) (sel j) (cen j') (hinv j) (hbin j').shell (hbin j').apart S
  have e5 : ∀ᵐ ω ∂μ, ∀ j, _ := ae_all_iff.2 fun j => ae_of_ae_map hhm.aemeasurable (hsel j)
  have e8 : ∀ᵐ ω ∂μ, ∀ j j', _ := ae_all_iff.2 fun j => ae_all_iff.2 fun j' => ae_selOk hd S (radii hA hn10 (hbin j').depth.1).1 (radii hA hn10 (hbin j').depth.1).2.2.2 (hinv j) (hsel j) (cen j') hL
  have hq : 0 ≤ p / 20 := by positivity
  have hq' : 0 ≤ C * Real.exp (-(c * n)) := by positivity
  refine (((((((hG S).and e1 (by positivity) hq).and e2 (by positivity) (by positivity)).and e3 (by positivity) hq).and e2b (by positivity) hq).and e7 (by positivity) hq).of_ae ?_).le (by linarith [N.tail])
  filter_upwards [e4, e5, e8] with ω a4 a5 a8 ⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g2b⟩, g7⟩
  have hY5 : 1 / Y ≤ 1 / Φ₅ Y₂ := one_div_le_one_div_of_le hΦ₅p y2
  exact det_final N hFU hFA hFa hFg hc₁ hA hn10 hk hv0 hv1 hY₂1 hY0 hYi ht hc'1 hc'2 y5 (q2.trans y1) (q3.trans y1) hL hcol hbin a4 a5 a8 g0 g1 (by rw [hY₂]; exact g2) g3
    (fun f hf Q u₁ u₂ h1 h2 h3 τ hτ h4 h5 => clsR_mono hY5 y2 y2 (g2b f hf Q u₁ u₂ h1 h2 h3 τ hτ h4 h5)) g7

end ChargeContinuity.SkelR
