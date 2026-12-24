import ChargeContinuity.A1
import ChargeContinuity.Q3
import ChargeContinuity.Q6Mult
import ChargeContinuity.Q6Weight

/-!
# Cutoffs and the multiplier, for the layout of `StQ3`

* (a) `exists_cutoff` (`Q6Cut.lean`), and `exists_flat` (`Q6Weight.lean`): the smooth weight `W̃`.
* (b) `exists_multiplier`: for the layout of `StQ3` with sets and numbers as in `StQ4`, `Q5b` (`Prices`) there is `m` with `IsMult` (`Q6Mult.lean`: the specifications (i), (ii), (iii) of p. 31), and `‖∂^j log m‖ ≤ Ψ(1/v)`, `j ≤ n`, `Ψ ∈ 𝒯`.
* `IsMult.shift`: the ideal shift `f = t⁻¹ log m` for `StQ7`, `StQ8`, `StQ9`.
* `prices_example`: the hypotheses can be satisfied in EVERY configuration of `StQ3`.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Function
open scoped ContDiff Nat RealInnerProductSpace

namespace ChargeContinuity.Q6
open ChargeContinuity.Q3

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e₁ e₂ : V} {a₁ ρ s₀ : ℝ} {x y gm gp o pm pp : V} {r' h₀ aS : ℝ} {O₁ Om Op O₀ : Set V} {Γ Lead : Set V} {W : V → ℝ} {w₀ ι lam lam' B X : ℝ}

theorem isCompact_lead (e₁ g p : V) : IsCompact (lead e₁ g p) := by
  have h : ∀ u v : V, IsCompact (segment ℝ u v) := fun u v => by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  exact (h _ _).union (h _ _)

/-- **The sets and numbers of `StQ4`, `Q5b`**, as far as the multiplier needs them. `X` is the common bound (`Φ(1/v)` with `Φ ∈ 𝒯`).
`Γ` = the traces of `γ₋`, `γ₊`; `Lead` = the traces of the interior paths, stopped at `g^in`. -/
structure Prices (e₁ : V) (ρ s₀ : ℝ) (gm gp pm pp : V) (h₀ aS : ℝ) (Γ Lead : Set V) (W : V → ℝ) (w₀ ι lam lam' B X : ℝ) (n : ℕ) : Prop where
  Γ_sub : Γ ⊆ closedBall gm (ρ / 8) ∪ closedBall gp (ρ / 8)
  lead_sub : Lead ⊆ cthickening (width h₀ aS ρ / 2) (lead e₁ gm pm ∪ lead (-e₁) gp pp)
  lead_deep : ∀ z ∈ Lead, ‖z‖ - s₀ ≤ -(6 * w₀)
  w₀_pos : 0 < w₀
  w₀_le : w₀ ≤ ρ
  ι_pos : 0 < ι
  lam'_pos : 0 < lam'
  lam'_le : lam' ≤ lam
  one_le_W : ∀ z, 1 ≤ W z
  lam_W : ∀ z, lam * W z ≤ 1 / 2
  one_le_B : 1 ≤ B
  B_le : B ≤ X
  inv_lam' : 1 / lam' ≤ X
  inv_w₀ : 1 / w₀ ≤ X
  inv_ι : 1 / ι ≤ X
  inv_h₀ : 1 / h₀ ≤ X
  inv_aS : 1 / aS ≤ X
  inv_ρ : 1 / ρ ≤ X
  W_bd : Bd n X W

omit [InnerProductSpace ℝ V] in
/-- points of the closed `δ`-neighbourhood of `E` have distance `≥ δ` from the complement of `O`, if the `2δ`-neighbourhood is in `O` -/
theorem le_dist_of_cthickening {E O : Set V} {w : ℝ} (hw : 0 ≤ w) (h : cthickening w E ⊆ O) {z z' : V} (hz : z ∈ cthickening (w / 2) E) (hz' : z' ∉ O) : w / 2 ≤ dist z z' := by
  by_contra h1
  have h2 : z' ∈ cthickening (w / 2) (cthickening (w / 2) E) := mem_cthickening_of_dist_le z' z _ _ hz (by rw [dist_comm]; linarith)
  have h3 := cthickening_cthickening_subset (by linarith : 0 ≤ w / 2) (by linarith : 0 ≤ w / 2) E h2
  rw [add_halves] at h3
  exact hz' (h h3)

omit [InnerProductSpace ℝ V] in
theorem lead_dist {E S : Set V} (hE : IsCompact E) {w h : ℝ} (hw : 0 ≤ w) (hwh : w ≤ h) (hES : ∀ z ∈ E, ∀ z' ∈ S, h ≤ dist z z') {z z' : V} (hz : z ∈ cthickening (w / 2) E) (hz' : z' ∈ S) : w / 2 ≤ dist z z' := by
  rw [hE.cthickening_eq_biUnion_closedBall (by linarith)] at hz
  obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.1 hz
  have h1 := hES u hu z' hz'
  have h2 : dist z u ≤ w / 2 := hzu
  linarith [dist_triangle_left u z' z]

/-- the hypotheses of the abstract form -/
theorem Prices.data {n : ℕ} (H : Config e₁ e₂ a₁ ρ s₀ x y gm gp o pm pp r' h₀ aS) (L : Layout e₁ ρ s₀ gm gp o pm pp r' h₀ aS O₁ Om Op O₀)
    (Q : Prices e₁ ρ s₀ gm gp pm pp h₀ aS Γ Lead W w₀ ι lam lam' B X n) :
    Data O₁ Γ Lead (closedBall o (r' - aS / 3)) (slab e₁ o pm pp r' h₀) W s₀ w₀ ι (width h₀ aS ρ / 2) lam lam' B := by
  have hw := width_pos H.h₀_pos H.aS_pos H.ρ_pos
  have hwρ := width_le_ρ (h₀ := h₀) (aS := aS) (ρ := ρ)
  have hwh := width_le_h₀ (h₀ := h₀) (aS := aS) (ρ := ρ)
  have hρ := H.ρ_le
  have hρ0 := H.ρ_pos
  have hs := H.le_s₀
  have ent : ∀ g : V, ball g (ρ / 4) ⊆ O₁ → ∀ z ∈ closedBall g (ρ / 8), ∀ z' ∉ O₁, width h₀ aS ρ / 2 ≤ dist z z' := fun g hg z hz z' hz' => by
    by_contra h
    refine hz' (hg (mem_ball.2 ?_))
    have h1 : dist z g ≤ ρ / 8 := hz
    linarith [dist_triangle_left z' g z]
  have hsplit : ∀ z ∈ Lead, z ∈ cthickening (width h₀ aS ρ / 2) (lead e₁ gm pm) ∨ z ∈ cthickening (width h₀ aS ρ / 2) (lead (-e₁) gp pp) := fun z hz => by
    have := Q.lead_sub hz
    rwa [cthickening_union] at this
  refine ⟨by linarith, Q.w₀_pos, Q.ι_pos, by linarith, Q.lam'_pos, Q.lam'_le, Q.one_le_B, Q.one_le_W, Q.lam_W, fun z hz => ?_, fun z hz => ?_, fun z hz z' hz' => ?_, Q.lead_deep, fun z hz z' hz' => ?_, fun z hz => ?_, fun z hz z' hz' => ?_⟩
  · exact (L.hole z (L.gap (self_subset_cthickening _ hz))).le
  · exact (Q.Γ_sub hz).elim (ent gm (fun u hu => (L.entrance_m hu).1) z) (ent gp (fun u hu => (L.entrance_p hu).1) z)
  · exact (hsplit z hz).elim (fun h => le_dist_of_cthickening hw.le (fun u hu => (L.tube_m hu).1) h hz') (fun h => le_dist_of_cthickening hw.le (fun u hu => (L.tube_p hu).1) h hz')
  · exact le_dist_of_cthickening hw.le (fun u hu => (L.center hu).1) (self_subset_cthickening _ hz) hz'
  · have := (L.depth_center z (closedBall_subset_closedBall (by linarith [H.aS_pos]) hz)).2
    linarith [Q.w₀_le]
  · exact (hsplit z hz).elim (fun h => lead_dist (isCompact_lead _ _ _) hw.le (by linarith) L.slab_m h hz') (fun h => lead_dist (isCompact_lead _ _ _) hw.le (by linarith) L.slab_p h hz')

/-- **`StQ6` (b), with an explicit power.** `C`, `N` depend on the space and on `n` only. -/
theorem exists_multiplier_pow [FiniteDimensional ℝ V] (n : ℕ) : ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧
    ∀ {e₁ e₂ : V} {a₁ ρ s₀ : ℝ} {x y gm gp o pm pp : V} {r' h₀ aS : ℝ} {O₁ Om Op O₀ : Set V} {Γ Lead : Set V} {W : V → ℝ} {w₀ ι lam lam' B X : ℝ},
      Config e₁ e₂ a₁ ρ s₀ x y gm gp o pm pp r' h₀ aS → Layout e₁ ρ s₀ gm gp o pm pp r' h₀ aS O₁ Om Op O₀ → Prices e₁ ρ s₀ gm gp pm pp h₀ aS Γ Lead W w₀ ι lam lam' B X n →
      ∃ m : V → ℝ, IsMult O₁ Γ Lead (closedBall o (r' - aS / 3)) (slab e₁ o pm pp r' h₀) W s₀ w₀ ι lam lam' B m ∧ Bd n (C * X ^ N) fun z => Real.log (m z) := by
  obtain ⟨C, N, hC1, hC⟩ := exists_mult (V := V) n
  refine ⟨C * 80 ^ N, N, one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ (by norm_num)), ?_⟩
  intro e₁ e₂ a₁ ρ s₀ x y gm gp o pm pp r' h₀ aS O₁ Om Op O₀ Γ Lead W w₀ ι lam lam' B X H L Q
  have hX : 1 ≤ X := Q.one_le_B.trans Q.B_le
  have inv_le : ∀ {t : ℝ}, 0 < t → 1 / t ≤ X → 1 / X ≤ t := fun ht h => by
    rw [div_le_iff₀ ht] at h; rw [div_le_iff₀ (by linarith)]; linarith
  have h1 : 1 / X / 40 ≤ width h₀ aS ρ := by
    unfold width
    exact div_le_div_of_nonneg_right (le_min (inv_le H.h₀_pos Q.inv_h₀) (le_min (inv_le H.aS_pos Q.inv_aS) (inv_le H.ρ_pos Q.inv_ρ))) (by norm_num)
  have hσ : 1 / (width h₀ aS ρ / 2) ≤ 80 * X := by
    have h2 : 0 < 1 / X := one_div_pos.2 (by linarith)
    calc _ ≤ 1 / (1 / X / 80) := one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = 80 * X := by field_simp
  obtain ⟨m, hm, hmb⟩ := hC _ _ _ _ _ _ _ _ _ _ _ _ _ (80 * X) (Q.data H L) (by linarith) (by linarith [Q.B_le]) (by linarith [Q.inv_lam']) (by linarith [Q.inv_w₀]) (by linarith [Q.inv_ι]) hσ (Q.W_bd.mono (by linarith))
  exact ⟨m, hm, hmb.mono (le_of_eq (by rw [mul_pow]; ring))⟩

/-- **`StQ6` (b).** All data are bounded by `Φ(1/v)`, `Φ ∈ 𝒯`; then the derivatives of `log m` up to order `n` (take `n = d + 2`) are bounded by `Ψ(1/v)`, and `Ψ ∈ 𝒯` depends on `Φ`, `n` and the space only. -/
theorem exists_multiplier [FiniteDimensional ℝ V] (n : ℕ) {Φ : ℝ → ℝ} (hΦ : A1.InT Φ) : ∃ Ψ : ℝ → ℝ, A1.InT Ψ ∧
    ∀ {v : ℝ} {e₁ e₂ : V} {a₁ ρ s₀ : ℝ} {x y gm gp o pm pp : V} {r' h₀ aS : ℝ} {O₁ Om Op O₀ : Set V} {Γ Lead : Set V} {W : V → ℝ} {w₀ ι lam lam' B : ℝ}, 0 < v → v ≤ 1 →
      Config e₁ e₂ a₁ ρ s₀ x y gm gp o pm pp r' h₀ aS → Layout e₁ ρ s₀ gm gp o pm pp r' h₀ aS O₁ Om Op O₀ → Prices e₁ ρ s₀ gm gp pm pp h₀ aS Γ Lead W w₀ ι lam lam' B (Φ (1 / v)) n →
      ∃ m : V → ℝ, IsMult O₁ Γ Lead (closedBall o (r' - aS / 3)) (slab e₁ o pm pp r' h₀) W s₀ w₀ ι lam lam' B m ∧ Bd n (Ψ (1 / v)) fun z => Real.log (m z) := by
  obtain ⟨C, N, hC1, hC⟩ := exists_multiplier_pow (V := V) n
  exact ⟨fun x => C * Φ x ^ N, (hΦ.pow N).const_mul hC1, fun _ _ H L Q => hC H L Q⟩

/-! ### What the users need -/

section Use
variable {Cen Slab : Set V} {m : V → ℝ}

theorem IsMult.pos (h : IsMult O₁ Γ Lead Cen Slab W s₀ w₀ ι lam lam' B m) (hl : 0 < lam') (z : V) : 0 < m z := hl.trans_le (h.ge z)

/-- `m = 1` off the fixed compact shell `{0.06 ≤ |z| ≤ 1 - 4ρ} ⊆ {1/20 < |z| < 1}` -/
theorem IsMult.eq_one (h : IsMult O₁ Γ Lead Cen Slab W s₀ w₀ ι lam lam' B m) (hs : s₀ ≤ 1 - 9 * ρ) (hw : w₀ ≤ ρ) {z : V} (hz : ¬ (3 / 50 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - 4 * ρ)) : m z = 1 := by
  rcases le_or_gt ‖z‖ (3 / 50) with h1 | h1
  · exact h.center z h1
  · refine h.exterior z ?_
    have : 1 - 4 * ρ < ‖z‖ := lt_of_not_ge fun h2 => hz ⟨h1.le, h2⟩
    linarith

/-- **The ideal shift** `f = t⁻¹ log m`: smooth, `e^{tf} = m`, support in the fixed compact shell, negative only in the inner part of `O₁`, bounds of the derivatives. -/
theorem IsMult.shift {n : ℕ} {M t : ℝ} (h : IsMult O₁ Γ Lead Cen Slab W s₀ w₀ ι lam lam' B m) (hb : Bd n M fun z => Real.log (m z)) (hl : 0 < lam') (hs : s₀ ≤ 1 - 9 * ρ) (hw : w₀ ≤ ρ) (ht : 0 < t) :
    Bd n (M / t) (fun z => t⁻¹ * Real.log (m z)) ∧ (∀ z, Real.exp (t * (t⁻¹ * Real.log (m z))) = m z) ∧
      tsupport (fun z => t⁻¹ * Real.log (m z)) ⊆ {z | 3 / 50 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - 4 * ρ} ∧
      (∀ z, t⁻¹ * Real.log (m z) < 0 → z ∈ O₁ ∧ ‖z‖ - s₀ < -(4 * w₀) ∧ 7 / 100 < ‖z‖) := by
  refine ⟨⟨contDiff_const.mul hb.1, fun j hj z => ?_⟩, fun z => ?_, ?_, fun z hz => h.discount z ?_⟩
  · have hle : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have h1 := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (i := j) (x := z) (a := t⁻¹) (hb.1.of_le hle).contDiffAt
    simp only [smul_eq_mul] at h1
    rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hb.2 j hj z) (inv_nonneg.2 ht.le)
  · rw [mul_inv_cancel_left₀ ht.ne', Real.exp_log (h.pos hl z)]
  · refine closure_minimal (fun z hz => ?_) ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    by_contra h1
    exact hz (by simp [h.eq_one hs hw h1])
  · by_contra h1
    exact absurd hz (not_lt.2 (mul_nonneg (inv_nonneg.2 ht.le) (Real.log_nonneg (not_lt.1 h1))))
end Use

/-- **Test**: the hypotheses can be satisfied in every configuration of `StQ3` (so also for contacts opposite or close to each other, see `Q3.config_example`): `Γ = {g₋, g₊}`, the leads cut at `d₀ = -6w₀`, `W = 1`. -/
theorem prices_example (H : Config e₁ e₂ a₁ ρ s₀ x y gm gp o pm pp r' h₀ aS) (n : ℕ) :
    Prices e₁ ρ s₀ gm gp pm pp h₀ aS {gm, gp} ({z | ‖z‖ - s₀ ≤ -(6 * ρ)} ∩ (lead e₁ gm pm ∪ lead (-e₁) gp pp)) (fun _ => 1) ρ ρ (1 / 2) (1 / 4) 3 (4 + 1 / ρ + 1 / h₀ + 1 / aS) n := by
  have h1 := one_div_pos.2 H.ρ_pos
  have h2 := one_div_pos.2 H.h₀_pos
  have h3 := one_div_pos.2 H.aS_pos
  have hρ := H.ρ_pos
  refine ⟨?_, fun z hz => self_subset_cthickening _ hz.2, fun z hz => hz.1, hρ, le_rfl, hρ, by norm_num, by norm_num, fun _ => le_rfl, fun _ => by norm_num, by norm_num, by linarith, by rw [show (1 : ℝ) / (1 / 4) = 4 by norm_num]; linarith, by linarith, by linarith, by linarith, by linarith, by linarith, (Bd.const n 1).mono (by rw [abs_one]; linarith)⟩
  rintro z (rfl | rfl)
  · exact .inl (mem_closedBall_self (by positivity))
  · exact .inr (mem_closedBall_self (by positivity))

/-- the whole step in this configuration: there is a multiplier with all specifications -/
theorem mult_example [FiniteDimensional ℝ V] (H : Config e₁ e₂ a₁ ρ s₀ x y gm gp o pm pp r' h₀ aS) (L : Layout e₁ ρ s₀ gm gp o pm pp r' h₀ aS O₁ Om Op O₀) :
    ∃ m : V → ℝ, IsMult O₁ {gm, gp} ({z | ‖z‖ - s₀ ≤ -(6 * ρ)} ∩ (lead e₁ gm pm ∪ lead (-e₁) gp pp)) (closedBall o (r' - aS / 3)) (slab e₁ o pm pp r' h₀) (fun _ => 1) s₀ ρ ρ (1 / 2) (1 / 4) 3 m := by
  obtain ⟨C, N, -, h⟩ := exists_multiplier_pow (V := V) 0
  exact (h H L (prices_example H 0)).imp fun _ h => h.1

end ChargeContinuity.Q6
