import ChargeContinuity.SkelQ
import ChargeContinuity.Q6

/-!
# `StQ6a` and `StQ6` from the theorems of `Q6.lean`

`Q6.Prices` asks for leads in the tube of half width and for a weight with `λW ≤ 1/2` everywhere; `QPkg` gives leads in the tube or in the ball `B(g,ρ/8)`, and `W ≤ W_m` on `B̄(o, r'-a_*/10)` only.
So the abstract form `Q6.exists_mult` (`Q6.Data`) is used, and the weight is `1 + ψ·(W̃ - 1)` with a cutoff `ψ` between the radii `r'-a_*/5` and `r'-a_*/10`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open scoped RealInnerProductSpace

namespace ChargeContinuity.Skel
open A1 (InT)
open Q6 (Bd)

variable {d : ℕ}

theorem stQ6a (d : ℕ) : StQ6a d := by
  obtain ⟨C, -, h⟩ := Q6.exists_cutoff (V := Space d)
  refine ⟨C, fun A₁ A₂ η hη hd => ?_⟩
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := h A₁ A₂ η hη hd
  exact ⟨ψ, h1, h2, h3, h4, fun j x => by rw [inv_pow, ← div_eq_mul_inv]; exact h5 j x⟩

/-- the weight of the trial, flat off the ball of radius `r' - a_*/10` -/
theorem exists_flat' [NeZero d] {wB : Space d → ℝ} {pw : ℝ} (hw : IsBdyWeight (Metric.ball 0 1) wB pw (Metric.closedBall 0 (1 / 2))) (n : ℕ) : ∃ F : ℝ → ℝ, InT F ∧
    ∀ (o : Space d) (r' Λ X Wm : ℝ), 0 < r' → r' ≤ 1 → 1 ≤ Λ → Λ ≤ X → 1 ≤ Wm → (∀ z ∈ Metric.closedBall o (r' - Λ⁻¹ / 10), trW wB o r' z ≤ Wm) →
      ∃ W : Space d → ℝ, (∀ z, 1 ≤ W z ∧ W z ≤ Wm) ∧ (∀ z ∈ Metric.closedBall o (r' - Λ⁻¹ / 5), W z = trW wB o r' z) ∧ Bd n (F X) W := by
  obtain ⟨C, N, hC, h⟩ := Q6.exists_flat hw.smooth hw.one_le (by
    obtain ⟨ε, hε, hb⟩ := hw.boundary
    refine ⟨ε, hε, fun x hx hx' => ?_⟩
    have := hb x hx (by rwa [Q6.infDist_compl_ball hx])
    rwa [Q6.infDist_compl_ball hx] at this) n
  obtain ⟨c, hc1, hc⟩ := Q6.exists_cutoff (V := Space d)
  let c' := ∑ j ∈ Finset.range (n + 1), c j
  have hcc : ∀ j ≤ n, c j ≤ c' := fun j hj => Finset.single_le_sum (f := c) (fun i _ => by linarith [hc1 i]) (Finset.mem_range.2 (by omega))
  have hc'1 : 1 ≤ c' := (hc1 0).trans (hcc 0 (Nat.zero_le _))
  refine ⟨fun X => 1 + 2 ^ n * (c' * (10 * X) ^ n * (C * (1 + 5 * X) ^ N + 1)), (InT.const le_rfl).add ((((InT.id.const_mul (by norm_num)).pow n).const_mul hc'1).mul (((((InT.const le_rfl).add (InT.id.const_mul (by norm_num))).pow N).const_mul hC).add (InT.const le_rfl)) |>.const_mul (one_le_pow₀ (by norm_num))), ?_⟩
  intro o r' Λ X Wm hr hr1 hΛ hX hWm hW
  have hΛ0 : 0 < Λ := by linarith
  have hi : 0 < Λ⁻¹ := inv_pos.2 hΛ0
  obtain ⟨W, w1, w2, w3, w4⟩ := h o r' (Λ⁻¹ / 5) hr hr1 (by positivity)
  obtain ⟨ψ, s1, s2, s3, s4, s5⟩ := hc (Metric.closedBall o (r' - Λ⁻¹ / 5)) {z | r' - Λ⁻¹ / 10 ≤ dist z o} (Λ⁻¹ / 10) (by positivity) fun x hx y hy => by
    have h1 : dist x o ≤ r' - Λ⁻¹ / 5 := hx
    have h2 : r' - Λ⁻¹ / 10 ≤ dist y o := hy
    linarith [dist_triangle_left y o x]
  refine ⟨fun z => 1 + ψ z * (W z + -1), fun z => ⟨by nlinarith [(s2 z).1, w1 z], ?_⟩, fun z hz => by simp only [s3 z hz, w2 z hz, trW]; ring, ?_⟩
  · rcases lt_or_ge (dist z o) (r' - Λ⁻¹ / 10) with h1 | h1
    · have h2 : W z ≤ Wm := (w3 z (Metric.mem_ball.2 (by linarith))).trans (hW z h1.le)
      nlinarith [(s2 z).1, (s2 z).2, w1 z]
    · simpa [s4 z h1] using hWm
  · have hψ : Bd n (c' * (10 * X) ^ n) ψ := ⟨s1, fun j hj z => (s5 j z).trans (by
      calc c j / (Λ⁻¹ / 10) ^ j = c j * (10 * Λ) ^ j := by rw [div_eq_mul_inv, ← inv_pow]; congr 2; field_simp
        _ ≤ c' * (10 * X) ^ n := mul_le_mul (hcc j hj) ((pow_le_pow_left₀ (by positivity) (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj)) (by positivity) (by linarith))⟩
    have hW1 : Bd n (C * (1 + 5 * X) ^ N + 1) fun z => W z + -1 := by
      refine (w4.add (Bd.const n (-1 : ℝ))).mono ?_
      have : 1 / (Λ⁻¹ / 5) = 5 * Λ := by field_simp
      rw [this, abs_neg, abs_one]
      have : (1 + 5 * Λ) ^ N ≤ (1 + 5 * X) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      nlinarith
    refine ((Bd.const n (1 : ℝ)).add (hψ.mul hW1)).mono (le_of_eq ?_)
    rw [abs_one]; ring

/-- one lead: distances from the complement of `O₁` and from the slab -/
theorem lead_dists {N : ExtMetric (Space d)} {reg : Space d → Prop} {e g p : Space d} {s₀ ρ Λ T w : ℝ} {β : ℝ → Space d} {O₁ S : Set (Space d)} {o : Space d} {r' h : ℝ} (hβ : LeadPath N reg e g p s₀ ρ Λ T β) (hw : w = Q3.width Λ⁻¹ Λ⁻¹ ρ) (hw0 : 0 ≤ w) (hwρ : 40 * w ≤ ρ) (hwh : w ≤ h)
    (h1 : Metric.cthickening w (Q3.lead e g p) ⊆ O₁) (h2 : Metric.ball g (ρ / 4) ⊆ O₁) (h3 : ∀ z ∈ Metric.ball g (ρ / 2), z ∉ Metric.closedBall o r') (hS : S ⊆ Metric.closedBall o r') (h4 : ∀ z ∈ Q3.lead e g p, ∀ z' ∈ S, h ≤ dist z z') {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (∀ z' ∉ O₁, w / 2 ≤ dist (β τ) z') ∧ ∀ z' ∈ S, w / 2 ≤ dist (β τ) z' := by
  rcases hβ.tube τ hτ with h5 | h5
  · have h5 : dist (β τ) g < ρ / 8 := h5
    refine ⟨fun z' hz' => ?_, fun z' hz' => ?_⟩ <;> by_contra h6
    · exact hz' (h2 (Metric.mem_ball.2 (by linarith [dist_triangle_left z' g (β τ)])))
    · exact h3 z' (Metric.mem_ball.2 (by linarith [dist_triangle_left z' g (β τ)])) (hS hz')
  · have hc := Q6.isCompact_lead e g p
    have hne : (Q3.lead e g p).Nonempty := ⟨g, Or.inl (left_mem_segment ℝ _ _)⟩
    obtain ⟨u, hu, hd⟩ := hc.exists_infDist_eq_dist hne (β τ)
    have hmem : β τ ∈ Metric.cthickening (w / 2) (Q3.lead e g p) := Metric.mem_cthickening_of_dist_le _ _ _ _ hu (by rw [← hd, hw]; exact h5)
    exact ⟨fun z' hz' => Q6.le_dist_of_cthickening hw0 h1 hmem hz', fun z' hz' => Q6.lead_dist hc hw0 hwh h4 hmem hz'⟩

/-- the sets and numbers of a package satisfy the hypotheses of the abstract form of `StQ6` -/
theorem data_of {M N : ExtMetric (Space d)} {reg : Space d → Prop} {wB : Space d → ℝ} {n : QNum} {G : QGeo d} (ok : n.Ok) (P : QPkg M N reg wB n G) {W : Space d → ℝ} (hW : ∀ z, 1 ≤ W z ∧ W z ≤ n.Wm) :
    Q6.Data G.O₁ (G.γm '' Icc 0 1 ∪ G.γp '' Icc 0 1) (G.βm '' Icc G.τm' 1 ∪ G.βp '' Icc G.τp' 1) (Metric.closedBall G.o (G.r' - n.Λ⁻¹ / 3)) (Q3.slab G.e₁ G.o G.pm G.pp G.r' n.Λ⁻¹ ∩ Metric.closedBall G.o (G.r' - n.Λ⁻¹ / 5)) W G.s₀ n.w₀ n.ι
      (Q3.width n.Λ⁻¹ n.Λ⁻¹ n.ρ / 2) n.lam n.lam' n.B := by
  obtain ⟨w, hw⟩ : ∃ w, w = Q3.width n.Λ⁻¹ n.Λ⁻¹ n.ρ := ⟨_, rfl⟩
  have hw0 : 0 < w := hw ▸ Q3.width_pos P.cfg.h₀_pos P.cfg.aS_pos P.cfg.ρ_pos
  have hwρ : 40 * w ≤ n.ρ := hw ▸ Q3.width_le_ρ
  have hwh : 40 * w ≤ n.Λ⁻¹ := hw ▸ Q3.width_le_h₀
  have hρ := ok.ρ_pos
  have hρ1 := ok.ρ_le
  have hs := P.cfg.le_s₀
  have hw₀ := ok.w₀_le
  have hS : Q3.slab G.e₁ G.o G.pm G.pp G.r' n.Λ⁻¹ ∩ Metric.closedBall G.o (G.r' - n.Λ⁻¹ / 5) ⊆ Metric.closedBall G.o G.r' := fun z hz => hz.1.1
  have ent : ∀ g : Space d, Metric.ball g (n.ρ / 4) ⊆ G.O₁ → ∀ z ∈ Metric.closedBall g (n.ρ / 8), ∀ z' ∉ G.O₁, w / 2 ≤ dist z z' := fun g hg z hz z' hz' => by
    by_contra h
    have h1 : dist z g ≤ n.ρ / 8 := hz
    exact hz' (hg (Metric.mem_ball.2 (by linarith [dist_triangle_left z' g z])))
  have Lm : ∀ τ ∈ Icc (0 : ℝ) 1, _ := fun τ hτ => lead_dists P.leadm hw hw0.le hwρ (by linarith) (fun u hu => (P.lay.tube_m (hw ▸ hu)).1) (fun u hu => (P.lay.entrance_m hu).1) (fun u hu => (P.lay.entrance_m' hu).2) hS (fun u hu z' hz' => P.lay.slab_m u hu z' hz'.1) hτ
  have Lp : ∀ τ ∈ Icc (0 : ℝ) 1, _ := fun τ hτ => lead_dists P.leadp hw hw0.le hwρ (by linarith) (fun u hu => (P.lay.tube_p (hw ▸ hu)).1) (fun u hu => (P.lay.entrance_p hu).1) (fun u hu => (P.lay.entrance_p' hu).2) hS (fun u hu z' hz' => P.lay.slab_p u hu z' hz'.1) hτ
  have sm : ∀ τ ∈ Icc G.τm' 1, τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => ⟨P.doorm.memβ.1.trans hτ.1, hτ.2⟩
  have sp : ∀ τ ∈ Icc G.τp' 1, τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => ⟨P.doorp.memβ.1.trans hτ.1, hτ.2⟩
  rw [← hw]
  refine { s₀_ge := by linarith, w₀_pos := ok.w₀_pos, ι_pos := ok.ι_pos, σ_pos := by linarith, lam'_pos := ok.lam'_pos, lam'_le := by linarith [ok.lam'_lt, ok.lam_pos], one_le_B := by linarith [ok.B_gt], one_le_W := fun z => (hW z).1
           lam_W := fun z => (mul_le_mul_of_nonneg_left (hW z).2 ok.lam_pos.le).trans ok.lam_W, hole := fun z hz => (P.lay.hole z (P.lay.gap (Metric.self_subset_cthickening _ hz))).le
           Γ_far := ?_, lead_far := ?_, lead_deep := ?_, cen_far := ?_, cen_deep := fun z hz => ?_, lead_slab := ?_ }
  · rintro z (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
    · exact ent _ (fun u hu => (P.lay.entrance_m hu).1) _ (P.doorm.inside hτ)
    · exact ent _ (fun u hu => (P.lay.entrance_p hu).1) _ (P.doorp.inside hτ)
  · rintro z (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
    · exact (Lm τ (sm τ hτ)).1
    · exact (Lp τ (sp τ hτ)).1
  · rintro z (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
    · exact P.doorm.low τ hτ
    · exact P.doorp.low τ hτ
  · exact fun z hz z' hz' => Q6.le_dist_of_cthickening hw0.le (fun u hu => (P.lay.center (hw ▸ hu)).1) (Metric.self_subset_cthickening _ hz) hz'
  · have := (P.lay.depth_center z (Metric.closedBall_subset_closedBall (by linarith [P.cfg.aS_pos]) hz)).2
    linarith
  · rintro z (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
    · exact (Lm τ (sm τ hτ)).2
    · exact (Lp τ (sp τ hτ)).2

/-- **The statement `StQ6` holds.** -/
theorem stQ6 (d : ℕ) : StQ6 d := fun wB pw _ hwB => by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun x => x, InT.id, fun M N reg n G X _ _ _ P => ?_⟩
    have := P.cfg.norm_e₁
    rw [Subsingleton.elim G.e₁ 0, norm_zero] at this
    exact absurd this (by norm_num)
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨F, iF, hF⟩ := exists_flat' hwB (d + 2)
  obtain ⟨C, N, hC, h⟩ := Q6.exists_mult (V := Space d) (d + 2)
  refine ⟨fun X => C * (80 * X + F X) ^ N, (((InT.id.const_mul (by norm_num)).add iF).pow N).const_mul hC, fun M N' reg n G X ok hX bdd P => ?_⟩
  have hΛ := ok.Λ_ge
  have hr' : G.r' ≤ 1 / 100 := by linarith [P.trial.ball, norm_nonneg (G.o - (1 / 3 : ℝ) • G.e₂)]
  have hr0 : 0 < G.r' := (inv_pos.2 (by linarith)).trans P.trial.rad
  obtain ⟨W, hW, hW', hWb⟩ := hF G.o G.r' n.Λ X n.Wm hr0 (by linarith) (by linarith) bdd.Λ_le ok.Wm_ge fun z hz => (P.trial.weight z hz).2
  have oF := iF.one_le X hX
  have hX0 : 0 < X := by linarith
  have inv : ∀ y : ℝ, X⁻¹ ≤ y → 1 / y ≤ X := fun y hy => by rw [one_div]; exact inv_le_of_inv_le₀ hX0 hy
  have hσ : 1 / (Q3.width n.Λ⁻¹ n.Λ⁻¹ n.ρ / 2) ≤ 80 * X := by
    have h1 : X⁻¹ / 40 ≤ Q3.width n.Λ⁻¹ n.Λ⁻¹ n.ρ := div_le_div_of_nonneg_right (le_min (inv_anti₀ (by linarith) bdd.Λ_le) (le_min (inv_anti₀ (by linarith) bdd.Λ_le) bdd.ρ_ge)) (by norm_num)
    calc _ ≤ 1 / (X⁻¹ / 80) := one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = 80 * X := by field_simp
  obtain ⟨m, hm, hmb⟩ := h _ _ _ _ _ _ _ _ _ _ _ _ _ (80 * X + F X) (data_of ok P hW) (by linarith) (by linarith [bdd.B_le]) (by linarith [inv _ bdd.lam'_ge]) (by linarith [inv _ bdd.w₀_ge]) (by linarith [inv _ bdd.ι_ge]) (by linarith) (hWb.mono (by linarith))
  have hw₀ := ok.w₀_le
  have hw₀' := ok.w₀_pos
  have hρ := ok.ρ_pos
  have hi : 0 < n.Λ⁻¹ := P.cfg.h₀_pos
  refine ⟨m, { smooth := hm.smooth, range := fun z => ⟨hm.ge z, hm.le z⟩
               one := fun z hz => hz.elim (hm.center z) fun hz => hm.exterior z (by linarith [P.cfg.s₀_le])
               high := fun z h1 h2 h3 => (hm.high z h3 h1 h2).ge
               barrier := fun z h1 h2 h3 h4 => (hm.band z h1 h2 (by
                 rintro y (hy | hy)
                 · exact h3.trans (Metric.infDist_le_dist_of_mem hy)
                 · exact h4.trans (Metric.infDist_le_dist_of_mem hy))).ge
               ext_m := fun τ hτ => hm.exterior _ (by linarith [P.doorm.high τ hτ]), ext_p := fun τ hτ => hm.exterior _ (by linarith [P.doorp.high τ hτ])
               door_m := fun τ hτ => hm.le_one _ (.inl ⟨τ, hτ, rfl⟩), door_p := fun τ hτ => hm.le_one _ (.inr ⟨τ, hτ, rfl⟩)
               deep := fun z hz => (hm.discount z hz).2, lead_m := fun τ hτ => hm.lead _ (.inl ⟨τ, hτ, rfl⟩), lead_p := fun τ hτ => hm.lead _ (.inr ⟨τ, hτ, rfl⟩)
               slab := fun z hz hz' => hW' z hz ▸ hm.slab z ⟨hz', hz⟩
               trial := fun τ hτ => ?_ }, hmb.2⟩
  have h1 := P.trial.inside hτ
  rw [← hW' _ (Metric.closedBall_subset_closedBall (by linarith) h1)]
  exact hm.cen _ (Metric.closedBall_subset_closedBall (by linarith) h1)

end ChargeContinuity.Skel
