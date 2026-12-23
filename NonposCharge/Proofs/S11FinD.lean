import NonposCharge.Proofs.S11FinC

/-!
# Lemma 11.10 (`lem:finite`), fourth part: connections in the coordinates of a certified sub-label

The level is `ℓ = Λ + 20`. An arm across `{2 ≤ |x|_∞ ≤ 8}` has a point in `{3 ≤ |x|_∞ ≤ 7}` from which one can go to a point of another arm, or to a
point with bounded `g_ℓ`, inside `{2 ≤ |x|_∞ ≤ 8}`, at a cost of at most a constant times the length.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt isClosed_cbox isOpen_obox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

private theorem tpos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _

/-- `P` on `[a,b]` is an `X`-path of finite length in `{2 ≤ |x|_∞ ≤ 8}` which meets both boundary parts. -/
structure ShellArm (X : ExtMetric (Space d)) (P : ℝ → Space d) (a b : ℝ) : Prop where
  curve : X.IsCurve P a b
  finite : X.len P a b ≠ ∞
  maps : MapsTo P (Icc a b) (shell d 2 8)
  lo : ∃ t ∈ Icc a b, supD 0 (P t) ≤ 2
  hi : ∃ t ∈ Icc a b, 8 ≤ supD 0 (P t)

theorem affE_mem_cbox {r : PosReal} {z x : Space d} {ρ : ℝ} : affE r z x ∈ cbox z (ρ * r) ↔ x ∈ cbox 0 ρ := by
  refine forall_congr' fun i => ?_
  rw [affE_coord, add_sub_cancel_left, abs_mul, abs_of_pos r.2, mul_comm, PiLp.zero_apply, sub_zero]
  exact mul_le_mul_iff_left₀ r.2

theorem affE_mem_obox {r : PosReal} {z x : Space d} {ρ : ℝ} : affE r z x ∈ obox z (ρ * r) ↔ x ∈ obox 0 ρ := by
  refine forall_congr' fun i => ?_
  rw [affE_coord, add_sub_cancel_left, abs_mul, abs_of_pos r.2, mul_comm, PiLp.zero_apply, sub_zero]
  exact mul_lt_mul_iff_left₀ r.2

/-- The arm of a path in the coordinates of a sub-label. -/
theorem exists_shellArm {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) {Q : ℝ → Space d} {a b : ℝ} (hQ : X.IsCurve Q a b)
    (hL : X.len Q a b ≠ ∞) (c r : PosReal) (z : Space d) (h₁ : ∃ t ∈ Icc a b, Q t ∈ cbox z (2 * r))
    (h₂ : ∃ t ∈ Icc a b, Q t ∉ obox z (8 * r)) :
    ∃ a' b' : ℝ, Icc a' b' ⊆ Icc a b ∧ ShellArm (affMet c r z X) ((affE r z).symm ∘ Q) a' b' ∧
      (affMet c r z X).len ((affE r z).symm ∘ Q) a' b' ≤
        ENNReal.ofReal c * lenMeasure X Q hQ hL (cbox z (8 * r) \ obox z (2 * r)) := by
  have hr : (0 : ℝ) < r := r.2
  obtain ⟨a', ha', b', hb', hab, hin, hends⟩ := exists_arm (continuousOn_of_isCurve hX hQ) z (r₁ := 2 * r) (r₂ := 8 * r)
    (by positivity) (by linarith) h₁ h₂
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha'.1 hb'.2
  have hcomp : affE r z ∘ ((affE r z).symm ∘ Q) = Q := funext fun t => (affE r z).apply_symm_apply (Q t)
  have hlen : (affMet c r z X).len ((affE r z).symm ∘ Q) a' b' = ENNReal.ofReal c * X.len Q a' b' := by
    rw [affMet_len, hcomp]
  have hle : X.len Q a' b' ≤ lenMeasure X Q hQ hL (cbox z (8 * r) \ obox z (2 * r)) := by
    rw [← lenIn_eq hX hQ hL ((isClosed_cbox _ _).measurableSet.diff (isOpen_obox _ _).measurableSet)]
    exact len_le_lenIn X hQ hL ha' hb' hab.le hin
  have hmem : ∀ t, affE r z (((affE r z).symm ∘ Q) t) = Q t := fun t => (affE r z).apply_symm_apply (Q t)
  have hlo : ∀ t, Q t ∈ HigherDimLQGMetric.DGZ.lsph z (2 * r) → supD 0 (((affE r z).symm ∘ Q) t) ≤ 2 := fun t ht => by
    rw [supD_le_iff (by norm_num), ← affE_mem_cbox (r := r) (z := z), hmem]; exact ht.1
  have hhi : ∀ t, Q t ∈ HigherDimLQGMetric.DGZ.lsph z (8 * r) → 8 ≤ supD 0 (((affE r z).symm ∘ Q) t) := fun t ht => by
    rw [← not_lt, supD_lt_iff (by norm_num), ← affE_mem_obox (r := r) (z := z), hmem]; exact ht.2
  refine ⟨a', b', hsub, ⟨affMet_isCurve ?_, ?_, fun t ht => ?_, ?_, ?_⟩, hlen.trans_le (mul_le_mul' le_rfl hle)⟩
  · rw [hcomp]; exact ⟨hab.le, hQ.2.mono hsub⟩
  · rw [hlen]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hL ?_)
    exact eVariationOn.mono _ hsub
  · have h := hin t ht
    rw [← hmem t] at h
    exact ⟨affE_mem_cbox.1 h.1, fun h' => h.2 (affE_mem_obox.2 h')⟩
  · rcases hends with ⟨h, -⟩ | ⟨-, h⟩
    exacts [⟨a', left_mem_Icc.2 hab.le, hlo _ h⟩, ⟨b', right_mem_Icc.2 hab.le, hlo _ h⟩]
  · rcases hends with ⟨-, h⟩ | ⟨h, -⟩
    exacts [⟨b', right_mem_Icc.2 hab.le, hhi _ h⟩, ⟨a', left_mem_Icc.2 hab.le, hhi _ h⟩]

/-- The good point of an arm; also the length is at least a constant. -/
theorem arm_point (hd : 0 < d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (η : ℕ → Space d → ℝ)
    (D E X : ExtMetric (Space d)), IsLocallyRegular X → Certified ξ q L ⊤ η D E → (X = D ∨ X = E) → ∀ (P : ℝ → Space d) (a b : ℝ),
    ShellArm X P a b → ∃ s ∈ Icc a b, P s ∈ shell d 3 7 ∧ gFun ξ q η ⊤ (L + 20) (P s) ≤ ENNReal.ofReal M * X.len P a b ∧
      ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * (L + 20 : ℕ))) ≤ ENNReal.ofReal M * X.len P a b := by
  have hC := one_le_certConst d
  set C := 2 * certConst d + (|ξ * q| + 1 + 2 * ξ) with hCdef
  set l := L + 20 with hl
  set A := (2 : ℝ) ^ ((L : ℝ) * l) * (2 : ℝ) ^ (C * L * l) with hA
  have hA0 : 0 < A := mul_pos (tpos _) (tpos _)
  have hB0 : 0 ≤ 2 * certConst d * L := by positivity
  refine ⟨2 * certConst d * L + A, by positivity, fun η D E X hX hc hDE P a b hP => ?_⟩
  obtain ⟨t₁, ht₁, h₁⟩ := hP.lo
  obtain ⟨t₂, ht₂, h₂⟩ := hP.hi
  have hm : MapsTo P (Icc a b) annA := fun t ht => shell_subset_annA (hP.maps ht)
  have hlong : (2 : ℝ) ^ (5 - (l : ℝ)) ≤ 7 - 3 := (level_bounds L).1.trans (by norm_num)
  have hα : supD 0 (P t₁) ≤ 3 := h₁.trans (by norm_num)
  have hβ : 7 ≤ supD 0 (P t₂) := le_trans (by norm_num) h₂
  obtain ⟨s, hs, hs37, hg⟩ := exists_time_g_le hξ hX hc hDE (by omega : L ≤ l) (supD_lip hd 0) hP.curve hm hP.finite hlong
    ht₁ ht₂ hα hβ
  obtain ⟨x, hx⟩ := exists_isLevelPath hX (supD_lip hd 0) hP.curve hm hP.finite hlong ht₁ ht₂ hα hβ
  have hlen := level_len hξ hX hc hDE (by omega : L ≤ l) le_top hx (C := C) le_rfl
  refine ⟨s, hs, (mem_shell_S11Fin (by norm_num) (by norm_num)).2 hs37, hg.trans ?_, ?_⟩
  · refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) (ENNReal.div_le_of_le_mul ?_)
    refine le_mul_of_one_le_right' ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · calc ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) ≤ ENNReal.ofReal (A * ((7 - 3) * (2 : ℝ) ^ (-(C * L * l)))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (2 : ℝ) ^ (C * L * l) * (2 : ℝ) ^ (-(C * L * l)) = 1 := by
            rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
          rw [hA, show (2 : ℝ) ^ ((L : ℝ) * l) * (2 : ℝ) ^ (C * L * l) * ((7 - 3) * (2 : ℝ) ^ (-(C * L * l))) =
            (2 : ℝ) ^ ((L : ℝ) * l) * (7 - 3) * ((2 : ℝ) ^ (C * L * l) * (2 : ℝ) ^ (-(C * L * l))) by ring, h1, mul_one]
          linarith [tpos ((L : ℝ) * l)]
      _ = ENNReal.ofReal A * ENNReal.ofReal ((7 - 3) * (2 : ℝ) ^ (-(C * L * l))) := ENNReal.ofReal_mul hA0.le
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) hlen

/-- Two arms. -/
theorem connect_arms (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (η : ℕ → Space d → ℝ)
    (D E X X' : ExtMetric (Space d)), IsLocallyRegular X → IsLocallyRegular X' → Certified ξ q L ⊤ η D E → (X = D ∨ X = E) →
    (X' = D ∨ X' = E) → ∀ (P P' : ℝ → Space d) (a b a' b' : ℝ), ShellArm X P a b → ShellArm X' P' a' b' →
    ∃ s ∈ Icc a b, ∃ s' ∈ Icc a' b', intDist E (shell d 2 8) (P s) (P' s') ≤
      ENNReal.ofReal K * (X.len P a b + X'.len P' a' b') := by
  obtain ⟨M, hM, h⟩ := arm_point (by omega : 0 < d) hξ q L
  obtain ⟨T, hT, hTc, hKT, hTA⟩ := exists_shellCover hd L
  refine ⟨M + L * M, by positivity, fun η D E X X' hX hX' hc hDE hDE' P P' a b a' b' hP hP' => ?_⟩
  obtain ⟨s, hs, hs1, hs2, hs3⟩ := h η D E X hX hc hDE P a b hP
  obtain ⟨s', hs', hs1', hs2', -⟩ := h η D E X' hX' hc hDE' P' a' b' hP'
  refine ⟨s, hs, s', hs', (intDist_anti E hTA _ _).trans ((hc.connect (L + 20) (by omega) le_top T hT hTc
    (hTA.trans shell_subset_annA) _ (hKT hs1) _ (hKT hs1')).trans ((add_le_add hs3 (mul_le_mul' le_rfl
      (add_le_add hs2 hs2'))).trans ?_))⟩
  rw [ENNReal.ofReal_add hM (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg L), ENNReal.ofReal_natCast]
  generalize ENNReal.ofReal M = m
  generalize X.len P a b = u
  generalize X'.len P' a' b' = v
  rw [show (m + L * m) * (u + v) = m * u + L * (m * u + m * v) + m * v by ring]
  exact le_self_add

/-- An arm and a point with bounded `g_ℓ`. -/
theorem connect_point (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L : ℕ) {M₃ : ℝ} (hM₃ : 0 ≤ M₃) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (η : ℕ → Space d → ℝ) (D E X : ExtMetric (Space d)), IsLocallyRegular X → Certified ξ q L ⊤ η D E → (X = D ∨ X = E) →
    ∀ (P : ℝ → Space d) (a b : ℝ), ShellArm X P a b → ∀ y ∈ shell d 3 7, gFun ξ q η ⊤ (L + 20) y ≤ ENNReal.ofReal M₃ →
    ∃ s ∈ Icc a b, intDist E (shell d 2 8) (P s) y ≤ ENNReal.ofReal K * X.len P a b := by
  obtain ⟨M, hM, h⟩ := arm_point (by omega : 0 < d) hξ q L
  obtain ⟨T, hT, hTc, hKT, hTA⟩ := exists_shellCover hd L
  refine ⟨M + L * (M + M₃ * M), by positivity, fun η D E X hX hc hDE P a b hP y hy hg => ?_⟩
  obtain ⟨s, hs, hs1, hs2, hs3⟩ := h η D E X hX hc hDE P a b hP
  have h1 : 1 ≤ ENNReal.ofReal M * X.len P a b := by
    refine le_trans ?_ hs3
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by norm_num) (by positivity))
  refine ⟨s, hs, (intDist_anti E hTA _ _).trans ((hc.connect (L + 20) (by omega) le_top T hT hTc
    (hTA.trans shell_subset_annA) _ (hKT hs1) _ (hKT hy)).trans ((add_le_add hs3 (mul_le_mul' le_rfl
      (add_le_add hs2 (hg.trans (le_mul_of_one_le_right' h1))))).trans_eq ?_))⟩
  rw [ENNReal.ofReal_add hM (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg L), ENNReal.ofReal_natCast,
    ENNReal.ofReal_add hM (by positivity), ENNReal.ofReal_mul hM₃]
  ring

/-- Points with bounded `g_ℓ` in every cube of radius `1/4` in the shell. -/
theorem exists_good_point (hd : 0 < d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L : ℕ) : ∃ M₃ : ℝ, 0 ≤ M₃ ∧ ∀ (η : ℕ → Space d → ℝ)
    (D E : ExtMetric (Space d)), IsLocallyRegular E → Certified ξ q L ⊤ η D E → ∀ c₀ : Space d, cbox c₀ (1 / 4) ⊆ shell d 3 7 →
    ∃ y ∈ cbox c₀ (1 / 4), gFun ξ q η ⊤ (L + 20) y ≤ ENNReal.ofReal M₃ := by
  have hC := one_le_certConst d
  set W := (2 : ℝ) ^ ((L : ℝ) * (L + 20 : ℕ)) + 1 with hW
  have hW0 : 0 < W := by have := tpos ((L : ℝ) * (L + 20 : ℕ)); positivity
  refine ⟨2 * certConst d * L * (W / (1 / 16 - 0)), by positivity, fun η D E hE hc c₀ hc₀ => ?_⟩
  obtain ⟨e1, e2, e3⟩ := level_bounds L
  set i₀ : Fin d := ⟨0, hd⟩
  set p' : Space d := c₀ + EuclideanSpace.single i₀ (1 / 8) with hp'
  have hp'mem : p' ∈ cbox c₀ (1 / 8) := fun i => by
    have h1 : p' i - c₀ i = EuclideanSpace.single i₀ (1 / 8 : ℝ) i := by simp [hp']
    rw [h1, PiLp.single_apply]
    split_ifs <;> norm_num
  have hseg : segment ℝ c₀ p' ⊆ cbox c₀ (1 / 8) := by
    refine Convex.segment_subset ?_ (fun i => by simp) hp'mem
    exact HigherDimLQGMetric.DGZ.cmp_convex_cbox c₀ (1 / 8)
  have hsegc : IsConnected (segment ℝ c₀ p') := ⟨⟨c₀, left_mem_segment ℝ c₀ p'⟩, (convex_segment c₀ p').isPreconnected⟩
  obtain ⟨T, hT, hTc, hKT, hnear⟩ := exists_cubeCover hsegc (M := 7)
    (fun x hx => (hc₀ fun i => (hseg hx i).trans (by norm_num)).1) (L + 20)
  have hTY : supNhd T ((2 : ℝ) ^ (-((L + 20 : ℕ) : ℝ) / 2)) ⊆ cbox c₀ (1 / 4) := fun p ⟨t, ht, hp⟩ i => by
    obtain ⟨k, hk, htk⟩ := hnear t ht
    have h1 := abs_le.1 (hp i); have h2 := abs_le.1 (htk i); have h3 := abs_le.1 (hseg hk i)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hYA : cbox c₀ (1 / 4) ⊆ annA := hc₀.trans fun x hx => shell_subset_annA
    ⟨fun i => (hx.1 i).trans (by norm_num), fun h => hx.2 fun i => (h i).trans (by norm_num)⟩
  obtain ⟨P, b, hP, hPm, hlen, h0, hb⟩ := exists_path_of_coarse hc (by omega : L ≤ L + 20) hT hTc (hTY.trans hYA)
    (hKT (left_mem_segment ℝ c₀ p')) (hKT (right_mem_segment ℝ c₀ p'))
  have hfar : 1 / 16 ≤ supD (P 0) (P b) := by
    by_contra! hlt
    have h1 := (supD_lt_iff (by norm_num)).1 hlt i₀
    have h2 := abs_le.1 (h0 i₀); have h3 := abs_le.1 (hb i₀)
    have h4 : p' i₀ = c₀ i₀ + 1 / 8 := by simp [hp']
    rw [h4] at h3
    linarith [(abs_lt.1 h1).2, h2.1, h2.2, h3.1, h3.2]
  obtain ⟨s, hs, -, hg⟩ := exists_time_g_le hξ hE hc (Or.inr rfl) (by omega : L ≤ L + 20) (supD_lip hd (P 0)) hP
    (fun t ht => hYA (hTY (hPm ht))) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlen) (α := 0) (β := 1 / 16)
    (by rwa [sub_zero]) (left_mem_Icc.2 hP.1) (right_mem_Icc.2 hP.1) (supD_self _).le hfar
  refine ⟨P s, hTY (hPm hs), hg.trans ?_⟩
  rw [ENNReal.ofReal_mul (p := 2 * certConst d * L) (by positivity), ENNReal.ofReal_div_of_pos (by norm_num)]
  exact mul_le_mul' le_rfl (ENNReal.div_le_div_right hlen _)

end NonposCharge.Proofs
