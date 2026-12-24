import AlmostSureLFPP.AcvMain
import AlmostSureLFPP.LczMain
import AlmostSureLFPP.ConGeo
import AlmostSureLFPP.LocLim

/-!
# Step C10a, first part: one realization

* `join_at`: two finite curves which both cross the shells `A_{r_j}(w)`, `j ∈ S`, with disjoint buffers and contact constant `C`: their starting points have distance `≤ (1 + C/|S|)(len A + len B)`.
* `exists_pieces`: from a curve from `x` to `y` to geodesics (among the curves in `Q_{R+1}`) which lie in `Q_R`: one from `x` to `y`, or two from `x` and from `y` to the boundary of `Q_R`, of no larger total length.
* `lower_step`, `lower`: partners of the `T_k`-geodesics and `S_∞` for `D` give `D ≤ lim inf T_k`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open NonposCharge.Proofs.Bind (isCurve_sub len_mono isCurve_reverse exists_exit exists_exit_rev cbox_trans cbox_le cbox_symm notMem_obox_of_near)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Prt
variable {d : ℕ}

/-! ### Joining at one point -/

theorem hasArm {F : ExtMetric (Space d)} (hF : EucCont F) {P : ℝ → Space d} {a b r : ℝ} (w : Space d) (hP : F.IsCurve P a b) (hL : F.len P a b ≠ ∞) (hr : 0 < r)
    (h₁ : ∃ t ∈ Icc a b, P t ∈ cbox w r) (h₂ : ∃ t ∈ Icc a b, P t ∉ obox w (2 * r)) : HasArm F w r P a b := by
  obtain ⟨s, hs, t, ht, hst, hm, h⟩ := NonposCharge.Proofs.exists_arm (hF P a b hP hL) w hr (by linarith : r < 2 * r) h₁ h₂
  have hC : FinCurve F (shl w r) P s t := ⟨isCurve_sub hP hs.1 hst.le ht.2, ne_top_of_le_ne_top hL (len_mono F P hs.1 ht.2), hm⟩
  refine ⟨s, t, hs.1, hst.le, ht.2, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hC, h1, h2⟩
  · refine Or.inr ⟨Acv.finCurve_reverse hC, ?_, ?_⟩
    · simpa using h2
    · simpa using h1

/-- the two curves are joined through the shells `A_{r_j}(w)`, `j ∈ S` -/
theorem join_at (hJ : StJ1 d) {D : ExtMetric (Space d)} {w : Space d} {r : ℕ → ℝ} {S : Finset ℕ} (hS : S.Nonempty) {C : ℝ} (hC : 0 ≤ C) (hr : ∀ j ∈ S, 0 < r j) (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (buf w (r i)) (buf w (r j)))
    (hc : ∀ j ∈ S, Contact D w (r j) C) {A : ℝ → Space d} {a b : ℝ} {B : ℝ → Space d} {a' b' : ℝ} (hA : ∀ j ∈ S, HasArm D w (r j) A a b) (hB : ∀ j ∈ S, HasArm D w (r j) B a' b') :
    D (A a, B a') ≤ ENNReal.ofReal (1 + C / S.card) * (D.len A a b + D.len B a' b') := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  obtain ⟨i, hi⟩ := hJ D D S.card (fun _ => w) (fun i => r (e i)) (fun _ => 1) C 1 0 (Finset.card_pos.2 hS) hC (fun i => hr _ (e i).2) (fun _ => le_rfl)
    (fun i k hik => hd _ (e i).2 _ (e k).2 fun h => hik (e.injective (Subtype.ext h)))
    (fun i => (hc _ (e i).2).mixed le_rfl) B a' b' A a b (fun i => hB _ (e i).2) (fun i => hA _ (e i).2)
  rw [ENNReal.ofReal_one, one_mul] at hi
  have h1 : D (A a, B a') - (D.len A a b + D.len B a' b') ≤ intSetDist D (buf w (r (e i))) (tr A a b) (nb 0 (tr B a' b')) := by
    refine le_iInf₂ fun u hu => le_iInf₂ fun v hv => ?_
    obtain ⟨s, hs, rfl⟩ := hu
    obtain ⟨t, ht, rfl⟩ := Acv.nb_zero _ hv
    rw [tsub_le_iff_right]
    calc D (A a, B a') ≤ D (A a, A s) + (D (A s, B t) + D (B t, B a')) := (D.triangle _ (A s) _).trans (add_le_add_right (D.triangle _ _ _) _)
      _ ≤ D.len A a b + (NonposCharge.intDist D (buf w (r (e i))) (A s) (B t) + D.len B a' b') :=
        add_le_add (Acv.dist_le_len_sub hs) (add_le_add (Acv.le_intDist _ _ _ _) ((D.comm _ _).le.trans (Acv.dist_le_len_sub ht)))
      _ = _ := by ring
  have h2 := tsub_le_iff_right.1 (h1.trans hi)
  refine h2.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul, add_comm]

/-! ### Geodesics in a cube -/

/-- a geodesic among the curves in a compact set -/
theorem exists_geod {F : ExtMetric (Space d)} (hF : IsLocallyRegular F) {S : Set (Space d)} (hS : IsCompact S) {P : ℝ → Space d} {a b : ℝ} (hP : FinCurve F S P a b) :
    ∃ (G : ℝ → Space d) (s t : ℝ), IsGeod F S G s t ∧ G s = P a ∧ G t = P b ∧ F.len G s t ≤ F.len P a b := by
  have h1 := NonposCharge.Proofs.intDist_le_len hP.curve hP.mapsTo
  obtain ⟨G, s, t, h2, h3, h4, h5, h6⟩ := NonposCharge.Proofs.exists_geodesic_compact hF hS (h1.trans_lt (lt_top_iff_ne_top.2 hP.finite))
  exact ⟨G, s, t, ⟨⟨h2, by rw [h6]; exact ne_top_of_le_ne_top hP.finite h1, h3⟩, by rw [h6, h4, h5]⟩, h4, h5, h6.trans_le h1⟩

/-- a geodesic from the starting point of a curve in `Q_R` which ends on `∂Q_R` to a point of `∂Q_R`, in `Q_R` -/
theorem exists_half {F : ExtMetric (Space d)} (hF : IsLocallyRegular F) (hc : EucCont F) {R : ℝ} {P : ℝ → Space d} {a b : ℝ} (hP : FinCurve F (cbox 0 R) P a b) (hb : P b ∈ lsph 0 R) :
    ∃ (G : ℝ → Space d) (s t : ℝ), IsGeod F (cbox 0 (R + 1)) G s t ∧ MapsTo G (Icc s t) (cbox 0 R) ∧ G s = P a ∧ G t ∈ lsph 0 R ∧ F.len G s t ≤ F.len P a b := by
  obtain ⟨G, s, t, h1, h2, h3, h4⟩ := exists_geod hF (isCompact_cbox 0 (R + 1)) (P := P) (a := a) (b := b) ⟨hP.1, hP.2, fun u hu => cbox_le (hP.3 hu) (by linarith)⟩
  obtain ⟨t₁, ht₁, h5, h6⟩ := exists_exit h1.curve.1 (hc G s t h1.curve h1.finite) (x := 0) (ϱ := R) (h2 ▸ hP.3 (left_mem_Icc.2 hP.curve.1)) (h3 ▸ hb.2)
  exact ⟨G, s, t₁, Con.geod_sub h1 le_rfl ht₁.1 ht₁.2, h5, h2, h6, (len_mono F G le_rfl ht₁.2).trans h4⟩

theorem exists_pieces {F : ExtMetric (Space d)} (hF : IsLocallyRegular F) (hc : EucCont F) {R : ℝ} {P : ℝ → Space d} {a b : ℝ} (hP : F.IsCurve P a b) (hL : F.len P a b ≠ ∞) (ha : P a ∈ cbox 0 R) (hb : P b ∈ cbox 0 R) :
    (∃ (G : ℝ → Space d) (s t : ℝ), IsGeod F (cbox 0 (R + 1)) G s t ∧ MapsTo G (Icc s t) (cbox 0 R) ∧ G s = P a ∧ G t = P b ∧ F.len G s t ≤ F.len P a b) ∨
    ∃ (A : ℝ → Space d) (s t : ℝ) (B : ℝ → Space d) (s' t' : ℝ), (IsGeod F (cbox 0 (R + 1)) A s t ∧ MapsTo A (Icc s t) (cbox 0 R) ∧ A s = P a ∧ A t ∈ lsph 0 R) ∧
      (IsGeod F (cbox 0 (R + 1)) B s' t' ∧ MapsTo B (Icc s' t') (cbox 0 R) ∧ B s' = P b ∧ B t' ∈ lsph 0 R) ∧ F.len A s t + F.len B s' t' ≤ F.len P a b := by
  -- the case of a curve which leaves `Q_R`
  have key : ∀ (P : ℝ → Space d) (a b : ℝ), F.IsCurve P a b → F.len P a b ≠ ∞ → P a ∈ cbox 0 R → P b ∈ cbox 0 R → ¬ MapsTo P (Icc a b) (cbox 0 R) →
      ∃ (A : ℝ → Space d) (s t : ℝ) (B : ℝ → Space d) (s' t' : ℝ), (IsGeod F (cbox 0 (R + 1)) A s t ∧ MapsTo A (Icc s t) (cbox 0 R) ∧ A s = P a ∧ A t ∈ lsph 0 R) ∧
      (IsGeod F (cbox 0 (R + 1)) B s' t' ∧ MapsTo B (Icc s' t') (cbox 0 R) ∧ B s' = P b ∧ B t' ∈ lsph 0 R) ∧ F.len A s t + F.len B s' t' ≤ F.len P a b := by
    intro P a b hP hfin ha hb hm
    obtain ⟨t₀, ht₀, hout⟩ : ∃ t ∈ Icc a b, P t ∉ cbox 0 R := by simpa only [MapsTo, not_forall, exists_prop] using hm
    have hc0 := hc P a b hP hfin
    have hout' : P t₀ ∉ obox 0 R := fun h => hout (HigherDimLFPP.DGZ.obox_subset_cbox _ _ h)
    obtain ⟨t₁, ht₁, hm₁, hs₁⟩ := exists_exit ht₀.1 (hc0.mono (Icc_subset_Icc le_rfl ht₀.2)) ha hout'
    obtain ⟨t₂, ht₂, hm₂, hs₂⟩ := exists_exit_rev ht₀.2 (hc0.mono (Icc_subset_Icc ht₀.1 le_rfl)) hb hout'
    have h12 : t₁ ≤ t₂ := ht₁.2.trans ht₂.1
    have hC₁ : FinCurve F (cbox 0 R) P a t₁ := ⟨isCurve_sub hP le_rfl ht₁.1 (h12.trans ht₂.2), ne_top_of_le_ne_top hfin (len_mono F P le_rfl (h12.trans ht₂.2)), hm₁⟩
    have hC₂ : FinCurve F (cbox 0 R) P t₂ b := ⟨isCurve_sub hP (ht₁.1.trans h12) ht₂.2 le_rfl, ne_top_of_le_ne_top hfin (len_mono F P (ht₁.1.trans h12) le_rfl), hm₂⟩
    obtain ⟨A, s, t, h1, h2, h3, h4, h5⟩ := exists_half hF hc hC₁ hs₁
    obtain ⟨B, s', t', h1', h2', h3', h4', h5'⟩ := exists_half hF hc (Acv.finCurve_reverse hC₂) (by simpa using hs₂)
    refine ⟨A, s, t, B, s', t', ⟨h1, h2, h3, h4⟩, ⟨h1', h2', by simpa using h3', h4'⟩, ?_⟩
    rw [F.len_reverse P hC₂.curve.1] at h5'
    refine (add_le_add h5 h5').trans ?_
    rw [← F.len_add P (ht₁.1.trans h12) ht₂.2]
    exact add_le_add_left (len_mono F P le_rfl h12) _
  by_cases hm : MapsTo P (Icc a b) (cbox 0 R)
  · obtain ⟨G, s, t, h1, h2, h3, h4⟩ := exists_geod hF (isCompact_cbox 0 (R + 1)) (P := P) (a := a) (b := b) ⟨hP, hL, fun u hu => cbox_le (hm hu) (by linarith)⟩
    by_cases hG : MapsTo G (Icc s t) (cbox 0 R)
    · exact .inl ⟨G, s, t, h1, hG, h2, h3, h4⟩
    · obtain ⟨A, u, v, B, u', v', hA, hB, h⟩ := key G s t h1.curve h1.finite (h2 ▸ ha) (h3 ▸ hb) hG
      exact .inr ⟨A, u, v, B, u', v', h2 ▸ hA, h3 ▸ hB, h.trans h4⟩
  · exact .inr (key P a b hP hL ha hb hm)

/-! ### The lower bound -/

theorem lower_step (hJ : StJ1 d) {F D : ExtMetric (Space d)} (hF : IsLocallyRegular F) (hFc : EucCont F) (hD : EucCont D) {S : Finset ℕ} (hS : S.Nonempty) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ j ∈ S, Contact D 0 (4 ^ j) C)
    {R₀ R M u δ : ℝ} (hu : 0 ≤ u) (hδ : δ ≤ 1) (hR : R₀ ≤ R) (hS0 : ∀ j ∈ S, R₀ + 1 ≤ 4 ^ j) (hS1 : ∀ j ∈ S, 2 * 4 ^ j + 1 ≤ R) (hG : GeoPart F D R M (1 + u) δ)
    {x y : Space d} (hx : x ∈ cbox 0 R₀) (hy : y ∈ cbox 0 R₀) (hxy : F (x, y) < ENNReal.ofReal M) : ∃ x' ∈ cbox x δ, ∃ y' ∈ cbox y δ, D (x', y') ≤ ENNReal.ofReal ((1 + C / S.card) * ((1 + u) * M)) := by
  obtain ⟨P, a, b, hP, rfl, rfl, hl⟩ := NonposCharge.Proofs.exists_isCurve_len_lt hF.isLength hxy
  have hcs : 0 ≤ C / S.card := by positivity
  rcases exists_pieces hF hFc hP hl.ne_top (cbox_le hx hR) (cbox_le hy hR) with ⟨G, s, t, h1, h2, h3, h4, h5⟩ | ⟨A, s, t, B, s', t', ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, h⟩
  · obtain ⟨Q, s', t', q1, q2, q3, -, q5⟩ := hG G s t h1 h2 (h5.trans hl.le)
    refine ⟨Q s', h3 ▸ q2, Q t', h4 ▸ q3, ((D.le_len Q q1.1).trans q5).trans ?_⟩
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    calc _ ≤ 1 * (ENNReal.ofReal (1 + u) * ENNReal.ofReal M) := by rw [one_mul]; exact mul_le_mul_right (h5.trans hl.le) _
      _ ≤ _ := by gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hl' := h.trans hl.le
    obtain ⟨Q, σ, τ, q1, q2, q3, -, q5⟩ := hG A s t a1 a2 (le_self_add.trans hl')
    obtain ⟨Q', σ', τ', q1', q2', q3', -, q5'⟩ := hG B s' t' b1 b2 (le_add_self.trans hl')
    rw [a3] at q2
    rw [b3] at q2'
    refine ⟨Q σ, q2, Q' σ', q2', ?_⟩
    have arm : ∀ {Q : ℝ → Space d} {u v : ℝ} {p p' : Space d}, D.IsCurve Q u v → D.len Q u v ≠ ∞ → p ∈ cbox 0 R₀ → p' ∈ lsph 0 R → Q u ∈ cbox p δ → Q v ∈ cbox p' δ → ∀ j ∈ S, HasArm D 0 (4 ^ j) Q u v :=
      fun {Q u v p p'} hQ hQ' hp hp' h1 h2 j hj => hasArm hD 0 hQ hQ' (by positivity) ⟨u, left_mem_Icc.2 hQ.1, cbox_le (cbox_trans h1 hp) (by linarith [hS0 j hj])⟩
        ⟨v, right_mem_Icc.2 hQ.1, notMem_obox_of_near h2 hp'.2 (by linarith [hS1 j hj])⟩
    have f1 := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top a1.finite) q5
    have f2 := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top b1.finite) q5'
    refine (Acv.join_dist hJ hS hC hc (arm q1 f1 hx a4 q2 q3) (arm q1' f2 hy b4 q2' q3')).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right ((add_le_add q5 q5').trans ?_) _
    rw [← mul_add]
    exact mul_le_mul_right hl' _

/-- **lower bound**: `T_k`-geodesics have `D`-partners with factor `1+u` for every `u > 0`, and `S_∞` for `D` -/
theorem lower (hJ : StJ1 d) {D : LSCMetric (Space d)} {T : ℕ → ExtMetric (Space d)} (hT : ∀ n, IsLocallyRegular (T n)) (hTc : ∀ n, EucCont (T n)) (hc : EucCont D.toExtMetric) (hS : SInf D.toExtMetric) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (H : ∀ (R : ℕ) (M u : ℝ), 1 ≤ R → 0 < u → ∀ᶠ n in atTop, GeoPart (T n) D.toExtMetric R M (1 + u) (δ n))
    {x y : Space d} {xs ys : ℕ → Space d} (hx : Tendsto xs atTop (𝓝 x)) (hy : Tendsto ys atTop (𝓝 y)) : D (x, y) ≤ liminf (fun n => T n (xs n, ys n)) atTop := by
  by_contra! hcon
  obtain ⟨M, hM1, hM2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hcon
  obtain ⟨M', hM3, hM4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hM2
  have hMM : (M : ℝ) < M' := by exact_mod_cast hM3
  have hM0 : (0 : ℝ) ≤ M := NNReal.coe_nonneg M
  have hn : ∀ᶠ p in 𝓝 (x, y), (M' : ℝ≥0∞) < D p := D.2.2 (x, y) _ hM4
  obtain ⟨s, hs, hs1, hsM⟩ := Acv.exists_small hMM
  obtain ⟨r, hr, hrD⟩ : ∃ r : ℝ, 0 < r ∧ ∀ u ∈ cbox x r, ∀ v ∈ cbox y r, (M' : ℝ≥0∞) < D (u, v) := by
    by_contra! hno
    choose u hu v hv huv using fun n : ℕ => hno (1 / ((n : ℝ) + 1)) (by positivity)
    have h1 := (Acv.tendsto_of_cbox tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hu)).prodMk_nhds (Acv.tendsto_of_cbox tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hv))
    obtain ⟨n, h2⟩ := (h1.eventually hn).exists
    exact absurd h2 (not_lt.2 (huv n))
  obtain ⟨C, hC⟩ := hS
  set ρ : ℝ := min 1 (r / 2) with hρdef
  have hρ : 0 < ρ := lt_min one_pos (by linarith)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρδ : ρ ≤ r / 2 := min_le_right _ _
  set R₀ : ℝ := ‖x‖ + ‖y‖ + 1 with hR₀
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 / s)
  have hN0 : (0 : ℝ) < N := (div_nonneg (le_max_right _ _) hs.le).trans_lt hN
  obtain ⟨S, hcard, hSh⟩ := Acv.exists_shells hC R₀ N
  have hSne : S.Nonempty := Finset.card_pos.1 (by rw [hcard]; exact_mod_cast hN0)
  obtain ⟨R, hR⟩ := exists_nat_ge (R₀ + 1 + ∑ j ∈ S, 2 * (4 : ℝ) ^ j)
  have hsum : 0 ≤ ∑ j ∈ S, 2 * (4 : ℝ) ^ j := Finset.sum_nonneg fun _ _ => by positivity
  have hR0 : 1 ≤ R₀ := by linarith [norm_nonneg x, norm_nonneg y]
  have hR1 : 1 ≤ R := by exact_mod_cast (by linarith : (1 : ℝ) ≤ R)
  have hfr : ∃ᶠ n in atTop, T n (xs n, ys n) < M := frequently_lt_of_liminf_lt (by isBoundedDefault) hM1
  obtain ⟨n, hlt, hG, hδn, hxn, hyn⟩ := (hfr.and_eventually ((H R M s hR1 hs).and ((hδ.eventually (Iio_mem_nhds hρ)).and ((hx.eventually (Acv.cbox_mem_nhds x hρ)).and (hy.eventually (Acv.cbox_mem_nhds y hρ)))))).exists
  have hδn : δ n < ρ := hδn
  have hx0 : xs n ∈ cbox 0 R₀ := cbox_le (cbox_trans hxn (Acv.mem_cbox_norm x)) (by linarith [norm_nonneg y])
  have hy0 : ys n ∈ cbox 0 R₀ := cbox_le (cbox_trans hyn (Acv.mem_cbox_norm y)) (by linarith [norm_nonneg x])
  obtain ⟨u, hu, v, hv, huv⟩ := lower_step hJ (hT n) (hTc n) hc hSne (le_max_right C 0) (fun j hj => (hSh j hj).1.mono (le_max_left _ _)) (R₀ := R₀) (R := R) hs.le (hδn.le.trans hρ1)
    (by linarith) (fun j hj => (hSh j hj).2) (fun j hj => by linarith [Finset.single_le_sum (f := fun j => 2 * (4 : ℝ) ^ j) (fun _ _ => by positivity) hj]) hG hx0 hy0 (by rw [ENNReal.ofReal_coe_nnreal]; exact hlt)
  refine absurd (hrD u (cbox_le (cbox_trans hu hxn) (by linarith)) v (cbox_le (cbox_trans hv hyn) (by linarith))) (not_lt.2 (huv.trans ?_))
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hsM)
  have h1 : max C 0 / (S.card : ℝ) ≤ s := by
    rw [hcard, div_le_iff₀ hN0]
    have := (div_lt_iff₀ hs).1 hN
    linarith
  have h2 : (1 + max C 0 / (S.card : ℝ)) * ((1 + s) * M) ≤ (1 + s) * ((1 + s) * M) := by gcongr
  nlinarith

end AlmostSureLFPP.Prt
