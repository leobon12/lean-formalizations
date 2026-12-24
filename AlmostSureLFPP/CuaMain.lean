import AlmostSureLFPP.CuaStage
import AlmostSureLFPP.SkelC3

/-!
# Step CUa, part 5: `main : Skel.StCUa d`

From `F` (field `φ`) to `G` (field `φ + U`): stages `q = Q, …, 1`, all lengths are `F`-lengths; at the end the curve has no points of `X_1` except near its ends, so `len_G ≤ e^ψ len_F`.
From `G` to `F`: stages `q = 1, …, Q`; the weight is `e^ψ len_G` for what is left of the curve and `len_F` for the connectors; it controls `len_F` outside `X_{q+1}` after the stage `q`.
At last the curve is cut at the last exit from the cube about the first end and the first entrance into the cube about the second one.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Cua
open Skel Ort
variable {d : ℕ} {F : ExtMetric (Space d)} {P : ℝ → Space d} {a b : ℝ}

theorem eucCont_pathMet (ψ : ℝ) (φ : C(Space d, ℝ)) : EucCont (pathMet ψ φ) := fun P a b h _ => ((pathMet_isCurve_iff ψ φ P a b).1 h).2

/-! ### The radii -/

/-- the largest radius of a finite set, `0` if there is none -/
def top (R : Finset ℝ) : ℝ := if h : R.Nonempty then R.max' h else 0

theorem le_top {R : Finset ℝ} {r : ℝ} (h : r ∈ R) : r ≤ top R := by
  rw [top, dite_eq_left ⟨r, h⟩]; exact R.le_max' r h

theorem top_cases (R : Finset ℝ) : top R = 0 ∨ top R ∈ R := by
  by_cases h : R.Nonempty
  · right; rw [top, dite_eq_left h]; exact R.max'_mem h
  · left; rw [top, dite_eq_right h]

/-- the largest radii of the levels grow so fast that their sum is at most `100/99` times the last one -/
theorem sum_top {Rad : ℕ → Finset ℝ} (h0 : ∀ q, ∀ r ∈ Rad q, 0 < r) (h : ∀ q, ∀ r ∈ Rad q, ∀ q', q < q' → ∀ r' ∈ Rad q', 100 * r ≤ r') (n : ℕ) :
    ∀ m : ℝ, 0 ≤ m → (∀ q < n, top (Rad q) ≤ m) → ∑ q ∈ Finset.range n, top (Rad q) ≤ 100 / 99 * m := by
  induction n with
  | zero => intro m hm _; simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ n ih =>
    intro m hm hq
    rw [Finset.sum_range_succ]
    rcases top_cases (Rad n) with e | e
    · rw [e, add_zero]; exact ih m hm fun q hqn => hq q (hqn.trans (Nat.lt_succ_self n))
    · have h1 := h0 n _ e
      have h2 := ih (top (Rad n) / 100) (by positivity) fun q hqn => by
        rcases top_cases (Rad q) with e' | e'
        · rw [e']; positivity
        · linarith [h q _ e' n hqn _ e]
      linarith [hq n (Nat.lt_succ_self n)]

theorem top_nonneg {R : Finset ℝ} (h : ∀ r ∈ R, 0 < r) : 0 ≤ top R := by
  rcases top_cases R with e | e
  · exact e.ge
  · exact (h _ e).le

/-! ### The part between the ends -/

/-- a curve between two points at distance `> 10r` has a piece from the first cube of radius `3.2r` to the second which stays outside the interiors of both -/
theorem middle (hF : EucCont F) (hP : F.IsCurve P a b) (hL : F.len P a b ≠ ∞) {r : ℝ} (hr : 0 < r) (hab : 10 * r < sup (P a) (P b)) :
    ∃ s t, a ≤ s ∧ s ≤ t ∧ t ≤ b ∧ P s ∈ cbox (P a) (3.2 * r) ∧ P t ∈ cbox (P b) (3.2 * r) ∧ ∀ u ∈ Icc s t, P u ∉ obox (P a) (3.2 * r) ∧ P u ∉ obox (P b) (3.2 * r) := by
  have hr' : 0 < 3.2 * r := by positivity
  obtain ⟨s, _, h1, h2, h3, hA, h4⟩ := Fst.last_arm hF hP hL hr' (z := P a) (left_mem_Icc.2 hP.1) (fun i => by simpa using hr'.le)
    (by rw [Ort.mem_obox_iff (by positivity)]; linarith)
  have hsb := h2.trans h3
  have hs := hA.left.1
  have hs' := (mem_cbox_iff hr'.le).1 hs
  have hc := Bind.isCurve_reverse (Bind.isCurve_sub hP h1 hsb le_rfl)
  have hl : F.len (fun u => P (s + b - u)) s b ≠ ∞ := by rw [F.len_reverse P hsb]; exact ne_top_of_le_ne_top hL (Bind.len_mono F P h1 le_rfl)
  obtain ⟨w, _, g1, g2, g3, hB, g4⟩ := Fst.last_arm hF hc hl hr' (z := P b) (left_mem_Icc.2 hsb) (fun i => by simpa using hr'.le)
    (by rw [Ort.mem_obox_iff (by positivity)]; simp only [add_sub_cancel_right]; linarith [sup_triangle (P b) (P s) (P a), Ort.sup_comm (P b) (P s)])
  have hwb := g2.trans g3
  refine ⟨s, s + b - w, h1, by linarith, by linarith, hs, hB.left.1, fun u hu => ⟨h4 u ⟨hu.1, by linarith [hu.2]⟩, ?_⟩⟩
  have := g4 (s + b - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  simpa using this

/-! ### All stages -/

section Stages
variable {Λ R rm : ℝ} {Q : ℕ} {X : ℕ → Set (Space d)} {Rad : ℕ → Finset ℝ} {N : ℕ → ℕ}

/-- the hypotheses of `StCUa` which do not contain `φ`, `U` -/
structure Hyp (F : ExtMetric (Space d)) (Λ R rm : ℝ) (Q : ℕ) (X : ℕ → Set (Space d)) (Rad : ℕ → Finset ℝ) (N : ℕ → ℕ) : Prop where
  Λ0 : 0 ≤ Λ
  rm0 : 0 < rm
  anti : ∀ q, X (q + 1) ⊆ X q
  rad : ∀ q, ∀ r ∈ Rad q, 0 < r ∧ r ≤ rm ∧ ∀ q', q ≤ q' → ∀ r' ∈ Rad q', (q < q' ∨ r < r') → 100 * r ≤ r'
  N0 : ∀ q, 0 < N q
  good : ∀ q ∈ Finset.Icc 1 Q, ∀ x ∈ cbox 0 (R + 8 * rm), x ∈ X q → x ∉ X (q + 1) → ∃ S ⊆ Rad q, N q ≤ S.card ∧ ∀ r ∈ S, ∃ z ∈ cbox x (r / 20), Contact F z r Λ ∧ ∀ y ∈ X q, y ∈ cbox z (7 * r) → y ∈ obox z (r / 4)

/-- the error after the stages in `T` -/
def err (Rad : ℕ → Finset ℝ) (T : Finset ℕ) : ℝ := ∑ q ∈ T, 3 * top (Rad q)

/-- the factor of the stage `q` -/
def fac (Λ : ℝ) (N : ℕ → ℕ) (q : ℕ) : ℝ := 1 + 2 * (Λ + 1) / N q

theorem fac_nonneg (h : 0 ≤ Λ) (q : ℕ) : 0 ≤ fac Λ N q := by unfold fac; positivity

theorem Hyp.err_le (h : Hyp F Λ R rm Q X Rad N) (T : Finset ℕ) : err Rad T ≤ 3.1 * rm := by
  obtain ⟨n, hn⟩ : ∃ n, T ⊆ Finset.range n := ⟨T.sup id + 1, Finset.subset_range_sup_succ T⟩
  have h0 : ∀ q, ∀ r ∈ Rad q, 0 < r := fun q r hr => (h.rad q r hr).1
  have h1 := sum_top h0 (fun q r hr q' hq r' hr' => (h.rad q r hr).2.2 q' hq.le r' hr' (Or.inl hq)) n rm h.rm0.le fun q _ => by
    rcases top_cases (Rad q) with e | e
    · rw [e]; exact h.rm0.le
    · exact (h.rad q _ e).2.1
  have h2 : ∑ q ∈ T, top (Rad q) ≤ ∑ q ∈ Finset.range n, top (Rad q) := Finset.sum_le_sum_of_subset_of_nonneg hn fun q _ _ => top_nonneg (h0 q)
  rw [err, ← Finset.mul_sum]
  linarith [h.rm0]

/-- one more stage -/
theorem Hyp.next (h : Hyp F Λ R rm Q X Rad N) (hF : EucCont F) (hP : tr P a b ⊆ cbox 0 R) {T : Finset ℕ} {q : ℕ} (hq : q ∈ Finset.Icc 1 Q) (hqT : q ∉ T) {Z Y : Set (Space d)} (hY : Y ⊆ X q) {L : ℝ≥0∞}
    (hs : St F P a b (err Rad T) Z Y (ENNReal.ofReal (∏ q ∈ T, fac Λ N q) * L)) :
    St F P a b (err Rad (insert q T)) (X q ∩ ((X (q + 1))ᶜ ∪ Z)) (Y ∩ X (q + 1)) (ENNReal.ofReal (∏ q ∈ insert q T, fac Λ N q) * L) := by
  have h1 := stage hF hs hY (top_nonneg fun r hr => (h.rad q r hr).1) h.Λ0 (R := Rad q) (fun r hr => ⟨(h.rad q r hr).1, le_top hr⟩)
    (fun r hr r' hr' hlt => (h.rad q r hr).2.2 q le_rfl r' hr' (Or.inr hlt)) (h.N0 q) (X' := X (q + 1)) fun x hx => h.good q hq x ?_
  · rw [err, Finset.sum_insert hqT, Finset.prod_insert hqT, ENNReal.ofReal_mul (fac_nonneg h.Λ0 q), mul_assoc, add_comm]
    exact h1
  · obtain ⟨y, hy, hxy⟩ := hx
    exact Fst.cbox_tri hxy (hP hy) (by linarith [h.err_le T, h.rm0])

/-- downwards: no weight outside `F` -/
theorem Hyp.down (h : Hyp F Λ R rm Q X Rad N) (hF : EucCont F) (hP : tr P a b ⊆ cbox 0 R) {L : ℝ≥0∞} (hs : St F P a b 0 (X (Q + 1)) ∅ L) :
    ∀ n m : ℕ, m + n = Q → St F P a b (err Rad (Finset.Icc (m + 1) Q)) (X (m + 1)) ∅ (ENNReal.ofReal (∏ q ∈ Finset.Icc (m + 1) Q, fac Λ N q) * L) := by
  intro n
  induction n with
  | zero =>
    rintro m rfl
    rw [add_zero, Finset.Icc_eq_empty (by omega), err]
    simpa using hs
  | succ n ih =>
    intro m hm
    have h1 := h.next hF hP (q := m + 1) (Finset.mem_Icc.2 (by omega)) (by simp) (empty_subset _) (ih (m + 1) (by omega))
    rw [show insert (m + 1) (Finset.Icc (m + 1 + 1) Q) = Finset.Icc (m + 1) Q by ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega, compl_union_self, inter_univ, empty_inter] at h1
    exact h1

/-- upwards -/
theorem Hyp.up (h : Hyp F Λ R rm Q X Rad N) (hF : EucCont F) (hP : tr P a b ⊆ cbox 0 R) {L : ℝ≥0∞} (hs : St F P a b 0 ∅ (X 1) L) :
    ∀ n ≤ Q, ∃ Z, St F P a b (err Rad (Finset.Icc 1 n)) Z (X (n + 1)) (ENNReal.ofReal (∏ q ∈ Finset.Icc 1 n, fac Λ N q) * L) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨∅, ?_⟩
    rw [Finset.Icc_eq_empty (by omega), err]
    simpa using hs
  | succ n ih =>
    intro hn
    obtain ⟨Z, hZ⟩ := ih (by omega)
    have h1 := h.next hF hP (q := n + 1) (Finset.mem_Icc.2 (by omega)) (by simp) Subset.rfl hZ
    rw [show insert (n + 1) (Finset.Icc 1 n) = Finset.Icc 1 (n + 1) by ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega, inter_eq_self_of_subset_right (h.anti (n + 1))] at h1
    exact ⟨_, h1⟩

end Stages

/-- the end: from the last state to a partner for the metric `E` -/
theorem finish {E : ExtMetric (Space d)} (hF : EucCont F) {ψ σ rm : ℝ} (hrm : 0 < rm) (hσ : σ ≤ 3.1 * rm) {Z : Set (Space d)} {c c' : ℝ≥0∞} (hs : St F P a b σ Z ∅ c) (hab : P b ∉ cbox (P a) (10 * rm))
    (hE : ∀ (P' : ℝ → Space d) (s t : ℝ), F.IsCurve P' s t → F.len P' s t ≠ ∞ → (∀ u ∈ Icc s t, P' u ∉ Z) → E.IsCurve P' s t ∧ E.len P' s t ≤ ENNReal.ofReal ψ * F.len P' s t) (hc : ENNReal.ofReal ψ * c ≤ c') :
    Partner E P a b (10 * rm) c' := by
  obtain ⟨P', μ, hP, hL, ha, hb, hμ, hc1, htr, hZ, hdom⟩ := hs
  rw [mem_cbox_iff (by positivity), not_le] at hab
  obtain ⟨s, t, h1, h2, h3, h4, h5, h6⟩ := middle hF hP hL hrm (by rw [ha, hb]; exact hab)
  rw [ha] at h4
  rw [hb] at h5
  have h6' : ∀ u ∈ Icc s t, P' u ∉ Near (P a) (P b) σ := fun u hu hn => by
    obtain ⟨g1, g2⟩ := h6 u hu
    rw [ha] at g1
    rw [hb] at g2
    rcases hn with hn | hn
    · exact g1 fun i => (hn i).trans_lt (by linarith)
    · exact g2 fun i => (hn i).trans_lt (by linarith)
  have hsub : ∀ u ∈ Icc s t, P' u ∈ tr P' a b := fun u hu => mem_image_of_mem _ ⟨h1.trans hu.1, hu.2.trans h3⟩
  obtain ⟨g1, g2⟩ := hE P' s t (Bind.isCurve_sub hP h1 h2 h3) (ne_top_of_le_ne_top hL (Bind.len_mono F P' h1 h3)) fun u hu hu' => h6' u hu (hZ _ (hsub u hu) hu')
  have h7 : F.len P' s t ≤ c := by
    refine (len_le_lam (B := tr P' s t) h1 h2 h3 fun u hu => mem_image_of_mem _ hu).trans ((hdom _ ?_).trans ((hμ.mono (subset_univ _)).trans hc1))
    rw [empty_union]
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    exact h6' u hu
  refine ⟨P', s, t, g1, fun i => (h4 i).trans (by linarith), fun i => (h5 i).trans (by linarith), ?_, g2.trans ((mul_le_mul_right h7 _).trans hc)⟩
  rintro _ ⟨u, hu, rfl⟩
  exact nb_mono (by linarith) Subset.rfl (htr (hsub u hu))

/-- if the ends are close together, the constant curve is a partner -/
theorem partner_const {E : ExtMetric (Space d)} (hE : ∀ x : Space d, E.IsCurve (fun _ => x) 0 0) {δ : ℝ} (hδ : 0 ≤ δ) (hab : a ≤ b) (h : P b ∈ cbox (P a) δ) (c : ℝ≥0∞) : Partner E P a b δ c := by
  refine ⟨fun _ => P a, 0, 0, hE _, fun i => by simpa using hδ, Fst.cbox_comm h, ?_, by simp⟩
  rintro _ ⟨u, -, rfl⟩
  exact self_subset_nb hδ _ (mem_image_of_mem P (left_mem_Icc.2 hab))

theorem main : Skel.StCUa d := by
  intro ψ Λ R rm hψ hΛ hrm φ U Q X Rad N hX hU hXQ hRad hN hgood C M
  set F := pathMet ψ φ with hFd
  set G := pathMet ψ (φ + U) with hGd
  have hF : EucCont F := eucCont_pathMet ψ φ
  have hG : EucCont G := eucCont_pathMet ψ (φ + U)
  have H : Hyp F Λ R rm Q X Rad N := ⟨hΛ, hrm, hX, hRad, hN, hgood⟩
  have hU1 : ∀ x, x ∉ X 1 → |U x| ≤ 1 := fun x hx => not_lt.1 fun h => hx (hU h)
  have hprod : 0 ≤ ∏ q ∈ Finset.Icc 1 Q, fac Λ N q := Finset.prod_nonneg fun q _ => fac_nonneg hΛ q
  have hC : ENNReal.ofReal C = ENNReal.ofReal (Real.exp ψ) * ENNReal.ofReal (∏ q ∈ Finset.Icc 1 Q, fac Λ N q) := ENNReal.ofReal_mul (Real.exp_pos ψ).le
  have hconst : ∀ (f : C(Space d, ℝ)) (x : Space d), (pathMet ψ f).IsCurve (fun _ => x) 0 0 := fun f x => ⟨le_rfl, continuousOn_const⟩
  -- the lengths for the two fields on a curve outside `X 1`
  have cFG : ∀ (P : ℝ → Space d) (s t : ℝ), ContinuousOn P (Icc s t) → (∀ u ∈ Icc s t, P u ∉ X 1) → G.len P s t ≤ ENNReal.ofReal (Real.exp ψ) * F.len P s t := fun P s t hP h =>
    len_add_le hψ.le φ U hP fun u hu => (abs_le.1 (hU1 _ (h u hu))).2
  have cGF : ∀ (P : ℝ → Space d) (s t : ℝ), ContinuousOn P (Icc s t) → (∀ u ∈ Icc s t, P u ∉ X 1) → F.len P s t ≤ ENNReal.ofReal (Real.exp ψ) * G.len P s t := fun P s t hP h => by
    have h1 := len_add_le hψ.le (φ + U) (-U) hP fun u hu => by simpa using neg_le.1 (abs_le.1 (hU1 _ (h u hu))).1
    rwa [add_neg_cancel_right] at h1
  constructor
  · intro P a b hP _
    have hcP := hF P a b hP.curve hP.finite
    by_cases hab : P b ∈ cbox (P a) (10 * rm)
    · exact partner_const (hconst _) (by positivity) hP.curve.1 hab _
    have hs : St F P a b 0 (X (Q + 1)) ∅ (F.len P a b) := ⟨P, fun B => lam F P a b B, hP.curve, hP.finite, rfl, rfl, supAdd_lam, lam_le_len hP.curve.1, self_subset_nb le_rfl _, fun p _ hp => by simp [hXQ] at hp, fun _ _ => le_rfl⟩
    have h1 := H.down hF (mapsTo_iff_image_subset.1 hP.mapsTo) hs Q 0 (zero_add Q)
    refine finish (ψ := Real.exp ψ) hF hrm (H.err_le _) h1 hab (fun P' s t g1 g2 g3 => ?_) (by rw [hC, mul_assoc, zero_add])
    have g4 := hF P' s t g1 g2
    exact ⟨(pathMet_isCurve_iff ψ (φ + U) P' s t).2 ⟨g1.1, g4⟩, cFG P' s t g4 g3⟩
  · intro P a b hP _
    have hcP := hG P a b hP.curve hP.finite
    by_cases hab : P b ∈ cbox (P a) (10 * rm)
    · exact partner_const (hconst _) (by positivity) hP.curve.1 hab _
    have hPF : F.IsCurve P a b := (pathMet_isCurve_iff ψ φ P a b).2 ⟨hP.curve.1, hcP⟩
    have hLF : F.len P a b ≠ ∞ := (pathMet_len_ne_top ψ φ hP.curve.1 hcP).2 ((pathMet_len_ne_top ψ (φ + U) hP.curve.1 hcP).1 hP.finite)
    have hs : St F P a b 0 ∅ (X 1) (ENNReal.ofReal (Real.exp ψ) * G.len P a b) := by
      refine ⟨P, fun B => ENNReal.ofReal (Real.exp ψ) * lam G P a b B, hPF, hLF, rfl, rfl, fun B₁ B₂ h => ?_, mul_le_mul_right (lam_le_len hP.curve.1) _, self_subset_nb le_rfl _, fun p _ hp => absurd hp (notMem_empty p), fun B hB => ?_⟩
      · rw [← mul_add]; exact mul_le_mul_right (lam_add h) _
      · exact lam_cmp fun s t h1 h2 h3 h4 => cGF P s t (hcP.mono (Icc_subset_Icc h1 h3)) fun u hu hu' => disjoint_left.1 hB (h4 hu) (Or.inl hu')
    obtain ⟨Z, h1⟩ := H.up hF (mapsTo_iff_image_subset.1 hP.mapsTo) hs Q le_rfl
    rw [hXQ] at h1
    refine finish (ψ := 1) hF hrm (H.err_le _) h1 hab (fun P' s t g1 _ _ => ⟨g1, by simp⟩) (le_of_eq ?_)
    rw [hC, ENNReal.ofReal_one, one_mul]; ring

end AlmostSureLFPP.Cua
