import AlmostSureLFPP.SkelJ1
import NonposCharge.Proofs.S11BindBasic

/-!
# Step J1: joining through `N` shells, and the chain of linked curves

* `sum_len_le`: the lengths of the parts of a curve over disjoint time intervals add up to at most its length.
* `main_a : Skel.StJ1 d`: the arms of one curve in shells with disjoint buffers use disjoint time intervals, so one of the `N` shells has at most `1/N` of the sum of the arm lengths.
* `main_b : Skel.StJ1c d`: the internal distance in `U ∪ ⋃ P_i` from the start of `P_0` to any point of `P_n` is at most the sum of the lengths and of the joining costs up to `n`; then a curve is chosen.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open NonposCharge.Proofs.Bind (intDist_triangle isCurve_sub len_mono intDist_le_len_sub)
open HigherDimLFPP.DGZ (cbox obox)
open LQGMetric.MetricGeometry
open scoped ENNReal

namespace AlmostSureLFPP.Jon
variable {d : ℕ}

/-! ### Parts of a curve -/

/-- Disjoint time intervals: the sum of the lengths is at most the length. -/
theorem sum_len_le (F : ExtMetric (Space d)) (P : ℝ → Space d) {ι : Type*} [DecidableEq ι] (s t : ι → ℝ) (a : ℝ) (S : Finset ι) :
    ∀ b, a ≤ b → (∀ i ∈ S, a ≤ s i ∧ s i ≤ t i ∧ t i ≤ b) → (∀ i ∈ S, ∀ k ∈ S, i ≠ k → Disjoint (Icc (s i) (t i)) (Icc (s k) (t k))) →
      ∑ i ∈ S, F.len P (s i) (t i) ≤ F.len P a b := by
  induction S using Finset.induction_on_max_value s with
  | empty => intro b _ _ _; simp
  | insert i S hi hmax ih =>
    intro b _ h hd
    obtain ⟨h1, h2, h3⟩ := h i (Finset.mem_insert_self _ _)
    have h4 : ∑ k ∈ S, F.len P (s k) (t k) ≤ F.len P a (s i) := by
      refine ih _ h1 (fun k hk => ?_) fun k hk l hl => hd k (Finset.mem_insert_of_mem hk) l (Finset.mem_insert_of_mem hl)
      obtain ⟨g1, g2, -⟩ := h k (Finset.mem_insert_of_mem hk)
      refine ⟨g1, g2, le_of_not_gt fun hlt => ?_⟩
      exact disjoint_left.1 (hd k (Finset.mem_insert_of_mem hk) i (Finset.mem_insert_self _ _) fun e => hi (e ▸ hk)) ⟨hmax k hk, hlt.le⟩ ⟨le_rfl, h2⟩
    rw [Finset.sum_insert hi, add_comm]
    exact (add_le_add_left h4 _).trans ((F.len_add P h1 h2).le.trans (len_mono F P le_rfl h3))

/-- The part of a curve which contains an arm, read in the right direction. -/
theorem HasArm.exists_arm {F : ExtMetric (Space d)} {z : Space d} {r : ℝ} {P : ℝ → Space d} {a b : ℝ} (h : HasArm F z r P a b) :
    ∃ (s t : ℝ) (P' : ℝ → Space d), a ≤ s ∧ s ≤ t ∧ t ≤ b ∧ IsArm F z r P' s t ∧ tr P' s t = tr P s t ∧ F.len P' s t = F.len P s t := by
  obtain ⟨s, t, h1, h2, h3, h4 | h4⟩ := h
  · exact ⟨s, t, P, h1, h2, h3, h4, rfl, rfl⟩
  · refine ⟨s, t, _, h1, h2, h3, h4, ?_, F.len_reverse P h2⟩
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨s + t - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨s + t - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by simp⟩

/-- The arms of one curve in shells with disjoint buffers have total length at most the length of the curve. -/
theorem exists_arms {F : ExtMetric (Space d)} {N : ℕ} (hN : 0 < N) {z : Fin N → Space d} {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    (hd : Pairwise fun i k => Disjoint (buf (z i) (r i)) (buf (z k) (r k))) {P : ℝ → Space d} {a b : ℝ} (h : ∀ i, HasArm F (z i) (r i) P a b) :
    ∃ (s t : Fin N → ℝ) (P' : Fin N → ℝ → Space d), (∀ i, IsArm F (z i) (r i) (P' i) (s i) (t i) ∧ tr (P' i) (s i) (t i) ⊆ tr P a b) ∧
      ∑ i, F.len (P' i) (s i) (t i) ≤ F.len P a b := by
  choose s t P' h1 h2 h3 h4 h5 h6 using fun i => HasArm.exists_arm (h i)
  refine ⟨s, t, P', fun i => ⟨h4 i, (h5 i).le.trans (image_mono (Icc_subset_Icc (h1 i) (h3 i)))⟩, ?_⟩
  simp_rw [h6]
  refine sum_len_le F P s t a _ b ((h1 ⟨0, hN⟩).trans ((h2 _).trans (h3 _))) (fun i _ => ⟨h1 i, h2 i, h3 i⟩) fun i _ k _ hik => ?_
  have hm : ∀ i, ∀ u ∈ Icc (s i) (t i), P u ∈ buf (z i) (r i) := fun i u hu => by
    obtain ⟨v, hv, e⟩ := (h5 i).ge (mem_image_of_mem P hu)
    exact shl_subset_buf _ (hr i) (e ▸ (h4 i).mapsTo hv)
  exact disjoint_left.2 fun u hu hu' => disjoint_left.1 (hd hik) (hm i u hu) (hm k u hu')

/-! ### J1 -/

theorem main_a : Skel.StJ1 d := by
  intro F G N z r κ C K ρ hN hC hr hκ hd hM P a b A a' b' hP hA
  obtain ⟨s, t, P', hP1, hP2⟩ := exists_arms hN hr hd hP
  obtain ⟨s', t', A', hA1, hA2⟩ := exists_arms hN hr hd hA
  set T : ℝ≥0∞ := G.len A a' b' + ENNReal.ofReal K * F.len P a b with hT
  have hsum : ∑ i, (G.len (A' i) (s' i) (t' i) + ENNReal.ofReal K * F.len (P' i) (s i) (t i)) ≤ ∑ _i : Fin N, T / N := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_div_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top N)]
    exact add_le_add hA2 (by gcongr)
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨i, hi⟩ : ∃ i, G.len (A' i) (s' i) (t' i) + ENNReal.ofReal K * F.len (P' i) (s i) (t i) ≤ T / N := by
    by_contra! hcon
    exact absurd hsum (not_le.2 (ENNReal.sum_lt_sum_of_nonempty hne fun i _ => hcon i))
  refine ⟨i, ?_⟩
  calc intSetDist G (buf (z i) (r i)) (tr A a' b') (nb ρ (tr P a b))
      ≤ intSetDist G (buf (z i) (r i)) (tr (A' i) (s' i) (t' i)) (nb ρ (tr (P' i) (s i) (t i))) :=
        (intSetDist_mono_left _ _ _ (hA1 i).2).trans (intSetDist_mono_right _ _ _ (nb_mono le_rfl (hP1 i).2))
    _ ≤ ENNReal.ofReal C * (G.len (A' i) (s' i) (t' i) + ENNReal.ofReal (κ i) * F.len (P' i) (s i) (t i)) := hM i _ _ _ _ _ _ (hP1 i).1 (hA1 i).1
    _ ≤ ENNReal.ofReal C * (G.len (A' i) (s' i) (t' i) + ENNReal.ofReal K * F.len (P' i) (s i) (t i)) := by gcongr; exact hκ i
    _ ≤ ENNReal.ofReal C * (T / N) := by gcongr
    _ = ENNReal.ofReal (C / N) * T := by
        rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hN), ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring

/-! ### The chain -/

theorem nb_zero (A : Set (Space d)) : nb 0 A = A := by
  refine Subset.antisymm ?_ (self_subset_nb le_rfl A)
  rintro x ⟨y, hy, h⟩
  have : x = y := by ext i; exact sub_eq_zero.1 (abs_nonpos_iff.1 (h i))
  exact this ▸ hy

theorem intSetDist_anti (G : ExtMetric (Space d)) {U V : Set (Space d)} (h : U ⊆ V) (A B : Set (Space d)) : intSetDist G V A B ≤ intSetDist G U A B :=
  iInf₂_mono fun _ _ => iInf₂_mono fun _ _ => NonposCharge.Proofs.intDist_anti G h _ _

/-- Linked curves are joined in `U` at cost `≤ (C/N)·(sum of the lengths)`. -/
theorem linked_dist {G : ExtMetric (Space d)} {C : ℝ} {N : ℕ} {U : Set (Space d)} {P Q : ℝ → Space d} {a b a' b' : ℝ} (hN : 0 < N) (hC : 0 ≤ C)
    (h : Linked G C N U P a b Q a' b') : intSetDist G U (tr P a b) (tr Q a' b') ≤ ENNReal.ofReal (C / N) * (G.len P a b + G.len Q a' b') := by
  obtain ⟨z, r, h1, h2⟩ := h
  obtain ⟨i, hi⟩ := main_a G G N z r (fun _ => 1) C 1 0 hN hC (fun i => (h1 i).1) (fun _ => le_rfl) h2 (fun i => (h1 i).2.2.1.mixed le_rfl)
    Q a' b' P a b (fun i => (h1 i).2.2.2.2) (fun i => (h1 i).2.2.2.1)
  rw [nb_zero, ENNReal.ofReal_one, one_mul] at hi
  exact (intSetDist_anti G (h1 i).2.1 _ _).trans hi

/-- One more curve: from the points of `A` to the points of `Q` through the joint. -/
theorem step_dist {G : ExtMetric (Space d)} {V A : Set (Space d)} {Q : ℝ → Space d} {a b : ℝ} {p : Space d} {S J : ℝ≥0∞} (hQ : G.IsCurve Q a b) (hV : tr Q a b ⊆ V)
    (hS : ∀ x ∈ A, intDist G V p x ≤ S) (hJ : intSetDist G V A (tr Q a b) ≤ J) : ∀ y ∈ tr Q a b, intDist G V p y ≤ S + J + G.len Q a b := by
  rintro _ ⟨t, ht, rfl⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  have hJf : J ≠ ∞ := fun e => by simp [e] at hfin
  have hlt : intSetDist G V A (tr Q a b) < J + ε := hJ.trans_lt (ENNReal.lt_add_right hJf (by exact_mod_cast hε.ne'))
  simp only [intSetDist, iInf_lt_iff] at hlt
  obtain ⟨x, hx, _, ⟨u, hu, rfl⟩, hxy⟩ := hlt
  calc intDist G V p (Q t) ≤ intDist G V p x + (intDist G V x (Q u) + intDist G V (Q u) (Q t)) :=
        (intDist_triangle _ _ _ x _).trans (add_le_add_right (intDist_triangle _ _ _ _ _) _)
    _ ≤ S + ((J + ε) + G.len Q a b) := add_le_add (hS x hx) (add_le_add hxy.le (intDist_le_len_sub hQ (mapsTo_iff_image_subset.2 hV) hu ht))
    _ = S + J + G.len Q a b + ε := by ring

/-- Below a bound larger than the internal distance there is a curve. -/
theorem exists_curve {G : ExtMetric (Space d)} {V : Set (Space d)} {x y : Space d} {c : ℝ≥0∞} (h : intDist G V x y < c) :
    ∃ (Q : ℝ → Space d) (s t : ℝ), G.IsCurve Q s t ∧ Q s = x ∧ Q t = y ∧ tr Q s t ⊆ V ∧ G.len Q s t < c := by
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 h
  refine ⟨G.val ∘ γ.1.extend, 0, 1, ⟨zero_le_one, γ.1.continuous_extend.continuousOn⟩, congrArg G.val γ.1.extend_zero, congrArg G.val γ.1.extend_one, ?_, hγ⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨z, hz, hzt⟩ := γ.2 ⟨t, ht⟩
  change G.val (γ.1.extend t) ∈ V
  rw [γ.1.extend_apply ht, ← hzt]
  exact hz

theorem main_b : Skel.StJ1c d := by
  intro G C η N m U P a b hN hC hη hP hL
  set V : Set (Space d) := U ∪ ⋃ i ∈ Finset.range (m + 1), tr (P i) (a i) (b i) with hVdef
  have hV : ∀ i ≤ m, tr (P i) (a i) (b i) ⊆ V := fun i hi =>
    (subset_biUnion_of_mem (u := fun i => tr (P i) (a i) (b i)) (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))).trans subset_union_right
  set L : ℕ → ℝ≥0∞ := fun i => G.len (P i) (a i) (b i) with hLdef
  set e : ℝ≥0∞ := ENNReal.ofReal (C / N) with he
  have key : ∀ n ≤ m, ∀ y ∈ tr (P n) (a n) (b n), intDist G V (P 0 (a 0)) y ≤ ∑ i ∈ Finset.range (n + 1), L i + ∑ i ∈ Finset.range n, e * (L i + L (i + 1)) := by
    intro n
    induction n with
    | zero =>
      rintro - _ ⟨t, ht, rfl⟩
      have h0 := (hP 0 (Nat.zero_le _)).1
      simpa using intDist_le_len_sub h0 (mapsTo_iff_image_subset.2 (hV 0 (Nat.zero_le _))) (left_mem_Icc.2 h0.1) ht
    | succ n ih =>
      intro hn y hy
      refine (step_dist (hP _ hn).1 (hV _ hn) (ih (Nat.le_of_succ_le hn)) ((intSetDist_anti G subset_union_left _ _).trans (linked_dist hN hC (hL n hn))) y hy).trans (le_of_eq ?_)
      rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ (fun i => e * (L i + L (i + 1))) n]
      ring
  have hm := (hP m le_rfl).1
  set M : ℝ≥0∞ := ∑ i ∈ Finset.range (m + 1), L i with hMs
  have hfin : M ≠ ∞ := ENNReal.sum_ne_top.2 fun i hi => (hP i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).2
  have hj : ∑ i ∈ Finset.range m, e * (L i + L (i + 1)) ≤ e * (M + M) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_right (add_le_add ?_ ?_) _
    · rw [hMs, Finset.sum_range_succ]; exact le_self_add
    · rw [hMs, Finset.sum_range_succ']; exact le_self_add
  have hcn : 0 ≤ C / N := by positivity
  have hb : M + e * (M + M) = ENNReal.ofReal (1 + 2 * C / N) * M := by
    have : (1 : ℝ) + 2 * C / N = 1 + (C / N + C / N) := by ring
    rw [this, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_add hcn hcn, ENNReal.ofReal_one]; ring
  have hlt : intDist G V (P 0 (a 0)) (P m (b m)) < ENNReal.ofReal (1 + 2 * C / N) * M + ENNReal.ofReal η :=
    ((key m le_rfl _ (mem_image_of_mem _ (right_mem_Icc.2 hm.1))).trans ((add_le_add_right hj _).trans hb.le)).trans_lt
      (ENNReal.lt_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (ENNReal.ofReal_pos.2 hη).ne')
  obtain ⟨Q, s, t, h1, h2, h3, h4, h5⟩ := exists_curve hlt
  exact ⟨Q, s, t, h1, h2, h3, h4, h5.le⟩

end AlmostSureLFPP.Jon
