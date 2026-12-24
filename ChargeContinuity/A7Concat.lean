import StrongConfluence.TktLocal
import StrongConfluence.TktWeight

/-!
# `StA7`, part 1: concatenation of arcs, finite and infinite (every `d`)

`Tkt.IsArc D S P L`: `P : [0,L] → S` is a path of finite length `L`, parametrized by `D`-length. `Tkt.Reg D`: `D` is a locally regular metric (`A7Reg.lean` gives it for the metrics of Definition 1.1).

* `IsArc.append`: two arcs one after the other; `IsArc.replace`: a piece of an arc is replaced by another arc.
* `exists_concat`: arcs `P 0, P 1, …` with summable lengths, each starting where the one before ends. If the junctions converge to `x` in `ℝ^d`, then all of them together with the point `x` are one arc. It ends at `x`, its length is
  EQUAL to the sum, its image is the union of the images and `{x}`, and it runs through `P n` at the times from `l 0 + … + l (n-1)` on. Nothing is asked about the diameters: they tend to `0` by local regularity (`tendsto_piece`).
* `len_eq_tsum`: the length for any other metric `E` for which the arc is continuous (for instance `E = w·D`: `len_weylMet_concat`) is also the sum over the pieces.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry StrongConfluence
open StrongConfluence.Tkt (Reg IsArc)
open scoped ENNReal

namespace ChargeContinuity.A7
variable {d : ℕ} {D E : ExtMetric (Space d)} {S T : Set (Space d)} {P Q : ℝ → Space d} {L M a b : ℝ} {x : Space d}

/-! ### Lengths -/

/-- Lengths depend on the values on the interval only. -/
theorem len_congr {α : Type*} {D : ExtMetric α} {P Q : ℝ → α} {a b : ℝ} (h : EqOn P Q (Icc a b)) : D.len P a b = D.len Q a b :=
  eVariationOn.eq_of_eqOn fun _ ht => congrArg D.pt (h ht)

theorem unitSpeed_iff {X : Type*} [PseudoEMetricSpace X] {F : ℝ → X} {a b : ℝ} :
    HasUnitSpeedOn F (Icc a b) ↔ ∀ s t, a ≤ s → s ≤ t → t ≤ b → curveLength F s t = ENNReal.ofReal (t - s) := by
  have hi : ∀ s t, a ≤ s → t ≤ b → Icc a b ∩ Icc s t = Icc s t := fun s t hs ht => inter_eq_right.2 (Icc_subset_Icc hs ht)
  rw [HasUnitSpeedOn, hasConstantSpeedOnWith_iff_ordered]
  constructor
  · intro h s t hs hst ht
    have h1 := h ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst
    rwa [hi s t hs ht, NNReal.coe_one, one_mul] at h1
  · intro h s hs t ht hst
    rw [hi s t hs.1 ht.2, NNReal.coe_one, one_mul]
    exact h s t hs.1 hst ht.2

/-- Shift of the clock. -/
theorem len_shift {α : Type*} (D : ExtMetric α) (P : ℝ → α) (c a b : ℝ) : D.len (fun t => P (c + t)) a b = D.len P (c + a) (c + b) := by
  change eVariationOn ((D.pt ∘ P) ∘ (c + ·)) (Icc a b) = eVariationOn (D.pt ∘ P) (Icc (c + a) (c + b))
  rw [eVariationOn.comp_eq_of_monotoneOn _ _ fun _ _ _ _ h => add_le_add_right h c, image_const_add_Icc]

/-- **The length up to `b` is the limit of the lengths up to `s n → b`**, for a curve which is continuous for the metric. The length may be infinite. -/
theorem tendsto_len {α : Type*} {D : ExtMetric α} {P : ℝ → α} {a b : ℝ} (hP : D.IsCurve P a b) {s : ℕ → ℝ} (hs : ∀ n, s n ∈ Icc a b) (hlim : Tendsto s atTop (𝓝 b)) :
    Tendsto (fun n => D.len P a (s n)) atTop (𝓝 (D.len P a b)) := by
  have hle : ∀ n, D.len P a (s n) ≤ D.len P a b := fun n => eVariationOn.mono _ (Icc_subset_Icc le_rfl (hs n).2)
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => Eventually.of_forall fun n => (hle n).trans_lt hc⟩
  have hF : ∀ t ∈ Icc a b, Tendsto (fun n => (D.pt ∘ P) (min t (s n))) atTop (𝓝 ((D.pt ∘ P) t)) := fun t ht => by
    have h1 : Tendsto (fun n => min t (s n)) atTop (𝓝[Icc a b] t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ⟨le_min ht.1 (hs n).1, (min_le_left _ _).trans ht.2⟩⟩
      simpa [min_eq_left ht.2] using (tendsto_const_nhds (x := t)).min hlim
    exact (hP.2 t ht).tendsto.comp h1
  filter_upwards [eVariationOn.lowerSemicontinuous_aux hF hc] with n hn
  refine hn.trans_le ?_
  exact eVariationOn.comp_le_of_monotoneOn (D.pt ∘ P) (s := Icc a (s n)) (fun t => min t (s n)) (fun u _ v _ h => min_le_min h le_rfl)
    fun t ht => ⟨le_min ht.1 (hs n).1, min_le_right _ _⟩

/-- Countable additivity: consecutive pieces `[s n, s (n+1)]`, `s n → b`. -/
theorem len_eq_tsum {α : Type*} {D : ExtMetric α} {P : ℝ → α} {a b : ℝ} (hP : D.IsCurve P a b) {s : ℕ → ℝ} (h0 : s 0 = a) (hs : Monotone s) (hsb : ∀ n, s n ≤ b) (hlim : Tendsto s atTop (𝓝 b)) :
    D.len P a b = ∑' n, D.len P (s n) (s (n + 1)) := by
  have h1 : ∀ n, ∑ i ∈ Finset.range n, D.len P (s i) (s (i + 1)) = D.len P a (s n) := fun n => by
    induction n with
    | zero => rw [h0, Finset.sum_range_zero, D.len_self]
    | succ n ih => rw [Finset.sum_range_succ, ih, D.len_add P (h0 ▸ hs (Nat.zero_le n)) (hs (Nat.le_succ n))]
  have h2 := (tendsto_len hP (fun n => ⟨h0 ▸ hs (Nat.zero_le n), hsb n⟩) hlim).congr fun n => (h1 n).symm
  exact tendsto_nhds_unique h2 ENNReal.summable.hasSum.tendsto_sum_nat

/-! ### Two arcs -/

/-- `P` on `[0,L]`, then `Q`. -/
def app (P Q : ℝ → Space d) (L : ℝ) (t : ℝ) : Space d := if t ≤ L then P t else Q (t - L)

theorem app_left {t : ℝ} (ht : t ≤ L) : app P Q L t = P t := ite_eq_left ht

theorem app_right (h : P L = Q 0) {t : ℝ} (ht : 0 ≤ t) : app P Q L (L + t) = Q t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [add_zero, app_left le_rfl, h]
  · rw [app, ite_eq_right (by linarith), add_sub_cancel_left]

theorem image_app (h : P L = Q 0) (hL : 0 ≤ L) (hM : 0 ≤ M) : app P Q L '' Icc 0 (L + M) = P '' Icc 0 L ∪ Q '' Icc 0 M := by
  have h1 : Icc 0 (L + M) = Icc 0 L ∪ (L + ·) '' Icc 0 M := by
    rw [image_const_add_Icc, add_zero, Icc_union_Icc_eq_Icc hL (by linarith)]
  rw [h1, image_union, ← image_comp]
  congr 1
  · exact image_congr fun t ht => app_left ht.2
  · exact image_congr fun t ht => app_right h ht.1

/-- An arc gives an arc after a shift of the clock: lengths of the pieces of a function which is `Q` from the time `L` on. -/
theorem len_piece {Γ : ℝ → Space d} (hQ : IsArc D S Q M) (h : ∀ r ∈ Icc 0 M, Γ (L + r) = Q r) {s t : ℝ} (hs : L ≤ s) (hst : s ≤ t) (ht : t ≤ L + M) : D.len Γ s t = ENNReal.ofReal (t - s) := by
  have h1 := len_shift D Γ L (s - L) (t - L)
  rw [add_sub_cancel, add_sub_cancel] at h1
  rw [← h1, len_congr (Q := Q) fun r hr => h r ⟨by linarith [hr.1], by linarith [hr.2]⟩, hQ.len_eq _ _ (by linarith) (by linarith) (by linarith)]
  congr 1; ring

/-- **Two arcs, one after the other.** The length is `L + M`, the image is the union (`image_app`). -/
theorem isArc_app (hP : IsArc D S P L) (hQ : IsArc D S Q M) (h : P L = Q 0) : IsArc D S (app P Q L) (L + M) := by
  refine ⟨add_nonneg hP.1 hQ.1, fun t ht => ?_, ?_⟩
  · have := mem_image_of_mem (app P Q L) ht
    rw [image_app h hP.1 hQ.1] at this
    rcases this with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
    · exact he ▸ hP.mapsTo hs
    · exact he ▸ hQ.mapsTo hs
  · refine unitSpeed_iff.1 (HasUnitSpeedOn.Icc_Icc (y := L) (unitSpeed_iff.2 fun s t hs hst ht => ?_) (unitSpeed_iff.2 fun s t hs hst ht => ?_))
    · exact (len_congr fun r hr => app_left (hr.2.trans ht)).trans (hP.len_eq s t hs hst ht)
    · exact len_piece hQ (fun r hr => app_right h hr.1) hs hst ht

/-- Existential form, with everything one may need. -/
theorem IsArc.append (hP : IsArc D S P L) (hQ : IsArc D S Q M) (h : P L = Q 0) : ∃ R, IsArc D S R (L + M) ∧ R 0 = P 0 ∧ R (L + M) = Q M ∧
    (∀ t ∈ Icc 0 L, R t = P t) ∧ (∀ t ∈ Icc 0 M, R (L + t) = Q t) ∧ R '' Icc 0 (L + M) = P '' Icc 0 L ∪ Q '' Icc 0 M :=
  ⟨app P Q L, isArc_app hP hQ h, app_left hP.1, app_right h hQ.1, fun _ ht => app_left ht.2, fun _ ht => app_right h ht.1, image_app h hP.1 hQ.1⟩

/-- The constant arc. -/
theorem isArc_const (hx : x ∈ S) : IsArc D S (fun _ => x) 0 := by
  refine ⟨le_rfl, fun _ _ => hx, fun s t hs hst ht => ?_⟩
  obtain rfl : s = t := le_antisymm hst (ht.trans hs)
  rw [D.len_self, sub_self, ENNReal.ofReal_zero]

/-- **Surgery.** The piece `[s,t]` of an arc `P` is replaced by an arc `Q` of length `M` with the same ends: the ends of `P` stay, the new length is `L - (t-s) + M`, and the image is that of `P` without the piece, and `Q`. -/
theorem IsArc.replace (hP : IsArc D S P L) (hQ : IsArc D S Q M) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) (h0 : Q 0 = P s) (h1 : Q M = P t) :
    ∃ R, IsArc D S R (s + M + (L - t)) ∧ R 0 = P 0 ∧ R (s + M + (L - t)) = P L ∧ R '' Icc 0 (s + M + (L - t)) = P '' Icc 0 s ∪ Q '' Icc 0 M ∪ P '' Icc t L := by
  have a1 := hP.sub le_rfl hs (hst.trans ht)
  simp only [zero_add, sub_zero] at a1
  obtain ⟨R₁, r1, r2, r3, -, -, r4⟩ := IsArc.append a1 hQ h0.symm
  obtain ⟨R, q1, q2, q3, -, -, q4⟩ := IsArc.append r1 (hP.sub (hs.trans hst) ht le_rfl) (by rw [r3, h1, add_zero])
  refine ⟨R, q1, q2.trans r2, by rw [q3, add_sub_cancel], ?_⟩
  rw [q4, r4]
  congr 1
  rw [show (fun u => P (t + u)) = P ∘ (t + ·) from rfl, image_comp, image_const_add_Icc, add_zero, add_sub_cancel]

/-- A chain of finitely many arcs. -/
theorem exists_chain {P : ℕ → ℝ → Space d} {l : ℕ → ℝ} {n : ℕ} (hP : ∀ k < n, IsArc D S (P k) (l k)) (hj : ∀ k, k + 1 < n → P k (l k) = P (k + 1) 0) (hn : 0 < n) :
    ∃ R, IsArc D S R (∑ k ∈ Finset.range n, l k) ∧ R 0 = P 0 0 ∧ R (∑ k ∈ Finset.range n, l k) = P (n - 1) (l (n - 1)) ∧
      R '' Icc 0 (∑ k ∈ Finset.range n, l k) = ⋃ k < n, P k '' Icc 0 (l k) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨P 0, by simpa using hP 0 one_pos, rfl, by simp, by simp⟩
  | succ n hn ih =>
    obtain ⟨R, h1, h2, h3, h4⟩ := ih (fun k hk => hP k (by omega)) fun k hk => hj k (by omega)
    obtain ⟨R', r1, r2, r3, -, -, r4⟩ := IsArc.append h1 (hP n n.lt_succ_self) (by
      rw [h3]; have := hj (n - 1) (by omega); rwa [Nat.sub_add_cancel hn] at this)
    refine ⟨R', ?_, r2.trans h2, ?_, ?_⟩ <;> rw [Finset.sum_range_succ]
    · exact r1
    · exact r3
    · rw [r4, h4, biUnion_lt_succ]

/-! ### Infinitely many arcs -/

/-- The start of the `n`-th piece. -/
def clock (l : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, l i

theorem clock_succ (l : ℕ → ℝ) (n : ℕ) : clock l (n + 1) = clock l n + l n := Finset.sum_range_succ _ _
theorem clock_zero (l : ℕ → ℝ) : clock l 0 = 0 := Finset.sum_range_zero _
theorem clock_mono {l : ℕ → ℝ} (hl : ∀ n, 0 ≤ l n) : Monotone (clock l) := monotone_nat_of_le_succ fun n => by rw [clock_succ]; linarith [hl n]
theorem clock_tendsto {l : ℕ → ℝ} (hs : Summable l) : Tendsto (clock l) atTop (𝓝 (∑' n, l n)) := hs.hasSum.tendsto_sum_nat
theorem clock_le {l : ℕ → ℝ} (hl : ∀ n, 0 ≤ l n) (hs : Summable l) (n : ℕ) : clock l n ≤ ∑' n, l n := (clock_mono hl).ge_of_tendsto (clock_tendsto hs) n

theorem exists_clock {l : ℕ → ℝ} (hs : Summable l) {t : ℝ} (h0 : 0 ≤ t) (ht : t < ∑' n, l n) : ∃ n, clock l n ≤ t ∧ t < clock l (n + 1) := by
  classical
  have h : ∃ n, t < clock l n := ((clock_tendsto hs).eventually (lt_mem_nhds ht)).exists
  have h1 := Nat.find_spec h
  obtain ⟨m, hm⟩ : ∃ m, Nat.find h = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h2 => by
    rw [h2, clock_zero] at h1; exact absurd h0 (not_le.2 h1)
  exact ⟨m, not_lt.1 (Nat.find_min h (by omega)), hm ▸ h1⟩

/-- The junctions are at distance `≤` the length between them. -/
theorem dist_junction_le {P : ℕ → ℝ → Space d} {l : ℕ → ℝ} (hP : ∀ n, IsArc D S (P n) (l n)) (hj : ∀ n, P n (l n) = P (n + 1) 0) {m n : ℕ} (hmn : m ≤ n) :
    D (P m 0, P n 0) ≤ ENNReal.ofReal (clock l n - clock l m) := by
  induction n, hmn using Nat.le_induction with
  | base => rw [D.self]; exact zero_le
  | succ n hmn ih =>
    have h1 := (hP n).dist_le (left_mem_Icc.2 (hP n).1) (right_mem_Icc.2 (hP n).1)
    rw [zero_sub, abs_neg, abs_of_nonneg (hP n).1, hj] at h1
    refine (D.triangle _ (P n 0) _).trans ((add_le_add ih h1).trans_eq ?_)
    rw [← ENNReal.ofReal_add (sub_nonneg.2 (clock_mono (fun n => (hP n).1) hmn)) (hP n).1, clock_succ]; congr 1; ring

/-- **Infinite concatenation.** -/
theorem exists_concat (hD : Reg D) {P : ℕ → ℝ → Space d} {l : ℕ → ℝ} (hP : ∀ n, IsArc D S (P n) (l n)) (hj : ∀ n, P n (l n) = P (n + 1) 0) (hs : Summable l)
    (hx : Tendsto (fun n => P n 0) atTop (𝓝 x)) :
    ∃ R, IsArc D (insert x S) R (∑' n, l n) ∧ R 0 = P 0 0 ∧ R (∑' n, l n) = x ∧ (∀ n, ∀ r ∈ Icc 0 (l n), R (clock l n + r) = P n r) ∧
      R '' Icc 0 (∑' n, l n) = insert x (⋃ n, P n '' Icc 0 (l n)) := by
  classical
  set Λ := ∑' n, l n with hΛ
  have hl : ∀ n, 0 ≤ l n := fun n => (hP n).1
  have hm := clock_mono hl
  have hle : ∀ n, clock l n ≤ Λ := clock_le hl hs
  have hlim : Tendsto (clock l) atTop (𝓝 Λ) := clock_tendsto hs
  have hΛ0 : 0 ≤ Λ := tsum_nonneg hl
  choose N hN using fun t : {t : ℝ // 0 ≤ t ∧ t < Λ} => exists_clock hs t.2.1 t.2.2
  let R : ℝ → Space d := fun t => if h : 0 ≤ t ∧ t < Λ then P (N ⟨t, h⟩) (t - clock l (N ⟨t, h⟩)) else x
  -- junctions at the same time are equal
  have hsame : ∀ m n, m ≤ n → clock l m = clock l n → P m 0 = P n 0 := fun m n hmn he => by
    have := dist_junction_le hP hj hmn
    rw [he, sub_self, ENNReal.ofReal_zero, nonpos_iff_eq_zero, D.eq_zero_iff] at this
    exact this
  -- the junctions converge to `x` for `D`
  have hcv : Tendsto (fun n => D (P n 0, x)) atTop (𝓝 0) := by
    refine Tkt.tendsto_of_cauchy hD hx fun ε hε => ?_
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds (show Λ - ε < Λ by linarith)))
    refine ⟨K, fun m hm' n hn' => ?_⟩
    rcases le_total m n with h | h
    · exact (dist_junction_le hP hj h).trans (ENNReal.ofReal_le_ofReal (by linarith [hle n, hK m hm']))
    · rw [D.comm]; exact (dist_junction_le hP hj h).trans (ENNReal.ofReal_le_ofReal (by linarith [hle m, hK n hn']))
  have hend : ∀ n, clock l n = Λ → P n 0 = x := fun n hn => by
    have h1 : ∀ m ≥ n, P m 0 = P n 0 := fun m hmn => (hsame n m hmn (le_antisymm (hm hmn) (hn ▸ hle m))).symm
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun m hmn => (h1 m hmn).symm)) hx
  -- the clock of the whole path
  have hR0 : ∀ n, R (clock l n) = P n 0 := fun n => by
    by_cases h : 0 ≤ clock l n ∧ clock l n < Λ
    · simp only [R, dite_eq_left h]
      obtain ⟨a1, a2⟩ := hN ⟨_, h⟩
      set k := N ⟨_, h⟩
      have hkn : n ≤ k := by by_contra hk; exact absurd a2 (not_lt.2 (hm (by omega)))
      have he : clock l k = clock l n := le_antisymm a1 (hm hkn)
      rw [he, sub_self]; exact (hsame n k hkn he.symm).symm
    · simp only [R, dite_eq_right h]
      refine (hend n (le_antisymm (hle n) (not_lt.1 fun h' => h ⟨?_, h'⟩))).symm
      rw [← clock_zero l]; exact hm (Nat.zero_le n)
  have hR : ∀ n, ∀ r ∈ Icc 0 (l n), R (clock l n + r) = P n r := fun n r hr => by
    rcases hr.2.eq_or_lt with rfl | hlt
    · rw [← clock_succ, hR0, hj]
    · have h2 : clock l n + r < clock l (n + 1) := by rw [clock_succ]; linarith
      have h0 : 0 ≤ clock l n := by rw [← clock_zero l]; exact hm (Nat.zero_le n)
      have h : 0 ≤ clock l n + r ∧ clock l n + r < Λ := ⟨by linarith [hr.1], h2.trans_le (hle _)⟩
      simp only [R, dite_eq_left h]
      obtain ⟨a1, a2⟩ := hN ⟨_, h⟩
      set k := N ⟨_, h⟩
      have hkn : k ≤ n := by by_contra hk; exact absurd (a1.trans_lt h2) (not_lt.2 (hm (by omega)))
      rcases hkn.eq_or_lt with he | hlt'
      · rw [he, add_sub_cancel_left]
      · exact absurd a2 (not_lt.2 ((hm hlt').trans (by linarith [hr.1])))
  have hRx : R Λ = x := dite_eq_right fun h => lt_irrefl _ h.2
  have himg : R '' Icc 0 Λ = insert x (⋃ n, P n '' Icc 0 (l n)) := by
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩
      rcases ht.2.eq_or_lt with rfl | hlt
      · exact Or.inl hRx
      · obtain ⟨n, h1, h2⟩ := exists_clock hs ht.1 hlt
        rw [clock_succ] at h2
        refine Or.inr (mem_iUnion.2 ⟨n, t - clock l n, ⟨by linarith, by linarith⟩, ?_⟩)
        rw [← hR n _ ⟨by linarith, by linarith⟩, add_sub_cancel]
    · rintro (rfl | hy)
      · exact ⟨Λ, right_mem_Icc.2 hΛ0, hRx⟩
      · obtain ⟨n, r, hr, rfl⟩ := mem_iUnion.1 hy
        refine ⟨clock l n + r, ⟨?_, ?_⟩, hR n r hr⟩
        · have := hm (Nat.zero_le n); rw [clock_zero] at this; linarith [hr.1]
        · have := hle (n + 1); rw [clock_succ] at this; linarith [hr.2]
  -- unit speed before the end
  have hspeed : ∀ n, HasUnitSpeedOn (D.pt ∘ R) (Icc 0 (clock l n)) := fun n => by
    induction n with
    | zero =>
      rw [clock_zero]
      refine unitSpeed_iff.2 fun s t hs hst ht => ?_
      obtain rfl : s = t := le_antisymm hst (ht.trans hs)
      rw [curveLength_self, sub_self, ENNReal.ofReal_zero]
    | succ n ih => exact ih.Icc_Icc (unitSpeed_iff.2 fun s t hs hst ht => len_piece (hP n) (hR n) hs hst (by rwa [clock_succ] at ht))
  have hlen : ∀ s t, 0 ≤ s → s ≤ t → t < Λ → D.len R s t = ENNReal.ofReal (t - s) := fun s t hs0 hst ht => by
    obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds ht)).exists
    exact unitSpeed_iff.1 (hspeed n) s t hs0 hst hn.le
  -- continuity for `D` at the end
  have hlast : ∀ s, 0 ≤ s → s < Λ → D (R s, x) ≤ ENNReal.ofReal (Λ - s) := fun s hs0 hsΛ => by
    have h1 : Tendsto (fun n => ENNReal.ofReal (Λ - s) + D (P n 0, x)) atTop (𝓝 (ENNReal.ofReal (Λ - s))) := by
      simpa using (tendsto_const_nhds (x := ENNReal.ofReal (Λ - s))).add hcv
    refine ge_of_tendsto h1 ((hlim.eventually (lt_mem_nhds hsΛ)).mono fun n hn => ?_)
    refine (D.triangle _ (P n 0) _).trans (add_le_add ?_ le_rfl)
    rw [← hR0]
    have h2 : D.len R s (clock l n) = ENNReal.ofReal (clock l n - s) := unitSpeed_iff.1 (hspeed n) s _ hs0 hn.le le_rfl
    exact (D.le_len R hn.le).trans (h2.trans_le (ENNReal.ofReal_le_ofReal (by linarith [hle n])))
  have hlip : ∀ s ∈ Icc 0 Λ, ∀ t ∈ Icc 0 Λ, D (R s, R t) ≤ ENNReal.ofReal |s - t| := by
    have key : ∀ s t, 0 ≤ s → s ≤ t → t ≤ Λ → D (R s, R t) ≤ ENNReal.ofReal (t - s) := fun s t hs0 hst ht => by
      rcases ht.eq_or_lt with rfl | ht
      · rcases hst.eq_or_lt with rfl | hst
        · rw [D.self]; exact zero_le
        · rw [hRx]; exact hlast s hs0 hst
      · exact (D.le_len R hst).trans (hlen s t hs0 hst ht).le
    intro s hs' t ht'
    rcases le_total s t with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact key s t hs'.1 h ht'.2
    · rw [D.comm, abs_of_nonneg (sub_nonneg.2 h)]; exact key t s ht'.1 h hs'.2
  have hc : ContinuousOn (D.pt ∘ R) (Icc 0 Λ) := (lip_iff.2 hlip).continuousOn
  refine ⟨R, ⟨hΛ0, fun t ht => ?_, fun s t hs0 hst ht => ?_⟩, by simpa [clock_zero] using hR0 0, hRx, hR, himg⟩
  · have := mem_image_of_mem R ht
    rw [himg] at this
    rcases this with h | h
    · exact Or.inl h
    · obtain ⟨n, r, hr, he⟩ := mem_iUnion.1 h
      exact Or.inr (he ▸ (hP n).mapsTo hr)
  · rcases ht.eq_or_lt with rfl | ht
    · rcases hst.eq_or_lt with rfl | hst
      · rw [D.len_self, sub_self, ENNReal.ofReal_zero]
      · have h1 := tendsto_len (D := D) (P := R) (a := s) ⟨hst.le, hc.mono (Icc_subset_Icc hs0 le_rfl)⟩ (s := fun n => max s (clock l n))
          (fun n => ⟨le_max_left _ _, max_le hst.le (hle n)⟩) (by simpa [max_eq_right hst.le] using (tendsto_const_nhds (x := s)).max hlim)
        have h2 : Tendsto (fun n => ENNReal.ofReal (max s (clock l n) - s)) atTop (𝓝 (ENNReal.ofReal (Λ - s))) := by
          refine ENNReal.tendsto_ofReal (Tendsto.sub_const ?_ s)
          simpa [max_eq_right hst.le] using (tendsto_const_nhds (x := s)).max hlim
        refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
        rcases le_total s (clock l n) with h | h
        · rw [max_eq_right h]; exact (unitSpeed_iff.1 (hspeed n) s _ hs0 h le_rfl).symm
        · rw [max_eq_left h, D.len_self, sub_self, ENNReal.ofReal_zero]
    · exact hlen s t hs0 hst ht

/-- The pieces shrink to `x`: from some `n` on they are in any given neighbourhood of `x`. -/
theorem tendsto_piece (hD : Reg D) {P : ℕ → ℝ → Space d} {l : ℕ → ℝ} (hP : ∀ n, IsArc D S (P n) (l n)) (hj : ∀ n, P n (l n) = P (n + 1) 0) (hs : Summable l)
    (hx : Tendsto (fun n => P n 0) atTop (𝓝 x)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ r ∈ Icc 0 (l n), dist (P n r) x < ε := by
  obtain ⟨R, hR, -, h1, h2, -⟩ := exists_concat hD hP hj hs hx
  have hl : ∀ n, 0 ≤ l n := fun n => (hP n).1
  have hc := hR.continuousOn hD _ (right_mem_Icc.2 hR.1)
  rw [ContinuousWithinAt, h1] at hc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hc (Metric.ball_mem_nhds x hε))
  filter_upwards [(clock_tendsto hs).eventually (lt_mem_nhds (show ∑' n, l n - δ < ∑' n, l n by linarith))] with n hn r hr
  have h3 := clock_le hl hs (n + 1)
  have h4 := clock_mono hl (Nat.zero_le n)
  rw [clock_succ] at h3
  rw [clock_zero] at h4
  rw [← h2 n r hr]
  refine hball ⟨?_, by linarith [hr.1], by linarith [hr.2]⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]

/-- In a compact `F` the junctions of arcs with summable lengths always converge, to a point of `F`. -/
theorem exists_limit_junction (hD : Reg D) {F : Set (Space d)} (hF : IsCompact F) {P : ℕ → ℝ → Space d} {l : ℕ → ℝ} (hP : ∀ n, IsArc D F (P n) (l n)) (hj : ∀ n, P n (l n) = P (n + 1) 0)
    (hs : Summable l) : ∃ x ∈ F, Tendsto (fun n => P n 0) atTop (𝓝 x) := by
  have hl : ∀ n, 0 ≤ l n := fun n => (hP n).1
  obtain ⟨x, hx, φ, hφ, hlim⟩ := hF.tendsto_subseq fun n => (hP n).mapsTo (left_mem_Icc.2 (hl n))
  refine ⟨x, hx, Tkt.tendsto_euclid hD ?_⟩
  have hC : CauchySeq fun n => D.pt (P n 0) := by
    refine cauchySeq_of_edist_le_of_tsum_ne_top (fun n => ENNReal.ofReal (l n)) (fun n => ?_) (hs.tsum_ofReal_ne_top)
    have := dist_junction_le hP hj (Nat.le_succ n)
    rwa [clock_succ, add_sub_cancel_left] at this
  have h1 : Tendsto (fun n => D (P (φ n) 0, x)) atTop (𝓝 0) := by
    refine Tkt.tendsto_of_cauchy hD hlim fun ε hε => ?_
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hC _ (ENNReal.ofReal_pos.2 hε)
    exact ⟨N, fun m hm n hn => (hN _ (hm.trans hφ.le_apply) _ (hn.trans hφ.le_apply)).le⟩
  exact tendsto_iff_edist_tendsto_0.1 (tendsto_nhds_of_cauchySeq_of_subseq hC hφ.tendsto_atTop (tendsto_iff_edist_tendsto_0.2 h1 : Tendsto ((fun n => D.pt (P n 0)) ∘ φ) atTop (𝓝 (D.pt x))))

end ChargeContinuity.A7
