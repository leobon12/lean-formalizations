import ChargeContinuity.P1Side

/-!
# `StP1`, part 2: the rough comparison without weights (paper, pages 24, 25)

`F(v) = E(P(0),P(v);V)`, `C' = B/θ`, `θ = th C₇`, `η ≤ θ`; `u` is the last time with `F(u) ≤ C'u + ζ`.

* `improve`: if `|P(u) - y| ≥ 8 r_n`, a later time has the same property. (Balanced common level: the target path from `P(u)` back to `x` pays `θ a^E`, the join costs `η a^E + B a^D`.)
* `finish`: if `|P(u) - y| < 8 r_n`, one same-metric level about `y` joins the path to `P(u)` with a short exit from `y`.
* `core`: the two together.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric NonposCharge LQGMetric.MetricGeometry StrongConfluence
open StrongConfluence.Tkt (Reg IsArc)
open ChargeContinuity.Skel (Sh gau cband IsPath IsArm)
open scoped ENNReal

namespace ChargeContinuity.P1
variable {d : ℕ} {D E : ExtMetric (Space d)} {V : Set (Space d)}

/-- every `D`-arm and every `E`-arm in `V` of the band `6r, 7r` about `z` are joined, at points on them, by an `E`-path in `V` of length `≤ η ℓ_E + B ℓ_D` -/
def Mix (D E : ExtMetric (Space d)) (V : Set (Space d)) (z : Space d) (r η B : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (u v : ℝ) (Q : ℝ → Space d) (u' v' : ℝ), IsArm .round D z r 6 7 P u v → IsArm .round E z r 6 7 Q u' v' → MapsTo P (Icc u v) V → MapsTo Q (Icc u' v') V →
    ∃ q ∈ Icc u v, ∃ q' ∈ Icc u' v', intDist E V (P q) (Q q') ≤ ENNReal.ofReal η * E.len Q u' v' + ENNReal.ofReal B * D.len P u v

/-! ### Costs as real numbers -/

theorem exists_arc_le (hE : Reg E) (hV : IsCompact V) {x y : Space d} {c : ℝ} (hc : 0 ≤ c) (h : intDist E V x y ≤ ENNReal.ofReal c) :
    ∃ (Q : ℝ → Space d) (f : ℝ), IsArc E V Q f ∧ Q 0 = x ∧ Q f = y ∧ f ≤ c := by
  obtain ⟨Q, f, hQ, h0, h1, h2⟩ := Tkt.exists_geo_compact hE hV (h.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨Q, f, hQ, h0, h1, (ENNReal.ofReal_le_ofReal_iff hc).1 (h2.trans_le h)⟩

theorem arc_cost {Q : ℝ → Space d} {f : ℝ} (hQ : IsArc E V Q f) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ f) : intDist E V (Q s) (Q t) ≤ ENNReal.ofReal (t - s) := by
  have h := hQ.intDist_le ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩
  rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)] at h

theorem chain3 {x a b y : Space d} {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h1 : intDist E V x a ≤ ENNReal.ofReal α) (h2 : intDist E V a b ≤ ENNReal.ofReal β)
    (h3 : intDist E V b y ≤ ENNReal.ofReal γ) : intDist E V x y ≤ ENNReal.ofReal (α + β + γ) := by
  rw [ENNReal.ofReal_add (by positivity) hγ, ENNReal.ofReal_add hα hβ]
  exact (Tkt.intDist_triangle x b y).trans (add_le_add ((Tkt.intDist_triangle x a b).trans (add_le_add h1 h2)) h3)

/-- a mixed level, for pieces of two arcs; the costs as real numbers -/
theorem Mix.arcs {z : Space d} {r η B : ℝ} (h : Mix D E V z r η B) (hη : 0 ≤ η) (hB : 0 ≤ B) {P Q : ℝ → Space d} {ℓ f s t s' t' : ℝ} (hP : IsArc D V P ℓ) (hQ : IsArc E V Q f)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ ℓ) (hs' : 0 ≤ s') (hst' : s' ≤ t') (ht' : t' ≤ f) (h1 : IsArm .round D z r 6 7 P s t) (h2 : IsArm .round E z r 6 7 Q s' t') :
    ∃ q ∈ Icc s t, ∃ q' ∈ Icc s' t', intDist E V (P q) (Q q') ≤ ENNReal.ofReal (η * t' + B * t) := by
  obtain ⟨q, hq, q', hq', h3⟩ := h P s t Q s' t' h1 h2 (hP.mapsTo.mono_left (Icc_subset_Icc hs ht)) (hQ.mapsTo.mono_left (Icc_subset_Icc hs' ht'))
  refine ⟨q, hq, q', hq', h3.trans ?_⟩
  rw [hP.len_eq s t hs hst ht, hQ.len_eq s' t' hs' hst' ht', ← ENNReal.ofReal_mul hη, ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_add (mul_nonneg hη (sub_nonneg.2 hst')) (mul_nonneg hB (sub_nonneg.2 hst))]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hη hs', mul_nonneg hB hs])

/-- an arc which traverses the band has an arm -/
theorem exists_arm_arc (hE : Reg E) {Q : ℝ → Space d} {f r : ℝ} {z : Space d} (hr : 0 < r) (hQ : IsArc E V Q f)
    (h : (‖Q 0 - z‖ ≤ 6 * r ∧ 7 * r ≤ ‖Q f - z‖) ∨ (7 * r ≤ ‖Q 0 - z‖ ∧ ‖Q f - z‖ ≤ 6 * r)) : ∃ s t, 0 ≤ s ∧ s < t ∧ t ≤ f ∧ IsArm .round E z r 6 7 Q s t := by
  refine A7.exists_isArm hE (A7.isPath_of_arc hQ) (by linarith) ?_
  rw [mul_comm r 6, mul_comm r 7]; exact h

/-! ### Maximality -/

theorem improve (hD : Reg D) (hE : Reg E) (hV : IsCompact V) {P : ℝ → Space d} {ℓ L A C₇ B ζ η : ℝ} {n : ℕ} {z : ℕ → Space d → Space d}
    (hA : 2 ≤ A) (hC₇ : 0 ≤ C₇) (hB : 0 ≤ B) (hη : 0 ≤ η) (hηθ : η ≤ th C₇) (hP : IsArc D V P ℓ) (hℓL : ℓ ≤ L) (hL : L ≤ Real.exp (C₇ * n)) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hn : 4 ≤ n) (hn' : B / th C₇ + 1 ≤ Real.exp n) (hz : ∀ i, ∀ q ∈ Icc 0 ℓ, ‖z i (P q) - P q‖ ≤ A⁻¹ ^ i / 1000)
    {u : ℝ} (hu : u ∈ Icc 0 ℓ) (hcard : ∃ T ⊆ Finset.Icc n (2 * n), 3 / 4 * (n : ℝ) ≤ T.card ∧ ∀ i ∈ T, Mix D E V (z i (P u)) (A⁻¹ ^ i) η B)
    (hexD : ∀ y ∈ V, A⁻¹ ^ (2 * n) ≤ ‖y - P u‖ → ENNReal.ofReal (Real.exp (-(C₇ * n))) ≤ intDist D V (P u) y)
    (hexE : ∀ y ∈ V, A⁻¹ ^ (2 * n) ≤ ‖y - P u‖ → ENNReal.ofReal (Real.exp (-(C₇ * n))) ≤ intDist E V (P u) y)
    (hx : ∃ y, 10 * A⁻¹ ^ (n / 2) ≤ ‖y - P 0‖ ∧ intDist E V (P 0) y ≤ ENNReal.ofReal (ζ / 3))
    (hF : intDist E V (P 0) (P u) ≤ ENNReal.ofReal (B / th C₇ * u + ζ)) (hfar : 8 * A⁻¹ ^ n ≤ ‖P ℓ - P u‖) :
    ∃ v ∈ Icc 0 ℓ, u < v ∧ intDist E V (P 0) (P v) ≤ ENNReal.ofReal (B / th C₇ * v + ζ) := by
  classical
  have hθ := th_pos C₇
  have hθ1 := th_le hC₇
  have hC' : 0 ≤ B / th C₇ := by positivity
  have hBt : ∀ t : ℝ, B * t = B / th C₇ * (th C₇ * t) := fun t => by field_simp
  -- the two paths from `P u`
  set S : ℝ → Space d := fun s => P (u + s) with hS
  have hSa : IsArc D V S (ℓ - u) := hP.sub hu.1 hu.2 le_rfl
  have hS0 : S 0 = P u := by simp [hS]
  have hS1 : S (ℓ - u) = P ℓ := by simp [hS]
  rw [Tkt.intDist_comm] at hF
  obtain ⟨R, f, hR, hR0, hR1, hf⟩ := exists_arc_le hE hV (by nlinarith [mul_nonneg hC' hu.1]) hF
  have hexpn : (0 : ℝ) < Real.exp (C₇ * n) := Real.exp_pos _
  have hexp : Real.exp ((C₇ + 1) * n) = Real.exp n * Real.exp (C₇ * n) := by rw [← Real.exp_add]; congr 1; ring
  have hu2 := hu.2
  have hu1 := hu.1
  have h1n : 1 ≤ Real.exp (C₇ * n) := Real.one_le_exp (by positivity)
  have hbadD := card_unbalanced (z := fun i => z i (P u)) hD hA hC₇ hSa (by rw [hS0]; exact fun i => hz i u hu) (by rw [hS0]; exact hexD) (n := n) (by
    rw [hexp]; nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ n by positivity)])
  have hbadE := card_unbalanced (z := fun i => z i (P u)) hE hA hC₇ hR (by rw [hR0]; exact fun i => hz i u hu) (by rw [hR0]; exact hexE) (n := n) (by
    rw [hexp]
    have h1 : B / th C₇ * u ≤ B / th C₇ * Real.exp (C₇ * n) := by gcongr; linarith
    nlinarith [mul_le_mul_of_nonneg_right hn' hexpn.le])
  rw [hS1] at hbadD
  rw [hR1] at hbadE
  -- at most one level of transition
  have htr : ((Finset.Icc n (2 * n)).filter fun i => 6 * A⁻¹ ^ i < ‖P 0 - z i (P u)‖ ∧ ‖P 0 - z i (P u)‖ < 7 * A⁻¹ ^ i).card ≤ 1 := by
    have key : ∀ i j : ℕ, i < j → 6 * A⁻¹ ^ i < ‖P 0 - z i (P u)‖ → ‖P 0 - z j (P u)‖ < 7 * A⁻¹ ^ j → False := fun i j hij h1 h2 => by
      have h3 := norm_shift (P 0) (z i (P u)) (P u)
      have h4 := norm_shift (P 0) (P u) (z j (P u))
      rw [norm_sub_rev (P u)] at h4
      linarith [hz i u hu, hz j u hu, rad_half hA hij, rad_pos hA i]
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hi
    obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 hj
    rcases lt_trichotomy i j with h | h | h
    · exact (key i j h h1 h4).elim
    · exact h
    · exact (key j i h h3 h2).elim
  -- a good level
  obtain ⟨T, hTsub, hTcard, hT⟩ := hcard
  obtain ⟨i, hiT, hiD, hiE, hitr⟩ : ∃ i ∈ T, BalArm D S (ℓ - u) (z i (P u)) (A⁻¹ ^ i) (th C₇) ∧ (7 * A⁻¹ ^ i ≤ ‖P 0 - z i (P u)‖ → BalArm E R f (z i (P u)) (A⁻¹ ^ i) (th C₇)) ∧
      (‖P 0 - z i (P u)‖ ≤ 6 * A⁻¹ ^ i ∨ 7 * A⁻¹ ^ i ≤ ‖P 0 - z i (P u)‖) := by
    by_contra hno
    push Not at hno
    set T1 := (Finset.Icc n (2 * n)).filter fun i => 7 * A⁻¹ ^ i ≤ ‖P ℓ - z i (P u)‖ ∧ ¬ BalArm D S (ℓ - u) (z i (P u)) (A⁻¹ ^ i) (th C₇) with hT1
    set T2 := (Finset.Icc n (2 * n)).filter fun i => 7 * A⁻¹ ^ i ≤ ‖P 0 - z i (P u)‖ ∧ ¬ BalArm E R f (z i (P u)) (A⁻¹ ^ i) (th C₇) with hT2
    set T3 := (Finset.Icc n (2 * n)).filter fun i => 6 * A⁻¹ ^ i < ‖P 0 - z i (P u)‖ ∧ ‖P 0 - z i (P u)‖ < 7 * A⁻¹ ^ i with hT3
    have hsub : T ⊆ T1 ∪ T2 ∪ T3 := fun i hi => by
      have hin := hTsub hi
      simp only [Finset.mem_union, hT1, hT2, hT3, Finset.mem_filter, hin, true_and]
      by_cases hb1 : BalArm D S (ℓ - u) (z i (P u)) (A⁻¹ ^ i) (th C₇)
      · by_cases hb2 : 7 * A⁻¹ ^ i ≤ ‖P 0 - z i (P u)‖ → BalArm E R f (z i (P u)) (A⁻¹ ^ i) (th C₇)
        · exact Or.inr (hno i hi hb1 hb2)
        · push Not at hb2; exact Or.inl (Or.inr hb2)
      · refine Or.inl (Or.inl ⟨?_, hb1⟩)
        have h1 := norm_shift (P ℓ) (P u) (z i (P u))
        rw [norm_sub_rev (P u)] at h1
        linarith [hz i u hu, rad_le hA (Finset.mem_Icc.1 hin).1, rad_pos hA i]
    have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h2 : 8 * T.card ≤ 2 * n + 8 := by omega
    have h3 : 8 * (T.card : ℝ) ≤ 2 * n + 8 := by exact_mod_cast h2
    have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hin := (Finset.mem_Icc.1 (hTsub hiT)).1
  have hr := rad_pos hA i
  obtain ⟨s, t, hs, hst, ht, hbal, harm⟩ := hiD
  -- the new time is `u + q`, `q ≥ s > 0`
  have hend : ∀ q ∈ Icc s t, intDist E V (P 0) (S q) ≤ ENNReal.ofReal (B * t + ζ + B / th C₇ * u) → ∃ v ∈ Icc 0 ℓ, u < v ∧ intDist E V (P 0) (P v) ≤ ENNReal.ofReal (B / th C₇ * v + ζ) := fun q hq h => by
    refine ⟨u + q, ⟨by linarith [hq.1], by linarith [hq.2]⟩, by linarith [hq.1], h.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have h1 : B / th C₇ * (th C₇ * t) ≤ B / th C₇ * q := mul_le_mul_of_nonneg_left (hbal.trans hq.1) hC'
    rw [hBt]; linarith
  rcases hitr with hins | hout
  · -- `x` inside: a short exit from `x`
    obtain ⟨y', hy', hcost⟩ := hx
    obtain ⟨X, e, hX, hX0, hX1, he⟩ := exists_arc_le hE hV (by linarith) hcost
    have hrn : A⁻¹ ^ i ≤ A⁻¹ ^ (n / 2) / 2 := rad_half hA (by omega)
    obtain ⟨s', t', hs', hst', ht', harm'⟩ := exists_arm_arc hE (z := z i (P u)) hr hX (Or.inl ⟨by rw [hX0]; exact hins, by
      rw [hX1]
      have h1 := norm_shift y' (P 0) (z i (P u))
      linarith⟩)
    obtain ⟨q, hq, q', hq', hj⟩ := (hT i hiT).arcs hη hB hSa hX hs.le hst.le ht hs' hst'.le ht' harm harm'
    refine hend q hq ?_
    have ht0 : 0 ≤ t := hs.le.trans hst.le
    have ht0' : 0 ≤ t' := hs'.trans hst'.le
    rw [Tkt.intDist_comm] at hj
    have h1 := chain3 (sub_nonneg.2 (hs'.trans hq'.1)) (by positivity) le_rfl (arc_cost hX le_rfl (hs'.trans hq'.1) (hq'.2.trans ht')) hj (y := S q) (γ := 0)
      (by rw [Tkt.intDist_self (hSa.mapsTo ⟨hs.le.trans hq.1, hq.2.trans ht⟩)]; exact zero_le)
    rw [hX0] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : η * t' ≤ 1 * t' := mul_le_mul_of_nonneg_right (hηθ.trans hθ1) ht0'
    have h3 : 0 ≤ B / th C₇ * u := mul_nonneg hC' hu.1
    linarith [hq'.2]
  · -- `x` outside: the target path itself
    obtain ⟨s', t', hs', hst', ht', hbal', harm'⟩ := hiE hout
    obtain ⟨q, hq, q', hq', hj⟩ := (hT i hiT).arcs hη hB hSa hR hs.le hst.le ht hs'.le hst'.le ht' harm harm'
    refine hend q hq ?_
    have ht0 : 0 ≤ t := hs.le.trans hst.le
    have ht0' : 0 ≤ t' := hs'.le.trans hst'.le
    have h0 := arc_cost hR (hs'.le.trans hq'.1) (hq'.2.trans ht') le_rfl
    rw [hR1, Tkt.intDist_comm] at h0
    rw [Tkt.intDist_comm] at hj
    have h1 := chain3 (sub_nonneg.2 (hq'.2.trans ht')) (by positivity) le_rfl h0 hj (y := S q) (γ := 0)
      (by rw [Tkt.intDist_self (hSa.mapsTo ⟨hs.le.trans hq.1, hq.2.trans ht⟩)]; exact zero_le)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : η * t' ≤ th C₇ * t' := mul_le_mul_of_nonneg_right hηθ ht0'
    linarith [hq'.1]

/-! ### The end near `y` -/

theorem finish (hE : Reg E) (hV : IsCompact V) {x p y z : Space d} {A C ζ c : ℝ} {n i : ℕ} (hA : 2 ≤ A) (hC : 0 ≤ C) (hζ : 0 < ζ) (hc : 0 ≤ c) (hn : 4 ≤ n) (hi : i ∈ Finset.Icc (n / 2) (3 * n / 4))
    (hz : ‖z - y‖ ≤ A⁻¹ ^ i / 1000) (hmix : Mix E E V z (A⁻¹ ^ i) C C) (hy : ∃ y', 10 * A⁻¹ ^ (n / 2) ≤ ‖y' - y‖ ∧ intDist E V y y' ≤ ENNReal.ofReal (ζ / 3))
    (hxy : 10 * A⁻¹ ^ (n / 2) < ‖x - y‖) (hp : ‖y - p‖ < 8 * A⁻¹ ^ n) (hF : intDist E V x p ≤ ENNReal.ofReal c) : intDist E V x y ≤ ENNReal.ofReal ((1 + C) * (c + ζ)) := by
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
  have hr := rad_pos hA i
  have hrn : A⁻¹ ^ n ≤ A⁻¹ ^ i / 2 := rad_half hA (by omega)
  have hri : A⁻¹ ^ i ≤ A⁻¹ ^ (n / 2) := rad_le hA hi1
  obtain ⟨y', hy1, hy2⟩ := hy
  obtain ⟨R, f, hR, hR0, hR1, hf⟩ := exists_arc_le hE hV hc hF
  obtain ⟨X, e, hX, hX0, hX1, he⟩ := exists_arc_le hE hV (by linarith) hy2
  obtain ⟨s, t, hs, hst, ht, harm⟩ := exists_arm_arc hE (z := z) hr hR (Or.inr ⟨by
    rw [hR0]; have h1 := norm_shift x y z; rw [norm_sub_rev y] at h1; linarith, by
    rw [hR1]; have h1 := norm_shift p z y; rw [norm_sub_rev p y] at h1; linarith⟩)
  obtain ⟨s', t', hs', hst', ht', harm'⟩ := exists_arm_arc hE (z := z) hr hX (Or.inl ⟨by rw [hX0, norm_sub_rev]; linarith, by
    rw [hX1]; have h1 := norm_shift y' y z; rw [norm_sub_rev y] at h1; linarith⟩)
  obtain ⟨q, hq, q', hq', hj⟩ := hmix.arcs hC hC hR hX hs hst.le ht hs' hst'.le ht' harm harm'
  have ht0 : 0 ≤ t := hs.trans hst.le
  have ht0' : 0 ≤ t' := hs'.trans hst'.le
  have h0 := arc_cost hR le_rfl (hs.trans hq.1) (hq.2.trans ht)
  have h2 := arc_cost hX le_rfl (hs'.trans hq'.1) (hq'.2.trans ht')
  rw [hR0] at h0
  rw [hX0, Tkt.intDist_comm] at h2
  refine (chain3 (sub_nonneg.2 (hs.trans hq.1)) (by positivity) (sub_nonneg.2 (hs'.trans hq'.1)) h0 hj h2).trans (ENNReal.ofReal_le_ofReal ?_)
  have h3 : C * t' ≤ C * ζ := by gcongr; linarith
  have h4 : C * t ≤ C * c := by gcongr; linarith
  linarith [hq.2, hq'.2]

/-! ### Assembly -/

/-- **`StP1` without weights.** -/
theorem core (hD : Reg D) (hE : Reg E) (hV : IsCompact V) {P : ℝ → Space d} {ℓ L A C₇ B C ζ η : ℝ} {n : ℕ} {z : ℕ → Space d → Space d}
    (hA : 2 ≤ A) (hC₇ : 0 ≤ C₇) (hB : 0 ≤ B) (hC : 0 ≤ C) (hη : 0 ≤ η) (hηθ : η ≤ th C₇) (hP : IsArc D V P ℓ) (hℓL : ℓ ≤ L) (hL : L ≤ Real.exp (C₇ * n)) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hn : 4 ≤ n) (hn' : B / th C₇ + 1 ≤ Real.exp n) (hz : ∀ i, ∀ q ∈ Icc 0 ℓ, ‖z i (P q) - P q‖ ≤ A⁻¹ ^ i / 1000)
    (h1 : ∀ q ∈ Icc 0 ℓ, ∃ T ⊆ Finset.Icc n (2 * n), 3 / 4 * (n : ℝ) ≤ T.card ∧ ∀ i ∈ T, Mix D E V (z i (P q)) (A⁻¹ ^ i) η B)
    (h2 : ∃ i ∈ Finset.Icc (n / 2) (3 * n / 4), Mix E E V (z i (P ℓ)) (A⁻¹ ^ i) C C)
    (h3 : ∀ q ∈ Icc 0 ℓ, ∀ y ∈ V, A⁻¹ ^ (2 * n) ≤ ‖y - P q‖ → ENNReal.ofReal (Real.exp (-(C₇ * n))) ≤ intDist D V (P q) y ∧ ENNReal.ofReal (Real.exp (-(C₇ * n))) ≤ intDist E V (P q) y)
    (h4 : ∃ y, 10 * A⁻¹ ^ (n / 2) ≤ ‖y - P 0‖ ∧ intDist E V (P 0) y ≤ ENNReal.ofReal (ζ / 3)) (h4' : ∃ y, 10 * A⁻¹ ^ (n / 2) ≤ ‖y - P ℓ‖ ∧ intDist E V (P ℓ) y ≤ ENNReal.ofReal (ζ / 3))
    (h5 : ‖P 0 - P ℓ‖ ≤ 10 * A⁻¹ ^ (n / 2) → intDist E V (P 0) (P ℓ) ≤ ENNReal.ofReal ζ) :
    intDist E V (P 0) (P ℓ) ≤ ENNReal.ofReal ((1 + C) * (B / th C₇ + 2) * (L + ζ)) := by
  have hC' : 0 ≤ B / th C₇ := div_nonneg hB (th_pos _).le
  have h0mem : (0 : ℝ) ∈ Icc 0 ℓ := left_mem_Icc.2 hP.nonneg
  have hL0 : 0 ≤ L := hP.nonneg.trans hℓL
  -- the last time with `F(u) ≤ C'u + ζ`
  have hcl : IsClosed (Icc 0 ℓ ∩ (fun v => (P v, ENNReal.ofReal (B / th C₇ * v + ζ))) ⁻¹' {p : Space d × ℝ≥0∞ | intDist E V (P 0) p.1 ≤ p.2}) := by
    refine ContinuousOn.preimage_isClosed_of_isClosed ((hP.continuousOn hD).prodMk ?_) isClosed_Icc ?_
    · exact (ENNReal.continuous_ofReal.comp (by fun_prop)).continuousOn
    · exact ((Tkt.lowerSemicontinuous_intDist hE hV).comp (g := fun y : Space d => (P 0, y)) (by fun_prop)).isClosed_epigraph
  obtain ⟨u, ⟨hu, hF⟩, hmax⟩ := (isCompact_Icc.of_isClosed_subset hcl inter_subset_left).exists_isGreatest ⟨0, h0mem, by
    change intDist E V (P 0) (P 0) ≤ _
    rw [Tkt.intDist_self (hP.mapsTo h0mem)]; exact zero_le⟩
  change intDist E V (P 0) (P u) ≤ ENNReal.ofReal (B / th C₇ * u + ζ) at hF
  have hnear : ‖P ℓ - P u‖ < 8 * A⁻¹ ^ n := by
    by_contra hfar
    obtain ⟨v, hv, huv, hFv⟩ := improve hD hE hV hA hC₇ hB hη hηθ hP hℓL hL hζ hζ1 hn hn' hz hu (h1 u hu) (fun y hy h => (h3 u hu y hy h).1) (fun y hy h => (h3 u hu y hy h).2) h4 hF (not_lt.1 hfar)
    exact absurd (hmax ⟨hv, hFv⟩) (not_le.2 huv)
  have hCL : 0 ≤ C * (B / th C₇ * L + L) := by positivity
  have hCL' : 0 ≤ C * (B / th C₇ * ζ + ζ) := by positivity
  have hCC : 0 ≤ B / th C₇ * L ∧ 0 ≤ B / th C₇ * ζ ∧ 0 ≤ C * (B / th C₇ * L) ∧ 0 ≤ C * (B / th C₇ * ζ) ∧ 0 ≤ C * L ∧ 0 ≤ C * ζ := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  rcases le_or_gt ‖P 0 - P ℓ‖ (10 * A⁻¹ ^ (n / 2)) with hxy | hxy
  · exact (h5 hxy).trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  · obtain ⟨i, hi, hmix⟩ := h2
    have hcu : B / th C₇ * u ≤ B / th C₇ * L := mul_le_mul_of_nonneg_left (hu.2.trans hℓL) hC'
    refine (finish hE hV hA hC hζ (by linarith [mul_nonneg hC' hu.1]) hn hi (hz i ℓ (right_mem_Icc.2 hP.nonneg)) hmix h4' hxy hnear hF).trans (ENNReal.ofReal_le_ofReal ?_)
    have h6 : (1 + C) * (B / th C₇ * u + ζ + ζ) ≤ (1 + C) * (B / th C₇ * L + ζ + ζ) := by gcongr
    nlinarith

end ChargeContinuity.P1
