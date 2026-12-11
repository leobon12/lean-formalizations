import PositiveQMetric.S18.O1WitMid
import PositiveQMetric.S18.FirstExit

/-!
# O1-Geo, round 6 (c): Lemma 13.30's localization, deterministic core

`o1w_loc_det`: for an arbitrary pair `A` (lower semicontinuous, length, `A`-continuous paths Euclidean-continuous) and
`B` (local rational density) with `c* A ≤ B`, a middle distance witness of `(B, A)` at `(x, R)` with ratio `c`
gives, for every `c₀` with `1 < c c₀`, a (13.22) witness `O1Wit A B` in the middle shell `{3R/4 ≤ |· − x| ≤ 9R/4}`
with ratio `L ≤ c₀ a`. This is Lemma 13.30's proof (4285–4345) per realization:
* cut a unit-speed `B`-path of the middle shell `{R ≤ |·| ≤ 2R}` into `N` pieces of `B`-length `Δ`;
* the internal triangle inequality gives a piece with `A[K] > c Δ`;
* the barrier `inf {A(y, z) : y ∈ Mid, |z − x| ∈ {R/2, 3R}} > 0` (lower semicontinuity on a compact set),
  with `c Δ` below it, makes that bound global (`constrained_eq_global_of_below_exit_barrier`);
* rational points `B`-close to the piece's ends (`S16LocalRationalDensityInput`) cost little in `A` by
  comparability.

No quantile and no finite menu is needed: the witness is only required to exist per realization (the uniform version
with fixed menus and thresholds is the limiting assertion, which is not used here).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry HigherDimLFPP
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

section Det

variable {d : ℕ}

/-- The middle shell `M = {3R/4 ≤ |· − x| ≤ 9R/4}` of Lemma 13.30 at the trial `(x, R)`. -/
def o1wMid (x : Space d) (R : ℝ) : Set (Space d) :=
  {y | 3 / 4 * R ≤ cubicalRadius (y - x) ∧ cubicalRadius (y - x) ≤ 9 / 4 * R}

/-- The open exit buffer `{R/2 < |· − x| < 3R}`. -/
def o1wBuf (x : Space d) (R : ℝ) : Set (Space d) :=
  {y | R / 2 < cubicalRadius (y - x) ∧ cubicalRadius (y - x) < 3 * R}

/-- The exit set `{|· − x| ∈ {R/2, 3R}}`. -/
def o1wExit (x : Space d) (R : ℝ) : Set (Space d) :=
  {y | cubicalRadius (y - x) = R / 2 ∨ cubicalRadius (y - x) = 3 * R}

theorem o1w_buf_open (x : Space d) (R : ℝ) : IsOpen (o1wBuf x R) :=
  (isOpen_lt continuous_const (s18_continuous_cubicalRadius_sub x)).inter
    (isOpen_lt (s18_continuous_cubicalRadius_sub x) continuous_const)

theorem o1w_closure_buf_bounds (x : Space d) (R : ℝ) {y : Space d} (hy : y ∈ closure (o1wBuf x R)) :
    R / 2 ≤ cubicalRadius (y - x) ∧ cubicalRadius (y - x) ≤ 3 * R := by
  have hc := s18_continuous_cubicalRadius_sub x
  have hsub : closure (o1wBuf x R) ⊆
      {y : Space d | R / 2 ≤ cubicalRadius (y - x) ∧ cubicalRadius (y - x) ≤ 3 * R} :=
    closure_minimal (fun _ hy => ⟨hy.1.le, hy.2.le⟩)
      ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const))
  exact hsub hy

theorem o1w_closure_buf (x : Space d) {R : ℝ} (hR : 0 < R) :
    closure (o1wBuf x R) ⊆ cappedConstraint x R := by
  intro y hy
  obtain ⟨h1, h2⟩ := o1w_closure_buf_bounds x R hy
  exact ⟨by linarith, by linarith⟩

theorem o1w_frontier_buf (x : Space d) (R : ℝ) : frontier (o1wBuf x R) ⊆ o1wExit x R := by
  intro y hy
  obtain ⟨h1, h2⟩ := o1w_closure_buf_bounds x R hy.1
  have hnot : y ∉ o1wBuf x R := by
    simpa only [(o1w_buf_open x R).interior_eq] using hy.2
  by_cases hl : R / 2 < cubicalRadius (y - x)
  · right
    have : ¬ cubicalRadius (y - x) < 3 * R := fun h => hnot ⟨hl, h⟩
    linarith
  · left
    linarith

theorem o1w_mid1_buf (x : Space d) {R : ℝ} (hR : 0 < R) : o1wMid1 x R ⊆ o1wBuf x R := by
  intro y hy
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem o1w_exit_compact (x : Space d) {R : ℝ} (hR : 0 < R) : IsCompact (o1wExit x R) := by
  have hc := s18_continuous_cubicalRadius_sub x
  have hcl : IsClosed (o1wExit x R) :=
    (isClosed_eq hc continuous_const).union (isClosed_eq hc continuous_const)
  refine (isCompact_cappedConstraint x R).of_isClosed_subset hcl fun y hy => ?_
  rcases hy with h | h
  · exact ⟨by rw [h]; linarith, by rw [h]; linarith⟩
  · exact ⟨by rw [h]; linarith, by rw [h]; linarith⟩

/-- **The exit barrier**: a lower semicontinuous metric is bounded below on the compact set (middle shell) ×
(exit set), whose two factors are disjoint. -/
theorem o1w_barrier (A : LSCMetric (Space d)) (x : Space d) {R : ℝ} (hR : 0 < R) :
    ∃ β : ℝ, 0 < β ∧ ∀ y ∈ o1wMid1 x R, ∀ z ∈ o1wExit x R, ENNReal.ofReal β ≤ A (y, z) := by
  by_cases hne : (o1wMid1 x R ×ˢ o1wExit x R).Nonempty
  · obtain ⟨q, hq, hmin⟩ := (A.lowerSemicontinuous.lowerSemicontinuousOn _).exists_isMinOn hne
      ((isCompact_o1wMid1 x R).prod (o1w_exit_compact x hR))
    have hne' : q.1 ≠ q.2 := by
      intro h
      have h1 := hq.1.1
      have h1' := hq.1.2
      rw [h] at h1 h1'
      rcases hq.2 with h2 | h2 <;> · rw [h2] at h1 h1'; linarith
    have hpos : 0 < A q := by
      rcases eq_or_ne (A q) 0 with h0 | h0
      · exact absurd ((A.toExtMetric.eq_zero_iff q.1 q.2).1 h0) hne'
      · exact pos_iff_ne_zero.2 h0
    obtain ⟨β, -, hβ, hβq⟩ := ENNReal.lt_iff_exists_real_btwn.1 hpos
    have hβpos : 0 < β := by
      by_contra hb
      rw [ENNReal.ofReal_of_nonpos (not_lt.1 hb)] at hβ
      exact lt_irrefl _ hβ
    refine ⟨β, hβpos, fun y hy z hz => ?_⟩
    exact hβq.le.trans (isMinOn_iff.1 hmin (y, z) ⟨hy, hz⟩)
  · exact ⟨1, one_pos, fun y hy z hz => absurd ⟨(y, z), hy, hz⟩ hne⟩
/-- **Lemma 13.30's localization, deterministic core.** -/
theorem o1w_loc_det (A : LSCMetric (Space d)) (B : ExtMetric (Space d)) {cs C : ℝ}
    (hcomp : MetricComparable A.toExtMetric B cs C)
    (hAlen : S18LengthMetricInput A.toExtMetric) (hAval : Continuous A.toExtMetric.val)
    (hBden : S16LocalRationalDensityInput B)
    {x : Space d} {R c c₀ s AH : ℝ} (hR : 0 < R) (hc : 0 < c) (hcc : 1 < c * c₀)
    (hW : O1MidWitness B A.toExtMetric x R c s AH) :
    ∃ a L : ℝ, 0 < a ∧ L ≤ c₀ * a ∧ Nonempty (O1Wit A B (o1wMid x R) a L) := by
  obtain ⟨a₀, b₀, hcap, hlt⟩ := hW
  have hcs : 0 < cs := hcomp.lower_pos
  have hc₀ : 0 < c₀ := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨β, hβ, hbar⟩ := o1w_barrier A x hR
  -- the length budget `ℓ`
  set m : ℝ≥0∞ := B.internal (o1wMid1 x R) (a₀, b₀) with hmdef
  set α : ℝ≥0∞ := A.toExtMetric.internal (cappedConstraint x R) (o1wInc a₀, o1wInc b₀) with hαdef
  have hmtop : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcap
  set m₀ : ℝ := m.toReal with hm₀def
  have hm : ENNReal.ofReal m₀ = m := ENNReal.ofReal_toReal hmtop
  have hm0 : 0 ≤ m₀ := ENNReal.toReal_nonneg
  have hlt' : ENNReal.ofReal (c * m₀) < α := by
    rw [ENNReal.ofReal_mul hc.le, hm]
    exact hlt
  obtain ⟨ℓ, hmℓ, hcℓ⟩ : ∃ ℓ : ℝ, m < ENNReal.ofReal ℓ ∧ ENNReal.ofReal (c * ℓ) < α := by
    rcases eq_or_ne α ⊤ with hα | hα
    · refine ⟨m₀ + 1, ?_, ?_⟩
      · rw [← hm]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      · rw [hα]
        exact ENNReal.ofReal_lt_top
    · set α₀ : ℝ := α.toReal with hα₀def
      have hα' : ENNReal.ofReal α₀ = α := ENNReal.ofReal_toReal hα
      rw [← hα'] at hlt'
      have h1 : c * m₀ < α₀ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hlt'
      have hα0 : 0 < α₀ := lt_of_le_of_lt (by positivity) h1
      refine ⟨(m₀ + α₀ / c) / 2, ?_, ?_⟩
      · rw [← hm]
        have : m₀ < α₀ / c := by rw [lt_div_iff₀ hc]; linarith
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
      · rw [← hα']
        have : c * ((m₀ + α₀ / c) / 2) = (c * m₀ + α₀) / 2 := by field_simp
        exact (ENNReal.ofReal_lt_ofReal_iff hα0).2 (by rw [this]; linarith)
  -- a near-minimal path, unit speed
  have hint : internalEDist (B.pt '' o1wMid1 x R) (B.pt a₀) (B.pt b₀) < ENNReal.ofReal ℓ := hmℓ
  unfold internalEDist at hint
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 hint
  have hLne : pathLength γ.1 ≠ ⊤ := (hγ.trans ENNReal.ofReal_lt_top).ne
  obtain ⟨P, hPu, hPc, hP0, hPL, hPr⟩ := exists_unitSpeed_of_path γ.1 hLne
  set Lγ : ℝ := (pathLength γ.1).toReal with hLγdef
  have hL0 : 0 ≤ Lγ := ENNReal.toReal_nonneg
  have hLℓ : Lγ < ℓ := ENNReal.toReal_lt_of_lt_ofReal hγ
  have hPmid : ∀ τ ∈ Icc 0 Lγ, B.val (P τ) ∈ o1wMid1 x R := by
    intro τ hτ
    obtain ⟨s', hs'⟩ := hPr τ hτ
    obtain ⟨y, hy, hyeq⟩ := γ.2 s'
    rw [← hs', ← hyeq]
    exact hy
  -- the number of pieces
  obtain ⟨N, hN⟩ := exists_nat_gt (c * Lγ / β)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  set Δ : ℝ := Lγ / N with hΔdef
  have hΔ0 : 0 ≤ Δ := by positivity
  have hcΔ : c * Δ < β := by
    rw [div_lt_iff₀ hβ] at hN
    rw [hΔdef, mul_div_assoc', div_lt_iff₀ hNpos]
    linarith
  have hNΔ : (N : ℝ) * Δ = Lγ := by rw [hΔdef]; field_simp
  -- the nodes
  set t : ℕ → ℝ := fun i => min ((i : ℝ) * Δ) Lγ with htdef
  have htmem : ∀ i, t i ∈ Icc 0 Lγ := fun i => ⟨le_min (by positivity) hL0, min_le_right _ _⟩
  have ht_le : ∀ i, i ≤ N → t i = i * Δ := by
    intro i hi
    apply min_eq_left
    have : (i : ℝ) ≤ N := by exact_mod_cast hi
    calc (i : ℝ) * Δ ≤ N * Δ := mul_le_mul_of_nonneg_right this hΔ0
      _ = Lγ := hNΔ
  set Q : ℝ → Space d := fun τ => B.val (P τ) with hQdef
  set f : ℕ → cappedConstraint x R := fun i => ⟨Q (t i), o1wMid1_sub x R (hPmid _ (htmem i))⟩
    with hfdef
  have hf0 : f 0 = o1wInc a₀ := by
    apply Subtype.ext
    have h0 : t 0 = 0 := by simp [htdef, hL0]
    show B.val (P (t 0)) = (a₀ : Space d)
    rw [h0, hP0]
    rfl
  have hfN : f N = o1wInc b₀ := by
    apply Subtype.ext
    show B.val (P (t N)) = (b₀ : Space d)
    rw [ht_le N le_rfl, hNΔ, hPL]
    rfl
  -- the chain and the selected piece
  have hchain : ∀ n, A.toExtMetric.internal (cappedConstraint x R) (f 0, f n) ≤
      ∑ i ∈ Finset.range n, A.toExtMetric.internal (cappedConstraint x R) (f i, f (i + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact (A.toExtMetric.internal_triangle _ (f 0) (f n) (f (n + 1))).trans
        (add_le_add ih le_rfl)
  have hsel : ∃ i < N, ENNReal.ofReal (c * Δ) <
      A.toExtMetric.internal (cappedConstraint x R) (f i, f (i + 1)) := by
    by_contra hno
    push Not at hno
    have h1 := hchain N
    rw [hf0, hfN] at h1
    have h2 : ∑ i ∈ Finset.range N, A.toExtMetric.internal (cappedConstraint x R) (f i, f (i + 1)) ≤
        ∑ _i ∈ Finset.range N, ENNReal.ofReal (c * Δ) :=
      Finset.sum_le_sum fun i hi => hno i (Finset.mem_range.1 hi)
    have h3 : ∑ _i ∈ Finset.range N, ENNReal.ofReal (c * Δ) = ENNReal.ofReal (c * Lγ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      rw [← hNΔ]
      ring
    have h4 : ENNReal.ofReal (c * Lγ) ≤ ENNReal.ofReal (c * ℓ) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hLℓ.le hc.le)
    exact absurd (h1.trans (h2.trans (h3.le.trans h4))) (not_le.2 hcℓ)
  obtain ⟨i, hiN, hi⟩ := hsel
  have hti : t i = i * Δ := ht_le i hiN.le
  have hti1 : t (i + 1) = ((i + 1 : ℕ) : ℝ) * Δ := ht_le (i + 1) hiN
  have hle : t i ≤ t (i + 1) := by
    rw [hti, hti1]
    push_cast
    nlinarith
  set u : Space d := Q (t i) with hudef
  set v : Space d := Q (t (i + 1)) with hvdef
  have huM : u ∈ o1wMid1 x R := hPmid _ (htmem i)
  have hvM : v ∈ o1wMid1 x R := hPmid _ (htmem (i + 1))
  -- the global bound through the barrier
  have hglob : ENNReal.ofReal (c * Δ) < A (u, v) := by
    by_cases hsh : A.toExtMetric (u, v) < ENNReal.ofReal β
    · have heq := constrained_eq_global_of_below_exit_barrier A.toExtMetric hAlen hAval
        (cappedConstraint x R) (o1wBuf x R) (o1wExit x R) (o1w_buf_open x R) (o1w_closure_buf x hR)
        (o1w_frontier_buf x R) (f i) (f (i + 1)) (o1w_mid1_buf x hR huM) (B := ENNReal.ofReal β)
        (fun z hz => hbar u huM z hz) hsh
      have h' : A (u, v) = A.toExtMetric.internal (cappedConstraint x R) (f i, f (i + 1)) :=
        heq.symm
      rw [h']
      exact hi
    · push Not at hsh
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hβ).2 hcΔ) hsh
  -- the piece in `B`
  have hMidMreg : o1wMid1 x R ⊆ o1wMid x R := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hpiece : internalEDist (B.pt '' o1wMid x R) (B.pt u) (B.pt v) ≤ ENNReal.ofReal Δ := by
    have hsub : Icc (t i) (t (i + 1)) ⊆ Icc 0 Lγ := Icc_subset_Icc (htmem i).1 (htmem (i + 1)).2
    have hlen : B.len Q (t i) (t (i + 1)) = ENNReal.ofReal (t (i + 1) - t i) :=
      e24_unitSpeed_len B (P := Q) hPu (htmem i).1 hle (htmem (i + 1)).2
    calc internalEDist (B.pt '' o1wMid x R) (B.pt u) (B.pt v)
        = internalEDist (B.pt '' o1wMid x R) (P (t i)) (P (t (i + 1))) := rfl
      _ ≤ curveLength P (t i) (t (i + 1)) :=
          internalEDist_le_curveLength hle (hPc.mono hsub)
            (fun τ hτ => ⟨B.val (P τ), hMidMreg (hPmid τ (hsub hτ)), rfl⟩)
      _ = ENNReal.ofReal (t (i + 1) - t i) := hlen
      _ = ENNReal.ofReal Δ := by
          rw [hti, hti1]
          push_cast
          ring_nf
  -- the ends are distinct and nonsingular
  have huv : u ≠ v := by
    intro h
    have h0 : A (u, v) = 0 := by rw [h]; exact A.toExtMetric.self v
    rw [h0] at hglob
    exact not_lt_zero hglob
  have hBuv : B (u, v) < ⊤ :=
    lt_of_le_of_lt ((edist_le_internalEDist _ _ _).trans hpiece) ENNReal.ofReal_lt_top
  have hnsu : B.Nonsingular u := ⟨v, huv.symm, hBuv⟩
  have hnsv : B.Nonsingular v := ⟨u, huv, by show B (v, u) < ⊤; rw [B.comm]; exact hBuv⟩
  have hΔpos : 0 < Δ := by
    rcases hΔ0.lt_or_eq with h | h
    · exact h
    · exfalso
      apply huv
      have h1 : t i = t (i + 1) := by rw [hti, hti1, ← h]; ring
      show Q (t i) = Q (t (i + 1))
      rw [h1]
  -- the open middle
  set U : Set (Space d) := {y | 3 / 4 * R < cubicalRadius (y - x) ∧ cubicalRadius (y - x) < 9 / 4 * R}
    with hUdef
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const (s18_continuous_cubicalRadius_sub x)).inter
      (isOpen_lt (s18_continuous_cubicalRadius_sub x) continuous_const)
  have hUM : U ⊆ o1wMid x R := fun y hy => ⟨hy.1.le, hy.2.le⟩
  have huU : u ∈ U := ⟨by linarith [huM.1], by linarith [huM.2]⟩
  have hvU : v ∈ U := ⟨by linarith [hvM.1], by linarith [hvM.2]⟩
  -- the access accuracy
  have hden : 0 < 4 + 2 * c₀ / cs := by positivity
  set η : ℝ := Δ * (c * c₀ - 1) / (4 + 2 * c₀ / cs) with hηdef
  have hη : 0 < η := div_pos (mul_pos hΔpos (by linarith)) hden
  have hkey : η * (4 + 2 * c₀ / cs) = Δ * (c * c₀ - 1) := by
    rw [hηdef]
    field_simp
  obtain ⟨qm, hqmU, hqm⟩ := hBden U hUopen ⟨u, huU⟩ hnsu η hη
  obtain ⟨qp, hqpU, hqp⟩ := hBden U hUopen ⟨v, hvU⟩ hnsv η hη
  -- the ratio
  have hratio : Δ + 3 * η ≤ c₀ * (c * Δ - 2 * η / cs) := by
    have h2 : c₀ * (c * Δ - 2 * η / cs) - (Δ + 3 * η) =
        Δ * (c * c₀ - 1) - η * (3 + 2 * c₀ / cs) := by ring
    have h3 : Δ * (c * c₀ - 1) - η * (3 + 2 * c₀ / cs) = η := by
      rw [← hkey]
      ring
    linarith
  have ha : 0 < c * Δ - 2 * η / cs := by
    by_contra hn
    push Not at hn
    have : c₀ * (c * Δ - 2 * η / cs) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₀.le hn
    linarith
  -- the access costs in `A`
  have hacc : ∀ (y : Space d) (hy : y ∈ U) (q : Fin d → ℚ) (hq : ratPt q ∈ U),
      B.internal U (⟨y, hy⟩, ⟨ratPt q, hq⟩) < ENNReal.ofReal η →
      A (y, ratPt q) ≤ ENNReal.ofReal (η / cs) := by
    intro y hy q hq h
    have h1 : ENNReal.ofReal cs * A (y, ratPt q) ≤ ENNReal.ofReal η :=
      (hcomp.lower y (ratPt q)).trans ((B.le_internal U _).trans h.le)
    by_contra hn
    push Not at hn
    have hcs0 : ENNReal.ofReal cs ≠ 0 := by
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hcs
    have h2 := ENNReal.mul_lt_mul_left hcs0 ENNReal.ofReal_ne_top hn
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ η hcs.ne', mul_comm (A (y, ratPt q))] at h2
    exact absurd (h2.trans_le h1) (lt_irrefl _)
  -- the `B`-path between the rational ends
  have hpath : internalEDist (B.pt '' o1wMid x R) (B.pt (ratPt qm)) (B.pt (ratPt qp)) <
      ENNReal.ofReal (Δ + 3 * η) := by
    have h1 : internalEDist (B.pt '' o1wMid x R) (B.pt (ratPt qm)) (B.pt u) ≤ ENNReal.ofReal η := by
      rw [internalEDist_comm]
      exact ((internalEDist_anti (image_mono hUM) _ _).trans_lt hqm).le
    have h3 : internalEDist (B.pt '' o1wMid x R) (B.pt v) (B.pt (ratPt qp)) ≤ ENNReal.ofReal η :=
      ((internalEDist_anti (image_mono hUM) _ _).trans_lt hqp).le
    calc internalEDist (B.pt '' o1wMid x R) (B.pt (ratPt qm)) (B.pt (ratPt qp))
        ≤ internalEDist (B.pt '' o1wMid x R) (B.pt (ratPt qm)) (B.pt u) +
            internalEDist (B.pt '' o1wMid x R) (B.pt u) (B.pt (ratPt qp)) :=
          internalEDist_triangle _ _ _ _
      _ ≤ internalEDist (B.pt '' o1wMid x R) (B.pt (ratPt qm)) (B.pt u) +
            (internalEDist (B.pt '' o1wMid x R) (B.pt u) (B.pt v) +
              internalEDist (B.pt '' o1wMid x R) (B.pt v) (B.pt (ratPt qp))) :=
          add_le_add le_rfl (internalEDist_triangle _ _ _ _)
      _ ≤ ENNReal.ofReal η + (ENNReal.ofReal Δ + ENNReal.ofReal η) := by gcongr
      _ = ENNReal.ofReal (Δ + 2 * η) := by
          rw [← ENNReal.ofReal_add hΔ0 hη.le, ← ENNReal.ofReal_add hη.le (by positivity)]
          ring_nf
      _ < ENNReal.ofReal (Δ + 3 * η) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  -- the global lower bound between the rational ends
  have hlow : ENNReal.ofReal (c * Δ - 2 * η / cs) < A (ratPt qm, ratPt qp) := by
    by_contra hle'
    push Not at hle'
    have hqmA := hacc u huU qm hqmU hqm
    have hqpA := hacc v hvU qp hqpU hqp
    have htri : A (u, v) ≤ A (u, ratPt qm) + A (ratPt qm, ratPt qp) + A (ratPt qp, v) := by
      calc A (u, v) ≤ A (u, ratPt qm) + A (ratPt qm, v) := A.toExtMetric.triangle _ _ _
        _ ≤ A (u, ratPt qm) + (A (ratPt qm, ratPt qp) + A (ratPt qp, v)) :=
            add_le_add le_rfl (A.toExtMetric.triangle _ _ _)
        _ = _ := (add_assoc _ _ _).symm
    have hqpA' : A (ratPt qp, v) ≤ ENNReal.ofReal (η / cs) := by
      have hcm : A (ratPt qp, v) = A (v, ratPt qp) := A.toExtMetric.comm _ _
      rw [hcm]
      exact hqpA
    have hsum : A (u, v) ≤ ENNReal.ofReal (c * Δ) := by
      calc A (u, v) ≤ _ := htri
        _ ≤ ENNReal.ofReal (η / cs) + ENNReal.ofReal (c * Δ - 2 * η / cs) +
              ENNReal.ofReal (η / cs) := by gcongr
        _ = ENNReal.ofReal (c * Δ) := by
            rw [← ENNReal.ofReal_add (by positivity) ha.le,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
    exact absurd hglob (not_lt.2 hsum)
  exact ⟨c * Δ - 2 * η / cs, Δ + 3 * η, ha, hratio,
    ⟨⟨qm, qp, hUM hqmU, hUM hqpU, hpath, hlow⟩⟩⟩

end Det

end PositiveQMetric

#print axioms PositiveQMetric.o1w_barrier
#print axioms PositiveQMetric.o1w_loc_det
