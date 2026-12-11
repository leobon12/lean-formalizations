import ConformalDimension.Radial.PB9Anchors

/-!
# The mark cause on buffered cores (packet PB9; blueprint B §B8, Steps 2, 5, 6)

For cores `I_i = [b_i, c_i] ⊆ [0, U]` (`i ∈ S`) followed by buffers `[c_i, c_i + c₁A_i]`, pairwise disjoint, on the
event that the range is short (`t(U) ≤ X`), every buffer has physical duration `≥ H₀ + 2` and every core carries a
large mark (`sup_{u ∈ I_i} M(t(u)) > e^{vA_i}`), we bound

  `P_*(…) ≤ e^{εX} e^{−qvΣA} K^{|S|}`    (`measure_cause_le`).

Proof (blueprint B8.1 Steps 2, 5, 6, combined: the radial and the residual factor are handled in one expectation).
Enumerate `S` in increasing order of `b` (`e : Fin N → ℕ`). If `M(t(u)) > e^{vA_i}` for some `u ∈ I_i`, then with
`j = ⌊t(u) − t(b_i)⌋` and the window `[T, T+1]`, `T = t(b_i) + j`, Lemma B6.2 (window form, PB7) gives
`e^{vA_i} < e^{c₃ Ξ_T} M^⊥(g(e^{σ}·))` with `σ = cellAnchor(T) + E`, `E ∈ {0, 1}`; hence
`1 ≤ e^{−qvA_i} e^{qc₃ Ξ_T} M^⊥(g(e^σ·))^q`. Weighting the tuples `τ = (J, E)` by `e^{−εJ_n}` and using
`Σ_n J_n ≤ t(U) ≤ X`:

  `1 ≤ e^{εX} e^{−qvΣA} Σ_τ (∏_n e^{−εJ_n}) Φ_τ`,   `Φ_τ = 1_{G_J} e^{β Σ_n Ξ_{T_n}} ∏_n M^⊥(g(e^{σ_n}·))^q`,

(`one_le_sum_tupleTerm`). On `G_J` the scales `σ_n` are `H₀`-separated (`tupleScale_sep`), so
`E_* Φ_τ ≤ K_res^N E_* φ_J ≤ K_res^N K_β^N` (`lintegral_mul_prod_distDilate_palm_le`,
`lintegral_prod_resMark_rpow_le`, `lintegral_anchorWeight_le`), and `Σ_τ ∏_n e^{−εJ_n} ≤ (2/(1 − e^{−ε}))^N`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ConformalDimension.Radial.PB9

open HigherDimLQGMetric

variable {d : ℕ}

/-- The residual scale of a tuple: `σ_n = cellAnchor(t(b_{e n}) + J_n) + E_n`. -/
def tupleScale (ξ a : ℝ) {N : ℕ} (e : Fin N → ℕ) (b : ℕ → ℝ) (J E : Fin N → ℕ) (n : Fin N)
    (ω : envSpace d) : ℝ :=
  Marks.cellAnchor (tClock ξ a ω (b (e n)) + J n) ω + E n

theorem measurable_tupleScale {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) {N : ℕ} (e : Fin N → ℕ) (b : ℕ → ℝ)
    (J E : Fin N → ℕ) (n : Fin N) : Measurable (tupleScale (d := d) ξ a e b J E n) :=
  (Marks.measurable_cellAnchor.comp (f := fun ω : envSpace d => ((tClock ξ a ω (b (e n)) + J n, ω) :
    ℝ × envSpace d)) (((measurable_tClock_at hξ ha _).add_const _).prodMk measurable_id)).add_const _

/-- **Separation of the residual scales on the anchor event** (`D' = H₀ + 2`). -/
theorem tupleScale_sep {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) {N : ℕ} {e : Fin N → ℕ} {b c A : ℕ → ℝ} {c₁ : ℝ}
    (hsort : ∀ n m : Fin N, n < m → c (e n) + c₁ * A (e n) ≤ b (e m)) {J E : Fin N → ℕ} (hE : ∀ n, E n ≤ 1)
    {ω : envSpace d} (hω : ω ∈ anchorSet ξ a e b c A c₁ (resSep + 2) J) :
    ∀ n m, n ≠ m → resSep ≤ |tupleScale ξ a e b J E n ω - tupleScale ξ a e b J E m ω| := by
  obtain ⟨-, hshort, hJ⟩ := hω
  have hmono := (strictMono_tClock hξ ha ω).monotone
  have key : ∀ n m : Fin N, n < m → resSep ≤ tupleScale ξ a e b J E m ω - tupleScale ξ a e b J E n ω := by
    intro n m hnm
    unfold tupleScale
    have h1 := Marks.le_cellAnchor (tClock ξ a ω (b (e m)) + J m) ω
    have h2 := Marks.cellAnchor_lt_add_one (tClock ξ a ω (b (e n)) + J n) ω
    have h3 : (E n : ℝ) ≤ 1 := by exact_mod_cast hE n
    have h4 : (0 : ℝ) ≤ E m := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ J m := Nat.cast_nonneg _
    have h6 := hJ n
    have h7 := hshort n
    have h8 := hmono (hsort n m hnm)
    linarith
  intro n m hnm
  rcases lt_or_gt_of_ne hnm with h | h
  · rw [abs_sub_comm]; exact (key n m h).trans (le_abs_self _)
  · exact (key m n h).trans (le_abs_self _)

/-- **The term of a tuple** `τ = (J, E)`: `Φ_τ = φ_J · ∏_n R(g(e^{σ_n} ·))^q`. -/
def tupleTerm (R : DistRd d → ℝ≥0∞) (q ξ a β : ℝ) {N : ℕ} (e : Fin N → ℕ) (b c A : ℕ → ℝ) (c₁ D' : ℝ)
    (τ : Fin N → ℕ × ℕ) (ω : envSpace d) : ℝ≥0∞ :=
  anchorWeight ξ a β e b c A c₁ D' (fun n => (τ n).1) ω *
    ∏ n, R (distDilate (tupleScale ξ a e b (fun n => (τ n).1) (fun n => (τ n).2) n ω) ω.2.1) ^ q

theorem measurable_tupleTerm {R : DistRd d → ℝ≥0∞} (hR : Measurable R) (q : ℝ) {ξ a : ℝ} (hξ : 0 < ξ)
    (ha : 0 < a) (β : ℝ) {N : ℕ} (e : Fin N → ℕ) (b c A : ℕ → ℝ) (c₁ D' : ℝ) (τ : Fin N → ℕ × ℕ) :
    Measurable (tupleTerm R q ξ a β e b c A c₁ D' τ) := by
  refine (measurable_anchorWeight hξ ha β e b c A c₁ D' _).mul ?_
  refine Finset.measurable_prod _ fun n _ => ?_
  have h1 : Measurable fun ω : envSpace d =>
      ((tupleScale ξ a e b (fun n => (τ n).1) (fun n => (τ n).2) n ω, ω.2.1) : ℝ × DistRd d) :=
    (measurable_tupleScale hξ ha e b _ _ n).prodMk (measurable_fst.comp measurable_snd)
  have h2 : Measurable fun ω : envSpace d =>
      distDilate (tupleScale ξ a e b (fun n => (τ n).1) (fun n => (τ n).2) n ω) ω.2.1 :=
    measurable_distDilate_uncurry.comp h1
  have h3 : Measurable fun ω : envSpace d =>
      R (distDilate (tupleScale ξ a e b (fun n => (τ n).1) (fun n => (τ n).2) n ω) ω.2.1) := hR.comp h2
  exact h3.pow_const q

/-- From `e^α < e^β z`: `1 ≤ e^{−qα} e^{qβ} z^q` (`q > 0`). -/
theorem one_le_exp_mul_rpow {α β' : ℝ} {z : ℝ≥0∞} {q : ℝ} (hq : 0 < q)
    (h : ENNReal.ofReal (Real.exp α) < ENNReal.ofReal (Real.exp β') * z) :
    1 ≤ ENNReal.ofReal (Real.exp (-(q * α))) * (ENNReal.ofReal (Real.exp (q * β')) * z ^ q) := by
  rcases eq_or_ne z ⊤ with rfl | hz
  · rw [ENNReal.top_rpow_of_pos hq, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne',
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne']
    exact le_top
  · have hz' : z = ENNReal.ofReal z.toReal := (ENNReal.ofReal_toReal hz).symm
    set y := z.toReal with hy
    have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
    rw [hz', ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h
    have h' : Real.exp α < Real.exp β' * y := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos _).le).1 h
    have hlt : Real.exp (α - β') < y := by
      rw [Real.exp_sub, div_lt_iff₀ (Real.exp_pos _)]; linarith
    have hpow : Real.exp ((α - β') * q) ≤ y ^ q := by
      rw [Real.exp_mul]; exact Real.rpow_le_rpow (Real.exp_pos _).le hlt.le hq.le
    rw [hz', ENNReal.ofReal_rpow_of_nonneg hy0 hq.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 : ℝ) = Real.exp (-(q * α)) * (Real.exp (q * β') * Real.exp ((α - β') * q)) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero.symm
      _ ≤ Real.exp (-(q * α)) * (Real.exp (q * β') * y ^ q) := by gcongr

/-- **Pointwise lower bound** (blueprint B8.1, Steps 2, 5, 6 combined). At a good `ω` with the window bound of
Lemma B6.2 (`hW`), on the event "short range (`t(U) ≤ X`), long buffers, a large mark on every core":
`1 ≤ e^{εX} e^{−qvΣA} Σ_τ (∏_n e^{−ε J_n}) Φ_τ(ω)`. -/
theorem one_le_sum_tupleTerm {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) {R : DistRd d → ℝ≥0∞} {q : ℝ} (hq : 0 < q)
    {c₃ ε : ℝ} (hε : 0 < ε) {Mk : ℝ → envSpace d → ℝ≥0∞} {ω : envSpace d} (hg : ω ∈ goodSet d a)
    (hW : ∀ T t : ℝ, t ∈ Icc T (T + 1) →
      Mk t ω ≤ ENNReal.ofReal (Real.exp (c₃ * radialXi ω.1 T)) * R (distDilate (Marks.cellAnchor t ω) ω.2.1))
    {S : Finset ℕ} {N : ℕ} {e : Fin N → ℕ} (he : ∀ n, e n ∈ S)
    (hsumS : ∀ f : ℕ → ℝ, ∑ i ∈ S, f i = ∑ n, f (e n))
    {b c A : ℕ → ℝ} {c₁ D' U X v : ℝ} (hX : 0 ≤ X) (hbc : ∀ i ∈ S, b i ≤ c i)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) (hrange : ∀ i ∈ S, 0 ≤ b i ∧ c i ≤ U)
    (hU : tClock ξ a ω U ≤ X) (hshort : ∀ i ∈ S, D' ≤ tClock ξ a ω (c i + c₁ * A i) - tClock ξ a ω (c i))
    (hcause : ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i), ENNReal.ofReal (Real.exp (v * A i)) < Mk (tClock ξ a ω u) ω) :
    1 ≤ ENNReal.ofReal (Real.exp (ε * X)) * ENNReal.ofReal (Real.exp (-(q * v * ∑ i ∈ S, A i))) *
      ∑ τ ∈ Fintype.piFinset (fun _ : Fin N => Finset.range (⌊X⌋₊ + 1) ×ˢ Finset.range 2),
        (∏ n, ENNReal.ofReal (Real.exp (-(ε * (τ n).1)))) * tupleTerm R q ξ a (q * c₃) e b c A c₁ D' τ ω := by
  classical
  set t := tClock ξ a ω with ht
  have hmono : Monotone t := (strictMono_tClock hξ ha ω).monotone
  -- the total physical duration of the cores is at most `X`
  have hdur : ∑ n, (t (c (e n)) - t (b (e n))) ≤ X := by
    rw [← hsumS fun i => t (c i) - t (b i)]
    rcases S.eq_empty_or_nonempty with hS0 | ⟨i₀, hi₀⟩
    · rw [hS0, Finset.sum_empty]; exact hX
    · have h01 : (0 : ℝ) ≤ U := ((hrange i₀ hi₀).1.trans (hbc i₀ hi₀)).trans (hrange i₀ hi₀).2
      have := sum_sub_le_of_disjoint hmono S b c hbc hdisj h01 fun i hi => hrange i hi
      have h0 : t 0 = 0 := tClock_zero hξ ha ω
      linarith
  have hdur1 : ∀ n, t (c (e n)) - t (b (e n)) ≤ X := fun n => by
    refine le_trans ?_ hdur
    exact Finset.single_le_sum (f := fun n => t (c (e n)) - t (b (e n)))
      (fun m _ => sub_nonneg.2 (hmono (hbc _ (he m)))) (Finset.mem_univ n)
  -- the large marks, their windows and anchors
  choose u hu hlt using fun n : Fin N => hcause (e n) (he n)
  set j : Fin N → ℕ := fun n => ⌊t (u n) - t (b (e n))⌋₊ with hj
  set T : Fin N → ℝ := fun n => t (b (e n)) + j n with hT
  have hj1 : ∀ n, (j n : ℝ) ≤ t (u n) - t (b (e n)) := fun n => Nat.floor_le (sub_nonneg.2 (hmono (hu n).1))
  have hj2 : ∀ n, t (u n) - t (b (e n)) < j n + 1 := fun n => Nat.lt_floor_add_one _
  have hTu : ∀ n, t (u n) ∈ Icc (T n) (T n + 1) := fun n => by
    have := hj1 n; have := hj2 n
    constructor <;> simp only [hT] <;> linarith
  have hjc : ∀ n, (j n : ℝ) ≤ t (c (e n)) - t (b (e n)) := fun n => by
    have := hj1 n; have := hmono (hu n).2; linarith
  set E : Fin N → ℕ := fun n =>
    if Marks.cellAnchor (t (u n)) ω = Marks.cellAnchor (T n) ω then 0 else 1 with hE
  have hEσ : ∀ n, Marks.cellAnchor (t (u n)) ω = Marks.cellAnchor (T n) ω + (E n : ℝ) := fun n => by
    rcases Marks.cellAnchor_eq_or ω (hTu n) with h | h
    · simp [hE, h]
    · by_cases h' : Marks.cellAnchor (t (u n)) ω = Marks.cellAnchor (T n) ω
      · rw [h'] at h; linarith
      · simp [hE, h]
  have hE2 : ∀ n, E n < 2 := fun n => by simp only [hE]; split_ifs <;> norm_num
  set τ₀ : Fin N → ℕ × ℕ := fun n => (j n, E n) with hτ₀
  have hτ₀mem : τ₀ ∈ Fintype.piFinset (fun _ : Fin N => Finset.range (⌊X⌋₊ + 1) ×ˢ Finset.range 2) := by
    refine Fintype.mem_piFinset.2 fun n => Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 (hE2 n)⟩
    exact Nat.lt_succ_of_le (Nat.le_floor ((hjc n).trans (hdur1 n)))
  -- the per-core inequality
  have hkey : ∀ n, 1 ≤ ENNReal.ofReal (Real.exp (-(q * (v * A (e n))))) *
      (ENNReal.ofReal (Real.exp (q * (c₃ * radialXi ω.1 (T n)))) *
        R (distDilate (Marks.cellAnchor (T n) ω + E n) ω.2.1) ^ q) := fun n => by
    refine one_le_exp_mul_rpow hq ?_
    calc ENNReal.ofReal (Real.exp (v * A (e n))) < Mk (t (u n)) ω := hlt n
      _ ≤ _ := hW (T n) (t (u n)) (hTu n)
      _ = _ := by rw [hEσ n]
  -- the term of `τ₀`
  have hmemG : ω ∈ anchorSet ξ a e b c A c₁ D' j :=
    ⟨hg, fun n => hshort (e n) (he n), hjc⟩
  have hterm : tupleTerm R q ξ a (q * c₃) e b c A c₁ D' τ₀ ω = ∏ n, (ENNReal.ofReal (Real.exp
      (q * (c₃ * radialXi ω.1 (T n)))) * R (distDilate (Marks.cellAnchor (T n) ω + E n) ω.2.1) ^ q) := by
    rw [Finset.prod_mul_distrib]
    unfold tupleTerm anchorWeight
    congr 1
    · rw [indicator_of_mem hmemG, Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun n _ => (Real.exp_pos _).le]
      refine Finset.prod_congr rfl fun n _ => ?_
      congr 2
      ring
  -- assembly
  set a' : Fin N → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.exp (ε * j n)) with ha'
  set w : Fin N → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.exp (-(ε * j n))) with hw
  set p : Fin N → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.exp (-(q * (v * A (e n))))) with hp
  set x : Fin N → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.exp (q * (c₃ * radialXi ω.1 (T n)))) *
    R (distDilate (Marks.cellAnchor (T n) ω + E n) ω.2.1) ^ q with hx
  have haw : ∀ n, a' n * w n = 1 := fun n => by
    simp only [ha', hw]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  have hA : ∏ n, a' n ≤ ENNReal.ofReal (Real.exp (ε * X)) := by
    simp only [ha']
    rw [← ENNReal.ofReal_prod_of_nonneg fun n _ => (Real.exp_pos _).le, ← Real.exp_sum]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    exact (Finset.sum_le_sum fun n _ => hjc n).trans hdur
  have hP : ∏ n, p n = ENNReal.ofReal (Real.exp (-(q * v * ∑ i ∈ S, A i))) := by
    simp only [hp]
    rw [← ENNReal.ofReal_prod_of_nonneg fun n _ => (Real.exp_pos _).le, ← Real.exp_sum, hsumS A]
    congr 2
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  have hW' : ∏ n, w n = ∏ n, ENNReal.ofReal (Real.exp (-(ε * (τ₀ n).1))) := rfl
  calc (1 : ℝ≥0∞) ≤ ∏ n, (a' n * w n * (p n * x n)) := by
        refine Finset.one_le_prod fun n _ => ?_
        rw [haw n, one_mul]
        exact hkey n
    _ = (∏ n, a' n) * (∏ n, p n) * ((∏ n, w n) * ∏ n, x n) := by
        simp only [Finset.prod_mul_distrib]; ring
    _ ≤ ENNReal.ofReal (Real.exp (ε * X)) * ENNReal.ofReal (Real.exp (-(q * v * ∑ i ∈ S, A i))) *
          ((∏ n, ENNReal.ofReal (Real.exp (-(ε * (τ₀ n).1)))) * tupleTerm R q ξ a (q * c₃) e b c A c₁ D' τ₀ ω) := by
        rw [hP, hW', hterm]
        exact mul_le_mul' (mul_le_mul' hA le_rfl) le_rfl
    _ ≤ _ := by
        refine mul_le_mul' le_rfl ?_
        exact Finset.single_le_sum_of_canonicallyOrdered
          (f := fun τ => (∏ n, ENNReal.ofReal (Real.exp (-(ε * (τ n).1)))) *
            tupleTerm R q ξ a (q * c₃) e b c A c₁ D' τ ω) hτ₀mem

/-- `Σ_{τ ∈ T} ∏_n e^{−εJ_n} ≤ (2/(1 − e^{−ε}))^N` over the tuples `T = ({0..n₀} × {0, 1})^N`. -/
theorem sum_tupleWeight_le {ε : ℝ} (N n₀ : ℕ) :
    ∑ τ ∈ Fintype.piFinset (fun _ : Fin N => Finset.range (n₀ + 1) ×ˢ Finset.range 2),
        ∏ n, ENNReal.ofReal (Real.exp (-(ε * (τ n).1))) ≤
      (2 * (1 - ENNReal.ofReal (Real.exp (-ε)))⁻¹) ^ N := by
  classical
  rw [← Finset.prod_univ_sum (fun _ : Fin N => Finset.range (n₀ + 1) ×ˢ Finset.range 2)
    (fun _ p => ENNReal.ofReal (Real.exp (-(ε * p.1)))), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine pow_le_pow_left₀ bot_le ?_ N
  rw [Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← Finset.mul_sum]
  refine mul_le_mul' le_rfl ?_
  calc ∑ j ∈ Finset.range (n₀ + 1), ENNReal.ofReal (Real.exp (-(ε * j)))
      = ∑ j ∈ Finset.range (n₀ + 1), ENNReal.ofReal (Real.exp (-ε)) ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 2; ring
    _ ≤ ∑' j, ENNReal.ofReal (Real.exp (-ε)) ^ j := ENNReal.sum_le_tsum _
    _ = (1 - ENNReal.ofReal (Real.exp (-ε)))⁻¹ := ENNReal.tsum_geometric _

/-- **The mark cause** (blueprint B8.1 Steps 2, 5, 6). For `q ≥ 1`, `ε > 0` there is `K ≥ 0` such that for cores
`[b_i, c_i] ⊆ [0, U]` with buffers `[c_i, c_i + c₁A_i]` (pairwise disjoint, `A_i > 0`) and every `X ≥ 0`:
`P_*(t(U) ≤ X, all buffers of duration ≥ H₀ + 2, sup_{I_i} M(t(·)) > e^{vA_i} ∀ i) ≤ e^{εX} e^{−qvΣA} K^{|S|}`. -/
theorem measure_cause_le [NeZero d] {ξ Q a γ : ℝ} {D L : DistRd d → ContMetric d}
    (hS : RadialSetting d ξ Q a γ D L) {q : ℝ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (c₁ U X v : ℝ), 0 < c₁ → 0 ≤ X →
      (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, 0 < A i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + c₁ * A i ≤ b j ∨ c j + c₁ * A j ≤ b i) →
      (∀ i ∈ S, 0 ≤ b i ∧ c i ≤ U) →
      palmLaw d a ξ (Field.residualLaw d)
          {ω | tClock ξ a ω U ≤ X ∧
            (∀ i ∈ S, resSep + 2 ≤ tClock ξ a ω (c i + c₁ * A i) - tClock ξ a ω (c i)) ∧
            ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
              ENNReal.ofReal (Real.exp (v * A i)) < Marks.envMark L a γ ξ (tClock ξ a ω u) ω} ≤
        ENNReal.ofReal (Real.exp (ε * X)) * ENNReal.ofReal (Real.exp (-(q * v * ∑ i ∈ S, A i))) *
          ENNReal.ofReal (K ^ S.card) := by
  classical
  have hξ := hS.xi_pos
  have ha := hS.a_pos
  have hq0 : 0 < q := by linarith
  set c₃ : ℝ := |ξ| * Marks.markWindowConst d with hc₃
  have hc₃0 : 0 ≤ c₃ := mul_nonneg (abs_nonneg _) Marks.markWindowConst_nonneg
  set R : DistRd d → ℝ≥0∞ := fun g => Marks.resMark hS.covariant hS.strong a γ g with hR
  have hRm : Measurable R := Marks.measurable_resMark hS.covariant hS.strong a γ
  obtain ⟨Kres, hKres, hdec⟩ := lintegral_prod_resMark_rpow_le hS hq
  obtain ⟨Kξ, hKξ0, hanch⟩ := lintegral_anchorWeight_le (d := d) hξ ha (β := q * c₃) (by positivity)
  set G : ℝ≥0∞ := (1 - ENNReal.ofReal (Real.exp (-ε)))⁻¹ with hG
  have hGtop : G ≠ ⊤ := by
    rw [hG, ENNReal.inv_ne_top]
    have h1 : ENNReal.ofReal (Real.exp (-ε)) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (Real.exp_lt_one_iff.2 (by linarith))
    exact (tsub_pos_of_lt h1).ne'
  set Ke : ℝ≥0∞ := 2 * G * Kres * ENNReal.ofReal Kξ with hKe
  have hKetop : Ke ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hGtop) hKres)
      ENNReal.ofReal_ne_top
  refine ⟨Ke.toReal, ENNReal.toReal_nonneg, fun S b c A c₁ U X v hc₁ hX hbc hA hdisj hrange => ?_⟩
  -- enumeration of `S` in increasing order of `b`
  have hinj : Set.InjOn b S := by
    intro i hi j hj hij
    by_contra hne
    have hpi := mul_pos hc₁ (hA i hi)
    have hpj := mul_pos hc₁ (hA j hj)
    rcases hdisj i hi j hj hne with h | h
    · have := hbc i hi; rw [← hij] at h; linarith
    · have := hbc j hj; rw [hij] at h; linarith
  obtain ⟨e, he, hmono, -, hsumS⟩ := exists_enum_strictMono hinj
  have hsort : ∀ n m : Fin S.card, n < m → c (e n) + c₁ * A (e n) ≤ b (e m) := by
    intro n m hnm
    have hb : b (e n) < b (e m) := hmono hnm
    have hne : e n ≠ e m := fun h => (ne_of_lt hb) (by rw [h])
    rcases hdisj (e n) (he n) (e m) (he m) hne with h | h
    · exact h
    · exfalso
      have := hbc (e m) (he m)
      have := mul_pos hc₁ (hA (e m) (he m))
      linarith
  have hdisj' : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i := fun i hi j hj hij =>
    (hdisj i hi j hj hij).imp (fun h => by linarith [mul_pos hc₁ (hA i hi)])
      (fun h => by linarith [mul_pos hc₁ (hA j hj)])
  -- the dominating function
  set Tset := Fintype.piFinset (fun _ : Fin S.card => Finset.range (⌊X⌋₊ + 1) ×ˢ Finset.range 2) with hTset
  set Φ : (Fin S.card → ℕ × ℕ) → envSpace d → ℝ≥0∞ := fun τ =>
    tupleTerm R q ξ a (q * c₃) e b c A c₁ (resSep + 2) τ with hΦ
  have hΦm : ∀ τ, Measurable (Φ τ) := fun τ => measurable_tupleTerm hRm q hξ ha _ e b c A c₁ _ τ
  set w : (Fin S.card → ℕ × ℕ) → ℝ≥0∞ := fun τ => ∏ n, ENNReal.ofReal (Real.exp (-(ε * (τ n).1))) with hw
  set C₀ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (ε * X)) * ENNReal.ofReal (Real.exp (-(q * v * ∑ i ∈ S, A i)))
    with hC₀
  set F : envSpace d → ℝ≥0∞ := fun ω => C₀ * ∑ τ ∈ Tset, w τ * Φ τ ω with hF
  have hsumm : Measurable fun ω => ∑ τ ∈ Tset, w τ * Φ τ ω :=
    Finset.measurable_sum _ fun τ _ => measurable_const.mul (hΦm τ)
  have hFm : Measurable F := measurable_const.mul hsumm
  have hae : ∀ᵐ ω ∂(palmLaw d a ξ (Field.residualLaw d)),
      ω ∈ {ω | tClock ξ a ω U ≤ X ∧
        (∀ i ∈ S, resSep + 2 ≤ tClock ξ a ω (c i + c₁ * A i) - tClock ξ a ω (c i)) ∧
        ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
          ENNReal.ofReal (Real.exp (v * A i)) < Marks.envMark L a γ ξ (tClock ξ a ω u) ω} → 1 ≤ F ω := by
    filter_upwards [ae_goodSet_palmLaw,
      Marks.ae_envMark_le_window_palm hS.covariant hS.strong a γ ξ] with ω hg hW hev
    obtain ⟨hU, hshort, hcause⟩ := hev
    exact one_le_sum_tupleTerm (R := R) (c₃ := c₃) (Mk := Marks.envMark L a γ ξ) (S := S) (N := S.card) (e := e)
      (b := b) (c := c) (A := A) (c₁ := c₁) (D' := resSep + 2) (U := U) (X := X) (v := v)
      hξ ha hq0 hε hg (fun T t ht => hW T t ht) he hsumS hX hbc hdisj' hrange hU hshort hcause
  refine (measure_le_lintegral_of_ae_one_le hFm.aemeasurable hae).trans ?_
  -- the expectation of each tuple term
  have hint : ∀ τ ∈ Tset, ∫⁻ ω, Φ τ ω ∂(palmLaw d a ξ (Field.residualLaw d)) ≤
      Kres ^ S.card * ENNReal.ofReal (Kξ ^ S.card) := by
    intro τ hτ
    have hE : ∀ n, (τ n).2 ≤ 1 := fun n => by
      have h := Fintype.mem_piFinset.1 hτ n
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h
      omega
    have h1 := lintegral_mul_prod_distDilate_palm_le (ξ := ξ) (a := a) (hRm.pow_const q)
      (Finset.univ : Finset (Fin S.card))
      (Sep := fun t => ∀ i ∈ (Finset.univ : Finset (Fin S.card)), ∀ j ∈ (Finset.univ : Finset (Fin S.card)), i ≠ j →
        resSep ≤ |t i - t j|) (fun t ht => hdec Finset.univ t ht)
      (measurable_anchorWeight hξ ha (q * c₃) e b c A c₁ (resSep + 2) (fun n => (τ n).1))
      (fun n => measurable_tupleScale hξ ha e b (fun n => (τ n).1) (fun n => (τ n).2) n)
      (fun ω g => rfl) (fun n ω g => rfl) ?_
    · rw [Finset.card_univ, Fintype.card_fin] at h1
      refine h1.trans (mul_le_mul' le_rfl ?_)
      exact hanch S.card e b c A c₁ (resSep + 2) _ (fun n => (hrange _ (he n)).1) hsort
        (by linarith [one_le_resSep])
    · intro ω hω i _ j _ hij
      have hmem : ω ∈ anchorSet ξ a e b c A c₁ (resSep + 2) (fun n => (τ n).1) := by
        by_contra hnot
        exact hω (indicator_of_notMem hnot _)
      exact tupleScale_sep hξ ha hsort hE hmem i j hij
  calc ∫⁻ ω, F ω ∂(palmLaw d a ξ (Field.residualLaw d))
      = C₀ * ∑ τ ∈ Tset, w τ * ∫⁻ ω, Φ τ ω ∂(palmLaw d a ξ (Field.residualLaw d)) := by
        have hterm : ∀ τ ∈ Tset, Measurable fun ω => w τ * Φ τ ω := fun τ _ => (hΦm τ).const_mul _
        rw [lintegral_const_mul _ hsumm, lintegral_finsetSum _ hterm]
        congr 1
        exact Finset.sum_congr rfl fun τ _ => lintegral_const_mul _ (hΦm τ)
    _ ≤ C₀ * ∑ τ ∈ Tset, w τ * (Kres ^ S.card * ENNReal.ofReal (Kξ ^ S.card)) := by
        gcongr with τ hτ
        exact hint τ hτ
    _ = C₀ * ((∑ τ ∈ Tset, w τ) * (Kres ^ S.card * ENNReal.ofReal (Kξ ^ S.card))) := by rw [Finset.sum_mul]
    _ ≤ C₀ * ((2 * G) ^ S.card * (Kres ^ S.card * ENNReal.ofReal (Kξ ^ S.card))) := by
        gcongr
        exact sum_tupleWeight_le S.card ⌊X⌋₊
    _ = C₀ * ENNReal.ofReal (Ke.toReal ^ S.card) := by
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKetop, ENNReal.ofReal_pow hKξ0, hKe]
        ring

end ConformalDimension.Radial.PB9
