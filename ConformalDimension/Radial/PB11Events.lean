import ConformalDimension.Radial.PB11Asymp

/-!
# PB11 events: the four probabilistic inputs of B10.1 at the scales `R_j = R₀ α^j`

The scales `R_j = R₀α^j` (`0 ≤ j < n`) sit at `u`-times `û_j = ξ⁻¹ log R_j = c₀ − j h` (`c₀ = ξ⁻¹ log R₀`,
`h = K₀/ξ`, `K₀ = log(1/α)`); the points of blueprint B §B10 are `u_j^{±} = û_j ± 2εh`, `u_j^{±±} = û_j ± 3εh`, all of
the form `uPt c₀ h s j = c₀ − j h + s h`. The four failure events (each at `≥ δ'n` of the scales) and their bounds:

* `measure_env_le` — envelope exceedances `R(u_j^{±}) > e^{εK₀}` (cause (i)): B9.1(a) (`EnvelopeCountStatement`) at
  the points `v₀ + j'h`, `j' = n − j ∈ [1, n]`, spacing `h`;
* `measure_marks_le` — mark exceedances `sup_{I_j} M(t(u)) > e^{εK₀}` on `I_j = [u_j^{−−}, u_j^{++}]` (cause (iii)):
  B8.1 (`MarksBufferedStatement`, `A_j = K₀`, buffers `h/4`, range `[c₀ − nh, c₀ + h]`) and the union over subsets;
* `measure_short_le` — short paddings (cause (ii)) on the event that the whole range has physical duration
  `≤ L₁nK₀`: B3.8 (`measure_short_durations_le`) and the union over subsets;
* `measure_long_le` — the whole range is long: B3.6 (`exists_lintegral_exp_tClock_sub_palmLaw_le`) and Markov.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Radial.PB11

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- The `u`-points of the scales: `c₀ − j h + s h`. -/
def uPt (c₀ h s : ℝ) (j : ℕ) : ℝ := c₀ - j * h + s * h

theorem uPt_add_mul (c₀ h s : ℝ) (j : ℕ) (e : ℝ) : uPt c₀ h s j + e * h = uPt c₀ h (s + e) j := by
  simp only [uPt]; ring

theorem uPt_le_uPt {c₀ h s s' : ℝ} (hh : 0 ≤ h) (hs : s ≤ s') (j : ℕ) : uPt c₀ h s j ≤ uPt c₀ h s' j := by
  simp only [uPt]; nlinarith

theorem uPt_succ_le {c₀ h s s' : ℝ} (hh : 0 ≤ h) (hs : s ≤ s' + 1) (j : ℕ) :
    uPt c₀ h s (j + 1) ≤ uPt c₀ h s' j := by
  simp only [uPt]; push_cast; nlinarith

variable {d : ℕ}

/-! ### Long range (B3.6 + Markov) -/

/-- `P_*[t(u₀ + U) − t(u₀) > T] ≤ K₃ e^{2cU/a − cT}` with `c = a²/16` (B3.6 and Markov's inequality). -/
theorem measure_long_le [NeZero d] {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) {K₃ : ℝ}
    (hlong : ∀ u₀ U : ℝ, 0 ≤ U →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (a ^ 2 / 16 * (tClock ξ a ω (u₀ + U) - tClock ξ a ω u₀)))
          ∂(palmLaw d a ξ (Field.residualLaw d)) ≤
        ENNReal.ofReal (K₃ * Real.exp (2 * (a ^ 2 / 16) * U / a)))
    (u₀ U T : ℝ) (hU : 0 ≤ U) :
    palmLaw d a ξ (Field.residualLaw d) {ω | T < tClock ξ a ω (u₀ + U) - tClock ξ a ω u₀} ≤
      ENNReal.ofReal (K₃ * Real.exp (2 * (a ^ 2 / 16) * U / a - a ^ 2 / 16 * T)) := by
  set c := a ^ 2 / 16 with hc
  have hc0 : 0 < c := by positivity
  set F : envSpace d → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (Real.exp (c * (tClock ξ a ω (u₀ + U) - tClock ξ a ω u₀))) with hFdef
  have hF : AEMeasurable F (palmLaw d a ξ (Field.residualLaw d)) := by
    have h1 : Measurable fun ω : envSpace d => tClock ξ a ω (u₀ + U) :=
      (measurable_tClock_uncurry hξ ha).comp (measurable_const.prodMk measurable_id)
    have h2 : Measurable fun ω : envSpace d => tClock ξ a ω u₀ :=
      (measurable_tClock_uncurry hξ ha).comp (measurable_const.prodMk measurable_id)
    exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((h1.sub h2).const_mul c))).aemeasurable
  have hne : ENNReal.ofReal (Real.exp (c * T)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hsub : {ω | T < tClock ξ a ω (u₀ + U) - tClock ξ a ω u₀} ⊆
      {ω | ENNReal.ofReal (Real.exp (c * T)) ≤ F ω} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_lt hω) hc0.le))
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hF hne ENNReal.ofReal_ne_top).trans ?_)
  calc (∫⁻ ω, F ω ∂(palmLaw d a ξ (Field.residualLaw d))) / ENNReal.ofReal (Real.exp (c * T))
      ≤ ENNReal.ofReal (K₃ * Real.exp (2 * c * U / a)) / ENNReal.ofReal (Real.exp (c * T)) :=
        ENNReal.div_le_div_right (hlong u₀ U hU) _
    _ = ENNReal.ofReal (K₃ * Real.exp (2 * c * U / a) / Real.exp (c * T)) :=
        (ENNReal.ofReal_div_of_pos (Real.exp_pos _)).symm
    _ = ENNReal.ofReal (K₃ * Real.exp (2 * c * U / a - c * T)) := by
        rw [Real.exp_sub, mul_div_assoc]

/-! ### Envelope exceedances (B9.1(a)) -/

open Classical in
/-- **Cause (i).** `P_*[#{j < n : R(c₀ − jh + sh) > e^{εK₀}} ≥ δn/8] ≤ C e^{−BnK₀}` (`h = K₀/ξ ≥ L₀`), from
B9.1(a) at the points `v₀ + j'h`, `v₀ = c₀ − nh + sh`, `j' = n − j`. -/
theorem measure_env_le [NeZero d] {ξ a γ : ℝ} {L : DistRd d → ContMetric d} (hξ : 0 < ξ) {ε δ B L₀ Cenv : ℝ}
    (hcount : ∀ ℓ : ℝ, L₀ ≤ ℓ → ∀ n : ℕ, 1 ≤ n → ∀ v₀ : ℝ,
      palmLaw d a ξ (Field.residualLaw d)
          {ω | δ / 8 * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
            ENNReal.ofReal (Real.exp (ε * ξ * ℓ)) < envR L a γ ξ ω (v₀ + j * ℓ)).card} ≤
        ENNReal.ofReal (Cenv * Real.exp (-(B * ξ * n * ℓ))))
    {K c₀ s : ℝ} (hK : L₀ ≤ K / ξ) {n : ℕ} (hn : 1 ≤ n) :
    palmLaw d a ξ (Field.residualLaw d)
        {ω | δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
          ENNReal.ofReal (Real.exp (ε * K)) < envR L a γ ξ ω (uPt c₀ (K / ξ) s j)).card} ≤
      ENNReal.ofReal (Cenv * Real.exp (-(B * n * K))) := by
  set h := K / ξ with hh
  set v₀ := c₀ - n * h + s * h with hv₀
  have hεK : ε * ξ * h = ε * K := by rw [hh]; field_simp
  have hBK : B * ξ * n * h = B * n * K := by rw [hh]; field_simp
  rw [← hBK]
  refine (measure_mono ?_).trans (hcount h hK n hn v₀)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine hω.trans ?_
  have hcard : ((Finset.range n).filter fun j : ℕ =>
        ENNReal.ofReal (Real.exp (ε * K)) < envR L a γ ξ ω (uPt c₀ h s j)).card ≤
      ((Finset.Icc 1 n).filter fun j : ℕ =>
        ENNReal.ofReal (Real.exp (ε * ξ * h)) < envR L a γ ξ ω (v₀ + j * h)).card := by
    refine Finset.card_le_card_of_injOn (fun j => n - j) ?_ ?_
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Finset.mem_Icc] at hj ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have e2 : v₀ + ((n - j : ℕ) : ℝ) * h = uPt c₀ h s j := by
        rw [Nat.cast_sub (by omega), hv₀, uPt]; ring
      rw [hεK, e2]
      exact hj.2
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj₁ hj₂
      simp only at heq
      omega
  exact_mod_cast hcard

/-! ### Mark exceedances (B8.1) -/

open Classical in
/-- **Cause (iii).** `P_*[#{j < n : sup_{u ∈ I_j} M(t(u)) > e^{εK₀}} ≥ δn/4] ≤ e^{−BnK₀}`, `I_j = [u_j^{−−}, u_j^{++}]`,
from B8.1 (`A_j = K₀`, `|I_j| = 6εh`, buffers `h/4`, range `[c₀ − nh, c₀ + h]`, `C₂ = max(1, 8/(δξ))`,
exponent `B' = (4/δ)(B + 1)`) and the union over the `⌈δn/4⌉`-subsets of `[0, n)`. -/
theorem measure_marks_le [NeZero d] {ξ a γ : ℝ} {L : DistRd d → ContMetric d} (hξ : 0 < ξ)
    {ε δ B A₀ Cmk : ℝ} (hε : 0 < ε) (hε12 : ε ≤ 1 / 12) (hδ : 0 < δ) (hB : 0 < B) (hCmk : 0 ≤ Cmk)
    (hmarks : ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (u₀ U : ℝ),
        (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ 6 * ε / ξ * A i) → (∀ i ∈ S, A₀ ≤ A i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
          c i + 1 / (4 * ξ) * A i ≤ b j - 1 / (4 * ξ) * A j ∨ c j + 1 / (4 * ξ) * A j ≤ b i - 1 / (4 * ξ) * A i) →
        (∀ i ∈ S, u₀ ≤ b i - 1 / (4 * ξ) * A i ∧ c i + 1 / (4 * ξ) * A i ≤ u₀ + U) →
        U ≤ max 1 (8 / (δ * ξ)) * ∑ i ∈ S, A i →
        palmLaw d a ξ (Field.residualLaw d)
            {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
              ENNReal.ofReal (Real.exp (ε * A i)) < Marks.envMark L a γ ξ (tClock ξ a ω u) ω} ≤
          ENNReal.ofReal (Cmk ^ S.card * Real.exp (-(4 / δ * (B + 1) * ∑ i ∈ S, A i))))
    {K c₀ : ℝ} (hK0 : 0 < K) (hKA : A₀ ≤ K)
    (hKC : Cmk * Real.exp (-(4 / δ * (B + 1) * K)) ≤ Real.exp (-(B * K + Real.log 2) / (δ / 4)))
    {n : ℕ} (hn : 1 ≤ n) :
    palmLaw d a ξ (Field.residualLaw d)
        {ω | δ / 4 * n ≤ ((Finset.range n).filter fun j : ℕ =>
          ∃ u ∈ Icc (uPt c₀ (K / ξ) (-(3 * ε)) j) (uPt c₀ (K / ξ) (3 * ε) j),
            ENNReal.ofReal (Real.exp (ε * K)) < Marks.envMark L a γ ξ (tClock ξ a ω u) ω).card} ≤
      ENNReal.ofReal (Real.exp (-(B * n * K))) := by
  set h := K / ξ with hh
  have hh0 : 0 < h := div_pos hK0 hξ
  have hq : 1 / (4 * ξ) * K = h / 4 := by rw [hh]; field_simp
  set m := ⌈δ / 4 * n⌉₊ with hmdef
  have hm : δ / 4 * n ≤ m := Nat.le_ceil _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set Q := Cmk * Real.exp (-(4 / δ * (B + 1) * K)) with hQdef
  have hQ : 0 ≤ Q := by positivity
  refine (measure_real_le_card_filter_le _ (Finset.range n) _ (δ / 4 * n) (Q := Q) ?_).trans ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨hSn, hScard⟩ := hS
    have hSlt : ∀ i ∈ S, (i : ℝ) + 1 ≤ n := fun i hi => by
      have := Finset.mem_range.1 (hSn hi); exact_mod_cast this
    have key := hmarks S (fun j => uPt c₀ h (-(3 * ε)) j) (fun j => uPt c₀ h (3 * ε) j) (fun _ => K)
      (c₀ - n * h) ((n + 1) * h) ?_ ?_ ?_ ?_ ?_ ?_
    · refine key.trans (le_of_eq ?_)
      rw [Finset.sum_const, hScard, nsmul_eq_mul, hQdef, mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring_nf
    · intro i _
      simp only [uPt]
      nlinarith
    · intro i _
      refine le_of_eq ?_
      simp only [uPt]
      rw [hh]; field_simp; ring
    · intro i _; exact hKA
    · intro i hi j hj hij
      simp only [hq]
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · right
        have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        have h1 : ((j : ℝ) - i) * h ≥ h := by nlinarith
        have h2 : ε * h ≤ h / 12 := by nlinarith
        simp only [uPt]
        nlinarith
      · left
        have hij' : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
        have h1 : ((i : ℝ) - j) * h ≥ h := by nlinarith
        have h2 : ε * h ≤ h / 12 := by nlinarith
        simp only [uPt]
        nlinarith
    · intro i hi
      simp only [hq]
      have hi' := hSlt i hi
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have h1 : ((n : ℝ) - i) * h ≥ h := by nlinarith
      have h2 : ε * h ≤ h / 12 := by nlinarith
      have h3 : (0 : ℝ) ≤ i * h := by positivity
      simp only [uPt]
      constructor <;> nlinarith
    · rw [Finset.sum_const, hScard, nsmul_eq_mul]
      have hm' : δ / 4 * n * K ≤ m * K := mul_le_mul_of_nonneg_right hm hK0.le
      calc ((n : ℝ) + 1) * h ≤ 2 * n * h := by nlinarith
        _ = 8 / (δ * ξ) * (δ / 4 * n * K) := by rw [hh]; field_simp; ring
        _ ≤ 8 / (δ * ξ) * (m * K) := mul_le_mul_of_nonneg_left hm' (by positivity)
        _ ≤ max 1 (8 / (δ * ξ)) * (m * K) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · rw [Finset.card_range]
    refine ENNReal.ofReal_le_ofReal ((two_pow_mul_pow_le_exp hQ (by positivity) (by positivity) hKC hm).trans
      (le_of_eq ?_))
    congr 1; ring

/-! ### Short paddings (B3.8) -/

open Classical in
/-- **Cause (ii).** On the event that the range `[c₀ − nh + 3εh, c₀ + 3εh]` has physical duration `≤ L₁nK₀`,
`P_*[#{j < n : t(u_j + εh) − t(u_j) < P_c} ≥ δn/8] ≤ e^{−BnK₀}` for the paddings `[u_j, u_j + εh]`,
`u_j = c₀ − jh + sh` (`s = −3ε`: left paddings `[u^{−−}, u^{−}]`; `s = 2ε`: right paddings `[u^{+}, u^{++}]`), from
B3.8 (`measure_short_durations_le`, `c₁ = 1`, `A_j = εh`, `T = L₁nK₀`) and the union over subsets. -/
theorem measure_short_le [NeZero d] {ξ a : ℝ} (hξ : 0 < ξ) {ε δ B Pc Cs cs L₁ : ℝ}
    (hε : 0 < ε) (hε12 : ε ≤ 1 / 12) (hδ : 0 < δ) (hB : 0 < B) (hCs : 0 < Cs)
    (hshort : ∀ (S : Finset ℕ) (α A : ℕ → ℝ) (u₀ U T : ℝ),
      (∀ i ∈ S, 0 < A i) → (∀ i ∈ S, u₀ ≤ α i ∧ α i + 1 * A i ≤ u₀ + U) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → α i + 1 * A i ≤ α j ∨ α j + 1 * A j ≤ α i) → 1 ≤ T →
      palmLaw d a ξ (Field.residualLaw d)
          {ω | (∀ i ∈ S, tClock ξ a ω (α i + 1 * A i) - tClock ξ a ω (α i) < Pc) ∧
            tClock ξ a ω (u₀ + U) - tClock ξ a ω u₀ ≤ T} ≤
        ENNReal.ofReal ((Cs * (1 + T / S.card)) ^ S.card * Real.exp (-(cs * ∑ i ∈ S, A i ^ 2))))
    {K c₀ s : ℝ} (hK0 : 0 < K) (hL₁K : 1 ≤ L₁ * K)
    (hKs : Cs * (1 + 8 * L₁ * K / δ) * Real.exp (-(cs * (ε * (K / ξ)) ^ 2)) ≤
      Real.exp (-(B * K + Real.log 2) / (δ / 8)))
    (hs1 : 3 * ε - s ≤ 1) (hs2 : s ≤ 2 * ε) {n : ℕ} (hn : 1 ≤ n) :
    palmLaw d a ξ (Field.residualLaw d)
        {ω | δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
            tClock ξ a ω (uPt c₀ (K / ξ) (s + ε) j) - tClock ξ a ω (uPt c₀ (K / ξ) s j) < Pc).card ∧
          tClock ξ a ω (uPt c₀ (K / ξ) (3 * ε) 0) - tClock ξ a ω (uPt c₀ (K / ξ) (3 * ε) n) ≤ L₁ * n * K} ≤
      ENNReal.ofReal (Real.exp (-(B * n * K))) := by
  set h := K / ξ with hh
  have hh0 : 0 < h := div_pos hK0 hξ
  set T := L₁ * n * K with hT
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hT1 : 1 ≤ T := by rw [hT]; nlinarith
  set m := ⌈δ / 8 * n⌉₊ with hmdef
  have hm : δ / 8 * n ≤ m := Nat.le_ceil _
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  set Q := Cs * (1 + 8 * L₁ * K / δ) * Real.exp (-(cs * (ε * h) ^ 2)) with hQdef
  have hL₁ : 0 < L₁ := by
    by_contra hcon; push Not at hcon; nlinarith
  have hQ : 0 ≤ Q := by positivity
  set dur : envSpace d → ℝ := fun ω => tClock ξ a ω (uPt c₀ h (3 * ε) 0) - tClock ξ a ω (uPt c₀ h (3 * ε) n)
    with hdur
  set p : envSpace d → ℕ → Prop := fun ω j =>
    tClock ξ a ω (uPt c₀ h (s + ε) j) - tClock ξ a ω (uPt c₀ h s j) < Pc ∧ dur ω ≤ T with hp
  -- the event with the duration condition is contained in the count event for `p`
  have hsub : {ω | δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
        tClock ξ a ω (uPt c₀ h (s + ε) j) - tClock ξ a ω (uPt c₀ h s j) < Pc).card ∧ dur ω ≤ T} ⊆
      {ω | δ / 8 * n ≤ ((Finset.range n).filter (p ω)).card} := by
    intro ω hω
    obtain ⟨h1, h2⟩ := hω
    simp only [Set.mem_ofPred_eq]
    refine h1.trans (le_of_eq ?_)
    congr 2
    exact Finset.filter_congr fun j _ => by simp only [hp]; exact (and_iff_left h2).symm
  refine (measure_mono hsub).trans ?_
  refine (measure_real_le_card_filter_le _ (Finset.range n) p (δ / 8 * n) (Q := Q) ?_).trans ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨hSn, hScard⟩ := hS
    have hSne : S.Nonempty := by
      rw [← Finset.card_pos, hScard]; exact_mod_cast hmpos
    obtain ⟨i₀, hi₀⟩ := hSne
    have hSlt : ∀ i ∈ S, (i : ℝ) + 1 ≤ n := fun i hi => by
      have := Finset.mem_range.1 (hSn hi); exact_mod_cast this
    have hsub2 : {ω | ∀ i ∈ S, p ω i} ⊆
        {ω | (∀ i ∈ S, tClock ξ a ω (uPt c₀ h s i + 1 * (ε * h)) - tClock ξ a ω (uPt c₀ h s i) < Pc) ∧
          tClock ξ a ω (uPt c₀ h (3 * ε) n + n * h) - tClock ξ a ω (uPt c₀ h (3 * ε) n) ≤ T} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have e1 : ∀ i, uPt c₀ h s i + 1 * (ε * h) = uPt c₀ h (s + ε) i := fun i => by simp only [uPt]; ring
      have e2 : uPt c₀ h (3 * ε) n + n * h = uPt c₀ h (3 * ε) 0 := by simp only [uPt]; ring
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [e1]; exact (hω i hi).1
      · rw [e2]; exact (hω i₀ hi₀).2
    refine (measure_mono hsub2).trans ?_
    have key := hshort S (fun j => uPt c₀ h s j) (fun _ => ε * h) (uPt c₀ h (3 * ε) n) (n * h) T
      (fun i _ => by positivity) ?_ ?_ hT1
    · refine key.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Finset.sum_const, hScard, nsmul_eq_mul]
      have hTm : T / m ≤ 8 * L₁ * K / δ := by
        rw [div_le_iff₀ hmpos]
        have : T ≤ 8 * L₁ * K / δ * (δ / 8 * n) := by
          rw [hT]; field_simp; ring_nf; exact le_rfl
        exact this.trans (mul_le_mul_of_nonneg_left hm (by positivity))
      have hbase : Cs * (1 + T / m) ≤ Cs * (1 + 8 * L₁ * K / δ) := by
        have : T / m ≤ 8 * L₁ * K / δ := hTm
        nlinarith
      calc (Cs * (1 + T / (m : ℝ))) ^ m * Real.exp (-(cs * ((m : ℝ) * (ε * h) ^ 2)))
          = (Cs * (1 + T / m) * Real.exp (-(cs * (ε * h) ^ 2))) ^ m := by
            rw [mul_pow (Cs * (1 + T / (m : ℝ))) (Real.exp _) m, ← Real.exp_nat_mul]; congr 2; ring
        _ ≤ Q ^ m := by
            refine pow_le_pow_left₀ (by positivity) ?_ m
            rw [hQdef]
            exact mul_le_mul_of_nonneg_right hbase (Real.exp_pos _).le
    · intro i hi
      have hi' := hSlt i hi
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have h1 : ((n : ℝ) - i) * h ≥ h := by nlinarith
      simp only [uPt]
      constructor <;> nlinarith
    · intro i hi j hj hij
      simp only [uPt]
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · right
        have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        nlinarith
      · left
        have hij' : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
        nlinarith
  · rw [Finset.card_range]
    refine ENNReal.ofReal_le_ofReal ((two_pow_mul_pow_le_exp hQ (by positivity) (by positivity) hKs hm).trans
      (le_of_eq ?_))
    congr 1; ring

end ConformalDimension.Radial.PB11
