import CriticalCase.MK.Occupation.Killed
import CriticalCase.MK.Occupation.Centering

/-!
# The unit-window route to (11.8) at δ = 0 (packet OCC-0)

Source: [MK] = `source/minkowski-content-2026-11-24.pdf`, §11, proof of Theorem 11.2 (l. 1684–1730). Packet OCC-0 of
`planning/PACKETS-MK.md`; graph nodes `MK:thm11.2#time-sum`, `MK:thm11.2#unit-occupation-reduction`, `MK:eq11.8` of
`planning/graph/MK/DEPGRAPH.md`, and the packet headline `lintegral_centOcc_unit_rpow_le`.

Setting: `γ² = 2d` (`Q = γ`, `δ = 0`), grid `t_n = t₀ + nℓ`, marks `IsMarks P W R t₀ ℓ Z ν`, a characteristic `θ` supported in
`u ∈ [0, 1)` with `sup_u E|θ(u, Z)|^p ≤ B`; the centred occupation at threshold `S` is
`C_S(θ) = Σ_n ∫ w(x) centVar(t_n, S, θ)(x) dx` (`centVar = e^{−γS} e^{dt} 1{t<τ} [θ(Y − S, Z) − m(Y − S)]`).

* time sums: `tsum_ite_le_count` (counting), `tsum_tail_rpow_le` (integral comparison for `t^{−r}`),
  `rpow_mul_exp_neg_le` (`x^r e^{−x} ≤ ⌈r⌉! + 1`), `tsum_timeTerm_le` and the node form **`time_sum`**;
* `lintegral_enorm_centVar_unit_le` — `E|centVar|^p ≤ 2^p e^{γ(1−a)} e^{(p−1)dt} e^{−(p−1)γS} B · winMass a t S`;
* **`unit_occupation_reduction`** — Minkowski over the times;
* `tsum_winMass_rpow_le` — `Σ_n winMass(t_n)^{1/p} ≤ C (1 + S₊)^{2−2/p}` (reflection bound + time sum for `S ≥ 2(a+1)`,
  the `t^{−3/2}` tail for `S ≤ 2(a+1)`);
* **`eq11_8`** and the headline **`lintegral_centOcc_unit_rpow_le`**.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Nat
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (wnsSigma)
open MinkowskiContent.Field (filt)
open MinkowskiContent.Killed (killedDens)
open MinkowskiContent.Filtration (height alive)
open MinkowskiContent.Occupation (centVar meanChar IsMarks)

namespace CriticalCase.MK.Occupation

/-! ## Deterministic time sums -/

/-- **Counting**: `Σ_n 1{t₀ + nℓ ≤ L} M ≤ M (L/ℓ + 1)` (`t₀ ≥ 0`, `ℓ > 0`, `L ≥ 0`). -/
theorem tsum_ite_le_count {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {L : ℝ} (hL : 0 ≤ L) (M : ℝ≥0∞) :
    ∑' n : ℕ, (if t₀ + n * ℓ ≤ L then M else 0) ≤ M * ENNReal.ofReal (L / ℓ + 1) := by
  set N := ⌊L / ℓ⌋₊ + 1 with hN
  rw [tsum_eq_sum (s := Finset.range N) ?_]
  · calc ∑ n ∈ Finset.range N, (if t₀ + n * ℓ ≤ L then M else 0) ≤ ∑ _n ∈ Finset.range N, M :=
          Finset.sum_le_sum fun n _ => by split_ifs <;> simp
      _ = (N : ℝ≥0∞) * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (L / ℓ + 1) * M := by
          refine mul_le_mul' ?_ le_rfl
          rw [← ENNReal.ofReal_natCast]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hN]; push_cast
          linarith [Nat.floor_le (div_nonneg hL hℓ.le)]
      _ = M * ENNReal.ofReal (L / ℓ + 1) := mul_comm _ _
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [if_neg]
    intro h
    have h1 : (n : ℝ) * ℓ ≤ L := by linarith
    have h2 : (n : ℝ) ≤ L / ℓ := by rw [le_div_iff₀ hℓ]; exact h1
    have h3 : L / ℓ < (⌊L / ℓ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h4 : ((⌊L / ℓ⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h4
    linarith

/-- **The tail of `Σ t_n^{−r}`** by integral comparison: for `s > 0`, `r > 1`,
`Σ_{n : t_n > s + ℓ} t_n^{−r} ≤ s^{1−r}/(ℓ(r−1))`. -/
theorem tsum_tail_rpow_le {t₀ ℓ : ℝ} (hℓ : 0 < ℓ) {s r : ℝ} (hs : 0 < s) (hr : 1 < r) :
    ∑' n : ℕ, (if s + ℓ < t₀ + n * ℓ then ENNReal.ofReal ((t₀ + n * ℓ) ^ (-r)) else 0) ≤
      ENNReal.ofReal (s ^ (1 - r) / (ℓ * (r - 1))) := by
  set g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ (-r)) with hg
  have hgm : Measurable g := (measurable_id.pow_const _).ennreal_ofReal
  set B : ℕ → Set ℝ := fun n => if s + ℓ < t₀ + n * ℓ then Ioc (t₀ + n * ℓ - ℓ) (t₀ + n * ℓ) else ∅ with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n => by
    simp only [hB]; split_ifs
    · exact measurableSet_Ioc
    · exact MeasurableSet.empty
  have hBsub : ∀ n, B n ⊆ Ioc (t₀ + n * ℓ - ℓ) (t₀ + n * ℓ) := fun n => by
    simp only [hB]; split_ifs
    · exact subset_rfl
    · exact empty_subset _
  have hdisj : ∀ m n : ℕ, m < n → Disjoint (Ioc (t₀ + m * ℓ - ℓ) (t₀ + m * ℓ)) (Ioc (t₀ + n * ℓ - ℓ) (t₀ + n * ℓ)) := by
    intro m n h
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    nlinarith [hx1.2, hx2.1]
  have hBd : Pairwise (Function.onFun Disjoint B) := by
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact (hdisj m n h).mono (hBsub m) (hBsub n)
    · exact ((hdisj n m h).mono (hBsub n) (hBsub m)).symm
  have hBs : (⋃ n, B n) ⊆ Ioi s := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    simp only [hB] at hn
    split_ifs at hn with h
    · exact lt_of_lt_of_le (by linarith) (le_of_lt hn.1)
    · exact absurd hn (notMem_empty x)
  have hterm : ∀ n : ℕ, (if s + ℓ < t₀ + n * ℓ then ENNReal.ofReal ((t₀ + n * ℓ) ^ (-r)) else 0) ≤
      ENNReal.ofReal (1 / ℓ) * ∫⁻ x in B n, g x := by
    intro n
    by_cases h : s + ℓ < t₀ + n * ℓ
    · have hBn : B n = Ioc (t₀ + n * ℓ - ℓ) (t₀ + n * ℓ) := by simp only [hB, if_pos h]
      rw [if_pos h, hBn]
      have hlow : ∫⁻ _x in Ioc (t₀ + n * ℓ - ℓ) (t₀ + n * ℓ), ENNReal.ofReal ((t₀ + n * ℓ) ^ (-r)) ≤
          ∫⁻ x in Ioc (t₀ + n * ℓ - ℓ) (t₀ + n * ℓ), g x := by
        refine setLIntegral_mono hgm fun x hx => ENNReal.ofReal_le_ofReal ?_
        exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by linarith)
      rw [setLIntegral_const, Real.volume_Ioc, show t₀ + n * ℓ - (t₀ + n * ℓ - ℓ) = ℓ by ring] at hlow
      calc ENNReal.ofReal ((t₀ + n * ℓ) ^ (-r))
          = ENNReal.ofReal (1 / ℓ) * (ENNReal.ofReal ((t₀ + n * ℓ) ^ (-r)) * ENNReal.ofReal ℓ) := by
            rw [mul_comm (ENNReal.ofReal _) (ENNReal.ofReal ℓ), ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hℓ.ne', ENNReal.ofReal_one, one_mul]
        _ ≤ _ := mul_le_mul' le_rfl hlow
    · rw [if_neg h]; exact zero_le
  have hint : ∫⁻ x in Ioi s, g x = ENNReal.ofReal (s ^ (1 - r) / (r - 1)) := by
    rw [hg, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by linarith) hs)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using Real.rpow_nonneg (le_of_lt
        (lt_trans hs hx)) _), integral_Ioi_rpow_of_lt (by linarith) hs]
    congr 1
    rw [show -r + 1 = 1 - r by ring, neg_div, ← div_neg, neg_sub]
  calc ∑' n : ℕ, (if s + ℓ < t₀ + n * ℓ then ENNReal.ofReal ((t₀ + n * ℓ) ^ (-r)) else 0)
      ≤ ∑' n : ℕ, ENNReal.ofReal (1 / ℓ) * ∫⁻ x in B n, g x := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (1 / ℓ) * ∫⁻ x in ⋃ n, B n, g x := by
        rw [ENNReal.tsum_mul_left, lintegral_iUnion hBm hBd]
    _ ≤ ENNReal.ofReal (1 / ℓ) * ∫⁻ x in Ioi s, g x := mul_le_mul' le_rfl (lintegral_mono_set hBs)
    _ = ENNReal.ofReal (s ^ (1 - r) / (ℓ * (r - 1))) := by
        rw [hint, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- `x^r e^{−x} ≤ ⌈r⌉! + 1` for `x, r ≥ 0`. -/
theorem rpow_mul_exp_neg_le {r : ℝ} (hr : 0 ≤ r) {x : ℝ} (hx : 0 ≤ x) :
    x ^ r * Real.exp (-x) ≤ (⌈r⌉₊)! + 1 := by
  have hf : (0 : ℝ) ≤ (⌈r⌉₊)! := by positivity
  by_cases h1 : x ≤ 1
  · have h2 : x ^ r ≤ 1 := Real.rpow_le_one hx h1 hr
    have h3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have : x ^ r * Real.exp (-x) ≤ 1 := by
      calc x ^ r * Real.exp (-x) ≤ 1 * 1 :=
            mul_le_mul h2 h3 (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    linarith
  · push_neg at h1
    have h2 : x ^ r ≤ x ^ (⌈r⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le (Nat.le_ceil r)
    rw [Real.rpow_natCast] at h2
    have h3 := Real.pow_div_factorial_le_exp x hx ⌈r⌉₊
    rw [div_le_iff₀ (by positivity)] at h3
    have h4 : x ^ r * Real.exp (-x) ≤ (⌈r⌉₊)! := by
      calc x ^ r * Real.exp (-x) ≤ (Real.exp x * (⌈r⌉₊)!) * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right (h2.trans h3) (Real.exp_pos _).le
        _ = (⌈r⌉₊)! := by
            rw [mul_comm (Real.exp x), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith

/-- One summand: `t^{−r} e^{−cs/t} ≤ (⌈r⌉! + 1)(cs)^{−r}` (`t, c, s > 0`, `r ≥ 0`). -/
theorem rpow_neg_mul_exp_le {r : ℝ} (hr : 0 ≤ r) {c s t : ℝ} (hc : 0 < c) (hs : 0 < s) (ht : 0 < t) :
    t ^ (-r) * Real.exp (-(c * s / t)) ≤ ((⌈r⌉₊)! + 1) * (c * s) ^ (-r) := by
  have hcs : 0 < c * s := mul_pos hc hs
  set x := c * s / t with hx
  have hx0 : 0 < x := div_pos hcs ht
  have ht' : t = c * s / x := by rw [hx]; field_simp
  have e : t ^ (-r) = (c * s) ^ (-r) * x ^ r := by
    have h1 : 0 < (c * s) ^ r := Real.rpow_pos_of_pos hcs r
    have h2 : 0 < t ^ r := Real.rpow_pos_of_pos ht r
    rw [hx, Real.div_rpow hcs.le ht.le, Real.rpow_neg hcs.le, Real.rpow_neg ht.le]
    field_simp
  rw [e, mul_assoc]
  have := rpow_mul_exp_neg_le hr hx0.le
  calc (c * s) ^ (-r) * (x ^ r * Real.exp (-x)) ≤ (c * s) ^ (-r) * ((⌈r⌉₊)! + 1) :=
        mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hcs.le _)
    _ = _ := mul_comm _ _

/-- **The time sum** (general form): for `ℓ > 0`, `t₀ ≥ 0`, `r > 1`, `c > 0` there is `C` (depending only on `t₀`-free data
`ℓ, r, c`) with `Σ_{n : t_n > 0} t_n^{−r} e^{−c b²/t_n} ≤ C b^{2−2r}` for every `b ≥ 1`. -/
theorem tsum_timeTerm_le {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {r c : ℝ} (hr : 1 < r) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 1 ≤ b →
      ∑' n : ℕ, (if 0 < t₀ + n * ℓ then
          ENNReal.ofReal ((t₀ + n * ℓ) ^ (-r) * Real.exp (-(c * b ^ 2 / (t₀ + n * ℓ)))) else 0) ≤
        ENNReal.ofReal (C * b ^ (2 - 2 * r)) := by
  set K : ℝ := (⌈r⌉₊)! + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K * c ^ (-r) * (1 / ℓ + 2) + 1 / (ℓ * (r - 1)), by
    have := Real.rpow_nonneg hc.le (-r)
    have : 0 < r - 1 := by linarith
    positivity, fun b hb => ?_⟩
  set s := b ^ 2 with hsdef
  have hs1 : 1 ≤ s := by nlinarith
  have hs0 : 0 < s := by linarith
  have hpt : ∀ n : ℕ, (if 0 < t₀ + n * ℓ then
      ENNReal.ofReal ((t₀ + n * ℓ) ^ (-r) * Real.exp (-(c * s / (t₀ + n * ℓ)))) else 0) ≤
      (if t₀ + n * ℓ ≤ s + ℓ then ENNReal.ofReal (K * (c * s) ^ (-r)) else 0) +
        (if s + ℓ < t₀ + n * ℓ then ENNReal.ofReal ((t₀ + n * ℓ) ^ (-r)) else 0) := by
    intro n
    by_cases h0 : 0 < t₀ + n * ℓ
    · rw [if_pos h0]
      by_cases h1 : t₀ + n * ℓ ≤ s + ℓ
      · rw [if_pos h1, if_neg (not_lt.2 h1), add_zero]
        exact ENNReal.ofReal_le_ofReal (rpow_neg_mul_exp_le (by linarith) hc hs0 h0)
      · rw [if_neg h1, if_pos (not_le.1 h1), zero_add]
        refine ENNReal.ofReal_le_ofReal ?_
        have hE : Real.exp (-(c * s / (t₀ + n * ℓ))) ≤ 1 :=
          Real.exp_le_one_iff.2 (by have : 0 ≤ c * s / (t₀ + n * ℓ) := by positivity
                                    linarith)
        calc (t₀ + n * ℓ) ^ (-r) * Real.exp (-(c * s / (t₀ + n * ℓ))) ≤ (t₀ + n * ℓ) ^ (-r) * 1 :=
              mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg h0.le _)
          _ = _ := mul_one _
    · rw [if_neg h0]; exact zero_le
  have hcount := tsum_ite_le_count ht₀ hℓ (L := s + ℓ) (by linarith) (ENNReal.ofReal (K * (c * s) ^ (-r)))
  have htail := tsum_tail_rpow_le (t₀ := t₀) hℓ hs0 hr
  have hsum := (ENNReal.tsum_le_tsum hpt).trans ((ENNReal.tsum_add).le.trans (add_le_add hcount htail))
  refine hsum.trans ?_
  have hcs : (c * s) ^ (-r) = c ^ (-r) * s ^ (-r) := Real.mul_rpow hc.le hs0.le
  have hsr : s ^ (-r) * s = s ^ (1 - r) := by
    rw [show (1 : ℝ) - r = -r + 1 by ring, Real.rpow_add hs0, Real.rpow_one]
  have hbs : b ^ (2 - 2 * r) = s ^ (1 - r) := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
    ring_nf
  have hsr0 : 0 ≤ s ^ (1 - r) := Real.rpow_nonneg hs0.le _
  have hsmr0 : 0 ≤ s ^ (-r) := Real.rpow_nonneg hs0.le _
  have hcr0 : 0 ≤ c ^ (-r) := Real.rpow_nonneg hc.le _
  have hr1 : 0 < r - 1 := by linarith
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hbs, hcs]
  -- `K c^{−r} s^{−r} ((s+ℓ)/ℓ + 1) ≤ K c^{−r} (1/ℓ + 2) s^{1−r}`
  have h1 : (s + ℓ) / ℓ + 1 ≤ (1 / ℓ + 2) * s := by
    rw [add_div, div_self hℓ.ne']
    have : s / ℓ = 1 / ℓ * s := by ring
    nlinarith
  have h2 : K * (c ^ (-r) * s ^ (-r)) * ((s + ℓ) / ℓ + 1) ≤ K * c ^ (-r) * (1 / ℓ + 2) * s ^ (1 - r) := by
    calc K * (c ^ (-r) * s ^ (-r)) * ((s + ℓ) / ℓ + 1) ≤ K * (c ^ (-r) * s ^ (-r)) * ((1 / ℓ + 2) * s) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K * c ^ (-r) * (1 / ℓ + 2) * (s ^ (-r) * s) := by ring
      _ = _ := by rw [hsr]
  have h3 : s ^ (1 - r) / (ℓ * (r - 1)) = 1 / (ℓ * (r - 1)) * s ^ (1 - r) := by ring
  rw [h3]
  nlinarith

/-- **Graph node `MK:thm11.2#time-sum`** (MK l. 1706–1714, `δ = 0`): for `ℓ > 0`, `t₀ ≥ 0`, `1 < p < 3/2` and
`r = 3/(2p) ∈ (1, 3/2)` there is `C` (depending only on `p, ℓ, t₀`) with
`Σ_{n : t_n > 0} t_n^{−r} e^{−b²/(2p t_n)} ≤ C b^{2−2r}` for every `b ≥ 1`. -/
theorem time_sum {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 3 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 1 ≤ b →
      ∑' n : ℕ, (if 0 < t₀ + n * ℓ then ENNReal.ofReal ((t₀ + n * ℓ) ^ (-(3 / (2 * p))) *
          Real.exp (-(b ^ 2 / (2 * p * (t₀ + n * ℓ))))) else 0) ≤
        ENNReal.ofReal (C * b ^ (2 - 2 * (3 / (2 * p)))) := by
  have hp0 : 0 < p := by linarith
  have hr : 1 < 3 / (2 * p) := by rw [lt_div_iff₀ (by positivity)]; linarith
  obtain ⟨C, hC, h⟩ := tsum_timeTerm_le ht₀ hℓ hr (c := 1 / (2 * p)) (by positivity)
  refine ⟨C, hC, fun b hb => (le_of_eq ?_).trans (h b hb)⟩
  refine tsum_congr fun n => ?_
  split_ifs
  · congr 3
    field_simp
  · rfl

/-! ## One generation: the centred `p`-th moment of a unit-supported characteristic -/

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The centred moment of a unit-supported characteristic vanishes off the window: for `u ∉ [0,1)`,
`∫ |θ(u,z) − m(u)|^p ν(dz) = 0`. -/
theorem lintegral_enorm_sub_meanChar_rpow_eq_zero {𝒵 : Type*} [MeasurableSpace 𝒵] {ν : Measure 𝒵} {p : ℝ}
    (hp0 : 0 < p) {θ : ℝ → 𝒵 → ℝ} (hθ : ∀ u z, u ∉ Ico (0 : ℝ) 1 → θ u z = 0) {u : ℝ} (hu : u ∉ Ico (0 : ℝ) 1) :
    ∫⁻ z, ‖θ u z - meanChar ν θ u‖ₑ ^ p ∂ν = 0 := by
  have hm : meanChar ν θ u = 0 := by
    rw [meanChar]; simp [hθ u _ hu]
  simp [hm, hθ u _ hu, ENNReal.zero_rpow_of_pos hp0]

/-- **The one-point moment** at `δ = 0` (MK l. 1684–1691, (11.7)): `E|centVar_{t,x}|^p ≤
2^p e^{γ(1−a)} e^{(p−1)dt} e^{−(p−1)γS} B · winMass a t S`. -/
theorem lintegral_enorm_centVar_unit_le {𝒵 : Type*} [MeasurableSpace 𝒵] (hW : IsWhiteNoise P W) {γ : ℝ}
    (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) (x : Rd d) (S : ℝ)
    {Sx : Set (Rd d)} {Z : Rd d → Ω → 𝒵} (hZ : Measurable[wnsSigma P W Sx (Real.exp (-t))] (Z x))
    {ν : Measure 𝒵} (hlaw : P.map (Z x) = ν) {θ : ℝ → 𝒵 → ℝ} (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ u z, u ∉ Ico (0 : ℝ) 1 → θ u z = 0) {p B : ℝ} (hp1 : 1 < p)
    (hB : ∀ u, ∫⁻ z, ‖θ u z‖ₑ ^ p ∂ν ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ‖centVar P W γ γ a t S θ ν Z x ω‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (2 ^ p * Real.exp (γ * (1 - a)) * Real.exp ((p - 1) * (d * t)) *
        Real.exp (-((p - 1) * γ * S))) * ENNReal.ofReal B * winMass a t S := by
  have := hW.isProbabilityMeasure
  have hZm := MinkowskiContent.Occupation.measurable_of_wnsSigma hZ
  have hν : IsProbabilityMeasure ν :=
    hlaw ▸ (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).2 inferInstance
  have hp0 : 0 < p := by linarith
  have hmm := MinkowskiContent.Occupation.measurable_meanChar ν hθm
  set c := Real.exp ((p - 1) * (d * t) - p * (γ * S)) with hc
  have hpt : ∀ ω, ‖centVar P W γ γ a t S θ ν Z x ω‖ₑ ^ p = (alive P W γ a t x).indicator (fun ω =>
      ENNReal.ofReal (Real.exp (d * t)) * (ENNReal.ofReal c *
        ‖θ (height P W γ a t x ω - S) (Z x ω) - meanChar ν θ (height P W γ a t x ω - S)‖ₑ ^ p)) ω := by
    intro ω
    rw [MinkowskiContent.Occupation.centVar_eq P W γ γ a ht S θ ν Z x ω]
    by_cases h : ω ∈ alive P W γ a t x
    · simp only [indicator_of_mem h, enorm_mul, Real.enorm_of_nonneg (Real.exp_pos _).le]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp0.le,
        ← Real.exp_mul, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 3
      ring
    · simp [h, ENNReal.zero_rpow_of_pos hp0]
  simp_rw [hpt]
  have hF : Measurable fun q : ℝ × 𝒵 => ENNReal.ofReal c * ‖θ (q.1 - S) q.2 - meanChar ν θ (q.1 - S)‖ₑ ^ p :=
    measurable_const.mul (((hθm.comp ((measurable_fst.sub_const S).prodMk measurable_snd)).sub
      (hmm.comp (measurable_fst.sub_const S))).enorm.pow_const p)
  rw [lintegral_alive_mark_eq_crit hW hγd ha ht x hZ hF, hlaw]
  -- the inner integral is at most `e^{γ(S+1)} c 2^p B 1_{[S,S+1)}`
  have hin : ∀ y, ENNReal.ofReal (Real.exp (γ * y)) *
      ∫⁻ z, ENNReal.ofReal c * ‖θ (y - S) z - meanChar ν θ (y - S)‖ₑ ^ p ∂ν ≤
        (ENNReal.ofReal (Real.exp (γ * (S + 1)) * c * 2 ^ p) * ENNReal.ofReal B) *
          (Ico S (S + 1)).indicator 1 y := by
    intro y
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    by_cases hy : y ∈ Ico S (S + 1)
    · rw [indicator_of_mem hy, Pi.one_apply, mul_one]
      have h1 := MinkowskiContent.Occupation.lintegral_enorm_sub_meanChar_rpow_le hp1 hθm (ν := ν) (y - S)
      have h2 : ENNReal.ofReal (Real.exp (γ * y)) ≤ ENNReal.ofReal (Real.exp (γ * (S + 1))) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hy.2.le hγ.le))
      calc ENNReal.ofReal (Real.exp (γ * y)) *
            (ENNReal.ofReal c * ∫⁻ z, ‖θ (y - S) z - meanChar ν θ (y - S)‖ₑ ^ p ∂ν)
          ≤ ENNReal.ofReal (Real.exp (γ * (S + 1))) * (ENNReal.ofReal c * (2 ^ p * ENNReal.ofReal B)) :=
            mul_le_mul' h2 (mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl (hB _))))
        _ = _ := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le, ENNReal.ofReal_ofNat]
            ring
    · have hu : y - S ∉ Ico (0 : ℝ) 1 := fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [lintegral_enorm_sub_meanChar_rpow_eq_zero hp0 hθ hu, indicator_of_notMem hy]
      simp
  have hkill := killedExp_mono a t hin
  have hconst : killedExp a t (fun y => (ENNReal.ofReal (Real.exp (γ * (S + 1)) * c * 2 ^ p) *
      ENNReal.ofReal B) * (Ico S (S + 1)).indicator 1 y) =
      (ENNReal.ofReal (Real.exp (γ * (S + 1)) * c * 2 ^ p) * ENNReal.ofReal B) * winMass a t S := by
    rw [killedExp, lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    rfl
  rw [hconst] at hkill
  refine (mul_le_mul' le_rfl hkill).trans (le_of_eq ?_)
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 3
  rw [hc, show 2 ^ p * Real.exp (γ * (1 - a)) * Real.exp ((p - 1) * (d * t)) * Real.exp (-((p - 1) * γ * S)) =
      2 ^ p * Real.exp (γ * (1 - a) + (p - 1) * (d * t) + -((p - 1) * γ * S)) by
        rw [Real.exp_add, Real.exp_add]; ring,
    show Real.exp (-(γ * a)) * (Real.exp (γ * (S + 1)) * Real.exp ((p - 1) * (d * t) - p * (γ * S)) * 2 ^ p) =
      2 ^ p * Real.exp (-(γ * a) + γ * (S + 1) + ((p - 1) * (d * t) - p * (γ * S))) by
        rw [Real.exp_add, Real.exp_add]; ring]
  congr 2
  ring

/-- For `t > 0` the window mass is the killed integral `∫_{(0,∞) ∩ [S,S+1)} p⁺_t(a,y) dy` of the source. -/
theorem winMass_eq {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (S : ℝ) :
    winMass a t S = ∫⁻ y in Ioi 0 ∩ Ico S (S + 1), ENNReal.ofReal (killedDens t a y) := by
  rw [winMass, killedExp_eq_lintegral ha ht (measurable_one.indicator measurableSet_Ico), Set.inter_comm,
    ← setLIntegral_indicator measurableSet_Ico]
  refine lintegral_congr fun y => ?_
  by_cases h : y ∈ Ico S (S + 1)
  · simp [indicator_of_mem h]
  · simp [indicator_of_notMem h]

/-! ## Minkowski over the times -/

/-- **Graph node `MK:thm11.2#unit-occupation-reduction`** (MK l. 1684–1699): for a characteristic `θ` supported in
`u ∈ [0,1)` with `sup_u E|θ(u,Z)|^p ≤ B`, `‖C_S(θ)‖_p ≤ C B^{1/p} e^{−(p−1)γS/p} Σ_n winMass(t_n)^{1/p}` for every `S`, with
`C` depending only on `a, d, γ, p, R, w` (not on `θ, B, S`). For `t_n > 0`, `winMass a t_n S = ∫_{(0,∞)∩[S,S+1)} p⁺_{t_n}(a,y) dy`
(`winMass_eq`); the generation-zero term (`t₀ = 0`) is `1{a ∈ [S,S+1)} ≤ 1` (`killedExp_zero`), "directly bounded". -/
theorem unit_occupation_reduction (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    {a : ℝ} (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (R : ℝ) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {w : Rd d → ℝ} (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {𝒵 : Type} [MeasurableSpace 𝒵] (Z : ℕ → Rd d → Ω → 𝒵) (ν : Measure 𝒵) (θ : ℝ → 𝒵 → ℝ)
      (B : ℝ), IsMarks P W R t₀ ℓ Z ν → Measurable (Function.uncurry θ) → (∀ u z, u ∉ Ico (0 : ℝ) 1 → θ u z = 0) →
      (∀ u, ∫⁻ z, ‖θ u z‖ₑ ^ p ∂ν ≤ ENNReal.ofReal B) → ∀ S : ℝ,
        (∫⁻ ω, ‖∑' n : ℕ, ∫ x, w x * centVar P W γ γ a (t₀ + n * ℓ) S θ ν (Z n) x ω‖ₑ ^ p ∂P) ^ (1 / p) ≤
          ENNReal.ofReal C * ENNReal.ofReal B ^ (1 / p) * ENNReal.ofReal (Real.exp (-((p - 1) * γ * S / p))) *
            ∑' n : ℕ, winMass a (t₀ + n * ℓ) S ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1' : 0 ≤ 1 / p := by positivity
  obtain ⟨Csp, hCsp, hsp⟩ := centering_spatial_moment hW hp1 hp2 R hwm hwc hCw
  set V := (volume (tsupport w)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hVe : volume (tsupport w) = ENNReal.ofReal V := (ENNReal.ofReal_toReal hwc.isCompact.measure_lt_top.ne).symm
  set C₁ := Csp * V * 2 ^ p * Real.exp (γ * (1 - a)) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨C₁ ^ (1 / p), Real.rpow_nonneg hC₁0 _, fun {𝒵} _ Z ν θ B hZ hθm hθ hB S => ?_⟩
  have := hW.isProbabilityMeasure
  have hν : IsProbabilityMeasure ν := (hZ.law 0 0) ▸ (Measure.isProbabilityMeasure_map_iff
    (MinkowskiContent.Occupation.measurable_of_wnsSigma (hZ.loc 0 0)).aemeasurable).2 inferInstance
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  set X : ℕ → Ω → ℝ := fun n ω => ∫ x, w x * centVar P W γ γ a (t₀ + n * ℓ) S θ ν (Z n) x ω with hX
  have hUm : ∀ n : ℕ, Measurable (Function.uncurry (centVar P W γ γ a (t₀ + n * ℓ) S θ ν (Z n))) := fun n =>
    MinkowskiContent.Occupation.measurable_centVar_uncurry γ a (htn n) γ S hθm ν (hZ.meas n)
  have hXm : ∀ n, Measurable (X n) := fun n =>
    (((hwm.comp measurable_fst).mul (hUm n)).stronglyMeasurable.integral_prod_left).measurable
  set e := Real.exp (-((p - 1) * γ * S)) with he
  -- (1) the `p`-th moment of one generation
  have hmom : ∀ n : ℕ, ∫⁻ ω, ‖X n ω‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (C₁ * e) * ENNReal.ofReal B * winMass a (t₀ + n * ℓ) S := by
    intro n
    set t := t₀ + n * ℓ with ht
    set E := 2 ^ p * Real.exp (γ * (1 - a)) * Real.exp ((p - 1) * (d * t)) * e with hE
    have hE0 : 0 ≤ E := by positivity
    have hU : ∀ x, ∫⁻ ω, ‖centVar P W γ γ a t S θ ν (Z n) x ω‖ₑ ^ p ∂P ≤
        ENNReal.ofReal E * ENNReal.ofReal B * winMass a t S := fun x =>
      lintegral_enorm_centVar_unit_le hW hγ hγd ha (htn n) x S (hZ.loc n x) (hZ.law n x) hθm hθ hp1 hB
    have hK : ∀ x, ∫⁻ ω, ‖centVar P W γ γ a t S θ ν (Z n) x ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal (E * B) := by
      intro x
      refine (hU x).trans ?_
      rw [ENNReal.ofReal_mul hE0]
      calc ENNReal.ofReal E * ENNReal.ofReal B * winMass a t S ≤ ENNReal.ofReal E * ENNReal.ofReal B * 1 :=
            mul_le_mul' le_rfl (winMass_le_one a t S)
        _ = _ := mul_one _
    have h := hsp γ γ a t S θ ν (Z n) (E * B) (htn n) hθm (hZ.meas n) (hZ.loc n) (hZ.law n) hK
    refine h.trans ?_
    have hexp : Real.exp (-(d * (p - 1) * t)) * Real.exp ((p - 1) * (d * t)) = 1 := by
      rw [← Real.exp_add, show -(d * (p - 1) * t) + (p - 1) * (d * t) = 0 by ring, Real.exp_zero]
    calc ENNReal.ofReal (Csp * Real.exp (-(d * (p - 1) * t))) *
          ∫⁻ x in tsupport w, ∫⁻ ω, ‖centVar P W γ γ a t S θ ν (Z n) x ω‖ₑ ^ p ∂P
        ≤ ENNReal.ofReal (Csp * Real.exp (-(d * (p - 1) * t))) *
          ∫⁻ _x in tsupport w, ENNReal.ofReal E * ENNReal.ofReal B * winMass a t S :=
          mul_le_mul' le_rfl (lintegral_mono fun x => hU x)
      _ = ENNReal.ofReal (Csp * Real.exp (-(d * (p - 1) * t)) * E * V) * ENNReal.ofReal B * winMass a t S := by
          have hA : 0 ≤ Csp * Real.exp (-(d * (p - 1) * t)) := by positivity
          rw [setLIntegral_const, hVe, ENNReal.ofReal_mul (mul_nonneg hA hE0), ENNReal.ofReal_mul hA]
          ring
      _ = ENNReal.ofReal (C₁ * e) * ENNReal.ofReal B * winMass a t S := by
          congr 3
          rw [hC₁, hE]
          linear_combination (Csp * V * 2 ^ p * Real.exp (γ * (1 - a)) * e) * hexp
  -- (2) the `L^p` norm of one generation
  have hnorm : ∀ n : ℕ, (∫⁻ ω, ‖X n ω‖ₑ ^ p ∂P) ^ (1 / p) ≤
      ENNReal.ofReal (C₁ ^ (1 / p)) * ENNReal.ofReal B ^ (1 / p) *
        ENNReal.ofReal (Real.exp (-((p - 1) * γ * S / p))) * winMass a (t₀ + n * ℓ) S ^ (1 / p) := by
    intro n
    refine (ENNReal.rpow_le_rpow (hmom n) hp1').trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp1', ENNReal.mul_rpow_of_nonneg _ _ hp1',
      ENNReal.ofReal_mul hC₁0, ENNReal.mul_rpow_of_nonneg _ _ hp1',
      ENNReal.ofReal_rpow_of_nonneg hC₁0 hp1', ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp1',
      ← Real.exp_mul]
    rw [mul_right_comm (ENNReal.ofReal (C₁ ^ (1 / p)))]
    congr 4
    ring
  -- (3) Minkowski over the generations
  calc (∫⁻ ω, ‖∑' n : ℕ, X n ω‖ₑ ^ p ∂P) ^ (1 / p)
      ≤ (∫⁻ ω, (∑' n : ℕ, ‖X n ω‖ₑ) ^ p ∂P) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun ω => ENNReal.rpow_le_rpow enorm_tsum_le_tsum_enorm hp0.le) hp1'
    _ ≤ ∑' n : ℕ, (∫⁻ ω, ‖X n ω‖ₑ ^ p ∂P) ^ (1 / p) :=
        lintegral_tsum_rpow_le hp1.le fun n => (hXm n).enorm.aemeasurable
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (C₁ ^ (1 / p)) * ENNReal.ofReal B ^ (1 / p) *
          ENNReal.ofReal (Real.exp (-((p - 1) * γ * S / p))) * winMass a (t₀ + n * ℓ) S ^ (1 / p) :=
        ENNReal.tsum_le_tsum hnorm
    _ = _ := ENNReal.tsum_mul_left

/-! ## The window sum -/

/-- **The window sum** (MK l. 1699–1724, `δ = 0`): there is `C` (depending only on `a, ℓ, t₀, p`) with
`Σ_n winMass(t_n)^{1/p} ≤ C (1 + S₊)^{2−2/p}` for every real `S`: for `S ≥ 2(a+1)` by the reflection window bound and the
time sum (`b = S − a ≥ S/2`), for `S ≤ 2(a+1)` by the `t^{−3/2}` tail (`3/(2p) > 1`). -/
theorem tsum_winMass_rpow_le {a : ℝ} (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {p : ℝ} (hp1 : 1 < p)
    (hp2 : p < 3 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ℝ,
      ∑' n : ℕ, winMass a (t₀ + n * ℓ) S ^ (1 / p) ≤ ENNReal.ofReal (C * (1 + max S 0) ^ (2 - 2 / p)) := by
  have hp0 : 0 < p := by linarith
  have hp1' : 0 ≤ 1 / p := by positivity
  set r := 3 / (2 * p) with hrdef
  have hr : 1 < r := by rw [hrdef, lt_div_iff₀ (by positivity)]; linarith
  have hexp0 : 0 ≤ 2 - 2 / p := by
    have : 2 / p ≤ 2 := by rw [div_le_iff₀ hp0]; linarith
    linarith
  obtain ⟨CT, hCT, hT⟩ := time_sum ht₀ hℓ hp1 hp2
  set CL := (4 * a) ^ (1 / p) * CT * 2 ^ (2 * r - 2) with hCL
  have hCL0 : 0 ≤ CL := by positivity
  set K := 2 * a * (2 * a + 3) with hK
  have hK0 : 0 ≤ K := by positivity
  set Cs := ((1 + ℓ) / ℓ + 1) + K ^ (1 / p) * (1 / (ℓ * (r - 1))) with hCs
  have hr1 : 0 < r - 1 := by linarith
  have hCs0 : 0 ≤ Cs := by positivity
  refine ⟨CL + Cs, by positivity, fun S => ?_⟩
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  have hpow1 : 1 ≤ (1 + max S 0) ^ (2 - 2 / p) :=
    Real.one_le_rpow (by linarith [le_max_right S 0]) hexp0
  by_cases hS : 2 * (a + 1) ≤ S
  · -- large thresholds
    have hS0 : 0 < S := by linarith
    set b := S - a with hb
    have hb1 : 1 ≤ b := by linarith
    have hbS : S / 2 ≤ b := by linarith
    have hpt : ∀ n : ℕ, winMass a (t₀ + n * ℓ) S ^ (1 / p) ≤ ENNReal.ofReal ((4 * a * S) ^ (1 / p)) *
        (if 0 < t₀ + n * ℓ then ENNReal.ofReal ((t₀ + n * ℓ) ^ (-(3 / (2 * p))) *
          Real.exp (-(b ^ 2 / (2 * p * (t₀ + n * ℓ))))) else 0) := by
      intro n
      by_cases h0 : 0 < t₀ + n * ℓ
      · rw [if_pos h0]
        set t := t₀ + n * ℓ with ht
        have h := ENNReal.rpow_le_rpow (winMass_le_large ha h0 hS) hp1'
        have hta : 0 ≤ t ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg h0.le _
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp1'] at h
        refine h.trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
        congr 1
        rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, Real.mul_rpow (by positivity) hta,
          ← Real.rpow_mul h0.le, ← Real.exp_mul, mul_assoc]
        congr 3
        · ring
        · rw [hb]; field_simp
      · have : t₀ + n * ℓ = 0 := le_antisymm (not_lt.1 h0) (htn n)
        rw [this, winMass_zero ha (by linarith), ENNReal.zero_rpow_of_pos (by positivity)]
        exact zero_le
    calc ∑' n : ℕ, winMass a (t₀ + n * ℓ) S ^ (1 / p)
        ≤ ∑' n : ℕ, ENNReal.ofReal ((4 * a * S) ^ (1 / p)) *
          (if 0 < t₀ + n * ℓ then ENNReal.ofReal ((t₀ + n * ℓ) ^ (-(3 / (2 * p))) *
            Real.exp (-(b ^ 2 / (2 * p * (t₀ + n * ℓ))))) else 0) := ENNReal.tsum_le_tsum hpt
      _ ≤ ENNReal.ofReal ((4 * a * S) ^ (1 / p)) * ENNReal.ofReal (CT * b ^ (2 - 2 * (3 / (2 * p)))) := by
          rw [ENNReal.tsum_mul_left]; exact mul_le_mul' le_rfl (hT b hb1)
      _ ≤ ENNReal.ofReal ((CL + Cs) * (1 + max S 0) ^ (2 - 2 / p)) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← hrdef]
          have h1 : b ^ (2 - 2 * r) ≤ (S / 2) ^ (2 - 2 * r) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hbS (by linarith)
          have h2 : (S / 2) ^ (2 - 2 * r) = S ^ (2 - 2 * r) * 2 ^ (2 * r - 2) := by
            rw [Real.div_rpow hS0.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
            congr 2; ring
          have h3 : (4 * a * S) ^ (1 / p) = (4 * a) ^ (1 / p) * S ^ (1 / p) :=
            Real.mul_rpow (by positivity) hS0.le
          have h4 : S ^ (1 / p) * S ^ (2 - 2 * r) = S ^ (2 - 2 / p) := by
            rw [← Real.rpow_add hS0, hrdef]
            congr 1; field_simp; ring
          have h5 : S ^ (2 - 2 / p) ≤ (1 + max S 0) ^ (2 - 2 / p) :=
            Real.rpow_le_rpow hS0.le (by linarith [le_max_left S 0]) hexp0
          have hSr : 0 ≤ S ^ (1 / p) := Real.rpow_nonneg hS0.le _
          have h4a : 0 ≤ (4 * a) ^ (1 / p) := Real.rpow_nonneg (by positivity) _
          have h2r : 0 ≤ (2 : ℝ) ^ (2 * r - 2) := Real.rpow_nonneg (by norm_num) _
          have hpw0 : 0 ≤ (1 + max S 0) ^ (2 - 2 / p) := by linarith
          calc (4 * a * S) ^ (1 / p) * (CT * b ^ (2 - 2 * r))
              ≤ (4 * a * S) ^ (1 / p) * (CT * (S / 2) ^ (2 - 2 * r)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCT) (Real.rpow_nonneg (by positivity) _)
            _ = CL * (S ^ (1 / p) * S ^ (2 - 2 * r)) := by rw [h2, h3, hCL]; ring
            _ = CL * S ^ (2 - 2 / p) := by rw [h4]
            _ ≤ CL * (1 + max S 0) ^ (2 - 2 / p) := mul_le_mul_of_nonneg_left h5 hCL0
            _ ≤ (CL + Cs) * (1 + max S 0) ^ (2 - 2 / p) :=
                mul_le_mul_of_nonneg_right (by linarith) hpw0
  · -- small thresholds
    have hS' : S ≤ 2 * (a + 1) := le_of_lt (not_le.1 hS)
    have hpt : ∀ n : ℕ, winMass a (t₀ + n * ℓ) S ^ (1 / p) ≤
        (if t₀ + n * ℓ ≤ 1 + ℓ then (1 : ℝ≥0∞) else 0) + ENNReal.ofReal (K ^ (1 / p)) *
          (if 1 + ℓ < t₀ + n * ℓ then ENNReal.ofReal ((t₀ + n * ℓ) ^ (-r)) else 0) := by
      intro n
      by_cases h1 : t₀ + n * ℓ ≤ 1 + ℓ
      · rw [if_pos h1, if_neg (not_lt.2 h1), mul_zero, add_zero]
        exact ENNReal.rpow_le_one (winMass_le_one _ _ _) hp1'
      · rw [if_neg h1, if_pos (not_le.1 h1), zero_add]
        have h0 : 0 < t₀ + n * ℓ := by linarith [not_le.1 h1]
        have h := ENNReal.rpow_le_rpow (winMass_le_small ha h0 hS') hp1'
        have hta : 0 ≤ (t₀ + n * ℓ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg h0.le _
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp1'] at h
        refine h.trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hK0 _), Real.mul_rpow hK0 hta, ← Real.rpow_mul h0.le, hrdef]
        congr 3
        ring
    have hcount := tsum_ite_le_count ht₀ hℓ (L := 1 + ℓ) (by linarith) (1 : ℝ≥0∞)
    have htail := tsum_tail_rpow_le (t₀ := t₀) hℓ one_pos hr
    rw [Real.one_rpow] at htail
    calc ∑' n : ℕ, winMass a (t₀ + n * ℓ) S ^ (1 / p)
        ≤ ∑' n : ℕ, ((if t₀ + n * ℓ ≤ 1 + ℓ then (1 : ℝ≥0∞) else 0) + ENNReal.ofReal (K ^ (1 / p)) *
          (if 1 + ℓ < t₀ + n * ℓ then ENNReal.ofReal ((t₀ + n * ℓ) ^ (-r)) else 0)) := ENNReal.tsum_le_tsum hpt
      _ ≤ 1 * ENNReal.ofReal ((1 + ℓ) / ℓ + 1) + ENNReal.ofReal (K ^ (1 / p)) *
          ENNReal.ofReal (1 / (ℓ * (r - 1))) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
          exact add_le_add hcount (mul_le_mul' le_rfl htail)
      _ = ENNReal.ofReal Cs := by
          rw [one_mul, ← ENNReal.ofReal_mul (Real.rpow_nonneg hK0 _), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
      _ ≤ ENNReal.ofReal ((CL + Cs) * (1 + max S 0) ^ (2 - 2 / p)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith

/-! ## (11.8) and the headline -/

/-- On `{t < τ_a(x)}` the height is positive, so for `S < −1` the window `Y − S ∈ [0, 1)` is never reached and the centred
occupation vanishes identically. -/
theorem centVar_eq_zero_of_lt {𝒵 : Type*} [MeasurableSpace 𝒵] (γ a : ℝ) {t : ℝ} (ht : 0 ≤ t) {S : ℝ} (hS : S < -1)
    {θ : ℝ → 𝒵 → ℝ} (hθ : ∀ u z, u ∉ Ico (0 : ℝ) 1 → θ u z = 0) (ν : Measure 𝒵) (Z : Rd d → Ω → 𝒵) (x : Rd d)
    (ω : Ω) : centVar P W γ γ a t S θ ν Z x ω = 0 := by
  rw [MinkowskiContent.Occupation.centVar_eq P W γ γ a ht S θ ν Z x ω]
  by_cases h : ω ∈ alive P W γ a t x
  · have hY : 0 < height P W γ a t x ω := h t ⟨ht, le_rfl⟩
    have hu : height P W γ a t x ω - S ∉ Ico (0 : ℝ) 1 := fun hu => by linarith [hu.2]
    have hm : meanChar ν θ (height P W γ a t x ω - S) = 0 := by
      rw [meanChar]; simp [hθ _ _ hu]
    rw [indicator_of_mem h, hθ _ _ hu, hm, sub_zero, mul_zero]
  · rw [indicator_of_notMem h]

/-- **Graph node `MK:eq11.8`** ((11.8) at `δ = 0`, MK l. 1684–1730): there is `C` (depending only on
`a, d, γ, ℓ, p, R, t₀, w`; not on `θ, B, S`) such that for every characteristic `θ` supported in `u ∈ [0,1)` with
`sup_u E|θ(u,Z)|^p ≤ B`: `‖C_S(θ)‖_p ≤ C B^{1/p} (1 + S₊)^{2−2/p} e^{−(p−1)γS/p}` uniformly for `S ≥ −1`, and
`C_S(θ) = 0` for `S < −1`. -/
theorem eq11_8 (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    {a : ℝ} (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (R : ℝ) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 3 / 2)
    {w : Rd d → ℝ} (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {𝒵 : Type} [MeasurableSpace 𝒵] (Z : ℕ → Rd d → Ω → 𝒵) (ν : Measure 𝒵) (θ : ℝ → 𝒵 → ℝ)
      (B : ℝ), IsMarks P W R t₀ ℓ Z ν → Measurable (Function.uncurry θ) → (∀ u z, u ∉ Ico (0 : ℝ) 1 → θ u z = 0) →
      (∀ u, ∫⁻ z, ‖θ u z‖ₑ ^ p ∂ν ≤ ENNReal.ofReal B) →
        (∀ S : ℝ, -1 ≤ S →
          (∫⁻ ω, ‖∑' n : ℕ, ∫ x, w x * centVar P W γ γ a (t₀ + n * ℓ) S θ ν (Z n) x ω‖ₑ ^ p ∂P) ^ (1 / p) ≤
            ENNReal.ofReal C * ENNReal.ofReal B ^ (1 / p) *
              ENNReal.ofReal ((1 + max S 0) ^ (2 - 2 / p) * Real.exp (-((p - 1) * γ * S / p)))) ∧
        (∀ S : ℝ, S < -1 → ∀ ω, ∑' n : ℕ, ∫ x, w x * centVar P W γ γ a (t₀ + n * ℓ) S θ ν (Z n) x ω = 0) := by
  obtain ⟨C₁, hC₁, h₁⟩ := unit_occupation_reduction hW hγ hγd ha ht₀ hℓ R hp1 (by linarith) hwm hwc hCw
  obtain ⟨C₂, hC₂, h₂⟩ := tsum_winMass_rpow_le ha ht₀ hℓ hp1 hp2
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun {𝒵} _ Z ν θ B hZ hθm hθ hB => ⟨fun S _ => ?_, fun S hS ω => ?_⟩⟩
  · refine (h₁ Z ν θ B hZ hθm hθ hB S).trans ?_
    refine (mul_le_mul' le_rfl (h₂ S)).trans (le_of_eq ?_)
    have hpw : 0 ≤ (1 + max S 0) ^ (2 - 2 / p) := Real.rpow_nonneg (by linarith [le_max_right S 0]) _
    rw [ENNReal.ofReal_mul hC₁, ENNReal.ofReal_mul hC₂, ENNReal.ofReal_mul hpw]
    ring
  · have h0 : ∀ n : ℕ, ∫ x, w x * centVar P W γ γ a (t₀ + n * ℓ) S θ ν (Z n) x ω = 0 := by
      intro n
      have hn : (0 : ℝ) ≤ t₀ + n * ℓ := by positivity
      simp [centVar_eq_zero_of_lt γ a hn hS hθ ν (Z n) _ ω]
    simp [h0]

/-- **OCC-0 headline** ((11.8) at δ = 0, MK l. 1660–1690): centred occupation of a unit-supported characteristic,
`E|C_S(θ)|^p ≤ C B (1 + S₊)^{2p−2} e^{−(p−1)γS}` for `S ≥ −1`; constants before the marks. -/
theorem lintegral_centOcc_unit_rpow_le (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    {a : ℝ} (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (R : ℝ) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 3 / 2)
    {w : Rd d → ℝ} (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {𝒵 : Type} [MeasurableSpace 𝒵] (Z : ℕ → Rd d → Ω → 𝒵) (ν : Measure 𝒵) (θ : ℝ → 𝒵 → ℝ)
      (B : ℝ), IsMarks P W R t₀ ℓ Z ν → Measurable (Function.uncurry θ) → (∀ u z, u ∉ Ico (0 : ℝ) 1 → θ u z = 0) →
      (∀ u, ∫⁻ z, ‖θ u z‖ₑ ^ p ∂ν ≤ ENNReal.ofReal B) → ∀ S : ℝ, -1 ≤ S →
        ∫⁻ ω, ‖∑' n : ℕ, ∫ x, w x * centVar P W γ γ a (t₀ + n * ℓ) S θ ν (Z n) x ω‖ₑ ^ p ∂P ≤
          ENNReal.ofReal (C * B * (1 + max S 0) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * S))) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, h⟩ := eq11_8 hW hγ hγd ha ht₀ hℓ R hp1 hp2 hwm hwc hCw
  refine ⟨C ^ p, Real.rpow_nonneg hC _, fun {𝒵} _ Z ν θ B hZ hθm hθ hB S hS => ?_⟩
  have h1 := (h Z ν θ B hZ hθm hθ hB).1 S hS
  set I := ∫⁻ ω, ‖∑' n : ℕ, ∫ x, w x * centVar P W γ γ a (t₀ + n * ℓ) S θ ν (Z n) x ω‖ₑ ^ p ∂P with hI
  have hpw : 0 ≤ (1 + max S 0) ^ (2 - 2 / p) := Real.rpow_nonneg (by linarith [le_max_right S 0]) _
  have hY : 0 ≤ (1 + max S 0) ^ (2 - 2 / p) * Real.exp (-((p - 1) * γ * S / p)) :=
    mul_nonneg hpw (Real.exp_pos _).le
  have h2 := ENNReal.rpow_le_rpow h1 hp0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hC hp0.le, ENNReal.ofReal_rpow_of_nonneg hY hp0.le] at h2
  refine h2.trans (le_of_eq ?_)
  have hpow : ((1 + max S 0) ^ (2 - 2 / p) * Real.exp (-((p - 1) * γ * S / p))) ^ p =
      (1 + max S 0) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * S)) := by
    rw [Real.mul_rpow hpw (Real.exp_pos _).le, ← Real.rpow_mul (by linarith [le_max_right S 0]), ← Real.exp_mul]
    congr 2
    · field_simp
    · field_simp
  rw [hpow, mul_comm (ENNReal.ofReal (C ^ p)) (ENNReal.ofReal B), mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hC _), mul_comm (ENNReal.ofReal B),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-! ## MK-C C2: the semigroup form and the killed `κ` (for the packets OCC-A, OCC-B, CO0) -/

/-- **(11.7), semigroup form** (`t > 0`, `a ≥ 0`): `P_t f(a) = e^{−γa} ∫_{(0,∞)} e^{γz} f(z) p⁺_t(a,z) dz`. -/
theorem killedOpR_eq_crit {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {a : ℝ} (ha : 0 ≤ a) {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Measurable f) :
    MinkowskiContent.Filtration.killedOpR d γ t f a =
      Real.exp (-(γ * a)) * ∫ z in Ioi 0, Real.exp (γ * z) * f z * killedDens t a z := by
  rw [MinkowskiContent.Filtration.killedOpR_eq_integral_kernel d γ ha ht hf, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [exp_mul_killedDriftDens_eq_crit hγd t a z, show γ * (z - a) = -(γ * a) + γ * z by ring, Real.exp_add]
  ring

/-- **The killed `κ`** `κ⁺_t(T) = E[e^{−η|a + B_t − T|}; min_{u≤t}(a + B_u) > 0]` (blueprint MK-C C2; the killed twin of
`MinkowskiContent.Occupation.occKappa`; defined through `killedExp`, so the `t = 0` term is kept). -/
def occKappaK (a η t T : ℝ) : ℝ≥0∞ := killedExp a t fun y => ENNReal.ofReal (Real.exp (-(η * |y - T|)))

theorem occKappaK_le_one (a : ℝ) {η : ℝ} (hη : 0 ≤ η) (t T : ℝ) : occKappaK a η t T ≤ 1 :=
  killedExp_le a t fun y => by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by
      have := mul_nonneg hη (abs_nonneg (y - T)); linarith))

/-- `|u| e^{−η|u|} ≤ (2/η) e^{−(η/2)|u|}` (`η > 0`). -/
theorem abs_mul_exp_neg_le {η : ℝ} (hη : 0 < η) (u : ℝ) :
    |u| * Real.exp (-(η * |u|)) ≤ 2 / η * Real.exp (-(η / 2 * |u|)) := by
  set x := η / 2 * |u| with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : x * Real.exp (-x) ≤ 1 := by
    have := Real.add_one_le_exp x
    have h2 : x ≤ Real.exp x := by linarith
    calc x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e : Real.exp (-(η * |u|)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add, hx]; congr 1; ring
  rw [e]
  have hu : |u| = 2 / η * x := by rw [hx]; field_simp
  rw [hu]
  calc 2 / η * x * (Real.exp (-x) * Real.exp (-x)) = 2 / η * (x * Real.exp (-x)) * Real.exp (-x) := by ring
    _ ≤ 2 / η * 1 * Real.exp (-x) := by gcongr
    _ = 2 / η * Real.exp (-x) := by ring

/-- **(E1) for `κ⁺`** (`a > 0`, `t > 0`, `η > 0`): `κ⁺_t(T) ≤ 2a (2T₊/η + 8/η²) t^{−3/2}`. -/
theorem occKappaK_le {a : ℝ} (ha : 0 < a) {η : ℝ} (hη : 0 < η) {t : ℝ} (ht : 0 < t) (T : ℝ) :
    occKappaK a η t T ≤ ENNReal.ofReal (2 * a * (2 * max T 0 / η + 8 / η ^ 2) * t ^ (-(3 / 2 : ℝ))) := by
  have hg : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-(η * |y - T|))) :=
    MinkowskiContent.Occupation.measurable_exp_neg_abs_sub η T
  have hta : 0 ≤ t ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
  set c := 2 * a * t ^ (-(3 / 2 : ℝ)) with hc
  have hc0 : 0 ≤ c := by positivity
  rw [occKappaK, killedExp_eq_lintegral ha ht hg]
  have hpt : ∀ z ∈ Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(η * |z - T|))) * ENNReal.ofReal (killedDens t a z) ≤
      ENNReal.ofReal c * (ENNReal.ofReal (max T 0) * ENNReal.ofReal (Real.exp (-(η * |z - T|))) +
        ENNReal.ofReal (2 / η) * ENNReal.ofReal (Real.exp (-(η / 2 * |z - T|)))) := by
    intro z hz
    have hz0 : 0 < z := hz
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hc0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk := killedDens_le_mul ht ha.le hz0.le
    have hE : Real.exp (-(z - a) ^ 2 / (2 * t)) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
    have hk' : killedDens t a z ≤ c * z := by
      calc killedDens t a z ≤ 2 * a * z * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(z - a) ^ 2 / (2 * t)) := hk
        _ ≤ 2 * a * z * t ^ (-(3 / 2 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hE (by positivity)
        _ = c * z := by rw [hc]; ring
    have hzT : z ≤ max T 0 + |z - T| := by
      have := le_abs_self (z - T); have := le_max_left T 0; linarith
    have hab := abs_mul_exp_neg_le hη (z - T)
    have hE0 := (Real.exp_pos (-(η * |z - T|))).le
    calc Real.exp (-(η * |z - T|)) * killedDens t a z ≤ Real.exp (-(η * |z - T|)) * (c * z) :=
          mul_le_mul_of_nonneg_left hk' hE0
      _ ≤ Real.exp (-(η * |z - T|)) * (c * (max T 0 + |z - T|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzT hc0) hE0
      _ = c * (max T 0 * Real.exp (-(η * |z - T|)) + |z - T| * Real.exp (-(η * |z - T|))) := by ring
      _ ≤ c * (max T 0 * Real.exp (-(η * |z - T|)) + 2 / η * Real.exp (-(η / 2 * |z - T|))) := by gcongr
  calc ∫⁻ z in Ioi 0, ENNReal.ofReal (Real.exp (-(η * |z - T|))) * ENNReal.ofReal (killedDens t a z)
      ≤ ∫⁻ z in Ioi 0, ENNReal.ofReal c * (ENNReal.ofReal (max T 0) * ENNReal.ofReal (Real.exp (-(η * |z - T|))) +
          ENNReal.ofReal (2 / η) * ENNReal.ofReal (Real.exp (-(η / 2 * |z - T|)))) :=
        setLIntegral_mono (measurable_const.mul ((measurable_const.mul hg).add (measurable_const.mul
          (MinkowskiContent.Occupation.measurable_exp_neg_abs_sub (η / 2) T)))) hpt
    _ ≤ ∫⁻ z, ENNReal.ofReal c * (ENNReal.ofReal (max T 0) * ENNReal.ofReal (Real.exp (-(η * |z - T|))) +
          ENNReal.ofReal (2 / η) * ENNReal.ofReal (Real.exp (-(η / 2 * |z - T|)))) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal c * (ENNReal.ofReal (max T 0) * ENNReal.ofReal (2 / η) +
          ENNReal.ofReal (2 / η) * ENNReal.ofReal (2 / (η / 2))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left (f := fun z => ENNReal.ofReal (max T 0) * ENNReal.ofReal (Real.exp (-(η * |z - T|))))
            (measurable_const.mul hg), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          MinkowskiContent.Occupation.lintegral_exp_neg_abs_sub hη T,
          MinkowskiContent.Occupation.lintegral_exp_neg_abs_sub (by positivity : 0 < η / 2) T]
    _ = ENNReal.ofReal (2 * a * (2 * max T 0 / η + 8 / η ^ 2) * t ^ (-(3 / 2 : ℝ))) := by
        rw [← ENNReal.ofReal_mul (le_max_right T 0), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hc0, hc]
        congr 1
        field_simp
        ring

/-- The constant of the killed time sum. -/
def killedSumConst (ℓ η r : ℝ) : ℝ := (1 + 2 * (2 / η + 8 / η ^ 2)) * (1 / ℓ + 2 + 1 / (ℓ * (3 * r / 2 - 1)))

/-- **The killed time sum** (blueprint MK-C C2): for `ℓ > 0`, `t₀ ≥ 0`, `η > 0`, `r > 2/3`, `a > 0` and real `T`,
`Σ_n κ⁺_{t_n}(T)^r ≤ killedSumConst ℓ η r · (1 + a)(1 + |T|)` (in `[0, ∞]`, so in particular finite). -/
theorem tsum_occKappaK_rpow_le {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {η : ℝ} (hη : 0 < η) {r : ℝ} (hr : 2 / 3 < r)
    {a : ℝ} (ha : 0 < a) (T : ℝ) :
    ∑' n : ℕ, occKappaK a η (t₀ + n * ℓ) T ^ r ≤ ENNReal.ofReal (killedSumConst ℓ η r * (1 + a) * (1 + |T|)) := by
  have hr0 : 0 < r := by linarith
  have hq : 1 < 3 * r / 2 := by linarith
  set B := 2 * a * (2 * max T 0 / η + 8 / η ^ 2) with hB
  have hB0 : 0 ≤ B := by positivity
  set s := 1 + B with hs
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hpt : ∀ n : ℕ, occKappaK a η (t₀ + n * ℓ) T ^ r ≤ (if t₀ + n * ℓ ≤ s + ℓ then (1 : ℝ≥0∞) else 0) +
      ENNReal.ofReal (B ^ r) * (if s + ℓ < t₀ + n * ℓ then ENNReal.ofReal ((t₀ + n * ℓ) ^ (-(3 * r / 2))) else 0) := by
    intro n
    by_cases h1 : t₀ + n * ℓ ≤ s + ℓ
    · rw [if_pos h1, if_neg (not_lt.2 h1), mul_zero, add_zero]
      exact ENNReal.rpow_le_one (occKappaK_le_one a hη.le _ T) hr0.le
    · rw [if_neg h1, if_pos (not_le.1 h1), zero_add]
      have h0 : 0 < t₀ + n * ℓ := by linarith [not_le.1 h1]
      have h := ENNReal.rpow_le_rpow (occKappaK_le ha hη h0 T) hr0.le
      have hta : 0 ≤ (t₀ + n * ℓ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg h0.le _
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0.le] at h
      refine h.trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hB0 _), Real.mul_rpow hB0 hta, ← Real.rpow_mul h0.le]
      congr 3
      ring
  have hcount := tsum_ite_le_count ht₀ hℓ (L := s + ℓ) (by linarith) (1 : ℝ≥0∞)
  have htail := tsum_tail_rpow_le (t₀ := t₀) hℓ hs0 hq
  refine (ENNReal.tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
  refine (add_le_add hcount (mul_le_mul' le_rfl htail)).trans ?_
  have hq1 : 0 < 3 * r / 2 - 1 := by linarith
  rw [one_mul, ← ENNReal.ofReal_mul (Real.rpow_nonneg hB0 _), ← ENNReal.ofReal_add (by positivity)
    (mul_nonneg (Real.rpow_nonneg hB0 _) (div_nonneg (Real.rpow_nonneg hs0.le _) (by positivity)))]
  refine ENNReal.ofReal_le_ofReal ?_
  -- `B^r s^{1−3r/2} ≤ s`
  have h1 : B ^ r * s ^ (1 - 3 * r / 2) ≤ s := by
    have hBs : B ^ r ≤ s ^ r := Real.rpow_le_rpow hB0 (by linarith) hr0.le
    calc B ^ r * s ^ (1 - 3 * r / 2) ≤ s ^ r * s ^ (1 - 3 * r / 2) :=
          mul_le_mul_of_nonneg_right hBs (Real.rpow_nonneg hs0.le _)
      _ = s ^ (1 - r / 2) := by rw [← Real.rpow_add hs0]; congr 1; ring
      _ ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
      _ = s := Real.rpow_one s
  have h2 : (s + ℓ) / ℓ + 1 ≤ (1 / ℓ + 2) * s := by
    rw [add_div, div_self hℓ.ne']
    have : s / ℓ = 1 / ℓ * s := by ring
    nlinarith
  have h3 : B ^ r * (s ^ (1 - 3 * r / 2) / (ℓ * (3 * r / 2 - 1))) =
      1 / (ℓ * (3 * r / 2 - 1)) * (B ^ r * s ^ (1 - 3 * r / 2)) := by ring
  have hs_le : s ≤ (1 + 2 * (2 / η + 8 / η ^ 2)) * ((1 + a) * (1 + |T|)) := by
    have hm : max T 0 ≤ |T| := max_le (le_abs_self T) (abs_nonneg T)
    have hT0 : 0 ≤ |T| := abs_nonneg T
    have hη1 : 0 ≤ 2 / η := by positivity
    have hη2 : 0 ≤ 8 / η ^ 2 := by positivity
    have : B ≤ 2 * (2 / η + 8 / η ^ 2) * ((1 + a) * (1 + |T|)) := by
      rw [hB]
      have e1 : 2 * max T 0 / η = 2 / η * max T 0 := by ring
      rw [e1]
      nlinarith [mul_nonneg hη1 hT0, mul_nonneg ha.le hT0, mul_nonneg (mul_nonneg hη1 ha.le) hT0,
        mul_nonneg hη1 (sub_nonneg.2 hm), mul_nonneg (mul_nonneg hη1 ha.le) (sub_nonneg.2 hm),
        mul_nonneg hη2 ha.le, mul_nonneg hη2 hT0, mul_nonneg (mul_nonneg hη2 ha.le) hT0]
    have h1aT : 1 ≤ (1 + a) * (1 + |T|) := by nlinarith
    rw [hs]; nlinarith
  rw [h3]
  have hK0 : 0 ≤ 1 / ℓ + 2 + 1 / (ℓ * (3 * r / 2 - 1)) := by positivity
  calc (s + ℓ) / ℓ + 1 + 1 / (ℓ * (3 * r / 2 - 1)) * (B ^ r * s ^ (1 - 3 * r / 2))
      ≤ (1 / ℓ + 2) * s + 1 / (ℓ * (3 * r / 2 - 1)) * s :=
        add_le_add h2 (mul_le_mul_of_nonneg_left h1 (by positivity))
    _ = (1 / ℓ + 2 + 1 / (ℓ * (3 * r / 2 - 1))) * s := by ring
    _ ≤ (1 / ℓ + 2 + 1 / (ℓ * (3 * r / 2 - 1))) * ((1 + 2 * (2 / η + 8 / η ^ 2)) * ((1 + a) * (1 + |T|))) :=
        mul_le_mul_of_nonneg_left hs_le hK0
    _ = killedSumConst ℓ η r * (1 + a) * (1 + |T|) := by rw [killedSumConst]; ring

end CriticalCase.MK.Occupation
