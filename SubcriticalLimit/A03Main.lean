import SubcriticalLimit.SkelT1
import SubcriticalLimit.A01Main
import SubcriticalLimit.A02Main

/-!
# The tail of `Jd` (the percolation estimate in the proof of Proposition 3.2)

* `card_vert`: a configuration has at most `(25·2^i)^d` vertices at level `λ(n) + i`.
* `holes_tail`: the tail of the holes of one configuration at one level (`finite_range_cluster_tail` for the labels truncated outside the box).
* `main_of`: `StA03` from `StA01` and `StA02`.
* `main`: `StA03 d` for `d ≥ 3`; `stA01`, `stA02`: the statements `StA01 d`, `StA02 d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (latPt latPt_apply cbox obox)
open HigherDimLFPP.Perc (Zd LAdj WithinInf IsClosedCluster)
open SubcriticalLimit.Skel
open scoped NNReal ENNReal

namespace SubcriticalLimit.A03

variable {d : ℕ}

/-! ### Counting vertices -/

/-- `e^{-n} ≤ 2·2^i 2^{-(λ(n)+i)}` -/
theorem exp_le_msh (n i : ℕ) : Real.exp (-n) ≤ 2 * 2 ^ i * msh (lam n + i) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have e : 2 * 2 ^ i * msh (lam n + i) = 2 * msh (lam n) := by
    rw [msh, msh, pow_add, mul_assoc, mul_left_comm (2 ^ i : ℝ), ← mul_pow]
    norm_num
  have h1 : (2 : ℝ) * msh (lam n) = 2 ^ (1 - (lam n : ℝ)) := by
    rw [msh_eq_rpow, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
  rw [e, h1, Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
  have h3 : ((lam n : ℝ) - 1) * Real.log 2 < n := by
    rw [← lt_div_iff₀ h2]; linarith [lam_lt n]
  linarith

/-- a set of vertices which contains the box of the configuration `(n, z)` at level `l` -/
def vert (n : ℕ) (z : Space d) (l : ℕ) : Finset (Zd d) :=
  Fintype.piFinset fun k => Finset.Icc ⌈(z k - (5 * Real.exp (-n) + 2 * msh l)) / msh l⌉ ⌊(z k + (5 * Real.exp (-n) + 2 * msh l)) / msh l⌋

theorem mem_vert {n : ℕ} {z : Space d} {l : ℕ} {v : Zd d} (h : latPt (msh l) v ∈ cfgBox n z l) : v ∈ vert n z l := by
  refine Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩
  all_goals
    have h1 := h k
    rw [latPt_apply, abs_le] at h1
  · rw [div_le_iff₀ (msh_pos l)]; linarith [h1.1]
  · rw [le_div_iff₀ (msh_pos l)]; linarith [h1.2]

theorem card_vert (n : ℕ) (z : Space d) (i : ℕ) : ((vert n z (lam n + i)).card : ℝ) ≤ (25 * 2 ^ i) ^ d := by
  have hs := msh_pos (lam n + i)
  have hi : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
  have key : ∀ k, ((Finset.Icc ⌈(z k - (5 * Real.exp (-n) + 2 * msh (lam n + i))) / msh (lam n + i)⌉
      ⌊(z k + (5 * Real.exp (-n) + 2 * msh (lam n + i))) / msh (lam n + i)⌋).card : ℝ) ≤ 25 * 2 ^ i := fun k => by
    rw [Int.card_Icc]
    set a := (z k - (5 * Real.exp (-n) + 2 * msh (lam n + i))) / msh (lam n + i) with ha
    set b := (z k + (5 * Real.exp (-n) + 2 * msh (lam n + i))) / msh (lam n + i) with hb
    have hab : b - a ≤ 20 * 2 ^ i + 4 := by
      rw [ha, hb, ← sub_div, div_le_iff₀ hs]
      linarith [exp_le_msh n i]
    have h1 : ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) ≤ 25 * 2 ^ i := by
      push_cast
      linarith [Int.floor_le b, Int.le_ceil a]
    have h2 : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) : ℝ) ≤ 25 * 2 ^ i := by
      rw [Int.toNat_eq_max, Int.cast_max]
      exact max_le h1 (by rw [Int.cast_zero]; positivity)
    exact_mod_cast h2
  rw [vert, Fintype.card_piFinset, Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (fun k _ => Nat.cast_nonneg _) fun k _ => key k).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Numbers -/

/-- `t^d e^{-2at} ≤ C e^{-at}` -/
theorem pow_mul_exp_le (d : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : t ^ d * Real.exp (-(2 * a * t)) ≤ d.factorial / a ^ d * Real.exp (-(a * t)) := by
  have h1 := Real.pow_div_factorial_le_exp (a * t) (by positivity) d
  have h2 : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  rw [div_le_iff₀ h2, mul_pow] at h1
  have h3 : t ^ d ≤ d.factorial / a ^ d * Real.exp (a * t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  calc t ^ d * Real.exp (-(2 * a * t)) ≤ d.factorial / a ^ d * Real.exp (a * t) * Real.exp (-(2 * a * t)) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- `∑_{i ≥ j} e^{-a 2^i} ≤ e^{-a 2^j} / (1 - e^{-a})` -/
theorem tsum_exp_le {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (j : ℕ) :
    ∑' k : ℕ, ENNReal.ofReal (B * Real.exp (-(a * 2 ^ (j + k)))) ≤ ENNReal.ofReal (B * (1 - Real.exp (-a))⁻¹ * Real.exp (-(a * 2 ^ j))) := by
  have hr0 := (Real.exp_pos (-a)).le
  have hr1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1 : ∀ k : ℕ, B * Real.exp (-(a * 2 ^ (j + k))) ≤ B * Real.exp (-(a * 2 ^ j)) * Real.exp (-a) ^ k := fun k => by
    rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB
    have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    have h3 : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h4 : (2 : ℝ) ^ j + k ≤ 2 ^ (j + k) := by
      rw [pow_add]; nlinarith [k.cast_nonneg (α := ℝ)]
    nlinarith
  have hs := (summable_geometric_of_lt_one hr0 hr1).mul_left (B * Real.exp (-(a * 2 ^ j)))
  refine (ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (h1 k)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-! ### One level -/

/-- labels made empty outside a set of vertices keep their finite range -/
theorem finiteRange_trunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Zd d → Set Ω} {R₀ : ℝ} (h : FiniteRangeLabels P B R₀) (V : Set (Zd d)) :
    FiniteRangeLabels P (fun v => {ω | v ∈ V ∧ ω ∈ B v}) R₀ := by
  have hle : ∀ A : Set (Zd d), labelSigma (fun v => {ω | v ∈ V ∧ ω ∈ B v}) A ≤ labelSigma B A := fun A => by
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (MeasurableSet.const (v ∈ V)).inter (MeasurableSpace.measurableSet_generateFrom ⟨v, hv, rfl⟩)
  exact fun A C hAC => indep_of_indep_of_le_left (indep_of_indep_of_le_right (h A C hAC) (hle C)) (hle A)

/-- **The holes of one configuration at one level.** `B` are measurable versions of the bad⁺ events of the level. -/
theorem holes_tail (hd : 3 ≤ d) (R₀ : ℝ) (hR₀ : 0 ≤ R₀) : ∃ p₁ c C : ℝ, 0 < p₁ ∧ p₁ < 1 ∧ 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (G B : Zd d → Set Ω), (∀ v, MeasurableSet (B v)) → FiniteRangeLabels P B R₀ →
      (∀ v, (G v)ᶜ =ᵐ[P] B v) → (∀ v, P (G v)ᶜ ≤ ENNReal.ofReal p₁) → ∀ (U : Set (Zd d)) (V : Finset (Zd d)), U ⊆ V → ∀ L : ℝ, 0 ≤ L →
        P {ω | ¬ SmallHoles {v | v ∈ U → ω ∈ G v} L} ≤ ENNReal.ofReal (C * V.card * Real.exp (-c * L)) := by
  obtain ⟨p₁, c, C, hp, hp1, hc, hC, H⟩ := finite_range_cluster_tail hd R₀ hR₀
  refine ⟨p₁, c, C, hp, hp1, hc, hC, fun {Ω} _ {P} _ G B hB hfr hBe hGp U V hV L hL => ?_⟩
  have hP : ∀ v, (P {ω | v ∈ U ∧ ω ∈ B v}).toReal ≤ p₁ := fun v =>
    ENNReal.toReal_le_of_le_ofReal hp.le ((measure_mono fun ω h => h.2).trans ((measure_congr (hBe v)).symm.le.trans (hGp v)))
  have h1 := H Ω P (fun v => {ω | v ∈ U ∧ ω ∈ B v}) (fun v => (MeasurableSet.const _).inter (hB v)) (finiteRange_trunc hfr U) hP V L hL
  refine le_trans (measure_mono_ae ?_) (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity) |>.2 h1)
  filter_upwards [ae_all_iff.2 fun v => (hBe v).mem_iff] with ω h h2
  have e : {v | v ∈ U → ω ∈ G v} = {v | ω ∉ {ω | v ∈ U ∧ ω ∈ B v}} := by
    ext v
    simp only [mem_ofPred_eq, not_and, ← h v, mem_compl_iff, not_not]
  change ¬ SmallHoles _ _ at h2
  rw [e, SmallHoles] at h2
  push Not at h2
  obtain ⟨W, hW, x, hx, y, hy, i, hi⟩ := h2
  exact mem_largeBadComponent_iff.2 ⟨W, hW, ⟨x, hV (not_not.1 (hW.2.1 hx)).1, hx⟩, x, hx, y, hy, i, hi.le⟩

/-! ### The statement -/

variable [NeZero d]

/-- **`StA03` from `StA01` and `StA02`.** -/
theorem main_of (hd : 3 ≤ d) (h1 : StA01 d) (h2 : StA02 d) : ∀ K : NoiseKernel d, ∃ p₀ c C : ℝ, 0 < p₀ ∧ p₀ < 1 ∧ 0 < c ∧ 0 < C ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (Λ : Set ℝ) (D : ℝ → Distribution d → LSCMetric (Space d)), IsFam Λ D → ∀ A : ℝ, pE S D Λ A ≤ ENNReal.ofReal p₀ →
    ∀ (n : ℕ) (z : Space d) (j : ℕ), P {ω | ¬ Jok S D Λ A n z j ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * 2 ^ j))) := by
  intro K
  obtain ⟨R₀, hR₀, hloc⟩ := h2 K
  obtain ⟨p₁, c, C, hp, hp1, hc, hC, H⟩ := holes_tail hd R₀ hR₀
  have h5 : (1 : ℝ) ≤ 1 + 5 ^ d := le_add_of_nonneg_right (by positivity)
  have h50 : (0 : ℝ) < 1 + 5 ^ d := by positivity
  set a : ℝ := c / 2000 with ha'
  have ha : 0 < a := by positivity
  set B : ℝ := C * 25 ^ d * (d.factorial / a ^ d) with hB'
  have hB : 0 < B := by positivity
  have hr1 : 0 < 1 - Real.exp (-a) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  refine ⟨p₁ / (1 + 5 ^ d), a, B * (1 - Real.exp (-a))⁻¹ + Real.exp (1024 * a), by positivity, (div_le_self hp.le h5).trans_lt hp1, ha, by positivity,
    fun {Ω} _ {P} S Λ D hD A hpE n z j => ?_⟩
  have := S.isProbabilityMeasure
  rcases lt_or_ge j 10 with hj | hj
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    have h3 : (2 : ℝ) ^ j ≤ 1024 := (pow_le_pow_right₀ one_le_two hj.le).trans (by norm_num)
    have h4 : 1 ≤ Real.exp (1024 * a) * Real.exp (-(a * 2 ^ j)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    rw [add_mul]
    exact h4.trans (le_add_of_nonneg_left (by positivity))
  have hbad : ∀ l v, P (Gp S D Λ A l v)ᶜ ≤ ENNReal.ofReal p₁ := fun l v => by
    refine ((h1 K S Λ D hD A l v).2.trans (mul_le_mul_right hpE _)).trans (le_of_eq ?_)
    rw [show (1 + 5 ^ d : ℝ≥0∞) = ENNReal.ofReal (1 + 5 ^ d) by
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul h50.le, mul_div_cancel₀ _ h50.ne']
  -- one level
  have hlev : ∀ i : ℕ, P {ω | ¬ SmallHoles (Tp S D Λ A n z (lam n + i) ω) (2 ^ i / 1000)} ≤ ENNReal.ofReal (B * Real.exp (-(a * 2 ^ i))) := fun i => by
    obtain ⟨L, hL, -, hfr, hLe⟩ := hloc S Λ D hD A (lam n + i)
    refine (H (Gp S D Λ A (lam n + i)) L hL hfr hLe (hbad _) {v | latPt (msh (lam n + i)) v ∈ cfgBox n z (lam n + i)} (vert n z (lam n + i))
      (fun v hv => mem_vert hv) (2 ^ i / 1000) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 := pow_mul_exp_le d ha (t := 2 ^ i) (by positivity)
    have e : -c * (2 ^ i / 1000) = -(2 * a * 2 ^ i) := by rw [ha']; ring
    rw [e]
    calc C * ((vert n z (lam n + i)).card : ℝ) * Real.exp (-(2 * a * 2 ^ i)) ≤ C * (25 * 2 ^ i) ^ d * Real.exp (-(2 * a * 2 ^ i)) := by
          gcongr; exact card_vert n z i
      _ = C * 25 ^ d * ((2 ^ i) ^ d * Real.exp (-(2 * a * 2 ^ i))) := by rw [mul_pow]; ring
      _ ≤ C * 25 ^ d * (d.factorial / a ^ d * Real.exp (-(a * 2 ^ i))) := by gcongr
      _ = _ := by rw [hB']; ring
  -- all levels
  have hsub : {ω | ¬ Jok S D Λ A n z j ω} ⊆ ⋃ k : ℕ, {ω | ¬ SmallHoles (Tp S D Λ A n z (lam n + (j + k)) ω) (2 ^ (j + k) / 1000)} := fun ω hω => by
    by_contra hc
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hc
    refine hω ⟨hj, fun i hi => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact hc k
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun k => hlev (j + k)).trans ((tsum_exp_le ha hB.le j).trans ?_)))
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le)

theorem stA01 (hd : 3 ≤ d) : StA01 d := A01.main hd

theorem stA02 (hd : 3 ≤ d) : StA02 d := fun K => by
  obtain ⟨R₀, hR₀, H⟩ := A02.locality hd K
  refine ⟨R₀, hR₀, fun {Ω} _ {P} S Λ D hD A l => ?_⟩
  obtain ⟨B, hBe, hB, hfr, -⟩ := H S Λ D hD A
  refine ⟨B l, fun v => A02.fineSig_le S _ _ (hB l v), fun v => hB l v, ?_, fun v => ?_⟩
  · simpa only [mem_univ, true_and, ofPred_mem_eq] using hfr l univ
  · filter_upwards [hBe] with ω h
    exact propext (h l v).symm

/-- **`StA03` with `p₀ < 1`.** -/
theorem main_lt_one (hd : 3 ≤ d) : ∀ K : NoiseKernel d, ∃ p₀ c C : ℝ, 0 < p₀ ∧ p₀ < 1 ∧ 0 < c ∧ 0 < C ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (Λ : Set ℝ) (D : ℝ → Distribution d → LSCMetric (Space d)), IsFam Λ D → ∀ A : ℝ, pE S D Λ A ≤ ENNReal.ofReal p₀ →
    ∀ (n : ℕ) (z : Space d) (j : ℕ), P {ω | ¬ Jok S D Λ A n z j ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * 2 ^ j))) := main_of hd (stA01 hd) (stA02 hd)

/-- **`StA03`, tail of `Jd`.** -/
theorem main (hd : 3 ≤ d) : Skel.StA03 d := fun K => by
  obtain ⟨p₀, c, C, hp, -, hc, hC, H⟩ := main_lt_one hd K
  exact ⟨p₀, c, C, hp, hc, hC, H⟩

end SubcriticalLimit.A03
