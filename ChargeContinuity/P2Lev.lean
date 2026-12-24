import ChargeContinuity.P2Det
import ChargeContinuity.SkelPJoinB
import ChargeContinuity.P2Loc

/-!
# `StP2`: the good levels at all points at once, from `StB9` and `StB10`

`levels`: the ratio of the scales is `A = 2^J`, the centres are `z_i(x) = Sep.site sm A (2n) i x`. Off probability `C e^{-n}`, about every point `x` of the ball, if the units of `t` and `s` are comparable at the levels `i ∈ [n,2n]`:
at `≥ 3n/4` of these levels a `D_t`-arm and a `D_s`-arm are joined, and at one level of `[n/2,3n/4]` two `D_s`-arms are joined. `J`, `sm` do not depend on the coefficient `η`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open ChargeContinuity.Skel
open HigherDimLQGMetric (ann)
open scoped ENNReal

namespace ChargeContinuity.P2
variable {d : ℕ}

theorem lvJoin_mono {D E : ExtMetric (Space d)} {z : Space d} {r η η' B B' : ℝ} (h : LvJoin D E z r η B) (hη : η ≤ η') (hB : B ≤ B') : LvJoin D E z r η' B' := fun P u v Q u' v' h1 h2 => by
  obtain ⟨q, hq, q', hq', h3⟩ := h P u v Q u' v' h1 h2
  exact ⟨q, hq, q', hq', h3.trans (by gcongr)⟩

/-- the lattice points among which the centres of level `j` are -/
def lpt (sm A : ℝ) (m : Fin d → ℤ) (j : ℤ) : Space d := WithLp.toLp 2 fun i => sm * A ^ (-j) * (m i : ℝ)

theorem site_eq_lpt (sm A : ℝ) (n₂ j : ℤ) (x : Space d) : ∃ m : Fin d → ℤ, Sep.site sm A n₂ j x = lpt sm A m j := ⟨_, rfl⟩

theorem loc_union {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : @Measure Ω m₀} {E E' : Set Ω} (h : @Sep.Loc Ω m₀ P m E) (h' : @Sep.Loc Ω m₀ P m E') : @Sep.Loc Ω m₀ P m (E ∪ E') := by
  obtain ⟨F, hF, hE⟩ := h
  obtain ⟨F', hF', hE'⟩ := h'
  exact ⟨F ∪ F', hF.union hF', hE.union hE'⟩

/-- counting: at most `1/8` of the levels fail in each long window -/
theorem count {n : ℕ} (hn : 2 ≤ n) {Bad : ℤ → Prop} (h : ∀ m₁ m₂ : ℤ, 1 ≤ m₁ → m₂ ≤ 2 * n → 1 / 8 * (n : ℝ) ≤ (Finset.Icc m₁ m₂).card → (Nat.card {j : ℤ // j ∈ Finset.Icc m₁ m₂ ∧ Bad j} : ℝ) ≤ 1 / 8 * (Finset.Icc m₁ m₂).card) :
    (∃ s ⊆ Finset.Icc n (2 * n), 3 / 4 * (n : ℝ) ≤ s.card ∧ ∀ i ∈ s, ¬ Bad (i : ℤ)) ∧ ∃ i ∈ Finset.Icc (n / 2) (3 * n / 4), ¬ Bad (i : ℤ) := by
  classical
  have hc : ∀ a b : ℕ, 1 ≤ a → b ≤ 2 * n → 1 / 8 * (n : ℝ) ≤ (Finset.Icc a b).card → (((Finset.Icc a b).filter fun i : ℕ => Bad (i : ℤ)).card : ℝ) ≤ 1 / 8 * (Finset.Icc a b).card := fun a b ha hb hab => by
    have e : (Finset.Icc (a : ℤ) b).card = (Finset.Icc a b).card := by rw [Int.card_Icc, Nat.card_Icc]; omega
    have h1 := h a b (by exact_mod_cast ha) (by exact_mod_cast hb) (by rwa [e])
    rw [e, Nat.subtype_card ((Finset.Icc (a : ℤ) b).filter Bad) (fun x => Finset.mem_filter)] at h1
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun i : ℕ => (i : ℤ)) (fun i hi => ?_) fun i _ j _ hij => Int.ofNat_inj.1 hij)) h1
    have h2 := Finset.mem_filter.1 hi
    have h3 := Finset.mem_Icc.1 h2.1
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Int.ofNat_le.2 h3.1, Int.ofNat_le.2 h3.2⟩, h2.2⟩
  constructor
  · have e : ((Finset.Icc n (2 * n)).card : ℝ) = n + 1 := by rw [Nat.card_Icc, show 2 * n + 1 - n = n + 1 by omega]; push_cast; ring
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 := hc n (2 * n) (by omega) le_rfl (by rw [e]; linarith)
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.Icc n (2 * n)) (fun i : ℕ => Bad (i : ℤ))
    have h3 : (((Finset.Icc n (2 * n)).filter fun i : ℕ => Bad (i : ℤ)).card : ℝ) + ((Finset.Icc n (2 * n)).filter fun i : ℕ => ¬ Bad (i : ℤ)).card = n + 1 := by rw [← e]; exact_mod_cast h2
    exact ⟨(Finset.Icc n (2 * n)).filter fun i : ℕ => ¬ Bad (i : ℤ), Finset.filter_subset _ _, by rw [e] at h1; linarith, fun i hi => (Finset.mem_filter.1 hi).2⟩
  · by_contra hcon
    push Not at hcon
    have e : (Finset.Icc (n / 2) (3 * n / 4)).card = 3 * n / 4 + 1 - n / 2 := Nat.card_Icc _ _
    have e1 : n ≤ 8 * (3 * n / 4 + 1 - n / 2) := by omega
    have e2 : (n : ℝ) ≤ 8 * (Finset.Icc (n / 2) (3 * n / 4)).card := by rw [e]; exact_mod_cast e1
    have h1 := hc (n / 2) (3 * n / 4) (by omega) (by omega) (by linarith)
    rw [Finset.filter_true_of_mem hcon] at h1
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

/-- **The good levels at all points at once.** -/
theorem levels [NeZero d] {K : NoiseKernel d} (hB9 : StB9 d K) (hB10 : StB10 d K) (hd : 2 ≤ d) : ∃ pm : ℝ, 0 < pm ∧ ∃ (J : ℕ) (sm : ℝ), 1 ≤ J ∧ 0 < sm ∧ d * sm ≤ 1 / 1000 ∧
    ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsWork K χ D a b β θ R pm pm → ∃ cI : ℝ, 0 < cI ∧ ∀ η : ℝ, 0 < η → ∃ B : ℝ, η ≤ B ∧ ∀ ρ : ℝ, 0 ≤ ρ → ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (g : Ω → Distr d), IsWorkField S g → ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |t - s| ≤ cI → ∀ n : ℕ, n₀ ≤ n → 2 ≤ n →
        Off P (C * Real.exp (-n)) fun ω => ∀ x : Space d, ‖x‖ ≤ ρ →
          ((∀ i ∈ Finset.Icc n (2 * n), unitS (pinA d) χ s (g ω) (Sep.site sm (2 ^ J) (2 * n) i x) ((2 ^ J : ℝ)⁻¹ ^ i) ≤ Real.exp 1 * unitS (pinA d) χ t (g ω) (Sep.site sm (2 ^ J) (2 * n) i x) ((2 ^ J : ℝ)⁻¹ ^ i)) →
            ∃ l ⊆ Finset.Icc n (2 * n), 3 / 4 * (n : ℝ) ≤ l.card ∧ ∀ i ∈ l, LvJoin (D t (g ω)).toExtMetric (D s (g ω)).toExtMetric (Sep.site sm (2 ^ J) (2 * n) i x) ((2 ^ J : ℝ)⁻¹ ^ i) η B) ∧
          ∃ i ∈ Finset.Icc (n / 2) (3 * n / 4), LvJoin (D s (g ω)).toExtMetric (D s (g ω)).toExtMetric (Sep.site sm (2 ^ J) (2 * n) i x) ((2 ^ J : ℝ)⁻¹ ^ i) η B := by
  obtain ⟨pm, hpm, h9⟩ := PJoin.bad_events hB9 hd
  obtain ⟨s₀, A₀, hs₀, hA₀, h10⟩ := hB10 hd (1 / 200) 12 (by norm_num) (by norm_num)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨J₀, hJ₀⟩ := pow_unbounded_of_one_lt A₀ (one_lt_two : (1 : ℝ) < 2)
  set J := J₀ + 1 with hJ
  have hA : A₀ ≤ (2 : ℝ) ^ J := hJ₀.le.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ _))
  set A : ℝ := 2 ^ J with hAdef
  have hA0 : 0 < A := by positivity
  set sm : ℝ := min s₀ (1 / (1000 * d)) with hsm
  have hsm0 : 0 < sm := lt_min hs₀ (by positivity)
  refine ⟨pm, hpm, J, sm, by omega, hsm0, ?_, fun χ D a b β θ R hW => ?_⟩
  · calc (d : ℝ) * sm ≤ d * (1 / (1000 * d)) := by gcongr; exact min_le_right _ _
      _ = 1 / 1000 := by field_simp
  have hθ := (hW.data a (left_mem_Icc.2 hW.le)).theta_pos
  have hR := (hW.data a (left_mem_Icc.2 hW.le)).one_le_R
  obtain ⟨cI, hcI, h9⟩ := h9 χ D a b β θ R hW.fam hW.pos hW.le hW.beta_nonneg hW.beta_lt hθ (hW.data a (left_mem_Icc.2 hW.le)).theta_le hW.data
  refine ⟨cI, hcI, fun η hη => ?_⟩
  obtain ⟨p, hp, h10⟩ := h10 sm A hsm0 (min_le_left _ _) hA (1 / 8) 1 (by norm_num) zero_le_one
  obtain ⟨B, b₀, hB, hb₀, h9⟩ := h9 (η / R) (p / 2) (by positivity) (by positivity)
  have hRη : R * (η / R) = η := by field_simp
  refine ⟨R * Real.exp 1 * (η / R + B / b₀), ?_, fun ρ hρ => ?_⟩
  · have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    calc η = R * 1 * (η / R + 0) := by rw [mul_one, add_zero, hRη]
      _ ≤ _ := by gcongr; positivity
  obtain ⟨C, n₀, hC, -, h10⟩ := h10 ρ hρ
  refine ⟨C, n₀, hC, fun {Ω _ P} S g hg t ht s hs hts n hn hn2 => ?_⟩
  have := S.isProbabilityMeasure
  have hfld := fun r => PJoin.isFld_of_work hd S hg r
  have hr : ∀ j : ℤ, 0 < A ^ (-j) := fun j => zpow_pos hA0 _
  have h1 := fun (z : Space d) (j : ℤ) => h9 t ht s hs P g z (A ^ (-j)) (hr j) (hfld _)
  have h2 := fun (z : Space d) (j : ℤ) => h9 s hs s hs P g z (A ^ (-j)) (hr j) (hfld _)
  choose E₁ hE₁ hE₁' h1 using h1
  choose E₂ hE₂ hE₂' h2 using h2
  have h3 := h10 P g (hfld 1) n (fun z j => E₁ z j ∪ E₂ z j) hn fun j _ z => ⟨loc_union (hE₁ z j) (hE₂ z j), (measure_union_le _ _).trans ((add_le_add (hE₁' z j) (hE₂' z j)).trans_eq (by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]))⟩
  have h4 : ∀ᵐ ω ∂P, ∀ (m : Fin d → ℤ) (j : ℤ), (ω ∉ E₁ (lpt sm A m j) j → BandGood (fun t => (D t (g ω)).toExtMetric) (fun t => unitS (pinA d) χ t (g ω) (lpt sm A m j) (A ^ (-j))) {t} {s} cI (η / R) B b₀ R .round (lpt sm A m j) (A ^ (-j)) (11 / 2) 6 7 8) ∧
      (ω ∉ E₂ (lpt sm A m j) j → BandGood (fun t => (D t (g ω)).toExtMetric) (fun t => unitS (pinA d) χ t (g ω) (lpt sm A m j) (A ^ (-j))) {s} {s} cI (η / R) B b₀ R .round (lpt sm A m j) (A ^ (-j)) (11 / 2) 6 7 8) :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun j => (h1 _ j).and (h2 _ j)
  refine ((h3.le (by rw [neg_one_mul])).of_ae (h4.mono fun ω h4 h5 x hx => ?_))
  have hz : ∀ i : ℕ, A ^ (-(i : ℤ)) = A⁻¹ ^ i := fun i => by rw [zpow_neg, zpow_natCast, inv_pow]
  have h6 : ∀ i : ℕ, ω ∉ E₁ (Sep.site sm A (2 * n) i x) i ∪ E₂ (Sep.site sm A (2 * n) i x) i →
      (unitS (pinA d) χ s (g ω) (Sep.site sm A (2 * n) i x) (A⁻¹ ^ i) ≤ Real.exp 1 * unitS (pinA d) χ t (g ω) (Sep.site sm A (2 * n) i x) (A⁻¹ ^ i) → LvJoin (D t (g ω)).toExtMetric (D s (g ω)).toExtMetric (Sep.site sm A (2 * n) i x) (A⁻¹ ^ i) η (R * Real.exp 1 * (η / R + B / b₀))) ∧
      LvJoin (D s (g ω)).toExtMetric (D s (g ω)).toExtMetric (Sep.site sm A (2 * n) i x) (A⁻¹ ^ i) η (R * Real.exp 1 * (η / R + B / b₀)) := fun i hi => by
    obtain ⟨m, hm⟩ := site_eq_lpt sm A (2 * n) i x
    have h7 := h4 m i
    rw [← hm, hz] at h7
    have hri : 0 < A⁻¹ ^ i := by positivity
    have hu := fun t => unitS_pos (pinA d) χ t (g ω) (Sep.site sm A (2 * n) i x) hri
    refine ⟨fun hun P u v Q u' v' hP hQ => ?_, fun P u v Q u' v' hP hQ => ?_⟩
    · have h8 := PJoin.mixed_of_bandGood (h7.1 fun h => hi (Or.inl h)) hts (hu t) (hu s) hun (by positivity) hB.le hb₀ (by linarith) hP hQ
      rwa [hRη] at h8
    · have h8 := PJoin.mixed_of_bandGood (h7.2 fun h => hi (Or.inr h)) (by rw [sub_self, abs_zero]; exact hcI.le) (hu s) (hu s) (le_mul_of_one_le_left (hu s).le (Real.one_le_exp zero_le_one)) (by positivity) hB.le hb₀ (by linarith) hP hQ
      rwa [hRη] at h8
  obtain ⟨⟨l, hl, hlc, hlg⟩, i, hi, hig⟩ := count hn2 (h5 x hx)
  exact ⟨fun hun => ⟨l, hl, hlc, fun i hi => (h6 i (hlg i hi)).1 (hun i (hl hi))⟩, i, hi, (h6 i hig).2⟩

end ChargeContinuity.P2
