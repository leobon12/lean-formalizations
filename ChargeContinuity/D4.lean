import ChargeContinuity.D4Num
import ChargeContinuity.SkelDSeam4
import ChargeContinuity.SkelPJoinB
import ChargeContinuity.B9
import ChargeContinuity.B10

/-!
# Occupation and regularity (Lemma 4.3)

`main : StD1 d → StD4 d`. `StD1` is used for (b) only, through its clause `exit`.

* `half_good`: `StB10`(i) for all windows `[i₁+1, i₂]` with `N ≤ i₂ ≤ 16(i₂-i₁)` at once, finest level `i₂`.
* `span_event`: (a) with the rate `c = min(1, 1/(4 log A (1 + A₁)))`, `A₁ = R(1 + B/b₀)` from `StB9`; `c` comes before `ν`, `φ`, `ρ`.
* `main`: (b) by `DSeam.reg_of_span`; `c₁ = min(c, c/(2b))`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open AllChargeCovariance (IsWholeSpaceField)
open HigherDimLQGMetric (ann)
open ChargeContinuity.Skel ChargeContinuity.Skel.DSeam
open ChargeContinuity.A1 (InT)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.D4

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- the working fields are whole-space fields -/
theorem field_nf (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ν : Nm d) : IsWholeSpaceField (nf S ν) P := by
  have h : IsWholeSpaceField S.h P := (A2.isSpherePinnedField_h hd S).field
  cases ν with
  | sph => exact h
  | pin η => exact (Pin.isPinnedField_repin η (Pin.field_iff.2 ((Pin.field_iff.1 h).affineComp one_pos 0))).field

/-- **`StB10`(i) for all windows at once.** The failure probability `p` depends on `w`, `A` only. -/
theorem half_good (K : NoiseKernel d) (hd : 2 ≤ d) : ∃ s₀ A₀ : ℝ, 0 < s₀ ∧ 1 < A₀ ∧ ∀ w A : ℝ, 0 < w → w ≤ s₀ → A₀ ≤ A → ∃ p : ℝ, 0 < p ∧ ∀ ρ : ℝ, 0 ≤ ρ → ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsWholeSpaceField h P → ∀ E : Space d → ℤ → Set Ω,
      (∀ j z, Sep.Loc P (restrictionSigma h (ann z (1 / 200 * A ^ (-j)) (12 * A ^ (-j)))) (E z j) ∧ P (E z j) ≤ ENNReal.ofReal p) → ∀ N : ℝ,
        Off P (C * Real.exp (-N)) fun ω => ∀ i₁ i₂ : ℕ, i₁ < i₂ → N ≤ i₂ → (i₂ : ℝ) ≤ 16 * ((i₂ : ℝ) - i₁) → ∀ x : Space d, ‖x‖ ≤ ρ →
          (Nat.card {j : ℤ // j ∈ Finset.Icc ((i₁ : ℤ) + 1) i₂ ∧ ω ∈ E (Sep.site w A i₂ j x) j} : ℝ) ≤ 1 / 2 * ((i₂ : ℝ) - i₁) := by
  obtain ⟨s₀, A₀, hs₀, hA₀, h⟩ := B10.main K hd (1 / 200) 12 (by norm_num) (by norm_num)
  refine ⟨s₀, A₀, hs₀, hA₀, fun w A hw hws hA => ?_⟩
  have hA1 : 1 < A := hA₀.trans_le hA
  have hA0 : 0 < A := by linarith
  have hl : 0 < Real.log A := Real.log_pos hA1
  obtain ⟨p, hp, h⟩ := h w A hw hws hA (1 / 2) (16 * (d * Real.log A + 2)) (by norm_num) (by positivity)
  refine ⟨p, hp, fun ρ hρ => ?_⟩
  obtain ⟨C, -, hC, h, -⟩ := h ρ hρ
  have hsum : Summable fun i : ℕ => Real.exp (-(i / 2 : ℝ)) := by
    have := Real.summable_exp_nat_mul_iff.2 (show (-(1 / 2) : ℝ) < 0 by norm_num)
    exact this.congr fun i => by congr 1; ring
  set S : ℝ := ∑' i : ℕ × ℕ, Real.exp (-(i.1 / 2 : ℝ)) * Real.exp (-(i.2 / 2 : ℝ)) with hS
  have hsum2 : Summable fun i : ℕ × ℕ => Real.exp (-(i.1 / 2 : ℝ)) * Real.exp (-(i.2 / 2 : ℝ)) := hsum.mul_of_nonneg hsum (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le
  have hS0 : 0 < S := hsum2.tsum_pos (fun _ => by positivity) (0, 0) (by positivity)
  refine ⟨C * 2 ^ d * S, by positivity, fun {Ω} _ P _ g hg E hE N => ?_⟩
  have key := Off.all (P := P) (p := fun i : ℕ × ℕ => C * 2 ^ d * Real.exp (-N) * (Real.exp (-(i.1 / 2 : ℝ)) * Real.exp (-(i.2 / 2 : ℝ))))
    (A := fun i ω => i.1 < i.2 → N ≤ i.2 → (i.2 : ℝ) ≤ 16 * ((i.2 : ℝ) - i.1) → ∀ x : Space d, ‖x‖ ≤ ρ →
          (Nat.card {j : ℤ // j ∈ Finset.Icc ((i.1 : ℤ) + 1) i.2 ∧ ω ∈ E (Sep.site w A i.2 j x) j} : ℝ) ≤ 1 / 2 * ((i.2 : ℝ) - i.1)) ?_ (fun i => by positivity) (hsum2.mul_left _)
  · refine (key.le (le_of_eq ?_)).mono fun ω hω i₁ i₂ => hω (i₁, i₂)
    rw [tsum_mul_left]; ring
  rintro ⟨i₁, i₂⟩
  by_cases hi : i₁ < i₂ ∧ N ≤ i₂ ∧ (i₂ : ℝ) ≤ 16 * ((i₂ : ℝ) - i₁)
  swap
  · refine (off_zero.2 (ae_of_all _ fun ω a1 a2 a3 => absurd ⟨a1, a2, a3⟩ hi)).le (by positivity)
  obtain ⟨a1, a2, a3⟩ := hi
  have hcard : ((Finset.Icc ((i₁ : ℤ) + 1) i₂).card : ℝ) = (i₂ : ℝ) - i₁ := by
    rw [Int.card_Icc, show ((i₂ : ℤ) + 1 - (i₁ + 1)).toNat = i₂ - i₁ by omega, Nat.cast_sub a1.le]
  have h1 := h P g hg ((i₁ : ℤ) + 1) i₂ E (by omega) fun j _ z => hE j z
  rw [hcard] at h1
  refine (h1.le ?_).mono fun ω hω _ _ _ => hω
  have hle : (i₁ : ℝ) ≤ i₂ := by exact_mod_cast a1.le
  have e1 : A ^ ((i₂ : ℕ) : ℤ) = Real.exp (i₂ * Real.log A) := by rw [zpow_natCast, Real.exp_nat_mul, Real.exp_log hA0]
  have e2 : (1 + A ^ ((i₂ : ℕ) : ℤ)) ^ d ≤ 2 ^ d * Real.exp (d * (i₂ * Real.log A)) := by
    rw [e1, Real.exp_nat_mul _ d, ← mul_pow]
    have : 1 ≤ Real.exp (i₂ * Real.log A) := Real.one_le_exp (by positivity)
    gcongr; linarith
  have e3 : (d * Real.log A + 2) * i₂ ≤ (d * Real.log A + 2) * (16 * ((i₂ : ℝ) - i₁)) := mul_le_mul_of_nonneg_left a3 (by positivity)
  calc _ ≤ C * (2 ^ d * Real.exp (d * (i₂ * Real.log A))) * Real.exp (-(16 * (d * Real.log A + 2)) * ((i₂ : ℝ) - i₁)) := by gcongr
    _ = C * 2 ^ d * Real.exp (d * (i₂ * Real.log A) + -(16 * (d * Real.log A + 2)) * ((i₂ : ℝ) - i₁)) := by rw [Real.exp_add]; ring
    _ ≤ C * 2 ^ d * Real.exp (-N + (-(i₁ / 2 : ℝ) + -(i₂ / 2 : ℝ))) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      nlinarith
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

/-- **`StD4`(a)** -/
theorem span_event (hd : 2 ≤ d) (K : NoiseKernel d) : ∃ pm : ℝ, 0 < pm ∧ ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsWork K χ D a b β θ R pm pm →
    ∃ c C₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C₀ ∧ ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distr d), IsWholeSpaceField g P →
      ∀ t ∈ Icc a b, ∀ N : ℝ, 1 ≤ N → Off P (C * Real.exp (-N)) fun ω =>
        ∀ K' : ℝ, 1 ≤ K' → ∀ x ∈ Metric.closedBall (0 : Space d) ρ, ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ (γ : ℝ → Space d) (ℓ : ℝ → ℝ) (s₀ s₁ : ℝ),
          IsRun (D t (g ω)).toExtMetric (Metric.ball x u) (Metric.ball x u) K' γ ℓ s₀ s₁ → u ≤ ‖γ s₀ - x‖ → u ≤ ‖γ s₁ - x‖ →
            ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ Real.exp (-(C₀ * N)) → r₁ ^ (7 / 8 : ℝ) ≤ r₂ → r₂ ≤ u →
              rspan γ ℓ s₀ s₁ (Metric.closedBall x r₁) ≤ (r₁ / r₂) ^ (c / K') * rspan γ ℓ s₀ s₁ (Metric.closedBall x r₂) := by
  classical
  obtain ⟨pm, hpm, h9⟩ := PJoin.bad_events (B9.main K) hd
  obtain ⟨s₀, A₀, hs₀, hA₀, h10⟩ := half_good K hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set w : ℝ := min s₀ (1 / (1000 * d)) with hw
  set A : ℝ := max A₀ 2 with hA
  have hw0 : 0 < w := lt_min hs₀ (by positivity)
  have hw1 : d * w ≤ 1 / 1000 := by
    calc d * w ≤ d * (1 / (1000 * d)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hd0.le
      _ = 1 / 1000 := by field_simp
  have hA2 : 2 ≤ A := le_max_right _ _
  have hA0 : 0 < A := by linarith
  have hl : 0 < Real.log A := Real.log_pos (by linarith)
  obtain ⟨p, hp, h10⟩ := h10 w A hw0 (min_le_left _ _) (le_max_left _ _)
  refine ⟨pm, hpm, fun χ D a b β θ R hW => ?_⟩
  have hda := hW.data a (left_mem_Icc.2 hW.le)
  have hR : 0 ≤ R := zero_le_one.trans hda.one_le_R
  obtain ⟨cI, hcI, h9⟩ := h9 χ D a b β θ R hW.fam hW.pos hW.le hW.beta_nonneg hW.beta_lt hda.theta_pos hda.theta_le hW.data
  obtain ⟨B, b₀, hB, hb₀, h9⟩ := h9 1 p one_pos hp
  set A₁ : ℝ := R * (1 + B / b₀) with hA₁
  have hA₁0 : 0 ≤ A₁ := by positivity
  refine ⟨min 1 (1 / (4 * Real.log A * (1 + A₁))), 32 * (Real.log A + 1), lt_min one_pos (by positivity), min_le_left _ _, by positivity, fun ρ hρ => ?_⟩
  obtain ⟨C, hC, h10⟩ := h10 ρ hρ.le
  refine ⟨C, hC, fun {Ω} _ P _ g hg t ht N hN => ?_⟩
  have hrpos : ∀ j : ℤ, 0 < A ^ (-j) := fun j => zpow_pos hA0 _
  choose E₀ hE₀ hE₁ hE₂ using fun (z : Space d) (j : ℤ) => h9 t ht t ht P g z (A ^ (-j)) (hrpos j) (Or.inl hg)
  obtain ⟨E, hE, hsub⟩ : ∃ E : Space d → ℤ → Set Ω, (∀ z j, E z j =ᵐ[P] E₀ z j) ∧ ∀ z j ω, ω ∉ E z j → Joins (D t (g ω)).toExtMetric z (A ^ (-j)) A₁ 0 := by
    refine ⟨fun z j => {ω | ¬ Joins (D t (g ω)).toExtMetric z (A ^ (-j)) A₁ 0} ∪ E₀ z j, fun z j => ?_, fun z j ω h1 => by_contra fun h2 => h1 (Or.inl h2)⟩
    filter_upwards [hE₂ z j] with ω h1
    refine propext ⟨fun h2 => by_contra fun h3 => ?_, fun h2 => Or.inr h2⟩
    exact h2.elim (fun h4 => h4 (joins_same (h1 h3) hcI.le (unitS_pos _ _ _ _ _ (hrpos j)) zero_le_one hB.le hb₀ hR)) h3
  refine (h10 P g hg E (fun j z => ⟨let ⟨F, hF, hF'⟩ := hE₀ z j; ⟨F, hF, (hE z j).trans hF'⟩, (measure_congr (hE z j)).trans_le (hE₁ z j)⟩) N).mono fun ω hω => ?_
  intro K' hK' x hx u hu hu1 γ ℓ t₀ t₁ hrun h0 h1 r₁ r₂ hr₁ hr₁' hr₂ hr₂u
  obtain ⟨i₁, i₂, a1, a2, a3, a4, a5, a6⟩ := levels hA2 hN hr₁ hr₁' hr₂ (hr₂u.trans hu1)
  have hr20 : 0 < r₂ := (Real.rpow_pos_of_pos hr₁ _).trans_le hr₂
  have hcount := hω i₁ i₂ a1 a2 a3 x (mem_closedBall_zero_iff.1 hx)
  rw [B10.natCard_eq] at hcount
  have hbad : (((Finset.Ioc i₁ i₂).filter fun j : ℕ => ¬ ω ∉ E (Sep.site w A i₂ j x) j).card : ℝ) ≤ 1 / 2 * ((i₂ : ℝ) - i₁) := by
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun i : ℕ => (i : ℤ)) (fun i hi => ?_) fun i _ j _ hij => Int.ofNat_inj.1 hij)) hcount
    have h2 := Finset.mem_filter.1 hi
    have h3 := Finset.mem_Ioc.1 h2.1
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Int.ofNat_le.2 h3.1, Int.ofNat_le.2 h3.2⟩, not_not.1 h2.2⟩
  refine (decay hw0 hw1 hA2 hA₁0 hK' hrun h0 h1 a1 a4 hr₂u a5 (G := fun j : ℕ => ω ∉ E (Sep.site w A i₂ j x) j) (fun j _ hj => hsub _ _ ω hj) (by convert hbad)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (rspan_nonneg hrun.mono _)
  have hK0 : 0 < K' := by linarith
  have hle : r₁ ≤ r₂ := by
    have : 6 * A ^ (-(i₂ : ℤ)) ≤ 6 * A ^ (-(i₁ : ℤ)) := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by linarith) (by omega)) (by norm_num)
    linarith [hrpos i₂]
  have hL : 0 ≤ Real.log (r₂ / r₁) := Real.log_nonneg ((one_le_div hr₁).2 hle)
  have e : Real.log (r₁ / r₂) = -Real.log (r₂ / r₁) := by rw [← Real.log_inv, inv_div]
  rw [Real.rpow_def_of_pos (by positivity), e]
  refine Real.exp_le_exp.2 ?_
  have k1 : min 1 (1 / (4 * Real.log A * (1 + A₁))) / K' ≤ 1 / (4 * Real.log A * (1 + A₁)) / K' := by gcongr; exact min_le_right _ _
  have k2 := mul_le_mul a6 k1 (by positivity) (hL.trans a6)
  have k3 : 2 * Real.log A * ((i₂ : ℝ) - i₁) * (1 / (4 * Real.log A * (1 + A₁)) / K') = ((i₂ : ℝ) - i₁) / (2 * K' * (1 + A₁)) := by field_simp; ring
  rw [k3] at k2
  linarith

/-- **`StD4`.** Used: `StD1 d` (its clause `exit`, for part (b)). -/
theorem main (hd : 2 ≤ d) (hD1 : StD1 d) : StD4 d := by
  intro K
  obtain ⟨pm, hpm, hs⟩ := span_event hd K
  obtain ⟨p₀, p₁, hp₀, hp₁, h1⟩ := hD1 K
  have h5 : StB5 d K := B5.main (B3.main K)
  have h7 : StB7 d K := B7.main h5 (B6.main h5)
  refine ⟨min pm p₀, min pm p₁, lt_min hpm hp₀, lt_min hpm hp₁, fun χ D a b β θ R hW => ?_⟩
  obtain ⟨c, C₀, hc, hc1, hC₀, hs⟩ := hs χ D a b β θ R (hW.mono (min_le_left _ _) (min_le_left _ _))
  obtain ⟨b₁, c₀, -, -, -, h1⟩ := h1 a b (|χ a| + √(2 * d) * (b - a))
  have h1 := h1 χ D β θ R (hW.mono (min_le_right _ _) (min_le_right _ _)) (exists_bound h7 hd hW)
  have hb : 0 < b := hW.pos.trans_le hW.le
  refine ⟨min c (c / (2 * b)), lt_min hc (by positivity), (min_le_left _ _).trans hc1, fun ν φ ρ hρ => ?_⟩
  obtain ⟨C₁, hC₁, hs⟩ := hs ρ hρ
  obtain ⟨C₂, c₂, Φ, hC₂, hc₂, hΦ, h1⟩ := h1 ν φ ρ 0 1 hρ le_rfl one_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hBB : 1 ≤ 4 / (c * Real.log 2) := by
    rw [one_le_div (by positivity)]
    nlinarith [Real.log_two_lt_d9]
  have h8 : 0 < 8 / c := by positivity
  set C₃ := C₀ + C₂ with hC₃
  set C := C₁ + 2 * C₃ + 3 + 8 / c with hC
  refine ⟨C, min 1 c₂, fun x => Φ (4 / (c * Real.log 2) * x), by positivity, lt_min one_pos hc₂, hΦ.comp (ChargeContinuity.A1.InT.id.const_mul hBB), fun {Ω} _ P S t ht N hN => ?_⟩
  have hP : IsProbabilityMeasure P := S.isProbabilityMeasure
  have hN0 : 0 ≤ N := by linarith
  refine (((hs P (nf S ν) (field_nf hd S ν) t ht N hN).and (h1 S t ht N hN) (by positivity) (by positivity)).le ?_).mono fun ω hω => ?_
  · have e1 : Real.exp (-N) ≤ Real.exp (-(min 1 c₂ * N)) := Real.exp_le_exp.2 (by nlinarith [min_le_left 1 c₂])
    have e2 : Real.exp (-(c₂ * N)) ≤ Real.exp (-(min 1 c₂ * N)) := Real.exp_le_exp.2 (by nlinarith [min_le_right 1 c₂])
    calc _ ≤ C₁ * Real.exp (-(min 1 c₂ * N)) + C₂ * Real.exp (-(min 1 c₂ * N)) := by gcongr
      _ = (C₁ + C₂) * Real.exp (-(min 1 c₂ * N)) := by ring
      _ ≤ _ := by gcongr; linarith
  obtain ⟨hω, hL⟩ := hω
  intro K' hK' x hx u hu hu1 γ ℓ s₀ s₁ hrun h0 h1
  have hK0 : 0 < K' := by linarith
  have ha := hω K' hK' x hx u hu hu1 γ ℓ s₀ s₁ hrun h0 h1
  refine ⟨fun r₁ r₂ hr₁ hr₁' hr₂ hr₂u => ?_, fun M hM hlen hxγ => ?_⟩
  · have hr1 : r₁ ≤ 1 := hr₁'.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
    have hr20 : 0 < r₂ := (Real.rpow_pos_of_pos hr₁ _).trans_le hr₂
    have hle : r₁ / r₂ ≤ 1 := (div_le_one hr20).2 (le_trans (by simpa using Real.rpow_le_rpow_of_exponent_ge hr₁ hr1 (by norm_num : (7 / 8 : ℝ) ≤ 1)) hr₂)
    refine (ha r₁ r₂ hr₁ (hr₁'.trans (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hN0)))) hr₂ hr₂u).trans (mul_le_mul_of_nonneg_right ?_ (rspan_nonneg hrun.mono _))
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hle (by gcongr; exact min_le_left _ _)
  · have h2 := reg_of_span (C := C₃) (c₁ := c) (k₀ := C * K' * (N + Real.log M + Real.log (1 / u)) + Φ (4 / (c * Real.log 2) * K')) (locEv_mono hL hN0 (by linarith)) (hW.pos.trans_le ht.1) ht.2 hx hc hc1 hK' hu hrun h1
      (fun r₁ r₂ a1 a2 => ha r₁ r₂ a1 (a2.trans (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hN0))))) hM hlen hxγ (fun k hk => ?_)
    · refine h2.mono ?_ le_rfl le_rfl
      calc min c (c / (2 * b)) / K' ≤ c / (2 * b) / K' := by gcongr; exact min_le_right _ _
        _ = c / (2 * K' * b) := by field_simp
    · have e : 1 / (c * Real.log 2 / (4 * K')) = 4 / (c * Real.log 2) * K' := by field_simp
      rw [e]
      have hx1 : 1 ≤ 4 / (c * Real.log 2) * K' := by nlinarith
      exact depth (by positivity) hc hc1 (by linarith) hN hM hu hu1 hK' (hΦ.pos hx1).le k hk

end ChargeContinuity.D4
