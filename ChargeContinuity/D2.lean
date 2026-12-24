import ChargeContinuity.D2Event
import ChargeContinuity.D2Cst
import ChargeContinuity.D2Near
import ChargeContinuity.B6Main
import ChargeContinuity.B7

/-!
# Many regular points, Lemma 4.1(c)

`main : Skel.StD2 d`. The exits come directly from `StB2`(a), not through `StD1`.

1. `event`: off `Ce^{-N}`, oscillation, links, exits with the slack `ηk`, for all `η` and all `k ≥ N + Φ(1/η)`.
2. `few_bad`: links at the depth `k + 4p + 2`, `2^p ≈ 2(k+2)`, give a path across the ball; the first hits of the levels which violate (4.3) at `l` begin exits which are too dear.
3. `reg_near` for the second clause.
Everything is done for the field `h`; another pin adds a number to all averages, and both clauses do not feel it (in the second one `H` is any real number).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open ChargeContinuity.Skel
open ChargeContinuity.A1 (InT)
open scoped ENNReal

namespace ChargeContinuity.D2

variable {d : ℕ} [NeZero d]

/-- **`StD2`, Lemma 4.1(c), with many levels.** -/
theorem main (hd : 2 ≤ d) : StD2 d := by
  intro K
  have h7 : StB7 d K := B7.main (B5.main (B3.main K)) (B6.main (B5.main (B3.main K)))
  obtain ⟨pm, hpm, hev⟩ := event K hd
  refine ⟨pm, pm, hpm, hpm, fun χ D a b β θ R hW => ?_⟩
  have ha := hW.pos
  have hb : 0 < b := ha.trans_le hW.le
  set Λ : ℝ := |χ a| + √(2 * d) * (b - a) with hΛ
  have hΛ0 : 0 ≤ Λ := add_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.2 hW.le))
  have hpar : ∀ t ∈ Icc a b, IsPar K χ D b Λ {t} := fun t ht => (hW.data t ht).isPar h7 hd hW.fam hW.pos
  have hχ : ∀ t ∈ Icc a b, |χ t| ≤ Λ := fun t ht => (hpar t ht).chi t rfl
  -- the margin
  set δs : ℝ := min (1 / 2) (1 / (8 * b)) with hδs
  have hδ0 : 0 < δs := lt_min (by norm_num) (by positivity)
  have hδ1 : δs ≤ 1 / 2 := min_le_left _ _
  have hδb : b * δs ≤ 1 / 8 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le).trans_eq (by field_simp)
  obtain ⟨c₂, hc₂, hq⟩ := chg_close (b := b) (L := √(2 * d)) ha hχ (h7 hd χ D hW.fam).1 (Real.sqrt_nonneg _) hΛ0 hδ0
  refine ⟨δs, c₂, hδ0, by linarith, hc₂, fun ν φ ρ hρ => ?_⟩
  have hd0 := hW.data a (left_mem_Icc.2 hW.le)
  obtain ⟨A, Λ', C, Φ, hA, hC, hΦ, hev⟩ := hev b Λ ρ φ hρ
  obtain ⟨Φn, hΦn, hnum⟩ := nums (A := max A Λ') ha hΛ0 hd0.one_le_R hd0.theta_pos hd0.theta_le (le_max_of_le_left (by linarith))
  -- the slack `κε`
  set κ : ℝ := min (1 / 16) (a / 8) / (2 + 3 * b) with hκ
  have hκ0 : 0 < κ := div_pos (lt_min (by norm_num) (by positivity)) (by positivity)
  have hκe : κ * (2 + 3 * b) = min (1 / 16) (a / 8) := by rw [hκ]; field_simp
  have hκ1 : κ * (2 + 3 * b) ≤ 1 / 16 := hκe.trans_le (min_le_left _ _)
  have hκ2 : κ * (2 + 3 * b) ≤ a / 8 := hκe.trans_le (min_le_right _ _)
  have hκl : κ ≤ 1 := by have := mul_nonneg hκ0.le hb.le; linarith
  have hκi : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ0).2 hκl
  let Φ₁ : ℝ → ℝ := fun x => Φ (κ⁻¹ * x) + Φn x
  have hΦ₁ : InT Φ₁ := (hΦ.comp (InT.id.const_mul hκi)).add hΦn
  set M : ℝ := 16 * (1 + 1 / δs) with hM
  have hM1 : 1 ≤ M := by have : 0 < 1 / δs := by positivity
                         linarith
  let Φ₂ : ℝ → ℝ := fun x => Φ₁ x + (Φ₁ (M * x) + x)
  have hΦ₂ : InT Φ₂ := hΦ₁.add ((hΦ₁.comp (InT.id.const_mul hM1)).add InT.id)
  refine ⟨C + 1, 1, Φ₂, by linarith, one_pos, hΦ₂, fun {Ω _ P} S t ht N hN => ?_⟩
  have := S.isProbabilityMeasure
  have hdt := hW.data t ht
  obtain ⟨Rep, hev⟩ := hev χ D β θ R t (hpar t ht) hW.beta_nonneg hW.beta_lt hdt.theta_pos hdt.theta_le hdt.one_le_R hdt.low hdt.up S
  have hreg : ∀ᵐ ω ∂P, Tkt.Reg (D t (S.h ω)).toExtMetric := A7.ae_reg (hW.fam t (hW.pos_of_mem ht)) P S.h (ST.isAdmissible_of_field (A2.isSpherePinnedField_h hd S).field)
  refine ((hev N (by linarith)).le ?_).of_ae (hreg.mono fun ω hreg hω => ?_)
  · rw [one_mul]; gcongr; linarith
  obtain ⟨m, hm⟩ := exists_shift S ν φ ω
  -- the first clause for `h`, with the threshold `N + Φ₁(1/ε)`
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ k : ℕ, N + Φ₁ (1 / ε) ≤ k → (∀ j, k ≤ j → Ev (fun s => (D s (S.h ω)).toExtMetric) (fun j x => S.H 0 j x ω) (smoothAvg φ (S.h ω)) (Rep ω) χ t θ R A Λ' ρ (κ * ε) j) ∧
      ∀ y ∈ Metric.closedBall (0 : Space d) ρ, ∀ ϑ, LevFn y k ϑ → volume (badLev ϑ y k fun v => ∀ l : ℕ, ∀ s ∈ Icc a b, |s - t| ≤ c₂ →
        smoothAvg φ (S.h ω) (k + l) v ≤ smoothAvg φ (S.h ω) k y + ε * k + (chg χ s - δs) * (l * Real.log 2)) ≤ ENNReal.ofReal (msh k / 4) := fun ε hε hε1 k hk => by
    have hx : 1 ≤ 1 / ε := (one_le_div hε).2 hε1
    have hk' : N + (Φ (κ⁻¹ * (1 / ε)) + Φn (1 / ε)) ≤ k := hk
    have hΦp := hΦ.pos (one_le_mul_of_one_le_of_one_le hκi hx)
    have hE : ∀ j, k ≤ j → Ev (fun s => (D s (S.h ω)).toExtMetric) (fun j x => S.H 0 j x ω) (smoothAvg φ (S.h ω)) (Rep ω) χ t θ R A Λ' ρ (κ * ε) j := fun j hj => by
      refine hω (κ * ε) (by positivity) ((mul_le_of_le_one_left hε.le hκl).trans hε1) j ?_
      rw [show 1 / (κ * ε) = κ⁻¹ * (1 / ε) by rw [one_div, mul_inv, one_div]]
      have := hΦn.pos hx
      have : (k : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hnum ε k hε hε1 (by linarith)
    exact ⟨hE, fun y hy ϑ hϑ => few_bad hreg ha ht.1 ht.2 (hχ t ht) hdt.theta_pos hdt.one_le_R hA hε hε1 hκ0 hκ1 hκ2 hδ0 (by linarith) hδb (hq t ht) hE n1 n2 n3 n4 n5 n6 hy hϑ⟩
  constructor
  · intro ε hε hε1 k hk y hy ϑ hϑ
    have hx : 1 ≤ 1 / ε := (one_le_div hε).2 hε1
    have hk' : (C + 1) * N + (Φ₁ (1 / ε) + (Φ₁ (M * (1 / ε)) + 1 / ε)) ≤ k := hk
    have h1 := hΦ₁.pos (one_le_mul_of_one_le_of_one_le hM1 hx)
    have h2 : 0 ≤ C * N := by positivity
    have h3 := (key ε hε hε1 k (by linarith)).2 y hy ϑ hϑ
    refine (measure_mono (badLev_mono fun v _ hv l s hs hsc => ?_)).trans h3
    rw [hm, hm]; linarith [hv l s hs hsc]
  · intro δ Hx k₀ C₀ hδ hδ' hk₀ hC₀ k hk x hx hxr y hy hyx ϑ hϑ
    set K₀ : ℝ := (C + 1) * (N + k₀) + Φ₂ (1 / δ + C₀) with hK₀
    set z : ℝ := 1 / δ + C₀ with hz
    have hz1 : 1 ≤ z := by have := (one_le_div hδ).2 hδ'; linarith
    have hK : K₀ = (C + 1) * (N + k₀) + (Φ₁ z + (Φ₁ (M * z) + z)) := rfl
    set m₀ : ℝ := min δ δs with hm₀
    have hm0 : 0 < m₀ := lt_min hδ hδ0
    have hm1 : m₀ ≤ 1 := (min_le_left _ _).trans hδ'
    have hm2 : 1 / (m₀ / 16) ≤ M * z := by
      have h1 : 1 / m₀ ≤ 1 / δ + 1 / δs := by
        have e1 : 0 < 1 / δ := by positivity
        have e2 : 0 < 1 / δs := by positivity
        rcases min_choice δ δs with h | h <;> rw [hm₀, h] <;> linarith
      have h2 : 1 / δs * 1 ≤ 1 / δs * z := mul_le_mul_of_nonneg_left hz1 (by positivity)
      rw [one_div_div, hM, show (16 : ℝ) / m₀ = 16 * (1 / m₀) by ring]
      linarith
    have hm3 : 1 ≤ 1 / (m₀ / 16) := (one_le_div (by positivity)).2 (by linarith)
    have p1 := hΦ₁.pos hz1
    have p2 := hΦ₁.pos (hm3.trans hm2)
    have p3 := hΦ₁.le_of_le hm3 hm2
    have p4 : 0 ≤ C * (N + k₀) := by positivity
    have hthr : ∀ j : ℕ, K₀ ≤ j → N + Φ₁ (1 / (m₀ / 16)) ≤ j := fun j hj => by linarith
    refine (measure_mono (badLev_mono fun v hv hQ => ?_)).trans ((key (m₀ / 16) (by positivity) (by linarith) k (hthr k hk)).2 y hy ϑ hϑ)
    have hxF : x ∈ Metric.closedBall (0 : Space d) (ρ + 1) := Metric.closedBall_subset_closedBall (by linarith) hx
    have hfin := reg_near (h := smoothAvg φ (S.h ω)) (q := chg χ t) (Hx := Hx - m) (k₀ := k₀) (C₀ := C₀) (K₀ := K₀) (B' := C + 1) (v := v) (min_le_left δ δs) (min_le_right δ δs) hm0 (by linarith) (by linarith) (by linarith [(by positivity : 0 < 1 / δ)])
      (x := x) (y := y) (fun j hj w hw => ?_) (fun j hj => by have := hxr j hj; rw [hm] at this; linarith) (k := k) hk hyx (mem_ball_iff_norm.1 hv).le (fun l => hQ l t ht (by simpa using hc₂.le))
    · intro i hi
      rw [hm]; linarith [hfin i hi]
    · have h1 := ((key (m₀ / 16) (by positivity) (by linarith) j (hthr j hj)).1 j le_rfl).shift 0 (by have := log_nn j; push_cast; linarith) x hxF w hw
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg j))
      exact mul_le_of_le_one_left (by positivity) hκl

end ChargeContinuity.D2
