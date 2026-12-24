import ChargeContinuity.P7Det
import ChargeContinuity.SkelPDef
import ChargeContinuity.SkelPJoinB
import ChargeContinuity.B10

/-!
# `StP7`, part 2: many good bands about every point (`StB9` with `t = t'`, `StB10`)

`good_bands`: there are a ratio `A ≥ 20` and a constant `Cs` such that off probability `C e^{-J}`, about every point `x` of a ball at least half of the levels `j ∈ [J,2J]` have a centre `z_j`, `|z_j - x| ≤ r_j/1000`, `r_j = A^{-j}`, such that any two arms of the band `6r_j, 7r_j` about `z_j` are joined in the buffer at
cost `≤ Cs (ℓ + ℓ')`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open AllChargeCovariance (IsWholeSpaceField)
open HigherDimLQGMetric (ann)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.P7
variable {d : ℕ}

/-- any two arms of the band `6r, 7r` about `z` are joined in the buffer `5.5r, 8r` at cost `≤ C(ℓ + ℓ')` -/
def JoinsAt (E : ExtMetric (Space d)) (z : Space d) (r C : ℝ) : Prop :=
  ∀ (Q : ℝ → Space d) (a b : ℝ) (Q' : ℝ → Space d) (a' b' : ℝ), IsArm .round E z r 6 7 Q a b → IsArm .round E z r 6 7 Q' a' b' →
    Join E (oband .round z r (11 / 2) 8) Q a b Q' a' b' (ENNReal.ofReal C * (E.len Q a b + E.len Q' a' b'))

/-- the sites of one level are countably many -/
theorem site_mem_range (s A : ℝ) (n₂ j : ℤ) (x : Space d) : ∃ i : Fin d → ℤ, Sep.site s A n₂ j x = WithLp.toLp 2 fun k => s * A ^ (-j) * (i k : ℝ) :=
  ⟨fun k => round ((Sep.rnd (s * A ^ (-n₂)) x) k / (s * A ^ (-j))), rfl⟩

theorem field_of_work [NeZero d] (hd : 2 ≤ d) {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) {g : Ω → Distr d} (hg : IsWorkField S g) : IsWholeSpaceField g μ := by
  rcases PJoin.isFld_of_work hd S hg 2 with h | ⟨h, -⟩
  · exact h
  · norm_num at h

theorem good_bands [NeZero d] {K : NoiseKernel d} (h9 : StB9 d K) (h10 : StB10 d K) (hd : 2 ≤ d) : ∃ pm : ℝ, 0 < pm ∧ ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsWork K χ D a b β θ R pm pm →
    ∃ A Cs : ℝ, 20 ≤ A ∧ 0 ≤ Cs ∧ ∀ ρ : ℝ, 0 ≤ ρ → ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) (g : Ω → Distr d), IsWorkField S g → ∀ s ∈ Icc a b, ∀ J : ℕ, Off μ (C * Real.exp (-J)) fun ω =>
        ∀ x : Space d, ‖x‖ ≤ ρ → ∃ (z : ℤ → Space d) (G : Finset ℤ), G ⊆ Finset.Icc (J : ℤ) (2 * J) ∧ (J : ℝ) / 2 < G.card ∧
          ∀ j ∈ G, ‖z j - x‖ ≤ A ^ (-j) / 1000 ∧ JoinsAt (D s (g ω)).toExtMetric (z j) (A ^ (-j)) Cs := by
  classical
  obtain ⟨pm, hpm, h9⟩ := PJoin.bad_events h9 hd
  refine ⟨pm, hpm, fun χ D a b β θ R hW => ?_⟩
  have hdat := hW.data a (left_mem_Icc.2 hW.le)
  obtain ⟨cI, hcI, h9⟩ := h9 χ D a b β θ R hW.fam hW.pos hW.le hW.beta_nonneg hW.beta_lt hdat.theta_pos hdat.theta_le hW.data
  obtain ⟨s₀, A₀, hs₀, hA₀, h10⟩ := h10 hd (1 / 200) 12 (by norm_num) (by norm_num)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set σ : ℝ := min s₀ (1 / (1000 * d)) with hσ
  have hσ0 : 0 < σ := lt_min hs₀ (by positivity)
  set A : ℝ := max A₀ 20 with hA
  have hA20 : 20 ≤ A := le_max_right _ _
  have hA0 : 0 < A := by linarith
  have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
  obtain ⟨p, hp, h10⟩ := h10 σ A hσ0 (min_le_left _ _) (le_max_left _ _) (1 / 2) (2 * d * Real.log A + 1) (by norm_num) (by positivity)
  obtain ⟨B, b₀, hB, hb₀, h9⟩ := h9 1 p one_pos hp
  have hR : 0 ≤ R := zero_le_one.trans hdat.one_le_R
  refine ⟨A, R * (1 + B / b₀), hA20, by positivity, fun ρ hρ => ?_⟩
  obtain ⟨C, n₀, hC, h10, -⟩ := h10 ρ hρ
  refine ⟨C * 2 ^ d, by positivity, ?_⟩
  intro Ω _ μ S g hg s hs J
  have := S.isProbabilityMeasure
  have key : ∀ (z : Space d) (j : ℤ), ∃ F : Set Ω, Sep.Loc μ (restrictionSigma g (ann z (1 / 200 * A ^ (-j)) (12 * A ^ (-j)))) F ∧ μ F ≤ ENNReal.ofReal p ∧
      ∀ᵐ ω ∂μ, ω ∉ F → BandGood (fun t => (D t (g ω)).toExtMetric) (fun t => unitS (pinA d) χ t (g ω) z (A ^ (-j))) {s} {s} cI 1 B b₀ R .round z (A ^ (-j)) (11 / 2) 6 7 8 := fun z j =>
    h9 s hs s hs μ g z _ (zpow_pos hA0 _) (PJoin.isFld_of_work hd S hg _)
  choose F hF1 hF2 hF3 using key
  have hae : ∀ᵐ ω ∂μ, ∀ (j : ℤ) (i : Fin d → ℤ), ω ∉ F (WithLp.toLp 2 fun k => σ * A ^ (-j) * (i k : ℝ)) j → BandGood (fun t => (D t (g ω)).toExtMetric) (fun t => unitS (pinA d) χ t (g ω) (WithLp.toLp 2 fun k => σ * A ^ (-j) * (i k : ℝ)) (A ^ (-j))) {s} {s} cI 1 B b₀ R .round
      (WithLp.toLp 2 fun k => σ * A ^ (-j) * (i k : ℝ)) (A ^ (-j)) (11 / 2) 6 7 8 := ae_all_iff.2 fun j => ae_all_iff.2 fun i => hF3 _ j
  have hcard : (Finset.Icc (J : ℤ) (2 * J)).card = J + 1 := by rw [Int.card_Icc]; omega
  have hoff := h10 μ g (field_of_work hd S hg) J (2 * J) F (by omega) fun j _ z => ⟨hF1 z j, hF2 z j⟩
  refine (hoff.of_ae ?_).le ?_
  · filter_upwards [hae] with ω h1 h2 x hx
    refine ⟨fun j => Sep.site σ A (2 * J) j x, (Finset.Icc (J : ℤ) (2 * J)).filter fun j => ω ∉ F (Sep.site σ A (2 * J) j x) j, Finset.filter_subset _ _, ?_, fun j hj => ?_⟩
    · have h3 := h2 x hx
      rw [B10.natCard_eq] at h3
      have h4 := Finset.card_filter_add_card_filter_not (s := Finset.Icc (J : ℤ) (2 * J)) (fun j => ω ∈ F (Sep.site σ A (2 * J) j x) j)
      rw [hcard] at h3 h4
      have h5 : (((Finset.Icc (J : ℤ) (2 * J)).filter fun j => ω ∈ F (Sep.site σ A (2 * J) j x) j).card : ℝ) + ((Finset.Icc (J : ℤ) (2 * J)).filter fun j => ω ∉ F (Sep.site σ A (2 * J) j x) j).card = J + 1 := by exact_mod_cast h4
      push_cast at h3
      linarith
    · obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      have hr : 0 < A ^ (-j) := zpow_pos hA0 _
      constructor
      · refine (Sep.norm_site_sub_le hσ0 (by linarith) (Finset.mem_Icc.1 hj1).2 x).trans ?_
        have h3 : d * σ ≤ 1 / 1000 := by
          calc d * σ ≤ d * (1 / (1000 * d)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hd0.le
            _ = 1 / 1000 := by field_simp
        calc d * σ * A ^ (-j) ≤ 1 / 1000 * A ^ (-j) := mul_le_mul_of_nonneg_right h3 hr.le
          _ = _ := by ring
      · obtain ⟨i, hi⟩ := site_mem_range σ A (2 * J) j x
        simp only
        rw [hi] at hj2 ⊢
        intro Q u v Q' u' v' hQ hQ'
        have h3 := (h1 j i hj2).same (mem_singleton s) (mem_singleton s) hcI.le (unitS_pos _ _ _ _ _ hr) zero_le_one hB.le hb₀ hR hQ hQ'
        exact h3
  · rw [hcard]
    have e1 : A ^ (2 * (J : ℤ)) = Real.exp (2 * J * Real.log A) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos hA0]; congr 1; push_cast; ring
    have e2 : (1 + A ^ (2 * (J : ℤ))) ^ d ≤ 2 ^ d * Real.exp (2 * d * J * Real.log A) := by
      have h1 : 1 ≤ A ^ (2 * (J : ℤ)) := one_le_zpow₀ (by linarith) (by positivity)
      calc (1 + A ^ (2 * (J : ℤ))) ^ d ≤ (2 * A ^ (2 * (J : ℤ))) ^ d := by gcongr; linarith
        _ = 2 ^ d * Real.exp (2 * d * J * Real.log A) := by rw [mul_pow, e1, ← Real.exp_nat_mul]; congr 2; ring
    calc C * (1 + A ^ (2 * (J : ℤ))) ^ d * Real.exp (-(2 * d * Real.log A + 1) * ((J + 1 : ℕ) : ℝ)) ≤ C * (2 ^ d * Real.exp (2 * d * J * Real.log A)) * Real.exp (-(2 * d * Real.log A + 1) * ((J + 1 : ℕ) : ℝ)) := by gcongr
      _ = C * 2 ^ d * Real.exp (2 * d * J * Real.log A + -(2 * d * Real.log A + 1) * ((J + 1 : ℕ) : ℝ)) := by rw [Real.exp_add]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        push_cast
        have : 0 ≤ 2 * d * Real.log A := by positivity
        nlinarith

end ChargeContinuity.P7
