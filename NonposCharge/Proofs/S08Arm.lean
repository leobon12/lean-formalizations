import NonposCharge.Proofs.S05Cha
import NonposCharge.Proofs.S06InsLevel

/-!
# Proposition 5.11 (`prop:arm`): arms attach to mesh points

From Proposition 5.6 (`chains`), Proposition 5.10 (`level_inequality`) and `𝔅_{t-j} ≤ ρ_t a_{t-j}`: some value of the chain cost on the section is at most its average.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- `ρ_t ≥ 1`. -/
theorem Arm.one_le_rho {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ξ : ℝ) (B : ℝ≥0 → ℝ) (t : ℝ≥0) :
    1 ≤ S.rho ξ B t := le_max_left _ _

/-- `𝔅_{t-j} ≤ ρ_t a_{t-j}` for integers `0 ≤ j ≤ t`. -/
theorem Arm.profile_le_rho (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (B : ℝ≥0 → ℝ) (t : ℝ≥0)
    {j : ℕ} (hj : j ≤ ⌊t⌋₊) : B (t - j) ≤ S.rho ξ B t * S.a ξ (t - j) := by
  rw [← div_le_iff₀ (S.a_pos hξ _)]
  exact (Finset.le_sup' (fun k : ℕ => B (t - k) / S.a ξ (t - k)) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).trans (le_max_right _ _)

/-- The geometric sum `Σ_{j=k}^n 2^{-(193/200)j} ≤ C 2^{-(9/10)k}`. -/
theorem Arm.sum_le : ∃ C : ℝ, 0 < C ∧ ∀ k n : ℕ,
    ∑ j ∈ Finset.Icc k n, (2 : ℝ) ^ (-(193 / 200) * (j : ℝ)) ≤ C * (2 : ℝ) ^ (-(9 / 10) * (k : ℝ)) := by
  set r : ℝ := (2 : ℝ) ^ (-(13 / 200) : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  refine ⟨(1 - r)⁻¹, inv_pos.2 (by linarith), fun k n => ?_⟩
  calc ∑ j ∈ Finset.Icc k n, (2 : ℝ) ^ (-(193 / 200) * (j : ℝ))
      ≤ ∑ j ∈ Finset.Icc k n, r ^ j * (2 : ℝ) ^ (-(9 / 10) * (k : ℝ)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hkj : (k : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
        rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ = (∑ j ∈ Finset.Icc k n, r ^ j) * (2 : ℝ) ^ (-(9 / 10) * (k : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg two_pos.le _)
        rw [← tsum_geometric_of_lt_one hr0.le hr1]
        exact (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum _ fun j _ => pow_nonneg hr0.le j

/-- **Proposition 5.11** (`prop:arm`). -/
theorem arm_attachment (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (G : Geometry d) (K₀ : ℝ) {P₀ : Polynomial ℝ}
    (hP₀ : IsRoutePoly d P₀) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ (C : ℝ) (m₁ : ℕ), 0 < C ∧ ∀ (m₀ : ℕ), m₁ ≤ m₀ → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P}
      (X : MeshPoints S ξ) (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ), IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ, ∀ᵐ ω ∂P,
      let D : DepthParam d := ⟨G, C₀, P₀, m₀, B⟩
      ∀ (φ : Space d → ℝ) (Q : ℝ → Space d) (q q' : Space d) (a b : ℝ) (x : ℝ → Space d), a < b →
        HigherDimLFPP.IsPcwC1Path Q q q' → IsSection φ Q G.rad a b x → (∀ τ ∈ Icc a b, x τ ∈ G.core) →
        ∀ k : ℕ, X.depth D t ω ≤ k → (k : ℝ≥0) ≤ t →
          ∀ v : Space d → Zd d, (∀ y ∈ G.core, (X.labels D t ω).IsNear k y (v y)) →
            ∃ τ ∈ Icc a b, weightedDistanceIn ξ (S.sharp t ω) G.dom (x τ) (X.pt t k (v (x τ)) ω) ≤
              ENNReal.ofReal (C / (b - a) * S.rho ξ B t * (2 : ℝ) ^ (-(9 / 10) * (k : ℝ))) *
                weightedLength ξ (S.sharp t ω) Q := by
  obtain ⟨c, hc, hsum⟩ := Arm.sum_le
  obtain ⟨m₁, hm₁⟩ := chains hd hξ hq G K₀ hP₀ hC₀
  obtain ⟨m₂, hm₂⟩ := level_inequality hd hξ hq G K₀ hP₀ hC₀
  refine ⟨c * 5 ^ d, max m₁ m₂, by positivity, fun m₀ hm₀ Ω _ P S X Θ B hB t ht => ?_⟩
  filter_upwards [hm₁ m₀ ((le_max_left _ _).trans hm₀) X Θ B hB t ht, hm₂ m₀ ((le_max_right _ _).trans hm₀) X Θ B hB t ht] with ω hch hlev
  intro D φ Q q q' a b x hab hQ hx hxK k hk hkt v hv
  have hba : 0 < b - a := sub_pos.2 hab
  have hρ : 0 < S.rho ξ B t := one_pos.trans_le (Arm.one_le_rho S ξ B t)
  set ℓ := weightedLength ξ (S.sharp t ω) Q with hℓ
  -- the terms of the level inequality
  set g : ℕ → ℝ → ℝ≥0∞ := fun j τ =>
    ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) / 100)) * S.a ξ (t - j) * Real.exp (ξ * S.H 0 j (x τ) ω)) with hg
  set w : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (S.rho ξ B t * (2 : ℝ) ^ (-(193 / 200) * (j : ℝ))) with hw
  have hgm : ∀ j, AEMeasurable (g j) (volume.restrict (Icc a b)) := fun j => by
    refine aemeasurable_restrict_of_measurable_subtype measurableSet_Icc ?_
    have h1 : Continuous fun y : Space d => S.H 0 j y ω := S.continuous_H (by exact_mod_cast j.cast_nonneg) ω
    exact (((h1.measurable.comp hx.measurable).const_mul ξ).exp.const_mul _).ennreal_ofReal
  have hint : ∫⁻ τ in Icc a b, ∑ j ∈ Finset.Icc k ⌊t⌋₊, w j * g j τ ≤
      ENNReal.ofReal (S.rho ξ B t * (c * (2 : ℝ) ^ (-(9 / 10) * (k : ℝ)))) * (5 ^ d * ℓ) := by
    rw [lintegral_finsetSum' _ fun j _ => (hgm j).const_mul _]
    calc ∑ j ∈ Finset.Icc k ⌊t⌋₊, ∫⁻ τ in Icc a b, w j * g j τ
        ≤ ∑ j ∈ Finset.Icc k ⌊t⌋₊, w j * (5 ^ d * ℓ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul' le_rfl (hlev φ Q q q' a b x hQ hx (fun τ hτ => G.core_subset (hxK τ hτ)) j
            (hk.trans (by exact_mod_cast hj.1)) ((Nat.cast_le.2 hj.2).trans (Nat.floor_le zero_le)))
      _ = ENNReal.ofReal (∑ j ∈ Finset.Icc k ⌊t⌋₊, S.rho ξ B t * (2 : ℝ) ^ (-(193 / 200) * (j : ℝ))) * (5 ^ d * ℓ) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, Finset.sum_mul]
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hsum _ _) hρ.le)) le_rfl
  have hvol : volume (Icc a b) = ENNReal.ofReal (b - a) := Real.volume_Icc
  obtain ⟨τ, hτ, hle⟩ := exists_le_setLAverage (μ := volume) (s := Icc a b)
    (by rw [hvol]; exact (ENNReal.ofReal_pos.2 hba).ne') (by rw [hvol]; exact ENNReal.ofReal_ne_top)
    (Finset.aemeasurable_fun_sum (Finset.Icc k ⌊t⌋₊) fun j _ => (hgm j).const_mul (w j))
  refine ⟨τ, hτ, ?_⟩
  rw [weightedDistanceIn_comm ξ (S.sharp t ω).continuous]
  refine (hch (x τ) (hxK τ hτ) k hk hkt _ (hv _ (hxK τ hτ))).2.1.trans ?_
  have hcost : ENNReal.ofReal (S.gCost ξ D t k (x τ) ω) ≤ ∑ j ∈ Finset.Icc k ⌊t⌋₊, w j * g j τ := by
    have hterm : ∀ j : ℕ, 0 ≤ S.rho ξ B t * (2 : ℝ) ^ (-(193 / 200) * (j : ℝ)) *
        ((2 : ℝ) ^ (-((j : ℝ) / 100)) * S.a ξ (t - j) * Real.exp (ξ * S.H 0 j (x τ) ω)) := fun j => by
      have := S.a_pos hξ (t - j); positivity
    have h1 : ∀ j, w j * g j τ = ENNReal.ofReal (S.rho ξ B t * (2 : ℝ) ^ (-(193 / 200) * (j : ℝ)) *
        ((2 : ℝ) ^ (-((j : ℝ) / 100)) * S.a ξ (t - j) * Real.exp (ξ * S.H 0 j (x τ) ω))) := fun j =>
      (ENNReal.ofReal_mul (by positivity)).symm
    simp_rw [h1]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hterm j]
    refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun j hj => ?_)
    have h2 := Arm.profile_le_rho hξ S B t (Finset.mem_Icc.1 hj).2
    have h3 : (2 : ℝ) ^ (-(1 - 1 / 40) * (j : ℝ)) = (2 : ℝ) ^ (-(193 / 200) * (j : ℝ)) * (2 : ℝ) ^ (-((j : ℝ) / 100)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    calc (2 : ℝ) ^ (-(1 - 1 / 40) * (j : ℝ)) * B (t - j) * Real.exp (ξ * S.H 0 j (x τ) ω)
        ≤ (2 : ℝ) ^ (-(1 - 1 / 40) * (j : ℝ)) * (S.rho ξ B t * S.a ξ (t - j)) * Real.exp (ξ * S.H 0 j (x τ) ω) := by gcongr
      _ = _ := by rw [h3]; ring
  refine hcost.trans (hle.trans ?_)
  rw [setLAverage_eq, hvol]
  refine (ENNReal.div_le_div_right hint _).trans (le_of_eq ?_)
  have h5 : (5 : ℝ≥0∞) ^ d = ENNReal.ofReal (5 ^ d) := by
    rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
  rw [h5, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ENNReal.mul_div_right_comm, ← ENNReal.ofReal_div_of_pos hba]
  congr 2
  ring

end NonposCharge.Proofs
