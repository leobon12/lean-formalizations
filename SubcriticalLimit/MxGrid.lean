import SubcriticalLimit.MxWn
import PositiveQMetric.Prelim.E21LocalMomentAll

/-! # For Lemma 2.2: the grid, and the uniform upper line `H_k ≤ q k + L` -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs
open scoped ENNReal NNReal RealInnerProductSpace

namespace SubcriticalLimit.Mx

variable {d : ℕ}

/-- a finite set which contains `κ e^{-n} ℤ^d ∩ {|x| ≤ ρ}` -/
def gridF (d : ℕ) (κ ρ : ℝ) (n : ℕ) : Finset (Space d) := by
  classical
  exact (Fintype.piFinset fun _ : Fin d => Finset.Icc (-⌈ρ * Real.exp n / κ⌉) ⌈ρ * Real.exp n / κ⌉).image
    fun m => WithLp.toLp 2 fun i => κ * Real.exp (-n) * m i

theorem mem_gridF {κ ρ : ℝ} {n : ℕ} {z : Space d} {m : Fin d → ℤ} (hm : ∀ i, |(m i : ℝ)| ≤ ⌈ρ * Real.exp n / κ⌉) (hz : ∀ i, z i = κ * Real.exp (-n) * m i) :
    z ∈ gridF d κ ρ n := by
  classical
  refine Finset.mem_image.2 ⟨m, Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_, ?_⟩
  · have h := abs_le.1 (hm i)
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · ext i; exact (hz i).symm

theorem mesh_subset {κ ρ : ℝ} (hκ : 0 < κ) {J : Set (Space d)} (hJ : ∀ x ∈ J, ‖x‖ ≤ ρ) (n : ℕ) : mesh κ n J ⊆ gridF d κ ρ n := by
  rintro z ⟨hz, m, hm⟩
  refine mem_gridF (fun i => ?_) hm
  have h1 := (HigherDimLFPP.DGZ.abs_apply_le_norm z i).trans (hJ z hz)
  have he : 0 < Real.exp (-(n : ℝ)) := Real.exp_pos _
  rw [hm i, abs_mul, abs_of_pos (by positivity : 0 < κ * Real.exp (-(n : ℝ))), Real.exp_neg] at h1
  refine le_trans ?_ (Int.le_ceil _)
  rw [le_div_iff₀ hκ]
  have he' := Real.exp_pos (n : ℝ)
  calc |(m i : ℝ)| * κ = κ * (Real.exp n)⁻¹ * |(m i : ℝ)| * Real.exp n := by field_simp
    _ ≤ _ := by gcongr

theorem card_gridF {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 ≤ ρ) (n : ℕ) : ((gridF d κ ρ n).card : ℝ) ≤ (2 * (ρ / κ) + 3) ^ d * Real.exp (d * n) := by
  classical
  have hx : 0 ≤ ρ * Real.exp n / κ := by positivity
  have hN : 0 ≤ ⌈ρ * Real.exp n / κ⌉ := Int.ceil_nonneg hx
  have h1 : (gridF d κ ρ n).card ≤ (2 * ⌈ρ * Real.exp n / κ⌉ + 1).toNat ^ d := by
    refine Finset.card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left (by omega) _
  have h2 : ((2 * ⌈ρ * Real.exp n / κ⌉ + 1).toNat : ℝ) ≤ (2 * (ρ / κ) + 3) * Real.exp n := by
    have e : (((2 * ⌈ρ * Real.exp n / κ⌉ + 1).toNat : ℤ) : ℝ) = 2 * (⌈ρ * Real.exp n / κ⌉ : ℝ) + 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
    rw [Int.cast_natCast] at e
    rw [e]
    have h3 := (Int.ceil_lt_add_one (ρ * Real.exp n / κ)).le
    have h4 : 1 ≤ Real.exp (n : ℝ) := Real.one_le_exp n.cast_nonneg
    calc 2 * (⌈ρ * Real.exp n / κ⌉ : ℝ) + 1 ≤ 2 * (ρ * Real.exp n / κ + 1) + 1 := by linarith
      _ = 2 * (ρ / κ) * Real.exp n + 3 := by ring
      _ ≤ 2 * (ρ / κ) * Real.exp n + 3 * Real.exp n := by linarith
      _ = _ := by ring
  calc ((gridF d κ ρ n).card : ℝ) ≤ ((2 * ⌈ρ * Real.exp n / κ⌉ + 1).toNat : ℝ) ^ d := by exact_mod_cast h1
    _ ≤ ((2 * (ρ / κ) + 3) * Real.exp n) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 d
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]

theorem exists_near {ρ : ℝ} {x : Space d} (hx : ‖x‖ ≤ ρ) (n : ℕ) : ∃ g ∈ gridF d 1 ρ n, x ∈ Metric.closedBall g (√(d : ℝ) * Real.exp (-n)) := by
  have he : 0 < Real.exp (-(n : ℝ)) := Real.exp_pos _
  have he1 : Real.exp (n : ℝ) * Real.exp (-(n : ℝ)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  let m : Fin d → ℤ := fun i => ⌊x i * Real.exp n⌋
  refine ⟨WithLp.toLp 2 fun i => 1 * Real.exp (-n) * m i, mem_gridF (m := m) (fun i => ?_) fun i => rfl, ?_⟩
  · have h1 := abs_le.1 ((HigherDimLFPP.DGZ.abs_apply_le_norm x i).trans hx)
    have he2 := Real.exp_pos (n : ℝ)
    rw [div_one, abs_le]
    constructor
    · have : -⌈ρ * Real.exp n⌉ ≤ m i := Int.le_floor.2 (by push_cast; nlinarith [Int.le_ceil (ρ * Real.exp n)])
      exact_mod_cast this
    · exact (Int.floor_le _).trans (le_trans (by nlinarith) (Int.le_ceil _))
  · rw [Metric.mem_closedBall, dist_eq_norm]
    refine HigherDimLFPP.Osc.norm_sub_le_of_mem_box he.le fun i => ?_
    change |x i - 1 * Real.exp (-n) * m i| ≤ _
    have h2 := Int.floor_le (x i * Real.exp n)
    have h3 := Int.lt_floor_add_one (x i * Real.exp n)
    have e : x i = Real.exp (-n) * (x i * Real.exp n) := by rw [mul_comm, mul_assoc, he1, mul_one]
    have e2 : x i - 1 * Real.exp (-n) * m i = Real.exp (-n) * (x i * Real.exp n - m i) := by rw [mul_sub, ← e]; ring
    rw [e2, abs_mul, abs_of_pos he, abs_of_nonneg (sub_nonneg.2 h2)]
    exact mul_le_of_le_one_right he.le (by linarith)

variable [NeZero d]

/-- `P[∃ x ∈ J, H_k(x) > q k + L] ≤ C e^{(d - q²/2) k} e^{-qL}` for every `q > 0` -/
theorem upper_line (K : NoiseKernel d) {q : ℝ} (hq : 0 < q) {ρ : ℝ} (hρ : 0 ≤ ρ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ), 1 ≤ k → ∀ L : ℝ,
      P.real {ω | ∃ x : Space d, ‖x‖ ≤ ρ ∧ q * k + L < Ht S k x ω} ≤ C * Real.exp ((d - q ^ 2 / 2) * k) * Real.exp (-q * L) := by
  obtain ⟨C, hC, h⟩ := sharp_field_enlarged_exp_sup K.2 (Real.sqrt_nonneg (d : ℝ)) hq
  refine ⟨(2 * (ρ / 1) + 3) ^ d * Real.exp C, by positivity, fun {Ω _ P} S k hk L => ?_⟩
  have := S.isProbabilityMeasure
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have ha : Real.exp (-(k : ℝ)) ≤ 1 := exp_neg_le_one hk0.le
  have hball : ∀ g : Space d, P.real {ω | ∃ x ∈ Metric.closedBall g (√(d : ℝ) * Real.exp (-k)), q * k + L < Ht S k x ω} ≤ Real.exp (-q * (q * k + L)) * Real.exp (C + q ^ 2 * k / 2) := fun g => by
    obtain ⟨hi, he⟩ := h S.whiteNoise (Real.exp_pos (-(k : ℝ))) ha le_rfl (Ht_isBandVersion S hk0.le) g
    rw [div_self (Real.exp_pos _).ne', Real.log_one, zero_add, mul_one, one_div, ← Real.exp_neg, neg_neg, Real.log_exp] at he
    refine (measureReal_mono (s₂ := {ω | q * k + L ≤ ⨆ z : Metric.closedBall g (√(d : ℝ) * Real.exp (-k)), Ht S k z ω}) ?_ (measure_ne_top _ _)).trans
      ((measure_ge_le_exp_mul_mgf (q * k + L) hq.le hi).trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le))
    rintro ω ⟨x, hx, hlt⟩
    have hb : BddAbove (range fun z : Metric.closedBall g (√(d : ℝ) * Real.exp (-k)) => Ht S k z ω) := by
      have : CompactSpace (Metric.closedBall g (√(d : ℝ) * Real.exp (-k))) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
      exact (isCompact_range ((continuous_Ht S hk0.le ω).comp continuous_subtype_val)).bddAbove
    exact hlt.le.trans (le_ciSup hb ⟨x, hx⟩)
  calc P.real {ω | ∃ x : Space d, ‖x‖ ≤ ρ ∧ q * k + L < Ht S k x ω}
      ≤ P.real (⋃ g ∈ gridF d 1 ρ k, {ω | ∃ x ∈ Metric.closedBall g (√(d : ℝ) * Real.exp (-k)), q * k + L < Ht S k x ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        rintro ω ⟨x, hx, hlt⟩
        obtain ⟨g, hg, hxg⟩ := exists_near hx k
        exact mem_iUnion₂.2 ⟨g, hg, x, hxg, hlt⟩
    _ ≤ ∑ g ∈ gridF d 1 ρ k, Real.exp (-q * (q * k + L)) * Real.exp (C + q ^ 2 * k / 2) :=
        (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun g _ => hball g)
    _ = (gridF d 1 ρ k).card * (Real.exp (-q * (q * k + L)) * Real.exp (C + q ^ 2 * k / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (ρ / 1) + 3) ^ d * Real.exp (d * k) * (Real.exp (-q * (q * k + L)) * Real.exp (C + q ^ 2 * k / 2)) := by
        gcongr; exact card_gridF one_pos hρ k
    _ = (2 * (ρ / 1) + 3) ^ d * (Real.exp (d * k) * Real.exp (-q * (q * k + L)) * Real.exp (C + q ^ 2 * k / 2)) := by ring
    _ = (2 * (ρ / 1) + 3) ^ d * (Real.exp C * Real.exp ((d - q ^ 2 / 2) * k) * Real.exp (-q * L)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ = _ := by ring

end SubcriticalLimit.Mx
