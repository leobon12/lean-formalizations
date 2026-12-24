import AlmostSureLFPP.SkelC1
import AlmostSureLFPP.SkelC2
import AlmostSureLFPP.NzrHeat

/-!
# C3 (`d = 2`), part 2: kernels near the heat kernel, on cubes `Q_R`

`close_heat`: `κ_k` and the heat kernel give fields which differ by more than `η` somewhere on `Q_R` with probability `≤ C R² 4^v e^{-cη²(k+1)²}` at every depth `v ≥ 0`: the cube is covered by `≤ 100·R²·4^v` cells of size `2^{-v}`.
`small_large`, `small_bdd`: the bound is small for `k ≥ v`, `v` large, and for `v ≤ V`, `k` large.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Pfb

/-- a finite set of centres: every point of `Q_R` is in a cell of size `2^{-v}` -/
theorem exists_cover {v R : ℝ} (hv : 0 ≤ v) (hR : 1 ≤ R) : ∃ A : Finset (Space 2), (A.card : ℝ) ≤ 100 * (4 : ℝ) ^ v * R ^ 2 ∧ ∀ x ∈ cbox (0 : Space 2) R, ∃ y ∈ A, x ∈ cbox y (dep v).1 := by
  classical
  set r : ℝ := (2 : ℝ) ^ v with hr
  have hr1 : 1 ≤ r := Real.one_le_rpow one_le_two hv
  have hdr : (dep v).1 = r⁻¹ := by change (2 : ℝ) ^ (-v) = _; rw [Real.rpow_neg two_pos.le]
  have hRr : 1 ≤ R * r := one_le_mul_of_one_le_of_one_le hR hr1
  let n : ℤ := ⌈R * r⌉
  have hn : (n : ℝ) < R * r + 1 := Int.ceil_lt_add_one _
  have hn0 : 0 ≤ n := Int.ceil_nonneg (by linarith)
  let g : (Fin 2 → ℤ) → Space 2 := fun k => WithLp.toLp 2 fun i => (k i : ℝ) * r⁻¹
  refine ⟨(Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-n) n).image g, ?_, fun x hx => ?_⟩
  · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    have h1 : (((n + 1 - -n).toNat : ℕ) : ℝ) = 2 * n + 1 := by
      have : (((n + 1 - -n).toNat : ℕ) : ℤ) = 2 * n + 1 := by rw [Int.toNat_of_nonneg (by linarith)]; ring
      exact_mod_cast this
    have h2 : (4 : ℝ) ^ v = r ^ 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le, mul_comm, Real.rpow_mul two_pos.le, ← hr]; norm_num
    push_cast
    rw [h1, h2]
    have h3 : (0 : ℝ) ≤ n := by exact_mod_cast hn0
    have h4 : 2 * (n : ℝ) + 1 ≤ 10 * (R * r) := by linarith
    calc (2 * (n : ℝ) + 1) ^ 2 ≤ (10 * (R * r)) ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
      _ = _ := by ring
  · refine ⟨g fun i => ⌊x i * r⌋, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => ?_), fun i => ?_⟩
    · have h1 := abs_le.1 (by simpa using hx i : |x i| ≤ R)
      have h0 : 0 < r := by linarith
      rw [Finset.mem_Icc]
      constructor
      · refine Int.le_floor.2 ?_
        push_cast
        have := Int.le_ceil (R * r)
        nlinarith [h1.1]
      · refine Int.floor_le_iff.2 ?_
        have := Int.le_ceil (R * r)
        change x i * r < (n : ℝ) + 1
        nlinarith [h1.2]
    · have h0 : 0 < r := by linarith
      change |x i - (⌊x i * r⌋ : ℝ) * r⁻¹| ≤ _
      rw [hdr]
      have e : x i - (⌊x i * r⌋ : ℝ) * r⁻¹ = (x i * r - ⌊x i * r⌋) * r⁻¹ := by field_simp
      rw [e, abs_mul, abs_of_pos (inv_pos.2 h0)]
      refine mul_le_of_le_one_left (inv_pos.2 h0).le ?_
      rw [abs_of_nonneg (sub_nonneg.2 (Int.floor_le _))]
      linarith [Int.lt_floor_add_one (x i * r)]

/-- the bound for the probability -/
def bnd (c C η v : ℝ) (k : ℕ) : ℝ := 100 * (4 : ℝ) ^ v * (C * Real.exp (-(c * η ^ 2 * (k + 1) ^ 2)))

theorem close_heat {κ : ℕ → Mollifier 2} (hκ : NearHeat κ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (X : Scale → Ω → C(Space 2, ℝ)),
    IsNormalizedLGF h P → IsHeatConvolution P h X → ∀ (k : ℕ) (R η v : ℝ), 1 ≤ R → 0 < η → 0 ≤ v →
      P {ω | ¬ ∀ x ∈ cbox (0 : Space 2) R, |mollifiedField (κ k) (dep v) (h ω) x - X (dep v) ω x| ≤ η} ≤ ENNReal.ofReal (bnd c (R ^ 2 * C) η v k) := by
  obtain ⟨c, C, hc, hC, H⟩ := hκ.cell
  refine ⟨c, C, hc, hC, fun P _ h X hh hX k R η v hR hη hv => ?_⟩
  obtain ⟨A, hA, hcov⟩ := exists_cover hv hR
  have h1 : {ω | ¬ ∀ x ∈ cbox (0 : Space 2) R, |mollifiedField (κ k) (dep v) (h ω) x - X (dep v) ω x| ≤ η} ⊆ ⋃ y ∈ A, {ω | ∃ x ∈ cbox y (dep v).1, η < |mollify (κ k) (dep v) (h ω) x - X (dep v) ω x|} := fun ω hω => by
    simp only [mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨x, hx, hxη⟩ := hω
    obtain ⟨y, hy, hxy⟩ := hcov x hx
    exact mem_iUnion₂.2 ⟨y, hy, x, hxy, hxη⟩
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun y _ => H k η hη P h X hh hX (dep v) y).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hA (by positivity)).trans (le_of_eq ?_))
  rw [bnd]; ring

theorem bnd_anti {c C η : ℝ} (hc : 0 < c) (hC : 0 < C) {v w : ℝ} (hv : v ≤ w) {k n : ℕ} (hk : n ≤ k) : bnd c C η v k ≤ bnd c C η w n := by
  have h1 : (n : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h2 : (4 : ℝ) ^ v ≤ 4 ^ w := Real.rpow_le_rpow_of_exponent_le (by norm_num) hv
  have h3 : ((n : ℝ) + 1) ^ 2 ≤ (k + 1) ^ 2 := by gcongr
  have h4 : Real.exp (-(c * η ^ 2 * (k + 1) ^ 2)) ≤ Real.exp (-(c * η ^ 2 * (n + 1) ^ 2)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h3 (by positivity)))
  unfold bnd
  gcongr

theorem tendsto_bnd {c C η : ℝ} (hc : 0 < c) (hη : 0 < η) (V : ℝ) : Tendsto (fun n : ℕ => bnd c C η (V + n) n) atTop (𝓝 0) := by
  set a : ℝ := c * η ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (a * n - Real.log 4)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop ha0))
  have h2 : Tendsto (fun n : ℕ => 100 * (4 : ℝ) ^ V * |C| * Real.exp (-((n : ℝ) * (a * n - Real.log 4)))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (100 * (4 : ℝ) ^ V * |C|)
  refine squeeze_zero_norm (fun n => ?_) h2
  have h4 : (4 : ℝ) ^ (V + n) = 4 ^ V * Real.exp (n * Real.log 4) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4) (n : ℝ), mul_comm (Real.log 4)]
  have h5 : Real.exp (-(a * ((n : ℝ) + 1) ^ 2)) ≤ Real.exp (-(a * (n : ℝ) ^ 2)) := by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ ha0.le))
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith
  have h6 : Real.exp (-((n : ℝ) * (a * n - Real.log 4))) = Real.exp (n * Real.log 4) * Real.exp (-(a * (n : ℝ) ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
  rw [bnd, Real.norm_eq_abs, abs_mul, abs_mul C, abs_of_pos (by positivity : (0 : ℝ) < 100 * 4 ^ (V + n)), abs_of_pos (Real.exp_pos _), h4, h6]
  calc _ ≤ 100 * (4 ^ V * Real.exp (n * Real.log 4)) * (|C| * Real.exp (-(a * (n : ℝ) ^ 2))) := by gcongr
    _ = _ := by ring

/-- `k ≥ v`, `v` large -/
theorem small_large {c C η q : ℝ} (hc : 0 < c) (hC : 0 < C) (hη : 0 < η) (hq : 0 < q) : ∃ V : ℝ, 0 ≤ V ∧ ∀ v ≥ V, ∀ k : ℕ, v ≤ k → bnd c C η v k ≤ q := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_bnd (C := C) hc hη 1).eventually (ge_mem_nhds hq))
  refine ⟨N, N.cast_nonneg, fun v hv k hk => ?_⟩
  have h0 : 0 ≤ v := N.cast_nonneg.trans hv
  refine (bnd_anti hc hC (w := 1 + (⌊v⌋₊ : ℕ)) ?_ ?_).trans (hN ⌊v⌋₊ (Nat.le_floor hv))
  · linarith [Nat.lt_floor_add_one v]
  · exact Nat.floor_le_of_le hk

/-- `v ≤ V`, `k` large -/
theorem small_bdd {c C η q : ℝ} (hc : 0 < c) (hC : 0 < C) (hη : 0 < η) (hq : 0 < q) (V : ℝ) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ v ≤ V, bnd c C η v k ≤ q := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_bnd (C := C) hc hη V).eventually (ge_mem_nhds hq))
  exact ⟨N, fun k hk v hv => (bnd_anti hc hC (by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]) hk).trans (hN N le_rfl)⟩

end AlmostSureLFPP.Pfb
