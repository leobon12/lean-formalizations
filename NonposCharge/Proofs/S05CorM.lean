import NonposCharge.Proofs.S05Mta
import PositiveQMetric.Prelim.E21SharpMoment

/-!
# Proposition 5.8 (`prop:core`), second part: the moments of `Y`

`1_{M_t = m} F ≤ λ F² + λ⁻¹ 1_{M_t = m}` in place of the inequality of Cauchy and Schwarz, with `λ` the square root of the tail.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S05Cor

open S05Mta

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- `sup |H_{0,m}|` on `[-R,R]^d`. -/
def supBox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (R : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |S.H 0 m z ω|

theorem supOn_le_supBox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {A : Set (Space d)} (hA : A.Nonempty) {R : ℝ}
    (hAR : ∀ x ∈ A, ∀ i, |x i| ≤ R) (m : ℕ) (ω : Ω) : supOn (fun x => |S.H 0 (m : ℝ) x ω|) A ≤ supBox S R m ω := by
  refine csSup_le (hA.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hbox : IsCompact (HigherDimLFPP.Osc.box (0 : Space d) R) := HigherDimLFPP.Osc.isCompact_box _ _
  have hbdd : BddAbove (range fun z : HigherDimLFPP.Osc.box (0 : Space d) R => |S.H 0 (m : ℝ) z ω|) := by
    refine ((hbox.image (S.continuous_H m.cast_nonneg ω).abs).bddAbove).mono ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨z, z.2, rfl⟩
  exact le_ciSup hbdd ⟨x, fun i => by simpa using hAR x hx i⟩

/-- (`eq:supH`) for a Setup. -/
theorem supBox_moment (K : NoiseKernel d) {R u : ℝ} (hR : 0 ≤ R) (hu : 0 < u) : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (m : ℕ),
      AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (u * supBox S R m ω))) P ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (u * supBox S R m ω)) ∂P ≤ ENNReal.ofReal (Real.exp (C * (m + 1))) := by
  obtain ⟨C, hC, h⟩ := sharp_field_exp_sup_abs K.2 hR hu
  refine ⟨C, hC, fun {Ω _ P} S m => ?_⟩
  have hb := S.band_le (s := 0) (t := m) m.cast_nonneg
  rw [neg_zero, Real.rpow_zero] at hb
  obtain ⟨hint, hle⟩ := h S.whiteNoise (scale_pos (-(m : ℝ))) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp)) hb 0
  refine ⟨hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal, ?_⟩
  change ∫⁻ ω, ENNReal.ofReal (Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |S.H 0 m z ω|)) ∂P ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal (hle.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hC.le)))
  have h1 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ)); linarith
  rw [one_div, Real.log_inv, Real.log_rpow two_pos]
  nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- The event `{M_t = m}` for one `m`: `F` has a second moment, `λ > 0` is arbitrary. -/
theorem piece {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Set Ω} {Y f : Ω → ℝ} {a e p lam : ℝ} (ha : 0 ≤ a) (hlam : 0 < lam)
    (hf : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (2 * f ω))) P)
    (hm : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * f ω)) ∂P ≤ ENNReal.ofReal e) (hA : P A ≤ ENNReal.ofReal p) (he : 0 ≤ e) (hp : 0 ≤ p)
    (hY : ∀ ω ∈ A, Y ω ≤ a * Real.exp (f ω)) :
    ∫⁻ ω in A, ENNReal.ofReal (Y ω) ∂P ≤ ENNReal.ofReal (lam * a ^ 2 * e + lam⁻¹ * p) := by
  have h1 : ∀ ω ∈ A, ENNReal.ofReal (Y ω) ≤ ENNReal.ofReal (lam * a ^ 2) * ENNReal.ofReal (Real.exp (2 * f ω)) + ENNReal.ofReal lam⁻¹ := fun ω hω => by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((hY ω hω).trans ?_)
    have e1 : Real.exp (2 * f ω) = Real.exp (f ω) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e1]
    set y := a * Real.exp (f ω) with hy
    have e2 : lam * a ^ 2 * Real.exp (f ω) ^ 2 = lam * y ^ 2 := by rw [hy]; ring
    rw [e2]
    have hy0 : 0 ≤ y := by positivity
    have h2 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam.ne'
    have h3 : 0 < lam⁻¹ := inv_pos.2 hlam
    nlinarith [mul_nonneg h3.le (sq_nonneg (lam * y - 1)), mul_nonneg hlam.le (sq_nonneg y)]
  refine (setLIntegral_mono_ae ((hf.const_mul _).add_const _).restrict (ae_of_all _ h1)).trans ?_
  rw [lintegral_add_right _ measurable_const, setLIntegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ lam * a ^ 2), ENNReal.ofReal_mul (by positivity : 0 ≤ lam⁻¹)]
  exact add_le_add (mul_le_mul' le_rfl ((setLIntegral_le_lintegral _ _).trans hm)) (mul_le_mul' le_rfl hA)

/-- **Proposition 5.8** (`prop:core`), the moments, for every constant `c₁` and every `m₀`. -/
theorem core_moments (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (G : Geometry d) (K₀ : ℝ) {P₀ : Polynomial ℝ}
    (hP₀ : IsRoutePoly d P₀) : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ C₀ : ℝ, C₂ ≤ C₀ → ∀ (c₁ : ℝ) (m₀ : ℕ) (u : ℝ), 0 < u → ∃ C : ℝ, 0 < C ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ)
          (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ), IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ,
          ∫⁻ ω in {ω | X.depth ⟨G, C₀, P₀, m₀, B⟩ t ω < ⊤}, ENNReal.ofReal (X.coreY ⟨G, C₀, P₀, m₀, B⟩ c₁ t ω ^ u) ∂P ≤
            ENNReal.ofReal C := by
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  obtain ⟨_, _, hC'⟩ := good_depth_tail hd R
  obtain ⟨C₂, hC₂, htail⟩ := hC' K hR ξ hξ hq G K₀ P₀ hP₀
  refine ⟨C₂, hC₂, fun C₀ hC₀ c₁ m₀ u hu => ?_⟩
  obtain ⟨c, C, hc, hC, ht'⟩ := htail C₀ hC₀
  obtain ⟨N, hN⟩ := exists_geo_bound G
  obtain ⟨E, hE, hsup⟩ := supBox_moment K (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (by positivity : 0 < 2 * (u * ξ))
  -- the tail of `M_t = n + 1`, for all `n`
  set A : ℝ := C + Real.exp (c * (2 * (m₀ : ℝ) ^ 2)) with hA
  have hA0 : 0 < A := by positivity
  set g : ℕ → ℝ := fun n => Real.exp (-(c / 2) * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) with hg
  have hg0 : ∀ n, 0 < g n := fun n => Real.exp_pos _
  have hgg : ∀ n : ℕ, Real.exp (-c * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) = g n * g n := fun n => by
    simp only [hg]; rw [← Real.exp_add]; congr 1; ring
  set a : ℕ → ℝ := fun m => Real.exp (u * (|c₁| * m)) with ha
  -- the bound of the term `n + 1`
  set τ : ℕ → ℝ := fun n => g n * a (n + 1) ^ 2 * Real.exp (E * ((n + 1 : ℕ) + 1)) + (g n)⁻¹ * (A * (g n * g n)) with hτ
  have hτ0 : ∀ n, 0 ≤ τ n := fun n => by have := hg0 n; positivity
  have hτs : Summable τ := by
    have h1 := (summable_exp_log (half_pos hc) (Real.exp E) (2 * u * |c₁| + E)).add (summable_exp_log (half_pos hc) A 0)
    refine h1.congr fun n => ?_
    have e1 : a (n + 1) ^ 2 * Real.exp (E * ((n + 1 : ℕ) + 1)) = Real.exp ((2 * u * |c₁| + E) * (n + 1)) * Real.exp E := by
      simp only [ha]; rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    have e2 : (g n)⁻¹ * (A * (g n * g n)) = A * g n := by have := (hg0 n).ne'; field_simp
    simp only [hτ]
    rw [mul_assoc (g n), e1, e2, zero_mul, Real.exp_zero, one_mul]
    simp only [hg]; ring
  refine ⟨(1 * a 0 ^ 2 * Real.exp (E * ((0 : ℕ) + 1)) + 1⁻¹ * 1) + ∑' n, τ n, add_pos_of_pos_of_nonneg (by positivity) (tsum_nonneg hτ0),
    fun {Ω _ P S} X Θ B hB t ht => ?_⟩
  have := S.isProbabilityMeasure
  set D : DepthParam d := ⟨G, C₀, P₀, m₀, B⟩ with hD
  have hlog : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ)); linarith
  have hY : ∀ (m : ℕ), ∀ ω ∈ {ω | X.depth D t ω = m}, X.coreY D c₁ t ω ^ u ≤ a m * Real.exp (u * ξ * supBox S N m ω) := fun m ω hω => by
    have h1 : X.coreY D c₁ t ω = (2 : ℝ) ^ (c₁ * (m : ℝ)) * Real.exp (ξ * supOn (fun x => |S.H 0 (m : ℝ) x ω|) G.dom) := by
      unfold MeshPoints.coreY; rw [show X.depth D t ω = m from hω]; rfl
    have h2 := supOn_le_supBox S G.isConnected_dom.nonempty (fun x hx => hN x (dom_sub_domPlus G hx)) m ω
    rw [h1, Real.rpow_def_of_pos two_pos, ← Real.exp_add, ← Real.exp_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : Real.log 2 * (c₁ * m) ≤ |c₁| * m := by
      have h4 : Real.log 2 * c₁ ≤ |c₁| := by
        calc _ ≤ Real.log 2 * |c₁| := mul_le_mul_of_nonneg_left (le_abs_self _) (Real.log_nonneg one_le_two)
          _ ≤ 1 * |c₁| := mul_le_mul_of_nonneg_right hlog (abs_nonneg _)
          _ = _ := one_mul _
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h4 m.cast_nonneg
    have h5 := mul_le_mul_of_nonneg_left h2 hξ.le
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h3 h5) hu.le]
  have hF : ∀ m : ℕ, AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (2 * (u * ξ * supBox S N m ω)))) P ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * (u * ξ * supBox S N m ω))) ∂P ≤ ENNReal.ofReal (Real.exp (E * (m + 1))) := fun m => by
    simpa only [mul_assoc] using hsup S m
  have hprob : ∀ n : ℕ, P {ω | X.depth D t ω = ((n + 1 : ℕ) : ℕ∞)} ≤ ENNReal.ofReal (A * (g n * g n)) := fun n => by
    rw [← hgg]
    have hpos := Real.exp_pos (-c * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2))
    by_cases hn : m₀ ≤ n
    · by_cases hnt : (n : ℝ≥0) ≤ t
      · refine (measure_mono fun ω hω => ?_).trans ((ht' m₀ X Θ B hB t ht n hn hnt).1.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (by rw [hA]; linarith [Real.exp_pos (c * (2 * (m₀ : ℝ) ^ 2))]) hpos.le)))
        intro hle
        rw [show X.depth D t ω = ((n + 1 : ℕ) : ℕ∞) from hω] at hle
        exact absurd (by exact_mod_cast hle : n + 1 ≤ n) (Nat.not_succ_le_self n)
      · have he : {ω | X.depth D t ω = ((n + 1 : ℕ) : ℕ∞)} = ∅ := eq_empty_of_forall_notMem fun ω hω => by
          have hω' : X.depth D t ω = ((n + 1 : ℕ) : ℕ∞) := hω
          obtain ⟨m, hm, -, hmt⟩ := X.depth_mem D t ω (by rw [hω']; exact ENat.natCast_lt_top _)
          have e : m = n + 1 := by rw [hω'] at hm; exact_mod_cast hm.symm
          subst e
          exact hnt ((Nat.cast_le.2 (Nat.le_succ n)).trans hmt)
        rw [he, measure_empty]; exact zero_le
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ((one_le_tail hc (not_le.1 hn).le).trans (mul_le_mul_of_nonneg_right (by rw [hA]; linarith) hpos.le))
  have hsub : {ω | X.depth D t ω < ⊤} ⊆ {ω | X.depth D t ω = ((0 : ℕ) : ℕ∞)} ∪ ⋃ n : ℕ, {ω | X.depth D t ω = ((n + 1 : ℕ) : ℕ∞)} := fun ω hω => by
    obtain ⟨m, hm, -, -⟩ := X.depth_mem D t ω hω
    rcases m with _ | n
    · exact Or.inl hm
    · exact Or.inr (mem_iUnion.2 ⟨n, hm⟩)
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (tsum_nonneg hτ0), ENNReal.ofReal_tsum_of_nonneg hτ0 hτs]
  refine add_le_add ?_ ((lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum fun n => ?_))
  · exact piece (Real.exp_pos _).le one_pos (hF 0).1 (hF 0).2 (prob_le_one.trans_eq ENNReal.ofReal_one.symm) (Real.exp_pos _).le zero_le_one (hY 0)
  · exact piece (Real.exp_pos _).le (hg0 n) (hF (n + 1)).1 (hF (n + 1)).2 (hprob n) (Real.exp_pos _).le (by have := hg0 n; positivity) (hY (n + 1))

end NonposCharge.Proofs.S05Cor
