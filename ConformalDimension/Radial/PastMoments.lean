import ConformalDimension.Radial.Moments

/-!
# Moments of `J_0` under `P₀` (blueprint B, proof of Lemma B2.4, negative range)

`lintegral_jInt_zero_rpow_lt_top`: `E₀ J_0^r < ∞` for `0 < r < 2a/ξ`.

Proof (no maxima of Brownian motion): `J_0 = Σ_j Y_j` with `Y_j = ∫_{(-j-1,-j]} e^{ξ w}` (`yPiece`);
for `w = B + a·`, `Y_j ≤ e^{-ξaj} e^{ξ B(-j)} Z(θ_{-j} B)`, `Z(B) = ∫_{(-1,0]} e^{ξ B}` (`zHat`, `yPiece_driftAdd_le`);
`(Σ_j x_j)^r ≤ C_ε^r Σ_j e^{rεj} x_j^r` (`tsum_rpow_le_weighted`); Hölder with conjugate exponents `(p, p')`, the Gaussian
moment `E e^{prξ B(-j)} = e^{p²r²ξ²j/2}` and the shift invariance of the Wiener law give
`E Y_j^r ≤ e^{-rξaj + p r²ξ²j/2} (E Z^{p'r})^{1/p'}` (`lintegral_yPiece_rpow_le`); `E Z^s < ∞` for every `s > 0`
(`lintegral_zHat_rpow_lt_top`, by Hölder against `1` on the probability measure `dv|_{(-1,0]}`). With
`η = rξ(a − rξ/2) > 0`, `p = 1 + η/(r²ξ²)`, `ε = η/(4r)` the series is geometric with ratio `e^{-η/4}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open HigherDimLQGMetric GMCTilings

variable {d : ℕ}

/-! ### The unit pieces of `J_0` -/

/-- `Z(B) = ∫_{(-1,0]} e^{ξ B(v)} dv` (as an extended nonnegative number). -/
noncomputable def zHat (ξ : ℝ) (B : C(ℝ, ℝ)) : ℝ≥0∞ := ∫⁻ v, ENNReal.ofReal (Real.exp (ξ * B v)) ∂unitPast

/-- `Y_j(w) = ∫_{(-j-1,-j]} e^{ξ w(v)} dv`. -/
noncomputable def yPiece (ξ : ℝ) (w : C(ℝ, ℝ)) (j : ℕ) : ℝ≥0∞ :=
  ∫⁻ v in Ioc (-(j : ℝ) - 1) (-(j : ℝ)), ENNReal.ofReal (Real.exp (ξ * w v))

theorem measurable_expEval_uncurry (ξ : ℝ) :
    Measurable fun p : C(ℝ, ℝ) × ℝ => ENNReal.ofReal (Real.exp (ξ * p.1 p.2)) := by
  have hc : Continuous fun p : C(ℝ, ℝ) × ℝ => Real.exp (ξ * p.1 p.2) := by fun_prop
  exact ENNReal.measurable_ofReal.comp hc.measurable

theorem measurable_zHat (ξ : ℝ) : Measurable (zHat ξ) :=
  (measurable_expEval_uncurry ξ).lintegral_prod_right'

theorem measurable_yPiece (ξ : ℝ) (j : ℕ) : Measurable fun w => yPiece ξ w j :=
  (measurable_expEval_uncurry ξ).lintegral_prod_right'

theorem iUnion_Ioc_neg_nat : ⋃ j : ℕ, Ioc (-(j : ℝ) - 1) (-(j : ℝ)) = Iic 0 := by
  ext v
  simp only [mem_iUnion, mem_Ioc, mem_Iic]
  constructor
  · rintro ⟨j, -, hj⟩
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  · intro hv
    refine ⟨⌊-v⌋₊, ?_, ?_⟩
    · have := Nat.lt_floor_add_one (-v)
      linarith
    · have := Nat.floor_le (show 0 ≤ -v by linarith)
      linarith

theorem pairwise_disjoint_Ioc_neg_nat :
    Pairwise (Function.onFun Disjoint fun j : ℕ => Ioc (-(j : ℝ) - 1) (-(j : ℝ))) := by
  intro i j hij
  refine Set.disjoint_left.2 fun v hvi hvj => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith [hvi.1, hvj.2]
  · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith [hvj.1, hvi.2]

/-- `∫_{(-∞,0]} e^{ξ w} = Σ_j Y_j(w)`. -/
theorem lintegral_Iic_eq_tsum_yPiece (ξ : ℝ) (w : C(ℝ, ℝ)) :
    ∫⁻ v in Iic 0, ENNReal.ofReal (Real.exp (ξ * w v)) = ∑' j, yPiece ξ w j := by
  rw [← iUnion_Ioc_neg_nat, lintegral_iUnion (fun _ => measurableSet_Ioc) pairwise_disjoint_Ioc_neg_nat]
  rfl

/-- On `Ω_good`, `J_0 = Σ_j Y_j`. -/
theorem ofReal_jInt_zero_eq_tsum {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) {ω : envSpace d} (hω : ω ∈ goodSet d a) :
    ENNReal.ofReal (jInt ξ ω 0) = ∑' j, yPiece ξ ω.1 j := by
  rw [jInt, ofReal_integral_eq_lintegral_ofReal (integrableOn_expPath_Iic hξ ha hω 0)
    (ae_of_all _ fun v => (Real.exp_pos _).le), lintegral_Iic_eq_tsum_yPiece]

/-- Translation of the unit piece. -/
theorem setLIntegral_Ioc_comp_add (g : ℝ → ℝ≥0∞) (j : ℝ) :
    ∫⁻ v in Ioc (-j - 1) (-j), g (v + j) = ∫⁻ u in Ioc (-1 : ℝ) 0, g u := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) j).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight j) g (Ioc (-1 : ℝ) 0)
  have hpre : (fun x => x + j) ⁻¹' Ioc (-1 : ℝ) 0 = Ioc (-j - 1) (-j) := by
    ext x
    simp only [mem_preimage, mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpre] at h
  exact h

/-- `Y_j(B + a·) ≤ e^{-ξaj} e^{ξ B(-j)} Z(θ_{-j} B)` (`a, ξ ≥ 0`). -/
theorem yPiece_driftAdd_le {ξ a : ℝ} (hξ : 0 ≤ ξ) (ha : 0 ≤ a) (B : C(ℝ, ℝ)) (j : ℕ) :
    yPiece ξ (driftAdd a B) j ≤ ENNReal.ofReal (Real.exp (-(ξ * a * j))) *
      ENNReal.ofReal (Real.exp (ξ * B (-(j : ℝ)))) * zHat ξ (pathShift (-(j : ℝ)) B) := by
  set K := ENNReal.ofReal (Real.exp (-(ξ * a * j))) * ENNReal.ofReal (Real.exp (ξ * B (-(j : ℝ))))
  have hpt : ∀ v ∈ Ioc (-(j : ℝ) - 1) (-(j : ℝ)), ENNReal.ofReal (Real.exp (ξ * driftAdd a B v)) ≤
      K * ENNReal.ofReal (Real.exp (ξ * pathShift (-(j : ℝ)) B (v + j))) := by
    intro v hv
    have hle : Real.exp (ξ * driftAdd a B v) ≤ Real.exp (-(ξ * a * j)) * Real.exp (ξ * B (-(j : ℝ))) *
        Real.exp (ξ * pathShift (-(j : ℝ)) B (v + j)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [driftAdd_apply, pathShift_apply', show -(j : ℝ) + (v + j) = v by ring]
      have h1 : a * v ≤ -(a * j) := by nlinarith [hv.2]
      nlinarith
    calc ENNReal.ofReal (Real.exp (ξ * driftAdd a B v))
        ≤ ENNReal.ofReal (Real.exp (-(ξ * a * j)) * Real.exp (ξ * B (-(j : ℝ))) *
            Real.exp (ξ * pathShift (-(j : ℝ)) B (v + j))) := ENNReal.ofReal_le_ofReal hle
      _ = K * ENNReal.ofReal (Real.exp (ξ * pathShift (-(j : ℝ)) B (v + j))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  have hm : Measurable fun v : ℝ => ENNReal.ofReal (Real.exp (ξ * pathShift (-(j : ℝ)) B (v + j))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ((pathShift (-(j : ℝ)) B).continuous.measurable.comp (measurable_id.add_const _))))
  calc yPiece ξ (driftAdd a B) j
      ≤ ∫⁻ v in Ioc (-(j : ℝ) - 1) (-(j : ℝ)),
          K * ENNReal.ofReal (Real.exp (ξ * pathShift (-(j : ℝ)) B (v + j))) := by
        exact setLIntegral_mono (measurable_const.mul hm) hpt
    _ = K * zHat ξ (pathShift (-(j : ℝ)) B) := by
        rw [lintegral_const_mul K hm]
        congr 1
        exact setLIntegral_Ioc_comp_add (fun u => ENNReal.ofReal (Real.exp (ξ * pathShift (-(j : ℝ)) B u))) j

/-! ### Elementary inequalities -/

/-- `(Σ_j x_j)^r ≤ (Σ_j e^{-εj})^r Σ_j e^{rεj} x_j^r` for `r > 0`. -/
theorem tsum_rpow_le_weighted (x : ℕ → ℝ≥0∞) {ε r : ℝ} (hr : 0 < r) :
    (∑' j, x j) ^ r ≤ (∑' j : ℕ, ENNReal.ofReal (Real.exp (-(ε * j)))) ^ r *
      ∑' j : ℕ, ENNReal.ofReal (Real.exp (r * ε * j)) * x j ^ r := by
  set S := ∑' j : ℕ, ENNReal.ofReal (Real.exp (r * ε * j)) * x j ^ r
  have hj : ∀ j : ℕ, x j ≤ ENNReal.ofReal (Real.exp (-(ε * j))) * S ^ r⁻¹ := by
    intro j
    have h1 : (ENNReal.ofReal (Real.exp (ε * j)) * x j) ^ r ≤ S := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hr.le,
        ← Real.exp_mul, show ε * j * r = r * ε * j by ring]
      exact ENNReal.le_tsum (f := fun j : ℕ => ENNReal.ofReal (Real.exp (r * ε * j)) * x j ^ r) j
    have h2 : ENNReal.ofReal (Real.exp (ε * j)) * x j ≤ S ^ r⁻¹ := by
      have := ENNReal.rpow_le_rpow h1 (inv_nonneg.2 hr.le)
      rwa [ENNReal.rpow_rpow_inv hr.ne'] at this
    calc x j = ENNReal.ofReal (Real.exp (-(ε * j))) * (ENNReal.ofReal (Real.exp (ε * j)) * x j) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
            Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-(ε * j))) * S ^ r⁻¹ := by gcongr
  calc (∑' j, x j) ^ r ≤ (∑' j : ℕ, ENNReal.ofReal (Real.exp (-(ε * j))) * S ^ r⁻¹) ^ r :=
        ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum hj) hr.le
    _ = (∑' j : ℕ, ENNReal.ofReal (Real.exp (-(ε * j)))) ^ r * S := by
        rw [ENNReal.tsum_mul_right, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.rpow_inv_rpow hr.ne']

/-- Jensen for `x ↦ x^p` (`p > 1`) on a probability measure, for lower integrals: `(∫⁻ f)^p ≤ ∫⁻ f^p`. -/
theorem lintegral_rpow_le_lintegral_rpow {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {f : α → ℝ≥0∞} (hf : AEMeasurable f ν) {p : ℝ} (hp : 1 < p) :
    (∫⁻ x, f x ∂ν) ^ p ≤ ∫⁻ x, f x ^ p ∂ν := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  have hp0 : 0 < p := by linarith
  have := ENNReal.rpow_le_rpow h hp0.le
  rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one] at this

/-! ### Moments of `Z` and of the pieces -/

/-- `E Z^s < ∞` for every `s > 0` (two-sided Wiener law). -/
theorem lintegral_zHat_rpow_lt_top (ξ : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ B, zHat ξ B ^ s ∂twoSidedWienerLaw < ∞ := by
  set s₁ := max s 2
  have hs₁ : 1 < s₁ := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  have hpt : ∀ B, zHat ξ B ^ s ≤ 1 + ∫⁻ v, ENNReal.ofReal (Real.exp (s₁ * ξ * B v)) ∂unitPast := by
    intro B
    rcases le_or_gt (zHat ξ B) 1 with h | h
    · exact (ENNReal.rpow_le_one h hs.le).trans le_self_add
    · refine le_trans ?_ le_add_self
      calc zHat ξ B ^ s ≤ zHat ξ B ^ s₁ := ENNReal.rpow_le_rpow_of_exponent_le h.le (le_max_left _ _)
        _ ≤ ∫⁻ v, ENNReal.ofReal (Real.exp (ξ * B v)) ^ s₁ ∂unitPast :=
            lintegral_rpow_le_lintegral_rpow
              ((measurable_expEval_uncurry ξ).comp (measurable_const.prodMk measurable_id)).aemeasurable hs₁
        _ = ∫⁻ v, ENNReal.ofReal (Real.exp (s₁ * ξ * B v)) ∂unitPast := by
            refine lintegral_congr fun v => ?_
            rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by linarith), ← Real.exp_mul]
            ring_nf
  have hmeas : Measurable (Function.uncurry fun (B : C(ℝ, ℝ)) (v : ℝ) =>
      ENNReal.ofReal (Real.exp (s₁ * ξ * B v))) := measurable_expEval_uncurry (s₁ * ξ)
  calc ∫⁻ B, zHat ξ B ^ s ∂twoSidedWienerLaw
      ≤ ∫⁻ B, (1 + ∫⁻ v, ENNReal.ofReal (Real.exp (s₁ * ξ * B v)) ∂unitPast) ∂twoSidedWienerLaw :=
        lintegral_mono hpt
    _ = 1 + ∫⁻ v, ∫⁻ B, ENNReal.ofReal (Real.exp (s₁ * ξ * B v)) ∂twoSidedWienerLaw ∂unitPast := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
          lintegral_lintegral_swap hmeas.aemeasurable]
    _ = 1 + ∫⁻ v, ENNReal.ofReal (Real.exp ((s₁ * ξ) ^ 2 * |v| / 2)) ∂unitPast := by
        simp_rw [lintegral_exp_twoSidedWienerLaw]
    _ ≤ 1 + ∫⁻ _v, ENNReal.ofReal (Real.exp ((s₁ * ξ) ^ 2 / 2)) ∂unitPast := by
        gcongr 1 + ?_
        refine setLIntegral_mono measurable_const fun v hv => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have hv1 : |v| ≤ 1 := abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
        have := sq_nonneg (s₁ * ξ)
        nlinarith
    _ < ∞ := by simp

/-- `E Y_j(B + a·)^r ≤ e^{-rξaj + p r²ξ² j/2} (E Z^{p' r})^{1/p'}` for conjugate exponents `(p, p')`. -/
theorem lintegral_yPiece_rpow_le {ξ a : ℝ} (hξ : 0 ≤ ξ) (ha : 0 ≤ a) {r p q : ℝ} (hr : 0 < r)
    (hpq : p.HolderConjugate q) (j : ℕ) :
    ∫⁻ B, yPiece ξ (driftAdd a B) j ^ r ∂twoSidedWienerLaw ≤
      ENNReal.ofReal (Real.exp (-(r * ξ * a * j) + p * r ^ 2 * ξ ^ 2 * j / 2)) *
        (∫⁻ B, zHat ξ B ^ (q * r) ∂twoSidedWienerLaw) ^ (1 / q) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  set F : C(ℝ, ℝ) → ℝ≥0∞ := fun B => ENNReal.ofReal (Real.exp (r * ξ * B (-(j : ℝ))))
  set G : C(ℝ, ℝ) → ℝ≥0∞ := fun B => zHat ξ (pathShift (-(j : ℝ)) B) ^ r
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (continuous_eval_const _).measurable))
  have hGm : Measurable G := ((measurable_zHat ξ).comp (Cone.measurable_pathShift _)).pow_const r
  have hpt : ∀ B, yPiece ξ (driftAdd a B) j ^ r ≤
      ENNReal.ofReal (Real.exp (-(r * ξ * a * j))) * (F B * G B) := by
    intro B
    refine (ENNReal.rpow_le_rpow (yPiece_driftAdd_le hξ ha B j) hr.le).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hr.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hr.le, ← Real.exp_mul, ← Real.exp_mul, mul_assoc]
    simp only [F, G]
    congr 3 <;> ring_nf
  -- Hölder
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq twoSidedWienerLaw hpq hFm.aemeasurable hGm.aemeasurable
  have hF : ∫⁻ B, F B ^ p ∂twoSidedWienerLaw = ENNReal.ofReal (Real.exp ((p * (r * ξ)) ^ 2 * j / 2)) := by
    have e : (fun B => F B ^ p) = fun B : C(ℝ, ℝ) => ENNReal.ofReal (Real.exp (p * (r * ξ) * B (-(j : ℝ)))) := by
      funext B
      simp only [F]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp.le, ← Real.exp_mul]
      ring_nf
    rw [e, lintegral_exp_twoSidedWienerLaw, abs_neg, Nat.abs_cast]
  have hG : ∫⁻ B, G B ^ q ∂twoSidedWienerLaw = ∫⁻ B, zHat ξ B ^ (q * r) ∂twoSidedWienerLaw := by
    have e : (fun B => G B ^ q) = (fun B => zHat ξ B ^ (q * r)) ∘ pathShift (-(j : ℝ)) := by
      funext B
      simp only [G, Function.comp_apply]
      rw [← ENNReal.rpow_mul, mul_comm r q]
    rw [e]
    have hmap := lintegral_map (μ := twoSidedWienerLaw) (f := fun B => zHat ξ B ^ (q * r))
      ((measurable_zHat ξ).pow_const _) (Cone.measurable_pathShift (-(j : ℝ)))
    rw [map_pathShift_twoSidedWienerLaw] at hmap
    exact hmap.symm
  have hF' : (∫⁻ B, F B ^ p ∂twoSidedWienerLaw) ^ (1 / p) =
      ENNReal.ofReal (Real.exp (p * r ^ 2 * ξ ^ 2 * j / 2)) := by
    rw [hF, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
    congr 2
    field_simp
  calc ∫⁻ B, yPiece ξ (driftAdd a B) j ^ r ∂twoSidedWienerLaw
      ≤ ∫⁻ B, ENNReal.ofReal (Real.exp (-(r * ξ * a * j))) * (F B * G B) ∂twoSidedWienerLaw := lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp (-(r * ξ * a * j))) * ∫⁻ B, (F * G) B ∂twoSidedWienerLaw :=
        lintegral_const_mul (f := fun B => F B * G B) _ (hFm.mul hGm)
    _ ≤ ENNReal.ofReal (Real.exp (-(r * ξ * a * j))) *
          ((∫⁻ B, F B ^ p ∂twoSidedWienerLaw) ^ (1 / p) * (∫⁻ B, G B ^ q ∂twoSidedWienerLaw) ^ (1 / q)) := by
        gcongr
    _ = ENNReal.ofReal (Real.exp (-(r * ξ * a * j) + p * r ^ 2 * ξ ^ 2 * j / 2)) *
          (∫⁻ B, zHat ξ B ^ (q * r) ∂twoSidedWienerLaw) ^ (1 / q) := by
        rw [hF', hG, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

/-! ### The negative range -/

/-- **Moments of `J_0`** (proof of Lemma B2.4, negative range): `E₀ J_0^r < ∞` for `0 < r < 2a/ξ`. -/
theorem lintegral_jInt_zero_rpow_lt_top {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (μG : Measure (DistRd d))
    [IsProbabilityMeasure μG] {r : ℝ} (hr : 0 < r) (hr' : r < 2 * a / ξ) :
    ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0 ^ r) ∂(envLaw₀ d a μG) < ∞ := by
  -- constants
  set η := r * ξ * (a - r * ξ / 2) with hη_def
  have hη : 0 < η := by
    have h1 : r * ξ < 2 * a := by rwa [lt_div_iff₀ hξ] at hr'
    have h2 : 0 < a - r * ξ / 2 := by linarith
    positivity
  set p := 1 + η / (r ^ 2 * ξ ^ 2) with hp_def
  have hp1 : 1 < p := by
    have : 0 < η / (r ^ 2 * ξ ^ 2) := by positivity
    linarith
  set q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  set ε := η / (4 * r) with hε_def
  set δ := η / 4 with hδ_def
  have hδ : 0 < δ := by positivity
  have hrate : ∀ j : ℕ, r * ε * j + (-(r * ξ * a * j) + p * r ^ 2 * ξ ^ 2 * j / 2) = -(δ * j) := by
    intro j
    have hr0 : r ≠ 0 := hr.ne'
    have hξ0 : ξ ≠ 0 := hξ.ne'
    simp only [hε_def, hδ_def, hp_def, hη_def]
    field_simp
    ring
  set M := (∫⁻ B, zHat ξ B ^ (q * r) ∂twoSidedWienerLaw) ^ (1 / q)
  have hM : M ≠ ∞ := by
    have hq := hpq.symm.pos
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (lintegral_zHat_rpow_lt_top ξ (by positivity : 0 < q * r)).ne
  set C := ∑' j : ℕ, ENNReal.ofReal (Real.exp (-(ε * j)))
  have hgeom : ∀ c : ℝ, 0 < c → ∑' j : ℕ, ENNReal.ofReal (Real.exp (-(c * j))) ≠ ∞ := by
    intro c hc
    have e : (fun j : ℕ => ENNReal.ofReal (Real.exp (-(c * j)))) = fun j => ENNReal.ofReal (Real.exp (-c)) ^ j := by
      funext j
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2
      ring
    rw [e, ENNReal.tsum_geometric]
    refine ENNReal.inv_ne_top.2 (tsub_pos_of_lt ?_).ne'
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (Real.exp_lt_one_iff.2 (by linarith))
  have hε : 0 < ε := by positivity
  have hC : C ^ r ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hr.le (hgeom ε hε)
  -- pathwise bound under `P₀`
  have hpt : ∀ᵐ ω ∂(envLaw₀ d a μG), ENNReal.ofReal (jInt ξ ω 0 ^ r) ≤
      C ^ r * ∑' j : ℕ, ENNReal.ofReal (Real.exp (r * ε * j)) * yPiece ξ ω.1 j ^ r := by
    filter_upwards [ae_goodSet a μG] with ω hω
    rw [← ENNReal.ofReal_rpow_of_nonneg (jInt_pos hξ ha hω 0).le hr.le, ofReal_jInt_zero_eq_tsum hξ ha hω]
    exact tsum_rpow_le_weighted _ hr
  have hmeasj : ∀ j : ℕ, Measurable fun ω : envSpace d =>
      ENNReal.ofReal (Real.exp (r * ε * j)) * yPiece ξ ω.1 j ^ r := fun j =>
    measurable_const.mul (((measurable_yPiece ξ j).comp measurable_fst).pow_const r)
  calc ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0 ^ r) ∂(envLaw₀ d a μG)
      ≤ ∫⁻ ω, C ^ r * ∑' j : ℕ, ENNReal.ofReal (Real.exp (r * ε * j)) * yPiece ξ ω.1 j ^ r
          ∂(envLaw₀ d a μG) := lintegral_mono_ae hpt
    _ = C ^ r * ∑' j : ℕ, ENNReal.ofReal (Real.exp (r * ε * j)) *
          ∫⁻ ω, yPiece ξ ω.1 j ^ r ∂(envLaw₀ d a μG) := by
        rw [lintegral_const_mul' _ _ hC, lintegral_tsum fun j => (hmeasj j).aemeasurable]
        congr 1
        refine tsum_congr fun j => ?_
        exact lintegral_const_mul' _ (fun ω : envSpace d => yPiece ξ ω.1 j ^ r) ENNReal.ofReal_ne_top
    _ = C ^ r * ∑' j : ℕ, ENNReal.ofReal (Real.exp (r * ε * j)) *
          ∫⁻ B, yPiece ξ (driftAdd a B) j ^ r ∂twoSidedWienerLaw := by
        congr 1
        refine tsum_congr fun j => ?_
        rw [lintegral_envLaw₀_fst (Φ := fun w => yPiece ξ w j ^ r) ((measurable_yPiece ξ j).pow_const r),
          wienerDriftLaw, lintegral_map ((measurable_yPiece ξ j).pow_const r) (measurable_driftAdd a)]
    _ ≤ C ^ r * ∑' j : ℕ, ENNReal.ofReal (Real.exp (r * ε * j)) *
          (ENNReal.ofReal (Real.exp (-(r * ξ * a * j) + p * r ^ 2 * ξ ^ 2 * j / 2)) * M) := by
        gcongr with j
        exact lintegral_yPiece_rpow_le hξ.le ha.le hr hpq j
    _ = C ^ r * (M * ∑' j : ℕ, ENNReal.ofReal (Real.exp (-(δ * j)))) := by
        congr 1
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun j => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hrate j, mul_comm]
    _ < ∞ := ENNReal.mul_lt_top hC.lt_top (ENNReal.mul_lt_top hM.lt_top (hgeom δ hδ).lt_top)

end ConformalDimension.Radial
