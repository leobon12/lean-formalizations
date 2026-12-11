import LBMHigherDim.GMC.Moments.ClockSmoothing

/-!
# The smoothing inequality for the clock, at the mollified levels (blueprint L1B, Theorem L1B.8, Step 1)

`IsGMCLimitOf.laplace_halfClockApprox_le`: with `Y_k(ω, b) = A^{2^{−k}}_{τ_{1/2}}[µ_ω](b)` under `P ⊗ P_0`,
`L_{j+4}(s) ≤ E[L_{j+1}(s κ e^{G − v/2})²]`, `G ~ N(0, v)`: the per-path comparison (`ClockSmoothing.lean`) integrated over
the path, the independence of the two rescaled pieces (`integral_pieceA_mul_pieceB`) and Fubini.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

section Assembly

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {β : ℝ} {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- `E_{P'^2 ⊗ N}[φ(a(w), x_0) φ(a(w), x_1)] = ∫ (E_{P'} φ(a(w), ·))² dN`. -/
theorem integral_pi_two_mul_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {N : Measure ℝ} [IsProbabilityMeasure N] {φ : ℝ × Ω' → ℝ} (hφ : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z)
    {a : ℝ → ℝ} (ha : Measurable a) (hφ1 : ∀ w ω, φ (a w, ω) ≤ 1) :
    ∫ p, φ (a p.2, p.1 0) * φ (a p.2, p.1 1) ∂((Measure.pi fun _ : Fin 2 => P').prod N) =
      ∫ w, (∫ ω, φ (a w, ω) ∂P') ^ 2 ∂N := by
  have hint : Integrable (fun p : (Fin 2 → Ω') × ℝ => φ (a p.2, p.1 0) * φ (a p.2, p.1 1))
      ((Measure.pi fun _ : Fin 2 => P').prod N) := by
    refine Integrable.mono' (integrable_const 1) ?_ (Eventually.of_forall fun p => ?_)
    · exact ((hφ.comp ((ha.comp measurable_snd).prodMk ((measurable_pi_apply 0).comp measurable_fst))).mul
        (hφ.comp ((ha.comp measurable_snd).prodMk ((measurable_pi_apply 1).comp measurable_fst)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ0 _) (hφ0 _))]
      exact mul_le_one₀ (hφ1 _ _) (hφ0 _) (hφ1 _ _)
  rw [integral_prod_symm _ hint]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have e : ∀ x : Fin 2 → Ω', φ (a w, x 0) * φ (a w, x 1) = ∏ i, φ (a w, x i) := fun x => by
    rw [Fin.prod_univ_two]
  simp only [e]
  rw [integral_fintype_prod_eq_prod (fun _ ω => φ (a w, ω)), Fin.prod_univ_two, sq]

/-- **Theorem L1B.8, Step 1 (annealed), at the mollified levels**: for `Y_k(ω, b) = A^{2^{−k}}_{τ_{1/2}}[µ_ω](b)` under
`P ⊗ P_0`, `L_{Y_{j+4}}(s) ≤ ∫ L_{Y_{j+1}}(s κ e^{w − v/2})² dN(0, v)(w)` for all `j`, `s ≥ 0`. -/
theorem IsGMCLimitOf.laplace_halfClockApprox_le (hd : 2 ≤ d) (hμ : IsGMCLimitOf P X β μ)
    (hX : IsLogCorrFamily P X C β) (hβ : 0 < β) (hlf : ∀ ω, IsLocallyFiniteMeasure (μ ω)) (hμm : Measurable μ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ v : ℝ≥0, 0 < v ∧ ∀ (j : ℕ) (s : ℝ), 0 ≤ s →
      laplace (P.prod (bm 0)) (fun q => halfClockApprox (μ q.1) (j + 4) q.2) s ≤
        ∫ w, laplace (P.prod (bm 0)) (fun q => halfClockApprox (μ q.1) (j + 1) q.2)
          (s * (κ * Real.exp (w - v / 2))) ^ 2 ∂(gaussianReal 0 v) := by
  obtain ⟨c₀, κ, hc₀, hκ, H⟩ := hμ.integral_exp_neg_halfClockApprox_le hX hlf hμm
  have hv0 : 0 ≤ β * Real.log 8 + c₀ := add_nonneg (mul_nonneg hβ.le (Real.log_nonneg (by norm_num))) hc₀
  have hvpos : 0 < (β * Real.log 8 + c₀).toNNReal := by
    have : 0 < Real.log 8 := Real.log_pos (by norm_num)
    exact Real.toNNReal_pos.2 (by positivity)
  refine ⟨κ, hκ, (β * Real.log 8 + c₀).toNNReal, hvpos, fun j s hs => ?_⟩
  set v : ℝ≥0 := (β * Real.log 8 + c₀).toNNReal with hv_def
  have hv : (v : ℝ) = β * Real.log 8 + c₀ := Real.coe_toNNReal _ hv0
  have hP : IsProbabilityMeasure P := (hX.field 1 one_pos le_rfl).isProbabilityMeasure
  have hYm : ∀ k, Measurable fun q : Ω × BrownianPath d => halfClockApprox (μ q.1) k q.2 :=
    fun k => measurable_halfClockApprox_family hμm hlf k
  have hY0 : ∀ k ω b, 0 ≤ halfClockApprox (μ ω) k b := fun k ω b => by
    haveI := hlf ω; exact halfClockApprox_nonneg _ _ _
  have ham : Measurable fun w : ℝ => s * (κ * Real.exp (w - v / 2)) :=
    measurable_const.mul (measurable_const.mul (Real.measurable_exp.comp (measurable_id.sub_const _)))
  have ha0 : ∀ w : ℝ, 0 ≤ s * (κ * Real.exp (w - v / 2)) := fun w =>
    mul_nonneg hs (mul_nonneg hκ.le (Real.exp_pos _).le)
  -- the integrand of the right side, jointly in `(b, p)`
  have hΨm : Measurable fun z : BrownianPath d × ((Fin 2 → Ω) × ℝ) =>
      Real.exp (-(s * (κ * Real.exp (z.2.2 - v / 2) * (halfClockApprox (μ (z.2.1 0)) (j + 1) (pieceA z.1) +
        halfClockApprox (μ (z.2.1 1)) (j + 1) (pieceB z.1))))) := by
    have h0 : Measurable fun z : BrownianPath d × ((Fin 2 → Ω) × ℝ) =>
        halfClockApprox (μ (z.2.1 0)) (j + 1) (pieceA z.1) :=
      (hYm (j + 1)).comp (f := fun z : BrownianPath d × ((Fin 2 → Ω) × ℝ) => (z.2.1 0, pieceA z.1))
        (((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_pieceA.comp measurable_fst))
    have h1 : Measurable fun z : BrownianPath d × ((Fin 2 → Ω) × ℝ) =>
        halfClockApprox (μ (z.2.1 1)) (j + 1) (pieceB z.1) :=
      (hYm (j + 1)).comp (f := fun z : BrownianPath d × ((Fin 2 → Ω) × ℝ) => (z.2.1 1, pieceB z.1))
        (((measurable_pi_apply 1).comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_pieceB.comp measurable_fst))
    exact Real.measurable_exp.comp ((measurable_const.mul ((measurable_const.mul (Real.measurable_exp.comp
      ((measurable_snd.comp measurable_snd).sub_const _))).mul (h0.add h1))).neg)
  have hΨint : Integrable (fun z : BrownianPath d × ((Fin 2 → Ω) × ℝ) =>
      Real.exp (-(s * (κ * Real.exp (z.2.2 - v / 2) * (halfClockApprox (μ (z.2.1 0)) (j + 1) (pieceA z.1) +
        halfClockApprox (μ (z.2.1 1)) (j + 1) (pieceB z.1))))))
      ((bm 0).prod ((Measure.pi fun _ : Fin 2 => P).prod (gaussianReal 0 v))) := by
    refine Integrable.mono' (integrable_const 1) hΨm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hs (mul_nonneg (mul_nonneg hκ.le (Real.exp_pos _).le) (add_nonneg (hY0 _ _ _) (hY0 _ _ _)))
  have hLint : Integrable (fun q : Ω × BrownianPath d => Real.exp (-(s * halfClockApprox (μ q.1) (j + 4) q.2)))
      (P.prod (bm 0)) :=
    integrable_exp_neg_of_nonneg (measurable_const.mul (hYm _)) fun q => mul_nonneg hs (hY0 _ _ _)
  -- Step 1: the left side as an iterated integral, path outside
  have hL : laplace (P.prod (bm 0)) (fun q => halfClockApprox (μ q.1) (j + 4) q.2) s =
      ∫ b, ∫ ω, Real.exp (-(s * halfClockApprox (μ ω) (j + 4) b)) ∂P ∂(bm 0) :=
    integral_prod_symm _ hLint
  -- Step 2: the per-path comparison
  have h2 : ∫ b, ∫ ω, Real.exp (-(s * halfClockApprox (μ ω) (j + 4) b)) ∂P ∂(bm 0) ≤
      ∫ b, ∫ p, Real.exp (-(s * (κ * Real.exp (p.2 - v / 2) * (halfClockApprox (μ (p.1 0)) (j + 1) (pieceA b) +
        halfClockApprox (μ (p.1 1)) (j + 1) (pieceB b))))) ∂((Measure.pi fun _ : Fin 2 => P).prod (gaussianReal 0 v))
        ∂(bm 0) :=
    integral_mono_ae hLint.integral_prod_right hΨint.integral_prod_left
      ((ae_goodPath hd).mono fun b hb => H b hb j s hs v hv)
  -- Step 3: Fubini
  have h3 := integral_integral_swap (μ := bm (0 : Euc d)) (ν := (Measure.pi fun _ : Fin 2 => P).prod (gaussianReal 0 v))
    (f := fun b p => Real.exp (-(s * (κ * Real.exp (p.2 - v / 2) * (halfClockApprox (μ (p.1 0)) (j + 1) (pieceA b) +
        halfClockApprox (μ (p.1 1)) (j + 1) (pieceB b)))))) hΨint
  -- Step 4: independence of the pieces, for each `p`
  set φ : ℝ × Ω → ℝ := fun z => ∫ b, Real.exp (-(z.1 * halfClockApprox (μ z.2) (j + 1) b)) ∂(bm 0) with hφ_def
  have h4 : ∀ p : (Fin 2 → Ω) × ℝ, ∫ b, Real.exp (-(s * (κ * Real.exp (p.2 - v / 2) *
      (halfClockApprox (μ (p.1 0)) (j + 1) (pieceA b) + halfClockApprox (μ (p.1 1)) (j + 1) (pieceB b))))) ∂(bm 0) =
      φ (s * (κ * Real.exp (p.2 - v / 2)), p.1 0) * φ (s * (κ * Real.exp (p.2 - v / 2)), p.1 1) := by
    intro p
    set c := s * (κ * Real.exp (p.2 - v / 2)) with hc
    have e : ∀ b, Real.exp (-(s * (κ * Real.exp (p.2 - v / 2) *
        (halfClockApprox (μ (p.1 0)) (j + 1) (pieceA b) + halfClockApprox (μ (p.1 1)) (j + 1) (pieceB b))))) =
        Real.exp (-(c * halfClockApprox (μ (p.1 0)) (j + 1) (pieceA b))) *
          Real.exp (-(c * halfClockApprox (μ (p.1 1)) (j + 1) (pieceB b))) := fun b => by
      rw [← Real.exp_add, hc]; ring_nf
    simp only [e]
    have hm : ∀ i : Fin 2, Measurable fun ω' => Real.exp (-(c * halfClockApprox (μ (p.1 i)) (j + 1) ω')) := fun i =>
      Real.measurable_exp.comp ((measurable_const.mul ((hYm (j + 1)).comp
        (measurable_const.prodMk measurable_id))).neg)
    exact integral_pieceA_mul_pieceB hd (hm 0) (hm 1) (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
      fun ω ω' t h hle => by rw [halfClockApprox_congr _ _ h hle]
  -- Step 5: the two copies
  have hφm : Measurable φ := by
    have hj : Measurable fun z : (ℝ × Ω) × BrownianPath d =>
        Real.exp (-(z.1.1 * halfClockApprox (μ z.1.2) (j + 1) z.2)) :=
      Real.measurable_exp.comp ((measurable_fst.comp measurable_fst).mul ((hYm (j + 1)).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).neg
    exact hj.stronglyMeasurable.integral_prod_right'.measurable
  have hφ0 : ∀ z, 0 ≤ φ z := fun z => integral_nonneg fun b => (Real.exp_pos _).le
  have hφ1 : ∀ w ω, φ (s * (κ * Real.exp (w - v / 2)), ω) ≤ 1 := by
    intro w ω
    calc φ (s * (κ * Real.exp (w - v / 2)), ω) ≤ ∫ _b, (1 : ℝ) ∂(bm (0 : Euc d)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun b => (Real.exp_pos _).le) (integrable_const 1)
            (Eventually.of_forall fun b => ?_)
          rw [Real.exp_le_one_iff, neg_nonpos]
          exact mul_nonneg (ha0 w) (hY0 _ _ _)
      _ = 1 := by simp
  have h5 := integral_pi_two_mul_eq (P' := P) (N := gaussianReal 0 v) hφm hφ0 ham hφ1
  have h6 : ∀ w, ∫ ω, φ (s * (κ * Real.exp (w - v / 2)), ω) ∂P =
      laplace (P.prod (bm 0)) (fun q => halfClockApprox (μ q.1) (j + 1) q.2) (s * (κ * Real.exp (w - v / 2))) := by
    intro w
    unfold laplace
    rw [integral_prod _ (integrable_exp_neg_of_nonneg
      (F := fun q : Ω × BrownianPath d => s * (κ * Real.exp (w - v / 2)) * halfClockApprox (μ q.1) (j + 1) q.2)
      (measurable_const.mul (hYm _)) fun q => mul_nonneg (ha0 w) (hY0 _ _ _))]
  rw [hL]
  refine h2.trans (le_of_eq ?_)
  rw [h3]
  simp only [h4]
  rw [h5]
  simp only [h6]

end Assembly

end LBMHigherDim
