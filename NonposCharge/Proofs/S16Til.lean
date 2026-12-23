import NonposCharge.Defs.S16
import NonposCharge.Proofs.S16TilBase

/-!
# Lemma 16.18 (`lem:tilt2`): tilting by two points

The measures have finite support, so all integrals over `ν₁`, `ν₂` are finite sums, and the inequality is proved for each pair `(x,y)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- `exp{-b f(u) - ½ b² t log 2}`. -/
def tiltW (b t : ℝ) (f : C(Space d, ℝ)) (u : Space d) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-b * f u - 1 / 2 * b ^ 2 * t * Real.log 2))

/-- `M_t(ν)` as a function of the field. -/
def tiltM (b t : ℝ) (ν : Measure (Space d)) (f : C(Space d, ℝ)) : ℝ≥0∞ := ∫⁻ u, tiltW b t f u ∂ν

theorem measurable_tiltW (b t : ℝ) (u : Space d) : Measurable fun f : C(Space d, ℝ) => tiltW b t f u :=
  ((((ContinuousMap.measurable_iff_eval.1 measurable_id u).const_mul (-b)).sub_const _).exp).ennreal_ofReal

theorem restrict_finsupp {ν : Measure (Space d)} {F : Finset (Space d)} (hF : ν (F : Set (Space d))ᶜ = 0) :
    ν.restrict (F : Set (Space d)) = ν := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hF)

theorem lintegral_finsupp {ν : Measure (Space d)} {F : Finset (Space d)} (hF : ν (F : Set (Space d))ᶜ = 0) (g : Space d → ℝ≥0∞) :
    ∫⁻ x, g x ∂ν = ∑ x ∈ F, g x * ν {x} := by
  rw [← lintegral_finset, restrict_finsupp hF]

theorem measurable_tiltM (b t : ℝ) {ν : Measure (Space d)} {F : Finset (Space d)} (hF : ν (F : Set (Space d))ᶜ = 0) :
    Measurable (tiltM b t ν) := by
  have : tiltM b t ν = fun f => ∑ x ∈ F, tiltW b t f x * ν {x} := funext fun f => lintegral_finsupp hF _
  rw [this]
  exact Finset.measurable_sum _ fun x _ => (measurable_tiltW b t x).mul_const _

theorem integrable_exp_finsupp {ν : Measure (Space d)} [IsProbabilityMeasure ν] {F : Finset (Space d)} (hF : ν (F : Set (Space d))ᶜ = 0)
    (b : ℝ) (f : C(Space d, ℝ)) : Integrable (fun u => Real.exp (-b * f u)) ν := by
  have h : IntegrableOn (fun u => Real.exp (-b * f u)) (F : Set (Space d)) ν :=
    (Real.continuous_exp.comp (continuous_const.mul f.continuous)).continuousOn.integrableOn_compact F.finite_toSet.isCompact
  rwa [IntegrableOn, restrict_finsupp hF] at h

theorem tiltM_eq {ν : Measure (Space d)} [IsProbabilityMeasure ν] {F : Finset (Space d)} (hF : ν (F : Set (Space d))ᶜ = 0) (b t : ℝ)
    (f : C(Space d, ℝ)) :
    tiltM b t ν f = ENNReal.ofReal (Real.exp (-(1 / 2 * b ^ 2 * t * Real.log 2)) * ∫ u, Real.exp (-b * f u) ∂ν) := by
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((integrable_exp_finsupp hF b f).const_mul _)
    (ae_of_all _ fun u => by positivity)]
  refine lintegral_congr fun u => ?_
  rw [tiltW, ← Real.exp_add]; congr 2; ring

theorem tiltM_pos {ν : Measure (Space d)} [IsProbabilityMeasure ν] {F : Finset (Space d)} (hF : ν (F : Set (Space d))ᶜ = 0) (b t : ℝ)
    (f : C(Space d, ℝ)) : tiltM b t ν f ≠ 0 ∧ tiltM b t ν f ≠ ∞ := by
  rw [tiltM_eq hF]
  exact ⟨(ENNReal.ofReal_pos.2 (mul_pos (Real.exp_pos _) (integral_exp_pos (integrable_exp_finsupp hF b f)))).ne', ENNReal.ofReal_ne_top⟩

/-- An integral over `ν̂` as a finite sum. -/
theorem lintegral_tilted_finsupp {ν : Measure (Space d)} [IsProbabilityMeasure ν] {F : Finset (Space d)} (hF : ν (F : Set (Space d))ᶜ = 0)
    (b t : ℝ) (f : C(Space d, ℝ)) (g : Space d → ℝ≥0∞) :
    ∫⁻ x, g x ∂(ν.tilted fun u => -b * f u) = ∑ x ∈ F, ν {x} * (tiltW b t f x * (tiltM b t ν f)⁻¹ * g x) := by
  rw [lintegral_tilted, lintegral_finsupp hF]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hI := integral_exp_pos (integrable_exp_finsupp hF b f)
  have hc := Real.exp_pos (-(1 / 2 * b ^ 2 * t * Real.log 2))
  have h : ENNReal.ofReal (Real.exp (-b * f x) / ∫ u, Real.exp (-b * f u) ∂ν) = tiltW b t f x * (tiltM b t ν f)⁻¹ := by
    rw [tiltM_eq hF, tiltW, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (mul_pos hc hI), sub_eq_add_neg, Real.exp_add,
      mul_comm (Real.exp (-b * f x)), mul_div_mul_left _ _ hc.ne']
  rw [h, mul_comm]

section
variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The vector of `-b H_{0,t}(x) - b H_{s,t}(y)`. -/
def tiltV (K : NoiseKernel d) (b s t : ℝ) (x y : Space d) : WhiteNoiseIndex d := (-b) • bandKer K 0 t x + (-b) • bandKer K s t y

theorem W_tiltV (S : Setup K P) (b : ℝ) {s t : ℝ} (ht : 0 ≤ t) (hst : s ≤ t) (x y : Space d) :
    S.W (tiltV K b s t x y) =ᵐ[P] fun ω => -b * S.H 0 t x ω + -b * S.H s t y ω := by
  have h := S.whiteNoise.sum_smul_ae ![bandKer K 0 t x, bandKer K s t y] ![-b, -b]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  filter_upwards [h, (S.band_le ht).ae_eq x, (S.band_le hst).ae_eq y] with ω h1 h2 h3
  rw [h2, h3]; exact h1

theorem sharp_eq_bandC (S : Setup K P) (t : ℝ≥0) (ω : Ω) : S.sharp t ω = S.bandC 0 t ω :=
  ContinuousMap.ext fun x => (S.bandC_apply t.coe_nonneg ω x).symm

theorem insertedB_eq (S : Setup K P) (b : ℝ) (t : ℝ≥0) (x y : Space d) (ω : Ω) :
    S.insertedB b t x y ω = S.bandC 0 t ω + shiftB K (tiltV K b 0 t x y) 0 t := by
  refine ContinuousMap.ext fun z => ?_
  change S.H 0 t z ω - b * S.bandCov 0 t z x - b * S.bandCov 0 t z y = S.bandC 0 t ω z + ⟪tiltV K b 0 t x y, bandKer K 0 t z⟫
  rw [S.bandC_apply t.coe_nonneg, tiltV, inner_add_left, inner_smul_left, inner_smul_left, S.bandCov_eq_inner t.coe_nonneg, S.bandCov_eq_inner t.coe_nonneg,
    real_inner_comm (bandKer K 0 t z) (bandKer K 0 t x), real_inner_comm (bandKer K 0 t z) (bandKer K 0 t y)]
  simp only [conj_trivial]; ring

theorem norm_tiltV_sq (S : Setup K P) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) (x y : Space d) :
    ‖tiltV K b 0 t x y‖ ^ 2 = 2 * b ^ 2 * t * Real.log 2 + 2 * b ^ 2 * S.bandCov 0 t x y := by
  have hx := bandCov_self S ht x
  have hy := bandCov_self S ht y
  rw [S.bandCov_eq_inner ht] at hx hy
  rw [tiltV, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
  simp only [inner_smul_left, inner_smul_right, conj_trivial]
  rw [hx, hy, real_inner_comm (bandKer K 0 t x) (bandKer K 0 t y), S.bandCov_eq_inner ht]
  ring

/-- The masses increase under the shift, `b ≥ 0`. -/
theorem tiltM_le_insertedB (S : Setup K P) {b : ℝ} (t : ℝ≥0) (ν : Measure (Space d)) (x y : Space d) (ω : Ω) :
    S.massM b t ν ω ≤ tiltM b t ν (S.insertedB b t x y ω) := by
  refine lintegral_mono fun u => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  change _ ≤ -b * (S.H 0 t u ω - b * S.bandCov 0 t u x - b * S.bandCov 0 t u y) - _
  have h1 := mul_nonneg (sq_nonneg b) (bandCov_nonneg' S t.coe_nonneg u x)
  have h2 := mul_nonneg (sq_nonneg b) (bandCov_nonneg' S t.coe_nonneg u y)
  linarith

/-- The inequality for one pair of points. -/
theorem tilt_pair (S : Setup K P) {b C₀ : ℝ} (t : ℝ≥0) {ν₁ ν₂ : Measure (Space d)} {K₁ K₂ : Finset (Space d)}
    (h₁ : ν₁ (K₁ : Set (Space d))ᶜ = 0) (h₂ : ν₂ (K₂ : Set (Space d))ᶜ = 0) {x y : Space d} (hC : S.bandCov 0 t x y ≤ C₀)
    {F : C(Space d, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, tiltW b t (S.sharp t ω) x * tiltW b t (S.sharp t ω) y *
        (F (S.sharp t ω) * (tiltM b t ν₁ (S.sharp t ω) * tiltM b t ν₂ (S.sharp t ω))⁻¹) ∂P ≤
      ENNReal.ofReal (Real.exp (b ^ 2 * C₀)) * ∫⁻ ω, F (S.insertedB b t x y ω) / (S.massM b t ν₁ ω * S.massM b t ν₂ ω) ∂P := by
  set v := tiltV K b 0 t x y with hv
  let G : C(Space d, ℝ) × C(Space d, ℝ) → ℝ≥0∞ := fun q => F q.1 * (tiltM b t ν₁ q.1 * tiltM b t ν₂ q.1)⁻¹
  have hG : Measurable G := (hF.mul ((measurable_tiltM b t h₁).mul (measurable_tiltM b t h₂)).inv).comp measurable_fst
  have h := lintegral_tilt_band S v (s := 0) (t := t) (s' := 0) (t' := t) t.coe_nonneg t.coe_nonneg hG
  calc _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (b ^ 2 * S.bandCov 0 t x y)) *
          (ENNReal.ofReal (Real.exp (S.W v ω - ‖v‖ ^ 2 / 2)) * G (S.bandC 0 t ω, S.bandC 0 t ω)) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [W_tiltV S b t.coe_nonneg t.coe_nonneg x y] with ω hω
        rw [← sharp_eq_bandC]
        refine Eq.trans ?_ (mul_assoc _ _ _)
        refine congrArg₂ (· * ·) ?_ rfl
        rw [tiltW, tiltW, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add,
          hω, norm_tiltV_sq S b t.coe_nonneg]
        congr 2
        simp only [Setup.sharp_apply]; ring
    _ = ENNReal.ofReal (Real.exp (b ^ 2 * S.bandCov 0 t x y)) *
          ∫⁻ ω, G (S.insertedB b t x y ω, S.insertedB b t x y ω) ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h]
        simp only [insertedB_eq, hv]
    _ ≤ _ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hC (sq_nonneg b)))) (lintegral_mono fun ω => ?_)
        rw [div_eq_mul_inv]
        exact mul_le_mul' le_rfl (ENNReal.inv_le_inv.2 (mul_le_mul' (tiltM_le_insertedB S t ν₁ x y ω) (tiltM_le_insertedB S t ν₂ x y ω)))

end

/-- **Lemma 16.18** (`lem:tilt2`), tilting by two points. -/
theorem two_point_tilting_general [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {b : ℝ} (hb : 0 ≤ b) {δ₀ : ℝ} (hδ : 0 < δ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (ν₁ ν₂ : Measure (Space d)) [IsProbabilityMeasure ν₁]
      [IsProbabilityMeasure ν₂] (K₁ K₂ : Finset (Space d)), ν₁ (K₁ : Set (Space d))ᶜ = 0 → ν₂ (K₂ : Set (Space d))ᶜ = 0 →
      (∀ x ∈ K₁, ∀ y ∈ K₂, δ₀ ≤ ‖x - y‖) → ∀ F : C(Space d, ℝ) → Space d → Space d → ℝ≥0∞, (∀ x ∈ K₁, ∀ y ∈ K₂, Measurable fun f => F f x y) →
        ∫⁻ ω, ∫⁻ x, ∫⁻ y, F (S.sharp t ω) x y ∂(ν₂.tilted fun u => -b * S.H 0 t u ω) ∂(ν₁.tilted fun u => -b * S.H 0 t u ω) ∂P ≤
          ENNReal.ofReal C * ∫⁻ x, ∫⁻ y, ∫⁻ ω, F (S.insertedB b t x y ω) x y / (S.massM b t ν₁ ω * S.massM b t ν₂ ω) ∂P ∂ν₂ ∂ν₁ := by
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  refine ⟨Real.exp (b ^ 2 * (Real.log (2 * R) + |Real.log δ₀|)), Real.exp_pos _,
    fun {Ω _ P} S t ν₁ ν₂ _ _ K₁ K₂ h₁ h₂ hdist F hF => ?_⟩
  set C : ℝ≥0∞ := ENNReal.ofReal (Real.exp (b ^ 2 * (Real.log (2 * R) + |Real.log δ₀|))) with hC
  let T : Space d → Space d → Ω → ℝ≥0∞ := fun x y ω => tiltW b t (S.sharp t ω) x * tiltW b t (S.sharp t ω) y *
    (F (S.sharp t ω) x y * (tiltM b t ν₁ (S.sharp t ω) * tiltM b t ν₂ (S.sharp t ω))⁻¹)
  have hT : ∀ x ∈ K₁, ∀ y ∈ K₂, Measurable (T x y) := fun x hx y hy =>
    (((measurable_tiltW b t x).mul (measurable_tiltW b t y)).mul ((hF x hx y hy).mul
      ((measurable_tiltM b t h₁).mul (measurable_tiltM b t h₂)).inv)).comp (S.measurable_sharp t)
  have e : ∀ ω, ∫⁻ x, ∫⁻ y, F (S.sharp t ω) x y ∂(ν₂.tilted fun u => -b * S.H 0 t u ω) ∂(ν₁.tilted fun u => -b * S.H 0 t u ω) =
      ∑ x ∈ K₁, ∑ y ∈ K₂, ν₁ {x} * ν₂ {y} * T x y ω := fun ω => by
    have h1 := lintegral_tilted_finsupp h₁ b t (S.sharp t ω)
    have h2 := lintegral_tilted_finsupp h₂ b t (S.sharp t ω)
    simp only [Setup.sharp_apply] at h1 h2
    rw [h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [h2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hp := tiltM_pos h₁ b t (S.sharp t ω)
    simp only [T]
    rw [ENNReal.mul_inv (Or.inl hp.1) (Or.inl hp.2)]
    ring
  calc _ = ∑ x ∈ K₁, ∑ y ∈ K₂, ν₁ {x} * ν₂ {y} * ∫⁻ ω, T x y ω ∂P := by
        rw [lintegral_congr e, lintegral_finsetSum _ fun x hx => Finset.measurable_sum _ fun y hy => (hT x hx y hy).const_mul _]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [lintegral_finsetSum _ fun y hy => (hT x hx y hy).const_mul _]
        exact Finset.sum_congr rfl fun y hy => lintegral_const_mul _ (hT x hx y hy)
    _ ≤ ∑ x ∈ K₁, ∑ y ∈ K₂, ν₁ {x} * ν₂ {y} *
          (C * ∫⁻ ω, F (S.insertedB b t x y ω) x y / (S.massM b t ν₁ ω * S.massM b t ν₂ ω) ∂P) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => mul_le_mul' le_rfl
          (tilt_pair S t h₁ h₂ (bandCov_le_of_dist hR S hδ le_rfl t.coe_nonneg (hdist x hx y hy)) (hF x hx y hy))
    _ = _ := by
        rw [lintegral_finsupp h₁, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [lintegral_finsupp h₂, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring

end NonposCharge.Proofs
