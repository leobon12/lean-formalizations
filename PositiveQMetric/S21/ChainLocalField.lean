import PositiveQMetric.S21.ChainVersions
import PositiveQMetric.S21.VisitedEndpoint
import PositiveQMetric.S15.CoreField

/-!
# SV-21.3: core versions from S15's local-field hypotheses

`S21ChainCoreVersionInputs` from S15's intrinsic hypotheses for the chain: a Polish
local-field representation `F k` of the normalized local metric on the chain
annulus `U_k = (cbox c (64 r_k) \ obox c (r_k)) ∩ K_{0,R}` (measurable for the local σ-algebra, with a
jointly lower semicontinuous evaluation), the colored block inequality, locality of
the unit ratios, and the uniform extended core moment; the measurable versions of
the cores are S15's `exists_local_core_version`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- **Core versions from S15's local-field hypotheses.** -/
theorem s21_versionInputs_of_localField (p : Parameters) (E : Rule p) {C ε δ₀ ρ pH : ℝ}
    {ℓ : ℕ} {M : ℝ≥0∞} (hρ : 0 < ρ)
    {S : Type} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space p.d → Space p.d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space p.d × Space p.d) => ev q.1 q.2.1 q.2.2))
    (h : ∀ R : ℝ, 0 < R → ∀ c : Space p.d,
      ∃ (localSigma : ℕ → MeasurableSpace (Distribution p.d)) (color : ℕ → Fin ℓ)
        (F : ℕ → Distribution p.d → S),
        (∀ i, localSigma i ≤ (inferInstance : MeasurableSpace (Distribution p.d))) ∧
        (∀ (I : Finset ℕ) (cl : Fin ℓ) (G : ℕ → Distribution p.d → ℝ≥0∞),
          (∀ i ∈ I.filter (fun i => color i = cl), Measurable[localSigma i] (G i)) →
          (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = cl), G i ω ∂normLGFLaw p.d) ≤
            ∏ i ∈ I.filter (fun i => color i = cl),
              (∫⁻ ω, (G i ω) ^ pH ∂normLGFLaw p.d) ^ (1 / pH)) ∧
        (∀ k, Measurable[localSigma k] (F k)) ∧
        (∀ k, ∀ᵐ g ∂normLGFLaw p.d,
          ∀ x ∈ (HigherDimLFPP.DGZ.cbox c (64 * (ρ * R / 128 * 64⁻¹ ^ k)) \
          HigherDimLFPP.DGZ.obox c (ρ * R / 128 * 64⁻¹ ^ k)) ∩
              cappedConstraint (0 : Space p.d) R,
          ∀ y ∈ (HigherDimLFPP.DGZ.cbox c (64 * (ρ * R / 128 * 64⁻¹ ^ k)) \
          HigherDimLFPP.DGZ.obox c (ρ * R / 128 * 64⁻¹ ^ k)) ∩
              cappedConstraint (0 : Space p.d) R,
            ev (F k g) x y = ENNReal.ofReal (Real.exp (-p.ξ.1 *
              sphereAvg g (ρ * R / 128 * 64⁻¹ ^ k) c)) *
              S15.localRho (E g).toExtMetric ((HigherDimLFPP.DGZ.cbox c (64 * (ρ * R / 128 * 64⁻¹ ^ k)) \
          HigherDimLFPP.DGZ.obox c (ρ * R / 128 * 64⁻¹ ^ k)) ∩
                cappedConstraint (0 : Space p.d) R) x y) ∧
        (∀ k, ∃ X : Distribution p.d → ℝ, Measurable[localSigma k] X ∧
          X =ᵐ[normLGFLaw p.d] fun ω => Real.log (s21ChainRn (s21Unit p) ρ R c k ω) + Real.log 2) ∧
        (∀ k, ∫⁻ g, (ENNReal.ofReal (s21ChainRn (s21Unit p) ρ R c k g) *
          (s21ChainCore (E g).toExtMetric (cappedConstraint (0 : Space p.d) R) c (ρ * R / 128) ε C
            (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k + ENNReal.ofReal δ₀)) ^
              (pH * (ℓ : ℝ) * 3 + 1) ∂normLGFLaw p.d ≤ M)) :
    S21ChainCoreVersionInputs p E C ε δ₀ ρ ℓ pH M := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have := (s21_normLGFLaw_isLGFPlusCont hd2).1
  intro R hR c
  obtain ⟨localSigma, color, F, hS, hblock, hF, hloc, hlV, hmom⟩ := h R hR c
  have hr : ∀ k : ℕ, 0 < ρ * R / 128 * 64⁻¹ ^ k := fun k => by positivity
  have hK : ∀ k : ℕ, IsCompact ((HigherDimLFPP.DGZ.cbox c (64 * (ρ * R / 128 * 64⁻¹ ^ k)) \
          HigherDimLFPP.DGZ.obox c (ρ * R / 128 * 64⁻¹ ^ k)) ∩
      cappedConstraint (0 : Space p.d) R) := fun k =>
    (s21_cappedConstraint_isCompact R).inter_left
      ((HigherDimLFPP.DGZ.isClosed_cbox _ _).sdiff (HigherDimLFPP.DGZ.isOpen_obox _ _))
  choose Yhat hYm hYeq using fun k => S15.exists_local_core_version (normLGFLaw p.d) localSigma k
    (hS k) ev hev (fun g => (E g).toExtMetric) (fun g => sphereAvg g (ρ * R / 128 * 64⁻¹ ^ k) c)
    p.ξ.1 (hK k) (HigherDimLFPP.DGZ.isClosed_cbox c (ρ * R / 128 * 64⁻¹ ^ k))
    (HigherDimLFPP.DGZ.isOpen_obox c (64 * (ρ * R / 128 * 64⁻¹ ^ k))) (ε / C)
    (|ρ * R / 128 * 64⁻¹ ^ k| ^ (p.ξ.1 * Q p))
    (Real.rpow_pos_of_pos (abs_pos.mpr (hr k).ne') _) (F k) (hF k) (hloc k)
  have hYeq' : ∀ k, Yhat k =ᵐ[normLGFLaw p.d] fun g => s21ChainCore (E g).toExtMetric
      (cappedConstraint (0 : Space p.d) R) c (ρ * R / 128) ε C
      (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k := fun k => by
    filter_upwards [hYeq k] with g hg
    rw [hg]
    rfl
  refine ⟨localSigma, color, Yhat, hS, hblock, hYm, hYeq', hlV, fun k => ?_⟩
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hmom k)
  filter_upwards [hYeq' k] with g hg
  rw [hg]

/-- **The extended core moment from a retained core** (S15's `hdom`/`hret` form) and
the Gaussian moments of the unit ratio, by Cauchy–Schwarz. -/
theorem s21_ext_moment_of_retained (p : Parameters) {ρ R δ₀ q : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hq : 0 ≤ q) (c : Space p.d) (k : ℕ) {Y Yret : Distribution p.d → ℝ≥0∞}
    (hY : AEMeasurable Y (normLGFLaw p.d)) (hdom : ∀ᵐ g ∂normLGFLaw p.d, Y g ≤ Yret g)
    {M' : ℝ≥0∞} (hret : ∫⁻ g, (Yret g + ENNReal.ofReal δ₀) ^ (2 * q) ∂normLGFLaw p.d ≤ M') :
    ∫⁻ g, (ENNReal.ofReal (s21ChainRn (s21Unit p) ρ R c k g) * (Y g + ENNReal.ofReal δ₀)) ^ q
        ∂normLGFLaw p.d ≤
      ENNReal.ofReal (Real.exp (2 * q * (p.ξ.1 * Q p * Real.log 64) +
        max (Real.log 64 + s21VarK p) 0 * (2 * q * p.ξ.1) ^ 2 / 2)) ^ (1 / (2 : ℝ)) *
        M' ^ (1 / (2 : ℝ)) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  set μ := normLGFLaw p.d
  set V := max (Real.log 64 + s21VarK p) 0 with hV
  set r₁ := ρ * R / 128 * 64⁻¹ ^ k with hr₁
  set r₂ := ρ * R / 128 * 64⁻¹ ^ (k + 1) with hr₂
  have h1 : 0 < r₁ := by positivity
  have h2 : 0 < r₂ := by positivity
  have h12 : r₁ = 64 * r₂ := by rw [hr₁, hr₂, pow_succ]; ring
  set X : Distribution p.d → ℝ := fun h => sphereAvg h r₁ c - sphereAvg h r₂ c with hX
  obtain ⟨hgauss0, hmean0⟩ := hnorm.1.hasGaussianLaw_sphereAvg_sub hd2 h1 h2 c c
  have hgauss : HasGaussianLaw X μ := hgauss0
  have hmean : μ[X] = 0 := hmean0
  have hvar : Var[X; μ] ≤ V := by
    have := ((s21VarK_spec p) hnorm.1 h1 h2 c c).2 (by rw [h12]; linarith)
    have hlog : Real.log (r₁ / r₂) = Real.log 64 := by
      rw [h12, mul_div_assoc, div_self h2.ne', mul_one]
    rw [hlog, sub_self, norm_zero, zero_div, Real.log_zero, max_self, mul_zero, add_zero] at this
    exact this.trans (le_max_left _ _)
  have hmomX := s21_gaussian_lintegral_exp hgauss hmean hvar (2 * q * p.ξ.1)
  set F : Distribution p.d → ℝ≥0∞ := fun g => ENNReal.ofReal (s21ChainRn (s21Unit p) ρ R c k g) ^ q
  set G : Distribution p.d → ℝ≥0∞ := fun g => (Y g + ENNReal.ofReal δ₀) ^ q
  have hFm : AEMeasurable F μ :=
    ((ENNReal.measurable_ofReal.comp (s21_chainRn_measurable p ρ R c k)).pow_const q).aemeasurable
  have hGm : AEMeasurable G μ := (hY.add aemeasurable_const).pow_const q
  have hsplit : ∀ g, (ENNReal.ofReal (s21ChainRn (s21Unit p) ρ R c k g) * (Y g + ENNReal.ofReal δ₀)) ^ q =
      (F * G) g := fun g => ENNReal.mul_rpow_of_nonneg _ _ hq
  simp_rw [hsplit]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hFm hGm).trans ?_
  gcongr
  · -- the Gaussian factor
    have hpt : ∀ g, F g ^ (2 : ℝ) = ENNReal.ofReal (Real.exp (2 * q * (p.ξ.1 * Q p * Real.log 64))) *
        ENNReal.ofReal (Real.exp (2 * q * p.ξ.1 * X g)) := by
      intro g
      have hRpos : 0 < s21ChainRn (s21Unit p) ρ R c k g :=
        div_pos (s21Unit_pos p h1 c g) (s21Unit_pos p h2 c g)
      simp only [F]
      rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg hRpos.le (by positivity),
        Real.rpow_def_of_pos hRpos, s21_log_chainRn p hρ hR c k g, ← ENNReal.ofReal_mul
        (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      simp only [hX]; ring
    simp_rw [hpt]
    rw [lintegral_const_mul _ (by
      exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (((measurable_sphereAvg_left r₁ c).sub (measurable_sphereAvg_left r₂ c)).const_mul _))))]
    calc ENNReal.ofReal (Real.exp (2 * q * (p.ξ.1 * Q p * Real.log 64))) *
          ∫⁻ g, ENNReal.ofReal (Real.exp (2 * q * p.ξ.1 * X g)) ∂μ
        ≤ ENNReal.ofReal (Real.exp (2 * q * (p.ξ.1 * Q p * Real.log 64))) *
          ENNReal.ofReal (Real.exp (V * (2 * q * p.ξ.1) ^ 2 / 2)) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  · -- the core factor
    refine le_trans (lintegral_mono_ae ?_) hret
    filter_upwards [hdom] with g hg
    simp only [G]
    rw [← ENNReal.rpow_mul, mul_comm q 2]
    gcongr

/-- **Core versions and the extended moment from S15's intrinsic hypotheses**
(local field, locality, retained cores with moments), the Gaussian unit-ratio moments
being proved. -/
theorem s21_versionInputs_of_retained (p : Parameters) (E : Rule p) {C ε δ₀ ρ pH : ℝ}
    {ℓ : ℕ} {M' : ℝ≥0∞} (hρ : 0 < ρ) (hpH : 0 < pH)
    {S : Type} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space p.d → Space p.d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space p.d × Space p.d) => ev q.1 q.2.1 q.2.2))
    (h : ∀ R : ℝ, 0 < R → ∀ c : Space p.d,
      ∃ (localSigma : ℕ → MeasurableSpace (Distribution p.d)) (color : ℕ → Fin ℓ)
        (F : ℕ → Distribution p.d → S) (Yret : ℕ → Distribution p.d → ℝ≥0∞),
        (∀ i, localSigma i ≤ (inferInstance : MeasurableSpace (Distribution p.d))) ∧
        (∀ (I : Finset ℕ) (cl : Fin ℓ) (G : ℕ → Distribution p.d → ℝ≥0∞),
          (∀ i ∈ I.filter (fun i => color i = cl), Measurable[localSigma i] (G i)) →
          (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = cl), G i ω ∂normLGFLaw p.d) ≤
            ∏ i ∈ I.filter (fun i => color i = cl),
              (∫⁻ ω, (G i ω) ^ pH ∂normLGFLaw p.d) ^ (1 / pH)) ∧
        (∀ k, Measurable[localSigma k] (F k)) ∧
        (∀ k, ∀ᵐ g ∂normLGFLaw p.d,
          ∀ x ∈ (HigherDimLFPP.DGZ.cbox c (64 * (ρ * R / 128 * 64⁻¹ ^ k)) \
          HigherDimLFPP.DGZ.obox c (ρ * R / 128 * 64⁻¹ ^ k)) ∩
              cappedConstraint (0 : Space p.d) R,
          ∀ y ∈ (HigherDimLFPP.DGZ.cbox c (64 * (ρ * R / 128 * 64⁻¹ ^ k)) \
          HigherDimLFPP.DGZ.obox c (ρ * R / 128 * 64⁻¹ ^ k)) ∩
              cappedConstraint (0 : Space p.d) R,
            ev (F k g) x y = ENNReal.ofReal (Real.exp (-p.ξ.1 *
              sphereAvg g (ρ * R / 128 * 64⁻¹ ^ k) c)) *
              S15.localRho (E g).toExtMetric ((HigherDimLFPP.DGZ.cbox c (64 * (ρ * R / 128 * 64⁻¹ ^ k)) \
          HigherDimLFPP.DGZ.obox c (ρ * R / 128 * 64⁻¹ ^ k)) ∩
                cappedConstraint (0 : Space p.d) R) x y) ∧
        (∀ k, ∃ X : Distribution p.d → ℝ, Measurable[localSigma k] X ∧
          X =ᵐ[normLGFLaw p.d] fun ω => Real.log (s21ChainRn (s21Unit p) ρ R c k ω) + Real.log 2) ∧
        (∀ k, ∀ᵐ g ∂normLGFLaw p.d, s21ChainCore (E g).toExtMetric
          (cappedConstraint (0 : Space p.d) R) c (ρ * R / 128) ε C
          (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k ≤ Yret k g) ∧
        (∀ k, ∫⁻ g, (Yret k g + ENNReal.ofReal δ₀) ^ (2 * (pH * (ℓ : ℝ) * 3 + 1))
          ∂normLGFLaw p.d ≤ M')) :
    S21ChainCoreVersionInputs p E C ε δ₀ ρ ℓ pH
      (ENNReal.ofReal (Real.exp (2 * (pH * (ℓ : ℝ) * 3 + 1) * (p.ξ.1 * Q p * Real.log 64) +
        max (Real.log 64 + s21VarK p) 0 * (2 * (pH * (ℓ : ℝ) * 3 + 1) * p.ξ.1) ^ 2 / 2)) ^
          (1 / (2 : ℝ)) * M' ^ (1 / (2 : ℝ))) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have := (s21_normLGFLaw_isLGFPlusCont hd2).1
  intro R hR c
  obtain ⟨localSigma, color, F, Yret, hS, hblock, hF, hloc, hlV, hdom, hret⟩ := h R hR c
  have hr : ∀ k : ℕ, 0 < ρ * R / 128 * 64⁻¹ ^ k := fun k => by positivity
  have hK : ∀ k : ℕ, IsCompact ((HigherDimLFPP.DGZ.cbox c (64 * (ρ * R / 128 * 64⁻¹ ^ k)) \
          HigherDimLFPP.DGZ.obox c (ρ * R / 128 * 64⁻¹ ^ k)) ∩
      cappedConstraint (0 : Space p.d) R) := fun k =>
    (s21_cappedConstraint_isCompact R).inter_left
      ((HigherDimLFPP.DGZ.isClosed_cbox _ _).sdiff (HigherDimLFPP.DGZ.isOpen_obox _ _))
  choose Yhat hYm hYeq using fun k => S15.exists_local_core_version (normLGFLaw p.d) localSigma k
    (hS k) ev hev (fun g => (E g).toExtMetric) (fun g => sphereAvg g (ρ * R / 128 * 64⁻¹ ^ k) c)
    p.ξ.1 (hK k) (HigherDimLFPP.DGZ.isClosed_cbox c (ρ * R / 128 * 64⁻¹ ^ k))
    (HigherDimLFPP.DGZ.isOpen_obox c (64 * (ρ * R / 128 * 64⁻¹ ^ k))) (ε / C)
    (|ρ * R / 128 * 64⁻¹ ^ k| ^ (p.ξ.1 * Q p))
    (Real.rpow_pos_of_pos (abs_pos.mpr (hr k).ne') _) (F k) (hF k) (hloc k)
  have hYeq' : ∀ k, Yhat k =ᵐ[normLGFLaw p.d] fun g => s21ChainCore (E g).toExtMetric
      (cappedConstraint (0 : Space p.d) R) c (ρ * R / 128) ε C
      (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k := fun k => by
    filter_upwards [hYeq k] with g hg
    rw [hg]
    rfl
  refine ⟨localSigma, color, Yhat, hS, hblock, hYm, hYeq', hlV, fun k => ?_⟩
  have hq : 0 ≤ pH * (ℓ : ℝ) * 3 + 1 := by
    have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _; positivity
  refine s21_ext_moment_of_retained p hρ hR hq c k ((hYm k).mono (hS k) le_rfl).aemeasurable ?_
    (hret k)
  filter_upwards [hYeq' k, hdom k] with g hg1 hg2
  rw [hg1]; exact hg2

/-- **S15's intrinsic hypotheses at SV-21.3's chain annuli** (local field form): local
σ-algebras with the colored Hölder block inequality, a Polish local-field representation
`F k` of the normalized local metric on `U_k` with evaluation `ev`, locality of the unit
ratios (as an a.s.-equal `localSigma k`-measurable version — S15's `hVlocal` asks for exact
measurability, which can fail off the convergence set of the sphere averages), and retained
cores dominating the cores with a uniform moment of order `2(3pℓ+1)`. -/
def S21ChainLocalFieldInputs (p : Parameters) (E : Rule p) (C ε δ₀ ρ : ℝ) (ℓ : ℕ) (pH : ℝ)
    (M' : ℝ≥0∞) (S : Type) [TopologicalSpace S] [MeasurableSpace S]
    (ev : S → Space p.d → Space p.d → ℝ≥0∞) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ c : Space p.d,
  ∃ (localSigma : ℕ → MeasurableSpace (Distribution p.d)) (color : ℕ → Fin ℓ)
    (F : ℕ → Distribution p.d → S) (Yret : ℕ → Distribution p.d → ℝ≥0∞),
    (∀ i, localSigma i ≤ (inferInstance : MeasurableSpace (Distribution p.d))) ∧
    (∀ (I : Finset ℕ) (cl : Fin ℓ) (G : ℕ → Distribution p.d → ℝ≥0∞),
      (∀ i ∈ I.filter (fun i => color i = cl), Measurable[localSigma i] (G i)) →
      (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = cl), G i ω ∂normLGFLaw p.d) ≤
        ∏ i ∈ I.filter (fun i => color i = cl),
          (∫⁻ ω, (G i ω) ^ pH ∂normLGFLaw p.d) ^ (1 / pH)) ∧
    (∀ k, Measurable[localSigma k] (F k)) ∧
    (∀ k, ∀ᵐ g ∂normLGFLaw p.d,
      ∀ x ∈ (HigherDimLFPP.DGZ.cbox c (64 * (ρ * R / 128 * 64⁻¹ ^ k)) \
          HigherDimLFPP.DGZ.obox c (ρ * R / 128 * 64⁻¹ ^ k)) ∩
          cappedConstraint (0 : Space p.d) R,
      ∀ y ∈ (HigherDimLFPP.DGZ.cbox c (64 * (ρ * R / 128 * 64⁻¹ ^ k)) \
          HigherDimLFPP.DGZ.obox c (ρ * R / 128 * 64⁻¹ ^ k)) ∩
          cappedConstraint (0 : Space p.d) R,
        ev (F k g) x y = ENNReal.ofReal (Real.exp (-p.ξ.1 *
          sphereAvg g (ρ * R / 128 * 64⁻¹ ^ k) c)) *
          S15.localRho (E g).toExtMetric ((HigherDimLFPP.DGZ.cbox c (64 * (ρ * R / 128 * 64⁻¹ ^ k)) \
          HigherDimLFPP.DGZ.obox c (ρ * R / 128 * 64⁻¹ ^ k)) ∩
            cappedConstraint (0 : Space p.d) R) x y) ∧
    (∀ k, ∃ X : Distribution p.d → ℝ, Measurable[localSigma k] X ∧
      X =ᵐ[normLGFLaw p.d] fun ω => Real.log (s21ChainRn (s21Unit p) ρ R c k ω) + Real.log 2) ∧
    (∀ k, ∀ᵐ g ∂normLGFLaw p.d, s21ChainCore (E g).toExtMetric
      (cappedConstraint (0 : Space p.d) R) c (ρ * R / 128) ε C
      (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k ≤ Yret k g) ∧
    (∀ k, ∫⁻ g, (Yret k g + ENNReal.ofReal δ₀) ^ (2 * (pH * (ℓ : ℝ) * 3 + 1))
      ∂normLGFLaw p.d ≤ M')

/-- The moment bound produced by `s21_versionInputs_of_retained`. -/
def s21RetainedMomentBound (p : Parameters) (pH : ℝ) (ℓ : ℕ) (M' : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (2 * (pH * (ℓ : ℝ) * 3 + 1) * (p.ξ.1 * Q p * Real.log 64) +
    max (Real.log 64 + s21VarK p) 0 * (2 * (pH * (ℓ : ℝ) * 3 + 1) * p.ξ.1) ^ 2 / 2)) ^
      (1 / (2 : ℝ)) * M' ^ (1 / (2 : ℝ))

theorem s21RetainedMomentBound_lt_top (p : Parameters) (pH : ℝ) (ℓ : ℕ) {M' : ℝ≥0∞}
    (hM' : M' < ⊤) : s21RetainedMomentBound p pH ℓ M' < ⊤ := by
  unfold s21RetainedMomentBound
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hM'.ne)

/-- `s21_versionInputs_of_retained` with the named local-field input. -/
theorem s21_versionInputs_of_localFieldInputs (p : Parameters) (E : Rule p) {C ε δ₀ ρ pH : ℝ}
    {ℓ : ℕ} {M' : ℝ≥0∞} (hρ : 0 < ρ) (hpH : 0 < pH)
    {S : Type} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space p.d → Space p.d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space p.d × Space p.d) => ev q.1 q.2.1 q.2.2))
    (h : S21ChainLocalFieldInputs p E C ε δ₀ ρ ℓ pH M' S ev) :
    S21ChainCoreVersionInputs p E C ε δ₀ ρ ℓ pH (s21RetainedMomentBound p pH ℓ M') :=
  s21_versionInputs_of_retained p E hρ hpH ev hev h

end PositiveQMetric

#print axioms PositiveQMetric.s21_versionInputs_of_localField
#print axioms PositiveQMetric.s21_ext_moment_of_retained
#print axioms PositiveQMetric.s21_versionInputs_of_retained
#print axioms PositiveQMetric.s21RetainedMomentBound_lt_top
#print axioms PositiveQMetric.s21_versionInputs_of_localFieldInputs
