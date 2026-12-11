import PositiveQMetric.S21.ChainMoments

/-!
# SV-21.3: the chain drift with measurable versions of the cores

S15's intrinsic route (`S15.exists_local_core_version`) provides, for each chain
annulus, a version of the core that is measurable for the local σ-algebra and equals
the core almost surely; the cores themselves (suprema over curve codes) need not be
Borel measurable. Here the drift density of the actual core envelope and the a.s.
finiteness of the cores are derived from such versions
(`S21ChainCoreVersionInputs`): the envelope is rebuilt from the versions by S15's
recurrence, agrees with the actual envelope almost surely at every depth, and S15's
capped density applies to it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- **Lemma 13.14's core inputs with measurable versions of the cores** (S15's
intrinsic form): local σ-algebras with the colored block inequality, a
`localSigma k`-measurable version of every chain core equal to it a.s., locality of
the unit ratios (a `localSigma k`-measurable version of `log R_k + log 2`, equal to it
a.s.; exact measurability of the sphere-average difference for a restriction σ-algebra
can fail off the convergence set of the mollified averages), and the uniform extended
core moment. -/
def S21ChainCoreVersionInputs (p : Parameters) (E : Rule p) (C ε δ₀ ρ : ℝ) (ℓ : ℕ) (pH : ℝ)
    (M : ℝ≥0∞) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ c : Space p.d,
    ∃ (localSigma : ℕ → MeasurableSpace (Distribution p.d)) (color : ℕ → Fin ℓ)
      (Yhat : ℕ → Distribution p.d → ℝ≥0∞),
      (∀ i, localSigma i ≤ (inferInstance : MeasurableSpace (Distribution p.d))) ∧
      (∀ (I : Finset ℕ) (cl : Fin ℓ) (F : ℕ → Distribution p.d → ℝ≥0∞),
        (∀ i ∈ I.filter (fun i => color i = cl), Measurable[localSigma i] (F i)) →
        (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = cl), F i ω ∂normLGFLaw p.d) ≤
          ∏ i ∈ I.filter (fun i => color i = cl), (∫⁻ ω, (F i ω) ^ pH ∂normLGFLaw p.d) ^ (1 / pH)) ∧
      (∀ k, Measurable[localSigma k] (Yhat k)) ∧
      (∀ k, Yhat k =ᵐ[normLGFLaw p.d] fun g => s21ChainCore (E g).toExtMetric
        (cappedConstraint (0 : Space p.d) R) c (ρ * R / 128) ε C
        (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k) ∧
      (∀ k, ∃ X : Distribution p.d → ℝ, Measurable[localSigma k] X ∧
        X =ᵐ[normLGFLaw p.d] fun ω => Real.log (s21ChainRn (s21Unit p) ρ R c k ω) + Real.log 2) ∧
      (∀ k, ∫⁻ g, (ENNReal.ofReal (s21ChainRn (s21Unit p) ρ R c k g) *
        (Yhat k g + ENNReal.ofReal δ₀)) ^ (pH * (ℓ : ℝ) * 3 + 1) ∂normLGFLaw p.d ≤ M)

/-- **The drift density of the actual core envelope and the a.s. finiteness of the
cores from measurable core versions.** -/
theorem s21_chain_drift_of_versions (p : Parameters) (E : Rule p)
    {C α ε δ₀ ρ pH b : ℝ} {ℓ : ℕ} {M : ℝ≥0∞} (hα : α < C) (hε : 0 < ε)
    (hδ₀ : 0 ≤ δ₀) (hℓ : 0 < ℓ) (hpH : 0 < pH) (hM : M < ⊤) (hρ : 0 < ρ) (hb : 0 ≤ b)
    (hcapb : 1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
      (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + M)).toReal ≤ Real.exp (pH * (ℓ : ℝ)))
    (hin : S21ChainCoreVersionInputs p E C ε δ₀ ρ ℓ pH M) :
    (∀ R : ℝ, 0 < R → ∀ (c : Space p.d) (n : ℕ),
      normLGFLaw p.d {ω | (n : ℝ) / 160 < (((Finset.range n).filter
        (fun k => Real.exp (b + Real.log ((C - α + ε) / ε)) - 1 <
          s21ChainEnvAt (fun g => (E g).toExtMetric) (s21Unit p) C α ε ρ R δ₀ c ω (k + 1))).card : ℝ)} ≤
        ENNReal.ofReal (Real.exp (Real.log ((C - α + ε) / ε))) *
          ENNReal.ofReal (Real.exp (-(Real.log ((C - α + ε) / ε) * (1 / 160) -
            (s21GaussKappa p pH ℓ + 1) / 3) * n))) ∧
    (∀ R : ℝ, 0 < R → ∀ c : Space p.d, ∀ᵐ g ∂normLGFLaw p.d, ∀ k : ℕ,
      s21ChainCore (E g).toExtMetric (cappedConstraint (0 : Space p.d) R) c (ρ * R / 128) ε C
        (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k ≠ ⊤) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have := (s21_normLGFLaw_isLGFPlusCont hd2).1
  set a := Real.log ((C - α + ε) / ε) with ha
  have hcg : 0 < C - α := sub_pos.mpr hα
  have ha0 : 0 < a := Real.log_pos (by rw [one_lt_div hε]; linarith)
  have hqa : Real.exp (-a) = ε / (C - α + ε) := by
    rw [ha, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  set t := pH * (ℓ : ℝ) * 3 with ht
  have ht0 : 0 ≤ t := by positivity
  have hq : 0 < t + 1 := by linarith
  constructor
  · intro R hR c n
    obtain ⟨localSigma, color, Yhat, hS, hblock, hYl, hYeq, hlV, hmom⟩ := hin R hR c
    choose X hXm hXeq using hlV
    have hu : ∀ k ω, 0 < s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c ω :=
      fun k ω => s21Unit_pos p (by positivity) c ω
    -- the version of the unit ratio
    let Rn : ℕ → Distribution p.d → ℝ := fun k ω => Real.exp (X k ω - Real.log 2)
    have hRn0 : ∀ k ω, 0 < Rn k ω := fun k ω => Real.exp_pos _
    have hRnl : ∀ k, Measurable[localSigma k] (Rn k) := fun k => ((hXm k).sub_const _).exp
    have hRnae : ∀ k, Rn k =ᵐ[normLGFLaw p.d] s21ChainRn (s21Unit p) ρ R c k := by
      intro k
      filter_upwards [hXeq k] with ω hω
      show Real.exp (X k ω - Real.log 2) = _
      rw [hω, add_sub_cancel_right]
      exact Real.exp_log (div_pos (hu k ω) (hu (k + 1) ω))
    have hlogRn : ∀ k, (fun ω => Real.log (Rn k ω) + Real.log 2) = X k := by
      intro k; funext ω
      show Real.log (Real.exp (X k ω - Real.log 2)) + Real.log 2 = X k ω
      rw [Real.log_exp, sub_add_cancel]
    let Yt : ℕ → Distribution p.d → ℝ := fun k ω => match k with
      | 0 => 0
      | k + 1 => Rn k ω * ((Yhat k ω).toReal + δ₀)
    let R' : ℕ → Distribution p.d → ℝ := fun k ω => match k with
      | 0 => 1
      | k + 1 => Rn k ω
    let At : ℕ → Distribution p.d → ℝ := fun k => Nat.rec (motive := fun _ => Distribution p.d → ℝ)
      (fun _ => 0) (fun k Ak ω => Yt (k + 1) ω + Real.exp (-a) * R' (k + 1) ω * Ak ω) k
    have hYtl : ∀ k, Measurable[localSigma k] (Yt (k + 1)) :=
      fun k => (hRnl k).mul ((hYl k).ennreal_toReal.add measurable_const)
    have hYm : ∀ k, Measurable (Yt k) := by
      intro k; cases k with
      | zero => exact measurable_const
      | succ k => exact (hYtl k).mono (hS k) le_rfl
    have hR'm : ∀ k, Measurable (R' k) := by
      intro k; cases k with
      | zero => exact measurable_const
      | succ k => exact (hRnl k).mono (hS k) le_rfl
    have hY0 : ∀ k ω, 0 ≤ Yt k ω := by
      intro k ω; cases k with
      | zero => exact le_rfl
      | succ k => exact mul_nonneg (hRn0 k ω).le (add_nonneg ENNReal.toReal_nonneg hδ₀)
    have hR'0 : ∀ k ω, 0 < R' k ω := by
      intro k ω; cases k with
      | zero => exact one_pos
      | succ k => exact hRn0 k ω
    have hAm : ∀ k, Measurable (At k) := by
      intro k; induction k with
      | zero => exact measurable_const
      | succ k ih => exact (hYm (k + 1)).add ((measurable_const.mul (hR'm (k + 1))).mul ih)
    have hA0 : ∀ k ω, 0 ≤ At k ω := by
      intro k; induction k with
      | zero => intro ω; exact le_rfl
      | succ k ih =>
        intro ω
        exact add_nonneg (hY0 (k + 1) ω)
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hR'0 (k + 1) ω).le) (ih ω))
    have hdomY : ∀ k ω, ENNReal.ofReal |Yt (k + 1) ω| ≤
        ENNReal.ofReal (Rn k ω) * (Yhat k ω + ENNReal.ofReal δ₀) := by
      intro k ω
      show ENNReal.ofReal |Rn k ω * ((Yhat k ω).toReal + δ₀)| ≤ _
      rw [abs_of_nonneg (mul_nonneg (hRn0 k ω).le (add_nonneg ENNReal.toReal_nonneg hδ₀)),
        ENNReal.ofReal_mul (hRn0 k ω).le, ENNReal.ofReal_add ENNReal.toReal_nonneg hδ₀]
      gcongr
      exact ENNReal.ofReal_toReal_le
    have hmom' : ∀ k, ∫⁻ ω, (ENNReal.ofReal |Yt k ω|) ^ (t + 1) ∂normLGFLaw p.d ≤ M := by
      intro k
      cases k with
      | zero =>
        have : (fun ω => (ENNReal.ofReal |Yt 0 ω|) ^ (t + 1)) = fun _ => 0 := by
          funext ω
          simp only [Yt, abs_zero, ENNReal.ofReal_zero]
          exact ENNReal.zero_rpow_of_pos hq
        rw [this, lintegral_zero]; exact bot_le
      | succ k =>
        refine le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow (hdomY k ω) hq.le)
          (le_trans (le_of_eq (lintegral_congr_ae ?_)) (hmom k))
        filter_upwards [hRnae k] with ω hω
        rw [hω]
    have hcap := s21_log_core_tail_cap_of hYm (fun k => ae_of_all _ (hY0 k)) ht0 hb hM hmom' hcapb
    have hinit : ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * Real.log (1 + At 0 ω))) ∂normLGFLaw p.d ≤ 1 := by
      have h0 : ∀ ω, At 0 ω = 0 := fun ω => rfl
      simp only [h0, add_zero, Real.log_one, mul_zero, Real.exp_zero, ENNReal.ofReal_one,
        lintegral_const, measure_univ, mul_one, le_refl]
    have h := s21_capped_envelope_chain_density_of_cap localSigma hS hℓ color hpH ha0 hb hblock
      At Yt R' hAm hYm hR'm hA0 hY0 hR'0 (fun ω k => le_rfl) hYtl
      (fun k => by
        have h1 : (fun ω => Real.log (R' (k + 1) ω) + Real.log 2) = X k := hlogRn k
        rw [h1]; exact hXm k) hcap
      (fun k => by
        refine le_trans (le_of_eq (lintegral_congr_ae ?_))
          (s21_chain_ratio_moment p hpH hℓ hρ hR c k)
        filter_upwards [hRnae k] with ω hω
        show ENNReal.ofReal (Real.exp (pH * (ℓ : ℝ) * 3 *
          max (Real.log (Rn k ω) + Real.log 2) 0)) = _
        rw [hω]) hinit (δ := 1 / 160) n
    rw [ENNReal.one_rpow, one_mul] at h
    -- the rebuilt envelope is the actual envelope a.s.
    have hae : ∀ᵐ ω ∂normLGFLaw p.d, ∀ k, At k ω =
        s21ChainEnvAt (fun g => (E g).toExtMetric) (s21Unit p) C α ε ρ R δ₀ c ω k := by
      filter_upwards [ae_all_iff.mpr hYeq, ae_all_iff.mpr hRnae] with ω hω hω'
      intro k
      induction k with
      | zero =>
        show (0 : ℝ) = _
        simp only [s21ChainEnvAt, s21_coreEnv_zero]
      | succ k ih =>
        show Yt (k + 1) ω + Real.exp (-a) * R' (k + 1) ω * At k ω = _
        rw [ih]
        simp only [s21ChainEnvAt]
        rw [s21_coreEnv_succ _ (fun i => (hu i ω).ne'), hqa]
        show Rn k ω * ((Yhat k ω).toReal + δ₀) + ε / (C - α + ε) * Rn k ω * _ = _
        rw [hω k, hω' k]
        rfl
    have hset : {ω | (n : ℝ) / 160 < (((Finset.range n).filter
        (fun k => Real.exp (b + a) - 1 <
          s21ChainEnvAt (fun g => (E g).toExtMetric) (s21Unit p) C α ε ρ R δ₀ c ω (k + 1))).card : ℝ)}
        =ᵐ[normLGFLaw p.d] {ω | 1 / 160 * (n : ℝ) < (((Finset.range n).filter
          (fun k => Real.exp (b + a) - 1 < At (k + 1) ω)).card : ℝ)} := by
      refine Filter.eventuallyEq_set.mpr (hae.mono fun ω hω => ?_)
      simp only [mem_setOf_eq, hω]
      constructor <;> intro hh <;> linarith
    rw [measure_congr hset]
    exact h
  · intro R hR c
    obtain ⟨localSigma, color, Yhat, hS, hblock, hYl, hYeq, hlV, hmom⟩ := hin R hR c
    rw [ae_all_iff]
    intro k
    have hu : ∀ k ω, 0 < s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c ω :=
      fun k ω => s21Unit_pos p (by positivity) c ω
    have hmE : AEMeasurable (fun g => (ENNReal.ofReal (s21ChainRn (s21Unit p) ρ R c k g) *
        (Yhat k g + ENNReal.ofReal δ₀)) ^ (pH * (ℓ : ℝ) * 3 + 1)) (normLGFLaw p.d) :=
      (((ENNReal.measurable_ofReal.comp (s21_chainRn_measurable p ρ R c k)).mul
        (((hYl k).mono (hS k) le_rfl).add measurable_const)).pow_const _).aemeasurable
    have hfin := ae_lt_top' hmE ((hmom k).trans_lt hM).ne
    filter_upwards [hfin, hYeq k] with g hg heq
    rw [← heq]
    intro htop
    have hg' : ENNReal.ofReal (s21ChainRn (s21Unit p) ρ R c k g) *
        (Yhat k g + ENNReal.ofReal δ₀) < ⊤ := by
      by_contra hc
      rw [not_lt, top_le_iff] at hc
      rw [hc, ENNReal.top_rpow_of_pos hq] at hg
      exact lt_irrefl _ hg
    rw [htop, top_add, ENNReal.mul_top] at hg'
    · exact lt_irrefl _ hg'
    · exact (ENNReal.ofReal_pos.mpr (div_pos (hu k g) (hu (k + 1) g))).ne'

/-- **SV-21.3's chain components from measurable core versions** (S15's intrinsic
form), the decoupled unit-ratio window and the rate conditions. -/
theorem s21_coreEnvComponents_versions (p : Parameters) (E : Rule p)
    {C α ε AH δ₀ pH b Λ : ℝ} {ℓ : ℕ} {M : ℝ≥0∞} (hα : α < C) (hε : 0 < ε)
    (hδ₀ : 0 < δ₀) (hℓ : 0 < ℓ) (hpH : 0 < pH) (hM : M < ⊤) (hb : 0 ≤ b)
    (hcapb : 1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
      (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + M)).toReal ≤ Real.exp (pH * (ℓ : ℝ)))
    (hrate : 1 + 2 * p.d * Real.log 64 ≤
      Real.log ((C - α + ε) / ε) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3)
    (hβ : 1 + 2 * p.d * Real.log 64 + 1 ≤
      2 * Real.log ((C - α + ε) / ε) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64)
    (hAH : Λ * (1 + (Real.exp (b + Real.log ((C - α + ε) / ε)) - 1) / (C - α + ε)) ≤ AH)
    (hin : ∀ ρ : ℝ, 0 < ρ → S21ChainCoreVersionInputs p E C ε δ₀ ρ ℓ pH M)
    (hunit : S21UnitRatioWindow p Λ) :
    S21CoreEnvComponents (normLGFLaw p.d) (fun g => (E g).toExtMetric) (s21Unit p)
      (fun R g => s21Unit p R 0 g) C α ε AH := by
  intro A ρ hA hρ
  set a := Real.log ((C - α + ε) / ε) with ha
  have hcg : 0 < C - α := sub_pos.mpr hα
  have ha0 : 0 < a := Real.log_pos (by rw [one_lt_div hε]; linarith)
  set cap := Real.exp (b + a) - 1 with hcapdef
  have hcap0 : 0 ≤ cap := by have := Real.add_one_le_exp (b + a); linarith
  have hver := s21_chain_drift_of_versions p E hα hε hδ₀.le hℓ hpH hM hρ hb hcapb (hin ρ hρ)
  have hfin : ∀ ρ : ℝ, 0 < ρ → ∀ R : ℝ, 0 < R → ∀ c : Space p.d, ∀ᵐ g ∂normLGFLaw p.d, ∀ k : ℕ,
      s21ChainCore (E g).toExtMetric (cappedConstraint (0 : Space p.d) R) c (ρ * R / 128) ε C
        (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k ≠ ⊤ := fun ρ' hρ' =>
    (s21_chain_drift_of_versions (α := α) p E hα hε hδ₀.le hℓ hpH hM hρ' hb hcapb (hin ρ' hρ')).2
  obtain ⟨C₂, hC₂, hw⟩ := s21_window_component p E hα hε hβ hfin
    (s21_unit_window_of_ratio p (by positivity) hAH hunit) A ρ hA hρ
  refine ⟨δ₀, cap, 1, Real.exp a, C₂, hδ₀, hcap0, (Real.exp_pos _).le, hC₂,
    fun R hR c n => (hver.1 R hR c n).trans ?_, hw⟩
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.s21_chain_drift_of_versions
#print axioms PositiveQMetric.s21_coreEnvComponents_versions
