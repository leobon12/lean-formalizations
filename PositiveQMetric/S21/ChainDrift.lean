import PositiveQMetric.S21.CoreChain

/-!
# SV-21.3: S15's drift density with a cap uniform over the chains

S15's `capped_envelope_chain_density` exports its cap `b` existentially for each
chain; in its proof `b` depends only on the uniform core-moment bound (via
`exists_exponential_tail_cap`). Here the cap is supplied:

* `s21_log_core_tail_cap_of`: the local tail exponential moments under a given cap
  (S15's `exists_log_core_tail_cap` with the cap as input);
* `s21_capped_envelope_chain_density_of_cap`: S15's drift density with the cap as
  input (same proof);
* `s21_chain_drift_uniform`: for a family of chains sharing the moment bound, one
  cap works for all chains — the drift component of `S21CoreEnvComponents` then
  follows from S15's canonical-field hypotheses with uniform constants.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open S15

/-- S15's core tail cap with the cap supplied. -/
theorem s21_log_core_tail_cap_of {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hY : ∀ k, Measurable (Y k)) (hY0 : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ Y k ω)
    {t K b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) {M : ℝ≥0∞} (hMf : M < ∞)
    (hM : ∀ k, ∫⁻ ω, (ENNReal.ofReal |Y k ω|) ^ (t + 1) ∂μ ≤ M)
    (hcap : 1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (t + 1) * (2 : ℝ≥0∞) ^ t * (1 + M)).toReal ≤
      Real.exp K) :
    ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp
        (t * max (Real.log (2 * (1 + Y k ω)) - b) 0)) ∂μ ≤ ENNReal.ofReal (Real.exp K) := by
  let Mexp : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (t + 1) * (2 : ℝ≥0∞) ^ t * (1 + M)
  have hMexp : Mexp ≠ ∞ := by dsimp [Mexp]; finiteness
  intro k
  have hcore : ∫⁻ ω, ENNReal.ofReal (Real.exp
      ((t + 1) * Real.log (2 * (1 + Y k ω)))) ∂μ ≤ Mexp := by
    simpa only [add_sub_cancel_right] using
      log_core_exponential_moment (hY k).aemeasurable (hY0 k) (by linarith) (hM k)
  apply (posPart_tail_exponential_moment (by fun_prop) ht hb hcore).trans
  have hcap' := ENNReal.ofReal_le_ofReal hcap
  rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hMexp] at hcap'
  exact hcap'

/-- **S15's drift density with a supplied cap** (the proof of
`S15.capped_envelope_chain_density` with the cap chosen outside). -/
theorem s21_capped_envelope_chain_density_of_cap {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (localSigma : ℕ → MeasurableSpace Ω)
    (hSigma : ∀ i, localSigma i ≤ ‹MeasurableSpace Ω›)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (color : ℕ → Fin ℓ)
    {p a δ κV b : ℝ} (hp : 0 < p) (ha : 0 < a) (hb : 0 ≤ b)
    (hblock : ∀ (I : Finset ℕ) (c : Fin ℓ) (F : ℕ → Ω → ℝ≥0∞),
      (∀ i ∈ I.filter (fun i => color i = c), Measurable[localSigma i] (F i)) →
      (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = c), F i ω ∂μ) ≤
        ∏ i ∈ I.filter (fun i => color i = c),
          (∫⁻ ω, (F i ω) ^ p ∂μ) ^ (1 / p))
    (A Y R : ℕ → Ω → ℝ)
    (hA : ∀ k, Measurable (A k)) (hY : ∀ k, Measurable (Y k))
    (hR : ∀ k, Measurable (R k))
    (hA0 : ∀ k ω, 0 ≤ A k ω) (hY0 : ∀ k ω, 0 ≤ Y k ω)
    (hR0 : ∀ k ω, 0 < R k ω)
    (hrec : ∀ ω k, A (k + 1) ω ≤
      Y (k + 1) ω + Real.exp (-a) * R (k + 1) ω * A k ω)
    (hYlocal : ∀ k, Measurable[localSigma k] (Y (k + 1)))
    (hVlocal : ∀ k, Measurable[localSigma k]
      (fun ω => Real.log (R (k + 1) ω) + Real.log 2))
    (hcap : ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp
        (p * (ℓ : ℝ) * 3 * max (Real.log (2 * (1 + Y k ω)) - b) 0)) ∂μ ≤
          ENNReal.ofReal (Real.exp (p * (ℓ : ℝ))))
    (hgauss : ∀ k,
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (p * (ℓ : ℝ) * 3 * max (Real.log (R (k + 1) ω) + Real.log 2) 0)) ∂μ ≤
          ENNReal.ofReal (Real.exp (p * (ℓ : ℝ) * κV)))
    {Cinit : ℝ≥0∞}
    (hinit : ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * Real.log (1 + A 0 ω))) ∂μ ≤ Cinit) :
    ∀ n : ℕ,
      μ {ω | δ * n < (((Finset.range n).filter
        (fun k => Real.exp (b + a) - 1 < A (k + 1) ω)).card : ℝ)} ≤
        Cinit ^ ((1 : ℝ) / 3) * ENNReal.ofReal (Real.exp a) *
          ENNReal.ofReal (Real.exp (-(a * δ - (κV + 1) / 3) * n)) := by
  classical
  let B (k : ℕ) (ω : Ω) := Real.log (1 + A k ω)
  let V (k : ℕ) (ω : Ω) := max (Real.log (R k ω) + Real.log 2) 0
  let W (k : ℕ) (ω : Ω) := max (Real.log (2 * (1 + Y k ω)) - b) 0
  have hBm (k : ℕ) : Measurable (B k) := by dsimp [B]; fun_prop
  have hVm (k : ℕ) : Measurable (V k) := by dsimp [V]; fun_prop
  have hWm (k : ℕ) : Measurable (W k) := by dsimp [W]; fun_prop
  have hqueue (ω : Ω) (k : ℕ) : max (B (k + 1) ω - b) 0 ≤
      V (k + 1) ω + W (k + 1) ω + max (max (B k ω - b) 0 - a) 0 := by
    simpa only [B, V, W, add_comm] using
      log_envelope_queue (hA0 (k + 1) ω) (hA0 k ω) (hY0 (k + 1) ω)
        (hR0 (k + 1) ω) hb (hrec ω k)
  have hinitial : ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * max (B 0 ω - b) 0)) ∂μ ≤ Cinit := by
    apply le_trans (lintegral_mono _) hinit
    intro ω
    have hBpos : 0 ≤ B 0 ω := Real.log_nonneg (by linarith [hA0 0 ω])
    have hBmax : max (B 0 ω - b) 0 ≤ B 0 ω := max_le (by linarith) hBpos
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by dsimp [B] at *; linarith))
  intro n
  have hVsum : ∫⁻ ω, ENNReal.ofReal
      (Real.exp (3 * ∑ k ∈ Finset.range n, V (k + 1) ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (κV * n)) := by
    simpa only [Finset.card_range] using
      colored_block_exponential_sum_bound localSigma hSigma (Finset.range n) hℓ color hp
        (hblock (Finset.range n)) (fun k => V (k + 1))
        (fun k _ => (hVlocal k).max measurable_const) (fun k _ => hgauss k)
  have hWsum : ∫⁻ ω, ENNReal.ofReal
      (Real.exp (3 * ∑ k ∈ Finset.range n, W (k + 1) ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (1 * n)) := by
    simpa only [Finset.card_range, mul_one] using
      colored_block_exponential_sum_bound localSigma hSigma (Finset.range n) hℓ color hp
        (hblock (Finset.range n)) (fun k => W (k + 1))
        (fun k _ => by dsimp [W]; fun_prop)
        (fun k _ => by simpa only [W, mul_one] using hcap (k + 1))
  have htail := queue_density_tail_three B V W (δ := δ) ha hBm hVm hWm hqueue n hinitial hVsum hWsum
  have heq : (fun ω => ((Finset.range n).filter
      (fun k => b + a < B (k + 1) ω)).card) =
      (fun ω => ((Finset.range n).filter
        (fun k => Real.exp (b + a) - 1 < A (k + 1) ω)).card) := by
    funext ω
    congr 1
    apply Finset.filter_congr
    intro k hk
    dsimp [B]
    rw [Real.lt_log_iff_exp_lt (by linarith [hA0 (k + 1) ω])]
    constructor <;> intro h <;> linarith
  have heq' (ω : Ω) := congrFun heq ω
  simp_rw [heq'] at htail
  exact htail

/-- The normalized core of the chain (S15 index `k+1`): `(u_k/u_{k+1})(Y_k + δ₀)`. -/
def s21ChainYn {d : ℕ} {Ω : Type*} (E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (C ε ρ R δ₀ : ℝ) (c : Space d) (k : ℕ) (ω : Ω) : ℝ :=
  s (ρ * R / 128 * 64⁻¹ ^ k) c ω / s (ρ * R / 128 * 64⁻¹ ^ (k + 1)) c ω *
    ((s21ChainCore (E ω) (cappedConstraint (0 : Space d) R) c (ρ * R / 128) ε C
      (fun k => s (ρ * R / 128 * 64⁻¹ ^ k) c ω) k).toReal + δ₀)

/-- The unit ratio of the chain (S15 index `k+1`): `u_k/u_{k+1}`. -/
def s21ChainRn {d : ℕ} {Ω : Type*} (s : ℝ → Space d → Ω → ℝ) (ρ R : ℝ) (c : Space d) (k : ℕ)
    (ω : Ω) : ℝ :=
  s (ρ * R / 128 * 64⁻¹ ^ k) c ω / s (ρ * R / 128 * 64⁻¹ ^ (k + 1)) c ω

/-- **S15's canonical-field hypotheses for every chain of SV-21.3** (Lemma 13.14's
inputs, SV-15.14–15.15), with exponent `p`, number of colors `ℓ`, the core moment
bound `M` (order `3pℓ + 1`) and the Gaussian constant `κV` uniform over the chains. -/
def S21ChainDriftInputs {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (C α ε δ₀ ρ : ℝ)
    (ℓ : ℕ) (p κV : ℝ) (M : ℝ≥0∞) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ c : Space d,
    ∃ (localSigma : ℕ → MeasurableSpace Ω) (color : ℕ → Fin ℓ),
      (∀ i, localSigma i ≤ ‹MeasurableSpace Ω›) ∧
      (∀ (I : Finset ℕ) (cl : Fin ℓ) (F : ℕ → Ω → ℝ≥0∞),
        (∀ i ∈ I.filter (fun i => color i = cl), Measurable[localSigma i] (F i)) →
        (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = cl), F i ω ∂P) ≤
          ∏ i ∈ I.filter (fun i => color i = cl), (∫⁻ ω, (F i ω) ^ p ∂P) ^ (1 / p)) ∧
      (∀ k, Measurable fun ω => s21ChainEnvAt E s C α ε ρ R δ₀ c ω k) ∧
      (∀ k, Measurable (s21ChainYn E s C ε ρ R δ₀ c k)) ∧
      (∀ k, Measurable (s21ChainRn s ρ R c k)) ∧
      (∀ k, Measurable[localSigma k] (s21ChainYn E s C ε ρ R δ₀ c k)) ∧
      (∀ k, Measurable[localSigma k] fun ω => Real.log (s21ChainRn s ρ R c k ω) + Real.log 2) ∧
      (∀ k, ∫⁻ ω, (ENNReal.ofReal |s21ChainYn E s C ε ρ R δ₀ c k ω|) ^ (p * (ℓ : ℝ) * 3 + 1) ∂P ≤ M) ∧
      (∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp
        (p * (ℓ : ℝ) * 3 * max (Real.log (s21ChainRn s ρ R c k ω) + Real.log 2) 0)) ∂P ≤
          ENNReal.ofReal (Real.exp (p * (ℓ : ℝ) * κV)))

/-- **The drift component with an explicit cap** `exp(b + log((C-α+ε)/ε)) - 1`, for
any tail-cap level `b` of the moment bound `M`; the cap does not depend on `ρ`. -/
theorem s21_chain_drift_of_b {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    {C α ε δ₀ ρ p κV b : ℝ} {ℓ : ℕ} {M : ℝ≥0∞} (hC : 0 < C) (hα : α < C) (hε : 0 < ε)
    (hδ₀ : 0 ≤ δ₀) (hℓ : 0 < ℓ) (hp : 0 < p) (hM : M < ∞)
    (hspos : ∀ r : ℝ, 0 < r → ∀ z ω, 0 < s r z ω) (hρ : 0 < ρ) (hb : 0 ≤ b)
    (hcapb : 1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (p * (ℓ : ℝ) * 3 + 1) *
      (2 : ℝ≥0∞) ^ (p * (ℓ : ℝ) * 3) * (1 + M)).toReal ≤ Real.exp (p * (ℓ : ℝ)))
    (hin : S21ChainDriftInputs P E s C α ε δ₀ ρ ℓ p κV M) :
    ∀ R : ℝ, 0 < R → ∀ (c : Space d) (n : ℕ),
      P {ω | (n : ℝ) / 160 < (((Finset.range n).filter
        (fun k => Real.exp (b + Real.log ((C - α + ε) / ε)) - 1 <
          s21ChainEnvAt E s C α ε ρ R δ₀ c ω (k + 1))).card : ℝ)} ≤
        ENNReal.ofReal (Real.exp (Real.log ((C - α + ε) / ε))) *
          ENNReal.ofReal (Real.exp (-(Real.log ((C - α + ε) / ε) * (1 / 160) - (κV + 1) / 3) * n)) := by
  set a := Real.log ((C - α + ε) / ε) with ha
  have hcg : 0 < C - α := sub_pos.mpr hα
  have ha0 : 0 < a := Real.log_pos (by rw [one_lt_div hε]; linarith)
  have hqa : Real.exp (-a) = ε / (C - α + ε) := by
    rw [ha, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  set t := p * (ℓ : ℝ) * 3 with ht
  have ht0 : 0 ≤ t := by positivity
  intro R hR c n
  obtain ⟨localSigma, color, hSigma, hblock, hmA, hmY, hmR, hlY, hlV, hmom, hgauss⟩ := hin R hR c
  have hu : ∀ k ω, 0 < s (ρ * R / 128 * 64⁻¹ ^ k) c ω := fun k ω => hspos _ (by positivity) _ _
  let A' : ℕ → Ω → ℝ := fun k ω => s21ChainEnvAt E s C α ε ρ R δ₀ c ω k
  let Y' : ℕ → Ω → ℝ := fun k ω => match k with
    | 0 => 0
    | k + 1 => s21ChainYn E s C ε ρ R δ₀ c k ω
  let R' : ℕ → Ω → ℝ := fun k ω => match k with
    | 0 => 1
    | k + 1 => s21ChainRn s ρ R c k ω
  have hA0 : ∀ k ω, 0 ≤ A' k ω := by
    intro k ω
    simp only [A', s21ChainEnvAt, s21CoreEnv]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg
      (pow_nonneg (div_nonneg hε.le (by linarith)) _) (div_nonneg (hu i ω).le (hu k ω).le))
      (add_nonneg ENNReal.toReal_nonneg hδ₀)
  have hY'0 : ∀ k ω, 0 ≤ Y' k ω := by
    intro k ω
    cases k with
    | zero => exact le_rfl
    | succ k =>
      exact mul_nonneg (div_nonneg (hu k ω).le (hu (k + 1) ω).le)
        (by linarith [ENNReal.toReal_nonneg (a :=
          s21ChainCore (E ω) (cappedConstraint (0 : Space d) R) c (ρ * R / 128) ε C
            (fun k => s (ρ * R / 128 * 64⁻¹ ^ k) c ω) k)])
  have hR'0 : ∀ k ω, 0 < R' k ω := by
    intro k ω
    cases k with
    | zero => exact one_pos
    | succ k => exact div_pos (hu k ω) (hu (k + 1) ω)
  have hmY' : ∀ k, Measurable (Y' k) := by
    intro k; cases k with
    | zero => exact measurable_const
    | succ k => exact hmY k
  have hmR' : ∀ k, Measurable (R' k) := by
    intro k; cases k with
    | zero => exact measurable_const
    | succ k => exact hmR k
  have hrec : ∀ ω k, A' (k + 1) ω ≤ Y' (k + 1) ω + Real.exp (-a) * R' (k + 1) ω * A' k ω := by
    intro ω k
    refine le_of_eq ?_
    simp only [A', Y', R', s21ChainEnvAt, s21ChainYn, s21ChainRn, hqa]
    rw [s21_coreEnv_succ _ (fun i => (hu i ω).ne')]
  -- the cap property, uniform in the chain
  have hcap : ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp
      (t * max (Real.log (2 * (1 + Y' k ω)) - b) 0)) ∂P ≤ ENNReal.ofReal (Real.exp (p * (ℓ : ℝ))) := by
    have hmom' : ∀ k, ∫⁻ ω, (ENNReal.ofReal |Y' k ω|) ^ (t + 1) ∂P ≤ M := by
      intro k
      cases k with
      | zero =>
        have : (fun ω => (ENNReal.ofReal |Y' 0 ω|) ^ (t + 1)) = fun _ => 0 := by
          funext ω
          simp only [Y', abs_zero, ENNReal.ofReal_zero]
          exact ENNReal.zero_rpow_of_pos (by linarith)
        rw [this, lintegral_zero]; exact bot_le
      | succ k => exact hmom k
    exact s21_log_core_tail_cap_of hmY' (fun k => ae_of_all _ (hY'0 k)) ht0 hb hM hmom' hcapb
  have hinit : ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * Real.log (1 + A' 0 ω))) ∂P ≤ 1 := by
    have : ∀ ω, A' 0 ω = 0 := fun ω => s21_coreEnv_zero _ _ _ _
    simp only [this, add_zero, Real.log_one, mul_zero, Real.exp_zero, ENNReal.ofReal_one,
      lintegral_const, measure_univ, mul_one, le_refl]
  have h := s21_capped_envelope_chain_density_of_cap localSigma hSigma hℓ color hp ha0 hb hblock
    A' Y' R' hmA hmY' hmR' hA0 hY'0 hR'0 hrec hlY hlV hcap hgauss hinit (δ := 1 / 160) n
  rw [ENNReal.one_rpow, one_mul] at h
  refine (le_of_eq ?_).trans h
  congr 1
  ext ω
  simp only [mem_setOf_eq, A']
  constructor <;> intro hh <;> linarith

/-- **The drift component of SV-21.3's chain density, with one cap for all
chains**, from S15's canonical-field hypotheses with uniform constants. -/
theorem s21_chain_drift_uniform {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    {C α ε δ₀ ρ p κV : ℝ} {ℓ : ℕ} {M : ℝ≥0∞} (hC : 0 < C) (hα : α < C) (hε : 0 < ε)
    (hδ₀ : 0 ≤ δ₀) (hℓ : 0 < ℓ) (hp : 0 < p) (hM : M < ∞)
    (hspos : ∀ r : ℝ, 0 < r → ∀ z ω, 0 < s r z ω) (hρ : 0 < ρ)
    (hin : S21ChainDriftInputs P E s C α ε δ₀ ρ ℓ p κV M) :
    ∃ cap : ℝ, 0 ≤ cap ∧ ∀ R : ℝ, 0 < R → ∀ (c : Space d) (n : ℕ),
      P {ω | (n : ℝ) / 160 < (((Finset.range n).filter
        (fun k => cap < s21ChainEnvAt E s C α ε ρ R δ₀ c ω (k + 1))).card : ℝ)} ≤
        ENNReal.ofReal (Real.exp (Real.log ((C - α + ε) / ε))) *
          ENNReal.ofReal (Real.exp (-(Real.log ((C - α + ε) / ε) * (1 / 160) - (κV + 1) / 3) * n)) := by
  have hK : 0 < p * (ℓ : ℝ) := by have : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ; positivity
  obtain ⟨b, hb, hcapb⟩ := exists_exponential_tail_cap (M := ((2 : ℝ≥0∞) ^ (p * (ℓ : ℝ) * 3 + 1) *
    (2 : ℝ≥0∞) ^ (p * (ℓ : ℝ) * 3) * (1 + M)).toReal) ENNReal.toReal_nonneg hK
  have hcg : 0 < C - α := sub_pos.mpr hα
  have ha0 : 0 < Real.log ((C - α + ε) / ε) := Real.log_pos (by rw [one_lt_div hε]; linarith)
  exact ⟨_, by have := Real.add_one_le_exp (b + Real.log ((C - α + ε) / ε)); linarith,
    s21_chain_drift_of_b P E s hC hα hε hδ₀ hℓ hp hM hspos hρ hb hcapb hin⟩

/-- **SV-21.3's chain components from S15's canonical-field hypotheses**: the drift
component comes from `s21_chain_drift_uniform` (rate condition
`log((C-α+ε)/ε)/160 - (κV+1)/3 ≥ 1 + 2d log 64`, reached by a small connector
coefficient `ε`); the window density of finiteness/terminal/unit-ratio failures is
the remaining (Gaussian unit-ratio) input `hwin`. -/
theorem s21_coreEnvComponents_of_drift {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : Ω → ExtMetric (Space d))
    (s : ℝ → Space d → Ω → ℝ) (S : ℝ → Ω → ℝ) {C α ε AH : ℝ}
    (hC : 0 < C) (hα : α < C) (hε : 0 < ε)
    (hspos : ∀ r : ℝ, 0 < r → ∀ z ω, 0 < s r z ω)
    (hdrift : ∀ ρ : ℝ, 0 < ρ → ∃ (δ₀ : ℝ) (ℓ : ℕ) (p κV : ℝ) (M : ℝ≥0∞), 0 < δ₀ ∧ 0 < ℓ ∧ 0 < p ∧
      M < ∞ ∧ 1 + 2 * d * Real.log 64 ≤ Real.log ((C - α + ε) / ε) * (1 / 160) - (κV + 1) / 3 ∧
      S21ChainDriftInputs P E s C α ε δ₀ ρ ℓ p κV M)
    (hwin : ∀ A ρ : ℝ, 0 < A → 0 < ρ → ∀ cap : ℝ, 0 ≤ cap → ∃ cap₂ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η → η < 1 / 64 → ∀ c : Space d,
      cubicalRadius (c - 0) ≤ 6 * R →
      P {ω | ((HigherDimLQGMetric.scaleWin η R).ncard : ℝ) < 64 *
        ({j ∈ HigherDimLQGMetric.scaleWin η R | ¬ s21ChainLevelOK E s S C α ε AH A ρ R cap cap₂ c ω j
          (s21Depth (ρ * R / 128) j)}.ncard : ℝ)} ≤
        ENNReal.ofReal (C₂ * Real.exp (-(1 + 2 * d * Real.log 64) *
          (HigherDimLQGMetric.scaleWin η R).ncard))) :
    S21CoreEnvComponents P E s S C α ε AH := by
  intro A ρ hA hρ
  obtain ⟨δ₀, ℓ, p, κV, M, hδ₀, hℓ, hp, hM, hrate, hin⟩ := hdrift ρ hρ
  obtain ⟨cap, hcap, hdr⟩ := s21_chain_drift_uniform P E s hC hα hε hδ₀.le hℓ hp hM hspos hρ hin
  obtain ⟨cap₂, C₂, hC₂, hw⟩ := hwin A ρ hA hρ cap hcap
  set a := Real.log ((C - α + ε) / ε) with ha
  refine ⟨δ₀, cap, cap₂, Real.exp a, C₂, hδ₀, hcap, (Real.exp_pos _).le, hC₂,
    fun R hR c n => (hdr R hR c n).trans ?_, hw⟩
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.s21_log_core_tail_cap_of
#print axioms PositiveQMetric.s21_capped_envelope_chain_density_of_cap
#print axioms PositiveQMetric.s21_chain_drift_of_b
#print axioms PositiveQMetric.s21_chain_drift_uniform
#print axioms PositiveQMetric.s21_coreEnvComponents_of_drift
