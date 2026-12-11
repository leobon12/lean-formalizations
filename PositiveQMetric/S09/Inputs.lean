import PositiveQMetric.S08.Inputs
import PositiveQMetric.S09.CoreEnergy
import PositiveQMetric.S09.CoarseOscillation
import PositiveQMetric.S09.RandomDepth

/-!
# Inputs of §9 from other parts of the paper (PR-SV-09)

Each `…Input` below is the exact statement of a result of another section, in the
form consumed by §9, with its producing step in the docstring. None is a
conclusion of a §9 step. Inputs already defined elsewhere are reused, not
restated:

* Lemma 6.1 energies (SV-06.11): `S06FullEnergyInput`, `S06CoarseEnergyInput`
  (`S09/B_Inputs.lean`, PR-SV-09-B), consumed by `network_bernstein`.
* (7.3) envelope ratios (SV-07.5): `S08EnvelopeRatiosInput` (`S08/Inputs.lean`),
  consumed by `core_envelope_of_input` below for SV-09.13.
* Lemma 2.4 (concentration, Efron–Stein) is **not** an input: it is the proved
  `PositiveQMetric.Lit` library (`Lit.efronStein_finite`,
  `Lit.countableGaussian_hasSubgaussianMGF`).

The consumer theorems below discharge, from these inputs, the analytic
hypotheses of the §9 step theorems (`correction_exp_moment_uniform`,
`coarse_buffer_osc_exp_moment`, `core_energy_sum_le`, `core_ratio_truncated_le`).
-/

noncomputable section

open MeasureTheory

namespace PositiveQMetric

/-- **Input from SV-02.6 / E-21, Lemma 2.5(1)** (paper lines 421–425), consumed by
SV-09.4: on the fixed compact unit geometry the maximum over depths `j ≤ m` of the
absolute scale-field suprema `T N m` has every fixed exponential moment, growing at
most exponentially in `m`, uniformly in the cutoff `N`. -/
def S02DepthSupMomentInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℕ → ℕ → Ω → ℝ) : Prop :=
  ∀ q : ℝ, 0 < q → ∃ Cq : ℝ, ∀ N m : ℕ,
    (∫⁻ ω, ENNReal.ofReal (Real.exp (q * T N m ω)) ∂P) ≤
      ENNReal.ofReal (Real.exp (Cq * ((m : ℝ) + 1)))

/-- **Input from SV-05.4–SV-05.7, Lemma 5.2 with (2.14)** (paper lines 1188–1250),
consumed by SV-09.3–SV-09.4: the least depth at which all simultaneous lower shell
charges and oscillation events hold through the cutoff `N` (value `N+1` on terminal
failure) has a superexponential tail, uniformly in `N`. -/
def S05FirstGoodDepthTailInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : ℕ → Ω → ℕ) : Prop :=
  ∃ Cd cd : ℝ, 0 < Cd ∧ 0 < cd ∧ ∀ N m : ℕ,
    P.real {ω | m < M N ω} ≤ Cd * Real.exp (-cd * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2))

/-- **Input from SV-02.6 / E-21, Lemma 2.5 (fixed-enlargement oscillation, (2.14))**
(paper lines 421–447), consumed by SV-09.15: each fixed-factor buffer increment of
the coarse field has a Gaussian upper tail above a fixed level, uniformly in the
buffer, the depth `K` and the finer cutoff `n ≥ K`. -/
def S02BufferOscTailInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Blocks : ℕ → Type*} (O : (n K : ℕ) → Blocks K → Ω → ℝ) : Prop :=
  ∃ b0 Ctail c : ℝ, 0 < Ctail ∧ 0 < c ∧ ∀ n K, K ≤ n → ∀ i x, 0 ≤ x →
    P.real {ω | b0 + x < O n K i ω} ≤ Ctail * Real.exp (-c * x ^ 2)

/-- **Input from SV-08.13, Proposition 8.2 (8.2)** (paper lines 1700–1756), consumed
by SV-09.13 and SV-09.17: the core budget variables `Y S` (unchanged-noise
measurable) have every fixed positive moment at most `exp(C_q L)`, uniformly in the
block and the cutoff. -/
def S08CoreBudgetMomentInput {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Yb : ι → Ω → ℝ) (L : ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ Cq : ℝ, ∀ S,
    Integrable (fun ω => Yb S ω ^ q) P ∧ (∫ ω, Yb S ω ^ q ∂P) ≤ Real.exp (Cq * L)

/-- **Input from SV-05.5, Lemma 5.2 (5.5)** (paper lines 1223–1233), consumed by
SV-09.13 and SV-09.17: the normalized inverse crossing variables `Z S` of the fixed
annular geometries have every fixed positive moment, uniformly in the block and the
cutoff. -/
def S05InverseCrossingMomentInput {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Zb : ι → Ω → ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ Cq : ℝ, ∀ S,
    Integrable (fun ω => Zb S ω ^ q) P ∧ (∫ ω, Zb S ω ^ q ∂P) ≤ Cq

theorem sqrt_exp_eq_exp_half (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
  congr 1
  ring

/-- SV-09.4 from its inputs: the literal correction `Z*_N` has every fixed
exponential moment uniformly in `N`. -/
theorem correction_exp_moment_of_inputs {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ → Ω → ℕ} {T : ℕ → ℕ → Ω → ℝ}
    (hM : ∀ N, Measurable (M N)) (hT : ∀ N m, Measurable (T N m))
    (hMrange : ∀ N ω, M N ω ≤ N + 1)
    (hdepth : S05FirstGoodDepthTailInput P M) (hsup : S02DepthSupMomentInput P T)
    (Cstar : ℝ) :
    ∀ q : ℝ, 0 < q → ∃ Dq : ℝ, 0 ≤ Dq ∧ ∀ N : ℕ,
      Integrable (fun ω => Real.exp (q * coareaCorrection Cstar M T N ω)) P ∧
      (∫ ω, Real.exp (q * coareaCorrection Cstar M T N ω) ∂P) ≤ Dq := by
  obtain ⟨Cd, cd, hCd, hcd, htail⟩ := hdepth
  exact correction_exp_moment_uniform P hM hT hMrange hCd hcd htail hsup Cstar

/-- SV-09.15 from its input: every fixed exponential moment of the maximal
fixed-buffer coarse oscillation grows at most like `exp(C_q √K)`. -/
theorem coarse_buffer_osc_exp_moment_of_input
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Blocks : ℕ → Type*} [∀ K, Fintype (Blocks K)] [∀ K, Nonempty (Blocks K)]
    {O : (n K : ℕ) → Blocks K → Ω → ℝ}
    (hOm : ∀ n K, K ≤ n → ∀ i, Measurable (O n K i))
    (hO0 : ∀ n K, K ≤ n → ∀ i ω, 0 ≤ O n K i ω)
    (d : ℕ) {Cblk : ℝ} (hCb : 0 < Cblk)
    (hcard : ∀ K, (Fintype.card (Blocks K) : ℝ) ≤
      Cblk * Real.exp ((d : ℝ) * Real.log 2 * K))
    (htail : S02BufferOscTailInput P O) :
    ∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ n K : ℕ, K ≤ n →
      Integrable (fun ω => Real.exp (q * finiteBufferOsc (O n K) ω)) P ∧
      (∫ ω, Real.exp (q * finiteBufferOsc (O n K) ω) ∂P) ≤
        Cq * Real.exp (Cq * Real.sqrt (K : ℝ)) := by
  obtain ⟨b0, Ctail, c, hCt, hc, ht⟩ := htail
  exact coarse_buffer_osc_exp_moment P hOm hO0 d hCb hCt hc hcard ht

/-- SV-09.13/SV-09.17 from the Proposition 8.2 and Lemma 5.2 inputs: for every
fixed order `q ≥ 1` the exterior products `F_S = Y_S Z_S` have
`E F_S^{2q} ≤ exp(E L)` for one `E` independent of the block and of `L ≥ 1`
(Cauchy–Schwarz; no independence of `Y_S` and `Z_S`). -/
theorem exterior_product_moment_of_inputs {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {Yb Zb : ι → Ω → ℝ} {L : ℕ} (hL : 1 ≤ L)
    (hYm : ∀ S, Measurable (Yb S)) (hZm : ∀ S, Measurable (Zb S))
    (hY0 : ∀ S ω, 0 ≤ Yb S ω) (hZ0 : ∀ S ω, 0 ≤ Zb S ω)
    (hY : S08CoreBudgetMomentInput P Yb L) (hZ : S05InverseCrossingMomentInput P Zb)
    (q : ℕ) (hq : 1 ≤ q) :
    ∃ E : ℝ, ∀ S, Integrable (fun ω => (Yb S ω * Zb S ω) ^ (2 * q)) P ∧
      (∫ ω, (Yb S ω * Zb S ω) ^ (2 * q) ∂P) ≤ Real.exp (E * L) := by
  obtain ⟨CY, hCY⟩ := hY (4 * q) (by omega)
  obtain ⟨CZ, hCZ⟩ := hZ (4 * q) (by omega)
  set E := max CY 0 / 2 + Real.log (max CZ 1) / 2 with hE
  refine ⟨E, fun S => ?_⟩
  obtain ⟨hYi, hYb⟩ := hCY S
  obtain ⟨hZi, hZb⟩ := hCZ S
  obtain ⟨hint, hbd⟩ := core_product_high_moment_le P (Yb S) (Zb S) q
    (hYm S).aestronglyMeasurable (hZm S).aestronglyMeasurable
    (ae_of_all _ (hY0 S)) (ae_of_all _ (hZ0 S)) hYi hZi
  refine ⟨hint, hbd.trans ?_⟩
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hY' : Real.sqrt (∫ ω, Yb S ω ^ (4 * q) ∂P) ≤ Real.exp (max CY 0 / 2 * L) := by
    rw [show max CY 0 / 2 * L = (max CY 0 * L) / 2 by ring, ← sqrt_exp_eq_exp_half]
    exact Real.sqrt_le_sqrt (hYb.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
  have hZ' : Real.sqrt (∫ ω, Zb S ω ^ (4 * q) ∂P) ≤
      Real.exp (Real.log (max CZ 1) / 2 * L) := by
    have h1 : Real.sqrt (∫ ω, Zb S ω ^ (4 * q) ∂P) ≤ Real.sqrt (max CZ 1) :=
      Real.sqrt_le_sqrt (hZb.trans (le_max_left _ _))
    have h2 : Real.sqrt (max CZ 1) = Real.exp (Real.log (max CZ 1) / 2) := by
      rw [← sqrt_exp_eq_exp_half, Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))]
    have h3 : Real.log (max CZ 1) / 2 ≤ Real.log (max CZ 1) / 2 * L := by
      have : 0 ≤ Real.log (max CZ 1) / 2 :=
        div_nonneg (Real.log_nonneg (le_max_right _ _)) (by norm_num)
      nlinarith
    exact h1.trans (h2 ▸ Real.exp_le_exp.mpr h3)
  calc _ ≤ Real.exp (max CY 0 / 2 * L) * Real.exp (Real.log (max CZ 1) / 2 * L) :=
        mul_le_mul hY' hZ' (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (E * L) := by rw [← Real.exp_add, hE]; ring_nf

/-- SV-09.13 from the (7.3) input: the spatial envelope factor
`2^{-K} C_{n-K} ≤ K_δ 2^{-(1-χ-δ)K} C_n`, i.e. the hypothesis `henv` of
`core_ratio_truncated_le` with `a_G = 1 - χ - δ` (`= ξQ - δ` for `χ = 1 - ξQ`). -/
theorem core_envelope_of_input {B C : ℕ → ℝ} {χ η δ : ℝ} (hδ : 0 < δ)
    (hC : ∀ n, 0 < C n) (henv : S08EnvelopeRatiosInput B C χ η) :
    ∃ Kδ : ℝ, 0 < Kδ ∧ ∀ n K : ℕ, K ≤ n →
      (2 : ℝ) ^ (-(K : ℝ)) * C (n - K) ≤
        Kδ * (2 : ℝ) ^ (-(1 - χ - δ) * K) * C n := by
  obtain ⟨Kδ, hKδ, h⟩ := henv δ hδ
  refine ⟨Kδ, hKδ, fun n K hKn => ?_⟩
  have hratio := (h n K hKn).2.1
  rw [div_le_iff₀ (hC n)] at hratio
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(K : ℝ)) := by positivity
  calc (2 : ℝ) ^ (-(K : ℝ)) * C (n - K)
      ≤ (2 : ℝ) ^ (-(K : ℝ)) * (Kδ * pow2 ((χ + δ) * K) * C n) :=
        mul_le_mul_of_nonneg_left hratio h2.le
    _ = Kδ * ((2 : ℝ) ^ (-(K : ℝ)) * (2 : ℝ) ^ ((χ + δ) * K)) * C n := by
        unfold pow2; ring_nf
    _ = Kδ * (2 : ℝ) ^ (-(1 - χ - δ) * K) * C n := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 2
        ring_nf

end PositiveQMetric

#print axioms PositiveQMetric.correction_exp_moment_of_inputs
#print axioms PositiveQMetric.coarse_buffer_osc_exp_moment_of_input
#print axioms PositiveQMetric.exterior_product_moment_of_inputs
#print axioms PositiveQMetric.core_envelope_of_input
