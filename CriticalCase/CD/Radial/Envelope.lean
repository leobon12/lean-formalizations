import CriticalCase.CD.Radial.CritLaw
import CriticalCase.CD.Radial.PathMeasure
import ConformalDimension.Radial.PB10Main

/-!
# R9: Proposition 4.4 at `a = 0` (the envelope bounds) under `P_* = critLaw` (packet P-CD-R9)

Source: CD = `source/conformal-dimension-2026-11-23.txt`, Proposition 4.4 (statement l. 617–626, proof l. 628–655);
blueprint CD-R §R9 ("verbatim from B9.1 with B8.1 → R8"); subcritical template ConformalDimension `Radial/PB10Main`
(`envelopeCount`, `envelope`), `PB10Geometry`, `PB10Config`, `PB10Count`.

**(a) The count (4.8)** is proved for an arbitrary measure `P` and arbitrary marks `g ω u` (`envelopeCount_gen`), from
the Lemma 4.3 hypothesis alone (the body of `MarksBufferedStatementCrit`):
* **now part** (`nowCount_gen`, = node `#parameter-choice`): the subcritical `palm_now_le` with `palmLaw` replaced by
  `P` (its proof never used the law), witnesses/Vitali/heights from `PB10.exists_cfg` (verbatim), the configuration sum
  `PB10.sum_cfg_le`;
* **past part** (`envRg_tail_of_cells`, = node `#initial-tail`): NEW ROUTE. The subcritical proof bounds
  `P[R(v₀) > c]` by Markov with `E_* M(0)^q < ∞` and the `u`-stationarity of the marks (B6.3 (b)); at `a = 0` both are
  owned by other packets (R12a's moments, R2d's `Ψ_u`-invariance) and are no plan headline. Instead we use the
  single-cell case of Lemma 4.3 (`S = {0}`, unit cells, `cell_tail_of_marks`): `P[sup_{[b, b+1]} M(t(·)) > e^A] ≤
  C e^{−B'A}` uniformly in `b`, for every `B'`. With `R(v₀) ≤ ξ Σ_k e^{−ξk} sup_{[v₀−k−1, v₀−k]} M(t(·))` this gives
  `P[R(v₀) > K₀ e^A] ≤ C' e^{−B'A}` uniformly in `v₀` (SIMPLER, report §Flaws), hence every moment
  (`lintegral_rpow_le_of_tail`) and the past part of (4.8);
* the pathwise past/now split `PB10.count_split` and the constants `PB10.size_of_large`, `PB10.now_final` (verbatim).

**(b) The comparisons `S/J ≤ R`, `J/A ≤ R`** (`envelope_geometry_pathwise_crit`, = node `#ratio-bounds`): the
deterministic `PB10.envelope_geometry_abstract` (verbatim) on `critGood`, with the change of variables `w = u(t)` at
`a = 0` (`ofReal_jInt_mul_lintegral_tClock_crit`, clock twins of R3b's `PathMeasure`).

**Headline.** The plan's `envelope_crit` mentions `MarksBufferedStatementCrit`, `EnvelopeStatementCrit` and
`IsCellMarkMetricCrit`, owned by R12a (`CriticalCase/CD/Radial/Interfaces.lean`, not on disk yet). `envelope_crit_of`
states the headline with these three definitions unfolded verbatim from `planning/drafts/PLAN-CD/ProbeR.lean` (the
structure `IsCellMarkMetricCrit` by its three fields). It needs no predecessor headline: the plug-in, once R12a lands,
is the two-line adapter in the report (checked against the ProbeR definitions in
`planning/drafts/P-CD-R9/PlugCheck.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace Envelope

/-! ### (a) Measure-generic part -/

section Generic

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Single cells from Lemma 4.3** (`S = {0}`, `c₀ = c₁ = v = 1`, `C₂ = 3`): for every `B > 0` there are `A₁ ≥ 1`,
`C ≥ 0` with `P[∃ u ∈ [b, b + 1], g ω u > e^A] ≤ C e^{−BA}` for all `b` and `A ≥ A₁`. -/
theorem cell_tail_of_marks (P : Measure Ω) (g : Ω → ℝ → ℝ≥0∞)
    (hMB : ∀ c₀ c₁ v C₂ B : ℝ, 0 < c₀ → 0 < c₁ → 0 < v → 1 ≤ C₂ → 0 < B →
      ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 ≤ C ∧
        ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (u₀ U : ℝ),
          (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ c₀ * A i) → (∀ i ∈ S, A₀ ≤ A i) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            c i + c₁ * A i ≤ b j - c₁ * A j ∨ c j + c₁ * A j ≤ b i - c₁ * A i) →
          (∀ i ∈ S, u₀ ≤ b i - c₁ * A i ∧ c i + c₁ * A i ≤ u₀ + U) →
          U ≤ C₂ * ∑ i ∈ S, A i →
          P {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i), ENNReal.ofReal (Real.exp (v * A i)) < g ω u} ≤
            ENNReal.ofReal (C ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i))))
    {B : ℝ} (hB : 0 < B) :
    ∃ A₁ C : ℝ, 1 ≤ A₁ ∧ 0 ≤ C ∧ ∀ b A : ℝ, A₁ ≤ A →
      P {ω | ∃ u ∈ Icc b (b + 1), ENNReal.ofReal (Real.exp A) < g ω u} ≤
        ENNReal.ofReal (C * Real.exp (-(B * A))) := by
  obtain ⟨A₀, C, -, hC, h⟩ := hMB 1 1 1 3 B one_pos one_pos one_pos (by norm_num) hB
  refine ⟨max A₀ 1, C, le_max_right _ _, hC, fun b A hA => ?_⟩
  have hA0 : A₀ ≤ A := le_trans (le_max_left _ _) hA
  have hA1 : 1 ≤ A := le_trans (le_max_right _ _) hA
  have h1 := h {0} (fun _ => b) (fun _ => b + 1) (fun _ => A) (b - A) (1 + 2 * A)
    (fun _ _ => by linarith) (fun _ _ => by linarith) (fun _ _ => hA0)
    (fun i hi j hj hij => absurd ((Finset.mem_singleton.1 hi).trans (Finset.mem_singleton.1 hj).symm) hij)
    (fun _ _ => ⟨by linarith, by linarith⟩) (by rw [Finset.sum_singleton]; linarith)
  have e : {ω | ∀ i ∈ ({0} : Finset ℕ), ∃ u ∈ Icc ((fun _ : ℕ => b) i) ((fun _ : ℕ => b + 1) i),
      ENNReal.ofReal (Real.exp (1 * (fun _ : ℕ => A) i)) < g ω u} =
      {ω | ∃ u ∈ Icc b (b + 1), ENNReal.ofReal (Real.exp A) < g ω u} := by
    ext ω
    simp only [Finset.mem_singleton, forall_eq, one_mul, mem_ofPred_eq]
  rw [e, Finset.card_singleton, pow_one, Finset.sum_singleton] at h1
  exact h1

/-- `Iic v₀ ⊆ ⋃_k [v₀ − k − 1, v₀ − k]`. -/
theorem Iic_subset_iUnion_Icc (v₀ : ℝ) :
    Iic v₀ ⊆ ⋃ k : ℕ, Icc (v₀ - k - 1) (v₀ - k - 1 + 1) := by
  intro w hw
  refine mem_iUnion.2 ⟨⌊v₀ - w⌋₊, ?_, ?_⟩
  · have := Nat.lt_floor_add_one (v₀ - w)
    linarith
  · have := Nat.floor_le (sub_nonneg.2 (mem_Iic.1 hw))
    linarith

/-- **Past tail** (node `cd.prop.4.4#initial-tail`, the route through single cells): if every unit cell has
`P[sup_{[b, b+1]} g > e^A] ≤ C e^{−BA}` for `A ≥ A₁`, then uniformly in `v₀`, with `K₀ = ξ/(1 − e^{−ξ/2})`,
`P[R(v₀) > K₀ e^A] ≤ C/(1 − e^{−Bξ/2}) · e^{−BA}` for `A ≥ A₁` (`R = PB10.envRg ξ g`). Outer measure: no measurability. -/
theorem envRg_tail_of_cells (P : Measure Ω) (g : Ω → ℝ → ℝ≥0∞) {ξ A₁ C B : ℝ} (hξ : 0 < ξ) (hC : 0 ≤ C)
    (hB : 0 < B)
    (hcell : ∀ b A : ℝ, A₁ ≤ A →
      P {ω | ∃ u ∈ Icc b (b + 1), ENNReal.ofReal (Real.exp A) < g ω u} ≤
        ENNReal.ofReal (C * Real.exp (-(B * A))))
    (v₀ A : ℝ) (hA : A₁ ≤ A) :
    P {ω | ENNReal.ofReal (ξ / (1 - Real.exp (-(ξ / 2))) * Real.exp A) < PB10.envRg ξ (g ω) v₀} ≤
      ENNReal.ofReal (C / (1 - Real.exp (-(B * (ξ / 2)))) * Real.exp (-(B * A))) := by
  set r := Real.exp (-(ξ / 2)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set s := Real.exp (-(B * (ξ / 2))) with hs
  have hs0 : 0 ≤ s := (Real.exp_pos _).le
  have hs1 : s < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  set E : ℕ → Set Ω := fun k => {ω | ∃ u ∈ Icc (v₀ - k - 1) (v₀ - k - 1 + 1),
    ENNReal.ofReal (Real.exp (A + ξ / 2 * k)) < g ω u} with hE
  have hsub : {ω | ENNReal.ofReal (ξ / (1 - r) * Real.exp A) < PB10.envRg ξ (g ω) v₀} ⊆ ⋃ k, E k := by
    intro ω hω
    by_contra hcon
    simp only [mem_iUnion, not_exists, hE, mem_ofPred_eq, not_and, not_lt] at hcon
    have hω' : ENNReal.ofReal (ξ / (1 - r) * Real.exp A) < PB10.envRg ξ (g ω) v₀ := hω
    refine absurd hω' (not_lt.2 ?_)
    -- the pathwise bound `R(v₀) ≤ ξ e^A / (1 − r)`
    have hcellb : ∀ k : ℕ, ∫⁻ w in Icc (v₀ - k - 1) (v₀ - k - 1 + 1),
        ENNReal.ofReal (Real.exp (-(ξ * (v₀ - w)))) * g ω w ≤ ENNReal.ofReal (Real.exp A * r ^ k) := by
      intro k
      have hpt : ∀ w ∈ Icc (v₀ - k - 1) (v₀ - k - 1 + 1),
          ENNReal.ofReal (Real.exp (-(ξ * (v₀ - w)))) * g ω w ≤ ENNReal.ofReal (Real.exp A * r ^ k) := by
        intro w hw
        have h1 : ENNReal.ofReal (Real.exp (-(ξ * (v₀ - w)))) ≤ ENNReal.ofReal (Real.exp (-(ξ * k))) := by
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have : (k : ℝ) ≤ v₀ - w := by linarith [hw.2]
          nlinarith
        have h2 := hcon k w hw
        calc ENNReal.ofReal (Real.exp (-(ξ * (v₀ - w)))) * g ω w
            ≤ ENNReal.ofReal (Real.exp (-(ξ * k))) * ENNReal.ofReal (Real.exp (A + ξ / 2 * k)) :=
              mul_le_mul' h1 h2
          _ = ENNReal.ofReal (Real.exp A * r ^ k) := by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hr, ← Real.exp_nat_mul,
                ← Real.exp_add]
              congr 2
              ring
      calc ∫⁻ w in Icc (v₀ - k - 1) (v₀ - k - 1 + 1), ENNReal.ofReal (Real.exp (-(ξ * (v₀ - w)))) * g ω w
          ≤ ∫⁻ _ in Icc (v₀ - k - 1) (v₀ - k - 1 + 1), ENNReal.ofReal (Real.exp A * r ^ k) :=
            setLIntegral_mono' measurableSet_Icc hpt
        _ = ENNReal.ofReal (Real.exp A * r ^ k) := by
            rw [setLIntegral_const, Real.volume_Icc, show v₀ - k - 1 + 1 - (v₀ - k - 1) = 1 by ring,
              ENNReal.ofReal_one, mul_one]
    have hsum : ∑' k : ℕ, ENNReal.ofReal (Real.exp A * r ^ k) = ENNReal.ofReal (Real.exp A / (1 - r)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
        ((summable_geometric_of_lt_one hr0 hr1).mul_left _), tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1,
        div_eq_mul_inv]
    calc PB10.envRg ξ (g ω) v₀
        = ENNReal.ofReal ξ * ∫⁻ w in Iic v₀, ENNReal.ofReal (Real.exp (-(ξ * (v₀ - w)))) * g ω w := rfl
      _ ≤ ENNReal.ofReal ξ * ∑' k : ℕ, ∫⁻ w in Icc (v₀ - k - 1) (v₀ - k - 1 + 1),
            ENNReal.ofReal (Real.exp (-(ξ * (v₀ - w)))) * g ω w := by
          gcongr
          exact (lintegral_mono_set (Iic_subset_iUnion_Icc v₀)).trans (lintegral_iUnion_le _ _)
      _ ≤ ENNReal.ofReal ξ * ∑' k : ℕ, ENNReal.ofReal (Real.exp A * r ^ k) := by
          gcongr with k
          exact hcellb k
      _ = ENNReal.ofReal (ξ / (1 - r) * Real.exp A) := by
          rw [hsum, ← ENNReal.ofReal_mul hξ.le]
          congr 1
          ring
  have hEk : ∀ k : ℕ, P (E k) ≤ ENNReal.ofReal (C * Real.exp (-(B * A)) * s ^ k) := by
    intro k
    refine (hcell (v₀ - k - 1) (A + ξ / 2 * k) (by have : 0 ≤ ξ / 2 * k := by positivity
                                                   linarith)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [hs, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  calc P {ω | ENNReal.ofReal (ξ / (1 - r) * Real.exp A) < PB10.envRg ξ (g ω) v₀}
      ≤ P (⋃ k, E k) := measure_mono hsub
    _ ≤ ∑' k, P (E k) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C * Real.exp (-(B * A)) * s ^ k) := ENNReal.tsum_le_tsum hEk
    _ = ENNReal.ofReal (C / (1 - s) * Real.exp (-(B * A))) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          ((summable_geometric_of_lt_one hs0 hs1).mul_left _), tsum_mul_left, tsum_geometric_of_lt_one hs0 hs1]
        congr 1
        rw [div_eq_mul_inv]
        ring

/-- **Now part** (twin of `ConformalDimension.Radial.PB10.palm_now_le` for an arbitrary measure `P` and marks `g`;
the proof is the subcritical one, which never used the law): Lemma B8.1 at the admissible configurations and the
configuration sum. -/
theorem now_le_gen (P : Measure Ω) (g : Ω → ℝ → ℝ≥0∞) {ξ : ℝ} (hξ : 0 < ξ)
    {ε δ ℓ c₅ A₀ C B' C₂ : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ) (hc₅1 : 1 ≤ c₅) (hc₅ξ : 2 / ξ ≤ c₅)
    (hsize : ξ * ℓ * Real.exp (ε * ℓ / 2) / (1 - Real.exp (-(ξ / 2 * ℓ))) ≤ Real.exp (ε * ℓ) / 2)
    (hA₀ : A₀ ≤ ε / 4 * ℓ) (hC : 0 ≤ C) (hβ' : 0 ≤ B' * (ε / 4 * ℓ) - Real.log 2) (hC₂ : 2 ≤ C₂)
    (n : ℕ) (hrange : (n : ℝ) * ℓ ≤ (C₂ - 2) * (ε / 4 * ℓ * (δ * n / (ε * (10 / ε + 8 * c₅)))))
    (hB8 : ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (u₀ U : ℝ),
        (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ 1 / (ε / 4) * A i) → (∀ i ∈ S, A₀ ≤ A i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + 1 * A i ≤ b j - 1 * A j ∨ c j + 1 * A j ≤ b i - 1 * A i) →
        (∀ i ∈ S, u₀ ≤ b i - 1 * A i ∧ c i + 1 * A i ≤ u₀ + U) →
        U ≤ C₂ * ∑ i ∈ S, A i →
        P {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i), ENNReal.ofReal (Real.exp (1 * A i)) < g ω u} ≤
          ENNReal.ofReal (C ^ S.card * Real.exp (-(B' * ∑ i ∈ S, A i))))
    (v₀ : ℝ) :
    P {ω | δ * n / 2 ≤ (((Finset.Icc 1 n).filter fun j : ℕ => ENNReal.ofReal (Real.exp (ε * ℓ) / 2) <
            PB10.nowPart ξ (g ω) v₀ (v₀ + j * ℓ)).card : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-((B' * (ε / 4 * ℓ) - Real.log 2) * (δ * n / (ε * (10 / ε + 8 * c₅))))) *
        (1 + C) ^ n) := by
  classical
  set a₀ := ε / 4 with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  set m₀ := δ * n / (ε * (10 / ε + 8 * c₅)) with hm₀
  set Adm := (Fintype.piFinset fun _ : Fin n => Finset.range (⌊2 + 2 * ξ * n / ε⌋₊ + 1)).filter
    (PB10.CfgAdm a₀ ℓ v₀ m₀) with hAdm
  set Ev : (Fin n → ℕ) → Set Ω := fun μ => {ω | ∀ i ∈ PB10.cfgSupp μ,
    ∃ u ∈ Icc (v₀ + (i : ℝ) * ℓ) (v₀ + ((i : ℝ) + 1) * ℓ),
      ENNReal.ofReal (Real.exp (1 * PB10.cfgA a₀ ℓ μ i)) < g ω u} with hEv
  have hsub : {ω | δ * n / 2 ≤ (((Finset.Icc 1 n).filter fun j : ℕ => ENNReal.ofReal (Real.exp (ε * ℓ) / 2) <
      PB10.nowPart ξ (g ω) v₀ (v₀ + j * ℓ)).card : ℝ)} ⊆ ⋃ μ ∈ Adm, Ev μ := by
    intro ω hω
    obtain ⟨μ, hμN, hadm, hwit⟩ := PB10.exists_cfg hξ hε hℓ hc₅1 hc₅ξ hsize (g ω) v₀ hω
    refine mem_iUnion₂.2 ⟨μ, Finset.mem_filter.2 ⟨hμN, hadm⟩, ?_⟩
    intro i hi
    obtain ⟨u, hu, hlt⟩ := hwit i hi
    exact ⟨u, hu, by rwa [one_mul]⟩
  have hev : ∀ μ ∈ Adm, P (Ev μ) ≤ ENNReal.ofReal (C ^ (Finset.univ.filter fun k => 0 < μ k).card *
      Real.exp (-(B' * a₀ * ℓ * ∑ k, (μ k : ℝ)))) := by
    intro μ hμ
    obtain ⟨hsep, hmass⟩ := (Finset.mem_filter.1 hμ).2
    have hA0 : ∀ i, 0 ≤ PB10.cfgA a₀ ℓ μ i := PB10.cfgA_nonneg μ ha₀0.le hℓ.le
    have hAge : ∀ i ∈ PB10.cfgSupp μ, a₀ * ℓ ≤ PB10.cfgA a₀ ℓ μ i := by
      intro i hi
      obtain ⟨hin, hpos⟩ := PB10.mem_cfgSupp.1 hi
      rw [PB10.cfgA_of_mem hin]
      have : (1 : ℝ) ≤ μ ⟨i, hin⟩ := by exact_mod_cast hpos
      exact le_mul_of_one_le_right (by positivity) this
    have hAle : ∀ i ∈ PB10.cfgSupp μ, PB10.cfgA a₀ ℓ μ i ≤ ∑ j ∈ PB10.cfgSupp μ, PB10.cfgA a₀ ℓ μ j :=
      fun i hi => Finset.single_le_sum (fun j _ => hA0 j) hi
    have hsumA : ∑ j ∈ PB10.cfgSupp μ, PB10.cfgA a₀ ℓ μ j = a₀ * ℓ * ∑ k, (μ k : ℝ) := PB10.sum_cfgA μ a₀ ℓ
    have h := hB8 (PB10.cfgSupp μ) (fun i => v₀ + (i : ℝ) * ℓ) (fun i => v₀ + ((i : ℝ) + 1) * ℓ)
      (PB10.cfgA a₀ ℓ μ)
      (v₀ - ∑ j ∈ PB10.cfgSupp μ, PB10.cfgA a₀ ℓ μ j) (n * ℓ + 2 * ∑ j ∈ PB10.cfgSupp μ, PB10.cfgA a₀ ℓ μ j)
      (fun i _ => by linarith)
      (fun i hi => by
        have := hAge i hi
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ ha₀0]
        nlinarith)
      (fun i hi => le_trans (by nlinarith) (hAge i hi))
      (fun i hi j hj hij => by simp only [one_mul]; exact hsep i hi j hj hij)
      (fun i hi => by
        have hin := (PB10.mem_cfgSupp.1 hi).1
        have h1 := hAle i hi
        have h2 := hA0 i
        have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hin
        have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        simp only [one_mul]
        constructor <;> nlinarith)
      (by
        rw [hsumA]
        have : (C₂ - 2) * (a₀ * ℓ * m₀) ≤ (C₂ - 2) * (a₀ * ℓ * ∑ k, (μ k : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass (by positivity)) (by linarith)
        nlinarith)
    have hEvμ : Ev μ = {ω | ∀ i ∈ PB10.cfgSupp μ, ∃ u ∈ Icc (v₀ + (i : ℝ) * ℓ) (v₀ + ((i : ℝ) + 1) * ℓ),
        ENNReal.ofReal (Real.exp (1 * PB10.cfgA a₀ ℓ μ i)) < g ω u} := rfl
    rw [hEvμ]
    refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [PB10.card_cfgSupp, hsumA]
    ring_nf
  have hsum_le : ∑ μ ∈ Adm, C ^ (Finset.univ.filter fun k => 0 < μ k).card *
      Real.exp (-(B' * a₀ * ℓ * ∑ k, (μ k : ℝ))) ≤
        Real.exp (-((B' * (ε / 4 * ℓ) - Real.log 2) * m₀)) * (1 + C) ^ n := by
    have hsub' : Adm ⊆ (Fintype.piFinset fun _ : Fin n => Finset.range (⌊2 + 2 * ξ * n / ε⌋₊ + 1)).filter
        (fun μ => m₀ ≤ ∑ k, (μ k : ℝ)) := by
      intro μ hμ
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hμ
      exact Finset.mem_filter.2 ⟨h1, h2.2⟩
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub' fun μ _ _ => by positivity) ?_
    have h := PB10.sum_cfg_le (n := n) (N := ⌊2 + 2 * ξ * n / ε⌋₊ + 1) (m₀ := m₀) hC hβ'
      (β := B' * a₀ * ℓ) (by rw [ha₀]; linarith)
    refine le_trans (le_of_eq ?_) h
    rfl
  calc P {ω | δ * n / 2 ≤ (((Finset.Icc 1 n).filter fun j : ℕ => ENNReal.ofReal (Real.exp (ε * ℓ) / 2) <
        PB10.nowPart ξ (g ω) v₀ (v₀ + j * ℓ)).card : ℝ)}
      ≤ P (⋃ μ ∈ Adm, Ev μ) := measure_mono hsub
    _ ≤ ∑ μ ∈ Adm, P (Ev μ) := measure_biUnion_finset_le Adm Ev
    _ ≤ ∑ μ ∈ Adm, ENNReal.ofReal (C ^ (Finset.univ.filter fun k => 0 < μ k).card *
          Real.exp (-(B' * a₀ * ℓ * ∑ k, (μ k : ℝ)))) := Finset.sum_le_sum hev
    _ = ENNReal.ofReal (∑ μ ∈ Adm, C ^ (Finset.univ.filter fun k => 0 < μ k).card *
          Real.exp (-(B' * a₀ * ℓ * ∑ k, (μ k : ℝ)))) :=
        (ENNReal.ofReal_sum_of_nonneg fun μ _ => by positivity).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hsum_le

/-- **Now part of (4.8)** (node `cd.prop.4.4#parameter-choice`, measure-generic): from Lemma 4.3 (the body of
`MarksBufferedStatementCrit`) with `c₀ = 1/a₀`, `c₁ = v = 1`, `C₂ = 2 + 1/(a₀c')`, `B' = (B + 1)/(a₀c')`
(`a₀ = ε/4`, `c' = δ/(εC₆)`, `C₆ = 10/ε + 8 max(1, 2/ξ)`), for `ℓ ≥ L₀`, every `n` and `v₀`:
`P[#{1 ≤ j ≤ n : now(v₀, v₀ + jℓ) > e^{εℓ}/2} ≥ δn/2] ≤ e^{−Bnℓ}`. -/
theorem nowCount_gen (P : Measure Ω) (g : Ω → ℝ → ℝ≥0∞) {ξ : ℝ} (hξ : 0 < ξ)
    (hMB : ∀ c₀ c₁ v C₂ B : ℝ, 0 < c₀ → 0 < c₁ → 0 < v → 1 ≤ C₂ → 0 < B →
      ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 ≤ C ∧
        ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (u₀ U : ℝ),
          (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ c₀ * A i) → (∀ i ∈ S, A₀ ≤ A i) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            c i + c₁ * A i ≤ b j - c₁ * A j ∨ c j + c₁ * A j ≤ b i - c₁ * A i) →
          (∀ i ∈ S, u₀ ≤ b i - c₁ * A i ∧ c i + c₁ * A i ≤ u₀ + U) →
          U ≤ C₂ * ∑ i ∈ S, A i →
          P {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i), ENNReal.ofReal (Real.exp (v * A i)) < g ω u} ≤
            ENNReal.ofReal (C ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i))))
    {ε δ B : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hB : 0 < B) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ ℓ : ℝ, L₀ ≤ ℓ → ∀ (n : ℕ) (v₀ : ℝ),
      P {ω | δ * n / 2 ≤ (((Finset.Icc 1 n).filter fun j : ℕ => ENNReal.ofReal (Real.exp (ε * ℓ) / 2) <
          PB10.nowPart ξ (g ω) v₀ (v₀ + j * ℓ)).card : ℝ)} ≤ ENNReal.ofReal (Real.exp (-(B * n * ℓ))) := by
  set a₀ := ε / 4 with ha₀
  set c₅ := max 1 (2 / ξ) with hc₅
  set C₆ := 10 / ε + 8 * c₅ with hC₆
  set c' := δ / (ε * C₆) with hc'
  set C₂ := 2 + 1 / (a₀ * c') with hC₂
  set B' := (B + 1) / (a₀ * c') with hB'
  have ha₀0 : 0 < a₀ := by positivity
  have hc₅1 : 1 ≤ c₅ := le_max_left _ _
  have hc₅ξ : 2 / ξ ≤ c₅ := le_max_right _ _
  have hC₆0 : 0 < C₆ := by positivity
  have hc'0 : 0 < c' := by positivity
  have hB'eq : B' * a₀ * c' = B + 1 := by rw [hB']; field_simp
  have hC₂2 : 2 ≤ C₂ := by
    have : 0 ≤ 1 / (a₀ * c') := by positivity
    linarith
  obtain ⟨A₀, C, hA₀, hC, hB8⟩ := hMB (1 / a₀) 1 1 C₂ B' (by positivity) one_pos one_pos (by linarith)
    (by positivity)
  set L₀ := max (max (A₀ / a₀) (Real.log (1 + C) + c' * Real.log 2))
    (max (2 * Real.log 2 / ξ) (32 * ξ / ε ^ 2)) with hL₀
  refine ⟨max L₀ 1, by positivity, ?_⟩
  intro ℓ hℓ n v₀
  have hℓ1 : 1 ≤ ℓ := le_trans (le_max_right _ _) hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hL₀ℓ : L₀ ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hℓA : A₀ / a₀ ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL₀ℓ
  have hℓC : Real.log (1 + C) + c' * Real.log 2 ≤ ℓ :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL₀ℓ
  have hℓ2 : 2 * Real.log 2 / ξ ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL₀ℓ
  have hℓ3 : 32 * ξ / ε ^ 2 ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL₀ℓ
  have hsize := PB10.size_of_large hξ hε hℓ2 hℓ3
  have hA₀ℓ : A₀ ≤ ε / 4 * ℓ := by rw [div_le_iff₀ ha₀0, ha₀] at hℓA; linarith
  have hlog1 : 0 ≤ Real.log (1 + C) := Real.log_nonneg (by linarith)
  have hβ' : 0 ≤ B' * (ε / 4 * ℓ) - Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : c' * Real.log 2 ≤ ℓ := by linarith
    have h2 : B' * (a₀ * ℓ) = (B + 1) * ℓ / c' := by
      rw [← hB'eq]; field_simp
    rw [← ha₀, h2, le_sub_iff_add_le, zero_add, le_div_iff₀ hc'0]
    nlinarith
  have hm₀ : δ * n / (ε * (10 / ε + 8 * c₅)) = c' * n := by rw [hc', hC₆]; ring
  have hrange : (n : ℝ) * ℓ ≤ (C₂ - 2) * (ε / 4 * ℓ * (δ * n / (ε * (10 / ε + 8 * c₅)))) := by
    have e : (C₂ - 2) * (a₀ * ℓ * (c' * n)) = n * ℓ := by
      rw [hC₂]; field_simp; ring
    rw [hm₀, ← ha₀, e]
  have hnow := now_le_gen P g hξ hε hℓ0 hc₅1 hc₅ξ hsize hA₀ℓ hC hβ' hC₂2 n hrange hB8 v₀
  rw [hm₀] at hnow
  exact hnow.trans (ENNReal.ofReal_le_ofReal (PB10.now_final (a₀ := ε / 4) n hC hB'eq hℓC))

/-- **Past part of (4.8)** (measure-generic, `ℓ` large): for `δ, B > 0` there are `L₀ ≥ 0`, `C ≥ 0` with
`P[R(v₀) > e^{ξδnℓ/2}/2] ≤ C e^{−Bnℓ}` for `ℓ ≥ L₀`, `n ≥ 1` and every `v₀` (`R = envRg ξ (g ω)`). -/
theorem pastCount_gen (P : Measure Ω) (g : Ω → ℝ → ℝ≥0∞) {ξ : ℝ} (hξ : 0 < ξ)
    (hMB : ∀ c₀ c₁ v C₂ B : ℝ, 0 < c₀ → 0 < c₁ → 0 < v → 1 ≤ C₂ → 0 < B →
      ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 ≤ C ∧
        ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (u₀ U : ℝ),
          (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ c₀ * A i) → (∀ i ∈ S, A₀ ≤ A i) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            c i + c₁ * A i ≤ b j - c₁ * A j ∨ c j + c₁ * A j ≤ b i - c₁ * A i) →
          (∀ i ∈ S, u₀ ≤ b i - c₁ * A i ∧ c i + c₁ * A i ≤ u₀ + U) →
          U ≤ C₂ * ∑ i ∈ S, A i →
          P {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i), ENNReal.ofReal (Real.exp (v * A i)) < g ω u} ≤
            ENNReal.ofReal (C ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i))))
    {δ B : ℝ} (hδ : 0 < δ) (hB : 0 < B) :
    ∃ L₀ C : ℝ, 0 ≤ L₀ ∧ 0 ≤ C ∧ ∀ ℓ : ℝ, L₀ ≤ ℓ → ∀ n : ℕ, 1 ≤ n → ∀ v₀ : ℝ,
      P {ω | ENNReal.ofReal (Real.exp (ξ * δ * n * ℓ / 2) / 2) < PB10.envRg ξ (g ω) v₀} ≤
        ENNReal.ofReal (C * Real.exp (-(B * n * ℓ))) := by
  set Bp := 2 * B / (ξ * δ) with hBp
  have hBp0 : 0 < Bp := by positivity
  obtain ⟨A₁, Cc, -, hCc, hcell⟩ := cell_tail_of_marks P g hMB hBp0
  have he : 0 < 1 - Real.exp (-(ξ / 2)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hK₀0 : 0 < ξ / (1 - Real.exp (-(ξ / 2))) := div_pos hξ he
  have hs : 0 < 1 - Real.exp (-(Bp * (ξ / 2))) := sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith))
  set Kp := Cc / (1 - Real.exp (-(Bp * (ξ / 2)))) *
    Real.exp (Bp * Real.log (2 * (ξ / (1 - Real.exp (-(ξ / 2)))))) with hKp
  refine ⟨max (2 * (A₁ + Real.log (2 * (ξ / (1 - Real.exp (-(ξ / 2)))))) / (ξ * δ)) 0, Kp,
    le_max_right _ _, by positivity, ?_⟩
  intro ℓ hℓ n hn v₀
  have hℓ0 : 0 ≤ ℓ := le_trans (le_max_right _ _) hℓ
  have hℓ1 := le_trans (le_max_left _ _) hℓ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ' : A₁ + Real.log (2 * (ξ / (1 - Real.exp (-(ξ / 2))))) ≤ ξ * δ * ℓ / 2 := by
    rw [div_le_iff₀ (by positivity)] at hℓ1; linarith
  set A := ξ * δ * n * ℓ / 2 - Real.log (2 * (ξ / (1 - Real.exp (-(ξ / 2))))) with hA
  have hAge : A₁ ≤ A := by
    have : ξ * δ * ℓ * 1 ≤ ξ * δ * ℓ * n := mul_le_mul_of_nonneg_left hn1 (by positivity)
    rw [hA]; nlinarith
  have hKA : ξ / (1 - Real.exp (-(ξ / 2))) * Real.exp A = Real.exp (ξ * δ * n * ℓ / 2) / 2 := by
    rw [hA, Real.exp_sub, Real.exp_log (by positivity)]
    have := hξ.ne'
    have := he.ne'
    field_simp
  have hpast := envRg_tail_of_cells P g hξ hCc hBp0 hcell v₀ A hAge
  rw [hKA] at hpast
  refine hpast.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [hKp, mul_assoc, ← Real.exp_add]
  congr 2
  rw [hA, hBp]
  have := hξ.ne'
  have := hδ.ne'
  field_simp
  ring

open Classical in
/-- **(4.8), measure-generic** (twin of `ConformalDimension.Radial.envelopeCount` for an arbitrary measure `P` and
marks `g`): from Lemma 4.3 alone, for `ε, δ, B > 0` there are `L₀ > 0`, `C ≥ 0` with
`P[#{1 ≤ j ≤ n : R(v₀ + jℓ) > e^{εℓ}} ≥ δn] ≤ C e^{−Bnℓ}` for `ℓ ≥ L₀`, `n ≥ 1` and every `v₀`. -/
theorem envelopeCount_gen (P : Measure Ω) (g : Ω → ℝ → ℝ≥0∞) {ξ : ℝ} (hξ : 0 < ξ)
    (hMB : ∀ c₀ c₁ v C₂ B : ℝ, 0 < c₀ → 0 < c₁ → 0 < v → 1 ≤ C₂ → 0 < B →
      ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 ≤ C ∧
        ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (u₀ U : ℝ),
          (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ c₀ * A i) → (∀ i ∈ S, A₀ ≤ A i) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            c i + c₁ * A i ≤ b j - c₁ * A j ∨ c j + c₁ * A j ≤ b i - c₁ * A i) →
          (∀ i ∈ S, u₀ ≤ b i - c₁ * A i ∧ c i + c₁ * A i ≤ u₀ + U) →
          U ≤ C₂ * ∑ i ∈ S, A i →
          P {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i), ENNReal.ofReal (Real.exp (v * A i)) < g ω u} ≤
            ENNReal.ofReal (C ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i)))) :
    ∀ ε δ B : ℝ, 0 < ε → 0 < δ → 0 < B →
      ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 ≤ C ∧ ∀ ℓ : ℝ, L₀ ≤ ℓ → ∀ n : ℕ, 1 ≤ n → ∀ v₀ : ℝ,
        P {ω | δ * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
            ENNReal.ofReal (Real.exp (ε * ℓ)) < PB10.envRg ξ (g ω) (v₀ + j * ℓ)).card} ≤
          ENNReal.ofReal (C * Real.exp (-(B * n * ℓ))) := by
  intro ε δ B hε hδ hB
  obtain ⟨L₁, hL₁, hnow⟩ := nowCount_gen P g hξ hMB hε hδ hB
  obtain ⟨L₂, Kp, -, hKp, hpast⟩ := pastCount_gen P g hξ hMB hδ hB
  refine ⟨max L₁ L₂, Kp + 1, lt_max_of_lt_left hL₁, by linarith, ?_⟩
  intro ℓ hℓ n hn v₀
  have hℓ1 : L₁ ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hℓ2 : L₂ ≤ ℓ := le_trans (le_max_right _ _) hℓ
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le hL₁ hℓ1
  have hincl : {ω | δ * n ≤ (((Finset.Icc 1 n).filter fun j : ℕ =>
      ENNReal.ofReal (Real.exp (ε * ℓ)) < PB10.envRg ξ (g ω) (v₀ + j * ℓ)).card : ℝ)} ⊆
      {ω | ENNReal.ofReal (Real.exp (ξ * δ * n * ℓ / 2) / 2) < PB10.envRg ξ (g ω) v₀} ∪
        {ω | δ * n / 2 ≤ (((Finset.Icc 1 n).filter fun j : ℕ => ENNReal.ofReal (Real.exp (ε * ℓ) / 2) <
          PB10.nowPart ξ (g ω) v₀ (v₀ + j * ℓ)).card : ℝ)} := by
    intro ω hω
    exact PB10.count_split hξ hε hδ hℓ0 hn (g ω) v₀ hω
  calc P {ω | δ * n ≤ (((Finset.Icc 1 n).filter fun j : ℕ =>
        ENNReal.ofReal (Real.exp (ε * ℓ)) < PB10.envRg ξ (g ω) (v₀ + j * ℓ)).card : ℝ)}
      ≤ P ({ω | ENNReal.ofReal (Real.exp (ξ * δ * n * ℓ / 2) / 2) < PB10.envRg ξ (g ω) v₀} ∪
        {ω | δ * n / 2 ≤ (((Finset.Icc 1 n).filter fun j : ℕ => ENNReal.ofReal (Real.exp (ε * ℓ) / 2) <
          PB10.nowPart ξ (g ω) v₀ (v₀ + j * ℓ)).card : ℝ)}) := measure_mono hincl
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Kp * Real.exp (-(B * n * ℓ))) + ENNReal.ofReal (Real.exp (-(B * n * ℓ))) :=
        add_le_add (hpast ℓ hℓ2 n hn v₀) (hnow ℓ hℓ1 n v₀)
    _ = ENNReal.ofReal ((Kp + 1) * Real.exp (-(B * n * ℓ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-- **Every moment from a tail** (no measurability of `f`: the level sets are replaced by measurable hulls): if
`P[f > e^m] ≤ K e^{−Bm}` for every `m ∈ ℕ` and `0 ≤ p < B`, then `∫ f^p dP ≤ P(univ) + K e^p/(1 − e^{p−B})`. -/
theorem lintegral_rpow_le_of_tail (P : Measure Ω) (f : Ω → ℝ≥0∞) {p B K : ℝ} (hp : 0 ≤ p) (hpB : p < B)
    (hK : 0 ≤ K)
    (htail : ∀ m : ℕ, P {ω | ENNReal.ofReal (Real.exp m) < f ω} ≤ ENNReal.ofReal (K * Real.exp (-(B * m)))) :
    ∫⁻ ω, f ω ^ p ∂P ≤ P univ + ENNReal.ofReal (K * Real.exp p / (1 - Real.exp (p - B))) := by
  set T : ℕ → Set Ω := fun m => toMeasurable P {ω | ENNReal.ofReal (Real.exp m) < f ω} with hT
  set c : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal (Real.exp (p * (m + 1))) with hc
  have hind : ∀ (ω : Ω) (m : ℕ), ENNReal.ofReal (Real.exp m) < f ω → (T m).indicator 1 ω = (1 : ℝ≥0∞) :=
    fun ω m hm => by
      rw [hT]
      simp only
      rw [indicator_of_mem (subset_toMeasurable P {ω | ENNReal.ofReal (Real.exp m) < f ω} hm), Pi.one_apply]
  have hpt : ∀ ω, f ω ^ p ≤ 1 + ∑' m, c m * (T m).indicator 1 ω := by
    intro ω
    rcases eq_or_lt_of_le hp with hp0 | hp0
    · rw [← hp0, ENNReal.rpow_zero]; exact le_self_add
    by_cases h1 : f ω ≤ 1
    · calc f ω ^ p ≤ 1 ^ p := ENNReal.rpow_le_rpow h1 hp
        _ = 1 := ENNReal.one_rpow p
        _ ≤ _ := le_self_add
    push Not at h1
    by_cases htop : f ω = ⊤
    · have hs : ∑' m, c m * (T m).indicator 1 ω = ⊤ := by
        refine top_unique ?_
        calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
          _ ≤ ∑' m, c m * (T m).indicator 1 ω := ENNReal.tsum_le_tsum fun m => by
              rw [hind ω m (htop ▸ ENNReal.ofReal_lt_top), mul_one]
              exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
      rw [hs, add_top]; exact le_top
    set y := (f ω).toReal with hy
    have hfy : f ω = ENNReal.ofReal y := (ENNReal.ofReal_toReal htop).symm
    have hy1 : 1 < y := by
      have h1' := h1
      rw [hfy] at h1'
      exact ENNReal.one_lt_ofReal.1 h1'
    have hlog : 0 < Real.log y := Real.log_pos hy1
    have hceil : 1 ≤ ⌈Real.log y⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hlog).ne'
    set m := ⌈Real.log y⌉₊ - 1 with hm
    have hm1 : (m : ℝ) + 1 = ⌈Real.log y⌉₊ := by
      rw [hm, Nat.cast_sub hceil]; push_cast; ring
    have hlt : (m : ℝ) < Real.log y := by
      have := Nat.ceil_lt_add_one hlog.le
      linarith
    have hle : Real.log y ≤ (m : ℝ) + 1 := by rw [hm1]; exact Nat.le_ceil _
    have hexc : ENNReal.ofReal (Real.exp m) < f ω := by
      rw [hfy]
      refine (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 ?_
      calc Real.exp m < Real.exp (Real.log y) := Real.exp_lt_exp.2 hlt
        _ = y := Real.exp_log (by linarith)
    calc f ω ^ p = ENNReal.ofReal (y ^ p) := by rw [hfy, ENNReal.ofReal_rpow_of_nonneg (by linarith) hp]
      _ ≤ c m := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.rpow_def_of_pos (by linarith)]
          exact Real.exp_le_exp.2 (by nlinarith)
      _ = c m * (T m).indicator 1 ω := by rw [hind ω m hexc, mul_one]
      _ ≤ ∑' m, c m * (T m).indicator 1 ω := ENNReal.le_tsum (f := fun m => c m * (T m).indicator 1 ω) m
      _ ≤ _ := le_add_self
  have hTm : ∀ m, MeasurableSet (T m) := fun m => measurableSet_toMeasurable _ _
  have hr0 : 0 ≤ Real.exp (p - B) := (Real.exp_pos _).le
  have hr1 : Real.exp (p - B) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  calc ∫⁻ ω, f ω ^ p ∂P ≤ ∫⁻ ω, (1 + ∑' m, c m * (T m).indicator 1 ω) ∂P := lintegral_mono hpt
    _ = P univ + ∑' m, c m * P (T m) := by
        rw [lintegral_add_left measurable_const, lintegral_one,
          lintegral_tsum fun m => ((measurable_one.indicator (hTm m)).const_mul _).aemeasurable]
        congr 1
        refine tsum_congr fun m => ?_
        rw [lintegral_const_mul _ (measurable_one.indicator (hTm m)), lintegral_indicator_one (hTm m)]
    _ ≤ P univ + ∑' m : ℕ, ENNReal.ofReal (K * Real.exp p * Real.exp (p - B) ^ m) := by
        gcongr with m
        rw [hT, measure_toMeasurable]
        refine (mul_le_mul' le_rfl (htail m)).trans (le_of_eq ?_)
        rw [hc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 1
        rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
    _ = P univ + ENNReal.ofReal (K * Real.exp p / (1 - Real.exp (p - B))) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
          ((summable_geometric_of_lt_one hr0 hr1).mul_left _), tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1,
          div_eq_mul_inv]

/-- **Past part, every scale** (probability measure): for `δ, B > 0` there is `C` with
`P[R(v₀) > e^{ξδx/2}/2] ≤ C e^{−Bx}` for every real `x` and every `v₀`. -/
theorem pastTail_all_gen (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → ℝ → ℝ≥0∞) {ξ : ℝ} (hξ : 0 < ξ)
    (hMB : ∀ c₀ c₁ v C₂ B : ℝ, 0 < c₀ → 0 < c₁ → 0 < v → 1 ≤ C₂ → 0 < B →
      ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 ≤ C ∧
        ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (u₀ U : ℝ),
          (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ c₀ * A i) → (∀ i ∈ S, A₀ ≤ A i) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            c i + c₁ * A i ≤ b j - c₁ * A j ∨ c j + c₁ * A j ≤ b i - c₁ * A i) →
          (∀ i ∈ S, u₀ ≤ b i - c₁ * A i ∧ c i + c₁ * A i ≤ u₀ + U) →
          U ≤ C₂ * ∑ i ∈ S, A i →
          P {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i), ENNReal.ofReal (Real.exp (v * A i)) < g ω u} ≤
            ENNReal.ofReal (C ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i))))
    {δ B : ℝ} (hδ : 0 < δ) (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v₀ : ℝ,
      P {ω | ENNReal.ofReal (Real.exp (ξ * δ * x / 2) / 2) < PB10.envRg ξ (g ω) v₀} ≤
        ENNReal.ofReal (C * Real.exp (-(B * x))) := by
  set Bp := 2 * B / (ξ * δ) with hBp
  have hBp0 : 0 < Bp := by positivity
  obtain ⟨A₁, Cc, -, hCc, hcell⟩ := cell_tail_of_marks P g hMB hBp0
  have he : 0 < 1 - Real.exp (-(ξ / 2)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hK₀0 : 0 < ξ / (1 - Real.exp (-(ξ / 2))) := div_pos hξ he
  have hs : 0 < 1 - Real.exp (-(Bp * (ξ / 2))) := sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith))
  set Kp := Cc / (1 - Real.exp (-(Bp * (ξ / 2)))) *
    Real.exp (Bp * Real.log (2 * (ξ / (1 - Real.exp (-(ξ / 2)))))) with hKp
  have hKp0 : 0 ≤ Kp := by positivity
  set T₀ := 2 * (A₁ + Real.log (2 * (ξ / (1 - Real.exp (-(ξ / 2)))))) / (ξ * δ) with hT₀
  refine ⟨max Kp (Real.exp (B * T₀)), le_trans hKp0 (le_max_left _ _), fun x v₀ => ?_⟩
  by_cases hx : T₀ ≤ x
  · have hx' : A₁ + Real.log (2 * (ξ / (1 - Real.exp (-(ξ / 2))))) ≤ ξ * δ * x / 2 := by
      rw [hT₀, div_le_iff₀ (by positivity)] at hx; linarith
    set A := ξ * δ * x / 2 - Real.log (2 * (ξ / (1 - Real.exp (-(ξ / 2))))) with hA
    have hAge : A₁ ≤ A := by rw [hA]; linarith
    have hKA : ξ / (1 - Real.exp (-(ξ / 2))) * Real.exp A = Real.exp (ξ * δ * x / 2) / 2 := by
      rw [hA, Real.exp_sub, Real.exp_log (by positivity)]
      have := hξ.ne'
      have := he.ne'
      field_simp
    have hpast := envRg_tail_of_cells P g hξ hCc hBp0 hcell v₀ A hAge
    rw [hKA] at hpast
    refine hpast.trans (ENNReal.ofReal_le_ofReal ?_)
    have e : Cc / (1 - Real.exp (-(Bp * (ξ / 2)))) * Real.exp (-(Bp * A)) = Kp * Real.exp (-(B * x)) := by
      rw [hKp, mul_assoc, ← Real.exp_add]
      congr 2
      rw [hA, hBp]
      have := hξ.ne'
      have := hδ.ne'
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · push Not at hx
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 : ℝ) ≤ Real.exp (B * T₀) * Real.exp (-(B * x)) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      _ ≤ max Kp (Real.exp (B * T₀)) * Real.exp (-(B * x)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end Generic

/-! ### (b) The comparisons `S/J ≤ R`, `J/A ≤ R` on `critGood` -/

section Geometry

variable {d : ℕ} {ξ : ℝ} {ω : envSpace d}

/-- `J_{t(u)} = e^{ξu} J_0` on `critGood` (twin of `ConformalDimension.Radial.jInt_tClock` at `a = 0`). -/
theorem jInt_tClock_crit (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (u : ℝ) :
    jInt ξ ω (tClock ξ 0 ω u) = Real.exp (ξ * u) * jInt ξ ω 0 := by
  have h := PathMeasure.uClock_tClock hξ hω u
  rw [uClock_of_mem hω.1.1] at h
  have h0 := jInt_pos_crit hω 0
  have hpos : 0 < jInt ξ ω (tClock ξ 0 ω u) / jInt ξ ω 0 := div_pos (jInt_pos_crit hω _) h0
  have hlog : Real.log (jInt ξ ω (tClock ξ 0 ω u) / jInt ξ ω 0) = ξ * u := by
    have h' : ξ * (ξ⁻¹ * Real.log (jInt ξ ω (tClock ξ 0 ω u) / jInt ξ ω 0)) = ξ * u := by rw [h]
    rw [← h', ← mul_assoc, mul_inv_cancel₀ hξ.ne', one_mul]
  have := Real.exp_log hpos
  rw [hlog] at this
  rw [this]
  field_simp

/-- `J_t = e^{ξ u(t)} J_0` on `critGood`. -/
theorem jInt_eq_exp_uClock_crit (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (t : ℝ) :
    jInt ξ ω t = Real.exp (ξ * uClock ξ 0 ω t) * jInt ξ ω 0 := by
  have h := jInt_tClock_crit hξ hω (uClock ξ 0 ω t)
  rwa [PathMeasure.tClock_uClock hξ hω] at h

/-- **The envelope in physical time at `a = 0`** (twin of `PB10.ofReal_jInt_mul_lintegral_tClock`): on `critGood`,
`J_{t(u)} · ξ ∫_{−∞}^u e^{−ξ(u−w)} g(t(w)) dw = ∫_{−∞}^{t(u)} e^{ξ w(s)} g(s) ds` (CD l. 654: `e^{ξW_t} dt = dJ =
ξ J du`). -/
theorem ofReal_jInt_mul_lintegral_tClock_crit (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (g : ℝ → ℝ≥0∞) (u : ℝ) :
    ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) *
        (ENNReal.ofReal ξ * ∫⁻ w in Iic u, ENNReal.ofReal (Real.exp (-(ξ * (u - w)))) * g (tClock ξ 0 ω w)) =
      ∫⁻ s in Iic (tClock ξ 0 ω u), ENNReal.ofReal (Real.exp (ξ * ω.1 s)) * g s := by
  set t := tClock ξ 0 ω u with ht
  have himage : uClock ξ 0 ω '' Iic t = Iic u := by
    rw [← PathMeasure.coe_uIso hξ hω, OrderIso.image_Iic, PathMeasure.coe_uIso, ht,
      PathMeasure.uClock_tClock hξ hω]
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul (s := Iic t) (f := uClock ξ 0 ω)
    (f' := fun s => qProc ξ ω s / ξ) measurableSet_Iic
    (fun x _ => (PathMeasure.hasDerivAt_uClock hξ hω x).hasDerivWithinAt)
    (strictMono_uClock_crit hξ hω).injective.injOn
    (fun w => ENNReal.ofReal (Real.exp (-(ξ * (u - w)))) * g (tClock ξ 0 ω w))
  rw [himage] at hcv
  rw [hcv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Iic fun s _ => ?_
  simp only [PathMeasure.tClock_uClock hξ hω]
  have hJt : 0 < jInt ξ ω t := jInt_pos_crit hω t
  have hJs : 0 < jInt ξ ω s := jInt_pos_crit hω s
  have hJ0 : 0 < jInt ξ ω 0 := jInt_pos_crit hω 0
  have hq : 0 < qProc ξ ω s := PathMeasure.qProc_pos hω s
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hJt.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hJt' : jInt ξ ω t = Real.exp (ξ * u) * jInt ξ ω 0 := jInt_tClock_crit hξ hω u
  have hJs' : jInt ξ ω s = Real.exp (ξ * uClock ξ 0 ω s) * jInt ξ ω 0 := jInt_eq_exp_uClock_crit hξ hω s
  rw [abs_of_pos (div_pos hq hξ), qProc, hJt', hJs', show -(ξ * (u - uClock ξ 0 ω s)) =
    ξ * uClock ξ 0 ω s - ξ * u by ring, Real.exp_sub]
  have e1 := Real.exp_pos (ξ * u)
  have e2 := Real.exp_pos (ξ * uClock ξ 0 ω s)
  field_simp

/-- `J_{t(u)} R(u) = ∫_{−∞}^{t(u)} e^{ξ w(s)} M(s) ds` on `critGood`. -/
theorem ofReal_jInt_mul_envR_crit [NeZero d] {γ : ℝ} {L : DistRd d → ContMetric d} (hξ : 0 < ξ)
    (hω : ω ∈ critGood d ξ) (u : ℝ) :
    ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) * envR L 0 γ ξ ω u =
      ∫⁻ s in Iic (tClock ξ 0 ω u), ENNReal.ofReal (Real.exp (ξ * ω.1 s)) * Marks.envMark L 0 γ ξ s ω :=
  ofReal_jInt_mul_lintegral_tClock_crit hξ hω (fun s => Marks.envMark L 0 γ ξ s ω) u

/-- `J_t = ∫_{−∞}^t e^{ξ w}` as a lower integral, on `critGood`. -/
theorem ofReal_jInt_eq_lintegral_crit (hω : ω ∈ critGood d ξ) (t : ℝ) :
    ENNReal.ofReal (jInt ξ ω t) = ∫⁻ s in Iic t, ENNReal.ofReal (Real.exp (ξ * ω.1 s)) := by
  rw [jInt, ofReal_integral_eq_lintegral_ofReal (integrableOn_expPath_Iic_crit hω t)
    (ae_of_all _ fun s => (Real.exp_pos _).le)]

/-- **Proposition 4.4 (b), pathwise at `a = 0`** (`c_E = 5`; twin of `PB10.envelope_geometry_pathwise`): on
`critGood`, for a proper length metric `D` whose cell marks are the local marks. -/
theorem envelope_geometry_pathwise_crit [NeZero d] (hd : 2 ≤ d) {γ : ℝ} {L : DistRd d → ContMetric d}
    (hLm : Measurable L) (hξ : 0 < ξ) {D : ContMetric d} (hDL : D.IsLength) [ProperSpace D.Space]
    (hω : ω ∈ critGood d ξ)
    (hmark : ∀ t : ℝ, Marks.envMark L 0 γ ξ t ω =
      Marks.cellMark D (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ (-ξ * ω.1 t)) (u : ℝ) :
    (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + 5) ≤ ‖q‖ →
        ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) ≤ envR L 0 γ ξ ω u * ENNReal.ofReal (D.1 (0, q))) ∧
      (∀ ρ : ℝ, ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) * envR L 0 γ ξ ω u ≤ ENNReal.ofReal ρ →
        Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - 5)) ⊆ Hull.hullClosed D 0 ρ) := by
  have h1 : Measurable fun s : ℝ => ((s, ω) : ℝ × envSpace d) := measurable_id.prodMk measurable_const
  have h3 := (Marks.measurable_envMark hLm 0 γ ξ).comp h1
  have hMm : Measurable fun s => Marks.envMark L 0 γ ξ s ω := h3
  have hJ0 : ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) ≠ 0 := (ENNReal.ofReal_pos.2 (jInt_pos_crit hω _)).ne'
  have hJ := ofReal_jInt_eq_lintegral_crit hω (tClock ξ 0 ω u)
  have hW := ofReal_jInt_mul_envR_crit (γ := γ) (L := L) hξ hω u
  have hM1 : ∀ s, 1 ≤ Marks.envMark L 0 γ ξ s ω := fun s => Marks.one_le_markRaw _
  exact PB10.envelope_geometry_abstract (ξ := ξ) (Θ := Marks.envPhase ω) (t := tClock ξ 0 ω u)
    (w := fun s => ω.1 s) (M := fun s => Marks.envMark L 0 γ ξ s ω)
    (J := ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u))) (R := envR L 0 γ ξ ω u)
    hd hDL ω.1.continuous hMm hM1 hmark hJ0 ENNReal.ofReal_ne_top hJ hW

end Geometry

/-! ### The critical instances -/

section Crit

variable {d : ℕ} [NeZero d] {ξ γ : ℝ} {L : DistRd d → ContMetric d}

open Classical in
/-- **(4.8) under `critLaw`** (body of `EnvelopeCountStatementCrit d ξ γ L`) from Lemma 4.3 (body of
`MarksBufferedStatementCrit d ξ γ L`). -/
theorem envelopeCount_crit_of_marks (hξ : 0 < ξ)
    (hMB : ∀ c₀ c₁ v C₂ B : ℝ, 0 < c₀ → 0 < c₁ → 0 < v → 1 ≤ C₂ → 0 < B →
      ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 ≤ C ∧
        ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (u₀ U : ℝ),
          (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ c₀ * A i) → (∀ i ∈ S, A₀ ≤ A i) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            c i + c₁ * A i ≤ b j - c₁ * A j ∨ c j + c₁ * A j ≤ b i - c₁ * A i) →
          (∀ i ∈ S, u₀ ≤ b i - c₁ * A i ∧ c i + c₁ * A i ≤ u₀ + U) →
          U ≤ C₂ * ∑ i ∈ S, A i →
          critLaw d ξ (Field.residualLaw d)
              {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
                ENNReal.ofReal (Real.exp (v * A i)) < Marks.envMark L 0 γ ξ (tClock ξ 0 ω u) ω} ≤
            ENNReal.ofReal (C ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i)))) :
    (∀ ε δ B : ℝ, 0 < ε → 0 < δ → 0 < B →
      ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 ≤ C ∧ ∀ ℓ : ℝ, L₀ ≤ ℓ → ∀ n : ℕ, 1 ≤ n → ∀ v₀ : ℝ,
        critLaw d ξ (Field.residualLaw d)
            {ω | δ * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
              ENNReal.ofReal (Real.exp (ε * ℓ)) < envR L 0 γ ξ ω (v₀ + j * ℓ)).card} ≤
          ENNReal.ofReal (C * Real.exp (-(B * n * ℓ)))) :=
  envelopeCount_gen (critLaw d ξ (Field.residualLaw d)) (fun ω w => Marks.envMark L 0 γ ξ (tClock ξ 0 ω w) ω) hξ hMB

/-- **Proposition 4.4 (b) under `critLaw`** (body of `EnvelopeGeometryStatementCrit d ξ γ L`, with the structure
`IsCellMarkMetricCrit` replaced by its three fields `mark_eq`, `isLength`, `proper`), `c_E = 5`. -/
theorem envelopeGeometry_crit_fields (hd : 2 ≤ d) (hξ : 0 < ξ) (hLm : Measurable L) :
    (∃ cE : ℝ, 0 ≤ cE ∧ ∀ D' : envSpace d → ContMetric d,
      (∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ t : ℝ,
        Marks.envMark L 0 γ ξ t ω = Marks.cellMark (D' ω) (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ (-ξ * ω.1 t)) →
      (∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), (D' ω).IsLength) →
      (∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ProperSpace (D' ω).Space) →
      ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ u : ℝ,
        (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + cE) ≤ ‖q‖ →
          ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) ≤ envR L 0 γ ξ ω u * ENNReal.ofReal ((D' ω).1 (0, q))) ∧
        (∀ ρ : ℝ, ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) * envR L 0 γ ξ ω u ≤ ENNReal.ofReal ρ →
          Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - cE)) ⊆ Hull.hullClosed (D' ω) 0 ρ)) := by
  refine ⟨5, by norm_num, fun D' hmark hlen hprop => ?_⟩
  filter_upwards [hmark, hlen, hprop, (ae_critGood_critLaw (μG := Field.residualLaw d) hξ).2] with ω hm hl hp hg u
  exact Envelope.envelope_geometry_pathwise_crit hd hLm hξ hl hg hm u

end Crit

end Envelope

/-! ### Headline (unfolded) and node theorems -/

variable {d : ℕ} [NeZero d] {ξ : ℝ} {D L : DistRd d → ContMetric d}

open Classical in
/-- **Proposition 4.4 at `a = 0`** (graph node `cd.prop.4.4`, contract `cd.prop.4.4@crit-1`; CD l. 617–626, proof
l. 628–655; blueprint CD-R §R9). The plan headline `envelope_crit` (`planning/drafts/PLAN-CD/ProbeR.lean`) with R12a's
interface definitions unfolded verbatim: the hypothesis is the body of `MarksBufferedStatementCrit d ξ √(2d) L`, the
conclusion is `EnvelopeCountStatementCrit ∧ EnvelopeGeometryStatementCrit` with the structure `IsCellMarkMetricCrit`
replaced by its three fields. No predecessor headline is needed; `hD` is not used (kept verbatim from the plan).
Plug-in once R12a's `Interfaces.lean` lands (checked in `planning/drafts/P-CD-R9/PlugCheck.lean`):
`obtain ⟨hc, cE, hcE, hg⟩ := envelope_crit_of hd hξ hD hL hMB;
exact ⟨hc, cE, hcE, fun D' hD' => hg D' hD'.mark_eq hD'.isLength hD'.proper⟩`. -/
theorem envelope_crit_of (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hL : Covariant.IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L)
    (hMB : ∀ c₀ c₁ v C₂ B : ℝ, 0 < c₀ → 0 < c₁ → 0 < v → 1 ≤ C₂ → 0 < B →
      ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 ≤ C ∧
        ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (u₀ U : ℝ),
          (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ c₀ * A i) → (∀ i ∈ S, A₀ ≤ A i) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            c i + c₁ * A i ≤ b j - c₁ * A j ∨ c j + c₁ * A j ≤ b i - c₁ * A i) →
          (∀ i ∈ S, u₀ ≤ b i - c₁ * A i ∧ c i + c₁ * A i ≤ u₀ + U) →
          U ≤ C₂ * ∑ i ∈ S, A i →
          critLaw d ξ (Field.residualLaw d)
              {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
                ENNReal.ofReal (Real.exp (v * A i)) < Marks.envMark L 0 (Real.sqrt (2 * d)) ξ (tClock ξ 0 ω u) ω} ≤
            ENNReal.ofReal (C ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i)))) :
    (∀ ε δ B : ℝ, 0 < ε → 0 < δ → 0 < B →
      ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 ≤ C ∧ ∀ ℓ : ℝ, L₀ ≤ ℓ → ∀ n : ℕ, 1 ≤ n → ∀ v₀ : ℝ,
        critLaw d ξ (Field.residualLaw d)
            {ω | δ * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
              ENNReal.ofReal (Real.exp (ε * ℓ)) < envR L 0 (Real.sqrt (2 * d)) ξ ω (v₀ + j * ℓ)).card} ≤
          ENNReal.ofReal (C * Real.exp (-(B * n * ℓ)))) ∧
    (∃ cE : ℝ, 0 ≤ cE ∧ ∀ D' : envSpace d → ContMetric d,
      (∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ t : ℝ,
        Marks.envMark L 0 (Real.sqrt (2 * d)) ξ t ω = Marks.cellMark (D' ω) (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ (-ξ * ω.1 t)) →
      (∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), (D' ω).IsLength) →
      (∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ProperSpace (D' ω).Space) →
      ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ u : ℝ,
        (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + cE) ≤ ‖q‖ →
          ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) ≤ envR L 0 (Real.sqrt (2 * d)) ξ ω u * ENNReal.ofReal ((D' ω).1 (0, q))) ∧
        (∀ ρ : ℝ, ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) * envR L 0 (Real.sqrt (2 * d)) ξ ω u ≤ ENNReal.ofReal ρ →
          Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - cE)) ⊆ Hull.hullClosed (D' ω) 0 ρ)) :=
by
  have _ := hD
  exact ⟨Envelope.envelopeCount_crit_of_marks hξ hMB, Envelope.envelopeGeometry_crit_fields hd hξ hL.1⟩

/-- **Node `cd.prop.4.4#initial-tail`** (contract `cd.prop.4.4#initial-tail@crit-1`; CD l. 628–630). Under Lemma 4.3
(body of `MarksBufferedStatementCrit d ξ γ L`), uniformly in the deterministic origin `v₀`:
1. the tail `P_*[R(v₀) > K₀ e^A] ≤ C e^{−BA}` for every `B > 0` and `A ≥ A₁` (`K₀ = ξ/(1 − e^{−ξ/2})`);
2. every positive moment: `E_* R(v₀)^p ≤ K` for every `p ≥ 0`;
3. the past part of (4.8): `P_*[R(v₀) > e^{ξδnℓ/2}/2] ≤ C e^{−Bnℓ}` for all `ℓ`, `n` (by `PB10.count_split`, this is
   the event that the contribution of `v < v₀` causes at least `δn/2` exceedances).
Route: single cells of Lemma 4.3 (`Envelope.cell_tail_of_marks`) instead of the moments of `M(0)` and the stationarity
of the marks (GCR in report P-CD-R9). -/
theorem prop44_initialTail_crit {γ : ℝ} (hξ : 0 < ξ)
    (hMB : ∀ c₀ c₁ v C₂ B : ℝ, 0 < c₀ → 0 < c₁ → 0 < v → 1 ≤ C₂ → 0 < B →
      ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 ≤ C ∧
        ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (u₀ U : ℝ),
          (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ c₀ * A i) → (∀ i ∈ S, A₀ ≤ A i) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            c i + c₁ * A i ≤ b j - c₁ * A j ∨ c j + c₁ * A j ≤ b i - c₁ * A i) →
          (∀ i ∈ S, u₀ ≤ b i - c₁ * A i ∧ c i + c₁ * A i ≤ u₀ + U) →
          U ≤ C₂ * ∑ i ∈ S, A i →
          critLaw d ξ (Field.residualLaw d)
              {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
                ENNReal.ofReal (Real.exp (v * A i)) < Marks.envMark L 0 γ ξ (tClock ξ 0 ω u) ω} ≤
            ENNReal.ofReal (C ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i)))) :
    (∀ B : ℝ, 0 < B → ∃ A₁ C : ℝ, 0 ≤ C ∧ ∀ v₀ A : ℝ, A₁ ≤ A →
      critLaw d ξ (Field.residualLaw d)
          {ω | ENNReal.ofReal (ξ / (1 - Real.exp (-(ξ / 2))) * Real.exp A) < envR L 0 γ ξ ω v₀} ≤
        ENNReal.ofReal (C * Real.exp (-(B * A)))) ∧
    (∀ p : ℝ, 0 ≤ p → ∃ K : ℝ, ∀ v₀ : ℝ,
      ∫⁻ ω, envR L 0 γ ξ ω v₀ ^ p ∂(critLaw d ξ (Field.residualLaw d)) ≤ ENNReal.ofReal K) ∧
    (∀ δ B : ℝ, 0 < δ → 0 < B → ∃ C : ℝ, 0 ≤ C ∧ ∀ (ℓ : ℝ) (n : ℕ) (v₀ : ℝ),
      critLaw d ξ (Field.residualLaw d)
          {ω | ENNReal.ofReal (Real.exp (ξ * δ * n * ℓ / 2) / 2) < envR L 0 γ ξ ω v₀} ≤
        ENNReal.ofReal (C * Real.exp (-(B * n * ℓ)))) := by
  have := isProbabilityMeasure_critLaw hξ (Field.residualLaw d)
  set P := critLaw d ξ (Field.residualLaw d) with hP
  set g : envSpace d → ℝ → ℝ≥0∞ := fun ω w => Marks.envMark L 0 γ ξ (tClock ξ 0 ω w) ω with hg
  have hall : ∀ δ B : ℝ, 0 < δ → 0 < B → ∃ C : ℝ, 0 ≤ C ∧ ∀ x v₀ : ℝ,
      P {ω | ENNReal.ofReal (Real.exp (ξ * δ * x / 2) / 2) < envR L 0 γ ξ ω v₀} ≤
        ENNReal.ofReal (C * Real.exp (-(B * x))) := fun δ B hδ hB =>
    Envelope.pastTail_all_gen P g hξ hMB hδ hB
  refine ⟨fun B hB => ?_, fun p hp => ?_, fun δ B hδ hB => ?_⟩
  · obtain ⟨A₁, C, -, hC, hcell⟩ := Envelope.cell_tail_of_marks P g hMB hB
    exact ⟨A₁, C / (1 - Real.exp (-(B * (ξ / 2)))), by
      have : 0 < 1 - Real.exp (-(B * (ξ / 2))) := sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith))
      positivity, fun v₀ A hA => Envelope.envRg_tail_of_cells P g hξ hC hB hcell v₀ A hA⟩
  · obtain ⟨C, hC, h⟩ := hall (2 / ξ) (p + 1) (by positivity) (by linarith)
    refine ⟨1 + C * Real.exp p / (1 - Real.exp (p - (p + 1))), fun v₀ => ?_⟩
    have htail : ∀ m : ℕ, P {ω | ENNReal.ofReal (Real.exp m) < envR L 0 γ ξ ω v₀} ≤
        ENNReal.ofReal (C * Real.exp (-((p + 1) * m))) := by
      intro m
      refine le_trans (measure_mono fun ω hω => ?_) (h m v₀)
      have hω' : ENNReal.ofReal (Real.exp m) < envR L 0 γ ξ ω v₀ := hω
      have e : ξ * (2 / ξ) * (m : ℝ) / 2 = m := by field_simp
      show ENNReal.ofReal (Real.exp (ξ * (2 / ξ) * m / 2) / 2) < envR L 0 γ ξ ω v₀
      rw [e]
      refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hω'
      linarith [Real.exp_pos (m : ℝ)]
    have hmom := Envelope.lintegral_rpow_le_of_tail P (fun ω => envR L 0 γ ξ ω v₀) hp (by linarith) hC htail
    rw [measure_univ] at hmom
    have hr : 0 < 1 - Real.exp (p - (p + 1)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
    refine hmom.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  · obtain ⟨C, hC, h⟩ := hall δ B hδ hB
    refine ⟨C, hC, fun ℓ n v₀ => ?_⟩
    have e1 : ξ * δ * n * ℓ / 2 = ξ * δ * (n * ℓ) / 2 := by ring
    have e2 : B * n * ℓ = B * (n * ℓ) := by ring
    rw [e1, e2]
    exact h (n * ℓ) v₀

/-- **Node `cd.prop.4.4#witness-selection`** (contract `cd.prop.4.4#witness-selection@crit-1`; CD l. 631–640),
pathwise for every environment `ω`, for `ℓ` large (`ℓ ≥ 2 log 2/ξ`, `ℓ ≥ 32ξ/ε²`, which gives
`C e^{εℓ/2} ≤ e^{εℓ}/2`): (1) every exceedance of the now part (not caused by `v < v₀`) at `v₀ + jℓ` has a preceding
witness cell `I_k = (v₀ + kℓ, v₀ + (k+1)ℓ]`, `k < j`, with `sup_{I_k} M(t(·)) > e^{εℓ/2 + (ξ/2)(j − 1 − k)ℓ}`;
(2) Vitali selection: a family of intervals `[x_j ± r_j]` around grid points has a pairwise separated subfamily `U`
whose enlargements cover, with `#T ≤ Σ_{j ∈ U} (8 r_j/ℓ + 1)` (generic `PB10.exists_witness`,
`PB10.exists_vitali_count`). -/
theorem prop44_witnessSelection_crit {γ : ℝ} (L : DistRd d → ContMetric d) (hξ : 0 < ξ) {ε ℓ : ℝ} (hε : 0 < ε)
    (h1 : 2 * Real.log 2 / ξ ≤ ℓ) (h2 : 32 * ξ / ε ^ 2 ≤ ℓ) (ω : envSpace d) (v₀ : ℝ) :
    (∀ j : ℕ, ENNReal.ofReal (Real.exp (ε * ℓ) / 2) <
        PB10.nowPart ξ (fun w => Marks.envMark L 0 γ ξ (tClock ξ 0 ω w) ω) v₀ (v₀ + j * ℓ) →
      ∃ k < j, ∃ w ∈ Ioc (v₀ + k * ℓ) (v₀ + (k + 1) * ℓ),
        ENNReal.ofReal (Real.exp (ε * ℓ / 2 + ξ / 2 * ((j - 1 - k : ℕ) : ℝ) * ℓ)) <
          Marks.envMark L 0 γ ξ (tClock ξ 0 ω w) ω) ∧
    (∀ (T : Finset ℕ) (x r : ℕ → ℝ), (∀ j ∈ T, 0 ≤ r j) → (∀ j ∈ T, |v₀ + j * ℓ - x j| ≤ r j) →
      ∃ U ⊆ T, (∀ i ∈ U, ∀ j ∈ U, i ≠ j → r i + r j < |x i - x j|) ∧
        (T.card : ℝ) ≤ ∑ j ∈ U, (8 * r j / ℓ + 1)) := by
  have hℓ : 0 < ℓ := lt_of_lt_of_le (by positivity) h2
  exact ⟨fun j h => PB10.exists_witness hξ hℓ (PB10.size_of_large hξ hε h1 h2) _ v₀ h,
    fun T x r hr hpt => PB10.exists_vitali_count T hℓ v₀ x r hr hpt⟩

/-- **Node `cd.prop.4.4#height-rounding`** (contract `cd.prop.4.4#height-rounding@crit-1`; CD l. 641–644), pathwise:
on the event of at least `δn/2` exceedances of the now part, there is a configuration `μ` (levels `≤ ⌊2 + 2ξn/ε⌋`)
with heights `A_k = a₀ℓμ_k` (`a₀ = ε/4`, `PB10.cfgA`), admissible (`PB10.CfgAdm`: the buffered cells
`[v₀ + kℓ − A_k, v₀ + (k+1)ℓ + A_k]` pairwise separated, mass `Σμ_k ≥ cn` with `c = δ/(ε(10/ε + 8 max(1, 2/ξ)))`),
every selected cell containing a point with `M(t(u)) > e^{A_k}` (generic `PB10.exists_cfg`). -/
theorem prop44_heightRounding_crit {γ : ℝ} (L : DistRd d → ContMetric d) (hξ : 0 < ξ) {ε δ ℓ : ℝ} (hε : 0 < ε)
    (h1 : 2 * Real.log 2 / ξ ≤ ℓ) (h2 : 32 * ξ / ε ^ 2 ≤ ℓ) (ω : envSpace d) (v₀ : ℝ) {n : ℕ}
    (hT : δ * n / 2 ≤ (((Finset.Icc 1 n).filter fun j : ℕ => ENNReal.ofReal (Real.exp (ε * ℓ) / 2) <
      PB10.nowPart ξ (fun w => Marks.envMark L 0 γ ξ (tClock ξ 0 ω w) ω) v₀ (v₀ + j * ℓ)).card : ℝ)) :
    ∃ μ ∈ Fintype.piFinset (fun _ : Fin n => Finset.range (⌊2 + 2 * ξ * n / ε⌋₊ + 1)),
      PB10.CfgAdm (ε / 4) ℓ v₀ (δ * n / (ε * (10 / ε + 8 * max 1 (2 / ξ)))) μ ∧
      ∀ i ∈ PB10.cfgSupp μ, ∃ u ∈ Icc (v₀ + (i : ℝ) * ℓ) (v₀ + ((i : ℝ) + 1) * ℓ),
        ENNReal.ofReal (Real.exp (PB10.cfgA (ε / 4) ℓ μ i)) < Marks.envMark L 0 γ ξ (tClock ξ 0 ω u) ω := by
  have hℓ : 0 < ℓ := lt_of_lt_of_le (by positivity) h2
  exact PB10.exists_cfg hξ hε hℓ (le_max_left _ _) (le_max_right _ _) (PB10.size_of_large hξ hε h1 h2) _ v₀ hT

/-- **Node `cd.prop.4.4#parameter-choice`** (contract `cd.prop.4.4#parameter-choice@crit-1`; CD l. 645–653): Lemma 4.3
(body of `MarksBufferedStatementCrit d ξ γ L`) for each admissible configuration, the count of configurations, and the
choice of `B'` then `ℓ ≥ L₀`: `P_*[#{1 ≤ j ≤ n : now(v₀, v₀ + jℓ) > e^{εℓ}/2} ≥ δn/2] ≤ e^{−Bnℓ}`. -/
theorem prop44_parameterChoice_crit {γ : ℝ} (hξ : 0 < ξ)
    (hMB : ∀ c₀ c₁ v C₂ B : ℝ, 0 < c₀ → 0 < c₁ → 0 < v → 1 ≤ C₂ → 0 < B →
      ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 ≤ C ∧
        ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (u₀ U : ℝ),
          (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ c₀ * A i) → (∀ i ∈ S, A₀ ≤ A i) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            c i + c₁ * A i ≤ b j - c₁ * A j ∨ c j + c₁ * A j ≤ b i - c₁ * A i) →
          (∀ i ∈ S, u₀ ≤ b i - c₁ * A i ∧ c i + c₁ * A i ≤ u₀ + U) →
          U ≤ C₂ * ∑ i ∈ S, A i →
          critLaw d ξ (Field.residualLaw d)
              {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
                ENNReal.ofReal (Real.exp (v * A i)) < Marks.envMark L 0 γ ξ (tClock ξ 0 ω u) ω} ≤
            ENNReal.ofReal (C ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i))))
    {ε δ B : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hB : 0 < B) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ ℓ : ℝ, L₀ ≤ ℓ → ∀ (n : ℕ) (v₀ : ℝ),
      critLaw d ξ (Field.residualLaw d)
          {ω | δ * n / 2 ≤ (((Finset.Icc 1 n).filter fun j : ℕ => ENNReal.ofReal (Real.exp (ε * ℓ) / 2) <
            PB10.nowPart ξ (fun w => Marks.envMark L 0 γ ξ (tClock ξ 0 ω w) ω) v₀ (v₀ + j * ℓ)).card : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-(B * n * ℓ))) :=
  Envelope.nowCount_gen _ (fun ω w => Marks.envMark L 0 γ ξ (tClock ξ 0 ω w) ω) hξ hMB hε hδ hB

/-- **Node `cd.prop.4.4#ratio-bounds`** (contract `cd.prop.4.4#ratio-bounds@crit-1`; CD l. 626, 654–655), pathwise for
every `u`: on `critGood`, for a proper length metric `D` whose cell marks are the local marks (the enlargement of `M`
by `x` and `y⁻¹` of CD l. 626 is built into the cell marks), (1) `J/A ≤ R`: `J_{t(u)} ≤ R(u) D(0, q)` for
`|q| ≥ e^{t(u) + 5}`; (2) `S/J ≤ R`: `B(0, e^{t(u) − 5}) ⊆ H•_ρ(0; D)` whenever `J_{t(u)} R(u) ≤ ρ`. -/
theorem prop44_ratioBounds_crit (hd : 2 ≤ d) {γ : ℝ} (hLm : Measurable L) (hξ : 0 < ξ) {D' : ContMetric d}
    (hDL : D'.IsLength) [ProperSpace D'.Space] {ω : envSpace d} (hω : ω ∈ critGood d ξ)
    (hmark : ∀ t : ℝ, Marks.envMark L 0 γ ξ t ω =
      Marks.cellMark D' (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ (-ξ * ω.1 t)) (u : ℝ) :
    (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + 5) ≤ ‖q‖ →
        ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) ≤ envR L 0 γ ξ ω u * ENNReal.ofReal (D'.1 (0, q))) ∧
      (∀ ρ : ℝ, ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) * envR L 0 γ ξ ω u ≤ ENNReal.ofReal ρ →
        Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - 5)) ⊆ Hull.hullClosed D' 0 ρ) :=
  Envelope.envelope_geometry_pathwise_crit hd hLm hξ hDL hω hmark u

end CriticalCase.CD.Radial
