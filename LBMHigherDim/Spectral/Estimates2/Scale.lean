import LBMHigherDim.Spectral.Estimates2.GoodSet
import LBMHigherDim.LBM.CoordBase
import LBMHigherDim.Spectral.Bridge

/-!
# Lemma 5.18, the deterministic steps (packet LBM-SPEC3; blueprint L3, Lemma 5.18, Steps 1–2)

* `SpecEst2.psiCut χ M u = ψ_χ(u) 1{u ≤ M}` (on `[0,∞]`);
* `SpecEst2.psiCut_smul_ge`: `ψ_χ(λY)1{λY ≤ 1} ≥ λ^χ ψ_χ(Y)1{Y ≤ M}` for `λ ≤ 1`, `λM ≤ 1` (Step 1);
* `SpecEst2.lintegral_bridge_scale`: (eq:L3-star) at a fixed time: if `ν^{[c]} = λ ν'` with `ν`, `ν'` admissible, then
  `E_{0,0,c²}[G(F^ν_{c²})] = E_{0,0,1}[G(λ F^{ν'}_1)]` ((D5) + (Br3));
* `SpecEst2.exists_lintegral_psiCut_ne_zero`: for admissible `ν`, `E_{0,0,1}[ψ_χ(F_1)1{F_1 ≤ n}] > 0` for some `n` (Step 2:
  `F_1 ∈ (0,∞)` `P_{0,0,1}`-a.s. by (D2)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

namespace SpecEst2

/-- `ψ_χ(u) 1{u ≤ M}` on `[0,∞]`. -/
noncomputable def psiCut (χ M : ℝ) (u : ℝ≥0∞) : ℝ≥0∞ :=
  {v : ℝ≥0∞ | v ≤ ENNReal.ofReal M}.indicator (fun v => psiChi χ v.toReal) u

theorem measurable_psiCut (χ M : ℝ) : Measurable (psiCut χ M) :=
  ((SpecEst.measurable_psiChi χ).comp ENNReal.measurable_toReal).indicator (measurableSet_Iic (a := ENNReal.ofReal M))

/-- **Step 1's pointwise bound**: for `0 < λ ≤ 1`, `λ M ≤ 1`, `χ ≥ 0`:
`ψ_χ(λY)1{λY ≤ 1} ≥ λ^χ ψ_χ(Y)1{Y ≤ M}`. -/
theorem psiCut_smul_ge {χ M l : ℝ} (hM0 : 0 ≤ M) (hl : 0 < l) (hl1 : l ≤ 1) (hlM : l * M ≤ 1) (Y : ℝ≥0∞) :
    ENNReal.ofReal (l ^ χ) * psiCut χ M Y ≤ psiCut χ 1 (ENNReal.ofReal l * Y) := by
  by_cases hY : Y ≤ ENNReal.ofReal M
  · have hYt : Y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hY
    set y := Y.toReal with hy
    have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
    have hyM : y ≤ M := by rw [hy]; exact ENNReal.toReal_le_of_le_ofReal hM0 hY
    have hly : l * y ≤ 1 := (mul_le_mul_of_nonneg_left hyM hl.le).trans hlM
    have hmem : ENNReal.ofReal l * Y ∈ {v : ℝ≥0∞ | v ≤ ENNReal.ofReal 1} := by
      change ENNReal.ofReal l * Y ≤ ENNReal.ofReal 1
      rw [← ENNReal.ofReal_toReal hYt, ← ENNReal.ofReal_mul hl.le]
      exact ENNReal.ofReal_le_ofReal hly
    unfold psiCut
    rw [indicator_of_mem (show Y ∈ {v : ℝ≥0∞ | v ≤ ENNReal.ofReal M} from hY), indicator_of_mem hmem]
    simp only [psiChi]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hl.le, ← hy, ← ENNReal.ofReal_mul (Real.rpow_nonneg hl.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow hl.le hy0]
    have hexp : Real.exp (-y) ≤ Real.exp (-(l * y)) := Real.exp_le_exp.2 (by nlinarith)
    have h1 : 0 ≤ l ^ χ * y ^ χ := mul_nonneg (Real.rpow_nonneg hl.le _) (Real.rpow_nonneg hy0 _)
    calc l ^ χ * (y ^ χ * Real.exp (-y)) = l ^ χ * y ^ χ * Real.exp (-y) := by ring
      _ ≤ l ^ χ * y ^ χ * Real.exp (-(l * y)) := mul_le_mul_of_nonneg_left hexp h1
  · unfold psiCut
    rw [indicator_of_notMem (show Y ∉ {v : ℝ≥0∞ | v ≤ ENNReal.ofReal M} from hY), mul_zero]
    exact zero_le

/-- **(eq:L3-star) at a fixed time** (blueprint L3, Lemma 5.18, Step 1; (D5), (Br3)): if `ν^{[c]} = λ ν'` with `ν`, `ν'`
admissible, then `E_{0,0,c²}[G(F^ν_{c²})] = E_{0,0,1}[G(λ F^{ν'}_1)]` for every measurable `G`. -/
theorem lintegral_bridge_scale (hd : 2 ≤ d) {ν ν' : Measure (Euc d)} (hν : IsAdmissible ν) (hν' : IsAdmissible ν')
    {c : ℝ≥0} (hc : 0 < c) {l : ℝ} (hl : 0 < l) (hs : GMCTilings.scaleMeasure 0 c ν = ENNReal.ofReal l • ν')
    {G : ℝ≥0∞ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (pcafClock ν ω (c ^ 2 * 1)) ∂(bridge 0 0 (c ^ 2 * 1)) =
      ∫⁻ ω, G (ENNReal.ofReal l * pcafClock ν' ω 1) ∂(bridge 0 0 1) := by
  have := hν'.1.1
  have hadm : IsAdmissible (GMCTilings.scaleMeasure 0 c ν) := by
    refine ⟨isKatoPB_scaleMeasure hd hν.1 0 (by exact_mod_cast hc), fun x => ?_⟩
    rw [hs]
    filter_upwards [hν'.2 x] with b hb
    intro s t hst
    rw [pcafClock_smul ENNReal.ofReal_ne_top, pcafClock_smul ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hl).ne' ENNReal.ofReal_ne_top (hb hst)
  have hpos : 0 < c ^ 2 * 1 := by positivity
  have hA := ae_bridge_pcafClock_scale hd hν hc hadm 0 0 (t := 1) one_pos
  have hm : Measurable fun ω : BrownianPath d => G (ENNReal.ofReal l * pcafClock ν' ω 1) :=
    hG.comp (measurable_const.mul (PCAF.measurable_pcafClock 1))
  calc ∫⁻ ω, G (pcafClock ν ω (c ^ 2 * 1)) ∂(bridge 0 0 (c ^ 2 * 1)) =
        ∫⁻ ω, G (ENNReal.ofReal l * pcafClock ν' (GMCTilings.scalePath 0 c ω) 1) ∂(bridge 0 0 (c ^ 2 * 1)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hA] with ω hω
        rw [hω 1 le_rfl, hs, pcafClock_smul ENNReal.ofReal_ne_top]
    _ = ∫⁻ ω, G (ENNReal.ofReal l * pcafClock ν' ω 1) ∂((bridge 0 0 (c ^ 2 * 1)).map (GMCTilings.scalePath 0 c)) := by
        rw [lintegral_map hm (measurable_scalePath 0 c)]
    _ = _ := by
        rw [bridge_map_scalePath 0 0 hpos hc, smul_zero, mul_one, div_self (pow_pos hc 2).ne']

/-- **Step 2, positivity** (blueprint L3, Lemma 5.18): for admissible `ν`, `P_{0,0,1}`-a.s. `F_1 ∈ (0,∞)` ((D2)), so
`E_{0,0,1}[ψ_χ(F_1)1{F_1 ≤ n}] > 0` for some `n`. -/
theorem exists_lintegral_psiCut_ne_zero (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsAdmissible ν) (χ : ℝ) :
    ∃ n : ℕ, ∫⁻ ω, psiCut χ n (pcafClock ν ω 1) ∂(bridge 0 0 1) ≠ 0 := by
  have := hν.1.1
  by_contra hcon
  push Not at hcon
  have hm : ∀ n : ℕ, Measurable fun ω : BrownianPath d => psiCut χ n (pcafClock ν ω 1) := fun n =>
    (measurable_psiCut χ n).comp (PCAF.measurable_pcafClock 1)
  have h0 : ∀ n : ℕ, ∀ᵐ ω ∂(bridge (0 : Euc d) 0 1), psiCut χ n (pcafClock ν ω 1) = 0 := fun n =>
    (lintegral_eq_zero_iff (hm n)).1 (hcon n)
  have hcl := ae_bridge_clock hd hν (0 : Euc d) 0 one_pos
  obtain ⟨ω, hω0, hωc⟩ := ((ae_all_iff.2 h0).and hcl).exists
  have hfin : pcafClock ν ω 1 ≠ ⊤ := hωc.1 1 le_rfl
  have hpos : 0 < pcafClock ν ω 1 := by
    have h := hωc.2.2.1 (show (0 : ℝ≥0) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
      (show (1 : ℝ≥0) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) one_pos
    rwa [PCAF.pcafClock_zero] at h
  set y := (pcafClock ν ω 1).toReal with hy
  have hy0 : 0 < y := ENNReal.toReal_pos hpos.ne' hfin
  obtain ⟨n, hn⟩ := exists_nat_ge y
  have h := hω0 n
  have hle : pcafClock ν ω 1 ∈ {v : ℝ≥0∞ | v ≤ ENNReal.ofReal n} := by
    change pcafClock ν ω 1 ≤ ENNReal.ofReal n
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hn
  unfold psiCut at h
  rw [indicator_of_mem hle] at h
  simp only [psiChi, ENNReal.ofReal_eq_zero] at h
  exact absurd h (not_le.2 (mul_pos (Real.rpow_pos_of_pos hy0 _) (Real.exp_pos _)))

end SpecEst2

end LBMHigherDim
