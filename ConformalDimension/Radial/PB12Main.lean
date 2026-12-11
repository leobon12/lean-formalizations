import ConformalDimension.Radial.PB12Core
import ConformalDimension.Radial.PB12Bridge

/-!
# Proposition B11.1 (= paper Proposition 5.1): `Prop51Input` for every `p > d` (packet PB-12)

`prop51Input_of`: with `a = d/γ − γ/2`, `Q = d/γ + γ/2`, `L = covVersion ξ Q D`, from `EnvelopeStatement d ξ a γ L`
(PB10) and `ThinBandStatement d ξ a γ L` (PB11), for every `p > d`, `RootedProductStatement d γ ξ D p`
(= PC7's `Prop51Input d γ ξ D p`).

Parameters (blueprint B §B11, with the PB-IF geometric envelope form): `p' = (d + p)/2 ∈ (d, p)`, `λ' = λ_a(p') > γ`
(`λ_a(d) = γ`), `β' = λ'/ξ > s = γ/ξ`, `δ₀ = (1 − s/β')/12`, `ζ = ε = δ = δ₀`, `θ = (1 − ζ − 4ε)β'`,
`q = (β' + 3s)/4 ∈ (s, θ(1 − δ))`, `b = 5/4` (so `3b/16 < 1/4`), `M₀ = β' + 2`, `η = α^{M₀}`, `α = e^{−K}` with `K`
large. Inputs: the bridge `isEnvMetricFamily_envMetric`, `EnvelopeGeometryStatement.pert` at `c = 1`, the thin-band
statement at `(3b/16, 1/4, 32b)`, `L_f = 1`, `δ/3`, `B = q + 1`, the envelope count at spacing `K/ξ` with `(εξ, δ/3,
(q + 1)ξ)`, the decay estimate B3.5 (`decay_product` at `(p, p')`); assembly `core_bound`. The properness clause is
PB-PROP's `envMetric_proper`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Radial

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull ConformalDimension.Graph

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- `λ_a(d) = γ` for `a = d/γ − γ/2` (`a² + 2d = Q²`). -/
theorem PB12.lamA_d_eq {γ : ℝ} (hγ : 0 < γ) : lamA ((d : ℝ) / γ - γ / 2) d = γ := by
  unfold lamA
  have hQ : 0 ≤ (d : ℝ) / γ + γ / 2 := by positivity
  rw [show ((d : ℝ) / γ - γ / 2) ^ 2 + 2 * d = ((d : ℝ) / γ + γ / 2) ^ 2 by field_simp; ring,
    Real.sqrt_sq hQ]
  ring

/-- **Proposition B11.1 (= paper Proposition 5.1)** (packet PB-12): from the envelope statement (B9.1) and the thin-band
statement (B10.1) for `L = covVersion ξ Q D`, for every `p > d`, `RootedProductStatement d γ ξ D p`. -/
theorem prop51Input_of (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ < Real.sqrt (2 * d)) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D)
    (hEnv : EnvelopeStatement d ξ ((d : ℝ) / γ - γ / 2) γ (Covariant.covVersion ξ ((d : ℝ) / γ + γ / 2) D))
    (hTB : ThinBandStatement d ξ ((d : ℝ) / γ - γ / 2) γ (Covariant.covVersion ξ ((d : ℝ) / γ + γ / 2) D))
    {p : ℝ} (hp : (d : ℝ) < p) : RootedProductStatement d γ ξ D p := by
  set a : ℝ := (d : ℝ) / γ - γ / 2 with ha_def
  set Q : ℝ := (d : ℝ) / γ + γ / 2 with hQ_def
  have hS := RadialSetting.of_lt_sqrt hd hγ hγd hξ hD
  have ha : 0 < a := hS.a_pos
  have hd0 : 0 < d := by omega
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hp0 : 0 < p := by linarith
  -- the bridge and the envelope geometry at `c = 1`
  have hF := PB12.isEnvMetricFamily_envMetric hd hγ hγd hξ hD
  obtain ⟨cE, hcE, hpert⟩ := EnvelopeGeometryStatement.pert hξ ha hEnv.2 hF
  -- exponents
  set p' : ℝ := ((d : ℝ) + p) / 2 with hp'_def
  have hdp' : (d : ℝ) < p' := by linarith
  have hp'p : p' < p := by linarith
  have hp'0 : 0 < p' := by linarith
  set lam : ℝ := lamA a p' with hlam_def
  have hlam : γ < lam := by
    have h1 := lamA_lt_lamA (a := a) (p := d) (q := p') (by positivity) hdp'
    rwa [PB12.lamA_d_eq hγ] at h1
  set β' : ℝ := lam / ξ with hβ'
  set s : ℝ := γ / ξ with hs
  have hs0 : 0 < s := div_pos hγ hξ
  have hsβ : s < β' := div_lt_div_of_pos_right hlam hξ
  have hβ0 : 0 < β' := hs0.trans hsβ
  set δ₀ : ℝ := (1 - s / β') / 12 with hδ₀
  have hκ1 : s / β' < 1 := (div_lt_one hβ0).2 hsβ
  have hκ0 : 0 < s / β' := div_pos hs0 hβ0
  have hδ₀0 : 0 < δ₀ := by rw [hδ₀]; linarith
  have hδ₀1 : δ₀ < 1 / 12 := by rw [hδ₀]; linarith
  have h5δ : 0 < 1 - δ₀ - 4 * δ₀ := by linarith
  set θ : ℝ := (1 - δ₀ - 4 * δ₀) * β' with hθ
  set q : ℝ := (β' + 3 * s) / 4 with hq
  have hθ0 : 0 < θ := mul_pos h5δ hβ0
  have hθβ : θ ≤ β' := by
    have : β' - θ = 5 * δ₀ * β' := by rw [hθ]; ring
    have : 0 ≤ 5 * δ₀ * β' := by positivity
    linarith
  have hsq : s < q := by rw [hq]; linarith
  have hqθ : q < θ * (1 - δ₀) := by
    have h1 : (1 - 6 * δ₀) * β' = (β' + s) / 2 := by
      rw [hδ₀]; field_simp; ring
    have h2 : θ * (1 - δ₀) - (1 - 6 * δ₀) * β' = 5 * δ₀ ^ 2 * β' := by rw [hθ]; ring
    have h3 : 0 ≤ 5 * δ₀ ^ 2 * β' := by positivity
    rw [hq]; linarith
  set b : ℝ := 5 / 4 with hb
  set M₀ : ℝ := β' + 2 with hM₀
  -- the decay constant (B3.5 at `(p, p')`)
  obtain ⟨Cst, hCst, hdec⟩ := decay_product (d := d) (μG := Field.residualLaw d) hξ ha
    Field.isDilationInvariant_residualLaw hp'0 hp'p
  set c₁ : ℝ := 128 * Real.exp (2 * cE) with hc₁
  set C₆ : ℝ := 2 ^ p * (1 + c₁ ^ p * Cst * Real.exp (β' * Real.log (128 * b))) with hC₆
  have hC₆1 : 1 ≤ C₆ := by
    have h2 : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow (by norm_num) hp0.le
    have h3 : 0 ≤ c₁ ^ p * Cst * Real.exp (β' * Real.log (128 * b)) := by positivity
    calc (1 : ℝ) ≤ 2 ^ p := h2
      _ = 2 ^ p * 1 := (mul_one _).symm
      _ ≤ C₆ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- the properness clause, and `ζ`
  refine ⟨envMetric_proper hd hγ hγd hξ hD, δ₀, hδ₀0, by linarith, fun α₀ hα₀ => ?_⟩
  -- thin bands (B10.1) at `(3b/16, 1/4, 32b)`, `L_f = 1`, `δ₀/3`, `B = q + 1`
  obtain ⟨α₁, hα₁, hTBα⟩ := hTB (PB12.envD' D γ a ξ) (envMetric D γ a ξ) hF (3 * b / 16) (1 / 4) (32 * b) δ₀ 1
    (δ₀ / 3) (q + 1) (by norm_num) (by norm_num) (by norm_num) hδ₀0 zero_le_one (by positivity) (by linarith)
  -- envelope counts (B9.1 (a)) with `(δ₀ ξ, δ₀/3, (q + 1) ξ)`
  obtain ⟨L₀, CE, hL₀, hCE, hEnvα⟩ := hEnv.1 (δ₀ * ξ) (δ₀ / 3) ((q + 1) * ξ) (by positivity) (by positivity)
    (by positivity)
  -- the choice of `K = log(1/α)`
  have hmin : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hgap : 0 < θ * (1 - δ₀) - q := by linarith
  set K : ℝ := max 1 (max (2 * ξ / δ₀) (max ((ξ + Real.log (128 * b)) / (1 - δ₀ - 4 * δ₀))
    (max (ξ * L₀) (max (-Real.log (min α₀ α₁)) (Real.log (2 * C₆) / (θ * (1 - δ₀) - q)))))) with hK_def
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKa : 2 * ξ / δ₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKb : (ξ + Real.log (128 * b)) / (1 - δ₀ - 4 * δ₀) ≤ K :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hKc : ξ * L₀ ≤ K :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hKd : -Real.log (min α₀ α₁) ≤ K :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have hKe : Real.log (2 * C₆) / (θ * (1 - δ₀) - q) ≤ K :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have hK0 : 0 ≤ K := by linarith
  have hεK : ξ < δ₀ * K := by
    have := (div_le_iff₀ hδ₀0).1 hKa
    linarith
  have hℓ1 : 1 ≤ PB12.ellB ξ δ₀ δ₀ K b := by
    unfold PB12.ellB
    rw [le_div_iff₀ hξ]
    have := (div_le_iff₀ h5δ).1 hKb
    linarith
  have hKL : L₀ ≤ K / ξ := by
    rw [le_div_iff₀ hξ]; linarith
  have hαmin : Real.exp (-K) ≤ min α₀ α₁ := by
    calc Real.exp (-K) ≤ Real.exp (Real.log (min α₀ α₁)) := Real.exp_le_exp.2 (by linarith)
      _ = min α₀ α₁ := Real.exp_log hmin
  have hKq : 2 * C₆ ≤ Real.exp ((θ * (1 - δ₀) - q) * K) := by
    calc 2 * C₆ = Real.exp (Real.log (2 * C₆)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp ((θ * (1 - δ₀) - q) * K) := by
          refine Real.exp_le_exp.2 ?_
          have := (div_le_iff₀ hgap).1 hKe
          linarith
  set α : ℝ := Real.exp (-K) with hα_def
  have hα0 : 0 < α := Real.exp_pos _
  obtain ⟨CTB, hCTB, hTBb⟩ := hTBα α hα0 (hαmin.trans (min_le_right _ _))
  -- the parameters of `Prop51Input`
  have hη0 : 0 < α ^ M₀ := Real.rpow_pos_of_pos hα0 _
  have hηα : α ^ M₀ < α := by
    rw [hα_def, PB12.rpow_exp_neg]
    have : K < K * M₀ := lt_mul_of_one_lt_right (by linarith) (by rw [hM₀]; linarith)
    exact Real.exp_lt_exp.2 (by linarith)
  refine ⟨α, hα0, hαmin.trans (min_le_left _ _), α ^ M₀, hη0, hηα, q, hsq, CTB + 2 * CE + 1, b, by norm_num,
    fun n hn R₀ hR₀ f hf => ?_⟩
  -- the envelope counts in the form of `core_bound`
  have hEnvC : ∀ n : ℕ, 1 ≤ n → ∀ v₀ : ℝ,
      palmLaw d a ξ (Field.residualLaw d) {ω | δ₀ / 3 * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
          ENNReal.ofReal (Real.exp (δ₀ * K)) < envR (Covariant.covVersion ξ Q D) a γ ξ ω (v₀ + j * (K / ξ))).card} ≤
        ENNReal.ofReal (CE * Real.exp (-((q + 1) * n * K))) := by
    intro n hn v₀
    have h := hEnvα (K / ξ) hKL n hn v₀
    have e1 : δ₀ * ξ * (K / ξ) = δ₀ * K := by field_simp
    have e2 : (q + 1) * ξ * n * (K / ξ) = (q + 1) * n * K := by field_simp
    rw [e1, e2] at h
    exact h
  -- `2^p η^p + 2^p c₁^p C_* e^{−λ'ℓ} ≤ C₆ e^{−θK}`
  have hY : 2 ^ p * (α ^ M₀) ^ p + 2 ^ p * (128 * Real.exp (2 * cE)) ^ p *
      (Cst * Real.exp (-(lam * PB12.ellB ξ δ₀ δ₀ K b))) ≤ C₆ * Real.exp (-(θ * K)) := by
    have hl : lam * PB12.ellB ξ δ₀ δ₀ K b = θ * K - β' * Real.log (128 * b) := by
      unfold PB12.ellB; rw [hθ, hβ']; field_simp
    have hηp : (α ^ M₀) ^ p ≤ Real.exp (-(θ * K)) := by
      rw [hα_def, PB12.rpow_exp_neg, PB12.rpow_exp_neg]
      refine Real.exp_le_exp.2 ?_
      have hM : θ ≤ M₀ * p := by
        have h1 : β' ≤ M₀ := by rw [hM₀]; linarith
        have h2 : M₀ ≤ M₀ * p := le_mul_of_one_le_right (by linarith) (by linarith)
        linarith
      have : θ * K ≤ K * M₀ * p :=
        calc θ * K ≤ (M₀ * p) * K := mul_le_mul_of_nonneg_right hM hK0
          _ = K * M₀ * p := by ring
      linarith
    have he : Real.exp (-(lam * PB12.ellB ξ δ₀ δ₀ K b)) =
        Real.exp (β' * Real.log (128 * b)) * Real.exp (-(θ * K)) := by
      rw [hl, ← Real.exp_add]; ring_nf
    rw [he, hC₆]
    have h2 : (0 : ℝ) ≤ 2 ^ p := by positivity
    have h3 : 0 ≤ c₁ ^ p * Cst * Real.exp (β' * Real.log (128 * b)) * Real.exp (-(θ * K)) := by positivity
    calc 2 ^ p * (α ^ M₀) ^ p + 2 ^ p * c₁ ^ p * (Cst * (Real.exp (β' * Real.log (128 * b)) *
          Real.exp (-(θ * K))))
        ≤ 2 ^ p * Real.exp (-(θ * K)) + 2 ^ p * c₁ ^ p * (Cst * (Real.exp (β' * Real.log (128 * b)) *
          Real.exp (-(θ * K)))) := by gcongr
      _ = 2 ^ p * (1 + c₁ ^ p * Cst * Real.exp (β' * Real.log (128 * b))) * Real.exp (-(θ * K)) := by ring
  exact PB12.core_bound hd0 hξ ha (fun f hf => hpert f 1 hf) (fun f hf => hF.proper_pert f 1 hf) hK0 hδ₀0.le
    hδ₀0.le (by norm_num) hη0.le hp0.le hθ0.le hCst hCTB hCE hεK hℓ1 hY hC₆1 hKq (fun S b c => hdec S b c)
    hTBb hEnvC n hn R₀ hR₀ f hf

end ConformalDimension.Radial
