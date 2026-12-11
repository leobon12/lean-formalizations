import PositiveQMetric.S09.R7Bernstein
import PositiveQMetric.S10.B2_LocalizedBundle

/-!
# Round 7 (item 4): the corrected field 1 and its reduction to the per-cell residual

`S10yConvBernsteinInputs p` (§10's named input, Theorem 1.2's field 1) quantifies over every family
with **any** bounded convex ambient, **any** level `p₀ ∈ (0, 1/2]` and **any** slack `η > 0`. The paper
(SV-09 l.15) fixes "a bounded convex ambient cube", and §8's reference nets and T09-2ii's sections need
`p₀` small for §§5, 7 (`p₀ ≤ θ^{N₅}`, `7^d p₀ ≤ θ^{N₇}`) and `η` small against `1 + ξα − ξQ`.

* `S09ConvBernsteinInputsCube p`: the **corrected field 1** — (9.8) on families whose ambient is the
  reference cube `HigherDimLFPP.cube d = (-2,2)^d`, whose targets lie in `[-3/2,3/2]^d` and are `1/4`
  apart in some coordinate (every menu family of §10 has this geometry, `s09_menu_geometry`), for `p₀`
  with §§5, 7's smallness and `6η ≤ 1 + ξα − ξQ` (every `η ≤ s10b2Eta0 ξ α Q ε` qualifies).
* `S09ConvCellResidualCube p`: the per-cell residual `S09ConvCellResidual` for every admissible
  `(n, m, T, λ, K, L)` with the constants of item 4 (proved: `s09_convCellResidualCube_holds`,
  `S09/R7AsmCube.lean`; hence `s09_convBernsteinCube_holds`).
* `s09_convBernsteinCube_of_residual`: the first from the second (`network_bernstein_conv_of_residual`).
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP (Osc.box)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- **The corrected field 1** (Proposition 9.3 / (9.8) for the convolution objective): as
`S10yConvBernsteinInputs p`, but on families with ambient `HigherDimLFPP.cube d`, targets inside
`cbox 0 (3/2)` and `1/4`-separated in some coordinate (the paper's fixed cube with interior targets), for
levels `p₀` with §§5, 7's smallness at the shell radius `R`, and slack `6η ≤ 1 + ξα − ξQ`. -/
def S09ConvBernsteinInputsCube (p : Parameters) : Prop :=
  letI : NeZero p.d := ⟨by have := p.dimension; omega⟩
  0 < Q p → ∀ (K : NoiseKernel p.d) (R : ℕ), 0 < R →
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ},
    IsWhiteNoise P W → ∀ (Fd : Ω → Distribution p.d) (Hs : ℝ≥0 → Space p.d → Ω → ℝ),
      IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd → ∀ hH : (∀ k, IsSharpVersion P W K k (Hs k)),
      ∀ pm p₀ : ℝ, 0 < pm → pm < 1 / 8 → 8 * pm * p.ξ.1 < Q p → 0 < p₀ → p₀ ≤ 1 / 2 →
      ∀ (RK Rρ : ℝ) (θ : ℝ≥0∞), (∀ v, RK ≤ ‖v‖ → K.1 v = 0) → 0 ≤ RK → 0 ≤ Rρ →
        tsupport p.ρ.1 ⊆ Metric.closedBall 0 Rρ → θ ≤ 1 → (3 : ℝ≥0∞) ^ p.d * θ ≤ 2⁻¹ →
        ENNReal.ofReal p₀ ≤ θ ^ s10b2N5 p.d R RK Rρ →
        (7 : ℝ≥0∞) ^ p.d * ENNReal.ofReal p₀ ≤ θ ^ s10b2N7 p.d R RK Rρ →
      ∀ η : ℝ, 0 < η → ∀ α : ℝ, max 0 (Q p - 1 / p.ξ.1) < α → α < Q p →
        6 * η ≤ 1 + p.ξ.1 * α - p.ξ.1 * Q p →
      ∀ (CW cI : ℝ) (InFamily : ℕ → NetworkGeometry p.d → Prop), 0 ≤ CW → 0 < cI →
        (∀ m T, InFamily m T → T.ambient = HigherDimLFPP.cube p.d ∧
          (∀ i, T.target i ⊆ cbox (0 : Space p.d) (3 / 2)) ∧
          (∀ x ∈ T.target 0, ∀ y ∈ T.target 1, ∃ j, 1 / 4 ≤ |x j - y j|) ∧
          (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
          (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i)) →
        S10B2NetworkBernsteinInput P p.ξ.1 α (srcH Hs (fun k => (hH k).continuous))
          (srcX p.ρ Fd) (s10b2Scale (s10b2C P p.ρ Fd p.ξ.1 (Q p) η R p₀))
          (recordRatio (s10b2A P p.ρ Fd p.ξ.1 pm) (s10b2C P p.ρ Fd p.ξ.1 (Q p) η R p₀)) InFamily

/-- **The per-cell residual of item 4** (proved in `S09/R7AsmCube.lean`): for the data of `S09ConvBernsteinInputsCube p`,
the block box `Mb`, working box `Sbox`, shell radii `ρi < ρo ≤ Rosc − Rρ`, depth offset `C₀` with
`2ρo ≤ c_I 2^{C₀}`, and the band / penalty constants, such that for every admissible
`(n, m, T, λ, K, L)` there are budgets `Yb` with exponential moments, a penalty majorant `Pc ≤ M` with
`E M² ≤ (A(K + 1 + log R_n + L + 1))²`, and the residual `S09ConvCellResidual` at every active cell. -/
def S09ConvCellResidualCube (p : Parameters) : Prop :=
  letI : NeZero p.d := ⟨by have := p.dimension; omega⟩
  0 < Q p → ∀ (K : NoiseKernel p.d) (R : ℕ), 0 < R →
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ},
    IsWhiteNoise P W → ∀ (Fd : Ω → Distribution p.d) (Hs : ℝ≥0 → Space p.d → Ω → ℝ),
      IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd → ∀ _hH : (∀ k, IsSharpVersion P W K k (Hs k)),
      ∀ pm p₀ : ℝ, 0 < pm → pm < 1 / 8 → 8 * pm * p.ξ.1 < Q p → 0 < p₀ → p₀ ≤ 1 / 2 →
      ∀ (RK Rρ : ℝ) (θ : ℝ≥0∞), (∀ v, RK ≤ ‖v‖ → K.1 v = 0) → 0 ≤ RK → 0 ≤ Rρ →
        tsupport p.ρ.1 ⊆ Metric.closedBall 0 Rρ → θ ≤ 1 → (3 : ℝ≥0∞) ^ p.d * θ ≤ 2⁻¹ →
        ENNReal.ofReal p₀ ≤ θ ^ s10b2N5 p.d R RK Rρ →
        (7 : ℝ≥0∞) ^ p.d * ENNReal.ofReal p₀ ≤ θ ^ s10b2N7 p.d R RK Rρ →
      ∀ η : ℝ, 0 < η → ∀ α : ℝ, max 0 (Q p - 1 / p.ξ.1) < α → α < Q p →
        6 * η ≤ 1 + p.ξ.1 * α - p.ξ.1 * Q p →
      ∀ (CW cI : ℝ) (InFamily : ℕ → NetworkGeometry p.d → Prop), 0 ≤ CW → 0 < cI →
        (∀ m T, InFamily m T → T.ambient = HigherDimLFPP.cube p.d ∧
          (∀ i, T.target i ⊆ cbox (0 : Space p.d) (3 / 2)) ∧
          (∀ x ∈ T.target 0, ∀ y ∈ T.target 1, ∃ j, 1 / 4 ≤ |x j - y j|) ∧
          (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
          (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i)) →
      ∃ (Mb : ℕ) (Sbox Rosc ρi ρo : ℝ) (C₀ L₀ : ℕ) (Rs0 Rs Rb Ccoef c Cent Aco Dδ : ℝ)
        (CYf : ℝ → ℝ),
        1 + RK + Rρ ≤ Mb ∧ 7 / 2 + RK + Rρ ≤ Sbox ∧ ρi < ρo ∧ ρo + Rρ ≤ Rosc ∧
        1 / 2 + RK + Rρ < ρi ∧ 1 ≤ L₀ ∧ 2 * ρo ≤ cI * (2 : ℝ) ^ C₀ ∧
        0 ≤ Ccoef ∧ 0 < c ∧ 0 ≤ Rb ∧ 0 < Cent ∧ 1 ≤ Aco ∧ 0 < Dδ ∧ 2 * Rb ≤ Dδ * cI ∧
        (∀ q, 0 ≤ CYf q) ∧
        ∀ (n m : ℕ) (T : NetworkGeometry p.d) (lam : NetworkPenaltyParameter) (Kc L : ℕ),
          InFamily m T → m ≤ n → m + C₀ ≤ Kc → Kc ≤ n → L₀ ≤ L →
          ∃ (Yb : {z : Fin p.d → ℤ // z ∈ fineBlockBox p.d Kc Mb} →
              CopySpace (fun _ : CellIdx p.d Kc Mb => Coord) → ℝ≥0∞)
            (Pc : Fin 2 → CellIdx p.d Kc Mb →
              Coord × CopySpace (fun _ : CellIdx p.d Kc Mb => Coord) → ℝ)
            (M : Coord × CopySpace (fun _ : CellIdx p.d Kc Mb => Coord) → ℝ),
            (∀ z, Measurable (Yb z)) ∧
            (∀ q : ℝ, 1 < q → ∀ z, ∫⁻ ω, Yb z ω ^ q
                ∂(copyLaw (fun _ : CellIdx p.d Kc Mb => stdP)) ≤
              ENNReal.ofReal (Real.exp (CYf q * L))) ∧
            (∀ i S, Measurable (Pc i S)) ∧ Measurable M ∧ (∀ q i S, 1 ≤ Pc i S q) ∧
            (∀ q i S, Pc i S q ≤ M q) ∧
            Integrable M (stdP.prod (copyLaw (fun _ : CellIdx p.d Kc Mb => stdP))) ∧
            Integrable (fun q => M q ^ 2)
              (stdP.prod (copyLaw (fun _ : CellIdx p.d Kc Mb => stdP))) ∧
            (∫ q, M q ^ 2 ∂(stdP.prod (copyLaw (fun _ : CellIdx p.d Kc Mb => stdP)))) ≤
              (Aco * ((Kc : ℝ) + (1 + Real.log (recordRatio (s10b2A P p.ρ Fd p.ξ.1 pm)
                (s10b2C P p.ρ Fd p.ξ.1 (Q p) η R p₀) n)) + L + 1)) ^ 2 ∧
            S09ConvCellResidual K p.ρ Mb n Kc T p.ξ.1 α
              (s10b2Scale (s10b2C P p.ρ Fd p.ξ.1 (Q p) η R p₀) n) lam m L RK Rρ
              0 Sbox Rosc Rs0 Rs Rb Ccoef c (refRR K p.ρ p.ξ.1 pm R η p₀ (n - Kc))
              (refB K p.ρ p.ξ.1 pm R η p₀ (n - Kc)) Cent (Dδ * (2 : ℝ) ^ ((m : ℝ) - Kc)) Yb Pc

/-- **The corrected field 1 from the per-cell residual** (item 4's assembly): all routine choices are
made in `network_bernstein_conv_of_residual`. -/
theorem s09_convBernsteinCube_of_residual (p : Parameters) (h : S09ConvCellResidualCube p) :
    S09ConvBernsteinInputsCube p := by
  have hNZ : NeZero p.d := ⟨by have := p.dimension; omega⟩
  intro hQ K R hR Ω _ P W hW Fd Hs hF hH pm p₀ hpm hpm8 hpmQ hp₀ hp₀2 RK Rρ θ hK hRK hRρ hρ
    hθ1 hθ hsmall hpSmall η hη α hα hαQ hηβ CW cI InFamily hCW hcI hfam
  have hP := hW.isProbabilityMeasure
  have hQa : annularQ K p.ξ.1 = Q p := s10b2_annularQIdentification p K hQ
  obtain ⟨Mb, Sbox, Rosc, ρi, ρo, C₀, L₀, Rs0, Rs, Rb, Ccoef, c, Cent, Aco, Dδ, CYf, hMb, hSbox,
    hρio, hRosc, hinner, hL₀, hC₀, hCcoef, hc, hRb, hCent, hAco, hDδ, hDδb, hCYf, hres⟩ :=
    h hQ K R hR hW Fd Hs hF hH pm p₀ hpm hpm8 hpmQ hp₀ hp₀2 RK Rρ θ hK hRK hRρ hρ hθ1 hθ hsmall
      hpSmall η hη α hα hαQ hηβ CW cI InFamily hCW hcI hfam
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hQ' : 0 < annularQ K p.ξ.1 := hQa ▸ hQ
  have key := network_bernstein_conv_of_residual p.dimension K p.ρ hK hRK hRρ hρ hξ hQ' pm hR hη
    hp₀ (by linarith) hθ1 hθ hpSmall hsmall hCW hcI InFamily
    (fun m T hT => ⟨(hfam m T hT).1, (hfam m T hT).2.2.2⟩) hW hF hH Mb hMb hSbox hρio
    hRosc hinner C₀ L₀ hL₀ hC₀ hCcoef hc hRb hCent hAco hDδ hDδb CYf hCYf (by
      rw [hQa]; exact hres)
  rw [hQa] at key
  exact key

/-- **§10's menu families have the geometry of `S09ConvBernsteinInputsCube`**: ambient the cube, targets
in `cbox 0 (3/2)`, `1/4`-separated in the first coordinate (for `δ < 1/2`). -/
theorem s09_menu_geometry {d : ℕ} (hd : 0 < d) {δ : ℝ} {σ : S10b2Slab d → ℕ → ℝ}
    {N : S10b2Slab d → ℕ → ℕ} {m : ℕ} {T : NetworkGeometry d} (hT : T ∈ s10b2Menu δ σ N m)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    T.ambient = HigherDimLFPP.cube d ∧ (∀ i, T.target i ⊆ cbox (0 : Space d) (3 / 2)) ∧
      (∀ x ∈ T.target 0, ∀ y ∈ T.target 1, ∃ j, 1 / 4 ≤ |x j - y j|) := by
  obtain ⟨hamb, hhalf, hc0, hc1, -, -⟩ := s10b2Menu_spec hT
  have hsmall : ∀ i, T.halfSide i ≤ 1 / 8 := by
    intro i
    rw [hhalf i]
    have h7 : rscale (m + s10b2K0 d) ≤ rscale 7 := by
      apply rscale_anti
      unfold s10b2K0; omega
    have h7' : rscale 7 = 1 / 128 := by unfold rscale; norm_num
    linarith
  have hh0 : ∀ i, 0 ≤ T.halfSide i := fun i => (T.halfSide_pos i).le
  have he : ∀ j : Fin d, |HigherDimLFPP.e₁ d j| ≤ 1 := by
    intro j
    show |(if (j : ℕ) = 0 then (1 : ℝ) else 0)| ≤ 1
    split_ifs <;> simp
  have hbound : ∀ i, ∀ x ∈ T.target i, ∀ j, |x j| ≤ 3 / 2 := by
    intro i x hx j
    have hxj : |x j - T.center i j| ≤ T.halfSide i := hx j
    have hcj : |T.center i j| ≤ 5 / 4 := by
      fin_cases i
      · have h := hc0 j
        have h0 : (0 : Space d) j = 0 := rfl
        simp only [h0, sub_zero] at h
        show |T.center 0 j| ≤ 5 / 4
        linarith
      · have h := hc1 j
        have h1 := he j
        show |T.center 1 j| ≤ 5 / 4
        calc |T.center 1 j| = |(T.center 1 j - HigherDimLFPP.e₁ d j) + HigherDimLFPP.e₁ d j| := by
              ring_nf
          _ ≤ |T.center 1 j - HigherDimLFPP.e₁ d j| + |HigherDimLFPP.e₁ d j| := abs_add_le _ _
          _ ≤ 5 / 4 := by linarith
    calc |x j| = |(x j - T.center i j) + T.center i j| := by ring_nf
      _ ≤ |x j - T.center i j| + |T.center i j| := abs_add_le _ _
      _ ≤ 3 / 2 := by linarith [hsmall i]
  refine ⟨hamb, fun i x hx j => ?_, fun x hx y hy => ⟨⟨0, hd⟩, ?_⟩⟩
  · have h0 : (0 : Space d) j = 0 := rfl
    show |x j - (0 : Space d) j| ≤ 3 / 2
    rw [h0, sub_zero]; exact hbound i x hx j
  · set j : Fin d := ⟨0, hd⟩
    have hxj : |x j - T.center 0 j| ≤ T.halfSide 0 := hx j
    have hyj : |y j - T.center 1 j| ≤ T.halfSide 1 := hy j
    have h0 := hc0 j
    have h1 := hc1 j
    have hz : (0 : Space d) j = 0 := rfl
    have hej : HigherDimLFPP.e₁ d j = 1 := by
      show (if ((⟨0, hd⟩ : Fin d) : ℕ) = 0 then (1 : ℝ) else 0) = 1
      simp
    rw [hz, sub_zero] at h0
    rw [hej] at h1
    rw [abs_le] at hxj hyj h0 h1
    have := hsmall 0
    have := hsmall 1
    rw [abs_sub_comm, le_abs]
    left
    linarith

end PositiveQMetric

#print axioms PositiveQMetric.s09_convBernsteinCube_of_residual
#print axioms PositiveQMetric.s09_menu_geometry
