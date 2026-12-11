import MinkowskiContent.Toll.CapBorel
import MinkowskiContent.Toll.CapTools
import MinkowskiContent.Boundary.Cubes

/-!
# Lemma 9.1 (b): moments of the localization cap (blueprint B §5.1 (b); packet MB-3)

Source: [MC] §9, Lemma 9.1 (b); blueprint `blueprint/B.md` §5.1 (proof of (b)), inputs I-A6 ((5.3), packet MA-4) and
I-A7 (inverse crossing moments, packet MA-3).

For a strong metric `D` at `(ξ, Q)` (`ξ > 0`, `Q ≥ 0`, `d ≥ 2`), the fine field `X` of a white noise, exponents
`(q, P_b, α)` as in MA-4's I-A6 (`exists_boundary_params`: `1 ≤ P_b`, `P_b α ≤ q`, …), every `p ∈ (0, P_b)`, every cube
`C = cube b t` with `0 < t ≤ 1`:

* `exists_lintegral_countB_rpow_le`: `E[N_ρ(∂(2C); D_X^{3C})^{P_b}] ≤ C₁ ρ^{−P_b α}` for `0 < ρ ≤ 1` (I-A6, `N ≤ 1 + K`);
* **Lemma 9.1 (b)** `lintegral_capB_rpow_le`: there is `C` such that for every continuous `g` with `lo ≤ ξ g ≤ hi` on `3C`,
  `E[B_C(D_{X+g})^p] ≤ C e^{pα(hi − lo)}` — the blueprint's `E B_C^{P̂} ≤ C e^{C‖g‖}` with `hi − lo ≤ 2ξ‖g‖`, for every
  exponent `p < P_b` (in particular some `P̂ ∈ (1, P_b)`);
* `lintegral_tollB_rpow_le`: the same for `B = 1 + Σ_k B_{A_k}` over the `m`-adic children of a cube of side `s ≤ 1`.

Proof of (b): a.s. `B_C(D_{X+g}) ≤ N_{c₀ Z}(∂(2C); D_X^{3C})` with `c₀ = e^{−(hi−lo)}/4`, `Z = Z_C(D_X)` (Weyl,
`Toll/CapBorel.lean`); split `Ω` by the dyadic shell of `Z` (`Z > 1` or `2^{−(j+1)} < Z ≤ 2^{−j}`); Hölder with exponents
`P_b/p` and its conjugate on each shell, I-A6 for the counts at radius `c₀ 2^{−(j+1)}`, Markov for `Z^{−s}` (I-A7) with
`s (1 − p/P_b) = pα + 1`, so that the shell terms are `K 2^{−j}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MinkowskiContent.Toll

open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric diamIn setDistIn addFun weylScale)
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube openCube tripleCube internalCoverNum)
open MinkowskiContent.Scale (gen subCorner isCompact_cube isOpen_tripleCube cube_subset_tripleCube)
open MinkowskiContent.Field (fieldX)
open MinkowskiContent.Coarse (chi)

variable {d : ℕ}

section Field

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **I-A6 for the counts**: `E[N_ρ(∂(2C); D_X^{3C})^{P_b}] ≤ C₁ ρ^{−P_b α}` (`0 < ρ ≤ 1`, every cube of side `≤ 1`). -/
theorem exists_lintegral_countB_rpow_le (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {q Pb α : ℝ} (hq : 0 < q) (hq' : q < 2 * Q / ξ) (hPb : 1 ≤ Pb) (hα0 : 0 < α)
    (hPα : Pb * α ≤ q) (hα : ((d : ℝ) - 1) * q < chi ξ Q q * α) (hPχ : ((d : ℝ) - 1) * Pb < chi ξ Q q) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (b : Fin d → ℝ) (t : ℝ), 0 < t → t ≤ 1 → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∫⁻ ω, countB b t (D (fieldX P W ω)) ρ ^ Pb ∂P ≤ ENNReal.ofReal (C₁ * ρ ^ (-(Pb * α))) := by
  obtain ⟨C, hC, hI6⟩ := MinkowskiContent.Boundary.exists_lintegral_coverExcess_frontier_double_le_min hd hξ hD hW
    hq hq' hPb hα0 hPα hα hPχ
  refine ⟨2 ^ Pb * (C + 1), by positivity, fun b t ht ht1 ρ hρ hρ1 => ?_⟩
  have hP := hW.isProbabilityMeasure
  have hPb0 : 0 ≤ Pb := by linarith
  set N : Ω → ℝ≥0∞ := fun ω =>
    (internalCoverNum (D (fieldX P W ω)) (tripleCube b t) ρ (frontier (dblCube b t)) : ℝ≥0∞) with hN
  have hae : ∀ᵐ ω ∂P, countB b t (D (fieldX P W ω)) ρ = N ω := by
    filter_upwards [MinkowskiContent.Field.ae_isLength_fieldX hD hW] with ω hω
    exact (internalCoverNum_eq_countB hω ht ρ).symm
  have hpt : ∀ ω, N ω ^ Pb ≤ 2 ^ Pb * ((N ω - 1) ^ Pb + 1) := fun ω => by
    calc N ω ^ Pb ≤ ((N ω - 1) + 1) ^ Pb := ENNReal.rpow_le_rpow le_tsub_add hPb0
      _ ≤ 2 ^ Pb * ((N ω - 1) ^ Pb + 1 ^ Pb) := MinkowskiContent.Moments.add_rpow_le_two_rpow_mul _ _ hPb0
      _ = 2 ^ Pb * ((N ω - 1) ^ Pb + 1) := by rw [ENNReal.one_rpow]
  have hK : ∫⁻ ω, (N ω - 1) ^ Pb ∂P ≤ ENNReal.ofReal (C * min (ρ ^ (-(Pb * α))) (ρ ^ (-q))) := hI6 b t ht ht1 ρ hρ
  have hone : 1 ≤ ρ ^ (-(Pb * α)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by nlinarith)
  have h2 : (2 : ℝ≥0∞) ^ Pb = ENNReal.ofReal (2 ^ Pb) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg zero_le_two hPb0, ENNReal.ofReal_ofNat]
  calc ∫⁻ ω, countB b t (D (fieldX P W ω)) ρ ^ Pb ∂P = ∫⁻ ω, N ω ^ Pb ∂P :=
        lintegral_congr_ae (hae.mono fun ω h => by dsimp only; rw [h])
    _ ≤ ∫⁻ ω, 2 ^ Pb * ((N ω - 1) ^ Pb + 1) ∂P := lintegral_mono hpt
    _ = 2 ^ Pb * ((∫⁻ ω, (N ω - 1) ^ Pb ∂P) + 1) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hPb0 ENNReal.ofNat_ne_top),
          lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (2 ^ Pb) * (ENNReal.ofReal (C * min (ρ ^ (-(Pb * α))) (ρ ^ (-q))) + 1) := by
        rw [h2]; exact mul_le_mul_right (add_le_add hK le_rfl) _
    _ = ENNReal.ofReal (2 ^ Pb * (C * min (ρ ^ (-(Pb * α))) (ρ ^ (-q)) + 1)) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (2 ^ Pb * (C + 1) * ρ ^ (-(Pb * α))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [min_le_left (ρ ^ (-(Pb * α))) (ρ ^ (-q)), mul_le_mul_of_nonneg_left
          (min_le_left (ρ ^ (-(Pb * α))) (ρ ^ (-q))) hC]

/-- **Lemma 9.1 (b).** For every `p ∈ (0, P_b)` and every cube `C = cube b t` (`0 < t ≤ 1`) there is `C₀` such that for every
continuous `g` with `lo ≤ ξ g ≤ hi` on `3C`: `E[B_C(D_{X+g})^p] ≤ C₀ e^{pα(hi − lo)}`. -/
theorem lintegral_capB_rpow_le (hd : 2 ≤ d) (hξ : 0 < ξ) (hQ : 0 ≤ Q) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {q Pb α : ℝ} (hq : 0 < q) (hq' : q < 2 * Q / ξ) (hPb : 1 ≤ Pb) (hα0 : 0 < α)
    (hPα : Pb * α ≤ q) (hα : ((d : ℝ) - 1) * q < chi ξ Q q * α) (hPχ : ((d : ℝ) - 1) * Pb < chi ξ Q q) {p : ℝ}
    (hp : 0 < p) (hpP : p < Pb) (b : Fin d → ℝ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (g : C(Rd d, ℝ)) (lo hi : ℝ), (∀ x ∈ tripleCube b t, lo ≤ ξ * g x) →
      (∀ x ∈ tripleCube b t, ξ * g x ≤ hi) →
        ∫⁻ ω, capB (D (addFun (fieldX P W ω) g)) b t ^ p ∂P ≤ ENNReal.ofReal (C₀ * Real.exp (p * α * (hi - lo))) := by
  have hP := hW.isProbabilityMeasure
  obtain ⟨C₁, hC₁, hcount⟩ := exists_lintegral_countB_rpow_le hd hξ hD hW hq hq' hPb hα0 hPα hα hPχ
  have hPb0 : 0 < Pb := hp.trans hpP
  set θ : ℝ := p / Pb with hθ
  have hθ0 : 0 < θ := div_pos hp hPb0
  have hθ1 : θ < 1 := (div_lt_one hPb0).2 hpP
  set s : ℝ := (p * α + 1) / (1 - θ) with hsdef
  have hs0 : 0 < s := div_pos (by positivity) (by linarith)
  have hs : s * (1 - θ) = p * α + 1 := by rw [hsdef]; field_simp [show (1 - θ) ≠ 0 by linarith]
  -- the measurable fine metric, the crossing distance and the counts (Borel versions)
  have hmX : Measurable fun ω => D (fieldX P W ω) := hD.measurable.comp (MinkowskiContent.Field.measurable_fieldX hW)
  set Zb : Ω → ℝ≥0∞ := fun ω => crossB b t (D (fieldX P W ω)) with hZb
  have hZbm : Measurable Zb := (measurable_crossB b t).comp hmX
  set NB : ℝ → Ω → ℝ≥0∞ := fun ρ ω => countB b t (D (fieldX P W ω)) ρ with hNB
  have hNBm : ∀ ρ, Measurable (NB ρ) := fun ρ => (measurable_countB b t ρ).comp hmX
  -- I-A7: `M = E[Z^{−s}] < ∞`
  set M : ℝ≥0∞ := ∫⁻ ω, Zb ω ^ (-s) ∂P with hMdef
  have hMfin : M ≠ ⊤ := by
    have h7 := MinkowskiContent.Moments.lintegral_setDistIn_fieldX_rpow_neg_lt_top hd hξ hQ hD hW (tripleCube b t)
      (isCompact_frontier_dblCube b t) (by positivity : 0 < t / 4) (fun x hx y hy => quarter_le_norm_sub hx hy) hs0
      (B := frontier (fhCube b t))
    refine ne_of_lt (lt_of_eq_of_lt (lintegral_congr_ae ?_) h7)
    filter_upwards [MinkowskiContent.Field.ae_isLength_fieldX hD hW] with ω hω
    show crossB b t (D (fieldX P W ω)) ^ (-s) = cubeCross (D (fieldX P W ω)) b t ^ (-s)
    rw [cubeCross_eq_crossB hω ht]
  set Mr : ℝ := M.toReal with hMr
  have hMr0 : 0 ≤ Mr := ENNReal.toReal_nonneg
  set C₀ : ℝ := C₁ ^ θ * (1 + 2 * (Mr ^ (1 - θ) * (2 : ℝ) ^ (p * α))) * (4 : ℝ) ^ (p * α) with hC₀
  refine ⟨C₀, by positivity, fun g lo hi hlo hhi => ?_⟩
  -- `lo ≤ hi` (the triple is nonempty)
  have hlohi : lo ≤ hi := by
    obtain ⟨x, hx⟩ := MinkowskiContent.Scale.cube_nonempty (a := b) ht.le
    have hxV := cube_subset_tripleCube ht hx
    exact (hlo x hxV).trans (hhi x hxV)
  set c₀ : ℝ := Real.exp (-(hi - lo)) / 4 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hc₀1 : c₀ ≤ 1 / 4 := by
    rw [hc₀]; gcongr; exact Real.exp_le_one_iff.2 (by linarith)
  set ρ : ℕ → ℝ := fun j => c₀ * (2 : ℝ) ^ (-((j : ℝ) + 1)) with hρ
  have hρ0 : ∀ j, 0 < ρ j := fun j => mul_pos hc₀0 (Real.rpow_pos_of_pos two_pos _)
  have hρ1 : ∀ j, ρ j ≤ 1 := fun j => by
    have : (2 : ℝ) ^ (-((j : ℝ) + 1)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith [j.cast_nonneg (α := ℝ)])
    calc ρ j = c₀ * (2 : ℝ) ^ (-((j : ℝ) + 1)) := rfl
      _ ≤ 1 / 4 * 1 := mul_le_mul hc₀1 this (by positivity) (by norm_num)
      _ ≤ 1 := by norm_num
  set E : ℕ → Set Ω := fun j => {ω | Zb ω ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ)))} with hE
  have hEm : ∀ j, MeasurableSet (E j) := fun j => measurableSet_le hZbm measurable_const
  -- the pathwise dyadic bound
  have hpath : ∀ᵐ ω ∂P, capB (D (addFun (fieldX P W ω) g)) b t ^ p ≤
      NB c₀ ω ^ p + ∑' j : ℕ, NB (ρ j) ω ^ p * (E j).indicator 1 ω := by
    filter_upwards [ae_capB_addFun_le hD hW b ht, MinkowskiContent.Field.ae_isLength_fieldX hD hW] with ω hω hL
    have h1 := hω g lo hi hlo hhi
    rw [internalCoverNum_eq_countB hL ht, cubeCross_eq_crossB hL ht] at h1
    have hrad : Real.exp (-(hi - lo)) * (crossB b t (D (fieldX P W ω))).toReal / 4 = c₀ * (Zb ω).toReal := by
      rw [hc₀]; ring
    rw [hrad] at h1
    have hZpos : 0 < (Zb ω).toReal := by
      have := cubeCross_toReal_pos hL (b := b) ht; rwa [cubeCross_eq_crossB hL ht] at this
    have hZtop : Zb ω ≠ ⊤ := by
      have := cubeCross_lt_top hL (b := b) ht; rw [cubeCross_eq_crossB hL ht] at this; exact this.ne
    have hanti : ∀ r r' : ℝ, r ≤ r' → NB r' ω ≤ NB r ω := fun r r' h => by
      simp only [hNB]
      rw [← internalCoverNum_eq_countB hL ht, ← internalCoverNum_eq_countB hL ht]
      exact ENat.toENNReal_le.2 (MinkowskiContent.Coarse.internalCoverNum_anti_radius _ _ _ h)
    refine (ENNReal.rpow_le_rpow h1 hp.le).trans ?_
    by_cases hz1 : 1 < (Zb ω).toReal
    · exact (ENNReal.rpow_le_rpow (hanti _ _ (by nlinarith)) hp.le).trans le_self_add
    · obtain ⟨j, hj1, hj2⟩ := exists_nat_dyadic hZpos (not_lt.1 hz1)
      have hEj : ω ∈ E j := by
        show Zb ω ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ)))
        rw [← ENNReal.ofReal_toReal hZtop]; exact ENNReal.ofReal_le_ofReal hj2
      calc countB b t (D (fieldX P W ω)) (c₀ * (Zb ω).toReal) ^ p ≤ NB (ρ j) ω ^ p :=
            ENNReal.rpow_le_rpow (hanti _ _ (mul_le_mul_of_nonneg_left hj1.le hc₀0.le)) hp.le
        _ = NB (ρ j) ω ^ p * (E j).indicator 1 ω := by rw [indicator_of_mem hEj]; simp
        _ ≤ ∑' j : ℕ, NB (ρ j) ω ^ p * (E j).indicator 1 ω :=
            ENNReal.le_tsum (f := fun j => NB (ρ j) ω ^ p * (E j).indicator 1 ω) j
        _ ≤ _ := le_add_self
  -- integrate
  have hterm : ∀ j, ∫⁻ ω, NB (ρ j) ω ^ p * (E j).indicator 1 ω ∂P ≤
      ENNReal.ofReal (C₁ ^ θ * Mr ^ (1 - θ) * c₀ ^ (-(p * α)) * (2 : ℝ) ^ (p * α) * (1 / 2) ^ j) := by
    intro j
    have hH := lintegral_rpow_mul_indicator_le (P := P) (hNBm (ρ j)).aemeasurable (hEm j) hp hpP
    have hcj := hcount b t ht ht1 (ρ j) (hρ0 j) (hρ1 j)
    have hej : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ)) := Real.rpow_pos_of_pos two_pos _
    have hPE : P (E j) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * s)) * Mr) := by
      have hmk := measure_le_le_rpow_mul_lintegral hZbm.aemeasurable (ENNReal.ofReal_pos.2 hej).ne'
        ENNReal.ofReal_ne_top hs0 (P := P)
      refine hmk.trans (le_of_eq ?_)
      rw [ENNReal.ofReal_rpow_of_nonneg hej.le hs0.le, ← Real.rpow_mul two_pos.le, ENNReal.ofReal_mul (by positivity),
        hMr, ENNReal.ofReal_toReal hMfin, neg_mul]
    calc ∫⁻ ω, NB (ρ j) ω ^ p * (E j).indicator 1 ω ∂P
        ≤ (∫⁻ ω, NB (ρ j) ω ^ Pb ∂P) ^ θ * P (E j) ^ (1 - θ) := hH
      _ ≤ ENNReal.ofReal (C₁ * ρ j ^ (-(Pb * α))) ^ θ *
            ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * s)) * Mr) ^ (1 - θ) :=
          mul_le_mul' (ENNReal.rpow_le_rpow hcj hθ0.le) (ENNReal.rpow_le_rpow hPE (by linarith))
      _ = ENNReal.ofReal ((C₁ * ρ j ^ (-(Pb * α))) ^ θ * ((2 : ℝ) ^ (-((j : ℝ) * s)) * Mr) ^ (1 - θ)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith), ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (C₁ ^ θ * Mr ^ (1 - θ) * c₀ ^ (-(p * α)) * (2 : ℝ) ^ (p * α) * (1 / 2) ^ j) := by
          rw [dyadic_term_eq hC₁ hMr0 hc₀0 hp hpP hs j]
  have hfirst : ∫⁻ ω, NB c₀ ω ^ p ∂P ≤ ENNReal.ofReal (C₁ ^ θ * c₀ ^ (-(p * α))) := by
    have hH := lintegral_rpow_mul_indicator_le (hNBm c₀).aemeasurable MeasurableSet.univ hp hpP (P := P)
    simp only [indicator_univ, Pi.one_apply, mul_one, measure_univ, ENNReal.one_rpow] at hH
    have hc := hcount b t ht ht1 c₀ hc₀0 (by linarith)
    calc ∫⁻ ω, NB c₀ ω ^ p ∂P ≤ (∫⁻ ω, NB c₀ ω ^ Pb ∂P) ^ θ := hH
      _ ≤ ENNReal.ofReal (C₁ * c₀ ^ (-(Pb * α))) ^ θ := ENNReal.rpow_le_rpow hc hθ0.le
      _ = ENNReal.ofReal (C₁ ^ θ * c₀ ^ (-(p * α))) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0.le, Real.mul_rpow hC₁ (by positivity),
            ← Real.rpow_mul hc₀0.le]
          congr 3; rw [hθ]; field_simp
  set K : ℝ := C₁ ^ θ * Mr ^ (1 - θ) * c₀ ^ (-(p * α)) * (2 : ℝ) ^ (p * α) with hK
  have hK0 : 0 ≤ K := by positivity
  have hc₀pow : c₀ ^ (-(p * α)) = Real.exp (p * α * (hi - lo)) * (4 : ℝ) ^ (p * α) := by
    rw [hc₀, Real.div_rpow (Real.exp_pos _).le (by norm_num), ← Real.exp_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
      div_inv_eq_mul]
    congr 2; ring
  calc ∫⁻ ω, capB (D (addFun (fieldX P W ω) g)) b t ^ p ∂P
      ≤ ∫⁻ ω, (NB c₀ ω ^ p + ∑' j : ℕ, NB (ρ j) ω ^ p * (E j).indicator 1 ω) ∂P := lintegral_mono_ae hpath
    _ = (∫⁻ ω, NB c₀ ω ^ p ∂P) + ∑' j : ℕ, ∫⁻ ω, NB (ρ j) ω ^ p * (E j).indicator 1 ω ∂P := by
        rw [lintegral_add_left ((hNBm c₀).pow_const p)]
        congr 1
        exact lintegral_tsum fun j => (((hNBm (ρ j)).pow_const p).mul (measurable_one.indicator (hEm j))).aemeasurable
    _ ≤ ENNReal.ofReal (C₁ ^ θ * c₀ ^ (-(p * α))) + ∑' j : ℕ, ENNReal.ofReal (K * (1 / 2) ^ j) :=
        add_le_add hfirst (ENNReal.tsum_le_tsum fun j => by rw [hK]; exact hterm j)
    _ = ENNReal.ofReal (C₁ ^ θ * c₀ ^ (-(p * α)) + 2 * K) := by
        rw [tsum_ofReal_geom hK0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ = ENNReal.ofReal (C₀ * Real.exp (p * α * (hi - lo))) := by
        congr 1
        rw [hK, hC₀, hc₀pow]; ring

/-- **The cap of the toll**: `E[B^p] ≤ C₀ e^{pα(hi − lo)}` for `B = 1 + Σ_k B_{A_k}` (children of `cube a s`, `s ≤ 1`),
every continuous `g` with `lo ≤ ξ g ≤ hi` on `3A`. -/
theorem lintegral_tollB_rpow_le (hd : 2 ≤ d) (hξ : 0 < ξ) (hQ : 0 ≤ Q) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {q Pb α : ℝ} (hq : 0 < q) (hq' : q < 2 * Q / ξ) (hPb : 1 ≤ Pb) (hα0 : 0 < α)
    (hPα : Pb * α ≤ q) (hα : ((d : ℝ) - 1) * q < chi ξ Q q * α) (hPχ : ((d : ℝ) - 1) * Pb < chi ξ Q q) {p : ℝ}
    (hp : 0 < p) (hpP : p < Pb) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {m : ℕ} (hm : 0 < m) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (g : C(Rd d, ℝ)) (lo hi : ℝ), (∀ x ∈ tripleCube a s, lo ≤ ξ * g x) →
      (∀ x ∈ tripleCube a s, ξ * g x ≤ hi) →
        ∫⁻ ω, tollB (D (addFun (fieldX P W ω) g)) m a s ^ p ∂P ≤ ENNReal.ofReal (C₀ * Real.exp (p * α * (hi - lo))) := by
  classical
  have hP := hW.isProbabilityMeasure
  have ht := child_side_pos hs hm (s := s)
  have ht1 : s / (m : ℝ) ^ 1 ≤ 1 :=
    (div_le_self hs.le (by rw [pow_one]; exact_mod_cast hm)).trans hs1
  have hex : ∀ k ∈ gen d m 1, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (g : C(Rd d, ℝ)) (lo hi : ℝ),
      (∀ x ∈ tripleCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1), lo ≤ ξ * g x) →
      (∀ x ∈ tripleCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1), ξ * g x ≤ hi) →
        ∫⁻ ω, capB (D (addFun (fieldX P W ω) g)) (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) ^ p ∂P ≤
          ENNReal.ofReal (C₀ * Real.exp (p * α * (hi - lo))) := fun k _ =>
    lintegral_capB_rpow_le hd hξ hQ hD hW hq hq' hPb hα0 hPα hα hPχ hp hpP _ ht ht1
  choose! Ck hCk0 hCk using hex
  set Mc : ℝ := ((gen d m 1).card : ℝ) with hMc
  refine ⟨2 ^ p * (1 + Mc ^ p * ∑ k ∈ gen d m 1, Ck k),
    mul_nonneg (by positivity) (add_nonneg zero_le_one (mul_nonneg (by positivity) (Finset.sum_nonneg hCk0))),
    fun g lo hi hlo hhi => ?_⟩
  have hlohi : lo ≤ hi := by
    obtain ⟨x, hx⟩ := MinkowskiContent.Scale.cube_nonempty (a := a) hs.le
    have hxV := cube_subset_tripleCube hs hx
    exact (hlo x hxV).trans (hhi x hxV)
  have hexp1 : 1 ≤ Real.exp (p * α * (hi - lo)) := Real.one_le_exp (by
    have : 0 ≤ hi - lo := by linarith
    positivity)
  have hchild : ∀ k ∈ gen d m 1, ∫⁻ ω, capB (D (addFun (fieldX P W ω) g)) (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) ^ p ∂P ≤
      ENNReal.ofReal (Ck k * Real.exp (p * α * (hi - lo))) := fun k hk =>
    hCk k hk g lo hi (fun x hx => hlo x (childTriple_subset hs hm hk hx)) fun x hx => hhi x (childTriple_subset hs hm hk hx)
  set cap : (Fin d → ℕ) → Ω → ℝ≥0∞ := fun k ω =>
    capB (D (addFun (fieldX P W ω) g)) (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) with hcap
  have hpt : ∀ ω, tollB (D (addFun (fieldX P W ω) g)) m a s ^ p ≤
      2 ^ p * (1 + ((gen d m 1).card : ℝ≥0∞) ^ p * ∑ k ∈ gen d m 1, cap k ω ^ p) := fun ω => by
    have h1 := MinkowskiContent.Moments.add_rpow_le_two_rpow_mul 1 (∑ k ∈ gen d m 1, cap k ω) hp.le
    have h2 := MinkowskiContent.Moments.finset_sum_rpow_le (gen d m 1) (fun k => cap k ω) hp
    rw [ENNReal.one_rpow] at h1
    calc tollB (D (addFun (fieldX P W ω) g)) m a s ^ p = (1 + ∑ k ∈ gen d m 1, cap k ω) ^ p := rfl
      _ ≤ 2 ^ p * (1 + (∑ k ∈ gen d m 1, cap k ω) ^ p) := h1
      _ ≤ 2 ^ p * (1 + ((gen d m 1).card : ℝ≥0∞) ^ p * ∑ k ∈ gen d m 1, cap k ω ^ p) :=
          mul_le_mul_right (add_le_add le_rfl h2) _
  have hcapm : ∀ k ∈ gen d m 1, AEMeasurable (fun ω => cap k ω ^ p) P := fun k _ =>
    (aemeasurable_capB_addFun hD hW g _ ht).pow_const p
  have h2p : (2 : ℝ≥0∞) ^ p = ENNReal.ofReal (2 ^ p) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg zero_le_two hp.le, ENNReal.ofReal_ofNat]
  have hMp : ((gen d m 1).card : ℝ≥0∞) ^ p = ENNReal.ofReal (Mc ^ p) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, hMc, ENNReal.ofReal_natCast]
  calc ∫⁻ ω, tollB (D (addFun (fieldX P W ω) g)) m a s ^ p ∂P
      ≤ ∫⁻ ω, 2 ^ p * (1 + ((gen d m 1).card : ℝ≥0∞) ^ p * ∑ k ∈ gen d m 1, cap k ω ^ p) ∂P := lintegral_mono hpt
    _ = 2 ^ p * (1 + ((gen d m 1).card : ℝ≥0∞) ^ p * ∑ k ∈ gen d m 1, ∫⁻ ω, cap k ω ^ p ∂P) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofNat_ne_top),
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.natCast_ne_top _)),
          lintegral_finsetSum' _ hcapm]
    _ ≤ 2 ^ p * (1 + ((gen d m 1).card : ℝ≥0∞) ^ p * ∑ k ∈ gen d m 1, ENNReal.ofReal (Ck k * Real.exp (p * α * (hi - lo)))) :=
        mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right (Finset.sum_le_sum hchild) _)) _
    _ = ENNReal.ofReal (2 ^ p * (1 + Mc ^ p * ∑ k ∈ gen d m 1, Ck k * Real.exp (p * α * (hi - lo)))) := by
        have hsum0 : 0 ≤ ∑ k ∈ gen d m 1, Ck k * Real.exp (p * α * (hi - lo)) :=
          Finset.sum_nonneg fun k hk => mul_nonneg (hCk0 k hk) (Real.exp_pos _).le
        rw [← ENNReal.ofReal_sum_of_nonneg fun k hk => mul_nonneg (hCk0 k hk) (Real.exp_pos _).le, h2p, hMp,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (mul_nonneg (by positivity) hsum0), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (2 ^ p * (1 + Mc ^ p * ∑ k ∈ gen d m 1, Ck k) * Real.exp (p * α * (hi - lo))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.sum_mul]
        have hS : 0 ≤ ∑ k ∈ gen d m 1, Ck k := Finset.sum_nonneg hCk0
        have hMcp : 0 ≤ Mc ^ p := by positivity
        have h2p' : 0 ≤ (2 : ℝ) ^ p := by positivity
        nlinarith [mul_nonneg h2p' (mul_nonneg hMcp hS), mul_le_mul_of_nonneg_left hexp1 h2p']

end Field

end MinkowskiContent.Toll
