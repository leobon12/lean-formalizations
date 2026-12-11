import MinkowskiContent.Boundary.Excess
import MinkowskiContent.Boundary.Skeleton
import MinkowskiContent.Scale.FieldMoments

/-!
# Higher moments of covering excesses of cubes (blueprint B §4, Lemma 8.1′ = D4; packet MB-2)

Source: [MC] §8 (Lemma 8.1), replaced for `δ = Q − γ > 0` by blueprint `blueprint/B.md` §4 (Lemma 4.1 = Lemma 8.1′,
"neighbouring covering counts", with changed exponents) and §5.3 (ii) (its use in Proposition 9.2′, with the Weyl
factors of §5.5 (a)).

For a strong metric `D` at `(ξ, Q)` (`ξ > 0`, `d ≥ 2`) and the fine field `X` of a white noise, with
`V_ε(C) = N_ε(C; D^{3C}) − 1` (MB-1's `cubeExcess`):

* `lintegral_cubeExcess_fieldX_rpow_le` (**the `R`-th moment of a single `V_ε`**): if `R ≥ 1`, `q > 0` and `χ(q) > dR`,
  then `E[V_ε(C; D_X)^R] ≤ C ε^{-q} r^{χ(q)}` for every cube `C` of side `0 < r ≤ 1` (any position), every `ε > 0`;
* `lintegral_cubeExcess_fieldX_rpow_le_min`: two exponents, `C min{ε^{-p₁} r^{χ(p₁)}, ε^{-p₂} r^{χ(p₂)}}`;
* for `D_{X+g}` (deterministic `g`, `ξ g ≤ b` on `3C`), with the Weyl factors `e^{pᵢ b}`:
  `lintegral_cubeExcess_addFun_rpow_le_min` (one cube), `lintegral_min_cubeExcess_addFun_rpow_le_min` (pairs:
  Lemma 8.1′'s left side), `lintegral_sum_min_cubeExcess_addFun_rpow_le` (finite sums of pair minima, §5.3 (ii)'s
  `J_ε`, factor `#S^R`), and `aemeasurable_cubeExcess_addFun`.

**Route [CHANGED w.r.t. blueprint B §4, Steps 1–9].** In the subcritical case the pair structure is not needed: the
`R`-th moment of a *single* excess is finite with small-radius exponent `q` as soon as `χ(q) > dR`, and
`min{V_ε(A), V_ε(B)}^R ≤ V_ε(A)^R`. The single-cube bound is packet MA-4's (5.3)
(`Boundary.exists_lintegral_coverExcess_le`: pruned dyadic tree, `E b_n^R ≤ 2^{dn(R−1)} E b_n`, Markov with the
full-cube moment, geometric weights) for one full cube (`k = d`, `p = R`, `β = q`, margin `1`, `U = 3C`). No
recursion over neighbouring pairs, no contraction in a subdivision factor, no coarse-multiplier freezing and no
finite-range independence are needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Neighbour

open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric addFun)
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube tripleCube internalCoverNum)
open MinkowskiContent.Field (fieldX)
open MinkowskiContent.Coarse (chi)
open MinkowskiContent.Scale (cubeExcess cubeCount aemeasurable_cubeExcess aemeasurable_D_fieldX cubeExcess_addFun_le
  le_ofReal_max_mul_min)

variable {d : ℕ}

/-! ## Elementary facts -/

/-- A positive exponent with `χ(q) > 0` is below `2Q/ξ` (`ξ > 0`). -/
theorem lt_two_mul_div_of_chi_pos {ξ Q q : ℝ} (hξ : 0 < ξ) (hq : 0 < q) (h : 0 < chi ξ Q q) : q < 2 * Q / ξ := by
  unfold chi at h
  rw [lt_div_iff₀ hξ]
  by_contra hcon
  have h2 := mul_le_mul_of_nonneg_left (not_lt.1 hcon) (by positivity : (0 : ℝ) ≤ ξ * q / 2)
  nlinarith

/-- `(ε / e^b)^{-p} = e^{p b} ε^{-p}`. -/
theorem div_exp_rpow_neg {ε : ℝ} (hε : 0 < ε) (b p : ℝ) :
    (ε / Real.exp b) ^ (-p) = Real.exp (p * b) * ε ^ (-p) := by
  rw [Real.div_rpow hε.le (Real.exp_pos b).le, ← Real.exp_mul, Real.rpow_neg hε.le]
  have h2 : Real.exp (b * -p) = (Real.exp (p * b))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [h2, div_inv_eq_mul]
  ring

/-! ## The fine field -/

section Field

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **The `R`-th moment of a single `V_ε` (Lemma 8.1′, single-cube form)**: for `d ≥ 2`, `R ≥ 1`, `q > 0` with
`χ(q) > dR`, `E[V_ε(C; D_X)^R] ≤ C ε^{-q} r^{χ(q)}` for every cube `C = cube a r` of side `0 < r ≤ 1` and every `ε > 0`.
This is packet MA-4's (5.3) (`Boundary.exists_lintegral_coverExcess_le`) for one full cube. -/
theorem lintegral_cubeExcess_fieldX_rpow_le (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) (hχ : (d : ℝ) * R < chi ξ Q q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, cubeExcess (D (fieldX P W ω)) ε a r ^ R ∂P ≤ ENNReal.ofReal (C * ε ^ (-q) * r ^ chi ξ Q q) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq' : q < 2 * Q / ξ :=
    lt_two_mul_div_of_chi_pos hξ hq (lt_of_le_of_lt (mul_nonneg hd0 (by linarith)) hχ)
  have hconn : IsPreconnected (⋃ j ∈ ({()} : Finset Unit),
      MinkowskiContent.Boundary.box ((fun _ => 0 : Unit → Fin d → ℝ) j) ((fun _ _ => (1 : ℝ)) j)) := by
    have e : (⋃ j ∈ ({()} : Finset Unit),
        MinkowskiContent.Boundary.box ((fun _ => 0 : Unit → Fin d → ℝ) j) ((fun _ _ => (1 : ℝ)) j)) =
        MinkowskiContent.Boundary.box (0 : Fin d → ℝ) (fun _ => (1 : ℝ)) := by
      ext x; simp
    rw [e]
    exact MinkowskiContent.Boundary.isPreconnected_box _ _
  obtain ⟨C, hC, h⟩ := MinkowskiContent.Boundary.exists_lintegral_coverExcess_le hd hξ hD hW
    ({()} : Finset Unit) (Finset.singleton_nonempty _) (fun _ => 0) (fun _ _ => (1 : ℝ))
    (fun _ _ _ => zero_le_one) one_pos hconn (k := d) (fun _ _ => MinkowskiContent.Boundary.boxDim_le _)
    hq hq' hR hq le_rfl (by have := mul_lt_mul_of_pos_right hχ hq; linarith)
  refine ⟨C, hC, fun a r hr hr1 ε hε => ?_⟩
  have hU : ∀ j ∈ ({()} : Finset Unit), MinkowskiContent.Boundary.nbhd (a + r • (fun _ => 0 : Unit → Fin d → ℝ) j)
      (r • (fun _ _ => (1 : ℝ) : Unit → Fin d → ℝ) j) (r * 1) ⊆ tripleCube a r := by
    intro j _
    have := MinkowskiContent.Boundary.nbhd_cube_eq_tripleCube a r
    simp only [smul_zero, add_zero, mul_one]
    rw [← this]
    intro x hx
    simpa [MinkowskiContent.Boundary.nbhd] using hx
  have h1 := h a r hr hr1 (tripleCube a r) hU ε hε
  have hset : (⋃ j ∈ ({()} : Finset Unit), MinkowskiContent.Boundary.box (a + r • (fun _ => 0 : Unit → Fin d → ℝ) j)
      (r • (fun _ _ => (1 : ℝ) : Unit → Fin d → ℝ) j)) = cube a r := by
    simp only [Finset.mem_singleton, smul_zero, add_zero]
    ext x
    simp [MinkowskiContent.Boundary.box, cube]
  rw [hset, show chi ξ Q q * q / q = chi ξ Q q by field_simp] at h1
  exact h1

/-- **The `R`-th moment of a single `V_ε`, two exponents**:
`E[V_ε(C; D_X)^R] ≤ C min{ε^{-p₁} r^{χ(p₁)}, ε^{-p₂} r^{χ(p₂)}}` (`d ≥ 2`, `R ≥ 1`, `pᵢ > 0`, `χ(pᵢ) > dR`). -/
theorem lintegral_cubeExcess_fieldX_rpow_le_min (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {R p₁ p₂ : ℝ} (hR : 1 ≤ R) (hp₁ : 0 < p₁) (hχ₁ : (d : ℝ) * R < chi ξ Q p₁)
    (hp₂ : 0 < p₂) (hχ₂ : (d : ℝ) * R < chi ξ Q p₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, cubeExcess (D (fieldX P W ω)) ε a r ^ R ∂P ≤
        ENNReal.ofReal (C * min (ε ^ (-p₁) * r ^ chi ξ Q p₁) (ε ^ (-p₂) * r ^ chi ξ Q p₂)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := lintegral_cubeExcess_fieldX_rpow_le hd hξ hD hW hR hp₁ hχ₁
  obtain ⟨C₂, hC₂, h₂⟩ := lintegral_cubeExcess_fieldX_rpow_le hd hξ hD hW hR hp₂ hχ₂
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun a r hr hr1 ε hε => le_ofReal_max_mul_min (by positivity)
    (by positivity) ?_ ?_⟩
  · rw [← mul_assoc]; exact h₁ a r hr hr1 ε hε
  · rw [← mul_assoc]; exact h₂ a r hr hr1 ε hε

/-- `V_ε(C; D_{X+g})` is a.e.-measurable (deterministic `g`, `r > 0`): MB-1's `aemeasurable_cubeExcess` with
`G = D ∘ (X + g)` (measurable) and MA-2's `ae_forall_isLength_addFun`. -/
theorem aemeasurable_cubeExcess_addFun (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (g : C(Rd d, ℝ))
    (ε : ℝ) (a : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    AEMeasurable (fun ω => cubeExcess (D (addFun (fieldX P W ω) g)) ε a r) P := by
  have := hW.isProbabilityMeasure
  refine aemeasurable_cubeExcess ?_ ?_ ε a hr
  · exact (hD.measurable.comp ((HigherDimLQGMetric.measurable_addFun_left g).comp
      (MinkowskiContent.Field.measurable_fieldX hW))).aemeasurable
  · exact (MinkowskiContent.Coarse.ae_forall_isLength_addFun hD P
      (MinkowskiContent.Field.isLGFPlusCont_fieldX hW)).mono fun ω hω => hω g

/-- **The `R`-th moment of a single `V_ε` for `D_{X+g}`, two exponents** (deterministic `g`, `ξ g ≤ b` on `3C`):
`E[V_ε(C; D_{X+g})^R] ≤ C min{e^{p₁b} ε^{-p₁} r^{χ(p₁)}, e^{p₂b} ε^{-p₂} r^{χ(p₂)}}`. -/
theorem lintegral_cubeExcess_addFun_rpow_le_min (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {R p₁ p₂ : ℝ} (hR : 1 ≤ R) (hp₁ : 0 < p₁) (hχ₁ : (d : ℝ) * R < chi ξ Q p₁)
    (hp₂ : 0 < p₂) (hχ₂ : (d : ℝ) * R < chi ξ Q p₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Rd d, ℝ)) (b : ℝ) (a : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 →
      (∀ x ∈ tripleCube a r, ξ * g x ≤ b) → ∀ ε : ℝ, 0 < ε →
        ∫⁻ ω, cubeExcess (D (addFun (fieldX P W ω) g)) ε a r ^ R ∂P ≤
          ENNReal.ofReal (C * min (Real.exp (p₁ * b) * ε ^ (-p₁) * r ^ chi ξ Q p₁)
            (Real.exp (p₂ * b) * ε ^ (-p₂) * r ^ chi ξ Q p₂)) := by
  obtain ⟨C, hC, h⟩ := lintegral_cubeExcess_fieldX_rpow_le_min hd hξ hD hW hR hp₁ hχ₁ hp₂ hχ₂
  refine ⟨C, hC, fun g b a r hr hr1 hb ε hε => ?_⟩
  have hεb : 0 < ε / Real.exp b := div_pos hε (Real.exp_pos b)
  calc ∫⁻ ω, cubeExcess (D (addFun (fieldX P W ω) g)) ε a r ^ R ∂P
      ≤ ∫⁻ ω, cubeExcess (D (fieldX P W ω)) (ε / Real.exp b) a r ^ R ∂P :=
        lintegral_mono_ae ((cubeExcess_addFun_le hD hW).mono fun ω hω =>
          ENNReal.rpow_le_rpow (hω g b a r hr hb ε) (by linarith))
    _ ≤ ENNReal.ofReal (C * min ((ε / Real.exp b) ^ (-p₁) * r ^ chi ξ Q p₁)
          ((ε / Real.exp b) ^ (-p₂) * r ^ chi ξ Q p₂)) := h a r hr hr1 _ hεb
    _ = _ := by rw [div_exp_rpow_neg hε, div_exp_rpow_neg hε]

/-- **Lemma 8.1′, pair form, for `D_{X+g}`** (deterministic `g`, `ξ g ≤ b` on `3A`): for any two cubes `A = cube a r`,
`B = cube a' r` of side `0 < r ≤ 1` (any positions),
`E[min{V_ε(A), V_ε(B)}^R] ≤ C min{e^{p₁b} ε^{-p₁} r^{χ(p₁)}, e^{p₂b} ε^{-p₂} r^{χ(p₂)}}` (`R ≥ 1`, `χ(pᵢ) > dR`). -/
theorem lintegral_min_cubeExcess_addFun_rpow_le_min (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {R p₁ p₂ : ℝ} (hR : 1 ≤ R) (hp₁ : 0 < p₁) (hχ₁ : (d : ℝ) * R < chi ξ Q p₁)
    (hp₂ : 0 < p₂) (hχ₂ : (d : ℝ) * R < chi ξ Q p₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Rd d, ℝ)) (b : ℝ) (a a' : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 →
      (∀ x ∈ tripleCube a r, ξ * g x ≤ b) → ∀ ε : ℝ, 0 < ε →
        ∫⁻ ω, min (cubeExcess (D (addFun (fieldX P W ω) g)) ε a r)
            (cubeExcess (D (addFun (fieldX P W ω) g)) ε a' r) ^ R ∂P ≤
          ENNReal.ofReal (C * min (Real.exp (p₁ * b) * ε ^ (-p₁) * r ^ chi ξ Q p₁)
            (Real.exp (p₂ * b) * ε ^ (-p₂) * r ^ chi ξ Q p₂)) := by
  obtain ⟨C, hC, h⟩ := lintegral_cubeExcess_addFun_rpow_le_min hd hξ hD hW hR hp₁ hχ₁ hp₂ hχ₂
  refine ⟨C, hC, fun g b a a' r hr hr1 hb ε hε =>
    le_trans (lintegral_mono fun ω => ?_) (h g b a r hr hr1 hb ε hε)⟩
  exact ENNReal.rpow_le_rpow (min_le_left _ _) (by linarith)

/-- **Finite families of pairs** (blueprint B §5.3 (ii), `J_ε = Σ_{pairs} min{V(A_i), V(A_j)}`): for a finite set `S` of
pairs of cubes `A_{c₁ s} = cube (c₁ s) r`, `A_{c₂ s} = cube (c₂ s) r` of side `0 < r ≤ 1` and a deterministic `g` with
`ξ g ≤ b` on every `3A_{c₁ s}`,
`E[(Σ_{s ∈ S} min{V_ε(A_{c₁ s}), V_ε(A_{c₂ s})})^R] ≤ #S^R C min{e^{p₁b} ε^{-p₁} r^{χ(p₁)}, e^{p₂b} ε^{-p₂} r^{χ(p₂)}}`
(`R ≥ 1`, `χ(pᵢ) > dR`; `C` does not depend on `S`, the corners, `g`, `b`, `r`, `ε`). -/
theorem lintegral_sum_min_cubeExcess_addFun_rpow_le {ι : Type*} (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {R p₁ p₂ : ℝ} (hR : 1 ≤ R) (hp₁ : 0 < p₁)
    (hχ₁ : (d : ℝ) * R < chi ξ Q p₁) (hp₂ : 0 < p₂) (hχ₂ : (d : ℝ) * R < chi ξ Q p₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ι) (c₁ c₂ : ι → Fin d → ℝ) (g : C(Rd d, ℝ)) (b : ℝ) (r : ℝ), 0 < r → r ≤ 1 →
      (∀ s ∈ S, ∀ x ∈ tripleCube (c₁ s) r, ξ * g x ≤ b) → ∀ ε : ℝ, 0 < ε →
        ∫⁻ ω, (∑ s ∈ S, min (cubeExcess (D (addFun (fieldX P W ω) g)) ε (c₁ s) r)
            (cubeExcess (D (addFun (fieldX P W ω) g)) ε (c₂ s) r)) ^ R ∂P ≤
          ENNReal.ofReal ((S.card : ℝ) ^ R * C * min (Real.exp (p₁ * b) * ε ^ (-p₁) * r ^ chi ξ Q p₁)
            (Real.exp (p₂ * b) * ε ^ (-p₂) * r ^ chi ξ Q p₂)) := by
  obtain ⟨C, hC, h⟩ := lintegral_cubeExcess_fieldX_rpow_le_min hd hξ hD hW hR hp₁ hχ₁ hp₂ hχ₂
  refine ⟨C, hC, fun S c₁ c₂ g b r hr hr1 hb ε hε => ?_⟩
  have hR0 : 0 ≤ R := by linarith
  have hεb : 0 < ε / Real.exp b := div_pos hε (Real.exp_pos b)
  set m : ℝ := min ((ε / Real.exp b) ^ (-p₁) * r ^ chi ξ Q p₁) ((ε / Real.exp b) ^ (-p₂) * r ^ chi ξ Q p₂)
    with hm
  have hmeas : ∀ s ∈ S, AEMeasurable (fun ω => cubeExcess (D (fieldX P W ω)) (ε / Real.exp b) (c₁ s) r ^ R) P :=
    fun s _ => (aemeasurable_cubeExcess (aemeasurable_D_fieldX hD hW)
      (MinkowskiContent.Field.ae_isLength_fieldX hD hW) _ _ hr).pow_const R
  have hS : ((S.card : ℝ≥0∞)) ^ (R - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
  calc ∫⁻ ω, (∑ s ∈ S, min (cubeExcess (D (addFun (fieldX P W ω) g)) ε (c₁ s) r)
          (cubeExcess (D (addFun (fieldX P W ω) g)) ε (c₂ s) r)) ^ R ∂P
      ≤ ∫⁻ ω, (S.card : ℝ≥0∞) ^ (R - 1) *
          ∑ s ∈ S, cubeExcess (D (fieldX P W ω)) (ε / Real.exp b) (c₁ s) r ^ R ∂P := by
        refine lintegral_mono_ae ((cubeExcess_addFun_le hD hW).mono fun ω hω => ?_)
        refine (ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hR).trans ?_
        gcongr with s hs
        exact (min_le_left _ _).trans (hω g b (c₁ s) r hr (hb s hs) ε)
    _ = (S.card : ℝ≥0∞) ^ (R - 1) *
          ∑ s ∈ S, ∫⁻ ω, cubeExcess (D (fieldX P W ω)) (ε / Real.exp b) (c₁ s) r ^ R ∂P := by
        rw [lintegral_const_mul' _ _ hS, lintegral_finsetSum' _ hmeas]
    _ ≤ (S.card : ℝ≥0∞) ^ (R - 1) * ∑ s ∈ S, ENNReal.ofReal (C * m) := by
        gcongr with s hs
        exact h (c₁ s) r hr hr1 _ hεb
    _ = ENNReal.ofReal ((S.card : ℝ) ^ R * C * m) := by
        have e1 : (S.card : ℝ≥0∞) ^ R = (S.card : ℝ≥0∞) ^ (R - 1) * (S.card : ℝ≥0∞) := by
          calc (S.card : ℝ≥0∞) ^ R = (S.card : ℝ≥0∞) ^ ((R - 1) + 1) := by rw [sub_add_cancel]
            _ = _ := by rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← e1, ← ENNReal.ofReal_natCast,
          ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hR0,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        congr 1
        ring
    _ = _ := by rw [hm, div_exp_rpow_neg hε, div_exp_rpow_neg hε]

end Field

end MinkowskiContent.Neighbour
