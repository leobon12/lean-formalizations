import CriticalCase.MK.Params.Boundary
import MinkowskiContent.Toll.Measurable
import MinkowskiContent.Toll.CapMoment
import MinkowskiContent.Prop92.Lip
import MinkowskiContent.Boundary.Cubes
import MinkowskiContent.Scale.Shrink

/-!
# P92C: Proposition 9.2 at δ = 0 (MK §9.3, l. 1214–1289)

Packet P92C of `planning/PACKETS-MK.md` (blueprint `MK-B.md` §3.10). For the unit cube `A = [0,1]^d`, its `m`-adic
children, a strong metric `D` at `Q = γ = √(2d)` and the perturbed fine field `D_{X+g}` (`|g| ≤ L` on `3A`):

* **(9.6)** `lintegral_min_rpow_le_interp`: `E min(Y, ηX)^v ≤ η^u (E X^p)^{u/p} (E Y^R)^{(v−u)/R}`
  (`0 ≤ u ≤ v`, `u/p + (v−u)/R ≤ 1`, any probability space; node `MK:eq9.6`), from the mixed Hölder inequality
  `lintegral_rpow_mul_rpow_le` and Jensen `lintegral_rpow_le_rpow_div`;
* **Proposition 9.2 (abstract)** `prop92_abstract`: the paper's proof (l. 1269–1286) as a statement about random
  variables `A, B, J, U, Z, S, I` satisfying the deterministic bounds (9.3) and (9.5) and the frozen moment bounds of
  §9.3 with one Weyl envelope `E` (the §9.4 remark "moment inputs with constant K ⇒ (9.7) with constant CK");
* the **frozen moments of §9.3 for `D_{X+g}`** (§9.4): cap `lintegral_tollB_rpow_le_crit`, neighbouring minimum
  `lintegral_tollJ_rpow_le` (from L81's `lemma81_crit`), marginal `lintegral_tollU_rpow_le` (from TT-2's
  `lintegral_cubeExcess_rpow_le_frac`), boundary `lintegral_tollZ_rpow_le_min` (both radius regimes), skeleton diameter
  `lintegral_diamIn_skel_rpow_le`;
* **Proposition 9.2 for `D_{X+g}`** `prop92_tollA` (the absolute toll `A_ε`) and `prop92_chiBar` (the smoothed toll
  `χ̄_ε` of a radius density `ρ`): `E|χ̄_ε|^v ≤ C e^{CL} ε^{−Δ} min(ε^{κ₀/2}, ε^{−κ₀/2})` for every `v ∈ [1, P]`.

The predecessor statements (TT-2, L81) enter only as hypotheses `hFrac`, `hMin` on one white-noise space (plan rule
D-6; the conditional headline is in `CriticalCase/MK/Crit/BToll.lean`). PAR's `Crit.Params` fixes the exponents.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalCase.MK.Crit.P92

open MinkowskiContent
open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric addFun diamIn)
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube tripleCube internalCoverNum)
open MinkowskiContent.Field (fieldX)
open MinkowskiContent.Coarse (chi)
open MinkowskiContent.Prop92 (budget budget_nonneg budget_of_le_one budget_of_one_le budget_anti)

variable {d : ℕ}

/-! ## Generic inequalities: Jensen, mixed Hölder, (9.6) -/

section Generic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Jensen on a probability space**: `∫ f^t ≤ (∫ f^s)^{t/s}` for `0 ≤ t ≤ s`, `0 < s`. -/
theorem lintegral_rpow_le_rpow_div [IsProbabilityMeasure P] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {t s : ℝ}
    (ht : 0 ≤ t) (hts : t ≤ s) (hs : 0 < s) :
    ∫⁻ ω, f ω ^ t ∂P ≤ (∫⁻ ω, f ω ^ s ∂P) ^ (t / s) := by
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := P) (hf.pow_const s) (aemeasurable_const (b := (1 : ℝ≥0∞)))
    (p := t / s) (q := 1 - t / s) (div_nonneg ht hs.le) (by rw [sub_nonneg, div_le_one hs]; exact hts) (by ring)
  simp only [ENNReal.one_rpow, mul_one, lintegral_const, measure_univ] at h
  calc ∫⁻ ω, f ω ^ t ∂P = ∫⁻ ω, (f ω ^ s) ^ (t / s) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [← ENNReal.rpow_mul]
        congr 1
        field_simp
    _ ≤ _ := h

/-- **Mixed Hölder** on a probability space: `∫ X^a Y^b ≤ (∫ X^{s_X})^{a/s_X} (∫ Y^{s_Y})^{b/s_Y}` whenever
`a, b ≥ 0`, `s_X, s_Y > 0` and `a/s_X + b/s_Y ≤ 1` (the unused reciprocal exponent goes to a factor one). -/
theorem lintegral_rpow_mul_rpow_le [IsProbabilityMeasure P] {X Y : Ω → ℝ≥0∞} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) {a b sX sY : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsX : 0 < sX) (hsY : 0 < sY)
    (hab : a / sX + b / sY ≤ 1) :
    ∫⁻ ω, X ω ^ a * Y ω ^ b ∂P ≤ (∫⁻ ω, X ω ^ sX ∂P) ^ (a / sX) * (∫⁻ ω, Y ω ^ sY ∂P) ^ (b / sY) := by
  set θ : ℝ := a / sX with hθ
  have hθ0 : 0 ≤ θ := div_nonneg ha hsX.le
  have hbs : 0 ≤ b / sY := div_nonneg hb hsY.le
  have hθ1 : θ ≤ 1 := by linarith
  rcases (sub_nonneg.2 hθ1).eq_or_lt with h0 | hpos
  · -- `θ = 1`, hence `b = 0`
    have hb0 : b / sY = 0 := by linarith
    have hb0' : b = 0 := by
      rcases (div_eq_zero_iff.1 hb0) with h | h
      · exact h
      · exact absurd h hsY.ne'
    have haX : a = sX := by
      have : a / sX = 1 := by linarith
      field_simp at this
      linarith
    have hθ1' : θ = 1 := by linarith
    simp only [hb0', ENNReal.rpow_zero, mul_one, zero_div]
    rw [hθ1', ENNReal.rpow_one, haX]
  · set θ' : ℝ := 1 - θ with hθ'
    have hYb : ∀ ω, Y ω ^ b = (Y ω ^ (b / θ')) ^ θ' := fun ω => by
      rw [← ENNReal.rpow_mul]
      congr 1
      field_simp
    have hXa : ∀ ω, X ω ^ a = (X ω ^ sX) ^ θ := fun ω => by
      rw [← ENNReal.rpow_mul]
      congr 1
      rw [hθ]
      field_simp
    have h1 := ENNReal.lintegral_mul_norm_pow_le (μ := P) (hX.pow_const sX) (hY.pow_const (b / θ'))
      (p := θ) (q := θ') hθ0 hpos.le (by rw [hθ']; ring)
    have hbθ : b / θ' ≤ sY := by
      rw [div_le_iff₀ hpos]
      have : b / sY ≤ θ' := by rw [hθ']; linarith
      rw [div_le_iff₀ hsY] at this
      linarith
    have hJ := lintegral_rpow_le_rpow_div (P := P) hY (div_nonneg hb hpos.le) hbθ hsY
    calc ∫⁻ ω, X ω ^ a * Y ω ^ b ∂P = ∫⁻ ω, (X ω ^ sX) ^ θ * (Y ω ^ (b / θ')) ^ θ' ∂P := by
          refine lintegral_congr fun ω => ?_
          rw [hXa, hYb]
      _ ≤ (∫⁻ ω, X ω ^ sX ∂P) ^ θ * (∫⁻ ω, Y ω ^ (b / θ') ∂P) ^ θ' := h1
      _ ≤ (∫⁻ ω, X ω ^ sX ∂P) ^ θ * ((∫⁻ ω, Y ω ^ sY ∂P) ^ (b / θ' / sY)) ^ θ' := by
          gcongr
      _ = _ := by
          rw [← ENNReal.rpow_mul]
          congr 2
          field_simp

/-- `min(y, x)^v ≤ x^u y^{v−u}` (`0 ≤ u ≤ v`). -/
theorem min_rpow_le_rpow_mul_rpow (x y : ℝ≥0∞) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    min y x ^ v ≤ x ^ u * y ^ (v - u) := by
  have hvu : 0 ≤ v - u := by linarith
  calc min y x ^ v = min y x ^ u * min y x ^ (v - u) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hu hvu]; congr 1; ring
    _ ≤ x ^ u * y ^ (v - u) := by
        gcongr
        · exact min_le_right _ _
        · exact min_le_left _ _

/-- **(9.6)** (MK l. 1216–1218; node `MK:eq9.6`): for `X, Y ≥ 0` on a probability space, `c < ∞`, `0 ≤ u ≤ v`, `p, R > 0`
with `u/p + (v−u)/R ≤ 1`: `E min(Y, cX)^v ≤ c^u (E X^p)^{u/p} (E Y^R)^{(v−u)/R}`. No independence is needed. -/
theorem lintegral_min_rpow_le_interp [IsProbabilityMeasure P] {X Y : Ω → ℝ≥0∞} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) {c : ℝ≥0∞} (hc : c ≠ ⊤) {u v p R : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hp : 0 < p)
    (hR : 0 < R) (h : u / p + (v - u) / R ≤ 1) :
    ∫⁻ ω, min (Y ω) (c * X ω) ^ v ∂P ≤
      c ^ u * ((∫⁻ ω, X ω ^ p ∂P) ^ (u / p) * (∫⁻ ω, Y ω ^ R ∂P) ^ ((v - u) / R)) := by
  have hcu : c ^ u ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hu hc
  calc ∫⁻ ω, min (Y ω) (c * X ω) ^ v ∂P ≤ ∫⁻ ω, c ^ u * (X ω ^ u * Y ω ^ (v - u)) ∂P := by
        refine lintegral_mono fun ω => (min_rpow_le_rpow_mul_rpow _ _ hu huv).trans (le_of_eq ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ hu, mul_assoc]
    _ = c ^ u * ∫⁻ ω, X ω ^ u * Y ω ^ (v - u) ∂P := lintegral_const_mul' _ _ hcu
    _ ≤ _ := by
        gcongr
        exact lintegral_rpow_mul_rpow_le hX hY hu (by linarith) hp hR h

/-- `x ≤ 1` and `1 ≤ v` give `x^v ≤ x`. -/
theorem rpow_le_self_of_le_one {x : ℝ≥0∞} (hx : x ≤ 1) {v : ℝ} (hv : 1 ≤ v) : x ^ v ≤ x := by
  simpa using ENNReal.rpow_le_rpow_of_exponent_ge hx hv

/-- Subadditivity of `x ↦ x^p` on finite sums (`0 ≤ p ≤ 1`). -/
theorem rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (x : ι → ℝ≥0∞) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, x i) ^ p ≤ ∑ i ∈ s, x i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp0]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (add_le_add le_rfl ih)

end Generic

/-! ## Real bookkeeping: budgets and power minima under radius scaling -/

section Real

/-- `min((cε)^{−a}, (cε)^{−b}) ≤ (c^{−a} + c^{−b}) min(ε^{−a}, ε^{−b})`. -/
theorem min_rpow_mul_le {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (a b : ℝ) :
    min ((c * ε) ^ (-a)) ((c * ε) ^ (-b)) ≤ (c ^ (-a) + c ^ (-b)) * min (ε ^ (-a)) (ε ^ (-b)) := by
  rw [Real.mul_rpow hc.le hε.le, Real.mul_rpow hc.le hε.le]
  have ha := Real.rpow_pos_of_pos hc (-a)
  have hb := Real.rpow_pos_of_pos hc (-b)
  have hεa := Real.rpow_pos_of_pos hε (-a)
  have hεb := Real.rpow_pos_of_pos hε (-b)
  rcases le_total (ε ^ (-a)) (ε ^ (-b)) with h | h
  · rw [min_eq_left h]
    calc min (c ^ (-a) * ε ^ (-a)) (c ^ (-b) * ε ^ (-b)) ≤ c ^ (-a) * ε ^ (-a) := min_le_left _ _
      _ ≤ (c ^ (-a) + c ^ (-b)) * ε ^ (-a) := by nlinarith
  · rw [min_eq_right h]
    calc min (c ^ (-a) * ε ^ (-a)) (c ^ (-b) * ε ^ (-b)) ≤ c ^ (-b) * ε ^ (-b) := min_le_right _ _
      _ ≤ (c ^ (-a) + c ^ (-b)) * ε ^ (-b) := by nlinarith

/-- `budget Δ κ (cε) ≤ c^{−Δ}(c^κ + c^{−κ}) budget Δ κ ε`. -/
theorem budget_mul_le {Δ κ c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    budget Δ κ (c * ε) ≤ c ^ (-Δ) * (c ^ κ + c ^ (-κ)) * budget Δ κ ε := by
  unfold budget
  have h1 := min_rpow_mul_le hc hε (-κ) κ
  simp only [neg_neg] at h1
  rw [Real.mul_rpow hc.le hε.le]
  have hcΔ := Real.rpow_pos_of_pos hc (-Δ)
  have hεΔ := Real.rpow_pos_of_pos hε (-Δ)
  calc c ^ (-Δ) * ε ^ (-Δ) * min ((c * ε) ^ κ) ((c * ε) ^ (-κ))
      ≤ c ^ (-Δ) * ε ^ (-Δ) * ((c ^ κ + c ^ (-κ)) * min (ε ^ κ) (ε ^ (-κ))) := by gcongr
    _ = _ := by ring

/-- `x^θ ≤ 1 + x` for `x ≥ 0`, `0 ≤ θ ≤ 1`. -/
theorem rpow_le_one_add {x θ : ℝ} (hx : 0 ≤ x) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : x ^ θ ≤ 1 + x := by
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_one hx h hθ0
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h hθ1
    rw [Real.rpow_one] at this
    linarith

end Real


/-! ## Real bookkeeping for the Hölder products -/

section HolderReal

/-- `(X a)^{θ₁} (X b)^{θ₂} ≤ (1 + X) a^{θ₁} b^{θ₂}` for `θ₁, θ₂ ≥ 0`, `θ₁ + θ₂ ≤ 1`. -/
theorem mul_rpow_mul_rpow_le {X a b θ₁ θ₂ : ℝ} (hX : 0 ≤ X) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : 0 ≤ θ₁) (h2 : 0 ≤ θ₂)
    (h12 : θ₁ + θ₂ ≤ 1) : (X * a) ^ θ₁ * (X * b) ^ θ₂ ≤ (1 + X) * (a ^ θ₁ * b ^ θ₂) := by
  rw [Real.mul_rpow hX ha, Real.mul_rpow hX hb]
  have e : X ^ θ₁ * X ^ θ₂ = X ^ (θ₁ + θ₂) := (Real.rpow_add_of_nonneg hX h1 h2).symm
  have hX' : X ^ (θ₁ + θ₂) ≤ 1 + X := rpow_le_one_add hX (by linarith) h12
  have hab : 0 ≤ a ^ θ₁ * b ^ θ₂ := mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
  calc X ^ θ₁ * a ^ θ₁ * (X ^ θ₂ * b ^ θ₂) = (X ^ θ₁ * X ^ θ₂) * (a ^ θ₁ * b ^ θ₂) := by ring
    _ ≤ (1 + X) * (a ^ θ₁ * b ^ θ₂) := by rw [e]; gcongr

/-- `(ε^{−e})^θ = ε^{−eθ}`. -/
theorem rpow_neg_rpow {ε : ℝ} (hε : 0 < ε) (e θ : ℝ) : (ε ^ (-e)) ^ θ = ε ^ (-(e * θ)) := by
  rw [← Real.rpow_mul hε.le]; ring_nf

/-- For `ε ≤ 1`, `e ≤ f` gives `ε^{−e} ≤ ε^{−f}`. -/
theorem rpow_neg_le_of_le_one {ε e f : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) (h : e ≤ f) : ε ^ (-e) ≤ ε ^ (-f) :=
  Real.rpow_le_rpow_of_exponent_ge hε h1 (by linarith)

/-- For `ε ≥ 1`, `f ≤ e` gives `ε^{−e} ≤ ε^{−f}`. -/
theorem rpow_neg_le_of_one_le {ε e f : ℝ} (h1 : 1 ≤ ε) (h : f ≤ e) : ε ^ (-e) ≤ ε ^ (-f) :=
  Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

/-- `(ε^a/8)^{−t} = 8^t ε^{−at}`. -/
theorem rpow_div_eight_neg {ε : ℝ} (hε : 0 < ε) (a t : ℝ) : (ε ^ a / 8) ^ (-t) = 8 ^ t * ε ^ (-(a * t)) := by
  rw [Real.div_rpow (Real.rpow_nonneg hε.le _) (by norm_num), ← Real.rpow_mul hε.le, Real.rpow_neg (by norm_num)]
  field_simp

end HolderReal

/-! ## Proposition 9.2, abstractly (MK l. 1260–1286; §9.4 "moment inputs ⇒ (9.7)") -/

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {γ ξ R₀ lam rb : ℝ}

/-- `ofReal x ^ θ * ofReal y ^ θ' = ofReal (x^θ y^θ')` for `x, y ≥ 0`, `θ, θ' ≥ 0`. -/
theorem ofReal_rpow_mul_ofReal_rpow {x y θ θ' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ') :
    ENNReal.ofReal x ^ θ * ENNReal.ofReal y ^ θ' = ENNReal.ofReal (x ^ θ * y ^ θ') := by
  rw [ENNReal.ofReal_rpow_of_nonneg hx hθ, ENNReal.ofReal_rpow_of_nonneg hy hθ',
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hx _)]

/-- `(ofReal K * x)^v ≤ ofReal (K^v 4^{v−1}) (b^v + j^v + z^v)` for `x ≤ b + j + z`, `v ≥ 1`. -/
theorem rpow_mul_sum3_le {K : ℝ} (hK : 0 ≤ K) {v : ℝ} (hv : 1 ≤ v) {a b j z : ℝ≥0∞}
    (h : a ≤ ENNReal.ofReal K * (b + j + z)) :
    a ^ v ≤ ENNReal.ofReal (K ^ v * 4 ^ (v - 1)) * (b ^ v + j ^ v + z ^ v) := by
  have hv0 : 0 ≤ v := by linarith
  calc a ^ v ≤ (ENNReal.ofReal K * (b + j + z)) ^ v := ENNReal.rpow_le_rpow h hv0
    _ = ENNReal.ofReal K ^ v * (b + j + z) ^ v := ENNReal.mul_rpow_of_nonneg _ _ hv0
    _ ≤ ENNReal.ofReal K ^ v * (4 ^ (v - 1) * (b ^ v + j ^ v + z ^ v)) := by
        gcongr; exact Prop92.add_add_rpow_le _ _ _ hv
    _ = _ := by
        rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg hK hv0, ENNReal.ofReal_mul (Real.rpow_nonneg hK _),
          ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_ofNat]

/-- **Proposition 9.2, small radii** (`ε ≤ 1`, l. 1269–1274): from (9.3) with `η = ε^s/8`, (9.6) for `min(J, ηU)`, the
cap and the boundary moments, `E A_ε^v ≤ C E ε^{−(Δ − κ₀/2)}` for `v ∈ [1, P]` (node `MK:prop9.2#small-radius`). -/
theorem prop92_small (pa : Params d γ ξ R₀ lam rb) (hΔ : 0 < γ / ξ) {K Kc : ℝ} (hK : 0 ≤ K) (hKc : 0 ≤ Kc)
    {v : ℝ} (hv1 : 1 ≤ v) (hvP : v ≤ pa.P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A J U Z : ℝ → Ω → ℝ≥0∞) (B : Ω → ℝ≥0∞) (E : ℝ), 1 ≤ E →
      AEMeasurable B P → (∀ r, AEMeasurable (J r) P) → (∀ r, AEMeasurable (U r) P) →
      (∀ r, AEMeasurable (Z r) P) →
      (∀ ε η : ℝ, 0 < ε → 0 < η → ∀ᵐ ω ∂P,
        A ε ω ≤ ENNReal.ofReal K * (B ω + min (J ε ω) (ENNReal.ofReal η * U ε ω) + Z (η * ε) ω)) →
      ∫⁻ ω, B ω ^ pa.R ∂P ≤ ENNReal.ofReal (Kc * E) →
      (∀ r : ℝ, 0 < r → ∫⁻ ω, J r ω ^ pa.R ∂P ≤
        ENNReal.ofReal (Kc * E * min (r ^ (-(pa.R * (γ / ξ)))) (r ^ (-(pa.R * lam))))) →
      (∀ r : ℝ, 0 < r → ∫⁻ ω, U r ω ^ pa.p ∂P ≤
        ENNReal.ofReal (Kc * E * min (r ^ (-(pa.p * (γ / ξ)))) (r ^ (-(pa.p * pa.r₀))))) →
      (∀ r : ℝ, 0 < r → ∫⁻ ω, Z r ω ^ v ∂P ≤
        ENNReal.ofReal (Kc * E * min (r ^ (-(v * pa.α))) (r ^ (-pa.q)))) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ F : Ω → ℝ≥0∞, AEMeasurable F P ∧ (∀ᵐ ω ∂P, A ε ω ≤ F ω) ∧
        ∫⁻ ω, F ω ^ v ∂P ≤ ENNReal.ofReal (C * E * ε ^ (-(γ / ξ - pa.κ / 2))) := by
  set Δ : ℝ := γ / ξ with hΔdef
  have hv0 : 0 ≤ v := by linarith
  have hR1 := pa.hR1
  have hR0 : 0 < pa.R := by linarith
  have hs0 := pa.hs0
  have hu0 : 0 < pa.u := lt_trans (div_pos hΔ (by linarith)) pa.hu
  have hp0 : 0 < pa.p := hu0.trans pa.hup
  have huv : pa.u ≤ v := by linarith [pa.hu1]
  have hvR : v ≤ pa.R := hvP.trans pa.hPR.le
  have hint : pa.u / pa.p + (v - pa.u) / pa.R ≤ 1 := by
    have : (v - pa.u) / pa.R ≤ (pa.P - pa.u) / pa.R := div_le_div_of_nonneg_right (by linarith) hR0.le
    linarith [pa.hPu]
  have hθ1 : 0 ≤ pa.u / pa.p := div_nonneg hu0.le hp0.le
  have hθ2 : 0 ≤ (v - pa.u) / pa.R := div_nonneg (by linarith) hR0.le
  have hκΔ : pa.κ < Δ := by
    have := pa.hκα
    have : 0 < pa.α * (1 + pa.s) := by have := pa.hα0; positivity
    linarith
  have hκ0 := pa.hκ0
  set Kf : ℝ := K ^ v * 4 ^ (v - 1) with hKf
  have hKf0 : 0 ≤ Kf := by positivity
  set C₃ : ℝ := Kc * 8 ^ (v * pa.α) with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  refine ⟨Kf * ((1 + Kc) + (1 + Kc) + C₃), by positivity, ?_⟩
  intro A J U Z B E hE hBm hJm hUm hZm h93 hB hJ hU hZ ε hε hε1
  set η : ℝ := ε ^ pa.s / 8 with hη
  have hes : 0 < ε ^ pa.s := Real.rpow_pos_of_pos hε _
  have hη0 : 0 < η := by positivity
  have hE0 : 0 ≤ E := by linarith
  set Φ : ℝ := ε ^ (-(Δ - pa.κ / 2)) with hΦ
  have hΦ1 : 1 ≤ Φ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by linarith)
  have hΦ0 : 0 ≤ Φ := by linarith
  -- the three moments
  have hT1 : ∫⁻ ω, B ω ^ v ∂P ≤ ENNReal.ofReal ((1 + Kc) * E * Φ) := by
    calc ∫⁻ ω, B ω ^ v ∂P ≤ ∫⁻ ω, (1 + B ω ^ pa.R) ∂P :=
          lintegral_mono fun ω => Prop92.rpow_le_one_add_rpow _ hv0 hvR
      _ = 1 + ∫⁻ ω, B ω ^ pa.R ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
      _ ≤ 1 + ENNReal.ofReal (Kc * E) := by gcongr
      _ = ENNReal.ofReal (1 + Kc * E) := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [mul_nonneg hKc hE0]
  have hT2 : ∫⁻ ω, min (J ε ω) (ENNReal.ofReal η * U ε ω) ^ v ∂P ≤ ENNReal.ofReal ((1 + Kc) * E * Φ) := by
    refine (lintegral_min_rpow_le_interp (hUm ε) (hJm ε) ENNReal.ofReal_ne_top hu0.le huv hp0 hR0 hint).trans ?_
    have h1 : ∫⁻ ω, U ε ω ^ pa.p ∂P ≤ ENNReal.ofReal (Kc * E * ε ^ (-(pa.p * Δ))) :=
      (hU ε hε).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)))
    have h2 : ∫⁻ ω, J ε ω ^ pa.R ∂P ≤ ENNReal.ofReal (Kc * E * ε ^ (-(pa.R * Δ))) :=
      (hJ ε hε).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)))
    calc ENNReal.ofReal η ^ pa.u * ((∫⁻ ω, U ε ω ^ pa.p ∂P) ^ (pa.u / pa.p) *
          (∫⁻ ω, J ε ω ^ pa.R ∂P) ^ ((v - pa.u) / pa.R))
        ≤ ENNReal.ofReal η ^ pa.u * (ENNReal.ofReal (Kc * E * ε ^ (-(pa.p * Δ))) ^ (pa.u / pa.p) *
            ENNReal.ofReal (Kc * E * ε ^ (-(pa.R * Δ))) ^ ((v - pa.u) / pa.R)) := by gcongr
      _ = ENNReal.ofReal (η ^ pa.u * ((Kc * E * ε ^ (-(pa.p * Δ))) ^ (pa.u / pa.p) *
            (Kc * E * ε ^ (-(pa.R * Δ))) ^ ((v - pa.u) / pa.R))) := by
          rw [ofReal_rpow_mul_ofReal_rpow (by positivity) (by positivity) hθ1 hθ2,
            ENNReal.ofReal_rpow_of_nonneg hη0.le hu0.le, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hm := mul_rpow_mul_rpow_le (X := Kc * E) (a := ε ^ (-(pa.p * Δ))) (b := ε ^ (-(pa.R * Δ)))
            (by positivity) (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hε.le _) hθ1 hθ2 hint
          rw [rpow_neg_rpow hε, rpow_neg_rpow hε] at hm
          have e1 : pa.p * Δ * (pa.u / pa.p) = pa.u * Δ := by field_simp
          have e2 : pa.R * Δ * ((v - pa.u) / pa.R) = (v - pa.u) * Δ := by field_simp
          rw [e1, e2] at hm
          have hηu : η ^ pa.u ≤ ε ^ (pa.s * pa.u) := by
            rw [hη, Real.div_rpow hes.le (by norm_num), ← Real.rpow_mul hε.le]
            have : (1 : ℝ) ≤ 8 ^ pa.u := Real.one_le_rpow (by norm_num) hu0.le
            exact div_le_self (Real.rpow_nonneg hε.le _) this
          have hεe : ε ^ (pa.s * pa.u) * (ε ^ (-(pa.u * Δ)) * ε ^ (-((v - pa.u) * Δ))) ≤ Φ := by
            rw [← Real.rpow_add hε, ← Real.rpow_add hε, hΦ]
            refine Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_
            have hPκ := pa.hPκ
            have hvΔ : v * Δ ≤ pa.P * Δ := mul_le_mul_of_nonneg_right hvP hΔ.le
            nlinarith [pa.hκsu]
          have hKE : 1 + Kc * E ≤ (1 + Kc) * E := by nlinarith [mul_nonneg hKc hE0]
          calc η ^ pa.u * ((Kc * E * ε ^ (-(pa.p * Δ))) ^ (pa.u / pa.p) *
                (Kc * E * ε ^ (-(pa.R * Δ))) ^ ((v - pa.u) / pa.R))
              ≤ ε ^ (pa.s * pa.u) * ((1 + Kc * E) * (ε ^ (-(pa.u * Δ)) * ε ^ (-((v - pa.u) * Δ)))) := by
                gcongr
            _ = (1 + Kc * E) * (ε ^ (pa.s * pa.u) * (ε ^ (-(pa.u * Δ)) * ε ^ (-((v - pa.u) * Δ)))) := by ring
            _ ≤ (1 + Kc) * E * Φ := by
                have : 0 ≤ ε ^ (pa.s * pa.u) * (ε ^ (-(pa.u * Δ)) * ε ^ (-((v - pa.u) * Δ))) := by positivity
                calc (1 + Kc * E) * (ε ^ (pa.s * pa.u) * (ε ^ (-(pa.u * Δ)) * ε ^ (-((v - pa.u) * Δ))))
                    ≤ ((1 + Kc) * E) * Φ := mul_le_mul hKE hεe this (by positivity)
                  _ = _ := by ring
  have hT3 : ∫⁻ ω, Z (η * ε) ω ^ v ∂P ≤ ENNReal.ofReal (C₃ * E * Φ) := by
    refine (hZ (η * ε) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hηε : η * ε = ε ^ (1 + pa.s) / 8 := by
      rw [hη, Real.rpow_add hε, Real.rpow_one]; ring
    calc Kc * E * min ((η * ε) ^ (-(v * pa.α))) ((η * ε) ^ (-pa.q)) ≤ Kc * E * (η * ε) ^ (-(v * pa.α)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = Kc * E * (8 ^ (v * pa.α) * ε ^ (-((1 + pa.s) * (v * pa.α)))) := by rw [hηε, rpow_div_eight_neg hε]
      _ ≤ Kc * E * (8 ^ (v * pa.α) * Φ) := by
          gcongr
          refine rpow_neg_le_of_le_one hε hε1 ?_
          have h1 : pa.α * (1 + pa.s) ≤ Δ - pa.κ := by linarith [pa.hκα]
          have hα0 := pa.hα0
          have h2 : (1 + pa.s) * (v * pa.α) ≤ pa.P * (Δ - pa.κ) := by
            calc (1 + pa.s) * (v * pa.α) = v * (pa.α * (1 + pa.s)) := by ring
              _ ≤ pa.P * (Δ - pa.κ) := mul_le_mul hvP h1 (by positivity) (by linarith [pa.hP1])
          have hPκ := pa.hPκ
          nlinarith [pa.hP1]
      _ = C₃ * E * Φ := by rw [hC₃]; ring
  -- the chain
  have hmM : AEMeasurable (fun ω => min (J ε ω) (ENNReal.ofReal η * U ε ω) ^ v) P :=
    ((hJm ε).min ((hUm ε).const_mul _)).pow_const v
  refine ⟨fun ω => ENNReal.ofReal K * (B ω + min (J ε ω) (ENNReal.ofReal η * U ε ω) + Z (η * ε) ω),
    ((hBm.add ((hJm ε).min ((hUm ε).const_mul _))).add (hZm _)).const_mul _, h93 ε η hε hη0, ?_⟩
  calc ∫⁻ ω, (ENNReal.ofReal K * (B ω + min (J ε ω) (ENNReal.ofReal η * U ε ω) + Z (η * ε) ω)) ^ v ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal Kf * (B ω ^ v +
        min (J ε ω) (ENNReal.ofReal η * U ε ω) ^ v + Z (η * ε) ω ^ v) ∂P :=
        lintegral_mono fun ω => rpow_mul_sum3_le hK hv1 le_rfl
    _ = ENNReal.ofReal Kf * (∫⁻ ω, B ω ^ v ∂P + ∫⁻ ω, min (J ε ω) (ENNReal.ofReal η * U ε ω) ^ v ∂P +
          ∫⁻ ω, Z (η * ε) ω ^ v ∂P) := by
        have h12 : AEMeasurable (fun ω => B ω ^ v + min (J ε ω) (ENNReal.ofReal η * U ε ω) ^ v) P :=
          (hBm.pow_const v).add hmM
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' h12,
          lintegral_add_left' (hBm.pow_const v)]
    _ ≤ ENNReal.ofReal Kf * (ENNReal.ofReal ((1 + Kc) * E * Φ) + ENNReal.ofReal ((1 + Kc) * E * Φ) +
          ENNReal.ofReal (C₃ * E * Φ)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul hKf0]
        congr 1
        ring

/-- `(ofReal K (j + i + b + z))^v ≤ ofReal (K^v 8^{v−1}) ((j^v + b^v + z^v) + i^v)` (`v ≥ 1`). -/
theorem rpow_mul_sum4_le {K : ℝ} (hK : 0 ≤ K) {v : ℝ} (hv : 1 ≤ v) {a j i b z : ℝ≥0∞}
    (h : a ≤ ENNReal.ofReal K * (j + i + b + z)) :
    a ^ v ≤ ENNReal.ofReal (K ^ v * 8 ^ (v - 1)) * ((j ^ v + b ^ v + z ^ v) + i ^ v) := by
  have hv0 : 0 ≤ v := by linarith
  have h4 : (1 : ℝ≥0∞) ≤ 4 ^ (v - 1) := by
    simpa using ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 4) (by linarith : (0 : ℝ) ≤ v - 1)
  have e : j + i + b + z = (j + b + z) + i := by ring
  calc a ^ v ≤ (ENNReal.ofReal K * ((j + b + z) + i)) ^ v := ENNReal.rpow_le_rpow (h.trans_eq (by rw [e])) hv0
    _ = ENNReal.ofReal K ^ v * ((j + b + z) + i) ^ v := ENNReal.mul_rpow_of_nonneg _ _ hv0
    _ ≤ ENNReal.ofReal K ^ v * (2 ^ (v - 1) * ((j + b + z) ^ v + i ^ v)) := by
        gcongr; exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hv
    _ ≤ ENNReal.ofReal K ^ v * (2 ^ (v - 1) * (4 ^ (v - 1) * (j ^ v + b ^ v + z ^ v) + 4 ^ (v - 1) * i ^ v)) := by
        gcongr
        · exact Prop92.add_add_rpow_le _ _ _ hv
        · exact le_mul_of_one_le_left zero_le h4
    _ = ENNReal.ofReal K ^ v * ((2 ^ (v - 1) * 4 ^ (v - 1)) * ((j ^ v + b ^ v + z ^ v) + i ^ v)) := by ring
    _ = _ := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ v - 1), ← mul_assoc,
          ENNReal.ofReal_rpow_of_nonneg hK hv0, ENNReal.ofReal_mul (Real.rpow_nonneg hK _)]
        congr 2
        rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 8), ENNReal.ofReal_ofNat]
        norm_num

/-- **Proposition 9.2, large radii** (`ε ≥ 1`, l. 1275–1283): from (9.5) with `η = ε^{−s}/8`, the bad-event bound, (9.6)
for `min(B, ηU)` and the boundary count (both regimes), `E A_ε^v ≤ C E ε^{−(Δ + κ₀/2)}` for `v ∈ [1, P]` (node
`MK:prop9.2#large-radius`). -/
theorem prop92_large (pa : Params d γ ξ R₀ lam rb) (hΔ : 0 < γ / ξ) {K Kc : ℝ} (hK : 0 ≤ K) (hKc : 0 ≤ Kc)
    {v : ℝ} (hv1 : 1 ≤ v) (hvP : v ≤ pa.P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A J U Z : ℝ → Ω → ℝ≥0∞) (B S : Ω → ℝ≥0∞) (E : ℝ), 1 ≤ E →
      AEMeasurable B P → AEMeasurable S P → (∀ r, AEMeasurable (J r) P) → (∀ r, AEMeasurable (U r) P) →
      (∀ r, AEMeasurable (Z r) P) →
      (∀ ε η : ℝ, 0 < ε → 0 < η → η ≤ 1 / 4 → ∀ᵐ ω ∂P,
        A ε ω ≤ ENNReal.ofReal K * (J ε ω +
          min 1 (ENNReal.ofReal ((η * ε) ^ (-pa.q)) * S ω ^ pa.q + J (η * ε) ω ^ pa.R) +
          min (B ω) (ENNReal.ofReal η * U ε ω) + Z (η * ε) ω)) →
      ∫⁻ ω, B ω ^ pa.R ∂P ≤ ENNReal.ofReal (Kc * E) →
      ∫⁻ ω, S ω ^ pa.q ∂P ≤ ENNReal.ofReal (Kc * E) →
      (∀ r : ℝ, 0 < r → ∫⁻ ω, J r ω ^ pa.R ∂P ≤
        ENNReal.ofReal (Kc * E * min (r ^ (-(pa.R * (γ / ξ)))) (r ^ (-(pa.R * lam))))) →
      (∀ r : ℝ, 0 < r → ∫⁻ ω, U r ω ^ pa.p ∂P ≤
        ENNReal.ofReal (Kc * E * min (r ^ (-(pa.p * (γ / ξ)))) (r ^ (-(pa.p * pa.r₀))))) →
      (∀ r : ℝ, 0 < r → ∫⁻ ω, Z r ω ^ v ∂P ≤
        ENNReal.ofReal (Kc * E * min (r ^ (-(v * pa.α))) (r ^ (-pa.q)))) →
      ∀ ε : ℝ, 1 ≤ ε → ∃ F : Ω → ℝ≥0∞, AEMeasurable F P ∧ (∀ᵐ ω ∂P, A ε ω ≤ F ω) ∧
        ∫⁻ ω, F ω ^ v ∂P ≤ ENNReal.ofReal (C * E * ε ^ (-(γ / ξ + pa.κ / 2))) := by
  set Δ : ℝ := γ / ξ with hΔdef
  have hv0 : 0 ≤ v := by linarith
  have hR1 := pa.hR1
  have hR0 : 0 < pa.R := by linarith
  have hs0 := pa.hs0
  have hs1 : pa.s < 1 / 2 := pa.hs
  have hu0 : 0 < pa.u := lt_trans (div_pos hΔ (by linarith)) pa.hu
  have hp0 : 0 < pa.p := hu0.trans pa.hup
  have huv : pa.u ≤ v := by linarith [pa.hu1]
  have hvR : v ≤ pa.R := hvP.trans pa.hPR.le
  have hint : pa.u / pa.p + (v - pa.u) / pa.R ≤ 1 := by
    have : (v - pa.u) / pa.R ≤ (pa.P - pa.u) / pa.R := div_le_div_of_nonneg_right (by linarith) hR0.le
    linarith [pa.hPu]
  have hθ1 : 0 ≤ pa.u / pa.p := div_nonneg hu0.le hp0.le
  have hθ2 : 0 ≤ (v - pa.u) / pa.R := div_nonneg (by linarith) hR0.le
  have hκ0 := pa.hκ0
  have hq0 := pa.hq0
  have h1s : 0 < 1 - pa.s := by linarith
  have hlam0 : 0 < lam := lt_of_mul_lt_mul_right (by rw [zero_mul]; linarith [pa.hlams]) h1s.le
  set Kf : ℝ := K ^ v * 8 ^ (v - 1) with hKf
  have hKf0 : 0 ≤ Kf := by positivity
  set C₂ : ℝ := Kc * (8 ^ pa.q + 8 ^ (pa.R * lam)) with hC₂
  set C₄ : ℝ := Kc * 8 ^ pa.q with hC₄
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hC₄0 : 0 ≤ C₄ := by positivity
  refine ⟨Kf * ((1 + Kc) + (1 + Kc) + C₄ + C₂), by positivity, ?_⟩
  intro A J U Z B S E hE hBm hSm hJm hUm hZm h95 hB hS hJ hU hZ ε hε1
  have hε : 0 < ε := by linarith
  set η : ℝ := ε ^ (-pa.s) / 8 with hη
  have hes : 0 < ε ^ (-pa.s) := Real.rpow_pos_of_pos hε _
  have hes1 : ε ^ (-pa.s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hε1 (by linarith)
  have hη0 : 0 < η := by positivity
  have hη4 : η ≤ 1 / 4 := by rw [hη]; linarith
  have hE0 : 0 ≤ E := by linarith
  set Φ : ℝ := ε ^ (-(Δ + pa.κ / 2)) with hΦ
  have hΦ0 : 0 ≤ Φ := Real.rpow_nonneg hε.le _
  have hηε : η * ε = ε ^ (1 - pa.s) / 8 := by
    rw [hη, Real.rpow_sub hε, Real.rpow_one, Real.rpow_neg hε.le]; field_simp
  have hηε0 : 0 < η * ε := by positivity
  have hKE : 1 + Kc * E ≤ (1 + Kc) * E := by nlinarith [mul_nonneg hKc hE0]
  -- `(ηε)^{−t} ≤ 8^t Φ` when `(1 − s) t ≥ Δ + κ₀/2`
  have hηεpow : ∀ t : ℝ, Δ + pa.κ / 2 ≤ (1 - pa.s) * t → (η * ε) ^ (-t) ≤ 8 ^ t * Φ := by
    intro t ht
    rw [hηε, rpow_div_eight_neg hε]
    gcongr
    exact rpow_neg_le_of_one_le hε1 ht
  -- the four moments
  have hT1 : ∫⁻ ω, J ε ω ^ v ∂P ≤ ENNReal.ofReal ((1 + Kc) * E * Φ) := by
    refine (lintegral_rpow_le_rpow_div (hJm ε) hv0 hvR hR0).trans ?_
    have h1 : ∫⁻ ω, J ε ω ^ pa.R ∂P ≤ ENNReal.ofReal (Kc * E * ε ^ (-(pa.R * lam))) :=
      (hJ ε hε).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)))
    refine (ENNReal.rpow_le_rpow h1 (div_nonneg hv0 hR0.le)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (div_nonneg hv0 hR0.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hε.le _), rpow_neg_rpow hε]
    have hX : (Kc * E) ^ (v / pa.R) ≤ 1 + Kc * E :=
      rpow_le_one_add (by positivity) (div_nonneg hv0 hR0.le) ((div_le_one hR0).2 hvR)
    have he : ε ^ (-(pa.R * lam * (v / pa.R))) ≤ Φ := by
      refine rpow_neg_le_of_one_le hε1 ?_
      have e : pa.R * lam * (v / pa.R) = v * lam := by field_simp
      rw [e]
      have h2 : lam * (1 - pa.s) ≤ lam := mul_le_of_le_one_right hlam0.le (by linarith)
      have h3 : lam ≤ v * lam := le_mul_of_one_le_left hlam0.le hv1
      linarith [pa.hκlam]
    calc (Kc * E) ^ (v / pa.R) * ε ^ (-(pa.R * lam * (v / pa.R))) ≤ (1 + Kc * E) * Φ :=
          mul_le_mul hX he (Real.rpow_nonneg hε.le _) (by positivity)
      _ ≤ (1 + Kc) * E * Φ := mul_le_mul_of_nonneg_right hKE hΦ0
  set I : Ω → ℝ≥0∞ := fun ω => min 1 (ENNReal.ofReal ((η * ε) ^ (-pa.q)) * S ω ^ pa.q + J (η * ε) ω ^ pa.R)
    with hIdef
  have hIm : AEMeasurable I P :=
    aemeasurable_const.min (((hSm.pow_const _).const_mul _).add ((hJm _).pow_const _))
  have hT2 : ∫⁻ ω, I ω ^ v ∂P ≤ ENNReal.ofReal (C₂ * E * Φ) := by
    have hSq : AEMeasurable (fun ω => ENNReal.ofReal ((η * ε) ^ (-pa.q)) * S ω ^ pa.q) P :=
      (hSm.pow_const _).const_mul _
    calc ∫⁻ ω, I ω ^ v ∂P ≤ ∫⁻ ω, (ENNReal.ofReal ((η * ε) ^ (-pa.q)) * S ω ^ pa.q +
          J (η * ε) ω ^ pa.R) ∂P :=
          lintegral_mono fun ω => (rpow_le_self_of_le_one (min_le_left _ _) hv1).trans (min_le_right _ _)
      _ = ENNReal.ofReal ((η * ε) ^ (-pa.q)) * ∫⁻ ω, S ω ^ pa.q ∂P + ∫⁻ ω, J (η * ε) ω ^ pa.R ∂P := by
          rw [lintegral_add_left' hSq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal ((η * ε) ^ (-pa.q)) * ENNReal.ofReal (Kc * E) +
            ENNReal.ofReal (Kc * E * (η * ε) ^ (-(pa.R * lam))) := by
          refine add_le_add (mul_le_mul_right hS _) ?_
          exact (hJ _ hηε0).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)))
      _ = ENNReal.ofReal (Kc * E * ((η * ε) ^ (-pa.q) + (η * ε) ^ (-(pa.R * lam)))) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hηε0.le _), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          congr 1; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := hηεpow pa.q (by linarith [pa.hκq])
          have h2 := hηεpow (pa.R * lam) (by
            have : (1 - pa.s) * lam ≤ (1 - pa.s) * (pa.R * lam) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hlam0.le hR1.le) h1s.le
            linarith [pa.hκlam])
          calc Kc * E * ((η * ε) ^ (-pa.q) + (η * ε) ^ (-(pa.R * lam)))
              ≤ Kc * E * (8 ^ pa.q * Φ + 8 ^ (pa.R * lam) * Φ) := by gcongr
            _ = C₂ * E * Φ := by rw [hC₂]; ring
  have hT3 : ∫⁻ ω, min (B ω) (ENNReal.ofReal η * U ε ω) ^ v ∂P ≤ ENNReal.ofReal ((1 + Kc) * E * Φ) := by
    refine (lintegral_min_rpow_le_interp (hUm ε) hBm ENNReal.ofReal_ne_top hu0.le huv hp0 hR0 hint).trans ?_
    have h1 : ∫⁻ ω, U ε ω ^ pa.p ∂P ≤ ENNReal.ofReal (Kc * E * ε ^ (-(pa.p * pa.r₀))) :=
      (hU ε hε).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)))
    have h2 : ∫⁻ ω, B ω ^ pa.R ∂P ≤ ENNReal.ofReal (Kc * E * 1) := by rw [mul_one]; exact hB
    calc ENNReal.ofReal η ^ pa.u * ((∫⁻ ω, U ε ω ^ pa.p ∂P) ^ (pa.u / pa.p) *
          (∫⁻ ω, B ω ^ pa.R ∂P) ^ ((v - pa.u) / pa.R))
        ≤ ENNReal.ofReal η ^ pa.u * (ENNReal.ofReal (Kc * E * ε ^ (-(pa.p * pa.r₀))) ^ (pa.u / pa.p) *
            ENNReal.ofReal (Kc * E * 1) ^ ((v - pa.u) / pa.R)) := by gcongr
      _ = ENNReal.ofReal (η ^ pa.u * ((Kc * E * ε ^ (-(pa.p * pa.r₀))) ^ (pa.u / pa.p) *
            (Kc * E * 1) ^ ((v - pa.u) / pa.R))) := by
          rw [ofReal_rpow_mul_ofReal_rpow (by positivity) (by positivity) hθ1 hθ2,
            ENNReal.ofReal_rpow_of_nonneg hη0.le hu0.le, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_one (Kc * E)]
          have hm := mul_rpow_mul_rpow_le (X := Kc * E) (a := ε ^ (-(pa.p * pa.r₀))) (b := 1)
            (by positivity) (Real.rpow_nonneg hε.le _) zero_le_one hθ1 hθ2 hint
          rw [rpow_neg_rpow hε, Real.one_rpow, mul_one, mul_one] at hm
          have e1 : pa.p * pa.r₀ * (pa.u / pa.p) = pa.u * pa.r₀ := by field_simp
          rw [e1] at hm
          have hηu : η ^ pa.u ≤ ε ^ (-(pa.s * pa.u)) := by
            rw [hη, Real.div_rpow hes.le (by norm_num), ← Real.rpow_mul hε.le]
            have : (1 : ℝ) ≤ 8 ^ pa.u := Real.one_le_rpow (by norm_num) hu0.le
            have e : -pa.s * pa.u = -(pa.s * pa.u) := by ring
            rw [e]
            exact div_le_self (Real.rpow_nonneg hε.le _) this
          have hεe : ε ^ (-(pa.s * pa.u)) * ε ^ (-(pa.u * pa.r₀)) ≤ Φ := by
            rw [← Real.rpow_add hε, hΦ]
            refine Real.rpow_le_rpow_of_exponent_le hε1 ?_
            linarith [pa.hκr]
          calc η ^ pa.u * ((Kc * E * ε ^ (-(pa.p * pa.r₀))) ^ (pa.u / pa.p) * (Kc * E) ^ ((v - pa.u) / pa.R))
              ≤ ε ^ (-(pa.s * pa.u)) * ((1 + Kc * E) * ε ^ (-(pa.u * pa.r₀))) :=
                mul_le_mul hηu hm (by positivity) (Real.rpow_nonneg hε.le _)
            _ = (1 + Kc * E) * (ε ^ (-(pa.s * pa.u)) * ε ^ (-(pa.u * pa.r₀))) := by ring
            _ ≤ (1 + Kc) * E * Φ := mul_le_mul hKE hεe (by positivity) (by positivity)
  have hT4 : ∫⁻ ω, Z (η * ε) ω ^ v ∂P ≤ ENNReal.ofReal (C₄ * E * Φ) := by
    refine (hZ (η * ε) hηε0).trans (ENNReal.ofReal_le_ofReal ?_)
    calc Kc * E * min ((η * ε) ^ (-(v * pa.α))) ((η * ε) ^ (-pa.q)) ≤ Kc * E * (η * ε) ^ (-pa.q) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ Kc * E * (8 ^ pa.q * Φ) := by
          gcongr
          exact hηεpow pa.q (by linarith [pa.hκq])
      _ = C₄ * E * Φ := by rw [hC₄]; ring
  -- the chain
  have hmM : AEMeasurable (fun ω => min (B ω) (ENNReal.ofReal η * U ε ω) ^ v) P :=
    (hBm.min ((hUm ε).const_mul _)).pow_const v
  have hm3 : AEMeasurable (fun ω => J ε ω ^ v + min (B ω) (ENNReal.ofReal η * U ε ω) ^ v +
      Z (η * ε) ω ^ v) P := (((hJm ε).pow_const v).add hmM).add ((hZm _).pow_const v)
  have hm2 : AEMeasurable (fun ω => J ε ω ^ v + min (B ω) (ENNReal.ofReal η * U ε ω) ^ v) P :=
    ((hJm ε).pow_const v).add hmM
  refine ⟨fun ω => ENNReal.ofReal K * (J ε ω + I ω + min (B ω) (ENNReal.ofReal η * U ε ω) + Z (η * ε) ω),
    ((((hJm ε).add hIm).add (hBm.min ((hUm ε).const_mul _))).add (hZm _)).const_mul _, h95 ε η hε hη0 hη4, ?_⟩
  calc ∫⁻ ω, (ENNReal.ofReal K * (J ε ω + I ω + min (B ω) (ENNReal.ofReal η * U ε ω) + Z (η * ε) ω)) ^ v ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal Kf * ((J ε ω ^ v +
        min (B ω) (ENNReal.ofReal η * U ε ω) ^ v + Z (η * ε) ω ^ v) + I ω ^ v) ∂P :=
        lintegral_mono fun ω => rpow_mul_sum4_le hK hv1 le_rfl
    _ = ENNReal.ofReal Kf * ((∫⁻ ω, J ε ω ^ v ∂P + ∫⁻ ω, min (B ω) (ENNReal.ofReal η * U ε ω) ^ v ∂P +
          ∫⁻ ω, Z (η * ε) ω ^ v ∂P) + ∫⁻ ω, I ω ^ v ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hm3, lintegral_add_left' hm2,
          lintegral_add_left' ((hJm ε).pow_const v)]
    _ ≤ ENNReal.ofReal Kf * ((ENNReal.ofReal ((1 + Kc) * E * Φ) + ENNReal.ofReal ((1 + Kc) * E * Φ) +
          ENNReal.ofReal (C₄ * E * Φ)) + ENNReal.ofReal (C₂ * E * Φ)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hKf0]
        congr 1
        ring

/-- **Proposition 9.2 (abstract form)** (MK l. 1260–1286, node `MK:prop9.2`): the moment inputs of §9.3 with one envelope
`E ≥ 1` give, for every `ε > 0`, an a.e.-measurable dominator `F ≥ A_ε` with
`E F^v ≤ C E ε^{−Δ} min(ε^{κ₀/2}, ε^{−κ₀/2})` (`v ∈ [1, P]`). -/
theorem prop92_abstract (pa : Params d γ ξ R₀ lam rb) (hΔ : 0 < γ / ξ) {K Kc : ℝ} (hK : 0 ≤ K) (hKc : 0 ≤ Kc)
    {v : ℝ} (hv1 : 1 ≤ v) (hvP : v ≤ pa.P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A J U Z : ℝ → Ω → ℝ≥0∞) (B S : Ω → ℝ≥0∞) (E : ℝ), 1 ≤ E →
      AEMeasurable B P → AEMeasurable S P → (∀ r, AEMeasurable (J r) P) → (∀ r, AEMeasurable (U r) P) →
      (∀ r, AEMeasurable (Z r) P) →
      (∀ ε η : ℝ, 0 < ε → 0 < η → ∀ᵐ ω ∂P,
        A ε ω ≤ ENNReal.ofReal K * (B ω + min (J ε ω) (ENNReal.ofReal η * U ε ω) + Z (η * ε) ω)) →
      (∀ ε η : ℝ, 0 < ε → 0 < η → η ≤ 1 / 4 → ∀ᵐ ω ∂P,
        A ε ω ≤ ENNReal.ofReal K * (J ε ω +
          min 1 (ENNReal.ofReal ((η * ε) ^ (-pa.q)) * S ω ^ pa.q + J (η * ε) ω ^ pa.R) +
          min (B ω) (ENNReal.ofReal η * U ε ω) + Z (η * ε) ω)) →
      ∫⁻ ω, B ω ^ pa.R ∂P ≤ ENNReal.ofReal (Kc * E) →
      ∫⁻ ω, S ω ^ pa.q ∂P ≤ ENNReal.ofReal (Kc * E) →
      (∀ r : ℝ, 0 < r → ∫⁻ ω, J r ω ^ pa.R ∂P ≤
        ENNReal.ofReal (Kc * E * min (r ^ (-(pa.R * (γ / ξ)))) (r ^ (-(pa.R * lam))))) →
      (∀ r : ℝ, 0 < r → ∫⁻ ω, U r ω ^ pa.p ∂P ≤
        ENNReal.ofReal (Kc * E * min (r ^ (-(pa.p * (γ / ξ)))) (r ^ (-(pa.p * pa.r₀))))) →
      (∀ r : ℝ, 0 < r → ∫⁻ ω, Z r ω ^ v ∂P ≤
        ENNReal.ofReal (Kc * E * min (r ^ (-(v * pa.α))) (r ^ (-pa.q)))) →
      ∀ ε : ℝ, 0 < ε → ∃ F : Ω → ℝ≥0∞, AEMeasurable F P ∧ (∀ᵐ ω ∂P, A ε ω ≤ F ω) ∧
        ∫⁻ ω, F ω ^ v ∂P ≤ ENNReal.ofReal (C * E * budget (γ / ξ) (pa.κ / 2) ε) := by
  obtain ⟨C₁, hC₁, h₁⟩ := prop92_small (P := P) pa hΔ hK hKc hv1 hvP
  obtain ⟨C₂, hC₂, h₂⟩ := prop92_large (P := P) pa hΔ hK hKc hv1 hvP
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro A J U Z B S E hE hBm hSm hJm hUm hZm h93 h95 hB hS hJ hU hZ ε hε
  have hκ : 0 ≤ pa.κ / 2 := by have := pa.hκ0; positivity
  have hE0 : 0 ≤ E := by linarith
  rcases le_total ε 1 with hε1 | hε1
  · obtain ⟨F, hFm, hAF, hF⟩ := h₁ A J U Z B E hE hBm hJm hUm hZm h93 hB hJ hU hZ ε hε hε1
    refine ⟨F, hFm, hAF, hF.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [budget_of_le_one hε hε1 hκ]
    have : 0 ≤ E * ε ^ (-(γ / ξ - pa.κ / 2)) := by positivity
    nlinarith
  · obtain ⟨F, hFm, hAF, hF⟩ := h₂ A J U Z B S E hE hBm hSm hJm hUm hZm h95 hB hS hJ hU hZ ε hε1
    refine ⟨F, hFm, hAF, hF.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [budget_of_one_le hε1 hκ]
    have : 0 ≤ E * ε ^ (-(γ / ξ + pa.κ / 2)) := by positivity
    nlinarith

end Abstract

/-! ## Bookkeeping for the field-level moments -/

section Helpers

/-- Envelope bookkeeping: `k (C₁ e^{C₁ L} M) ≤ (kC + C) e^{(kC + C) L} M` for `0 ≤ C₁ ≤ C`, `k, L, M ≥ 0`. -/
theorem mul_env_le {L C₁ C k M : ℝ} (hL : 0 ≤ L) (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C) (hk : 0 ≤ k) (hM : 0 ≤ M) :
    k * (C₁ * Real.exp (C₁ * L) * M) ≤ (k * C + C) * Real.exp ((k * C + C) * L) * M := by
  have hC0 : 0 ≤ C := hC₁.trans hC
  have h0 : C ≤ k * C + C := le_add_of_nonneg_left (mul_nonneg hk hC0)
  have h1 : k * C₁ ≤ k * C + C := (mul_le_mul_of_nonneg_left hC hk).trans (le_add_of_nonneg_right hC0)
  have h2 : Real.exp (C₁ * L) ≤ Real.exp ((k * C + C) * L) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hC.trans h0) hL)
  calc k * (C₁ * Real.exp (C₁ * L) * M) = (k * C₁) * Real.exp (C₁ * L) * M := by ring
    _ ≤ (k * C + C) * Real.exp ((k * C + C) * L) * M := by gcongr

/-- `C₁ e^{C₁ L} M ≤ C e^{C L} M` for `0 ≤ C₁ ≤ C`, `L, M ≥ 0`. -/
theorem env_le {L C₁ C M : ℝ} (hL : 0 ≤ L) (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C) (hM : 0 ≤ M) :
    C₁ * Real.exp (C₁ * L) * M ≤ C * Real.exp (C * L) * M := by
  have hC0 : 0 ≤ C := hC₁.trans hC
  have h2 : Real.exp (C₁ * L) ≤ Real.exp (C * L) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hC hL)
  gcongr

theorem env_le' {L C₁ C : ℝ} (hL : 0 ≤ L) (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C) :
    C₁ * Real.exp (C₁ * L) ≤ C * Real.exp (C * L) := by
  simpa using env_le hL hC₁ hC zero_le_one

/-- `x = 0 ∨ 1 ≤ x` for `x = N − 1`, `N : ℕ∞`. -/
theorem natCast_sub_one_zero_or_one_le (N : ℕ∞) : ((N : ℝ≥0∞) - 1 = 0) ∨ 1 ≤ (N : ℝ≥0∞) - 1 := by
  induction N using ENat.recTopCoe with
  | top => right; simp
  | coe n =>
      rw [ENat.toENNReal_coe, show (1 : ℝ≥0∞) = ((1 : ℕ) : ℝ≥0∞) from Nat.cast_one.symm,
        ← ENNReal.natCast_sub]
      rcases Nat.eq_zero_or_pos (n - 1) with h | h
      · left; rw [h, Nat.cast_zero]
      · right; exact_mod_cast h

theorem zero_or_one_le_add {a b : ℝ≥0∞} (ha : a = 0 ∨ 1 ≤ a) (hb : b = 0 ∨ 1 ≤ b) :
    a + b = 0 ∨ 1 ≤ a + b := by
  rcases ha with ha | ha
  · rw [ha, zero_add]; exact hb
  · right; exact ha.trans le_self_add

theorem rpow_le_rpow_of_zero_or_one_le {x : ℝ≥0∞} (hx : x = 0 ∨ 1 ≤ x) {v w : ℝ} (hv : 0 < v) (hvw : v ≤ w) :
    x ^ v ≤ x ^ w := by
  rcases hx with hx | hx
  · rw [hx, ENNReal.zero_rpow_of_pos hv]; exact bot_le
  · exact ENNReal.rpow_le_rpow_of_exponent_le hx hvw

/-- `Z_r` is a sum of counts minus one, hence `0` or `≥ 1`. -/
theorem tollZ_zero_or_one_le (D : ContMetric d) (m : ℕ) (a : Fin d → ℝ) (s r : ℝ) :
    Toll.tollZ D m a s r = 0 ∨ 1 ≤ Toll.tollZ D m a s r := by
  unfold Toll.tollZ Toll.coverExcess
  refine zero_or_one_le_add (natCast_sub_one_zero_or_one_le _) ?_
  exact Finset.sum_induction _ (fun x => x = 0 ∨ 1 ≤ x) (fun _ _ ha hb => zero_or_one_le_add ha hb) (Or.inl rfl)
    fun _ _ => natCast_sub_one_zero_or_one_le _

/-- Moments of finite sums: `E(Σ_{i∈T} f_i)^R ≤ |T|^R b` if `E f_i^R ≤ b` (`R ≥ 1`). -/
theorem lintegral_sum_rpow_le_of {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} (T : Finset ι)
    (f : ι → Ω → ℝ≥0∞) (hf : ∀ i ∈ T, AEMeasurable (f i) P) {R : ℝ} (hR : 1 ≤ R) {b : ℝ}
    (h : ∀ i ∈ T, ∫⁻ ω, f i ω ^ R ∂P ≤ ENNReal.ofReal b) :
    ∫⁻ ω, (∑ i ∈ T, f i ω) ^ R ∂P ≤ ENNReal.ofReal ((T.card : ℝ) ^ R * b) := by
  calc ∫⁻ ω, (∑ i ∈ T, f i ω) ^ R ∂P ≤ ∫⁻ ω, (T.card : ℝ≥0∞) ^ (R - 1) * ∑ i ∈ T, f i ω ^ R ∂P :=
        lintegral_mono fun ω => ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hR
    _ = (T.card : ℝ≥0∞) ^ (R - 1) * ∑ i ∈ T, ∫⁻ ω, f i ω ^ R ∂P := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)),
          lintegral_finsetSum' _ fun i hi => (hf i hi).pow_const R]
    _ ≤ (T.card : ℝ≥0∞) ^ (R - 1) * ∑ i ∈ T, ENNReal.ofReal b := by
        gcongr with i hi
        exact h i hi
    _ = ENNReal.ofReal ((T.card : ℝ) ^ R * b) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, Prop92.natCast_rpow_sub_one_mul _ hR,
          ← ENNReal.ofReal_mul (by positivity)]

end Helpers

/-! ## The frozen moments of §9.3 for `D_{X+g}` (§9.4) -/

section Field

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- TT-2's fractional moment bound (`lintegral_cubeExcess_rpow_le_frac`) on the white-noise space `(P, W)`, at fixed
exponents `(p, r)`. -/
def FracAt (P : Measure Ω) (W : WN d → Ω → ℝ) (D : DistRd d → ContMetric d) (γ ξ p r : ℝ) : Prop :=
  ∀ (a : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ → ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L →
    (∀ x ∈ tripleCube a ℓ, |g x| ≤ L) → ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε a ℓ ^ p ∂P ≤
        ENNReal.ofReal (C * Real.exp (C * L) * min (ε ^ (-(p * (γ / ξ)))) (ε ^ (-(p * r))))

/-- L81's neighbouring-minimum bound (`lemma81_crit`) on the white-noise space `(P, W)`, at a fixed exponent `R`. -/
def MinAt (P : Measure Ω) (W : WN d → Ω → ℝ) (D : DistRd d → ContMetric d) (γ ξ R lam : ℝ) : Prop :=
  ∀ (a a' : Fin d → ℝ) (s : ℝ), 0 < s → Disjoint (interior (cube a s)) (interior (cube a' s)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube a s ∪ tripleCube a' s, |g x| ≤ L) →
      ∀ ε : ℝ, 0 < ε → ∫⁻ ω, min (Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε a s)
        (Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε a' s) ^ R ∂P ≤
          ENNReal.ofReal (C * Real.exp (C * L) * min (ε ^ (-(R * (γ / ξ)))) (ε ^ (-(R * lam))))

/-- **Cap moment** (nodes `MK:s9.3-frozen-moments` (`E B^R < ∞`) and `MK:s9.4-weyl-uniform#perturbed-cap`;
Lemma 9.1 (b) at `Q = γ`, Weyl bounds `∓ξL`): `E B^R ≤ C e^{CL}`. -/
theorem lintegral_tollB_rpow_le_crit (hd : 2 ≤ d) (hγ : 0 < γ) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ γ D)
    (hW : IsWhiteNoise P W) {R₀ lam rb : ℝ} (pa : Params d γ ξ R₀ lam rb) {m : ℕ} (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) →
      ∫⁻ ω, Toll.tollB (D (addFun (fieldX P W ω) g)) m 0 1 ^ pa.R ∂P ≤ ENNReal.ofReal (C * Real.exp (C * L)) := by
  obtain ⟨C₀, hC₀, hcap⟩ := Toll.lintegral_tollB_rpow_le hd hξ hγ.le hD hW pa.hq0 pa.hq pa.hPm1.le pa.hα0
    pa.hPmα pa.hαq pa.hPmχ (by linarith [pa.hR1] : 0 < pa.R) pa.hRPm (0 : Fin d → ℝ) one_pos le_rfl hm
  have hRα : 0 ≤ 2 * pa.R * pa.α * ξ := by have := pa.hR1; have := pa.hα0; positivity
  refine ⟨C₀ + 2 * pa.R * pa.α * ξ, by positivity, fun g L hL hg => ?_⟩
  have hlo : ∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, -(ξ * L) ≤ ξ * g x := fun x hx => by
    have := (abs_le.1 (hg x hx)).1; nlinarith
  have hhi : ∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, ξ * g x ≤ ξ * L := fun x hx => by
    have := (abs_le.1 (hg x hx)).2; nlinarith
  refine (hcap g _ _ hlo hhi).trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp : Real.exp (pa.R * pa.α * (ξ * L - -(ξ * L))) ≤ Real.exp ((C₀ + 2 * pa.R * pa.α * ξ) * L) := by
    refine Real.exp_le_exp.2 ?_
    have : pa.R * pa.α * (ξ * L - -(ξ * L)) = (2 * pa.R * pa.α * ξ) * L := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) hL
  exact mul_le_mul (le_add_of_nonneg_right hRα) hexp (Real.exp_pos _).le (by positivity)

/-- **The neighbouring-minimum moment** (node `MK:s9.3-frozen-moments#J-moment`): from L81 at exponent `R`,
`E J_r^R ≤ C e^{CL} min(r^{−RΔ}, r^{−Rλ})`. -/
theorem lintegral_tollJ_rpow_le (hD : IsStrongExpMetric d ξ γ D) (hW : IsWhiteNoise P W) {R lam : ℝ} (hR : 1 ≤ R)
    {m : ℕ} (hm : 0 < m) (hMin : MinAt P W D γ ξ R lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) →
      ∀ r : ℝ, 0 < r → ∫⁻ ω, Toll.tollJ (D (addFun (fieldX P W ω) g)) m 0 1 r ^ R ∂P ≤
        ENNReal.ofReal (C * Real.exp (C * L) * min (r ^ (-(R * (γ / ξ)))) (r ^ (-(R * lam)))) := by
  classical
  set T := (Scale.gen d m 1).offDiag with hT
  have hex : ∀ pr : (Fin d → ℕ) × (Fin d → ℕ), ∃ C : ℝ, 0 ≤ C ∧ (pr ∈ T → ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L →
      (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) → ∀ ε : ℝ, 0 < ε →
        ∫⁻ ω, min (Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε (Scale.subCorner 0 1 m 1 pr.1)
            (1 / (m : ℝ) ^ 1))
          (Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε (Scale.subCorner 0 1 m 1 pr.2) (1 / (m : ℝ) ^ 1)) ^ R
            ∂P ≤ ENNReal.ofReal (C * Real.exp (C * L) * min (ε ^ (-(R * (γ / ξ)))) (ε ^ (-(R * lam))))) := by
    intro pr
    by_cases hpr : pr ∈ T
    · obtain ⟨hk1, hk2, hne⟩ := Finset.mem_offDiag.1 hpr
      obtain ⟨C, hC0, hC⟩ := hMin _ _ _ (Toll.child_side_pos one_pos hm) (Toll.disjoint_interior_child one_pos hm hne)
      refine ⟨C, hC0, fun _ g L hL hg ε hε => hC g L hL (fun x hx => hg x ?_) ε hε⟩
      rcases hx with hx | hx
      · exact Toll.childTriple_subset one_pos hm hk1 hx
      · exact Toll.childTriple_subset one_pos hm hk2 hx
    · exact ⟨0, le_rfl, fun h => absurd h hpr⟩
  choose Cf hCf0 hCf using hex
  set C₁ : ℝ := ∑ pr ∈ T, Cf pr with hC₁
  have hC₁0 : 0 ≤ C₁ := Finset.sum_nonneg fun pr _ => hCf0 pr
  have hCfle : ∀ pr ∈ T, Cf pr ≤ C₁ := fun pr hpr => Finset.single_le_sum (fun i _ => hCf0 i) hpr
  set c4 : ℝ := (1 / 4 : ℝ) ^ (-(R * (γ / ξ))) + (1 / 4 : ℝ) ^ (-(R * lam)) with hc4
  have hc40 : 0 ≤ c4 := by positivity
  set k : ℝ := (T.card : ℝ) ^ R * c4 with hk
  have hk0 : 0 ≤ k := by positivity
  refine ⟨k * C₁ + C₁, by positivity, fun g L hL hg r hr => ?_⟩
  set mr := min (r ^ (-(R * (γ / ξ)))) (r ^ (-(R * lam))) with hmr
  have hmr0 : 0 ≤ mr := le_min (by positivity) (by positivity)
  have hm4 : min ((r / 4) ^ (-(R * (γ / ξ)))) ((r / 4) ^ (-(R * lam))) ≤ c4 * mr := by
    have := min_rpow_mul_le (c := 1 / 4) (by norm_num) hr (R * (γ / ξ)) (R * lam)
    rwa [show 1 / 4 * r = r / 4 by ring] at this
  set b : ℝ := C₁ * Real.exp (C₁ * L) * (c4 * mr) with hb
  have hb0 : 0 ≤ b := by positivity
  have hsum := lintegral_sum_rpow_le_of (P := P) T (fun pr ω => min (Scale.cubeExcess (D (addFun (fieldX P W ω) g))
      (r / 4) (Scale.subCorner 0 1 m 1 pr.1) (1 / (m : ℝ) ^ 1)) (Scale.cubeExcess (D (addFun (fieldX P W ω) g))
      (r / 4) (Scale.subCorner 0 1 m 1 pr.2) (1 / (m : ℝ) ^ 1)))
    (fun pr _ => (Toll.aemeasurable_cubeExcess_addFun' hD hW g _ _ (Toll.child_side_pos one_pos hm)).min
      (Toll.aemeasurable_cubeExcess_addFun' hD hW g _ _ (Toll.child_side_pos one_pos hm))) hR
    (fun pr hpr => (hCf pr hpr g L hL hg (r / 4) (by positivity)).trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left hm4 (by have := hCf0 pr; positivity)).trans
        (env_le hL (hCf0 pr) (hCfle pr hpr) (by positivity)))))
  refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
  calc (T.card : ℝ) ^ R * b = k * (C₁ * Real.exp (C₁ * L) * mr) := by rw [hb, hk]; ring
    _ ≤ _ := mul_env_le hL hC₁0 le_rfl hk0 hmr0

/-- **The marginal moment** (node `MK:s9.3-frozen-moments#U-marginal`): from TT-2 at `(p, r₀)`, `p ≤ 1`,
`E U_r^p ≤ C e^{CL} min(r^{−pΔ}, r^{−p r₀})`. -/
theorem lintegral_tollU_rpow_le (hD : IsStrongExpMetric d ξ γ D) (hW : IsWhiteNoise P W) {p r₀ : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) {m : ℕ} (hm : 0 < m) (hFrac : FracAt P W D γ ξ p r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) →
      ∀ r : ℝ, 0 < r → ∫⁻ ω, Toll.tollU (D (addFun (fieldX P W ω) g)) m 0 1 r ^ p ∂P ≤
        ENNReal.ofReal (C * Real.exp (C * L) * min (r ^ (-(p * (γ / ξ)))) (r ^ (-(p * r₀)))) := by
  classical
  set T := Scale.gen d m 1 with hT
  obtain ⟨C₀, hC₀0, hC₀⟩ := hFrac 0 1 one_pos
  have hex : ∀ k : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ (k ∈ T → ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L →
      (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) → ∀ ε : ℝ, 0 < ε →
        ∫⁻ ω, Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε (Scale.subCorner 0 1 m 1 k) (1 / (m : ℝ) ^ 1) ^ p ∂P ≤
          ENNReal.ofReal (C * Real.exp (C * L) * min (ε ^ (-(p * (γ / ξ)))) (ε ^ (-(p * r₀))))) := by
    intro k
    by_cases hk : k ∈ T
    · obtain ⟨C, hC0, hC⟩ := hFrac (Scale.subCorner 0 1 m 1 k) (1 / (m : ℝ) ^ 1) (Toll.child_side_pos one_pos hm)
      exact ⟨C, hC0, fun _ g L hL hg ε hε =>
        hC g L hL (fun x hx => hg x (Toll.childTriple_subset one_pos hm hk hx)) ε hε⟩
    · exact ⟨0, le_rfl, fun h => absurd h hk⟩
  choose Cf hCf0 hCf using hex
  have hsum0 : 0 ≤ ∑ k ∈ T, Cf k := Finset.sum_nonneg fun k _ => hCf0 k
  set C₁ : ℝ := C₀ + ∑ k ∈ T, Cf k with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₀le : C₀ ≤ C₁ := le_add_of_nonneg_right hsum0
  have hCfle : ∀ k ∈ T, Cf k ≤ C₁ := fun k hk =>
    (Finset.single_le_sum (fun i _ => hCf0 i) hk).trans (le_add_of_nonneg_left hC₀0)
  set c4 : ℝ := (1 / 4 : ℝ) ^ (-(p * (γ / ξ))) + (1 / 4 : ℝ) ^ (-(p * r₀)) with hc4
  set k : ℝ := ((T.card : ℝ) + 1) * c4 with hk
  have hk0 : 0 ≤ k := by positivity
  refine ⟨k * C₁ + C₁, by positivity, fun g L hL hg r hr => ?_⟩
  set mr := min (r ^ (-(p * (γ / ξ)))) (r ^ (-(p * r₀))) with hmr
  have hmr0 : 0 ≤ mr := le_min (by positivity) (by positivity)
  have hm4 : min ((r / 4) ^ (-(p * (γ / ξ)))) ((r / 4) ^ (-(p * r₀))) ≤ c4 * mr := by
    have := min_rpow_mul_le (c := 1 / 4) (by norm_num) hr (p * (γ / ξ)) (p * r₀)
    rwa [show 1 / 4 * r = r / 4 by ring] at this
  set b : ℝ := C₁ * Real.exp (C₁ * L) * (c4 * mr) with hb
  have hb0 : 0 ≤ b := by positivity
  have hterm : ∀ C : ℝ, 0 ≤ C → C ≤ C₁ →
      C * Real.exp (C * L) * min ((r / 4) ^ (-(p * (γ / ξ)))) ((r / 4) ^ (-(p * r₀))) ≤ b := fun C hC0 hC =>
    (mul_le_mul_of_nonneg_left hm4 (by positivity)).trans (env_le hL hC0 hC (by positivity))
  have hm0 := (Toll.aemeasurable_cubeExcess_addFun' hD hW g (r / 4) (0 : Fin d → ℝ) one_pos (P := P)).pow_const p
  have hmk : ∀ k ∈ T, AEMeasurable (fun ω => Scale.cubeExcess (D (addFun (fieldX P W ω) g)) (r / 4)
      (Scale.subCorner 0 1 m 1 k) (1 / (m : ℝ) ^ 1) ^ p) P :=
    fun k _ => (Toll.aemeasurable_cubeExcess_addFun' hD hW g _ _ (Toll.child_side_pos one_pos hm)).pow_const p
  calc ∫⁻ ω, Toll.tollU (D (addFun (fieldX P W ω) g)) m 0 1 r ^ p ∂P
      ≤ ∫⁻ ω, (Scale.cubeExcess (D (addFun (fieldX P W ω) g)) (r / 4) 0 1 ^ p + ∑ k ∈ T,
          Scale.cubeExcess (D (addFun (fieldX P W ω) g)) (r / 4) (Scale.subCorner 0 1 m 1 k) (1 / (m : ℝ) ^ 1) ^ p)
          ∂P := by
        refine lintegral_mono fun ω => ?_
        refine (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (add_le_add le_rfl ?_)
        exact rpow_sum_le_sum_rpow _ _ hp0 hp1
    _ = ∫⁻ ω, Scale.cubeExcess (D (addFun (fieldX P W ω) g)) (r / 4) 0 1 ^ p ∂P + ∑ k ∈ T, ∫⁻ ω,
          Scale.cubeExcess (D (addFun (fieldX P W ω) g)) (r / 4) (Scale.subCorner 0 1 m 1 k) (1 / (m : ℝ) ^ 1) ^ p
          ∂P := by
        rw [lintegral_add_left' hm0, lintegral_finsetSum' _ hmk]
    _ ≤ ENNReal.ofReal b + ∑ k ∈ T, ENNReal.ofReal b := by
        gcongr with k hk
        · exact (hC₀ g L hL hg (r / 4) (by positivity)).trans (ENNReal.ofReal_le_ofReal (hterm C₀ hC₀0 hC₀le))
        · exact (hCf k hk g L hL hg (r / 4) (by positivity)).trans
            (ENNReal.ofReal_le_ofReal (hterm _ (hCf0 k) (hCfle k hk)))
    _ = ENNReal.ofReal (((T.card : ℝ) + 1) * b) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add hb0 (by positivity)]
        congr 1
        ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc ((T.card : ℝ) + 1) * b = k * (C₁ * Real.exp (C₁ * L) * mr) := by rw [hb, hk]; ring
          _ ≤ _ := mul_env_le hL hC₁0 le_rfl hk0 hmr0

/-- **The boundary moment in both radius regimes** (node `MK:s9.3-frozen-moments`, (5.3) of MK-A at `Q = γ`):
`E Z_r^v ≤ C e^{CL} min(r^{−vα}, r^{−q})` for `1 ≤ v ≤ P`. The `r^{−q}` branch uses that `Z_r` is integer-valued
(`Z^v ≤ Z^{q/α}`) and MK-A's moment at exponent `q/α`. -/
theorem lintegral_tollZ_rpow_le_min (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ γ D)
    (hW : IsWhiteNoise P W) {R₀ lam rb : ℝ} (pa : Params d γ ξ R₀ lam rb) {m : ℕ} (hm : 1 ≤ m) {v : ℝ}
    (hv1 : 1 ≤ v) (hvP : v ≤ pa.P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) →
      ∀ r : ℝ, 0 < r → ∫⁻ ω, Toll.tollZ (D (addFun (fieldX P W ω) g)) m 0 1 r ^ v ∂P ≤
        ENNReal.ofReal (C * Real.exp (C * L) * min (r ^ (-(v * pa.α))) (r ^ (-pa.q))) := by
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hα0 := pa.hα0
  have hq0 := pa.hq0
  have hvα : v * pa.α ≤ pa.q := (mul_le_mul_of_nonneg_right hvP hα0.le).trans pa.P_mul_α_le
  have hvχ : ((d : ℝ) - 1) * v < chi ξ γ pa.q :=
    (mul_le_mul_of_nonneg_left (hvP.trans (pa.hPR.trans pa.hRPm).le) hd1).trans_lt pa.hPmχ
  obtain ⟨C₁, hC₁0, h₁⟩ := Prop92.lintegral_bdryZ_rpow_le hd hξ hD hW hm pa.hq0 pa.hq hv1 hα0 hvα pa.hαq hvχ
  set w : ℝ := pa.q / pa.α with hw
  have hαq : pa.α ≤ pa.q := by
    have h1 := pa.hPmα
    have h2 := pa.hPm1
    nlinarith
  have hw1 : 1 ≤ w := by rw [hw, le_div_iff₀ hα0]; linarith
  have hwα : w * pa.α = pa.q := by rw [hw]; field_simp
  have hwχ : ((d : ℝ) - 1) * w < chi ξ γ pa.q := by
    rw [hw, ← mul_div_assoc, div_lt_iff₀ hα0]; exact pa.hαq
  obtain ⟨C₂, hC₂0, h₂⟩ := Prop92.lintegral_bdryZ_rpow_le hd hξ hD hW hm pa.hq0 pa.hq hw1 hα0 hwα.le pa.hαq hwχ
  have hvw : v ≤ w := by rw [hw, le_div_iff₀ hα0]; exact hvα
  have hqξ : 0 ≤ pa.q * ξ := by positivity
  set C := C₁ + C₂ + pa.q * ξ with hC
  refine ⟨C, by positivity, fun g L hL hg r hr => ?_⟩
  have e1 : ∫⁻ ω, Toll.tollZ (D (addFun (fieldX P W ω) g)) m 0 1 r ^ v ∂P ≤
      ENNReal.ofReal (C₁ * Real.exp (v * pa.α * ξ * L) * r ^ (-(v * pa.α))) := h₁ g L hL hg r hr
  have e2 : ∫⁻ ω, Toll.tollZ (D (addFun (fieldX P W ω) g)) m 0 1 r ^ v ∂P ≤
      ENNReal.ofReal (C₂ * Real.exp (w * pa.α * ξ * L) * r ^ (-(w * pa.α))) :=
    (lintegral_mono fun ω => rpow_le_rpow_of_zero_or_one_le (tollZ_zero_or_one_le _ _ _ _ _) (by linarith) hvw).trans
      (h₂ g L hL hg r hr)
  rw [hwα] at e2
  have hvαξ : v * pa.α * ξ ≤ C := by
    have := mul_le_mul_of_nonneg_right hvα hξ.le
    linarith
  have hqξC : pa.q * ξ ≤ C := by linarith
  rcases le_total (r ^ (-(v * pa.α))) (r ^ (-pa.q)) with h | h
  · rw [min_eq_left h]
    refine e1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : Real.exp (v * pa.α * ξ * L) ≤ Real.exp (C * L) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hvαξ hL)
    have h2 : C₁ ≤ C := by linarith
    gcongr
  · rw [min_eq_right h]
    refine e2.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : Real.exp (pa.q * ξ * L) ≤ Real.exp (C * L) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hqξC hL)
    have h2 : C₂ ≤ C := by linarith
    gcongr

/-- **The skeleton diameter moment** (node `MK:s9.3-frozen-moments#bad-event-probability`): `E diam(S; D^U)^q ≤
C e^{CL}` (`q < 2Q/ξ`, `χ(q) > d − 1`, Weyl scaling of the internal metric). -/
theorem lintegral_diamIn_skel_rpow_le (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ γ D)
    (hW : IsWhiteNoise P W) {q : ℝ} (hq : 0 < q) (hq' : q < 2 * γ / ξ) (hχ : (d : ℝ) - 1 < chi ξ γ q) {m : ℕ}
    (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) →
      ∫⁻ ω, diamIn (D (addFun (fieldX P W ω) g)) (tripleCube 0 1) (Scale.skeleton m 0 1) ^ q ∂P ≤
        ENNReal.ofReal (C * Real.exp (C * L)) := by
  obtain ⟨C, hC0, hC⟩ := Boundary.exists_lintegral_diamIn_children_le hd hξ hD hW hq hq' hχ hm
  have hqξ : 0 ≤ q * ξ := by positivity
  refine ⟨C + q * ξ, by positivity, fun g L hL hg => ?_⟩
  have ha : ∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, -(ξ * L) ≤ ξ * g x := fun x hx => by
    have := (abs_le.1 (hg x hx)).1; nlinarith
  have hb : ∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, ξ * g x ≤ ξ * L := fun x hx => by
    have := (abs_le.1 (hg x hx)).2; nlinarith
  have hae : ∀ᵐ ω ∂P, diamIn (D (addFun (fieldX P W ω) g)) (tripleCube 0 1) (Scale.skeleton m 0 1) ^ q ≤
      ENNReal.ofReal (Real.exp (ξ * L)) ^ q *
        diamIn (D (fieldX P W ω)) (tripleCube 0 1) (Scale.skeleton m 0 1) ^ q := by
    filter_upwards [MinkowskiContent.Field.ae_weylScale_fieldX hD hW] with ω hω
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    refine ENNReal.rpow_le_rpow (Scale.diamIn_le_mul_of_internal_le fun x _ y _ => ?_) hq.le
    exact (HigherDimLQGMetric.internal_mem_Icc_of_le (D (addFun (fieldX P W ω) g)) (fun x y => (hω g x y).symm)
      (Scale.isOpen_tripleCube 0 1) ha hb x y).2
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (ξ * L)) ^ q *
        diamIn (D (fieldX P W ω)) (tripleCube 0 1) (Scale.skeleton m 0 1) ^ q ∂P := lintegral_mono_ae hae
    _ = ENNReal.ofReal (Real.exp (ξ * L)) ^ q *
        ∫⁻ ω, diamIn (D (fieldX P W ω)) (tripleCube 0 1) (Scale.skeleton m 0 1) ^ q ∂P :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal (Real.exp (ξ * L)) ^ q * ENNReal.ofReal (C * 1 ^ chi ξ γ q) := by
        gcongr
        exact hC 0 1 one_pos le_rfl
    _ = ENNReal.ofReal (C * Real.exp (q * ξ * L)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq.le, ← ENNReal.ofReal_mul (by positivity),
          Real.one_rpow, mul_one, ← Real.exp_mul, show ξ * L * q = q * ξ * L by ring, mul_comm]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : Real.exp (q * ξ * L) ≤ Real.exp ((C + q * ξ) * L) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC0) hL)
        exact mul_le_mul (le_add_of_nonneg_right hqξ) h1 (by positivity) (by positivity)

/-- **Proposition 9.2 for the absolute toll of `D_{X+g}`** (node `MK:prop9.2`, l. 1260–1286): for `1 ≤ v ≤ P` and every
`ε > 0` there is an a.e.-measurable `F ≥ A_ε` with `E F^v ≤ C e^{CL} ε^{−Δ} min(ε^{κ₀/2}, ε^{−κ₀/2})`. -/
theorem prop92_tollA (hd : 2 ≤ d) (hγ : 0 < γ) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ γ D)
    (hW : IsWhiteNoise P W) {R₀ lam rb : ℝ} (pa : Params d γ ξ R₀ lam rb) {m : ℕ} (hm : 1 ≤ m)
    (hFrac : FracAt P W D γ ξ pa.p pa.r₀) (hMin : MinAt P W D γ ξ pa.R lam) {v : ℝ} (hv1 : 1 ≤ v)
    (hvP : v ≤ pa.P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) →
      ∀ ε : ℝ, 0 < ε → ∃ F : Ω → ℝ≥0∞, AEMeasurable F P ∧
        (∀ᵐ ω ∂P, Toll.tollA (D (addFun (fieldX P W ω) g)) m 0 1 ε ≤ F ω) ∧
        ∫⁻ ω, F ω ^ v ∂P ≤ ENNReal.ofReal (C * Real.exp (C * L) * budget (γ / ξ) (pa.κ / 2) ε) := by
  have hPr := hW.isProbabilityMeasure
  have hm0 : 0 < m := hm
  have hΔ : 0 < γ / ξ := div_pos hγ hξ
  obtain ⟨CB, hCB0, hCB⟩ := lintegral_tollB_rpow_le_crit hd hγ hξ hD hW pa hm0
  obtain ⟨CJ, hCJ0, hCJ⟩ := lintegral_tollJ_rpow_le hD hW pa.hR1.le hm0 hMin
  obtain ⟨CU, hCU0, hCU⟩ := lintegral_tollU_rpow_le hD hW ((pa.u_pos hγ hξ).trans pa.hup)
    (pa.p_lt_one hγ hξ).le hm0 hFrac
  obtain ⟨CZ, hCZ0, hCZ⟩ := lintegral_tollZ_rpow_le_min hd hξ hD hW pa hm hv1 hvP
  obtain ⟨CS, hCS0, hCS⟩ := lintegral_diamIn_skel_rpow_le hd hξ hD hW pa.hq0 pa.hq pa.hχ hm
  set Kc : ℝ := CB + CJ + CU + CZ + CS with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set K : ℝ := ((Scale.gen d m 1).card : ℝ) + 10 with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨C₀, hC₀0, habs⟩ := prop92_abstract (P := P) pa hΔ hK0 hKc0 hv1 hvP
  refine ⟨C₀ + Kc, by positivity, fun g L hL hg ε hε => ?_⟩
  set E : ℝ := Real.exp (Kc * L) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hKeq : ENNReal.ofReal K = ((Scale.gen d m 1).card + 10 : ℝ≥0∞) := by
    rw [hK, ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have hK2 : ((Scale.gen d m 1).card + 2 : ℝ≥0∞) ≤ ENNReal.ofReal K := by
    rw [hKeq]; gcongr; norm_num
  have hBad1 : ∀ (D' : ContMetric d) (ε η : ℝ), Toll.tollBadInd D' m 0 1 ε η ≤ 1 := fun D' ε η => by
    unfold Toll.tollBadInd; split_ifs <;> simp
  obtain ⟨F, hFm, hAF, hF⟩ := habs
    (fun ε ω => Toll.tollA (D (addFun (fieldX P W ω) g)) m 0 1 ε)
    (fun r ω => Toll.tollJ (D (addFun (fieldX P W ω) g)) m 0 1 r)
    (fun r ω => Toll.tollU (D (addFun (fieldX P W ω) g)) m 0 1 r)
    (fun r ω => Toll.tollZ (D (addFun (fieldX P W ω) g)) m 0 1 r)
    (fun ω => Toll.tollB (D (addFun (fieldX P W ω) g)) m 0 1)
    (fun ω => diamIn (D (addFun (fieldX P W ω) g)) (tripleCube 0 1) (Scale.skeleton m 0 1))
    E hE1
    (Toll.aemeasurable_tollB_addFun hD hW g one_pos hm0)
    (Toll.aemeasurable_diamIn_skeleton_addFun hD hW g one_pos)
    (fun r => Toll.aemeasurable_tollJ_addFun hD hW g one_pos hm0 r)
    (fun r => Toll.aemeasurable_tollU_addFun hD hW g one_pos hm0 r)
    (fun r => Toll.aemeasurable_tollZ_addFun hD hW g one_pos hm0 r)
    (fun ε η hε hη => by
      filter_upwards [Prop92.ae_isLength_addFun hD hW] with ω hω
      exact (Toll.toll_le_93 (a := 0) (hω g) one_pos hm0 hε hη).trans (mul_le_mul' hK2 le_rfl))
    (fun ε η hε hη hη4 => by
      filter_upwards [Prop92.ae_isLength_addFun hD hW] with ω hω
      refine (Toll.toll_le_95 (a := 0) (hω g) one_pos hm0 hε hη hη4).trans (mul_le_mul' hKeq.ge ?_)
      gcongr
      exact le_min (hBad1 _ _ _) (Toll.tollBadInd_le _ hε hη pa.hq0 (by linarith [pa.hR1])))
    ((hCB g L hL hg).trans (ENNReal.ofReal_le_ofReal (env_le' hL hCB0 (by linarith))))
    ((hCS g L hL hg).trans (ENNReal.ofReal_le_ofReal (env_le' hL hCS0 (by linarith))))
    (fun r hr => (hCJ g L hL hg r hr).trans (ENNReal.ofReal_le_ofReal
      (env_le hL hCJ0 (by linarith) (le_min (by positivity) (by positivity)))))
    (fun r hr => (hCU g L hL hg r hr).trans (ENNReal.ofReal_le_ofReal
      (env_le hL hCU0 (by linarith) (le_min (by positivity) (by positivity)))))
    (fun r hr => (hCZ g L hL hg r hr).trans (ENNReal.ofReal_le_ofReal
      (env_le hL hCZ0 (by linarith) (le_min (by positivity) (by positivity)))))
    ε hε
  refine ⟨F, hFm, hAF, hF.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hb := budget_nonneg (Δ := γ / ξ) (κ := pa.κ / 2) hε
  have h3 : E ≤ Real.exp ((C₀ + Kc) * L) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀0) hL)
  have h4 : C₀ ≤ C₀ + Kc := le_add_of_nonneg_right hKc0
  gcongr

/-- **Proposition 9.2 for the smoothed toll** (node `MK:prop9.2`; dyadic splitting of `∫ρ(v)|χ_{vε}| dv` into
`A_{vl 2^j ε}`, `j < N`): `E|χ̄_ε|^v ≤ C e^{CL} ε^{−Δ} min(ε^{κ₀/2}, ε^{−κ₀/2})` for `1 ≤ v ≤ P`, every `ε > 0`. -/
theorem prop92_chiBar (hd : 2 ≤ d) (hγ : 0 < γ) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ γ D)
    (hW : IsWhiteNoise P W) {R₀ lam rb : ℝ} (pa : Params d γ ξ R₀ lam rb) {m : ℕ} (hm : 1 ≤ m)
    (hFrac : FracAt P W D γ ξ pa.p pa.r₀) (hMin : MinAt P W D γ ξ pa.R lam) {ρ : ℝ → ℝ} {vl vu : ℝ}
    (hρ : Cube.IsRadDensity ρ vl vu) {v : ℝ} (hv1 : 1 ≤ v) (hvP : v ≤ pa.P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) →
      ∀ ε : ℝ, 0 < ε → ∫⁻ ω, ENNReal.ofReal (|Cube.chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε| ^ v) ∂P ≤
        ENNReal.ofReal (C * Real.exp (C * L) * budget (γ / ξ) (pa.κ / 2) ε) := by
  have hv0 : 0 ≤ v := by linarith
  obtain ⟨C, hC0, hA⟩ := prop92_tollA hd hγ hξ hD hW pa hm hFrac hMin hv1 hvP
  obtain ⟨Mρ, hMρ0, hMρ⟩ := Prop92.exists_rho_le hρ
  obtain ⟨N, hN1, hN⟩ := Prop92.exists_dyadic_cover (vu := vu) hρ.pos
  have hvl := hρ.pos
  have ha0 : ∀ j : ℕ, 0 < vl * 2 ^ j := fun j => by positivity
  set κ : ℝ := pa.κ / 2 with hκ
  set c : ℕ → ℝ := fun j => (vl * 2 ^ j) ^ (-(γ / ξ)) * ((vl * 2 ^ j) ^ κ + (vl * 2 ^ j) ^ (-κ)) with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => by have := ha0 j; positivity
  set k : ℝ := Mρ ^ v * (N : ℝ) ^ (v - 1) * ∑ j ∈ Finset.range N, (vl * 2 ^ j) ^ v * c j with hk
  have hk0 : 0 ≤ k := by
    have : 0 ≤ ∑ j ∈ Finset.range N, (vl * 2 ^ j) ^ v * c j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by have := ha0 j; positivity) (hc0 j)
    positivity
  refine ⟨k * C + C, by positivity, fun g L hL hg ε hε => ?_⟩
  have hex : ∀ j : ℕ, ∃ F : Ω → ℝ≥0∞, AEMeasurable F P ∧
      (∀ᵐ ω ∂P, Toll.tollA (D (addFun (fieldX P W ω) g)) m 0 1 (vl * 2 ^ j * ε) ≤ F ω) ∧
      ∫⁻ ω, F ω ^ v ∂P ≤ ENNReal.ofReal (C * Real.exp (C * L) * budget (γ / ξ) κ (vl * 2 ^ j * ε)) :=
    fun j => hA g L hL hg (vl * 2 ^ j * ε) (mul_pos (ha0 j) hε)
  choose F hFm hAF hFv using hex
  set G : ℝ := C * Real.exp (C * L) * budget (γ / ξ) κ ε with hG
  have hb := budget_nonneg (Δ := γ / ξ) (κ := κ) hε
  have hG0 : 0 ≤ G := by positivity
  set Kn : ℝ := Mρ ^ v * (N : ℝ) ^ (v - 1) with hKn
  have hKn0 : 0 ≤ Kn := by positivity
  -- the pathwise chain
  have hae : ∀ᵐ ω ∂P, ENNReal.ofReal (|Cube.chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε| ^ v) ≤
      ENNReal.ofReal Kn * ∑ j ∈ Finset.range N, ENNReal.ofReal ((vl * 2 ^ j) ^ v) * F j ω ^ v := by
    have hall := ae_all_iff.2 fun j : ℕ => hAF j
    filter_upwards [Prop92.ae_isLength_addFun hD hW, hall] with ω hω hFω
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hv0]
    have h1 := Prop92.ofReal_abs_chiBar_le_sum_tollA hρ hMρ hm (hω g) hε hN1 hN
    have h2 : ENNReal.ofReal |Cube.chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε| ≤
        ENNReal.ofReal Mρ * ∑ j ∈ Finset.range N, ENNReal.ofReal (vl * 2 ^ j) * F j ω :=
      h1.trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => mul_le_mul' le_rfl (hFω j)))
    have hNc : (N : ℝ≥0∞) ^ (v - 1) = ENNReal.ofReal ((N : ℝ) ^ (v - 1)) := by
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg N) (by linarith)]
    calc ENNReal.ofReal |Cube.chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε| ^ v
        ≤ (ENNReal.ofReal Mρ * ∑ j ∈ Finset.range N, ENNReal.ofReal (vl * 2 ^ j) * F j ω) ^ v :=
          ENNReal.rpow_le_rpow h2 hv0
      _ = ENNReal.ofReal Mρ ^ v * (∑ j ∈ Finset.range N, ENNReal.ofReal (vl * 2 ^ j) * F j ω) ^ v :=
          ENNReal.mul_rpow_of_nonneg _ _ hv0
      _ ≤ ENNReal.ofReal Mρ ^ v * ((N : ℝ≥0∞) ^ (v - 1) *
            ∑ j ∈ Finset.range N, (ENNReal.ofReal (vl * 2 ^ j) * F j ω) ^ v) := by
          gcongr
          simpa using ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.range N)
            (fun j => ENNReal.ofReal (vl * 2 ^ j) * F j ω) hv1
      _ = ENNReal.ofReal Kn * ∑ j ∈ Finset.range N, ENNReal.ofReal ((vl * 2 ^ j) ^ v) * F j ω ^ v := by
          rw [hKn, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg hMρ0 hv0, hNc, mul_assoc]
          congr 2
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hv0, ENNReal.ofReal_rpow_of_nonneg (ha0 j).le hv0]
  have hmeas : ∀ j ∈ Finset.range N, AEMeasurable (fun ω => ENNReal.ofReal ((vl * 2 ^ j) ^ v) * F j ω ^ v) P :=
    fun j _ => ((hFm j).pow_const v).const_mul _
  have hterm : ∀ j : ℕ, C * Real.exp (C * L) * budget (γ / ξ) κ (vl * 2 ^ j * ε) ≤ c j * G := fun j => by
    have h := budget_mul_le (Δ := γ / ξ) (κ := κ) (ha0 j) hε
    calc C * Real.exp (C * L) * budget (γ / ξ) κ (vl * 2 ^ j * ε)
        ≤ C * Real.exp (C * L) * ((vl * 2 ^ j) ^ (-(γ / ξ)) * ((vl * 2 ^ j) ^ κ + (vl * 2 ^ j) ^ (-κ)) *
            budget (γ / ξ) κ ε) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = c j * G := by rw [hc, hG]; ring
  calc ∫⁻ ω, ENNReal.ofReal (|Cube.chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε| ^ v) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal Kn * ∑ j ∈ Finset.range N, ENNReal.ofReal ((vl * 2 ^ j) ^ v) * F j ω ^ v ∂P :=
        lintegral_mono_ae hae
    _ = ENNReal.ofReal Kn * ∑ j ∈ Finset.range N, ENNReal.ofReal ((vl * 2 ^ j) ^ v) * ∫⁻ ω, F j ω ^ v ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ hmeas]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal Kn * ∑ j ∈ Finset.range N, ENNReal.ofReal ((vl * 2 ^ j) ^ v) * ENNReal.ofReal (c j * G) := by
        gcongr with j hj
        exact (hFv j).trans (ENNReal.ofReal_le_ofReal (hterm j))
    _ = ENNReal.ofReal (k * G) := by
        have hs : ∑ j ∈ Finset.range N, ENNReal.ofReal ((vl * 2 ^ j) ^ v) * ENNReal.ofReal (c j * G) =
            ENNReal.ofReal (∑ j ∈ Finset.range N, (vl * 2 ^ j) ^ v * c j * G) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by have := ha0 j; have := hc0 j; positivity)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← ENNReal.ofReal_mul (by have := ha0 j; positivity)]
          congr 1
          ring
        rw [hs, ← ENNReal.ofReal_mul hKn0, ← Finset.sum_mul, hk]
        congr 1
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_env_le hL hC0 le_rfl hk0 hb)

end Field

end CriticalCase.MK.Crit.P92
