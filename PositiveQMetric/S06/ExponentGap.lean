import PositiveQMetric.S06.RareEvent
import LQGMetric.Prob.Quantile

/-!
# No gap between the crossing and the upper point exponents

Steps SV-06.14–SV-06.16 of `blueprint/SV-06.md`: Proposition 6.2, paper p. 27,
text lines 1438–1476 (PDF p. 27).

The theorem `s06_no_exponent_gap` is the contradiction argument of the proof of
Proposition 6.2, with the parameters fixed in exactly the source order:
first `τ, ε₁, ε` (the hypotheses `hτs, hε₁s, hεg, hετ`), then all envelope and §5 slacks
(they determine the sequences `Cn, B`, the contact sequence `N`, the low-event constants
`m₀, C₀, c₀` and, for each `(m,n)`, the deterministic target datum given by `hlow`), and only
then, inside the proof, a fixed integer `λ ≥ 2` and `m = ⌊n/λ⌋`. `adm m t` says that `t` is an
admissible datum at depth `m` (in the field-level application: `t` belongs to the menu of
Lemma 5.3 at depth `m`).

The random functional `F t n m λ` is the literal infimum (6.2) at target datum `t`
(`s06_fieldF`), the distance `Dist n x y` is the internal LFPP distance `Dₙ(x,y;U)`, and
`Zb m n z x` is the barrier (5.9). The hypotheses are exactly the outputs of earlier steps:

* `hFm, hF2, hFi` — SV-06.7 (`measurable_s06_fieldF`, `networkF_ge_two`,
  `integrable_log_s06_fieldF_of_compactSup`);
* `hconc` — SV-06.11 with Lemma 2.4 (`S06/Concentration.lean`);
* `hlow` — SV-06.12, (6.5) (`S06/LowEvent.lean`);
* `hext` — the deterministic half of SV-06.15 (`S06/Extraction.lean`);
* `hN, hbN, hBN, hCN` — Lemma 5.1 / (5.4) and the exponent of (5.2);
* `hattach` — Lemma 5.5 at a deterministic center (applied to the two selected centers only);
* `hmed` — Lemma 2.7 on the compact separated family of selected center pairs.

SV-06.13 is used through `gaussian_rare_event_uniform_mean_bound` (`S06/RareEvent.lean`).
No equality of exponents, uniqueness or atomlessness of a median is used.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace PositiveQMetric

/-- Three events of probabilities at least `1-a₁`, `1-a₂`, `1-a₃` intersect with
probability at least `1-(a₁+a₂+a₃)`. -/
theorem s06_measureReal_inter3_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) :
    1 - (P.real Aᶜ + P.real Bᶜ + P.real Cᶜ) ≤ P.real (A ∩ B ∩ C) := by
  have hABC : MeasurableSet (A ∩ B ∩ C) := (hA.inter hB).inter hC
  have hcompl : P.real (A ∩ B ∩ C)ᶜ = 1 - P.real (A ∩ B ∩ C) := by
    rw [measureReal_compl hABC, probReal_univ]
  have hu : (A ∩ B ∩ C)ᶜ = Aᶜ ∪ Bᶜ ∪ Cᶜ := by
    ext x; simp only [mem_compl_iff, mem_inter_iff, mem_union, not_and_or]
  have hle : P.real (A ∩ B ∩ C)ᶜ ≤ P.real Aᶜ + P.real Bᶜ + P.real Cᶜ := by
    rw [hu]
    exact (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
  linarith

/-- An event of probability at least `1-a` has complement of probability at most `a`. -/
theorem s06_measureReal_compl_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A) {a : ℝ}
    (h : 1 - a ≤ P.real A) : P.real Aᶜ ≤ a := by
  rw [measureReal_compl hA, probReal_univ]
  linarith

/-- A natural number tending to infinity eventually exceeds every real threshold. -/
theorem s06_eventually_ge_of_strictMono {N : ℕ → ℕ} (hN : StrictMono N) (R : ℝ) :
    ∀ᶠ j in atTop, R ≤ (N j : ℝ) :=
  (tendsto_natCast_atTop_atTop.comp hN.tendsto_atTop).eventually_ge_atTop R

/-- Real bounds for `m = ⌊n/λ⌋`. -/
theorem s06_floor_div_bounds (n lam : ℕ) (hlam : 0 < lam) :
    ((n / lam : ℕ) : ℝ) ≤ (n : ℝ) / lam ∧ (n : ℝ) / lam - 1 ≤ ((n / lam : ℕ) : ℝ) := by
  have hl : (0 : ℝ) < lam := by exact_mod_cast hlam
  constructor
  · exact Nat.cast_div_le
  · have hmod := Nat.div_add_mod n lam
    have hlt := Nat.mod_lt n hlam
    have hcast : (n : ℝ) = lam * ((n / lam : ℕ) : ℝ) + ((n % lam : ℕ) : ℝ) := by
      exact_mod_cast hmod.symm
    have hlt' : ((n % lam : ℕ) : ℝ) < lam := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hl]
    nlinarith

/-- Arithmetic of `m = ⌊n/λ⌋` for `n ≥ 2λ`. -/
theorem s06_aux_half {nR mR Λ : ℝ} (hΛ : 0 < Λ) (hn : 2 * Λ ≤ nR)
    (hmge : nR / Λ - 1 ≤ mR) : nR / (2 * Λ) ≤ mR ∧ 1 ≤ mR := by
  have heq : nR / Λ - 1 - nR / (2 * Λ) = (nR - 2 * Λ) / (2 * Λ) := by
    field_simp; ring
  have h0 : 0 ≤ (nR - 2 * Λ) / (2 * Λ) := div_nonneg (by linarith) (by positivity)
  have h1 : 1 ≤ nR / (2 * Λ) := by rw [le_div_iff₀ (by positivity)]; linarith
  constructor <;> linarith

theorem s06_half_le_ofReal_five_eighths : (1 / 2 : ℝ≥0∞) ≤ ENNReal.ofReal (5 / 8) := by
  have h : ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
  rw [← h]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- SV-06.14, the mean bound for `m = ⌊n/λ⌋`. -/
theorem s06_aux_mean {nR mR Λ ε κ C₁ : ℝ} (hΛ2 : 2 ≤ Λ) (hn1 : Λ ^ 2 + 1 ≤ nR)
    (hm0 : 0 ≤ mR) (hmle : mR ≤ nR / Λ) (hC₁ : 0 < C₁)
    (hcoef : 2 * C₁ / Real.sqrt Λ ≤ κ / 16) (hε : 0 < ε) (hεκ : ε < κ / 16) :
    Λ * ε * mR + C₁ * Real.sqrt ((nR + 1 + Λ ^ 2) * (mR + 1)) + C₁ ≤ κ * nR / 8 + C₁ := by
  have hΛ : 0 < Λ := by linarith
  have hn : 0 < nR := by nlinarith
  have hΛn : Λ ≤ nR := by nlinarith
  have hsΛ : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ
  have h1 : nR + 1 + Λ ^ 2 ≤ 2 * nR := by linarith
  have h2 : mR + 1 ≤ 2 * nR / Λ := by
    have : 1 ≤ nR / Λ := by rw [le_div_iff₀ hΛ]; linarith
    have heq : 2 * nR / Λ = nR / Λ + nR / Λ := by ring
    linarith
  have hprod : (nR + 1 + Λ ^ 2) * (mR + 1) ≤ (2 * nR / Real.sqrt Λ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hΛ.le]
    calc (nR + 1 + Λ ^ 2) * (mR + 1) ≤ (2 * nR) * (2 * nR / Λ) :=
          mul_le_mul h1 h2 (by linarith) (by linarith)
      _ = (2 * nR) ^ 2 / Λ := by ring
  have hsq : Real.sqrt ((nR + 1 + Λ ^ 2) * (mR + 1)) ≤ 2 * nR / Real.sqrt Λ := by
    calc Real.sqrt ((nR + 1 + Λ ^ 2) * (mR + 1)) ≤ Real.sqrt ((2 * nR / Real.sqrt Λ) ^ 2) :=
          Real.sqrt_le_sqrt hprod
      _ = 2 * nR / Real.sqrt Λ := Real.sqrt_sq (by positivity)
  have hA : Λ * ε * mR ≤ ε * nR := by
    have := mul_le_mul_of_nonneg_left hmle (show 0 ≤ Λ * ε by positivity)
    have heq : Λ * ε * (nR / Λ) = ε * nR := by field_simp
    linarith
  have hB : C₁ * Real.sqrt ((nR + 1 + Λ ^ 2) * (mR + 1)) ≤ κ / 16 * nR := by
    calc C₁ * Real.sqrt ((nR + 1 + Λ ^ 2) * (mR + 1)) ≤ C₁ * (2 * nR / Real.sqrt Λ) :=
          mul_le_mul_of_nonneg_left hsq hC₁.le
      _ = (2 * C₁ / Real.sqrt Λ) * nR := by ring
      _ ≤ κ / 16 * nR := mul_le_mul_of_nonneg_right hcoef hn.le
  have hC : ε * nR ≤ κ / 16 * nR := mul_le_mul_of_nonneg_right hεκ.le hn.le
  linarith

/-- SV-06.14, the upper Gaussian deviation at size `κ n / 16`. -/
theorem s06_aux_tail {nR Λ κ Cc : ℝ} (hκ : 0 < κ) (hCc : 0 < Cc) (hn1 : Λ ^ 2 + 1 ≤ nR)
    (hn6 : 1024 * Cc * Real.log 16 / κ ^ 2 ≤ nR) :
    Real.exp (-(κ * nR / 16) ^ 2 / (2 * (Cc * (nR + 1 + Λ ^ 2)))) ≤ 1 / 16 := by
  have hn : 0 < nR := by nlinarith
  have hden : 2 * (Cc * (nR + 1 + Λ ^ 2)) ≤ 4 * Cc * nR := by
    have : nR + 1 + Λ ^ 2 ≤ 2 * nR := by linarith
    have := mul_le_mul_of_nonneg_left this hCc.le
    linarith
  have hdpos : 0 < 2 * (Cc * (nR + 1 + Λ ^ 2)) := by positivity
  have h16 : 1024 * Cc * Real.log 16 ≤ κ ^ 2 * nR := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < κ ^ 2)).mp hn6; linarith
  have hl16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have harg : Real.log 16 ≤ (κ * nR / 16) ^ 2 / (2 * (Cc * (nR + 1 + Λ ^ 2))) := by
    rw [le_div_iff₀ hdpos]
    have hx : Real.log 16 * (4 * Cc * nR) ≤ (κ * nR / 16) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h16 hn.le
      have heq : (κ * nR / 16) ^ 2 = κ ^ 2 * nR * nR / 256 := by ring
      rw [heq]
      nlinarith
    exact (mul_le_mul_of_nonneg_left hden hl16).trans hx
  calc Real.exp (-(κ * nR / 16) ^ 2 / (2 * (Cc * (nR + 1 + Λ ^ 2))))
      ≤ Real.exp (-Real.log 16) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div]; linarith
    _ = 1 / 16 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-- SV-06.14, the second high-probability assertion `λ⁻¹ log((F+Cₙ)/Cₙ) ≤ τ m`. -/
theorem s06_aux_pen {nR mR Λ τ ℓ : ℝ} (hτ : 0 < τ) (hΛ : 0 < Λ)
    (hmge : nR / Λ - 1 ≤ mR) (hn8 : 4 * (1 + τ * Λ) / (3 * τ) ≤ nR)
    (hℓ : ℓ ≤ 1 + τ * nR / 4) : Λ⁻¹ * ℓ ≤ τ * mR := by
  have hthr : 1 + τ * nR / 4 ≤ τ * (nR - Λ) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * τ)).mp hn8
    linarith
  have hΛm : nR - Λ ≤ Λ * mR := by
    have := mul_le_mul_of_nonneg_left hmge hΛ.le
    rw [mul_sub, mul_div_cancel₀ _ hΛ.ne', mul_one] at this
    linarith
  have h2 : τ * (nR - Λ) ≤ Λ * (τ * mR) := by
    have := mul_le_mul_of_nonneg_left hΛm hτ.le
    linarith
  rw [inv_mul_le_iff₀ hΛ]
  linarith

/-- SV-06.15, the attachment exponent `-(a-ε₁) m + 2ξτ m ≤ -2c' n`. -/
theorem s06_aux_attach {nR mR Λ a ε₁ ξ τ c' : ℝ} (hΛ : 0 < Λ) (hn : 0 < nR)
    (hε₁ : ε₁ < a / 8) (hτs : 2 * ξ * τ < a / 8) (hmhalf : nR / (2 * Λ) ≤ mR)
    (hm0 : 0 ≤ mR) (hc'a : c' ≤ a / (8 * Λ)) (ha : 0 < a) :
    -(a - ε₁) * mR + ξ * (2 * τ * mR) ≤ -c' * nR + -c' * nR := by
  have hlin : 0 ≤ (a - ε₁ - 2 * ξ * τ - a / 2) * mR :=
    mul_nonneg (by linarith) hm0
  have h2 : (a / 2) * (nR / (2 * Λ)) ≤ (a / 2) * mR :=
    mul_le_mul_of_nonneg_left hmhalf (by linarith)
  have h3 : (a / 2) * (nR / (2 * Λ)) = 2 * (a / (8 * Λ)) * nR := by
    field_simp; ring
  have h4 : 2 * c' * nR ≤ 2 * (a / (8 * Λ)) * nR := by
    have := mul_le_mul_of_nonneg_right hc'a hn.le
    linarith
  have heq : -(a - ε₁) * mR + ξ * (2 * τ * mR) =
      -((a - ε₁ - 2 * ξ * τ - a / 2) * mR) - (a / 2) * mR := by ring
  linarith

/-- Lemma 2.7's error is `o(n)`. -/
theorem s06_aux_sqrt {Cq c' nR : ℝ} (hc' : 0 < c') (hn : 8 * Cq ^ 2 / c' ^ 2 + 1 ≤ nR)
    (hCq0 : 0 ≤ Cq * Real.sqrt (nR + 1)) : Cq * Real.sqrt (nR + 1) ≤ c' / 2 * nR := by
  have hn0 : 1 ≤ nR := by
    have : 0 ≤ 8 * Cq ^ 2 / c' ^ 2 := by positivity
    linarith
  have hsq : (Cq * Real.sqrt (nR + 1)) ^ 2 ≤ (c' / 2 * nR) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    have h8 : 8 * Cq ^ 2 ≤ c' ^ 2 * (nR - 1) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < c' ^ 2)).mp
        (show 8 * Cq ^ 2 / c' ^ 2 ≤ nR - 1 by linarith)
      linarith
    have hnn : nR + 1 ≤ 2 * nR := by linarith
    have h1 : Cq ^ 2 * (nR + 1) ≤ Cq ^ 2 * (2 * nR) :=
      mul_le_mul_of_nonneg_left hnn (sq_nonneg Cq)
    have h2 : c' ^ 2 * (nR - 1) * nR ≤ c' ^ 2 * nR * nR := by
      have : c' ^ 2 * (nR - 1) ≤ c' ^ 2 * nR :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg c')
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have h3 : 8 * Cq ^ 2 * nR ≤ c' ^ 2 * (nR - 1) * nR :=
      mul_le_mul_of_nonneg_right h8 (by linarith)
    have heq : (c' / 2 * nR) ^ 2 = c' ^ 2 * nR * nR / 4 := by ring
    rw [heq]
    linarith
  exact (pow_le_pow_iff_left₀ hCq0 (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

/-- SV-06.14: `F ≤ Cₙ e^{κ n/4}` and `log(Bₙ/Cₙ) ≥ 3gn/4` give `F ≤ Bₙ e^{-gn/2}`. -/
theorem s06_aux_FB {F C B κ g nR : ℝ} (hC : 0 < C) (hB : 0 < B) (hn : 0 < nR)
    (hκg : κ ≤ g) (hF : F ≤ C * Real.exp (κ * nR / 4))
    (hBC : 3 * g / 4 * nR < Real.log B - Real.log C) :
    F ≤ B * Real.exp (-(g / 2) * nR) := by
  have hCB : C = B * Real.exp (Real.log C - Real.log B) := by
    rw [Real.exp_sub, Real.exp_log hC, Real.exp_log hB]
    field_simp
  have hk : κ * nR / 4 ≤ g * nR / 4 := by
    have := mul_le_mul_of_nonneg_right hκg hn.le; linarith
  have hexp : Real.exp (Real.log C - Real.log B) * Real.exp (κ * nR / 4) ≤
      Real.exp (-(g / 2) * nR) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  calc F ≤ C * Real.exp (κ * nR / 4) := hF
    _ = B * (Real.exp (Real.log C - Real.log B) * Real.exp (κ * nR / 4)) := by
        rw [← mul_assoc, ← hCB]
    _ ≤ B * Real.exp (-(g / 2) * nR) := mul_le_mul_of_nonneg_left hexp hB.le

set_option maxHeartbeats 2000000 in
/-- **SV-06.14–SV-06.16 (contradiction).** With the parameters chosen in the source order,
a positive gap `g = ξ(Qp-Qa) log 2` is impossible. -/
theorem s06_no_exponent_gap
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ X : Type*}
    {ξ Qa Qp τ ε₁ ε : ℝ} (hξ : 0 < ξ) (hQp : 0 < Qp) (hgap : Qa < Qp)
    (hτ : 0 < τ) (hτs : 2 * ξ * τ < ξ * Qp * Real.log 2 / 8)
    (hε₁s : ε₁ < ξ * Qp * Real.log 2 / 8)
    (hε : 0 < ε) (hεg : ε < ξ * (Qp - Qa) * Real.log 2 / 16) (hετ : ε < τ / 16)
    (b Cn B : ℕ → ℝ) (hC : ∀ n, 0 < Cn n) (hB : ∀ n, 0 < B n)
    (N : ℕ → ℕ) (hN : StrictMono N)
    (hbN : Tendsto (fun j => Real.log (b (N j)) / (N j : ℝ)) atTop
      (𝓝 (-(1 - ξ * Qp) * Real.log 2)))
    (hBN : Tendsto (fun j => Real.log (B (N j)) / (N j : ℝ)) atTop
      (𝓝 (-(1 - ξ * Qp) * Real.log 2)))
    (hCN : Tendsto (fun j => Real.log (Cn (N j)) / (N j : ℝ)) atTop
      (𝓝 (-(1 - ξ * Qa) * Real.log 2)))
    (adm : ℕ → Θ → Prop)
    (F : Θ → ℕ → ℕ → ℝ → Ω → ℝ)
    (hFm : ∀ t n m lam, Measurable (F t n m lam))
    (hF2 : ∀ t n m lam ω, 2 * Cn n ≤ F t n m lam ω)
    (hFi : ∀ t n m lam, adm m t → Integrable (fun ω => Real.log (F t n m lam ω / Cn n)) P)
    (Cc : ℝ) (hCc : 0 < Cc)
    (hconc : ∀ (t : Θ) (n m : ℕ) (lam : ℝ), adm m t → m ≤ n → 1 ≤ lam → ∀ u : ℝ, 0 < u →
      P.real {ω | u < |Real.log (F t n m lam ω / Cn n) -
        ∫ ω', Real.log (F t n m lam ω' / Cn n) ∂P|} ≤
        2 * Real.exp (-u ^ 2 / (2 * (Cc * ((n : ℝ) + 1 + lam ^ 2)))))
    (m₀ C₀ : ℕ) (c₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (hlow : ∀ j m : ℕ, m₀ ≤ m → m + C₀ ≤ N j → ∃ t : Θ, adm m t ∧ ∀ lam : ℝ, 1 ≤ lam →
      Real.exp (-c₀ * m) ≤ P.real {ω | F t (N j) m lam ω ≤
        4 * Cn (N j) * Real.exp (lam * ε * m)})
    (center : Θ → Fin 2 → X) (target : Θ → Fin 2 → Set X)
    (Dist : ℕ → X → X → Ω → ℝ≥0∞) (Zb : ℕ → ℕ → X → X → Ω → ℝ)
    (htri : ∀ n x y w ω, Dist n x w ω ≤ Dist n x y ω + Dist n y w ω)
    (hsymm : ∀ n x y ω, Dist n x y ω = Dist n y x ω)
    (hext : ∀ (t : Θ) (n m : ℕ) (lam : ℝ) (ω : Ω), adm m t → 1 ≤ lam → 0 < τ * m →
      lam⁻¹ * Real.log ((F t n m lam ω + Cn n) / Cn n) ≤ τ * m →
      ∃ x : Fin 2 → X, (∀ i, x i ∈ target t i ∧ Zb m n (center t i) (x i) ω ≤ 2 * τ * m) ∧
        Dist n (x 0) (x 1) ω ≤ ENNReal.ofReal (F t n m lam ω + Cn n))
    (hattach : ∀ a : ℝ, 0 < a → ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n → ∀ t, adm m t → ∀ i,
      ∃ E : Set Ω, MeasurableSet E ∧ 1 - a ≤ P.real E ∧ ∀ ω ∈ E, ∀ x ∈ target t i,
        ∀ u : ℝ, 0 ≤ u → Zb m n (center t i) x ω ≤ u →
          Dist n x (center t i) ω ≤
            ENNReal.ofReal (B n * Real.exp (-(ξ * Qp * Real.log 2 - ε₁) * m + ξ * u)))
    (hDm : ∀ n m t, 1 ≤ n → adm m t →
      Measurable fun ω => (Dist n (center t 0) (center t 1) ω).toReal)
    (hmed : ∃ Cq : ℝ, ∀ n m t, 1 ≤ n → adm m t →
      0 < LQGMetric.lowerQuantile
        (P.map fun ω => (Dist n (center t 0) (center t 1) ω).toReal) (1 / 2) ∧
      |Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => (Dist n (center t 0) (center t 1) ω).toReal) (1 / 2)) -
        Real.log (b n)| ≤ Cq * Real.sqrt ((n : ℝ) + 1)) :
    False := by
  classical
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨g, hg_def⟩ : ∃ g : ℝ, g = ξ * (Qp - Qa) * Real.log 2 := ⟨_, rfl⟩
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = ξ * Qp * Real.log 2 := ⟨_, rfl⟩
  rw [← hg_def] at hεg
  rw [← ha_def] at hτs hε₁s
  have hg : 0 < g := by rw [hg_def]; have := sub_pos.mpr hgap; positivity
  have ha : 0 < a := by rw [ha_def]; positivity
  obtain ⟨κ, hκ_def⟩ : ∃ κ : ℝ, κ = min g τ := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκ_def]; exact lt_min hg hτ
  have hκg : κ ≤ g := by rw [hκ_def]; exact min_le_left _ _
  have hκτ : κ ≤ τ := by rw [hκ_def]; exact min_le_right _ _
  have hεκ : ε < κ / 16 := by
    rcases min_choice g τ with h | h <;> rw [hκ_def, h] <;> linarith
  obtain ⟨Cq, hmedq⟩ := hmed
  -- SV-06.13: the rare-event mean bound, with one constant for every `λ,n,m`
  obtain ⟨C₁, hC₁, hmean⟩ := gaussian_rare_event_uniform_mean_bound (P := P) hCc.le hc₀
  -- the fixed integer `λ`, chosen only now
  obtain ⟨lamN, hlamN_def⟩ : ∃ l : ℕ, l = max 2 ⌈(32 * C₁ / κ) ^ 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ_def⟩ : ∃ Λ : ℝ, Λ = (lamN : ℝ) := ⟨_, rfl⟩
  have hΛ2 : (2 : ℝ) ≤ Λ := by
    rw [hΛ_def, hlamN_def, Nat.cast_max]; exact le_max_left _ _
  have hΛpos : 0 < Λ := by linarith
  have hlamN : 0 < lamN := by
    have : (0 : ℝ) < lamN := hΛ_def ▸ hΛpos
    exact_mod_cast this
  have hΛbig : (32 * C₁ / κ) ^ 2 ≤ Λ := by
    rw [hΛ_def, hlamN_def, Nat.cast_max]
    exact (Nat.le_ceil _).trans (le_max_right _ _)
  have hsqrtΛ : 32 * C₁ / κ ≤ Real.sqrt Λ := Real.le_sqrt_of_sq_le hΛbig
  have hsqrtΛpos : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛpos
  have hcoef : 2 * C₁ / Real.sqrt Λ ≤ κ / 16 := by
    rw [div_le_iff₀ hsqrtΛpos]
    have := (div_le_iff₀ hκ).mp hsqrtΛ
    linarith
  -- the attachment exponent and final rate
  obtain ⟨c', hc'_def⟩ : ∃ c' : ℝ, c' = min (g / 4) (a / (8 * Λ)) := ⟨_, rfl⟩
  have hc' : 0 < c' := by rw [hc'_def]; exact lt_min (by positivity) (by positivity)
  have hc'g : c' ≤ g / 4 := by rw [hc'_def]; exact min_le_left _ _
  have hc'a : c' ≤ a / (8 * Λ) := by rw [hc'_def]; exact min_le_right _ _
  obtain ⟨Matt, hMatt⟩ := hattach (1 / 8) (by norm_num)
  -- eventual facts along the contact sequence
  have hev (R : ℝ) := s06_eventually_ge_of_strictMono hN R
  have hratio : ∀ᶠ j in atTop,
      3 * g / 4 < Real.log (B (N j)) / (N j : ℝ) - Real.log (Cn (N j)) / (N j : ℝ) := by
    have hlim := hBN.sub hCN
    have hval : -(1 - ξ * Qp) * Real.log 2 - -(1 - ξ * Qa) * Real.log 2 = g := by
      rw [hg_def]; ring
    rw [hval] at hlim
    exact hlim.eventually (eventually_gt_nhds (by linarith))
  have hkey : ∀ᶠ j in atTop,
      Real.log (b (N j)) / (N j : ℝ) ≤ Real.log (B (N j)) / (N j : ℝ) - c' / 2 := by
    filter_upwards [hratio, hev (Λ ^ 2 + 1), hev (2 * Λ), hev (Λ * (m₀ + 1)),
      hev (2 * C₀), hev (16 * C₁ / κ), hev (1024 * Cc * Real.log 16 / κ ^ 2),
      hev (Real.log (7 / 2) / c'), hev (4 * (1 + τ * Λ) / (3 * τ)), hev (Λ * (Matt + 1)),
      hev (8 * Cq ^ 2 / c' ^ 2 + 1)] with j hj hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10
    have hlowj := hlow j
    generalize hnj : N j = n at hj hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hlowj ⊢
    have hnpos : 0 < (n : ℝ) := by nlinarith
    have hn1N : 1 ≤ n := by
      have : (1 : ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = n / lamN := ⟨_, rfl⟩
    obtain ⟨hmle, hmge⟩ := s06_floor_div_bounds n lamN hlamN
    rw [← hm_def, ← hΛ_def] at hmle hmge
    obtain ⟨hmhalf, hm1⟩ := s06_aux_half hΛpos hn2 hmge
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    -- depth constraints of SV-06.12 and of Lemma 5.5
    have hm₀ : m₀ ≤ m := by
      have h1 : (m₀ : ℝ) + 1 ≤ (n : ℝ) / Λ := by rw [le_div_iff₀ hΛpos]; linarith
      exact_mod_cast (show (m₀ : ℝ) ≤ m by linarith)
    have hmMatt : Matt ≤ m := by
      have h1 : (Matt : ℝ) + 1 ≤ (n : ℝ) / Λ := by rw [le_div_iff₀ hΛpos]; linarith
      exact_mod_cast (show (Matt : ℝ) ≤ m by linarith)
    have hmn : m ≤ n := by rw [hm_def]; exact Nat.div_le_self n lamN
    have hmC₀ : m + C₀ ≤ n := by
      have h1 : (n : ℝ) / Λ ≤ (n : ℝ) / 2 := div_le_div_of_nonneg_left hnpos.le (by norm_num) hΛ2
      exact_mod_cast (show (m : ℝ) + C₀ ≤ n by linarith)
    -- the selected deterministic datum (SV-06.12), chosen before `λ`
    obtain ⟨t, hadm, hlowt⟩ := hlowj m hm₀ hmC₀
    have hCn := hC n
    have hFpos (ω : Ω) : 0 < F t n m Λ ω := by linarith [hF2 t n m Λ ω]
    have hYmeas : Measurable (fun ω => Real.log (F t n m Λ ω / Cn n)) :=
      Real.measurable_log.comp ((hFm t n m Λ).div_const _)
    -- SV-06.13 at this datum
    have hLsq : 0 < Cc * ((n : ℝ) + 1 + Λ ^ 2) := by positivity
    have hL : 0 < Real.sqrt (Cc * ((n : ℝ) + 1 + Λ ^ 2)) := Real.sqrt_pos.mpr hLsq
    have hL2' : Real.sqrt (Cc * ((n : ℝ) + 1 + Λ ^ 2)) ^ 2 = Cc * ((n : ℝ) + 1 + Λ ^ 2) :=
      Real.sq_sqrt hLsq.le
    have htail : ∀ u : ℝ, 0 < u →
        P.real {ω | u < |Real.log (F t n m Λ ω / Cn n) -
          ∫ x, Real.log (F t n m Λ x / Cn n) ∂P|} ≤
        2 * Real.exp (-u ^ 2 / (2 * Real.sqrt (Cc * ((n : ℝ) + 1 + Λ ^ 2)) ^ 2)) := by
      intro u hu
      rw [hL2']
      exact hconc t n m Λ hadm hmn (by linarith) u hu
    have hrare : Real.exp (-c₀ * (m : ℝ)) ≤
        P.real {ω | Real.log (F t n m Λ ω / Cn n) ≤ Real.log 4 + Λ * ε * (m : ℝ)} := by
      have h := hlowt Λ (by linarith)
      convert h using 2
      ext ω
      simp only [mem_setOf_eq]
      rw [show Real.log 4 + Λ * ε * (m : ℝ) = Real.log (4 * Real.exp (Λ * ε * m)) by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]]
      rw [Real.log_le_log_iff (div_pos (hFpos ω) hCn) (by positivity), div_le_iff₀ hCn]
      constructor <;> intro h <;> linarith
    have hEY := hmean n m Λ ε _ (fun ω => Real.log (F t n m Λ ω / Cn n)) (hFi t n m Λ hadm) hL
      hL2'.le htail hrare
    have hEYb : ∫ x, Real.log (F t n m Λ x / Cn n) ∂P ≤ κ * n / 8 + C₁ :=
      hEY.trans (s06_aux_mean hΛ2 hn1 hm0 hmle hC₁ hcoef hε hεκ)
    -- upper deviation: `log (F/Cₙ) ≤ κ n / 4` with probability at least `7/8`
    have hE1m : MeasurableSet {ω | Real.log (F t n m Λ ω / Cn n) ≤ κ * n / 4} :=
      measurableSet_le hYmeas measurable_const
    have hE1c : P.real {ω | Real.log (F t n m Λ ω / Cn n) ≤ κ * n / 4}ᶜ ≤ 1 / 8 := by
      have hu : 0 < κ * n / 16 := by positivity
      have hC1n : C₁ ≤ κ * n / 16 := by
        have := (div_le_iff₀ hκ).mp hn5; linarith
      have hsub : {ω | Real.log (F t n m Λ ω / Cn n) ≤ κ * n / 4}ᶜ ⊆
          {ω | κ * n / 16 < |Real.log (F t n m Λ ω / Cn n) -
            ∫ x, Real.log (F t n m Λ x / Cn n) ∂P|} := by
        intro ω hω
        simp only [mem_compl_iff, mem_setOf_eq, not_le] at hω
        simp only [mem_setOf_eq]
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      have hbound := (measureReal_mono hsub).trans (htail _ hu)
      rw [hL2'] at hbound
      have hexp := s06_aux_tail hκ hCc hn1 hn6
      linarith
    -- attachment events at the two deterministic centers
    obtain ⟨E0, hE0m, hE0p, hE0⟩ := hMatt m n hmMatt hmn t hadm 0
    obtain ⟨E1, hE1m', hE1p, hE1⟩ := hMatt m n hmMatt hmn t hadm 1
    have hgood : 5 / 8 ≤
        P.real ({ω | Real.log (F t n m Λ ω / Cn n) ≤ κ * n / 4} ∩ E0 ∩ E1) := by
      have h := s06_measureReal_inter3_ge (P := P) hE1m hE0m hE1m'
      have h0 := s06_measureReal_compl_le hE0m hE0p
      have h1 := s06_measureReal_compl_le hE1m' hE1p
      linarith
    have hlogBC : 3 * g / 4 * n < Real.log (B n) - Real.log (Cn n) := by
      have h := (lt_div_iff₀ hnpos).mp (show 3 * g / 4 <
          (Real.log (B n) - Real.log (Cn n)) / n by rw [sub_div]; exact hj)
      linarith
    have he27 : Real.exp (-c' * n) ≤ 2 / 7 := by
      have hc'n : Real.log (7 / 2) ≤ c' * n := by
        have := (div_le_iff₀ hc').mp hn7; linarith
      calc Real.exp (-c' * n) ≤ Real.exp (-Real.log (7 / 2)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = 2 / 7 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    -- on the good event the two deterministic centers are exponentially close
    have hclose : {ω | Real.log (F t n m Λ ω / Cn n) ≤ κ * n / 4} ∩ E0 ∩ E1 ⊆
        {ω | (Dist n (center t 0) (center t 1) ω).toReal ≤ B n * Real.exp (-c' * n)} := by
      rintro ω ⟨⟨hω1, hω0⟩, hω1'⟩
      simp only [mem_setOf_eq] at hω1 ⊢
      have hFC : F t n m Λ ω / Cn n ≤ Real.exp (κ * n / 4) := by
        have := Real.exp_le_exp.mpr hω1
        rwa [Real.exp_log (div_pos (hFpos ω) hCn)] at this
      have hF2' := hF2 t n m Λ ω
      -- the second assertion of SV-06.14
      have hlogF : Real.log ((F t n m Λ ω + Cn n) / Cn n) ≤ 1 + τ * n / 4 := by
        have h32 : (F t n m Λ ω + Cn n) / Cn n ≤ 3 / 2 * (F t n m Λ ω / Cn n) := by
          rw [add_div, div_self hCn.ne']
          have : 2 ≤ F t n m Λ ω / Cn n := by rw [le_div_iff₀ hCn]; linarith
          linarith
        have hpos : 0 < (F t n m Λ ω + Cn n) / Cn n := by
          have := hFpos ω; positivity
        have hl32 : Real.log (3 / 2) ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
          linarith
        have hκn : κ * n / 4 ≤ τ * n / 4 := by
          have := mul_le_mul_of_nonneg_right hκτ hnpos.le; linarith
        calc Real.log ((F t n m Λ ω + Cn n) / Cn n)
            ≤ Real.log (3 / 2 * Real.exp (κ * n / 4)) :=
              Real.log_le_log hpos (h32.trans (mul_le_mul_of_nonneg_left hFC (by norm_num)))
          _ = Real.log (3 / 2) + κ * n / 4 := by
              rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
          _ ≤ 1 + τ * n / 4 := by linarith
      have hpen := s06_aux_pen hτ hΛpos hmge hn8 hlogF
      obtain ⟨x, hx, hD01⟩ := hext t n m Λ ω hadm (by linarith) (by positivity) hpen
      -- attachment of both section points (Lemma 5.5 with `u = 2τm`)
      have hexpo := s06_aux_attach hΛpos hnpos hε₁s hτs hmhalf hm0 hc'a ha
      have hatt (i : Fin 2) (hEi : ∀ x ∈ target t i, ∀ u : ℝ, 0 ≤ u →
          Zb m n (center t i) x ω ≤ u → Dist n x (center t i) ω ≤
            ENNReal.ofReal (B n * Real.exp (-(a - ε₁) * m + ξ * u))) :
          Dist n (x i) (center t i) ω ≤
            ENNReal.ofReal (B n * Real.exp (-c' * n) * Real.exp (-c' * n)) := by
        refine (hEi (x i) (hx i).1 (2 * τ * m) (by positivity) (hx i).2).trans
          (ENNReal.ofReal_le_ofReal ?_)
        rw [mul_assoc (B n), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexpo) (hB n).le
      have hA0 := hatt 0 (by rw [ha_def]; exact hE0 ω hω0)
      have hA1 := hatt 1 (by rw [ha_def]; exact hE1 ω hω1')
      -- the network path between the two section points
      have hFle : F t n m Λ ω ≤ Cn n * Real.exp (κ * n / 4) := by
        have h := (div_le_iff₀ hCn).mp hFC
        rwa [mul_comm] at h
      have hFB := s06_aux_FB hCn (hB n) hnpos hκg hFle hlogBC
      have hgc : Real.exp (-(g / 2) * n) ≤ Real.exp (-c' * n) * Real.exp (-c' * n) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right hc'g hnpos.le
        linarith
      have hmid : F t n m Λ ω + Cn n ≤
          3 / 2 * (B n * Real.exp (-c' * n) * Real.exp (-c' * n)) := by
        have h1 := mul_le_mul_of_nonneg_left hgc (hB n).le
        rw [← mul_assoc] at h1
        linarith
      have htot : Dist n (center t 0) (center t 1) ω ≤
          ENNReal.ofReal (B n * Real.exp (-c' * n)) := by
        have hsum : Dist n (center t 0) (center t 1) ω ≤
            Dist n (x 0) (center t 0) ω + Dist n (x 0) (x 1) ω +
              Dist n (x 1) (center t 1) ω := by
          calc Dist n (center t 0) (center t 1) ω
              ≤ Dist n (center t 0) (x 0) ω + Dist n (x 0) (center t 1) ω := htri _ _ _ _ _
            _ ≤ Dist n (center t 0) (x 0) ω +
                (Dist n (x 0) (x 1) ω + Dist n (x 1) (center t 1) ω) :=
                add_le_add le_rfl (htri _ _ _ _ _)
            _ = _ := by rw [hsymm n (center t 0) (x 0), add_assoc]
        refine hsum.trans ?_
        have hBe : 0 ≤ B n * Real.exp (-c' * n) := by have := hB n; positivity
        have hBee : 0 ≤ B n * Real.exp (-c' * n) * Real.exp (-c' * n) :=
          mul_nonneg hBe (Real.exp_pos _).le
        have hfin : B n * Real.exp (-c' * n) * Real.exp (-c' * n) ≤
            B n * Real.exp (-c' * n) * (2 / 7) := mul_le_mul_of_nonneg_left he27 hBe
        calc Dist n (x 0) (center t 0) ω + Dist n (x 0) (x 1) ω + Dist n (x 1) (center t 1) ω
            ≤ ENNReal.ofReal (B n * Real.exp (-c' * n) * Real.exp (-c' * n)) +
                ENNReal.ofReal (3 / 2 * (B n * Real.exp (-c' * n) * Real.exp (-c' * n))) +
                ENNReal.ofReal (B n * Real.exp (-c' * n) * Real.exp (-c' * n)) :=
              add_le_add (add_le_add hA0 (hD01.trans (ENNReal.ofReal_le_ofReal hmid))) hA1
          _ = ENNReal.ofReal (B n * Real.exp (-c' * n) * Real.exp (-c' * n) +
                3 / 2 * (B n * Real.exp (-c' * n) * Real.exp (-c' * n)) +
                B n * Real.exp (-c' * n) * Real.exp (-c' * n)) := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_add (by positivity) (by positivity)]
          _ ≤ ENNReal.ofReal (B n * Real.exp (-c' * n)) :=
              ENNReal.ofReal_le_ofReal (by linarith)
      have hRnn : 0 ≤ B n * Real.exp (-c' * n) := by have := hB n; positivity
      calc (Dist n (center t 0) (center t 1) ω).toReal
          ≤ (ENNReal.ofReal (B n * Real.exp (-c' * n))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
        _ = B n * Real.exp (-c' * n) := ENNReal.toReal_ofReal hRnn
    -- SV-06.16: the lower median of the selected center distance
    have hquant : LQGMetric.lowerQuantile
        (P.map fun ω => (Dist n (center t 0) (center t 1) ω).toReal) (1 / 2) ≤
          B n * Real.exp (-c' * n) := by
      apply (LQGMetric.le_measure_Iic_iff_lowerQuantile_le (by norm_num)
        (by rw [one_div]; exact ENNReal.inv_lt_one.mpr (by norm_num))).mp
      rw [Measure.map_apply (hDm n m t hn1N hadm) measurableSet_Iic]
      have hP : (5 / 8 : ℝ) ≤ P.real ((fun ω => (Dist n (center t 0) (center t 1) ω).toReal) ⁻¹'
          Iic (B n * Real.exp (-c' * n))) := hgood.trans (measureReal_mono hclose)
      have hP' : ENNReal.ofReal (5 / 8) ≤
          P ((fun ω => (Dist n (center t 0) (center t 1) ω).toReal) ⁻¹'
            Iic (B n * Real.exp (-c' * n))) := by
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal hP
      exact s06_half_le_ofReal_five_eighths.trans hP'
    obtain ⟨hMpos, hMcmp⟩ := hmedq n m t hn1N hadm
    have hlogM : Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => (Dist n (center t 0) (center t 1) ω).toReal) (1 / 2)) ≤
          Real.log (B n) - c' * n := by
      have h := Real.log_le_log hMpos hquant
      rw [Real.log_mul (hB n).ne' (Real.exp_pos _).ne', Real.log_exp] at h
      linarith
    have hCq := s06_aux_sqrt hc' hn10 ((abs_nonneg _).trans hMcmp)
    have hfin : Real.log (b n) ≤ Real.log (B n) - c' / 2 * n := by
      have := (abs_le.mp hMcmp).1
      linarith
    rw [div_sub' hnpos.ne', div_le_div_iff_of_pos_right hnpos]
    linarith
  have hlim := le_of_tendsto_of_tendsto hbN (hBN.sub_const (c' / 2)) hkey
  linarith

end PositiveQMetric

#print axioms PositiveQMetric.s06_no_exponent_gap
