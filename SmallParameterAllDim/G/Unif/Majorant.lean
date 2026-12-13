import SmallParameterAllDim.G.Unif.Scale
import HigherDimLQGContinuity.Concentration.Confine

/-!
# G §3.2, the geodesic-energy majorant (packet PG-MJ of `planning/PLAN-G.md`)

G (3.11)–(3.15) and the finiteness/uniformity of `E e^U` ((3.19)) for every `d ≥ 2`, from the unit-scale input
`UnitScaleInput` (packet PG-IN) through the uniform moments of PG-SC (`G/Unif/Scale.lean`). No entropy argument: (3.19)
is Hölder against finitely many fixed-order moments.

For a continuous metric `ρ` put (all real numbers `≥ 1`)
* `mjA β ρ = 1 ∨ A`, `A = holderGrowth β ρ` (G (3.4));
* `mjI ρ = 1 ∨ I⁻¹`, `I = crossDecay ρ` (G (3.5));
* `mjJ ρ = 1 ∨ L⁻¹`, `L = ρ(∂B_{1/2}, ∂B_1)` (replaces G's `e^{-F}`: a geodesic `0 → e₁` crosses this annulus, so
  `ρ(0, e₁) ≥ L`);
* `W = mjA · mjI · mjJ`, confinement radius `S = confR W = 24 W⁴`, ball constant `B = ballC W = 2 S² W`, majorant
  `U = 1 + (log B + 1)/β + log (2 + S)` (G (3.11)/(3.15) in the shape consumed by HigherDimLQGContinuity's
  `PairingFrame.bessel`).

Deterministic part (`range_subset_and_pathMeasure_le`): if `A < ∞`, `I > 0`, `L > 0`, every constant-speed geodesic
`η : 0 → e₁` stays in `B̄_S` (G (3.13): if it reaches radius `R ≥ 2^{n+3}` it crosses the annulus of `L_n`, so
`I 2^{n/4} ≤ L_n ≤ ρ(0, e₁) ≤ A`, whence `R < 16 (ρ(0,e₁)/I)⁴`) and `ν_η(B̄_r(z)) ≤ B r^β` for `0 < r ≤ 1/2` (G (3.14):
first/last visits plus the Hölder bound `ρ(x, y) ≤ S² A |x - y|^β` on `B̄_S`, read off `A` at the dyadic scale above `S`).

Probabilistic part: `E W^k ≤ E mjA^{3k} + E mjI^{3k} + E mjJ^{3k}` (`(abc)^k ≤ max(a,b,c)^{3k}`), each bounded uniformly for
small `ξ` by `uniform_scale_moments_of_input` and the input's crossing moments; `e^U ≤ c_β W^{9/β + 4}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)

variable {d : ℕ}

/-! ## The random quantities -/

/-- `1 ∨ A`, `A = holderGrowth β ρ` (G (3.4)), as a real number. -/
def mjA (β : ℝ) (ρ : ContMetric d) : ℝ := max 1 (holderGrowth β ρ).toReal

/-- `1 ∨ I⁻¹`, `I = crossDecay ρ` (G (3.5)), as a real number. -/
def mjI (ρ : ContMetric d) : ℝ := max 1 ((crossDecay ρ)⁻¹).toReal

/-- `1 ∨ L⁻¹`, `L = ρ(∂B_{1/2}, ∂B_1)`, as a real number. -/
def mjJ (ρ : ContMetric d) : ℝ := max 1 ((acrossDist ρ 0 (1 / 2) 1)⁻¹).toReal

/-- The combined variable `W = (1 ∨ A)(1 ∨ I⁻¹)(1 ∨ L⁻¹)`. -/
def mjW (β : ℝ) (ρ : ContMetric d) : ℝ := mjA β ρ * mjI ρ * mjJ ρ

/-- The confinement radius `S = 24 W⁴` (G (3.13)). -/
def confR (w : ℝ) : ℝ := 24 * w ^ 4

/-- The ball constant `B = 2 S² W` (G (3.14)). -/
def ballC (w : ℝ) : ℝ := 2 * confR w ^ 2 * w

/-- The majorant `U = 1 + (log B + 1)/β + log (2 + S)` (G (3.11), (3.15)). -/
def mjU (β w : ℝ) : ℝ := 1 + (Real.log (ballC w) + 1) / β + Real.log (2 + confR w)

/-- The good event: `A < ∞`, `I > 0`, `L > 0`. -/
def MjGood (β : ℝ) (ρ : ContMetric d) : Prop :=
  holderGrowth β ρ ≠ ⊤ ∧ crossDecay ρ ≠ 0 ∧ acrossDist ρ 0 (1 / 2) 1 ≠ 0

theorem one_le_mjA (β : ℝ) (ρ : ContMetric d) : 1 ≤ mjA β ρ := le_max_left _ _
theorem one_le_mjI (ρ : ContMetric d) : 1 ≤ mjI ρ := le_max_left _ _
theorem one_le_mjJ (ρ : ContMetric d) : 1 ≤ mjJ ρ := le_max_left _ _

theorem one_le_mjW (β : ℝ) (ρ : ContMetric d) : 1 ≤ mjW β ρ := by
  have h1 := one_le_mjA β ρ
  have h2 := one_le_mjI ρ
  have h3 := one_le_mjJ ρ
  unfold mjW
  have : 1 ≤ mjA β ρ * mjI ρ := one_le_mul_of_one_le_of_one_le h1 h2
  exact one_le_mul_of_one_le_of_one_le this h3

theorem one_le_confR {w : ℝ} (hw : 1 ≤ w) : 1 ≤ confR w := by
  unfold confR
  have : 1 ≤ w ^ 4 := one_le_pow₀ hw
  linarith

theorem one_le_ballC {w : ℝ} (hw : 1 ≤ w) : 1 ≤ ballC w := by
  unfold ballC
  have h1 := one_le_confR hw
  have : 1 ≤ confR w ^ 2 := one_le_pow₀ h1
  nlinarith

theorem ballC_eq (w : ℝ) : ballC w = 1152 * w ^ 9 := by
  unfold ballC confR; ring

/-! ## Deterministic geometry -/

/-- A constant-speed geodesic from `0` that reaches radius `b ≥ a ≥ 0` crosses `∂B_a → ∂B_b`, so the crossing distance
is at most `ρ(0, w)`. -/
theorem acrossDist_le_of_isConstSpeedGeod {ρ : ContMetric d} {w : Rd d} {η : C(unitInterval, Rd d)}
    (hη : IsConstSpeedGeod ρ 0 w η) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {t : unitInterval}
    (ht : b ≤ ‖η t‖) : acrossDist ρ 0 a b ≤ ENNReal.ofReal (ρ.1 (0, w)) := by
  have h0 : ‖η 0‖ ≤ a := by rw [hη.1, norm_zero]; exact ha
  obtain ⟨s₁, hs₁⟩ := n4_exists_norm_eq_of η h0 (hab.trans ht)
  have h0' : ‖η 0‖ ≤ b := h0.trans hab
  obtain ⟨s₂, hs₂⟩ := n4_exists_norm_eq_of η h0' ht
  unfold acrossDist
  refine iInf₂_le_of_le (η s₁) (mem_sphere_zero_iff_norm.2 hs₁)
    (iInf₂_le_of_le (η s₂) (mem_sphere_zero_iff_norm.2 hs₂) ?_)
  exact ENNReal.ofReal_le_ofReal (apply_le_of_isConstSpeedGeod hη s₁ s₂)

/-- `ρ(0, e₁) ≤ A` (the `n = 0` term of `holderGrowth`). -/
theorem apply_le_holderGrowth (hd : 1 ≤ d) (β : ℝ) (ρ : ContMetric d) :
    ENNReal.ofReal (ρ.1 (0, e₁ d)) ≤ holderGrowth β ρ := by
  have h1 : ENNReal.ofReal (ρ.1 (0, e₁ d) / ‖(0 : Rd d) - e₁ d‖ ^ β) ≤
      holderConstRd ρ.1 (Metric.closedBall 0 (2 ^ (0 + 2))) β := by
    refine ofReal_div_le_holderConstRd ρ.1 ?_ ?_ (p2_zero_ne_e₁ hd)
    · exact Metric.mem_closedBall_self (by positivity)
    · rw [mem_closedBall_zero_iff, HigherDimLFPP.norm_e₁ (by omega)]; norm_num
  rw [zero_sub, norm_neg, HigherDimLFPP.norm_e₁ (by omega), Real.one_rpow, div_one] at h1
  refine h1.trans (le_max_of_le_right (le_iSup_of_le 0 ?_))
  simp

/-- The Hölder bound on `B̄_S` read off `A` at the dyadic scale above `S`: `ρ(x, y) ≤ S² A |x - y|^β`. -/
theorem apply_le_of_holderGrowth {β : ℝ} {ρ : ContMetric d} (hA : holderGrowth β ρ ≠ ⊤) {S : ℝ} (hS : 1 ≤ S)
    {x y : Rd d} (hx : x ∈ Metric.closedBall (0 : Rd d) S) (hy : y ∈ Metric.closedBall (0 : Rd d) S) :
    ρ.1 (x, y) ≤ S ^ 2 * (holderGrowth β ρ).toReal * ‖x - y‖ ^ β := by
  by_cases hxy : x = y
  · subst hxy
    rw [ContMetric.apply_self]
    have := ENNReal.toReal_nonneg (a := holderGrowth β ρ)
    have : 0 ≤ ‖x - x‖ ^ β := Real.rpow_nonneg (norm_nonneg _) _
    positivity
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hS (by norm_num : (1 : ℝ) < 2)
  have hSle : S ≤ 2 ^ (n + 2) := by
    have : (2 : ℝ) ^ (n + 1) ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hx' : x ∈ Metric.closedBall (0 : Rd d) (2 ^ (n + 2)) := Metric.closedBall_subset_closedBall hSle hx
  have hy' : y ∈ Metric.closedBall (0 : Rd d) (2 ^ (n + 2)) := Metric.closedBall_subset_closedBall hSle hy
  have h1 := ofReal_div_le_holderConstRd (β := β) ρ.1 hx' hy' hxy
  have h2 : (2 : ℝ≥0∞)⁻¹ ^ (2 * n) * holderConstRd ρ.1 (Metric.closedBall 0 (2 ^ (n + 2))) β ≤
      holderGrowth β ρ := le_max_of_le_right (le_iSup_of_le n le_rfl)
  have h3 : holderConstRd ρ.1 (Metric.closedBall 0 (2 ^ (n + 2))) β ≤ 2 ^ (2 * n) * holderGrowth β ρ := by
    calc holderConstRd ρ.1 (Metric.closedBall 0 (2 ^ (n + 2))) β
        = 2 ^ (2 * n) * ((2 : ℝ≥0∞)⁻¹ ^ (2 * n) *
            holderConstRd ρ.1 (Metric.closedBall 0 (2 ^ (n + 2))) β) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
      _ ≤ 2 ^ (2 * n) * holderGrowth β ρ := by gcongr
  have h4 : ENNReal.ofReal (ρ.1 (x, y) / ‖x - y‖ ^ β) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * n) * (holderGrowth β ρ).toReal) := by
    refine (h1.trans h3).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hA, ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have hpos : 0 < ‖x - y‖ ^ β := Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy)) _
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
  rw [div_le_iff₀ hpos] at h5
  have h6 : (2 : ℝ) ^ (2 * n) ≤ S ^ 2 := by
    rw [pow_mul']
    exact pow_le_pow_left₀ (by positivity) hn1 2
  calc ρ.1 (x, y) ≤ (2 : ℝ) ^ (2 * n) * (holderGrowth β ρ).toReal * ‖x - y‖ ^ β := h5
    _ ≤ S ^ 2 * (holderGrowth β ρ).toReal * ‖x - y‖ ^ β := by gcongr

/-- **G (3.13), confinement**: if `I > 0`, every constant-speed geodesic `0 → e₁` stays in
`B̄(0, 8 ∨ 16 (ρ(0, e₁) I⁻¹)⁴)`. -/
theorem norm_le_of_crossDecay {ρ : ContMetric d} (hI : crossDecay ρ ≠ 0)
    {η : C(unitInterval, Rd d)} (hη : IsConstSpeedGeod ρ 0 (e₁ d) η) (t : unitInterval) :
    ‖η t‖ ≤ max 8 (16 * (ρ.1 (0, e₁ d) * ((crossDecay ρ)⁻¹).toReal) ^ 4) := by
  set L := ρ.1 (0, e₁ d) with hLdef
  have hL0 : 0 ≤ L := ContMetric.nonneg _ _ _
  have hItop : crossDecay ρ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  set I' := (crossDecay ρ).toReal with hI'
  have hI'pos : 0 < I' := ENNReal.toReal_pos hI hItop
  rw [ENNReal.toReal_inv, ← hI']
  by_contra hcon
  push Not at hcon
  obtain ⟨h8, h16⟩ := max_lt_iff.1 hcon
  set R := ‖η t‖ with hR
  obtain ⟨n₀, hn1, hn2⟩ := exists_nat_pow_near (by linarith : (1 : ℝ) ≤ R) (by norm_num : (1 : ℝ) < 2)
  have hn₀ : 3 ≤ n₀ := by
    by_contra h
    push Not at h
    have : (2 : ℝ) ^ (n₀ + 1) ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this
    linarith
  obtain ⟨n, rfl⟩ : ∃ n, n₀ = n + 3 := ⟨n₀ - 3, by omega⟩
  have hcross : acrossDist ρ 0 (2 ^ (n + 2)) (2 ^ (n + 3)) ≤ ENNReal.ofReal L :=
    acrossDist_le_of_isConstSpeedGeod hη (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega)) hn1
  have hIle : crossDecay ρ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) / 4) * L) := by
    refine (min_le_right _ _).trans ((iInf_le _ n).trans ?_)
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
  have hI'le : I' ≤ (2 : ℝ) ^ (-(n : ℝ) / 4) * L :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hIle
  have hq : (2 : ℝ) ^ ((n : ℝ) / 4) * (2 : ℝ) ^ (-(n : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf; simp
  have hstep : (2 : ℝ) ^ ((n : ℝ) / 4) ≤ L * I'⁻¹ := by
    rw [le_mul_inv_iff₀ hI'pos]
    calc (2 : ℝ) ^ ((n : ℝ) / 4) * I' ≤ (2 : ℝ) ^ ((n : ℝ) / 4) * ((2 : ℝ) ^ (-(n : ℝ) / 4) * L) := by
          gcongr
      _ = L := by rw [← mul_assoc, hq, one_mul]
  have hpow : (2 : ℝ) ^ n ≤ (L * I'⁻¹) ^ 4 := by
    have h4 : ((2 : ℝ) ^ ((n : ℝ) / 4)) ^ 4 = 2 ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h4]
    exact pow_le_pow_left₀ (by positivity) hstep 4
  have : (2 : ℝ) ^ (n + 3 + 1) = 16 * 2 ^ n := by ring
  linarith

/-- **G (3.13)–(3.14)**, deterministic form: on the good event every constant-speed geodesic `0 → e₁` stays in
`B̄_S`, `S = confR W`, and its path measure satisfies `ν(B̄_r(z)) ≤ B r^β` for `0 < r ≤ 1/2`, `B = ballC W`. -/
theorem range_subset_and_pathMeasure_le (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {ρ : ContMetric d}
    (hg : MjGood β ρ) {η : C(unitInterval, Rd d)} (hη : IsConstSpeedGeod ρ 0 (e₁ d) η) :
    range η ⊆ Metric.closedBall (0 : Rd d) (confR (mjW β ρ)) ∧
      ∀ z : Rd d, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
        (pathMeasure η (Metric.closedBall z r)).toReal ≤ ballC (mjW β ρ) * r ^ β := by
  obtain ⟨hA, hI, hL⟩ := hg
  set L := ρ.1 (0, e₁ d) with hLdef
  have hLpos : 0 < L := ρ.apply_pos (p2_zero_ne_e₁ hd)
  have hW1 := one_le_mjW β ρ
  set W := mjW β ρ with hWdef
  -- `L ≤ mjA`
  have hLA : L ≤ mjA β ρ :=
    ((ENNReal.ofReal_le_iff_le_toReal hA).1 (apply_le_holderGrowth hd β ρ)).trans (le_max_right _ _)
  have hAI : mjA β ρ * mjI ρ ≤ W := by
    rw [hWdef, mjW]
    have : 0 ≤ mjA β ρ * mjI ρ := by
      have := one_le_mjA β ρ; have := one_le_mjI ρ; positivity
    exact le_mul_of_one_le_right this (one_le_mjJ ρ)
  have hrange : range η ⊆ Metric.closedBall (0 : Rd d) (confR W) := by
    rintro _ ⟨t, rfl⟩
    rw [mem_closedBall_zero_iff]
    refine (norm_le_of_crossDecay hI hη t).trans (max_le ?_ ?_)
    · have : 1 ≤ W ^ 4 := one_le_pow₀ hW1
      unfold confR; linarith
    · have h1 : L * ((crossDecay ρ)⁻¹).toReal ≤ W :=
        (mul_le_mul hLA (le_max_right _ _) ENNReal.toReal_nonneg (by linarith [one_le_mjA β ρ])).trans hAI
      have h2 : (L * ((crossDecay ρ)⁻¹).toReal) ^ 4 ≤ W ^ 4 :=
        pow_le_pow_left₀ (by positivity) h1 4
      have h3 : (ρ.1 (0, e₁ d) * ((crossDecay ρ)⁻¹).toReal) ^ 4 ≤ W ^ 4 := h2
      have h4 : 0 ≤ W ^ 4 := by positivity
      unfold confR; linarith
  refine ⟨hrange, fun z r hr hr2 => ?_⟩
  have hS1 : 1 ≤ confR W := one_le_confR hW1
  set S := confR W with hSdef
  set A' := (holderGrowth β ρ).toReal with hA'
  have hA'0 : 0 ≤ A' := ENNReal.toReal_nonneg
  have hHol : ∀ x ∈ Metric.closedBall (0 : Rd d) S, ∀ y ∈ Metric.closedBall (0 : Rd d) S, ‖x - y‖ ≤ 1 →
      ρ.1 (x, y) ≤ (S ^ 2 * A') * ‖x - y‖ ^ β := fun x hx y hy _ =>
    apply_le_of_holderGrowth hA hS1 hx hy
  have h1 := pathMeasure_closedBall_le_of_isConstSpeedGeod hη hLpos hrange (by positivity) hβ0.le hHol z hr hr2
  -- `1/L ≤ mjJ`
  have hLtop : acrossDist ρ 0 (1 / 2) 1 ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (acrossDist_le_of_isConstSpeedGeod hη (by norm_num) (by norm_num) (t := 1) ?_)
    rw [hη.2.1, HigherDimLFPP.norm_e₁ (by omega)]
  have hLJ : L⁻¹ ≤ mjJ ρ := by
    have hle : acrossDist ρ 0 (1 / 2) 1 ≤ ENNReal.ofReal L :=
      acrossDist_le_of_isConstSpeedGeod hη (by norm_num) (by norm_num) (t := 1)
        (by rw [hη.2.1, HigherDimLFPP.norm_e₁ (by omega)])
    have hpos : 0 < (acrossDist ρ 0 (1 / 2) 1).toReal := ENNReal.toReal_pos hL hLtop
    have hle' : (acrossDist ρ 0 (1 / 2) 1).toReal ≤ L := ENNReal.toReal_le_of_le_ofReal hLpos.le hle
    refine le_trans ?_ (le_max_right _ _)
    rw [ENNReal.toReal_inv]
    exact inv_anti₀ hpos hle'
  have h2β : (2 * r) ^ β ≤ 2 * r ^ β := by
    rw [Real.mul_rpow (by norm_num) hr.le]
    have : (2 : ℝ) ^ β ≤ 2 := by
      calc (2 : ℝ) ^ β ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hAW : A' * mjJ ρ ≤ W := by
    have h1 : A' ≤ mjA β ρ := le_max_right _ _
    have h2 : mjA β ρ ≤ mjA β ρ * mjI ρ := le_mul_of_one_le_right (by linarith [one_le_mjA β ρ]) (one_le_mjI ρ)
    rw [hWdef, mjW]
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (by linarith [one_le_mjJ ρ])
  have hrβ : 0 ≤ r ^ β := by positivity
  calc (pathMeasure η (Metric.closedBall z r)).toReal ≤ S ^ 2 * A' * (2 * r) ^ β / L := h1
    _ = S ^ 2 * A' * (2 * r) ^ β * L⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ S ^ 2 * A' * (2 * r ^ β) * mjJ ρ := by gcongr
    _ = 2 * S ^ 2 * (A' * mjJ ρ) * r ^ β := by ring
    _ ≤ 2 * S ^ 2 * W * r ^ β := by gcongr
    _ = ballC W * r ^ β := by rw [ballC]

/-! ## Elementary inequalities -/

theorem ofReal_max_one_toReal_rpow_le (X : ℝ≥0∞) {q : ℝ} (hq : 0 ≤ q) :
    ENNReal.ofReal ((max 1 X.toReal) ^ q) ≤ 1 + X ^ q := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq, ENNReal.ofReal_max, ENNReal.ofReal_one]
  exact (ENNReal.rpow_le_rpow (max_le_max le_rfl ENNReal.ofReal_toReal_le) hq).trans (max_one_rpow_le X q)

/-- `(abc)^k ≤ a^{3k} + b^{3k} + c^{3k}` for `a, b, c ≥ 1`, `k ≥ 0` (through `max(a, b, c)^{3k}`). -/
theorem mul3_rpow_le {a b c k : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hk : 0 ≤ k) :
    (a * b * c) ^ k ≤ a ^ (3 * k) + b ^ (3 * k) + c ^ (3 * k) := by
  have hm1 : 1 ≤ max a (max b c) := ha.trans (le_max_left _ _)
  have h1 : a * b * c ≤ (max a (max b c)) ^ 3 := by
    have ham : a ≤ max a (max b c) := le_max_left _ _
    have hbm : b ≤ max a (max b c) := (le_max_left _ _).trans (le_max_right _ _)
    have hcm : c ≤ max a (max b c) := (le_max_right _ _).trans (le_max_right _ _)
    calc a * b * c ≤ max a (max b c) * max a (max b c) * max a (max b c) := by
          have : 0 ≤ a := by linarith
          have : 0 ≤ b := by linarith
          gcongr
      _ = (max a (max b c)) ^ 3 := by ring
  have h2 : (a * b * c) ^ k ≤ (max a (max b c)) ^ (3 * k) := by
    rw [Real.rpow_mul (by linarith)]
    norm_cast
    exact Real.rpow_le_rpow (by positivity) h1 hk
  have hA : 0 ≤ a ^ (3 * k) := Real.rpow_nonneg (by linarith) _
  have hB : 0 ≤ b ^ (3 * k) := Real.rpow_nonneg (by linarith) _
  have hC : 0 ≤ c ^ (3 * k) := Real.rpow_nonneg (by linarith) _
  refine h2.trans ?_
  rcases max_choice a (max b c) with h | h <;> rw [h]
  · linarith
  · rcases max_choice b c with h' | h' <;> rw [h'] <;> linarith

/-- `e^U ≤ c_β W^{9/β + 4}`. -/
def mjConst (β : ℝ) : ℝ := Real.exp 1 * Real.exp (1 / β) * 1152 ^ (1 / β) * 26

theorem mjConst_nonneg (β : ℝ) : 0 ≤ mjConst β := by
  unfold mjConst; positivity

theorem exp_mjU_le {β w : ℝ} (hβ : 0 < β) (hw : 1 ≤ w) :
    Real.exp (mjU β w) ≤ mjConst β * w ^ (9 / β + 4) := by
  have hw0 : 0 < w := by linarith
  have hB : 0 < ballC w := by linarith [one_le_ballC hw]
  have hS : 0 < 2 + confR w := by linarith [one_le_confR hw]
  have e1 : Real.exp (mjU β w) =
      Real.exp 1 * Real.exp (1 / β) * ballC w ^ (1 / β) * (2 + confR w) := by
    unfold mjU
    rw [Real.exp_add, Real.exp_add, Real.exp_log hS, Real.rpow_def_of_pos hB]
    have : (Real.log (ballC w) + 1) / β = Real.log (ballC w) * (1 / β) + 1 / β := by
      field_simp
    rw [this, Real.exp_add]
    ring
  have e2 : ballC w ^ (1 / β) = 1152 ^ (1 / β) * w ^ (9 / β) := by
    rw [ballC_eq, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast w 9,
      ← Real.rpow_mul hw0.le]
    congr 2
    push_cast
    ring
  have e3 : 2 + confR w ≤ 26 * w ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    unfold confR
    have : 1 ≤ w ^ 4 := one_le_pow₀ hw
    linarith
  rw [e1, e2]
  calc Real.exp 1 * Real.exp (1 / β) * (1152 ^ (1 / β) * w ^ (9 / β)) * (2 + confR w)
      ≤ Real.exp 1 * Real.exp (1 / β) * (1152 ^ (1 / β) * w ^ (9 / β)) * (26 * w ^ (4 : ℝ)) := by
        gcongr
    _ = mjConst β * w ^ (9 / β + 4) := by
        rw [Real.rpow_add hw0]
        unfold mjConst
        ring

theorem one_le_mjU {β w : ℝ} (hβ : 0 < β) (hw : 1 ≤ w) : 1 ≤ mjU β w := by
  unfold mjU
  have h1 : 0 ≤ Real.log (ballC w) := Real.log_nonneg (one_le_ballC hw)
  have h2 : 0 ≤ Real.log (2 + confR w) := Real.log_nonneg (by linarith [one_le_confR hw])
  have h3 : 0 ≤ (Real.log (ballC w) + 1) / β := by positivity
  linarith

/-! ## Measurability -/

theorem measurable_holderGrowth_rho {D : DistRd d → ContMetric d} (hD : Measurable D) (β : ℝ) :
    Measurable fun g => holderGrowth β (rho D g) := by
  unfold holderGrowth
  exact measurable_const.max (Measurable.iSup fun n => (measurable_holder_rho hD _ β).const_mul _)

theorem measurable_crossDecay_rho {D : DistRd d → ContMetric d} (hD : Measurable D) :
    Measurable fun g => crossDecay (rho D g) := by
  unfold crossDecay
  exact measurable_const.min (Measurable.iInf fun n => (measurable_acrossDist_rho hD _ _ _).const_mul _)

theorem measurable_mjW {D : DistRd d → ContMetric d} (hD : Measurable D) (β : ℝ) :
    Measurable fun g => mjW β (rho D g) := by
  unfold mjW mjA mjI mjJ
  exact ((measurable_const.max (measurable_holderGrowth_rho hD β).ennreal_toReal).mul
    (measurable_const.max (measurable_crossDecay_rho hD).inv.ennreal_toReal)).mul
    (measurable_const.max (measurable_acrossDist_rho hD _ _ _).inv.ennreal_toReal)

theorem measurable_confR : Measurable confR := by
  unfold confR; fun_prop

theorem measurable_mjU (β : ℝ) : Measurable (mjU β) := by
  unfold mjU ballC confR
  fun_prop

/-! ## Moments of `W` -/

theorem ofReal_mjW_rpow_le (β : ℝ) (ρ : ContMetric d) {k : ℝ} (hk : 0 ≤ k) :
    ENNReal.ofReal (mjW β ρ ^ k) ≤ ((1 + holderGrowth β ρ ^ (3 * k)) + (1 + (crossDecay ρ)⁻¹ ^ (3 * k))) +
      (1 + (acrossDist ρ 0 (1 / 2) 1)⁻¹ ^ (3 * k)) := by
  have h := mul3_rpow_le (one_le_mjA β ρ) (one_le_mjI ρ) (one_le_mjJ ρ) hk
  have hA : 0 ≤ mjA β ρ ^ (3 * k) := Real.rpow_nonneg (by linarith [one_le_mjA β ρ]) _
  have hB : 0 ≤ mjI ρ ^ (3 * k) := Real.rpow_nonneg (by linarith [one_le_mjI ρ]) _
  have hC : 0 ≤ mjJ ρ ^ (3 * k) := Real.rpow_nonneg (by linarith [one_le_mjJ ρ]) _
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_add (by positivity) hC, ENNReal.ofReal_add hA hB]
  have h3 : 0 ≤ 3 * k := by linarith
  gcongr
  · exact ofReal_max_one_toReal_rpow_le _ h3
  · exact ofReal_max_one_toReal_rpow_le _ h3
  · exact ofReal_max_one_toReal_rpow_le _ h3

theorem lintegral_one_add_le {μ : Measure (DistRd d)} [IsProbabilityMeasure μ] {X : DistRd d → ℝ≥0∞}
    {C : ℝ} (h : ∫⁻ g, X g ∂μ ≤ ENNReal.ofReal C) :
    ∫⁻ g, (1 + X g) ∂μ ≤ ENNReal.ofReal (1 + max C 0) := by
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    ENNReal.ofReal_add zero_le_one (le_max_right _ _), ENNReal.ofReal_one]
  exact add_le_add le_rfl (h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

/-- **Moments of `W`** (from G Lemma 3.1/Prop 3.2 as proved in PG-SC, and the input's crossing moments): for every order
`k ≥ 1`, `E W^k` is bounded uniformly for small `ξ`, and the good event has full measure. -/
theorem mjW_moments_of_input (hd : 2 ≤ d) {ξ₁ β : ℝ} (hI : UnitScaleInput d ξ₁ β) (k : ℝ) (hk : 1 ≤ k) :
    ∃ ξk C : ℝ, 0 < ξk ∧ 0 ≤ C ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξk, ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D →
        ∫⁻ g, ENNReal.ofReal (mjW β (rho D g) ^ k) ∂(normLGFLaw d) ≤ ENNReal.ofReal C ∧
        ∀ᵐ g ∂(normLGFLaw d), MjGood β (rho D g) := by
  have hq : 0 < 3 * k := by linarith
  obtain ⟨ξa, Ca, hξa, hCa⟩ := uniform_scale_moments_of_input hd hI (3 * k) (by linarith)
  obtain ⟨ξc, Kc, hξc, hKc⟩ := hI.cross 0 (1 / 2) 1 (3 * k) (by norm_num) (by norm_num) hq
  refine ⟨min ξa (min ξ₁ ξc), (1 + max Ca 0) + (1 + max Ca 0) + (1 + max Kc 0),
    lt_min hξa (lt_min hI.pos hξc), by positivity, fun ξ hξ D hD => ?_⟩
  have hspec := normLGFLaw_spec_holds d hd
  have := hspec.1
  have hξa' : ξ ∈ Ioc (0 : ℝ) ξa := ⟨hξ.1, hξ.2.trans (min_le_left _ _)⟩
  have hξc' : ξ ∈ Ioc (0 : ℝ) (min ξ₁ ξc) := ⟨hξ.1, hξ.2.trans (min_le_right _ _)⟩
  obtain ⟨h1, h2⟩ := hCa ξ hξa' D hD
  have h3 := hKc ξ hξc' D hD
  have hm := hD.measurable
  have mA : Measurable fun g => holderGrowth β (rho D g) ^ (3 * k) :=
    (measurable_holderGrowth_rho hm β).pow_const (3 * k)
  have mI : Measurable fun g => (crossDecay (rho D g))⁻¹ ^ (3 * k) :=
    (measurable_crossDecay_rho hm).inv.pow_const (3 * k)
  have mL : Measurable fun g => (acrossDist (rho D g) 0 (1 / 2) 1)⁻¹ ^ (3 * k) :=
    (measurable_acrossDist_rho hm 0 (1 / 2) 1).inv.pow_const (3 * k)
  have m1 : Measurable fun g => 1 + holderGrowth β (rho D g) ^ (3 * k) := measurable_const.add mA
  have m12 : Measurable fun g => (1 + holderGrowth β (rho D g) ^ (3 * k)) +
      (1 + (crossDecay (rho D g))⁻¹ ^ (3 * k)) := m1.add (measurable_const.add mI)
  constructor
  · calc ∫⁻ g, ENNReal.ofReal (mjW β (rho D g) ^ k) ∂(normLGFLaw d)
        ≤ ∫⁻ g, ((1 + holderGrowth β (rho D g) ^ (3 * k)) + (1 + (crossDecay (rho D g))⁻¹ ^ (3 * k))) +
            (1 + (acrossDist (rho D g) 0 (1 / 2) 1)⁻¹ ^ (3 * k)) ∂(normLGFLaw d) :=
          lintegral_mono fun g => ofReal_mjW_rpow_le β (rho D g) (by linarith)
      _ = (∫⁻ g, (1 + holderGrowth β (rho D g) ^ (3 * k)) ∂(normLGFLaw d) +
            ∫⁻ g, (1 + (crossDecay (rho D g))⁻¹ ^ (3 * k)) ∂(normLGFLaw d)) +
            ∫⁻ g, (1 + (acrossDist (rho D g) 0 (1 / 2) 1)⁻¹ ^ (3 * k)) ∂(normLGFLaw d) := by
          rw [lintegral_add_left m12, lintegral_add_left m1]
      _ ≤ ENNReal.ofReal (1 + max Ca 0) + ENNReal.ofReal (1 + max Ca 0) + ENNReal.ofReal (1 + max Kc 0) := by
          gcongr
          · exact lintegral_one_add_le h1
          · exact lintegral_one_add_le h2
          · exact lintegral_one_add_le h3
      _ = ENNReal.ofReal ((1 + max Ca 0) + (1 + max Ca 0) + (1 + max Kc 0)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  · have hA := ae_lt_top mA (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)
    have hI' := ae_lt_top mI (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2)
    have hL := ae_lt_top mL (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3)
    filter_upwards [hA, hI', hL] with g ha hi hl
    refine ⟨fun h => ha.ne ((ENNReal.rpow_eq_top_iff_of_pos hq).2 h), fun h => hi.ne ?_,
      fun h => hl.ne ?_⟩
    · exact (ENNReal.rpow_eq_top_iff_of_pos hq).2 (by rw [h, ENNReal.inv_zero])
    · exact (ENNReal.rpow_eq_top_iff_of_pos hq).2 (by rw [h, ENNReal.inv_zero])

/-! ## The two theorems of PG-MJ -/

/-- **G (3.11)–(3.15), (3.19)** for every `d ≥ 2`, from the unit-scale input: the geodesic-energy majorant
`U = 1 + (log B + 1)/σ + log (2 + S)` (`σ = β`, the input's Hölder exponent) has `E e^U ≤ M` uniformly for small `ξ`,
and a.s. every constant-speed geodesic `0 → e₁` stays in `B̄_S` with `ν(B̄_r(z)) ≤ B r^σ` for `0 < r ≤ 1/2`. -/
theorem geodMajorant_of_input (hd : 2 ≤ d) {ξ₁ β : ℝ} (hI : UnitScaleInput d ξ₁ β) :
    ∃ ξ₂ σ M : ℝ, 0 < ξ₂ ∧ 0 < σ ∧ σ < 1 ∧ 0 ≤ M ∧
    ∀ ξ ∈ Ioc (0 : ℝ) ξ₂, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∃ U S : DistRd d → ℝ, Measurable U ∧ Measurable S ∧ (∀ g, 1 ≤ U g) ∧ (∀ g, 1 ≤ S g) ∧
        ∫⁻ g, ENNReal.ofReal (Real.exp (U g)) ∂(normLGFLaw d) ≤ ENNReal.ofReal M ∧
        ∀ᵐ g ∂(normLGFLaw d), ∃ B : ℝ, 1 ≤ B ∧ U g = 1 + (Real.log B + 1) / σ + Real.log (2 + S g) ∧
          ∀ η : C(unitInterval, Rd d), IsConstSpeedGeod (rho D g) 0 (e₁ d) η →
            range η ⊆ Metric.closedBall (0 : Rd d) (S g) ∧
            ∀ z : Rd d, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → (pathMeasure η (Metric.closedBall z r)).toReal ≤ B * r ^ σ := by
  have hβ0 := hI.beta_pos
  have h9 : 0 < 9 / β := by positivity
  have hk : 1 ≤ 9 / β + 4 := by linarith
  obtain ⟨ξk, C, hξk, hC0, hC⟩ := mjW_moments_of_input hd hI (9 / β + 4) hk
  refine ⟨ξk, β, mjConst β * C, hξk, hβ0, hI.beta_lt, mul_nonneg (mjConst_nonneg β) hC0,
    fun ξ hξ D hD => ?_⟩
  obtain ⟨hmom, hgood⟩ := hC ξ hξ D hD
  have hm := measurable_mjW hD.measurable β
  refine ⟨fun g => mjU β (mjW β (rho D g)), fun g => confR (mjW β (rho D g)),
    (measurable_mjU β).comp hm, measurable_confR.comp hm, fun g => one_le_mjU hβ0 (one_le_mjW _ _),
    fun g => one_le_confR (one_le_mjW _ _), ?_, ?_⟩
  · calc ∫⁻ g, ENNReal.ofReal (Real.exp (mjU β (mjW β (rho D g)))) ∂(normLGFLaw d)
        ≤ ∫⁻ g, ENNReal.ofReal (mjConst β) * ENNReal.ofReal (mjW β (rho D g) ^ (9 / β + 4)) ∂(normLGFLaw d) := by
          refine lintegral_mono fun g => ?_
          rw [← ENNReal.ofReal_mul (mjConst_nonneg β)]
          exact ENNReal.ofReal_le_ofReal (exp_mjU_le hβ0 (one_le_mjW _ _))
      _ = ENNReal.ofReal (mjConst β) * ∫⁻ g, ENNReal.ofReal (mjW β (rho D g) ^ (9 / β + 4)) ∂(normLGFLaw d) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (mjConst β) * ENNReal.ofReal C := by gcongr
      _ = ENNReal.ofReal (mjConst β * C) := (ENNReal.ofReal_mul (mjConst_nonneg β)).symm
  · filter_upwards [hgood] with g hg
    exact ⟨ballC (mjW β (rho D g)), one_le_ballC (one_le_mjW _ _), rfl, fun η hη =>
      range_subset_and_pathMeasure_le (by omega) hβ0 hI.beta_lt.le hg hη⟩

/-- **G (3.13) with all moments**: the confinement radius of the constant-speed geodesics `0 → e₁` has moments of
every order, uniformly for small `ξ` (`T ≤ 24 W⁴`, `E W^{4p}` from `mjW_moments_of_input`). -/
theorem confine_moments_of_input (hd : 2 ≤ d) {ξ₁ β : ℝ} (hI : UnitScaleInput d ξ₁ β) :
    ∀ p : ℝ, 1 ≤ p → ∃ ξp C : ℝ, 0 < ξp ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξp, ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D →
        ∫⁻ g, (⨆ (η : C(unitInterval, Rd d)) (_ : IsConstSpeedGeod (rho D g) 0 (e₁ d) η) (t : unitInterval),
          ENNReal.ofReal ‖η t‖) ^ p ∂(normLGFLaw d) ≤ ENNReal.ofReal C := by
  intro p hp
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨ξk, C, hξk, hC0, hC⟩ := mjW_moments_of_input hd hI (4 * p) (by linarith)
  refine ⟨ξk, 24 ^ p * C, hξk, fun ξ hξ D hD => ?_⟩
  obtain ⟨hmom, hgood⟩ := hC ξ hξ D hD
  calc ∫⁻ g, (⨆ (η : C(unitInterval, Rd d)) (_ : IsConstSpeedGeod (rho D g) 0 (e₁ d) η) (t : unitInterval),
          ENNReal.ofReal ‖η t‖) ^ p ∂(normLGFLaw d)
      ≤ ∫⁻ g, ENNReal.ofReal (24 ^ p) * ENNReal.ofReal (mjW β (rho D g) ^ (4 * p)) ∂(normLGFLaw d) := by
        refine lintegral_mono_ae (hgood.mono fun g hg => ?_)
        have hW1 := one_le_mjW β (rho D g)
        have hsup : (⨆ (η : C(unitInterval, Rd d)) (_ : IsConstSpeedGeod (rho D g) 0 (e₁ d) η)
            (t : unitInterval), ENNReal.ofReal ‖η t‖) ≤ ENNReal.ofReal (confR (mjW β (rho D g))) := by
          refine iSup₂_le fun η hη => iSup_le fun t => ENNReal.ofReal_le_ofReal ?_
          have := (range_subset_and_pathMeasure_le (by omega) hI.beta_pos hI.beta_lt.le hg hη).1
            (mem_range_self t)
          exact mem_closedBall_zero_iff.1 this
        refine (ENNReal.rpow_le_rpow hsup hp0).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_rpow_of_nonneg (by linarith [one_le_confR hW1]) hp0,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold confR
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (mjW β (rho D g)) 4,
          ← Real.rpow_mul (by linarith)]
        push_cast
        ring_nf
    _ = ENNReal.ofReal (24 ^ p) * ∫⁻ g, ENNReal.ofReal (mjW β (rho D g) ^ (4 * p)) ∂(normLGFLaw d) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (24 ^ p) * ENNReal.ofReal C := by gcongr
    _ = ENNReal.ofReal (24 ^ p * C) := (ENNReal.ofReal_mul (by positivity)).symm

end SmallParameterAllDim.G
