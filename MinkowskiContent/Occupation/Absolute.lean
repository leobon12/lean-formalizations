import MinkowskiContent.Occupation.Defs

/-!
# Absolute convergence of the sampled occupation (blueprint C.11.2 (A), step S1)

Source: [MC] §11, Theorem 11.2 ("The defining series for `J_T` is absolutely convergent almost surely and in `L¹`");
blueprint `blueprint/C.md` **C.11.2 (A)**, S0–S1 (**[CHANGED: the free drifted density replaces the killed one]**).

* `lintegral_alive_mark_eq` — conditioning on `𝓕_t` (blueprint S0, F3): a mark measurable for the fine noise of
  scales `< e^{-t}` is frozen, `E[1{t<τ} Ψ(Y_t, Z)] = E[1{t<τ} ∫ Ψ(Y_t, z) ν(dz)]`;
* `lintegral_alive_mark_le` — S0 with marks: `E[e^{dt} 1{t<τ} F(Y_t, Z)] ≤ e^{−γa} E[e^{γ(a+δt+B_t)} ∫ F(a+δt+B_t, z) ν(dz)]`;
* `lintegral_markVar_le` — one point, one generation: `E|e^{dt} 1 φ(Y_t − T, Z)| ≤ e^{−γa} A₁ e^{γT} κ_t(T)` with
  `κ_t(T) = E e^{−η|a + δt + B_t − T|} ≤ 1`;
* **(A)** `lintegral_tsum_markVar_le`: `E Σ_n ∫ |w_n(x)| e^{dt_n} 1 |φ(Y^a_{t_n}(x) − T, Z_n(x))| dx ≤
  B e^{−γa} A₁ e^{γT} (1 + 2C_G/η)` for weights with `‖w_n‖₁ ≤ B` (Lemma 11.1 (a′) for the generations `n ≥ 1`, the
  bound `κ ≤ 1` for `n = 0`); consequences `ae_summable_markOcc` (a.s. every generation is integrable in `x` and the
  series converges absolutely), `integrable_occJW`, `integral_abs_occJW_le` (`L¹`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (wnsSigma)
open ConformalDimension.Chaos (bandField)
open MinkowskiContent.Field (filt)
open MinkowskiContent.Killed (heatDens driftDens)
open MinkowskiContent.Filtration
open MinkowskiContent.Chaos (IsParam)

namespace MinkowskiContent.Occupation

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
  {𝒵 : Type*} [MeasurableSpace 𝒵]

/-! ## An elementary integral -/

/-- `∫ e^{−η|z − s|} dz = 2/η`. -/
theorem integral_exp_neg_abs_sub {η : ℝ} (hη : 0 < η) (s : ℝ) :
    ∫ z, Real.exp (-(η * |z - s|)) = 2 / η := by
  have h1 : ∫ z, Real.exp (-(η * |z - s|)) = ∫ z, Real.exp (-(η * |z|)) :=
    integral_sub_right_eq_self (fun z => Real.exp (-(η * |z|))) s
  rw [h1, integral_comp_abs (f := fun z => Real.exp (-(η * z)))]
  have h2 : ∫ z in Ioi (0 : ℝ), Real.exp (-(η * z)) = 1 / η := by
    have := integral_exp_mul_Ioi (a := -η) (by linarith) 0
    simp only [mul_zero, Real.exp_zero] at this
    simp_rw [neg_mul] at this
    rw [this]
    field_simp
  rw [h2]; ring

theorem integrable_exp_neg_abs_sub {η : ℝ} (hη : 0 < η) (s : ℝ) :
    Integrable fun z => Real.exp (-(η * |z - s|)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_exp_neg_abs_sub hη s]
  positivity

theorem lintegral_exp_neg_abs_sub {η : ℝ} (hη : 0 < η) (s : ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (-(η * |z - s|))) = ENNReal.ofReal (2 / η) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_abs_sub hη s)
    (Eventually.of_forall fun z => (Real.exp_pos _).le), integral_exp_neg_abs_sub hη s]

theorem measurable_exp_neg_abs_sub (η s : ℝ) :
    Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (-(η * |z - s|))) :=
  (Real.measurable_exp.comp ((measurable_const.mul (measurable_id.sub_const s).abs).neg)).ennreal_ofReal

/-! ## Conditioning on `𝓕_t`: freezing the marks -/

/-- **Freezing the mark** (blueprint S0, F3): if `Z` is measurable for the noise of scales `< e^{-t}` (in any region `S`),
then `E[1{t < τ_a(x)} Ψ(Y^a_t(x), Z)] = E[1{t < τ_a(x)} ∫ Ψ(Y^a_t(x), z) P_Z(dz)]`. -/
theorem lintegral_alive_mark_eq (hW : IsWhiteNoise P W) (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Rd d)
    {S : Set (Rd d)} {Zx : Ω → 𝒵} (hZ : Measurable[wnsSigma P W S (Real.exp (-t))] Zx)
    {Ψ : ℝ × 𝒵 → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ω, (alive P W Q a t x).indicator (fun ω => Ψ (height P W Q a t x ω, Zx ω)) ω ∂P =
      ∫⁻ ω, (alive P W Q a t x).indicator
        (fun ω => ∫⁻ z, Ψ (height P W Q a t x ω, z) ∂(P.map Zx)) ω ∂P := by
  have := hW.isProbabilityMeasure
  rw [lintegral_indicator (measurableSet_alive Q a ht x), lintegral_indicator (measurableSet_alive Q a ht x)]
  exact setLIntegral_freeze (MinkowskiContent.Field.filt_le t) (measurable_height_filt hW Q a le_rfl x)
    (measurable_of_wnsSigma hZ) (indep_filt_comap_of_wnsSigma hW hZ) hΨ
    (measurableSet_alive_filt hW Q a ht le_rfl x)

/-- **S0 with marks**: `E[e^{dt} 1{t<τ} F(Y_t, Z)] ≤ e^{−γa} E[e^{γ(a+δt+B_t)} ∫ F(a+δt+B_t, z) P_Z(dz)]`. -/
theorem lintegral_alive_mark_le (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ} (ha : 0 < a)
    {t : ℝ} (ht : 0 ≤ t) (x : Rd d) {S : Set (Rd d)} {Zx : Ω → 𝒵}
    (hZ : Measurable[wnsSigma P W S (Real.exp (-t))] Zx) {F : ℝ × 𝒵 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, (alive P W Q a t x).indicator
        (fun ω => ENNReal.ofReal (Real.exp (d * t)) * F (height P W Q a t x ω, Zx ω)) ω ∂P ≤
      ENNReal.ofReal (Real.exp (-(γ * a))) *
        driftExp δ a t (fun y => ENNReal.ofReal (Real.exp (γ * y)) * ∫⁻ z, F (y, z) ∂(P.map Zx)) := by
  have := hW.isProbabilityMeasure
  have hZm : Measurable Zx := measurable_of_wnsSigma hZ
  rw [lintegral_alive_mark_eq hW Q a ht x hZ (Ψ := fun p => ENNReal.ofReal (Real.exp (d * t)) * F p)
    (measurable_const.mul hF)]
  have e : ∀ y : ℝ, ∫⁻ z, ENNReal.ofReal (Real.exp (d * t)) * F (y, z) ∂(P.map Zx) =
      ENNReal.ofReal (Real.exp (d * t)) * ∫⁻ z, F (y, z) ∂(P.map Zx) := fun y =>
    lintegral_const_mul _ (hF.comp measurable_prodMk_left)
  simp_rw [e]
  exact lintegral_alive_le hW hp ha ht x (f := fun y => ∫⁻ z, F (y, z) ∂(P.map Zx)) hF.lintegral_prod_right'

/-- `κ_t(T) = E e^{−η|a + δt + B_t − T|}`. -/
def occKappa (δ a η t T : ℝ) : ℝ≥0∞ := driftExp δ a t fun y => ENNReal.ofReal (Real.exp (-(η * |y - T|)))

theorem occKappa_le_one (δ a η t T : ℝ) (hη : 0 ≤ η) : occKappa δ a η t T ≤ 1 :=
  driftExp_le δ a t fun y => by
    rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hη (abs_nonneg _)

theorem occKappa_ne_top (δ a η t T : ℝ) (hη : 0 ≤ η) : occKappa δ a η t T ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (occKappa_le_one δ a η t T hη)

/-- The envelope at the level `y`: `e^{γy} · A e^{−γ(y−T) − η|y−T|} = A e^{γT} e^{−η|y−T|}`. -/
theorem exp_mul_envelope (γ η A T y : ℝ) :
    ENNReal.ofReal (Real.exp (γ * y)) * ENNReal.ofReal (A * Real.exp (-(γ * (y - T)) - η * |y - T|)) =
      ENNReal.ofReal (A * Real.exp (γ * T)) * ENNReal.ofReal (Real.exp (-(η * |y - T|))) := by
  rcases le_or_gt 0 A with hA | hA
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (mul_nonneg hA (Real.exp_pos _).le)]
    congr 1
    rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hA.le (Real.exp_pos _).le),
      ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hA.le (Real.exp_pos _).le), mul_zero, zero_mul]

/-- **One generation at one point**: `E|e^{dt} 1{t<τ} φ(Y_t − T, Z)| ≤ e^{−γa} A₁ e^{γT} κ_t(T)`. -/
theorem lintegral_markVar_le (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ} (ha : 0 < a)
    {t : ℝ} (ht : 0 ≤ t) (x : Rd d) (T : ℝ) {S : Set (Rd d)} {Z : Rd d → Ω → 𝒵}
    (hZ : Measurable[wnsSigma P W S (Real.exp (-t))] (Z x)) {ν : Measure 𝒵} (hlaw : P.map (Z x) = ν)
    {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hφ : IsEnvelope ν φ γ η p A₁ Ap) :
    ∫⁻ ω, ‖markVar P W Q a t T φ Z x ω‖ₑ ∂P ≤
      ENNReal.ofReal (Real.exp (-(γ * a))) * ENNReal.ofReal (A₁ * Real.exp (γ * T)) * occKappa δ a η t T := by
  simp_rw [enorm_markVar]
  have hF : Measurable fun p : ℝ × 𝒵 => ‖φ (p.1 - T) p.2‖ₑ :=
    (hφ.meas.comp ((measurable_fst.sub_const T).prodMk measurable_snd)).enorm
  refine (lintegral_alive_mark_le hW hp ha ht x hZ hF).trans ?_
  rw [mul_assoc, hlaw]
  refine mul_le_mul' le_rfl ?_
  rw [occKappa, ← driftExp_const_mul δ a t _ (measurable_exp_neg_abs_sub η T)]
  refine driftExp_mono δ a t fun y => ?_
  rw [← exp_mul_envelope γ η A₁ T y]
  exact mul_le_mul' le_rfl (hφ.one (y - T))

/-- `Σ_n κ_{t₀+nℓ}(T) ≤ 1 + C_G · 2/η` (Lemma 11.1 (a′) for `n ≥ 1`, `κ ≤ 1` for `n = 0`). -/
theorem tsum_occKappa_le {δ ℓ t₀ η : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) (ht₀ : 0 ≤ t₀) (hη : 0 < η) (a T : ℝ) :
    ∑' n : ℕ, occKappa δ a η (t₀ + n * ℓ) T ≤ 1 + ENNReal.ofReal (greenConst δ ℓ) * ENNReal.ofReal (2 / η) := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  refine add_le_add (occKappa_le_one _ _ _ _ _ hη.le) ?_
  have e : ∀ n : ℕ, t₀ + ((n + 1 : ℕ) : ℝ) * ℓ = (t₀ + ℓ) + n * ℓ := fun n => by push_cast; ring
  simp_rw [e]
  rw [← lintegral_exp_neg_abs_sub hη T]
  exact tsum_driftExp_le hδ hℓ (by linarith) a (measurable_exp_neg_abs_sub η T)

/-! ## (A): absolute convergence -/

/-- The constant of (A): `e^{−γa}(1 + 2C_G/η)`. -/
def absConst (γ δ a ℓ η : ℝ) : ℝ := Real.exp (-(γ * a)) * (1 + greenConst δ ℓ * (2 / η))

theorem absConst_nonneg {γ δ a ℓ η : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) (hη : 0 < η) : 0 ≤ absConst γ δ a ℓ η := by
  have := greenConst_nonneg hδ hℓ
  unfold absConst; positivity

theorem measurable_enorm_mul_markVar (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) (T : ℝ) {φ : ℝ → 𝒵 → ℝ}
    (hφ : Measurable (Function.uncurry φ)) {Z : Rd d → Ω → 𝒵} (hZ : Measurable fun p : Rd d × Ω => Z p.1 p.2)
    {w : Rd d → ℝ} (hwm : Measurable w) :
    Measurable fun p : Rd d × Ω => ‖w p.1‖ₑ * ‖markVar P W Q a t T φ Z p.1 p.2‖ₑ :=
  (hwm.comp measurable_fst).enorm.mul (measurable_markVar_uncurry Q a ht T hφ hZ).enorm

theorem measurable_lintegral_markVar (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) (T : ℝ) {φ : ℝ → 𝒵 → ℝ}
    (hφ : Measurable (Function.uncurry φ)) {Z : Rd d → Ω → 𝒵} (hZ : Measurable fun p : Rd d × Ω => Z p.1 p.2)
    {w : Rd d → ℝ} (hwm : Measurable w) :
    Measurable fun ω => ∫⁻ x, ‖w x‖ₑ * ‖markVar P W Q a t T φ Z x ω‖ₑ :=
  (measurable_enorm_mul_markVar Q a ht T hφ hZ hwm).lintegral_prod_left'

/-- **(A)** (blueprint C.11.2 (A), S1): `E Σ_n ∫ |w_n(x)| e^{dt_n} 1{t_n<τ_a(x)} |φ(Y^a_{t_n}(x) − T, Z_n(x))| dx ≤
B e^{−γa}(1 + 2C_G/η) A₁ e^{γT}` for weights with `‖w_n‖₁ ≤ B`. -/
theorem lintegral_tsum_markVar_le (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hη : 0 < η) (hA₁ : 0 ≤ A₁)
    (hφ : IsEnvelope ν φ γ η p A₁ Ap) {w : ℕ → Rd d → ℝ} (hwm : ∀ n, Measurable (w n)) {B : ℝ≥0∞}
    (hB : ∀ n, ∫⁻ x, ‖w n x‖ₑ ≤ B) (T : ℝ) :
    ∫⁻ ω, (∑' n : ℕ, ∫⁻ x, ‖w n x‖ₑ * ‖markVar P W Q a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) ∂P ≤
      B * ENNReal.ofReal (absConst γ δ a ℓ η * A₁ * Real.exp (γ * T)) := by
  have := hW.isProbabilityMeasure
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(γ * a))) * ENNReal.ofReal (A₁ * Real.exp (γ * T)) with hc
  rw [lintegral_tsum fun n => (measurable_lintegral_markVar Q a (htn n) T hφ.meas (hZ.meas n)
    (hwm n)).aemeasurable]
  have hterm : ∀ n : ℕ, ∫⁻ ω, (∫⁻ x, ‖w n x‖ₑ * ‖markVar P W Q a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) ∂P ≤
      B * (c * occKappa δ a η (t₀ + n * ℓ) T) := by
    intro n
    have hm : AEMeasurable (Function.uncurry fun (ω : Ω) (x : Rd d) =>
        ‖w n x‖ₑ * ‖markVar P W Q a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) (P.prod volume) :=
      ((measurable_enorm_mul_markVar Q a (htn n) T hφ.meas (hZ.meas n) (hwm n)).comp measurable_swap).aemeasurable
    rw [lintegral_lintegral_swap hm]
    calc ∫⁻ x, ∫⁻ ω, ‖w n x‖ₑ * ‖markVar P W Q a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ ∂P
        = ∫⁻ x, ‖w n x‖ₑ * ∫⁻ ω, ‖markVar P W Q a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ ∂P := by
          refine lintegral_congr fun x => ?_
          exact lintegral_const_mul _ (measurable_markVar Q a (htn n) T hφ.meas (hZ.meas n) x).enorm
      _ ≤ ∫⁻ x, ‖w n x‖ₑ * (c * occKappa δ a η (t₀ + n * ℓ) T) := by
          refine lintegral_mono fun x => mul_le_mul' le_rfl ?_
          exact lintegral_markVar_le hW hp ha (htn n) x T (hZ.loc n x) (hZ.law n x) hφ
      _ = (∫⁻ x, ‖w n x‖ₑ) * (c * occKappa δ a η (t₀ + n * ℓ) T) := lintegral_mul_const _ (hwm n).enorm
      _ ≤ B * (c * occKappa δ a η (t₀ + n * ℓ) T) := mul_le_mul' (hB n) le_rfl
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl (tsum_occKappa_le hp.δ_pos hℓ ht₀ hη a T)).trans (le_of_eq ?_))
  have hG := greenConst_nonneg hp.δ_pos hℓ
  rw [hc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hG, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (by positivity), absConst]
  congr 1
  ring

/-- **(A), almost sure form**: a.s., every generation `x ↦ w_n(x) e^{dt_n} 1 φ(…)` is integrable and the series of
the absolute generations converges (hence the series defining `J_T` converges absolutely). -/
theorem ae_summable_markOcc (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hη : 0 < η) (hA₁ : 0 ≤ A₁)
    (hφ : IsEnvelope ν φ γ η p A₁ Ap) {w : ℕ → Rd d → ℝ} (hwm : ∀ n, Measurable (w n)) {B : ℝ≥0∞}
    (hB : ∀ n, ∫⁻ x, ‖w n x‖ₑ ≤ B) (hBtop : B ≠ ∞) (T : ℝ) :
    ∀ᵐ ω ∂P, (∀ n : ℕ, Integrable fun x => w n x * markVar P W Q a (t₀ + n * ℓ) T φ (Z n) x ω) ∧
      Summable fun n : ℕ => ∫ x, |w n x * markVar P W Q a (t₀ + n * ℓ) T φ (Z n) x ω| := by
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  have hfin := (lintegral_tsum_markVar_le hW hp ha ht₀ hℓ hZ hη hA₁ hφ hwm hB T).trans_lt
    (ENNReal.mul_lt_top hBtop.lt_top ENNReal.ofReal_lt_top)
  have hmeas : Measurable fun ω => ∑' n : ℕ, ∫⁻ x, ‖w n x‖ₑ *
      ‖markVar P W Q a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ :=
    Measurable.tsum fun n => measurable_lintegral_markVar Q a (htn n) T hφ.meas (hZ.meas n) (hwm n)
  filter_upwards [ae_lt_top hmeas hfin.ne] with ω hω
  have hfin_n : ∀ n : ℕ, ∫⁻ x, ‖w n x‖ₑ * ‖markVar P W Q a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ < ∞ := fun n =>
    (ENNReal.le_tsum n).trans_lt hω
  have hint : ∀ n : ℕ, Integrable fun x => w n x * markVar P W Q a (t₀ + n * ℓ) T φ (Z n) x ω := by
    intro n
    refine ⟨((hwm n).mul (measurable_markVar_uncurry Q a (htn n) T hφ.meas (hZ.meas n)
      |>.comp measurable_prodMk_right)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simpa only [enorm_mul] using hfin_n n
  refine ⟨hint, ?_⟩
  have e : ∀ n : ℕ, ∫ x, |w n x * markVar P W Q a (t₀ + n * ℓ) T φ (Z n) x ω| =
      (∫⁻ x, ‖w n x‖ₑ * ‖markVar P W Q a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ).toReal := by
    intro n
    have h := integral_norm_eq_lintegral_enorm (hint n).aestronglyMeasurable
    simp only [Real.norm_eq_abs, enorm_mul] at h
    exact h
  simp_rw [e]
  exact ENNReal.summable_toReal hω.ne

omit [MeasurableSpace 𝒵] in
/-- `‖J_T(w_•)‖ₑ ≤ e^{−γT} Σ_n ∫ |w_n| e^{dt_n} 1 |φ|` pointwise. -/
theorem enorm_occJW_le (P : Measure Ω) (W : WN d → Ω → ℝ) (γ Q a t₀ ℓ T : ℝ) (φ : ℝ → 𝒵 → ℝ)
    (Z : ℕ → Rd d → Ω → 𝒵) (w : ℕ → Rd d → ℝ) (ω : Ω) :
    ‖occJW P W γ Q a t₀ ℓ T φ Z w ω‖ₑ ≤ ENNReal.ofReal (Real.exp (-(γ * T))) *
      ∑' n : ℕ, ∫⁻ x, ‖w n x‖ₑ * ‖markVar P W Q a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ := by
  rw [occJW, enorm_mul, Real.enorm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul' le_rfl (enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun n => ?_))
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  simp only [enorm_mul]

/-- **(A), `L¹` form**: `E|J_T(w_•)| ≤ B e^{−γa}(1 + 2C_G/η) A₁` (and `J_T` is integrable). -/
theorem lintegral_enorm_occJW_le (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hη : 0 < η) (hA₁ : 0 ≤ A₁)
    (hφ : IsEnvelope ν φ γ η p A₁ Ap) {w : ℕ → Rd d → ℝ} (hwm : ∀ n, Measurable (w n)) {B : ℝ≥0∞}
    (hB : ∀ n, ∫⁻ x, ‖w n x‖ₑ ≤ B) (T : ℝ) :
    ∫⁻ ω, ‖occJW P W γ Q a t₀ ℓ T φ Z w ω‖ₑ ∂P ≤ B * ENNReal.ofReal (absConst γ δ a ℓ η * A₁) := by
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  calc ∫⁻ ω, ‖occJW P W γ Q a t₀ ℓ T φ Z w ω‖ₑ ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-(γ * T))) *
          (∑' n : ℕ, ∫⁻ x, ‖w n x‖ₑ * ‖markVar P W Q a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) ∂P :=
        lintegral_mono fun ω => enorm_occJW_le P W γ Q a t₀ ℓ T φ Z w ω
    _ = ENNReal.ofReal (Real.exp (-(γ * T))) *
          ∫⁻ ω, (∑' n : ℕ, ∫⁻ x, ‖w n x‖ₑ * ‖markVar P W Q a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) ∂P :=
        lintegral_const_mul _ (Measurable.tsum fun n =>
          measurable_lintegral_markVar Q a (htn n) T hφ.meas (hZ.meas n) (hwm n))
    _ ≤ ENNReal.ofReal (Real.exp (-(γ * T))) * (B * ENNReal.ofReal (absConst γ δ a ℓ η * A₁ *
          Real.exp (γ * T))) :=
        mul_le_mul' le_rfl (lintegral_tsum_markVar_le hW hp ha ht₀ hℓ hZ hη hA₁ hφ hwm hB T)
    _ = B * ENNReal.ofReal (absConst γ δ a ℓ η * A₁) := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 2
        rw [mul_comm, mul_assoc, ← Real.exp_add]
        simp

theorem measurable_occJW (Q a : ℝ) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (γ T : ℝ) {φ : ℝ → 𝒵 → ℝ}
    (hφ : Measurable (Function.uncurry φ)) {Z : ℕ → Rd d → Ω → 𝒵}
    (hZ : ∀ n : ℕ, Measurable fun p : Rd d × Ω => Z n p.1 p.2) {w : ℕ → Rd d → ℝ}
    (hwm : ∀ n, Measurable (w n)) : Measurable (occJW P W γ Q a t₀ ℓ T φ Z w) := by
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  exact measurable_const.mul (Measurable.tsum fun n => measurable_markOcc Q a (htn n) T hφ (hZ n) (hwm n))

/-- **(A), `L¹` form**: `J_T(w_•)` is integrable. -/
theorem integrable_occJW (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hη : 0 < η) (hA₁ : 0 ≤ A₁)
    (hφ : IsEnvelope ν φ γ η p A₁ Ap) {w : ℕ → Rd d → ℝ} (hwm : ∀ n, Measurable (w n)) {B : ℝ≥0∞}
    (hB : ∀ n, ∫⁻ x, ‖w n x‖ₑ ≤ B) (hBtop : B ≠ ∞) (T : ℝ) :
    Integrable (occJW P W γ Q a t₀ ℓ T φ Z w) P :=
  ⟨(measurable_occJW Q a ht₀ hℓ γ T hφ.meas hZ.meas hwm).aestronglyMeasurable,
    (lintegral_enorm_occJW_le hW hp ha ht₀ hℓ hZ hη hA₁ hφ hwm hB T).trans_lt
      (ENNReal.mul_lt_top hBtop.lt_top ENNReal.ofReal_lt_top)⟩

end MinkowskiContent.Occupation
