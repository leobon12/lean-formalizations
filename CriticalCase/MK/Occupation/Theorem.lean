import CriticalCase.MK.Occupation.UnitWindow
import CriticalCase.Chaos.Defs
import MinkowskiContent.Occupation.Theorem

/-!
# Theorem 11.2 at δ = 0 (packet OCC-B)

Source: [MK] = `source/minkowski-content-2026-11-24.pdf`, §11, Theorem 11.2 (l. 1566–1591) and its proof (l. 1595–1754).
Packet OCC-B of `planning/PACKETS-MK.md`; graph nodes `MK:eq11.3`, `MK:thm11.2`, `MK:thm11.2#almost-sure-limits`,
`MK:thm11.2#general-characteristic`, `MK:thm11.2#monotone-interpolation` of `planning/graph/MK/DEPGRAPH.md`.

Setting: `γ² = 2d` (`Q = γ`, `δ = 0`), grid `t_n = t₀ + nℓ`, marks `IsMarks P W R t₀ ℓ Z ν`, envelope
`IsEnvelope ν φ γ η p A₁ Ap` ((11.2)), `J_T = occJ P W γ γ a t₀ ℓ T φ Z w`, `J̄_T = occJbar … (meanChar ν φ) w`,
`c_φ = charConst γ ℓ ν φ`, and `H^a_∞(w) = Hinf w` characterized by `CriticalCase.Chaos.IsHarmLimCrit`.

* **(A), killed first moments** (MK-C C5 (A)): `lintegral_markVar_le_killed`, `lintegral_tsum_markVar_le_killed`
  (`E Σ_n ∫ |w_n| e^{dt_n} 1 |φ| ≤ B e^{−γa}(1+a) K (1+|T|) A₁ e^{γT}`), `ae_summable_markOcc_killed`,
  `integrable_occJW_killed`;
* **unit pieces** `unitPiece φ j v z = 1_{[0,1)}(v) φ(j + v, z)` and the pointwise identity
  `exp_mul_centVar_unitPiece` (`e^{γj} U_{t,x}(T + j, φ_j) = 1{j = ⌊Y − T⌋} U_{t,x}(T, φ)`);
* `hasSum_tsum_integral_of_fiber` — regrouping an absolutely convergent double series under the integral;
* **`thm11_2_general_characteristic`** (node `#general-characteristic`, unconditional): `J_T − J̄_T = Σ_j e^{γj} C_{T+j}(φ_j)`
  a.s., the unit-piece envelope, and `E|J_T − J̄_T|^p ≤ C A_p (1+T)^{2p−2} e^{−(p−1)γT}` (from OCC-0's (11.8));
* **`thm11_2_monotone_interpolation`** (node `#monotone-interpolation`, unconditional, deterministic, any `T_j ↑ ∞` with
  gaps `→ 0`);
* conditional on OCC-A's headline (plan rule D-6, binder `hOCCA`): **`eq11_3_of`**, **`thm11_2_almost_sure_limits_of`**,
  **`theorem11_2_crit_of`** (node `MK:thm11.2`, MK-C's export) and the packet headline
  **`exists_theorem11_2_B_crit_of`**.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (wnsSigma)
open MinkowskiContent.Filtration (height alive stepVar occ)
open MinkowskiContent.Occupation (occJ occJW occJbar charConst mConst IsMarks IsEnvelope centVar markVar markOcc
  meanChar qFun)

namespace CriticalCase.MK.Occupation

universe u

variable {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## (A): killed first moments -/

section FirstMoment

variable {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- **One generation at one point, killed** (MK-C C5 (A); (11.7) marked): for a characteristic with the first envelope
`∫ |φ(u,z)| ν(dz) ≤ A₁ e^{−γu−η|u|}`, `E|e^{dt} 1{t<τ} φ(Y_t − T, Z)| ≤ e^{−γa} A₁ e^{γT} κ⁺_t(T)`. -/
theorem lintegral_markVar_le_killed (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {a : ℝ} (ha : 0 < a)
    {t : ℝ} (ht : 0 ≤ t) (x : Rd d) (T : ℝ) {S : Set (Rd d)} {Z : Rd d → Ω → 𝒵}
    (hZ : Measurable[wnsSigma P W S (Real.exp (-t))] (Z x)) {ν : Measure 𝒵} (hlaw : P.map (Z x) = ν)
    {φ : ℝ → 𝒵 → ℝ} (hφm : Measurable (Function.uncurry φ)) {η A₁ : ℝ}
    (hφ1 : ∀ u, ∫⁻ z, ‖φ u z‖ₑ ∂ν ≤ ENNReal.ofReal (A₁ * Real.exp (-(γ * u) - η * |u|))) :
    ∫⁻ ω, ‖markVar P W γ a t T φ Z x ω‖ₑ ∂P ≤
      ENNReal.ofReal (Real.exp (-(γ * a))) * ENNReal.ofReal (A₁ * Real.exp (γ * T)) * occKappaK a η t T := by
  simp_rw [MinkowskiContent.Occupation.enorm_markVar]
  have hF : Measurable fun q : ℝ × 𝒵 => ‖φ (q.1 - T) q.2‖ₑ :=
    (hφm.comp ((measurable_fst.sub_const T).prodMk measurable_snd)).enorm
  rw [lintegral_alive_mark_eq_crit hW hγd ha ht x hZ hF, mul_assoc, hlaw]
  refine mul_le_mul' le_rfl ?_
  rw [occKappaK, killedExp, killedExp, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [← MinkowskiContent.Occupation.exp_mul_envelope γ η A₁ T]
  exact mul_le_mul' le_rfl (by simpa only using hφ1 (a + ω t.toNNReal - T))

/-- The constant of (A) at δ = 0: `e^{−γa}(1 + a) K_ℓ,η` (`K = killedSumConst ℓ η 1`). -/
def absConstK (γ a ℓ η : ℝ) : ℝ := Real.exp (-(γ * a)) * ((1 + a) * killedSumConst ℓ η 1)

theorem absConstK_nonneg {γ a ℓ η : ℝ} (ha : 0 ≤ a) (hℓ : 0 < ℓ) (hη : 0 < η) : 0 ≤ absConstK γ a ℓ η := by
  unfold absConstK killedSumConst
  have : (0 : ℝ) < 3 * 1 / 2 - 1 := by norm_num
  positivity

/-- **(A) at δ = 0** (MK-C C5 (A); node `MK:thm11.2` (i)): for weights with `‖w_n‖₁ ≤ B`,
`E Σ_n ∫ |w_n(x)| e^{dt_n} 1{t_n<τ_a(x)} |φ(Y^a_{t_n}(x) − T, Z_n(x))| dx ≤ B e^{−γa}(1+a) K (1+|T|) A₁ e^{γT}`
(only the first envelope is used). -/
theorem lintegral_tsum_markVar_le_killed (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → 𝒵 → ℝ} (hφm : Measurable (Function.uncurry φ)) {η A₁ : ℝ}
    (hη : 0 < η) (hA₁ : 0 ≤ A₁)
    (hφ1 : ∀ u, ∫⁻ z, ‖φ u z‖ₑ ∂ν ≤ ENNReal.ofReal (A₁ * Real.exp (-(γ * u) - η * |u|)))
    {w : ℕ → Rd d → ℝ} (hwm : ∀ n, Measurable (w n)) {B : ℝ≥0∞} (hB : ∀ n, ∫⁻ x, ‖w n x‖ₑ ≤ B) (T : ℝ) :
    ∫⁻ ω, (∑' n : ℕ, ∫⁻ x, ‖w n x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) ∂P ≤
      B * ENNReal.ofReal (absConstK γ a ℓ η * A₁ * (1 + |T|) * Real.exp (γ * T)) := by
  have := hW.isProbabilityMeasure
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(γ * a))) * ENNReal.ofReal (A₁ * Real.exp (γ * T)) with hc
  rw [lintegral_tsum fun n => (MinkowskiContent.Occupation.measurable_lintegral_markVar γ a (htn n) T hφm
    (hZ.meas n) (hwm n)).aemeasurable]
  have hterm : ∀ n : ℕ, ∫⁻ ω, (∫⁻ x, ‖w n x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) ∂P ≤
      B * (c * occKappaK a η (t₀ + n * ℓ) T) := by
    intro n
    have hm : AEMeasurable (Function.uncurry fun (ω : Ω) (x : Rd d) =>
        ‖w n x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) (P.prod volume) :=
      ((MinkowskiContent.Occupation.measurable_enorm_mul_markVar γ a (htn n) T hφm (hZ.meas n) (hwm n)).comp
        measurable_swap).aemeasurable
    rw [lintegral_lintegral_swap hm]
    calc ∫⁻ x, ∫⁻ ω, ‖w n x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ ∂P
        = ∫⁻ x, ‖w n x‖ₑ * ∫⁻ ω, ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ ∂P := by
          refine lintegral_congr fun x => ?_
          exact lintegral_const_mul _
            (MinkowskiContent.Occupation.measurable_markVar γ a (htn n) T hφm (hZ.meas n) x).enorm
      _ ≤ ∫⁻ x, ‖w n x‖ₑ * (c * occKappaK a η (t₀ + n * ℓ) T) := by
          refine lintegral_mono fun x => mul_le_mul' le_rfl ?_
          exact lintegral_markVar_le_killed hW hγd ha (htn n) x T (hZ.loc n x) (hZ.law n x) hφm hφ1
      _ = (∫⁻ x, ‖w n x‖ₑ) * (c * occKappaK a η (t₀ + n * ℓ) T) := lintegral_mul_const _ (hwm n).enorm
      _ ≤ B * (c * occKappaK a η (t₀ + n * ℓ) T) := mul_le_mul' (hB n) le_rfl
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  have hsum := tsum_occKappaK_rpow_le ht₀ hℓ hη (by norm_num : (2 : ℝ) / 3 < 1) ha T
  simp_rw [ENNReal.rpow_one] at hsum
  refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl hsum).trans (le_of_eq ?_))
  have hK : 0 ≤ killedSumConst ℓ η 1 := by
    unfold killedSumConst
    have : (0 : ℝ) < 3 * 1 / 2 - 1 := by norm_num
    positivity
  rw [hc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), absConstK]
  congr 1
  ring

/-- **(A), almost sure form** (δ = 0): a.s., every generation is integrable and the series of absolute generations
converges. -/
theorem ae_summable_markOcc_killed (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → 𝒵 → ℝ} (hφm : Measurable (Function.uncurry φ)) {η A₁ : ℝ}
    (hη : 0 < η) (hA₁ : 0 ≤ A₁)
    (hφ1 : ∀ u, ∫⁻ z, ‖φ u z‖ₑ ∂ν ≤ ENNReal.ofReal (A₁ * Real.exp (-(γ * u) - η * |u|)))
    {w : ℕ → Rd d → ℝ} (hwm : ∀ n, Measurable (w n)) {B : ℝ≥0∞} (hB : ∀ n, ∫⁻ x, ‖w n x‖ₑ ≤ B)
    (hBtop : B ≠ ∞) (T : ℝ) :
    ∀ᵐ ω ∂P, (∑' n : ℕ, ∫⁻ x, ‖w n x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) < ∞ ∧
      (∀ n : ℕ, Integrable fun x => w n x * markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω) ∧
      Summable fun n : ℕ => ∫ x, |w n x * markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω| := by
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  have hfin := (lintegral_tsum_markVar_le_killed hW hγd ha ht₀ hℓ hZ hφm hη hA₁ hφ1 hwm hB T).trans_lt
    (ENNReal.mul_lt_top hBtop.lt_top ENNReal.ofReal_lt_top)
  have hmeas : Measurable fun ω => ∑' n : ℕ, ∫⁻ x, ‖w n x‖ₑ *
      ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ :=
    Measurable.tsum fun n => MinkowskiContent.Occupation.measurable_lintegral_markVar γ a (htn n) T hφm (hZ.meas n)
      (hwm n)
  filter_upwards [ae_lt_top hmeas hfin.ne] with ω hω
  have hfin_n : ∀ n : ℕ, ∫⁻ x, ‖w n x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ < ∞ := fun n =>
    (ENNReal.le_tsum n).trans_lt hω
  have hint : ∀ n : ℕ, Integrable fun x => w n x * markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω := by
    intro n
    refine ⟨((hwm n).mul (MinkowskiContent.Occupation.measurable_markVar_uncurry γ a (htn n) T hφm (hZ.meas n)
      |>.comp measurable_prodMk_right)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simpa only [enorm_mul] using hfin_n n
  refine ⟨hω, hint, ?_⟩
  have e : ∀ n : ℕ, ∫ x, |w n x * markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω| =
      (∫⁻ x, ‖w n x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ).toReal := by
    intro n
    have h := integral_norm_eq_lintegral_enorm (hint n).aestronglyMeasurable
    simp only [Real.norm_eq_abs, enorm_mul] at h
    exact h
  simp_rw [e]
  exact ENNReal.summable_toReal hω.ne

/-- **(A), `L¹` form** (δ = 0): `J_T(w_•)` is integrable. -/
theorem integrable_occJW_killed (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → 𝒵 → ℝ} (hφm : Measurable (Function.uncurry φ)) {η A₁ : ℝ}
    (hη : 0 < η) (hA₁ : 0 ≤ A₁)
    (hφ1 : ∀ u, ∫⁻ z, ‖φ u z‖ₑ ∂ν ≤ ENNReal.ofReal (A₁ * Real.exp (-(γ * u) - η * |u|)))
    {w : ℕ → Rd d → ℝ} (hwm : ∀ n, Measurable (w n)) {B : ℝ≥0∞} (hB : ∀ n, ∫⁻ x, ‖w n x‖ₑ ≤ B)
    (hBtop : B ≠ ∞) (T : ℝ) :
    Integrable (occJW P W γ γ a t₀ ℓ T φ Z w) P := by
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  refine ⟨(MinkowskiContent.Occupation.measurable_occJW γ a ht₀ hℓ γ T hφm hZ.meas hwm).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc ∫⁻ ω, ‖occJW P W γ γ a t₀ ℓ T φ Z w ω‖ₑ ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-(γ * T))) *
          (∑' n : ℕ, ∫⁻ x, ‖w n x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) ∂P :=
        lintegral_mono fun ω => MinkowskiContent.Occupation.enorm_occJW_le P W γ γ a t₀ ℓ T φ Z w ω
    _ = ENNReal.ofReal (Real.exp (-(γ * T))) *
          ∫⁻ ω, (∑' n : ℕ, ∫⁻ x, ‖w n x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) ∂P :=
        lintegral_const_mul _ (Measurable.tsum fun n =>
          MinkowskiContent.Occupation.measurable_lintegral_markVar γ a (htn n) T hφm (hZ.meas n) (hwm n))
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((lintegral_tsum_markVar_le_killed hW hγd ha ht₀ hℓ hZ hφm hη hA₁ hφ1 hwm hB T).trans_lt
          (ENNReal.mul_lt_top hBtop.lt_top ENNReal.ofReal_lt_top))

end FirstMoment

/-! ## Unit pieces and the pointwise decomposition -/

section UnitPiece

variable {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- **The unit piece** `φ_j(v, z) = 1_{[0,1)}(v) φ(j + v, z)` of a characteristic (MK l. 1731–1737). -/
def unitPiece (φ : ℝ → 𝒵 → ℝ) (j : ℤ) (v : ℝ) (z : 𝒵) : ℝ :=
  (Ico (0 : ℝ) 1).indicator (fun v => φ (j + v) z) v

omit [MeasurableSpace 𝒵] in
theorem unitPiece_of_notMem (φ : ℝ → 𝒵 → ℝ) (j : ℤ) {v : ℝ} (hv : v ∉ Ico (0 : ℝ) 1) (z : 𝒵) :
    unitPiece φ j v z = 0 := by
  simp [unitPiece, indicator_of_notMem hv]

omit [MeasurableSpace 𝒵] in
theorem unitPiece_of_mem (φ : ℝ → 𝒵 → ℝ) (j : ℤ) {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) (z : 𝒵) :
    unitPiece φ j v z = φ (j + v) z := by
  simp [unitPiece, indicator_of_mem hv]

omit [MeasurableSpace 𝒵] in
theorem unitPiece_eq_zero (φ : ℝ → 𝒵 → ℝ) (j : ℤ) : ∀ v z, v ∉ Ico (0 : ℝ) 1 → unitPiece φ j v z = 0 :=
  fun _ z hv => unitPiece_of_notMem φ j hv z

theorem measurable_unitPiece {φ : ℝ → 𝒵 → ℝ} (hφ : Measurable (Function.uncurry φ)) (j : ℤ) :
    Measurable (Function.uncurry (unitPiece φ j)) := by
  have e : Function.uncurry (unitPiece φ j) =
      (Prod.fst ⁻¹' Ico (0 : ℝ) 1).indicator (fun q : ℝ × 𝒵 => φ (j + q.1) q.2) := by
    funext q
    by_cases h : q.1 ∈ Ico (0 : ℝ) 1
    · rw [indicator_of_mem (show q ∈ Prod.fst ⁻¹' Ico (0 : ℝ) 1 from h)]
      exact unitPiece_of_mem φ j h q.2
    · rw [indicator_of_notMem (show q ∉ Prod.fst ⁻¹' Ico (0 : ℝ) 1 from h)]
      exact unitPiece_of_notMem φ j h q.2
  rw [e]
  exact (hφ.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)).indicator
    (measurableSet_Ico.preimage measurable_fst)

theorem meanChar_unitPiece (ν : Measure 𝒵) (φ : ℝ → 𝒵 → ℝ) (j : ℤ) (v : ℝ) :
    meanChar ν (unitPiece φ j) v = (Ico (0 : ℝ) 1).indicator (fun v => meanChar ν φ (j + v)) v := by
  by_cases h : v ∈ Ico (0 : ℝ) 1
  · simp only [meanChar, indicator_of_mem h, unitPiece_of_mem φ j h]
  · simp only [meanChar, indicator_of_notMem h, unitPiece_of_notMem φ j h, integral_zero]

/-- **The envelope of the unit pieces** (node `#general-characteristic`): `sup_v E|φ_j(v,Z)|^p ≤ e^η A_p e^{−γj−η|j|}`. -/
theorem lintegral_unitPiece_rpow_le {ν : Measure 𝒵} {φ : ℝ → 𝒵 → ℝ} {γ η p A₁ Ap : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (hp : 0 < p) (hAp : 0 ≤ Ap) (hφ : IsEnvelope ν φ γ η p A₁ Ap) (j : ℤ) (v : ℝ) :
    ∫⁻ z, ‖unitPiece φ j v z‖ₑ ^ p ∂ν ≤
      ENNReal.ofReal (Ap * Real.exp η * Real.exp (-(γ * j) - η * |(j : ℝ)|)) := by
  by_cases h : v ∈ Ico (0 : ℝ) 1
  · simp only [unitPiece_of_mem φ j h]
    refine (hφ.pow (j + v)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hAp
    have h1 : |(j : ℝ)| ≤ |(j : ℝ) + v| + v := by
      have := abs_add_le ((j : ℝ) + v) (-v)
      rw [abs_neg, abs_of_nonneg h.1] at this
      simpa using this
    have h2 : η * |(j : ℝ)| ≤ η * |(j : ℝ) + v| + η * v := by nlinarith [mul_le_mul_of_nonneg_left h1 hη]
    have h3 : η * v ≤ η := by nlinarith [h.2]
    have h4 : 0 ≤ γ * v := mul_nonneg hγ h.1
    linarith
  · simp only [unitPiece_of_notMem φ j h, enorm_zero, ENNReal.zero_rpow_of_pos hp, lintegral_zero]
    exact bot_le

/-- **The pointwise decomposition** (MK l. 1731–1737): `e^{γj} U_{t,x}(T + j, φ_j) = 1{j = ⌊Y_t(x) − T⌋} U_{t,x}(T, φ)`;
so `U_{t,x}(T, φ) = Σ_j e^{γj} U_{t,x}(T + j, φ_j)` with at most one nonzero term. -/
theorem exp_mul_centVar_unitPiece (P : Measure Ω) (W : WN d → Ω → ℝ) (γ a : ℝ) {t : ℝ} (ht : 0 ≤ t) (T : ℝ)
    (φ : ℝ → 𝒵 → ℝ) (ν : Measure 𝒵) (Z : Rd d → Ω → 𝒵) (j : ℤ) (x : Rd d) (ω : Ω) :
    Real.exp (γ * j) * centVar P W γ γ a t (T + j) (unitPiece φ j) ν Z x ω =
      if j = ⌊height P W γ a t x ω - T⌋ then centVar P W γ γ a t T φ ν Z x ω else 0 := by
  rw [MinkowskiContent.Occupation.centVar_eq P W γ γ a ht (T + j) (unitPiece φ j) ν Z x ω,
    MinkowskiContent.Occupation.centVar_eq P W γ γ a ht T φ ν Z x ω]
  by_cases h : ω ∈ alive P W γ a t x
  · simp only [indicator_of_mem h]
    set Y := height P W γ a t x ω with hY
    have e1 : Y - (T + j) = (Y - T) - j := by ring
    rw [e1, meanChar_unitPiece]
    by_cases hj : j = ⌊Y - T⌋
    · have hfl := Int.floor_eq_iff.1 hj.symm
      have hmem : Y - T - j ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hfl.1], by linarith [hfl.2]⟩
      rw [if_pos hj, unitPiece_of_mem φ j hmem, indicator_of_mem hmem]
      have e2 : (j : ℝ) + (Y - T - j) = Y - T := by ring
      rw [e2, ← mul_assoc, ← Real.exp_add, show γ * j + (d * t - γ * (T + j)) = d * t - γ * T by ring]
    · have hmem : Y - T - j ∉ Ico (0 : ℝ) 1 := by
        intro hm
        exact hj (Int.floor_eq_iff.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩).symm
      rw [if_neg hj, unitPiece_of_notMem φ j hmem, indicator_of_notMem hmem]
      simp
  · simp only [indicator_of_notMem h, mul_zero, ite_self]

/-- The pointwise decomposition as a sum over `j ∈ ℤ` (weighted by `w`). -/
theorem hasSum_exp_mul_centVar_unitPiece (P : Measure Ω) (W : WN d → Ω → ℝ) (γ a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (T : ℝ) (φ : ℝ → 𝒵 → ℝ) (ν : Measure 𝒵) (Z : Rd d → Ω → 𝒵) (w : Rd d → ℝ) (x : Rd d) (ω : Ω) :
    HasSum (fun j : ℤ => Real.exp (γ * j) * (w x * centVar P W γ γ a t (T + j) (unitPiece φ j) ν Z x ω))
      (w x * centVar P W γ γ a t T φ ν Z x ω) := by
  have e : (fun j : ℤ => Real.exp (γ * j) * (w x * centVar P W γ γ a t (T + j) (unitPiece φ j) ν Z x ω)) =
      fun j : ℤ => w x * (if j = ⌊height P W γ a t x ω - T⌋ then centVar P W γ γ a t T φ ν Z x ω else 0) := by
    funext j
    rw [← exp_mul_centVar_unitPiece P W γ a ht T φ ν Z j x ω]
    ring
  rw [e]
  exact (hasSum_ite_eq _ _).mul_left (w x)

theorem tsum_enorm_exp_mul_centVar_unitPiece (P : Measure Ω) (W : WN d → Ω → ℝ) (γ a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (T : ℝ) (φ : ℝ → 𝒵 → ℝ) (ν : Measure 𝒵) (Z : Rd d → Ω → 𝒵) (w : Rd d → ℝ) (x : Rd d) (ω : Ω) :
    ∑' j : ℤ, ‖Real.exp (γ * j) * (w x * centVar P W γ γ a t (T + j) (unitPiece φ j) ν Z x ω)‖ₑ =
      ‖w x * centVar P W γ γ a t T φ ν Z x ω‖ₑ := by
  have e : ∀ j : ℤ, ‖Real.exp (γ * j) * (w x * centVar P W γ γ a t (T + j) (unitPiece φ j) ν Z x ω)‖ₑ =
      if j = ⌊height P W γ a t x ω - T⌋ then ‖w x * centVar P W γ γ a t T φ ν Z x ω‖ₑ else 0 := by
    intro j
    rw [mul_left_comm, exp_mul_centVar_unitPiece P W γ a ht T φ ν Z j x ω]
    split_ifs <;> simp
  simp_rw [e]
  exact tsum_ite_eq _ _

omit [MeasurableSpace 𝒵] in
/-- The occupation of the mean characteristic as a marked occupation: `w(x) V^t_x(q_T) = e^{−γT} w(x) e^{dt} 1 m(Y_t − T)`. -/
theorem mul_stepVar_qFun_eq (P : Measure Ω) (W : WN d → Ω → ℝ) (γ a : ℝ) {t : ℝ} (ht : 0 ≤ t) (T : ℝ)
    (m : ℝ → ℝ) (Z : Rd d → Ω → 𝒵) (w : Rd d → ℝ) (x : Rd d) (ω : Ω) :
    w x * stepVar P W γ a t (qFun γ T m) x ω =
      Real.exp (-(γ * T)) * (w x * markVar P W γ a t T (fun u _ => m u) Z x ω) := by
  by_cases h : ω ∈ alive P W γ a t x
  · have hY : 0 < height P W γ a t x ω := h t ⟨ht, le_rfl⟩
    simp only [stepVar, markVar, indicator_of_mem h, MinkowskiContent.Occupation.qFun_of_pos γ T m hY]
    ring
  · simp [stepVar, markVar, h]

end UnitPiece

/-! ## Regrouping an absolutely convergent double series -/

/-- **Regrouping** (MK l. 1731–1737, "absolute convergence justifies regrouping"): if `U_n = Σ_{j ∈ ℤ} F_{n,j}` pointwise with
`Σ_j |F_{n,j}| = |U_n|` and `Σ_n ∫ |U_n| < ∞`, then `Σ_n ∫ U_n = Σ_j Σ_n ∫ F_{n,j}` (as a `HasSum` over `j`). -/
theorem hasSum_tsum_integral_of_fiber {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {U : ℕ → α → ℝ} {F : ℕ → ℤ → α → ℝ} (hFm : ∀ n j, AEStronglyMeasurable (F n j) μ)
    (hF : ∀ n x, HasSum (fun j => F n j x) (U n x)) (hFn : ∀ n x, ∑' j, ‖F n j x‖ₑ = ‖U n x‖ₑ)
    (hS : ∑' n, ∫⁻ x, ‖U n x‖ₑ ∂μ ≠ ∞) :
    HasSum (fun j => ∑' n, ∫ x, F n j x ∂μ) (∑' n, ∫ x, U n x ∂μ) := by
  set A : ℕ × ℤ → ℝ := fun q => ∫ x, F q.1 q.2 x ∂μ with hA
  have h1 : ∀ n, ∑' j, ∫⁻ x, ‖F n j x‖ₑ ∂μ = ∫⁻ x, ‖U n x‖ₑ ∂μ := by
    intro n
    rw [← lintegral_tsum fun j => (hFm n j).enorm]
    exact lintegral_congr fun x => hFn n x
  have h2 : ∑' q : ℕ × ℤ, ‖A q‖ₑ ≠ ∞ := by
    refine ne_top_of_le_ne_top hS ?_
    rw [ENNReal.tsum_prod']
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← h1 n]
    exact ENNReal.tsum_le_tsum fun j => enorm_integral_le_lintegral_enorm _
  have hsA : Summable A := by
    have := ENNReal.summable_toReal h2
    simp only [toReal_enorm] at this
    exact this.of_norm
  have hU : ∀ n, HasSum (fun j => A (n, j)) (∫ x, U n x ∂μ) := by
    intro n
    have hfin : ∑' j, ∫⁻ x, ‖F n j x‖ₑ ∂μ ≠ ∞ := by
      rw [h1 n]; exact ne_top_of_le_ne_top hS (ENNReal.le_tsum (f := fun n => ∫⁻ x, ‖U n x‖ₑ ∂μ) n)
    have e : ∫ x, U n x ∂μ = ∑' j, ∫ x, F n j x ∂μ := by
      rw [← integral_tsum (fun j => hFm n j) hfin]
      exact integral_congr_ae (Eventually.of_forall fun x => (hF n x).tsum_eq.symm)
    rw [e]
    exact (hsA.prod_factor n).hasSum
  have htot : HasSum (fun n => ∫ x, U n x ∂μ) (∑' q, A q) := hsA.hasSum.prod_fiberwise hU
  have hsA' : Summable fun q : ℤ × ℕ => A q.swap := hsA.prod_symm
  have hj : ∀ j : ℤ, HasSum (fun n => A (n, j)) (∑' n, ∫ x, F n j x ∂μ) := fun j =>
    (hsA'.prod_factor j).hasSum
  have htot' : HasSum (fun j => ∑' n, ∫ x, F n j x ∂μ) (∑' q : ℤ × ℕ, A q.swap) :=
    hsA'.hasSum.prod_fiberwise hj
  have e2 : ∑' q : ℤ × ℕ, A q.swap = ∑' q, A q := (Equiv.prodComm ℤ ℕ).tsum_eq A
  rw [e2, ← htot.tsum_eq] at htot'
  exact htot'

/-! ## The general characteristic (node `#general-characteristic`) -/

/-- `Σ_{j∈ℤ} e^{−c|j|}(1 + |j|) < ∞` (`c > 0`). -/
theorem summable_exp_neg_abs_mul_one_add {c : ℝ} (hc : 0 < c) :
    Summable fun j : ℤ => Real.exp (-(c * |(j : ℝ)|)) * (1 + |(j : ℝ)|) := by
  have hb : Summable fun n : ℕ => 2 * ((n : ℝ) ^ 0 * Real.exp (-c * n)) + (n : ℝ) ^ 1 * Real.exp (-c * n) :=
    ((Real.summable_pow_mul_exp_neg_nat_mul 0 hc).mul_left 2).add (Real.summable_pow_mul_exp_neg_nat_mul 1 hc)
  have hle : ∀ n : ℕ, ∀ s : ℝ, (n : ℝ) ≤ s → s ≤ n + 1 →
      Real.exp (-(c * s)) * (1 + s) ≤ 2 * ((n : ℝ) ^ 0 * Real.exp (-c * n)) + (n : ℝ) ^ 1 * Real.exp (-c * n) := by
    intro n s h1 h2
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have he : Real.exp (-(c * s)) ≤ Real.exp (-c * n) := Real.exp_le_exp.2 (by nlinarith)
    calc Real.exp (-(c * s)) * (1 + s) ≤ Real.exp (-c * n) * (1 + s) :=
          mul_le_mul_of_nonneg_right he (by linarith)
      _ ≤ Real.exp (-c * n) * (n + 2) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 2 * ((n : ℝ) ^ 0 * Real.exp (-c * n)) + (n : ℝ) ^ 1 * Real.exp (-c * n) := by ring
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hb
    have h := hle n n le_rfl (by linarith)
    simpa only [Int.cast_natCast, Nat.abs_cast] using h
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hb
    have h := hle n (n + 1) (by linarith) le_rfl
    have hab : |(n : ℝ) + 1| = n + 1 := abs_of_nonneg (by positivity)
    simpa only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_neg, hab] using h

/-- `(∫ (c f)^p)^{1/p} = c (∫ f^p)^{1/p}` in `[0, ∞]` (`c ≠ ∞`, `p > 0`). -/
theorem lintegral_const_mul_rpow_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ} (hp : 0 < p)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (f : α → ℝ≥0∞) :
    (∫⁻ x, (c * f x) ^ p ∂μ) ^ (1 / p) = c * (∫⁻ x, f x ^ p ∂μ) ^ (1 / p) := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- The arithmetic of the `j`-sum: `e^{γj} B_j^{1/p} (1 + (T+j)₊)^{2−2/p} e^{−(p−1)γ(T+j)/p} ≤
(A_p e^η)^{1/p} e^{−(p−1)γT/p} (1+T)^{2−2/p} · e^{−(η/p)|j|}(1 + |j|)` for `B_j = A_p e^η e^{−γj−η|j|}`, `T ≥ 0`. -/
theorem exp_mul_unit_bound_le {γ η p Ap T : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hAp : 0 ≤ Ap) (hT : 0 ≤ T) (j : ℤ) :
    Real.exp (γ * j) * ((Ap * Real.exp η * Real.exp (-(γ * j) - η * |(j : ℝ)|)) ^ (1 / p) *
      ((1 + max (T + j) 0) ^ (2 - 2 / p) * Real.exp (-((p - 1) * γ * (T + j) / p)))) ≤
    (Ap * Real.exp η) ^ (1 / p) * Real.exp (-((p - 1) * γ * T / p)) * (1 + T) ^ (2 - 2 / p) *
      (Real.exp (-(η / p * |(j : ℝ)|)) * (1 + |(j : ℝ)|)) := by
  have hp0 : 0 < p := by linarith
  have hκ0 : 0 ≤ 2 - 2 / p := by
    have : 2 / p ≤ 2 := by rw [div_le_iff₀ hp0]; linarith
    linarith
  have hκ1 : 2 - 2 / p ≤ 1 := by
    have : 1 ≤ 2 / p := by rw [le_div_iff₀ hp0]; linarith
    linarith
  have hAe : 0 ≤ Ap * Real.exp η := mul_nonneg hAp (Real.exp_pos _).le
  rw [Real.mul_rpow hAe (Real.exp_pos _).le, ← Real.exp_mul]
  have hexp : Real.exp (γ * j) * Real.exp ((-(γ * j) - η * |(j : ℝ)|) * (1 / p)) *
      Real.exp (-((p - 1) * γ * (T + j) / p)) = Real.exp (-((p - 1) * γ * T / p)) * Real.exp (-(η / p * |(j : ℝ)|)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hbase : 1 + max (T + j) 0 ≤ (1 + T) * (1 + |(j : ℝ)|) := by
    have hj := le_abs_self (j : ℝ)
    have hj0 := abs_nonneg (j : ℝ)
    rcases le_total 0 (T + j) with h | h
    · rw [max_eq_left h]; nlinarith
    · rw [max_eq_right h]; nlinarith
  have hpow : (1 + max (T + j) 0) ^ (2 - 2 / p) ≤ (1 + T) ^ (2 - 2 / p) * (1 + |(j : ℝ)|) := by
    calc (1 + max (T + j) 0) ^ (2 - 2 / p) ≤ ((1 + T) * (1 + |(j : ℝ)|)) ^ (2 - 2 / p) :=
          Real.rpow_le_rpow (by linarith [le_max_right (T + j) 0]) hbase hκ0
      _ = (1 + T) ^ (2 - 2 / p) * (1 + |(j : ℝ)|) ^ (2 - 2 / p) :=
          Real.mul_rpow (by linarith) (by positivity)
      _ ≤ (1 + T) ^ (2 - 2 / p) * (1 + |(j : ℝ)|) ^ (1 : ℝ) := by
          gcongr
          · exact le_add_of_nonneg_right (abs_nonneg _)
      _ = (1 + T) ^ (2 - 2 / p) * (1 + |(j : ℝ)|) := by rw [Real.rpow_one]
  have hX : 0 ≤ (Ap * Real.exp η) ^ (1 / p) := Real.rpow_nonneg hAe _
  calc Real.exp (γ * j) * ((Ap * Real.exp η) ^ (1 / p) * Real.exp ((-(γ * j) - η * |(j : ℝ)|) * (1 / p)) *
        ((1 + max (T + j) 0) ^ (2 - 2 / p) * Real.exp (-((p - 1) * γ * (T + j) / p))))
      = (Ap * Real.exp η) ^ (1 / p) * (Real.exp (γ * j) * Real.exp ((-(γ * j) - η * |(j : ℝ)|) * (1 / p)) *
          Real.exp (-((p - 1) * γ * (T + j) / p))) * (1 + max (T + j) 0) ^ (2 - 2 / p) := by ring
    _ = (Ap * Real.exp η) ^ (1 / p) * (Real.exp (-((p - 1) * γ * T / p)) * Real.exp (-(η / p * |(j : ℝ)|))) *
          (1 + max (T + j) 0) ^ (2 - 2 / p) := by rw [hexp]
    _ ≤ (Ap * Real.exp η) ^ (1 / p) * (Real.exp (-((p - 1) * γ * T / p)) * Real.exp (-(η / p * |(j : ℝ)|))) *
          ((1 + T) ^ (2 - 2 / p) * (1 + |(j : ℝ)|)) := by gcongr
    _ = _ := by ring

/-- The final power: `(C₈ (A_p e^η)^{1/p} e^{−(p−1)γT/p} (1+T)^{2−2/p} G)^p = C₈^p e^η G^p · A_p (1+T)^{2p−2} e^{−(p−1)γT}`. -/
theorem unit_bound_rpow_eq {C₈ γ η p Ap T G : ℝ} (hp1 : 1 < p) (hC₈ : 0 ≤ C₈) (hAp : 0 ≤ Ap) (hT : 0 ≤ T)
    (hG : 0 ≤ G) :
    (C₈ * ((Ap * Real.exp η) ^ (1 / p) * Real.exp (-((p - 1) * γ * T / p)) * (1 + T) ^ (2 - 2 / p)) * G) ^ p =
      C₈ ^ p * Real.exp η * G ^ p * Ap * (1 + T) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * T)) := by
  have hp0 : 0 < p := by linarith
  have hAe : 0 ≤ Ap * Real.exp η := mul_nonneg hAp (Real.exp_pos _).le
  have hX : 0 ≤ (Ap * Real.exp η) ^ (1 / p) := Real.rpow_nonneg hAe _
  have hT1 : 0 ≤ (1 + T) ^ (2 - 2 / p) := Real.rpow_nonneg (by linarith) _
  have h1 : ((Ap * Real.exp η) ^ (1 / p)) ^ p = Ap * Real.exp η := by
    rw [← Real.rpow_mul hAe, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have h2 : (Real.exp (-((p - 1) * γ * T / p))) ^ p = Real.exp (-((p - 1) * γ * T)) := by
    rw [← Real.exp_mul]; congr 1; field_simp
  have h3 : ((1 + T) ^ (2 - 2 / p)) ^ p = (1 + T) ^ (2 * p - 2) := by
    rw [← Real.rpow_mul (by linarith)]; congr 1; field_simp
  rw [Real.mul_rpow (by positivity) hG, Real.mul_rpow hC₈ (by positivity), Real.mul_rpow (by positivity) hT1,
    Real.mul_rpow hX (Real.exp_pos _).le, h1, h2, h3]
  ring

/-- **Graph node `MK:thm11.2#general-characteristic`** (MK l. 1731–1749, δ = 0): there is `C` (depending only on
`a, d, γ, ℓ, p, η, R, t₀, w`; not on the marks, `φ`, `A₁`, `A_p`, `T`) such that for every mark family and characteristic
with the envelope (11.2): (a) the unit pieces `φ_j(v,z) = 1_{[0,1)}(v) φ(j+v, z)` satisfy
`sup_v E|φ_j(v,Z)|^p ≤ e^η A_p e^{−γj−η|j|}`; and for every `T ≥ 0`, (b) almost surely
`J_T − J̄_T = Σ_{j∈ℤ} e^{γj} C_{T+j}(φ_j)` (`C_S(θ) = Σ_n ∫ w(x) U_{t_n,x}(S, θ) dx`), and
(c) `E|J_T − J̄_T|^p ≤ C A_p (1+T)^{2p−2} e^{−(p−1)γT}` (the `p`-th power of the source's
`‖J_T − J̄_T‖_p ≤ C A_p^{1/p} (1+T)^{2−2/p} e^{−(p−1)γT/p}`). -/
theorem thm11_2_general_characteristic (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    {a : ℝ} (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (R : ℝ) {η p : ℝ} (hp1 : 1 < p) (hp2 : p < 3 / 2)
    (hη : 0 < η) {w : Rd d → ℝ} (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {𝒵 : Type} [MeasurableSpace 𝒵] (Z : ℕ → Rd d → Ω → 𝒵) (ν : Measure 𝒵)
      (φ : ℝ → 𝒵 → ℝ) (A₁ Ap : ℝ), IsMarks P W R t₀ ℓ Z ν → IsEnvelope ν φ γ η p A₁ Ap → 0 ≤ A₁ → 0 ≤ Ap →
      (∀ (j : ℤ) (v : ℝ), ∫⁻ z, ‖unitPiece φ j v z‖ₑ ^ p ∂ν ≤
          ENNReal.ofReal (Ap * Real.exp η * Real.exp (-(γ * j) - η * |(j : ℝ)|))) ∧
      ∀ T : ℝ, 0 ≤ T →
        (∀ᵐ ω ∂P, HasSum (fun j : ℤ => Real.exp (γ * j) *
            ∑' n : ℕ, ∫ x, w x * centVar P W γ γ a (t₀ + n * ℓ) (T + j) (unitPiece φ j) ν (Z n) x ω)
          (occJ P W γ γ a t₀ ℓ T φ Z w ω - occJbar P W γ γ a t₀ ℓ T (meanChar ν φ) w ω)) ∧
        ∫⁻ ω, ‖occJ P W γ γ a t₀ ℓ T φ Z w ω - occJbar P W γ γ a t₀ ℓ T (meanChar ν φ) w ω‖ₑ ^ p ∂P ≤
          ENNReal.ofReal (C * Ap * (1 + T) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * T))) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C₈, hC₈, h₈⟩ := eq11_8 hW hγ hγd ha ht₀ hℓ R hp1 hp2 hwm hwc hCw
  have hc0 : 0 < η / p := div_pos hη hp0
  set g : ℤ → ℝ := fun j => Real.exp (-(η / p * |(j : ℝ)|)) * (1 + |(j : ℝ)|) with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => by positivity
  have hgs : Summable g := summable_exp_neg_abs_mul_one_add hc0
  set G := ∑' j, g j with hG
  have hG0 : 0 ≤ G := tsum_nonneg hg0
  refine ⟨C₈ ^ p * Real.exp η * G ^ p, by positivity, fun {𝒵} _ Z ν φ A₁ Ap hZ hφ hA₁ hAp =>
    ⟨fun j v => lintegral_unitPiece_rpow_le hγ.le hη.le hp0 hAp hφ j v, fun T hT => ?_⟩⟩
  have := hW.isProbabilityMeasure
  have hν : IsProbabilityMeasure ν := (hZ.law 0 0) ▸ (Measure.isProbabilityMeasure_map_iff
    (MinkowskiContent.Occupation.measurable_of_wnsSigma (hZ.loc 0 0)).aemeasurable).2 inferInstance
  have hmm := MinkowskiContent.Occupation.measurable_meanChar ν hφ.meas
  have hmA := MinkowskiContent.Occupation.abs_meanChar_le hA₁ hφ
  have hwi := MinkowskiContent.Occupation.integrable_of_compact hwm hwc hCw
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  set m := meanChar ν φ with hmdef
  have hφmm : Measurable (Function.uncurry fun u (_ : 𝒵) => m u) := hmm.comp measurable_fst
  have hφm1 : ∀ u, ∫⁻ _z, ‖m u‖ₑ ∂ν ≤ ENNReal.ofReal (A₁ * Real.exp (-(γ * u) - η * |u|)) := by
    intro u
    rw [lintegral_const, measure_univ, mul_one, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hmA u)
  have hA1 := ae_summable_markOcc_killed hW hγd ha ht₀ hℓ hZ hφ.meas hη hA₁ hφ.one (w := fun _ => w)
    (fun _ => hwm) (B := ∫⁻ x, ‖w x‖ₑ) (fun _ => le_rfl) hwi.2.ne T
  have hA2 := ae_summable_markOcc_killed hW hγd ha ht₀ hℓ hZ (φ := fun u (_ : 𝒵) => m u) hφmm hη hA₁ hφm1
    (w := fun _ => w) (fun _ => hwm) (B := ∫⁻ x, ‖w x‖ₑ) (fun _ => le_rfl) hwi.2.ne T
  -- (1) a.s. `J_T − J̄_T = Σ_n ∫ w U_{t_n}(T, φ)`
  have hsum : ∀ᵐ ω ∂P, HasSum (fun n : ℕ => ∫ x, w x * centVar P W γ γ a (t₀ + n * ℓ) T φ ν (Z n) x ω)
      (occJ P W γ γ a t₀ ℓ T φ Z w ω - occJbar P W γ γ a t₀ ℓ T m w ω) := by
    filter_upwards [hA1, hA2] with ω hω1 hω2
    obtain ⟨-, hint, hs1⟩ := hω1
    obtain ⟨-, -, hs2⟩ := hω2
    have hsM : Summable fun n : ℕ => markOcc P W γ a (t₀ + n * ℓ) T φ (Z n) w ω :=
      Summable.of_norm_bounded hs1 fun n => by
        rw [Real.norm_eq_abs, MinkowskiContent.Occupation.markOcc]; exact abs_integral_le_integral_abs
    have hqe : ∀ n : ℕ, occ P W γ a (t₀ + n * ℓ) (qFun γ T m) w ω =
        Real.exp (-(γ * T)) * ∫ x, w x * markVar P W γ a (t₀ + n * ℓ) T (fun u (_ : 𝒵) => m u) (Z n) x ω := by
      intro n
      rw [MinkowskiContent.Filtration.occ, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x =>
        mul_stepVar_qFun_eq P W γ a (htn n) T m (Z n) w x ω)
    have hsO : Summable fun n : ℕ => occ P W γ a (t₀ + n * ℓ) (qFun γ T m) w ω := by
      simp_rw [hqe]
      refine Summable.mul_left _ (Summable.of_norm_bounded hs2 fun n => ?_)
      rw [Real.norm_eq_abs]; exact abs_integral_le_integral_abs
    have hqb : ∀ y, |qFun γ T m y| ≤ A₁ := MinkowskiContent.Occupation.abs_qFun_le_const hγ.le hη.le hmA
    have hXe : ∀ n : ℕ, ∫ x, w x * centVar P W γ γ a (t₀ + n * ℓ) T φ ν (Z n) x ω =
        Real.exp (-(γ * T)) * markOcc P W γ a (t₀ + n * ℓ) T φ (Z n) w ω -
          occ P W γ a (t₀ + n * ℓ) (qFun γ T m) w ω := by
      intro n
      have e : ∀ x, w x * centVar P W γ γ a (t₀ + n * ℓ) T φ ν (Z n) x ω = Real.exp (-(γ * T)) *
          (w x * markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω) -
            w x * stepVar P W γ a (t₀ + n * ℓ) (qFun γ T m) x ω :=
        fun x => by simp only [centVar, hmdef]; ring
      rw [integral_congr_ae (Eventually.of_forall e), integral_sub ((hint n).const_mul _)
        (MinkowskiContent.Occupation.integrable_mul_stepVar γ a _ hqb hwi (ht := htn n)
          (MinkowskiContent.Occupation.measurable_qFun γ T hmm) ω), integral_const_mul]
      rfl
    simp_rw [hXe]
    exact (hsM.hasSum.mul_left _).sub hsO.hasSum
  -- (2) a.s. absolute convergence of `Σ_n ∫ |w U_{t_n}(T, φ)|`
  have hUe : ∀ (n : ℕ) x ω, w x * centVar P W γ γ a (t₀ + n * ℓ) T φ ν (Z n) x ω =
      Real.exp (-(γ * T)) * (w x * markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω) -
        Real.exp (-(γ * T)) * (w x * markVar P W γ a (t₀ + n * ℓ) T (fun u (_ : 𝒵) => m u) (Z n) x ω) := by
    intro n x ω
    rw [← mul_stepVar_qFun_eq P W γ a (htn n) T m (Z n) w x ω]
    simp only [centVar, hmdef]; ring
  have hUfin : ∀ᵐ ω ∂P,
      ∑' n : ℕ, ∫⁻ x, ‖w x * centVar P W γ γ a (t₀ + n * ℓ) T φ ν (Z n) x ω‖ₑ ≠ ∞ := by
    filter_upwards [hA1, hA2] with ω hω1 hω2
    set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(γ * T))) with hc
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := c) ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨hω1.1.ne, hω2.1.ne⟩)) ?_
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    have hm1 : Measurable fun x => ‖w x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ :=
      hwm.enorm.mul ((MinkowskiContent.Occupation.measurable_markVar_uncurry γ a (htn n) T hφ.meas
        (hZ.meas n)).comp measurable_prodMk_right).enorm
    calc ∫⁻ x, ‖w x * centVar P W γ γ a (t₀ + n * ℓ) T φ ν (Z n) x ω‖ₑ
        ≤ ∫⁻ x, (c * (‖w x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) +
            c * (‖w x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T (fun u (_ : 𝒵) => m u) (Z n) x ω‖ₑ)) := by
          refine lintegral_mono fun x => ?_
          rw [hUe]
          refine enorm_sub_le.trans (le_of_eq ?_)
          rw [enorm_mul, enorm_mul, enorm_mul, enorm_mul, hc, Real.enorm_of_nonneg (Real.exp_pos _).le]
      _ = c * ((∫⁻ x, ‖w x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) +
            ∫⁻ x, ‖w x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T (fun u (_ : 𝒵) => m u) (Z n) x ω‖ₑ) := by
          rw [lintegral_add_left (hm1.const_mul c), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_add]
  -- (3) a.s. regrouping into unit pieces
  set Xj : ℤ → Ω → ℝ := fun j ω =>
    ∑' n : ℕ, ∫ x, w x * centVar P W γ γ a (t₀ + n * ℓ) (T + j) (unitPiece φ j) ν (Z n) x ω with hXj
  have hdec : ∀ᵐ ω ∂P, HasSum (fun j : ℤ => Real.exp (γ * j) * Xj j ω)
      (occJ P W γ γ a t₀ ℓ T φ Z w ω - occJbar P W γ γ a t₀ ℓ T m w ω) := by
    filter_upwards [hsum, hUfin] with ω hω1 hω2
    have h := hasSum_tsum_integral_of_fiber (μ := volume)
      (U := fun n x => w x * centVar P W γ γ a (t₀ + n * ℓ) T φ ν (Z n) x ω)
      (F := fun n j x => Real.exp (γ * j) *
        (w x * centVar P W γ γ a (t₀ + n * ℓ) (T + j) (unitPiece φ j) ν (Z n) x ω))
      (fun n j => (measurable_const.mul (hwm.mul ((MinkowskiContent.Occupation.measurable_centVar_uncurry γ a
        (htn n) γ (T + j) (measurable_unitPiece hφ.meas j) ν (hZ.meas n)).comp
          measurable_prodMk_right))).aestronglyMeasurable)
      (fun n x => hasSum_exp_mul_centVar_unitPiece P W γ a (htn n) T φ ν (Z n) w x ω)
      (fun n x => tsum_enorm_exp_mul_centVar_unitPiece P W γ a (htn n) T φ ν (Z n) w x ω) hω2
    rw [hω1.tsum_eq] at h
    refine h.congr_fun fun j => ?_
    simp only [hXj, integral_const_mul, tsum_mul_left]
  refine ⟨hdec, ?_⟩
  -- (4) Minkowski over `j ∈ ℤ` and (11.8) for every unit piece
  set K₀ := C₈ * ((Ap * Real.exp η) ^ (1 / p) * Real.exp (-((p - 1) * γ * T / p)) * (1 + T) ^ (2 - 2 / p))
    with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hXjm : ∀ j, Measurable (Xj j) := fun j => Measurable.tsum fun n =>
    (((hwm.comp measurable_fst).mul (MinkowskiContent.Occupation.measurable_centVar_uncurry γ a (htn n) γ (T + j)
      (measurable_unitPiece hφ.meas j) ν (hZ.meas n))).stronglyMeasurable.integral_prod_left).measurable
  set f : ℤ → Ω → ℝ≥0∞ := fun j ω => ENNReal.ofReal (Real.exp (γ * j)) * ‖Xj j ω‖ₑ with hf
  have hfm : ∀ j, AEMeasurable (f j) P := fun j => (measurable_const.mul (hXjm j).enorm).aemeasurable
  have hpt : ∀ᵐ ω ∂P, ‖occJ P W γ γ a t₀ ℓ T φ Z w ω - occJbar P W γ γ a t₀ ℓ T m w ω‖ₑ ≤ ∑' j, f j ω := by
    filter_upwards [hdec] with ω hω
    rw [← hω.tsum_eq]
    refine enorm_tsum_le_tsum_enorm.trans (le_of_eq ?_)
    refine tsum_congr fun j => ?_
    rw [enorm_mul, Real.enorm_of_nonneg (Real.exp_pos _).le]
  have hj : ∀ j : ℤ, (∫⁻ ω, f j ω ^ p ∂P) ^ (1 / p) ≤ ENNReal.ofReal (K₀ * g j) := by
    intro j
    rw [hf]
    simp only
    rw [lintegral_const_mul_rpow_rpow hp0 ENNReal.ofReal_ne_top]
    rcases lt_or_ge (T + j) (-1) with hlt | hge
    · have h0 : ∀ ω, Xj j ω = 0 := fun ω =>
        (h₈ Z ν (unitPiece φ j) (Ap * Real.exp η * Real.exp (-(γ * j) - η * |(j : ℝ)|)) hZ
          (measurable_unitPiece hφ.meas j) (unitPiece_eq_zero φ j)
          (lintegral_unitPiece_rpow_le hγ.le hη.le hp0 hAp hφ j)).2 (T + j) hlt ω
      simp only [h0, enorm_zero, ENNReal.zero_rpow_of_pos hp0, lintegral_zero,
        ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / p), mul_zero]
      exact bot_le
    · have hB0 : 0 ≤ Ap * Real.exp η * Real.exp (-(γ * j) - η * |(j : ℝ)|) := by positivity
      have h1 := (h₈ Z ν (unitPiece φ j) (Ap * Real.exp η * Real.exp (-(γ * j) - η * |(j : ℝ)|)) hZ
          (measurable_unitPiece hφ.meas j) (unitPiece_eq_zero φ j)
          (lintegral_unitPiece_rpow_le hγ.le hη.le hp0 hAp hφ j)).1 (T + j) hge
      refine (mul_le_mul' le_rfl h1).trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg hB0 (by positivity), ← ENNReal.ofReal_mul hC₈,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := exp_mul_unit_bound_le (γ := γ) (η := η) hp1 (by linarith) hAp hT j
      calc Real.exp (γ * j) * (C₈ * (Ap * Real.exp η * Real.exp (-(γ * j) - η * |(j : ℝ)|)) ^ (1 / p) *
            ((1 + max (T + j) 0) ^ (2 - 2 / p) * Real.exp (-((p - 1) * γ * (T + j) / p))))
          = C₈ * (Real.exp (γ * j) * ((Ap * Real.exp η * Real.exp (-(γ * j) - η * |(j : ℝ)|)) ^ (1 / p) *
            ((1 + max (T + j) 0) ^ (2 - 2 / p) * Real.exp (-((p - 1) * γ * (T + j) / p))))) := by ring
        _ ≤ C₈ * ((Ap * Real.exp η) ^ (1 / p) * Real.exp (-((p - 1) * γ * T / p)) * (1 + T) ^ (2 - 2 / p) *
            (Real.exp (-(η / p * |(j : ℝ)|)) * (1 + |(j : ℝ)|))) := mul_le_mul_of_nonneg_left h2 hC₈
        _ = K₀ * g j := by rw [hK₀, hg]; ring
  -- Minkowski
  set e : ℕ ≃ ℤ := Equiv.intEquivNat.symm with he
  have hM := lintegral_tsum_rpow_le (μ := P) hp1.le (f := fun k => f (e k)) fun k => hfm (e k)
  have hsum' : ∀ ω, ∑' k, f (e k) ω = ∑' j, f j ω := fun ω => e.tsum_eq (fun j => f j ω)
  simp_rw [hsum'] at hM
  have hsum'' : ∑' k, (∫⁻ ω, f (e k) ω ^ p ∂P) ^ (1 / p) = ∑' j, (∫⁻ ω, f j ω ^ p ∂P) ^ (1 / p) :=
    e.tsum_eq (fun j => (∫⁻ ω, f j ω ^ p ∂P) ^ (1 / p))
  rw [hsum''] at hM
  have hS : ∑' j, (∫⁻ ω, f j ω ^ p ∂P) ^ (1 / p) ≤ ENNReal.ofReal (K₀ * G) := by
    refine (ENNReal.tsum_le_tsum hj).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hK₀0 (hg0 j)) (hgs.mul_left K₀), tsum_mul_left]
  have hL : (∫⁻ ω, ‖occJ P W γ γ a t₀ ℓ T φ Z w ω - occJbar P W γ γ a t₀ ℓ T m w ω‖ₑ ^ p ∂P) ^ (1 / p) ≤
      ENNReal.ofReal (K₀ * G) := by
    refine le_trans ?_ (hM.trans hS)
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
    filter_upwards [hpt] with ω hω
    exact ENNReal.rpow_le_rpow hω hp0.le
  have hfinal := ENNReal.rpow_le_rpow hL hp0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK₀0 hG0) hp0.le] at hfinal
  refine hfinal.trans (le_of_eq ?_)
  congr 1
  rw [hK₀, unit_bound_rpow_eq hp1 hC₈ hAp hT hG0]

/-! ## Monotone interpolation (node `#monotone-interpolation`) -/

/-- **Graph node `MK:thm11.2#monotone-interpolation`** (MK l. 1751–1754; deterministic): let `γ > 0`, `T_j ↑ ∞` with
`T_{j+1} − T_j → 0`, and `T ↦ U_T = e^{γT} J_T` nonnegative and nondecreasing. Then
`e^{−γ(T_{j+1}−T_j)} J_{T_j} ≤ J_T ≤ e^{γ(T_{j+1}−T_j)} J_{T_{j+1}}` for `T_j ≤ T ≤ T_{j+1}`, and if `J_{T_j} → L` then
`J_T → L` as real `T → ∞`. -/
theorem thm11_2_monotone_interpolation {γ : ℝ} (hγ : 0 < γ) {f : ℝ → ℝ} {L : ℝ} {τ : ℕ → ℝ}
    (hτm : Monotone τ) (hτ : Tendsto τ atTop atTop) (hgap : Tendsto (fun j => τ (j + 1) - τ j) atTop (𝓝 0))
    (hU0 : ∀ T, 0 ≤ Real.exp (γ * T) * f T) (hUm : Monotone fun T => Real.exp (γ * T) * f T)
    (hlim : Tendsto (fun j => f (τ j)) atTop (𝓝 L)) :
    (∀ j T, τ j ≤ T → T ≤ τ (j + 1) →
      Real.exp (-(γ * (τ (j + 1) - τ j))) * f (τ j) ≤ f T ∧
        f T ≤ Real.exp (γ * (τ (j + 1) - τ j)) * f (τ (j + 1))) ∧
    Tendsto f atTop (𝓝 L) := by
  have hfU : ∀ T, f T = Real.exp (-(γ * T)) * (Real.exp (γ * T) * f T) := fun T => by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hsand : ∀ j T, τ j ≤ T → T ≤ τ (j + 1) →
      Real.exp (-(γ * (τ (j + 1) - τ j))) * f (τ j) ≤ f T ∧
        f T ≤ Real.exp (γ * (τ (j + 1) - τ j)) * f (τ (j + 1)) := by
    intro j T h1 h2
    constructor
    · calc Real.exp (-(γ * (τ (j + 1) - τ j))) * f (τ j)
          = Real.exp (-(γ * (τ (j + 1) - τ j)) + -(γ * τ j)) * (Real.exp (γ * τ j) * f (τ j)) := by
            rw [Real.exp_add, mul_assoc, ← hfU]
        _ ≤ Real.exp (-(γ * T)) * (Real.exp (γ * T) * f T) := by
            refine mul_le_mul (Real.exp_le_exp.2 ?_) (hUm h1) (hU0 _) (Real.exp_pos _).le
            nlinarith
        _ = f T := (hfU T).symm
    · calc f T = Real.exp (-(γ * T)) * (Real.exp (γ * T) * f T) := hfU T
        _ ≤ Real.exp (γ * (τ (j + 1) - τ j) + -(γ * τ (j + 1))) *
              (Real.exp (γ * τ (j + 1)) * f (τ (j + 1))) := by
            refine mul_le_mul (Real.exp_le_exp.2 ?_) (hUm h2) (hU0 _) (Real.exp_pos _).le
            nlinarith
        _ = Real.exp (γ * (τ (j + 1) - τ j)) * f (τ (j + 1)) := by rw [Real.exp_add, mul_assoc, ← hfU]
  refine ⟨hsand, ?_⟩
  classical
  have hex : ∀ T : ℝ, ∃ j, T < τ (j + 1) := fun T =>
    (((tendsto_add_atTop_iff_nat 1).2 hτ).eventually_gt_atTop T).exists
  set jT : ℝ → ℕ := fun T => Nat.find (hex T) with hjT
  have hup : ∀ T, T < τ (jT T + 1) := fun T => Nat.find_spec (hex T)
  have hlow : ∀ T, τ 0 ≤ T → τ (jT T) ≤ T := by
    intro T hT
    rcases hk : jT T with _ | k
    · simpa using hT
    · have hk' : Nat.find (hex T) = k + 1 := hk
      exact not_lt.1 (Nat.find_min (hex T) (by omega))
  have hjTt : Tendsto jT atTop atTop := by
    refine tendsto_atTop.2 fun N => (eventually_ge_atTop (τ N)).mono fun T hT => ?_
    by_contra hlt
    rw [not_le] at hlt
    have h1 := hup T
    have h2 : τ (jT T + 1) ≤ τ N := hτm (by omega)
    linarith
  have hg : Tendsto (fun T => γ * (τ (jT T + 1) - τ (jT T))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hgap.comp hjTt).const_mul γ
  have hL1 : Tendsto (fun T => Real.exp (-(γ * (τ (jT T + 1) - τ (jT T)))) * f (τ (jT T))) atTop (𝓝 L) := by
    have hgn : Tendsto (fun T => -(γ * (τ (jT T + 1) - τ (jT T)))) atTop (𝓝 0) := by simpa using hg.neg
    have he := (Real.continuous_exp.tendsto 0).comp hgn
    rw [Real.exp_zero] at he
    simpa using he.mul (hlim.comp hjTt)
  have hL2 : Tendsto (fun T => Real.exp (γ * (τ (jT T + 1) - τ (jT T))) * f (τ (jT T + 1))) atTop (𝓝 L) := by
    have he := (Real.continuous_exp.tendsto 0).comp hg
    rw [Real.exp_zero] at he
    have hl2 : Tendsto (fun T => f (τ (jT T + 1))) atTop (𝓝 L) := (hlim.comp (tendsto_add_atTop_nat 1)).comp hjTt
    simpa using he.mul hl2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL1 hL2
    ((eventually_ge_atTop (τ 0)).mono fun T hT => (hsand _ T (hlow T hT) (hup T).le).1)
    ((eventually_ge_atTop (τ 0)).mono fun T hT => (hsand _ T (hlow T hT) (hup T).le).2)

/-- The sequence `T_j = √j + b` is nondecreasing, tends to `∞`, and its gaps tend to `0`. -/
theorem sqrt_add_seq (b : ℝ) :
    Monotone (fun j : ℕ => √(j : ℝ) + b) ∧ Tendsto (fun j : ℕ => √(j : ℝ) + b) atTop atTop ∧
      Tendsto (fun j : ℕ => (√((j + 1 : ℕ) : ℝ) + b) - (√(j : ℝ) + b)) atTop (𝓝 0) := by
  refine ⟨fun i j hij => by dsimp only; exact add_le_add (Real.sqrt_le_sqrt (Nat.cast_le.2 hij)) le_rfl,
    tendsto_atTop_add_const_right _ b (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop), ?_⟩
  simp only [add_sub_add_right_eq_sub]
  have hle : ∀ j : ℕ, √((j + 1 : ℕ) : ℝ) - √(j : ℝ) ≤ 1 / √((j + 1 : ℕ) : ℝ) := by
    intro j
    have hpos : 0 < √((j + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    rw [le_div_iff₀ hpos]
    have h1 : √((j + 1 : ℕ) : ℝ) * √((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by
      rw [Real.mul_self_sqrt (by positivity)]; push_cast; ring
    have h2 : 0 ≤ √(j : ℝ) := Real.sqrt_nonneg _
    have h3 : √(j : ℝ) * √(j : ℝ) = j := Real.mul_self_sqrt (by positivity)
    have h4 : √(j : ℝ) ≤ √((j + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ j)
    nlinarith [mul_le_mul_of_nonneg_left h4 h2]
  have h0 : ∀ j : ℕ, 0 ≤ √((j + 1 : ℕ) : ℝ) - √(j : ℝ) := fun j =>
    sub_nonneg.2 (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ j))
  have hinv : Tendsto (fun j : ℕ => 1 / √((j + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
    refine this.congr fun j => ?_
    simp [Function.comp_def]
  exact squeeze_zero h0 hle hinv

/-! ## Almost-sure limits from the moment bound (node `#almost-sure-limits`) -/

/-- **Chebyshev + Borel–Cantelli along `T_j = √j + b`** (MK l. 1750–1751): a moment bound of the shape (11.3) for `T ≥ 1`
gives `J_{√j + b} → L` almost surely, for every real `b`. -/
theorem ae_tendsto_sqrt_of_moment_bound {J : ℝ → Ω → ℝ} {L : Ω → ℝ} {C c₀ γ p A₁ Ap : ℝ} (hC : 0 ≤ C)
    (hc₀ : 0 < c₀) (hγ : 0 < γ) (hp1 : 1 < p) (hp2 : p ≤ 2) (hA₁ : 0 ≤ A₁) (hAp : 0 ≤ Ap)
    (hJm : ∀ T, AEMeasurable (J T) P) (hLm : AEMeasurable L P)
    (hJ : ∀ T : ℝ, 1 ≤ T → ∫⁻ ω, ‖J T ω - L ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal (C * (A₁ ^ p * Real.exp (-(c₀ * p * T)) +
      Ap * (1 + T) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * T))))) (b : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => J (√(j : ℝ) + b) ω) atTop (𝓝 (L ω)) := by
  have hp0 : 0 < p := by linarith
  set j₀ := ⌈(|b| + 1) ^ 2⌉₊ with hj₀
  have hTk : ∀ k : ℕ, 1 ≤ √((k + j₀ : ℕ) : ℝ) + b := by
    intro k
    have h1 : |b| + 1 ≤ √((k + j₀ : ℕ) : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ |b| + 1)]
      exact Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_left j₀ k))
    linarith [neg_abs_le b]
  set F : ℕ → ℝ := fun j => C * (A₁ ^ p * Real.exp (-(c₀ * p * (√(j : ℝ) + b))) +
    Ap * (1 + (√(j : ℝ) + b)) ^ p * Real.exp (-((p - 1) * γ * (√(j : ℝ) + b)))) with hF
  have hFs : Summable F := (summable_nat_add_iff (f := F) ⌈b ^ 2⌉₊).1
    (MinkowskiContent.Occupation.summable_boundB (C := C) (b := b) hc₀ hγ hp1 hp2 hA₁ hAp)
  have hFs' : Summable fun k => F (k + j₀) := (summable_nat_add_iff j₀).2 hFs
  have hFnn : ∀ k, 0 ≤ F (k + j₀) := fun k =>
    mul_nonneg hC (add_nonneg (mul_nonneg (Real.rpow_nonneg hA₁ _) (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg hAp (Real.rpow_nonneg (by linarith [hTk k]) _)) (Real.exp_pos _).le))
  set X : ℕ → Ω → ℝ := fun k ω => J (√((k + j₀ : ℕ) : ℝ) + b) ω - L ω with hX
  have hXm : ∀ k, AEMeasurable (X k) P := fun k => (hJm _).sub hLm
  have hfin : ∑' k, ∫⁻ ω, ‖X k ω‖ₑ ^ p ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => (hJ _ (hTk k)).trans
      (ENNReal.ofReal_le_ofReal (?_ : _ ≤ F (k + j₀))))
    · rw [← ENNReal.ofReal_tsum_of_nonneg hFnn hFs']
      exact ENNReal.ofReal_ne_top
    · have hT1 : 1 ≤ 1 + (√((k + j₀ : ℕ) : ℝ) + b) := by linarith [hTk k]
      have hpow : (1 + (√((k + j₀ : ℕ) : ℝ) + b)) ^ (2 * p - 2) ≤ (1 + (√((k + j₀ : ℕ) : ℝ) + b)) ^ p :=
        Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      simp only [hF]
      gcongr
  filter_upwards [MinkowskiContent.Occupation.ae_tendsto_zero_of_tsum_lintegral_ne_top hp0 hXm hfin] with ω hω
  rw [← tendsto_add_atTop_iff_nat j₀]
  have h := hω.add_const (L ω)
  simp only [hX, sub_add_cancel, zero_add] at h
  exact h

/-- `H^a_∞(w)` is almost everywhere measurable (an a.s. limit of the measurable `occ(n, h₀)`). -/
theorem aemeasurable_of_isHarmLimCrit {γ a : ℝ} {Hinf : (Rd d → ℝ) → Ω → ℝ}
    (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf) {w : Rd d → ℝ} (hwm : Measurable w)
    (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) : AEMeasurable (Hinf w) P := by
  have hh : Measurable (CriticalCase.Chaos.harmonicH0 γ) := by
    show Measurable fun y : ℝ => y * Real.exp (-(γ * y))
    fun_prop
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun n : ℕ => occ P W γ a n (CriticalCase.Chaos.harmonicH0 γ) w)
    (fun n => (MinkowskiContent.Filtration.measurable_occ γ a (Nat.cast_nonneg n) hh hwm).aemeasurable) ?_
  filter_upwards [hH w hwm ⟨Cw, hCw⟩ hwc] with ω hω
  exact hω.comp tendsto_natCast_atTop_atTop

/-! ## Conditional on OCC-A's headline (plan rule D-6): (11.3), almost-sure limits, Theorem 11.2 -/

-- The binder names inside `hOCCA` are OCC-A's verbatim plan statement; they are not referenced.
set_option linter.unusedVariables false in
/-- **Graph node `MK:eq11.3`** ((11.3) at δ = 0, MK l. 1566–1588, 1749), conditional on OCC-A's plan headline
`lintegral_sq_occJbar_sub_le_crit` (binder `hOCCA`, verbatim): constants `C ≥ 0`, `c₀ > 0` chosen before the marks, `φ`,
`A₁`, `A_p`, with `E|J_T − c_φ H^a_∞(w)|^p ≤ C [A₁^p e^{−c₀pT} + A_p (1+T)^{2p−2} e^{−(p−1)γT}]` for every `T ≥ 0`
(the graph contract asks `T ≥ 1`). Route: Minkowski in `L^p` of `J_T − J̄_T` (`thm11_2_general_characteristic`) and of
`J̄_T − c_φ H^a_∞(w)` (OCC-A, with `L^p ≤ L²` for `p ≤ 2`). -/
theorem eq11_3_of
    (hOCCA : ∀ {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
      (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
      {a : ℝ} (ha : 0 < a) {ℓ : ℝ} (hℓ : 0 < ℓ) {η : ℝ} (hη : 0 < η) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {w : Rd d → ℝ}
      (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
      {Hinf : (Rd d → ℝ) → Ω → ℝ} (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf),
      ∃ C c₀ : ℝ, 0 ≤ C ∧ 0 < c₀ ∧ ∀ (m : ℝ → ℝ) (A : ℝ), Measurable m →
        (∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) → ∀ T : ℝ, 0 ≤ T →
          ∫⁻ ω, ENNReal.ofReal ((occJbar P W γ γ a t₀ ℓ T m w ω - mConst γ ℓ m * Hinf w ω) ^ 2) ∂P ≤
            ENNReal.ofReal (C * A ^ 2 * Real.exp (-(2 * c₀ * T))))
    (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (R : ℝ) {η p : ℝ} (hp1 : 1 < p) (hp2 : p < 3 / 2)
    (hη : 0 < η) {w : Rd d → ℝ} (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    {Hinf : (Rd d → ℝ) → Ω → ℝ} (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 0 < c₀ ∧ ∀ {𝒵 : Type} [MeasurableSpace 𝒵] (Z : ℕ → Rd d → Ω → 𝒵) (ν : Measure 𝒵)
      (φ : ℝ → 𝒵 → ℝ) (A₁ Ap : ℝ), IsMarks P W R t₀ ℓ Z ν → IsEnvelope ν φ γ η p A₁ Ap → 0 ≤ A₁ → 0 ≤ Ap →
      ∀ T : ℝ, 0 ≤ T →
        ∫⁻ ω, ‖occJ P W γ γ a t₀ ℓ T φ Z w ω - charConst γ ℓ ν φ * Hinf w ω‖ₑ ^ p ∂P ≤
          ENNReal.ofReal (C * (A₁ ^ p * Real.exp (-(c₀ * p * T)) +
            Ap * (1 + T) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * T)))) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨Cg, hCg, hgen⟩ := thm11_2_general_characteristic hW hγ hγd ha ht₀ hℓ R hp1 hp2 hη hwm hwc hCw
  obtain ⟨CA, c₀, hCA, hc₀, hA⟩ := hOCCA hW hγ hγd ha hℓ hη ht₀ hwm hwc hCw hH
  refine ⟨2 ^ (p - 1) * (Cg + CA ^ (p / 2)), c₀, by positivity, hc₀,
    fun {𝒵} _ Z ν φ A₁ Ap hZ hφ hA₁ hAp T hT => ?_⟩
  have := hW.isProbabilityMeasure
  have hν : IsProbabilityMeasure ν := (hZ.law 0 0) ▸ (Measure.isProbabilityMeasure_map_iff
    (MinkowskiContent.Occupation.measurable_of_wnsSigma (hZ.loc 0 0)).aemeasurable).2 inferInstance
  have hmm := MinkowskiContent.Occupation.measurable_meanChar ν hφ.meas
  have hmA := MinkowskiContent.Occupation.abs_meanChar_le hA₁ hφ
  set m := meanChar ν φ with hmdef
  set J := occJ P W γ γ a t₀ ℓ T φ Z w with hJ
  set Jb := occJbar P W γ γ a t₀ ℓ T m w with hJb
  set H := Hinf w with hHdef
  set c := charConst γ ℓ ν φ with hc
  have hJm : Measurable J :=
    MinkowskiContent.Occupation.measurable_occJW γ a ht₀ hℓ γ T hφ.meas hZ.meas fun _ => hwm
  have hJbm : Measurable Jb := MinkowskiContent.Occupation.measurable_occJbar γ a ht₀ hℓ γ T hmm hwm
  have hHm : AEMeasurable H P := aemeasurable_of_isHarmLimCrit hH hwm hwc hCw
  set x := ENNReal.ofReal (Cg * Ap * (1 + T) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * T))) with hx
  set y := ENNReal.ofReal (CA * A₁ ^ 2 * Real.exp (-(2 * c₀ * T))) with hy
  have h1 : eLpNorm (fun ω => J ω - Jb ω) (ENNReal.ofReal p) P ≤ x ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    exact ENNReal.rpow_le_rpow ((hgen Z ν φ A₁ Ap hZ hφ hA₁ hAp).2 T hT).2 (by positivity)
  have h2 : eLpNorm (fun ω => Jb ω - c * H ω) (ENNReal.ofReal p) P ≤ y ^ (1 / (2 : ℝ)) := by
    have hle : ENNReal.ofReal p ≤ 2 := by
      rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal (by linarith)
    refine (eLpNorm_le_eLpNorm_of_exponent_le hle
      (hJbm.aemeasurable.sub (aemeasurable_const.mul hHm)).aestronglyMeasurable).trans ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
    refine ENNReal.rpow_le_rpow (le_of_eq_of_le (lintegral_congr fun ω => ?_)
      (hA m A₁ hmm hmA T hT)) (by norm_num)
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
      Real.rpow_two, sq_abs]
    rfl
  have h3 : eLpNorm (fun ω => J ω - c * H ω) (ENNReal.ofReal p) P ≤ x ^ (1 / p) + y ^ (1 / (2 : ℝ)) := by
    have e : (fun ω => J ω - c * H ω) = (fun ω => J ω - Jb ω) + fun ω => Jb ω - c * H ω := by
      funext ω; simp only [Pi.add_apply]; ring
    rw [e]
    exact (eLpNorm_add_le (hJm.sub hJbm).aestronglyMeasurable
      (hJbm.aemeasurable.sub (aemeasurable_const.mul hHm)).aestronglyMeasurable
      (by simpa using hp1.le)).trans (add_le_add h1 h2)
  have hEq : ∫⁻ ω, ‖J ω - c * H ω‖ₑ ^ p ∂P = eLpNorm (fun ω => J ω - c * H ω) (ENNReal.ofReal p) P ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  rw [hEq]
  calc eLpNorm (fun ω => J ω - c * H ω) (ENNReal.ofReal p) P ^ p
      ≤ (x ^ (1 / p) + y ^ (1 / (2 : ℝ))) ^ p := ENNReal.rpow_le_rpow h3 hp0.le
    _ ≤ 2 ^ (p - 1) * ((x ^ (1 / p)) ^ p + (y ^ (1 / (2 : ℝ))) ^ p) :=
        ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp1.le
    _ = 2 ^ (p - 1) * (x + y ^ (p / 2)) := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
        congr 3; ring
    _ = ENNReal.ofReal (2 ^ (p - 1) * (Cg * Ap * (1 + T) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * T)) +
          CA ^ (p / 2) * A₁ ^ p * Real.exp (-(c₀ * p * T)))) := by
        rw [hx, hy, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
          ENNReal.ofReal_rpow_of_nonneg zero_le_two (by linarith), ← ENNReal.ofReal_mul (by positivity)]
        congr 3
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hCA (sq_nonneg _),
          ← Real.rpow_natCast, ← Real.rpow_mul hA₁, ← Real.exp_mul]
        rw [show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring, show -(2 * c₀ * T) * (p / 2) = -(c₀ * p * T) by ring]
    _ ≤ ENNReal.ofReal (2 ^ (p - 1) * (Cg + CA ^ (p / 2)) *
          (A₁ ^ p * Real.exp (-(c₀ * p * T)) + Ap * (1 + T) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * T)))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h2' : 0 ≤ (2 : ℝ) ^ (p - 1) := by positivity
        have hX1 : 0 ≤ A₁ ^ p * Real.exp (-(c₀ * p * T)) := by positivity
        have hX2 : 0 ≤ Ap * (1 + T) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * T)) := by positivity
        have hM : 0 ≤ CA ^ (p / 2) := by positivity
        calc 2 ^ (p - 1) * (Cg * Ap * (1 + T) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * T)) +
              CA ^ (p / 2) * A₁ ^ p * Real.exp (-(c₀ * p * T)))
            = 2 ^ (p - 1) * (Cg * (Ap * (1 + T) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * T))) +
              CA ^ (p / 2) * (A₁ ^ p * Real.exp (-(c₀ * p * T)))) := by ring
          _ ≤ 2 ^ (p - 1) * ((Cg + CA ^ (p / 2)) * (A₁ ^ p * Real.exp (-(c₀ * p * T)) +
              Ap * (1 + T) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * T)))) := by
              gcongr
              nlinarith [mul_nonneg hCg hX1, mul_nonneg hM hX2]
          _ = _ := by ring

-- The binder names inside `hOCCA` are OCC-A's verbatim plan statement; they are not referenced.
set_option linter.unusedVariables false in
/-- **Graph node `MK:thm11.2#almost-sure-limits`** (MK l. 1588–1590, 1750–1751), conditional on OCC-A's headline: for every
real `b`, almost surely `J_{√j + b} → c_φ H^a_∞(w)` (`j → ∞`). -/
theorem thm11_2_almost_sure_limits_of
    (hOCCA : ∀ {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
      (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
      {a : ℝ} (ha : 0 < a) {ℓ : ℝ} (hℓ : 0 < ℓ) {η : ℝ} (hη : 0 < η) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {w : Rd d → ℝ}
      (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
      {Hinf : (Rd d → ℝ) → Ω → ℝ} (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf),
      ∃ C c₀ : ℝ, 0 ≤ C ∧ 0 < c₀ ∧ ∀ (m : ℝ → ℝ) (A : ℝ), Measurable m →
        (∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) → ∀ T : ℝ, 0 ≤ T →
          ∫⁻ ω, ENNReal.ofReal ((occJbar P W γ γ a t₀ ℓ T m w ω - mConst γ ℓ m * Hinf w ω) ^ 2) ∂P ≤
            ENNReal.ofReal (C * A ^ 2 * Real.exp (-(2 * c₀ * T))))
    (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (R : ℝ) {η p : ℝ} (hp1 : 1 < p) (hp2 : p < 3 / 2)
    (hη : 0 < η) {w : Rd d → ℝ} (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    {Hinf : (Rd d → ℝ) → Ω → ℝ} (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf)
    {𝒵 : Type} [MeasurableSpace 𝒵] {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵} (hZ : IsMarks P W R t₀ ℓ Z ν)
    {φ : ℝ → 𝒵 → ℝ} {A₁ Ap : ℝ} (hφ : IsEnvelope ν φ γ η p A₁ Ap) (hA₁ : 0 ≤ A₁) (hAp : 0 ≤ Ap) (b : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => occJ P W γ γ a t₀ ℓ (√(j : ℝ) + b) φ Z w ω) atTop
      (𝓝 (charConst γ ℓ ν φ * Hinf w ω)) := by
  obtain ⟨C, c₀, hC, hc₀, h⟩ := eq11_3_of hOCCA hW hγ hγd ha ht₀ hℓ R hp1 hp2 hη hwm hwc hCw hH
  exact ae_tendsto_sqrt_of_moment_bound (J := fun T ω => occJ P W γ γ a t₀ ℓ T φ Z w ω)
    (L := fun ω => charConst γ ℓ ν φ * Hinf w ω) hC hc₀ hγ hp1 (by linarith) hA₁ hAp
    (fun T => (MinkowskiContent.Occupation.measurable_occJW γ a ht₀ hℓ γ T hφ.meas hZ.meas
      fun _ => hwm).aemeasurable)
    (aemeasurable_const.mul (aemeasurable_of_isHarmLimCrit hH hwm hwc hCw))
    (fun T hT => h Z ν φ A₁ Ap hZ hφ hA₁ hAp T (by linarith)) b

-- The binder names inside `hOCCA` are OCC-A's verbatim plan statement; they are not referenced.
set_option linter.unusedVariables false in
/-- **Graph node `MK:thm11.2`** (Theorem 11.2 at δ = 0; MK-C's `theorem11_2_crit` form with the graph's factor
`(1+T)^{2p−2}` and the characterized limit), conditional on OCC-A's headline: there are `C ≥ 0`, `c₀ > 0` (depending only
on `a, d, γ, ℓ, p, η, R, t₀, w`) such that for every mark family, characteristic and envelope constants:
* **(i)** for every `T`, `E Σ_n ∫ |w(x)| e^{dt_n} 1{t_n<τ_a(x)} |φ(Y^a_{t_n}(x) − T, Z_n(x))| dx
  ≤ ‖w‖₁ e^{−γa}(1+a) K (1+|T|) A₁ e^{γT}` (absolute convergence in `L¹`, hence a.s.) and `J_T` is integrable;
* **(ii)** (11.3) for `T ≥ 1`;
* **(iii)** for every real `b`, a.s. `J_{√j + b} → c_φ H^a_∞(w)`;
* **(iv)** a.s., if `T ↦ e^{γT} J_T` is nonnegative and nondecreasing, `J_T → c_φ H^a_∞(w)` as real `T → ∞`. -/
theorem theorem11_2_crit_of
    (hOCCA : ∀ {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
      (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
      {a : ℝ} (ha : 0 < a) {ℓ : ℝ} (hℓ : 0 < ℓ) {η : ℝ} (hη : 0 < η) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {w : Rd d → ℝ}
      (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
      {Hinf : (Rd d → ℝ) → Ω → ℝ} (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf),
      ∃ C c₀ : ℝ, 0 ≤ C ∧ 0 < c₀ ∧ ∀ (m : ℝ → ℝ) (A : ℝ), Measurable m →
        (∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) → ∀ T : ℝ, 0 ≤ T →
          ∫⁻ ω, ENNReal.ofReal ((occJbar P W γ γ a t₀ ℓ T m w ω - mConst γ ℓ m * Hinf w ω) ^ 2) ∂P ≤
            ENNReal.ofReal (C * A ^ 2 * Real.exp (-(2 * c₀ * T))))
    (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (R : ℝ) {η p : ℝ} (hp1 : 1 < p) (hp2 : p < 3 / 2)
    (hη : 0 < η) {w : Rd d → ℝ} (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    {Hinf : (Rd d → ℝ) → Ω → ℝ} (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 0 < c₀ ∧ ∀ {𝒵 : Type} [MeasurableSpace 𝒵] (Z : ℕ → Rd d → Ω → 𝒵) (ν : Measure 𝒵)
      (φ : ℝ → 𝒵 → ℝ) (A₁ Ap : ℝ), IsMarks P W R t₀ ℓ Z ν → IsEnvelope ν φ γ η p A₁ Ap → 0 ≤ A₁ → 0 ≤ Ap →
      ((∀ T : ℝ, ∫⁻ ω, (∑' n : ℕ, ∫⁻ x, ‖w x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) ∂P ≤
          (∫⁻ x, ‖w x‖ₑ) * ENNReal.ofReal (absConstK γ a ℓ η * A₁ * (1 + |T|) * Real.exp (γ * T))) ∧
        (∀ T : ℝ, Integrable (occJ P W γ γ a t₀ ℓ T φ Z w) P)) ∧
      (∀ T : ℝ, 1 ≤ T →
        ∫⁻ ω, ‖occJ P W γ γ a t₀ ℓ T φ Z w ω - charConst γ ℓ ν φ * Hinf w ω‖ₑ ^ p ∂P ≤
          ENNReal.ofReal (C * (A₁ ^ p * Real.exp (-(c₀ * p * T)) +
            Ap * (1 + T) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * T))))) ∧
      (∀ b : ℝ, ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => occJ P W γ γ a t₀ ℓ (√(j : ℝ) + b) φ Z w ω) atTop
        (𝓝 (charConst γ ℓ ν φ * Hinf w ω))) ∧
      (∀ᵐ ω ∂P, (∀ T, 0 ≤ Real.exp (γ * T) * occJ P W γ γ a t₀ ℓ T φ Z w ω) →
        Monotone (fun T => Real.exp (γ * T) * occJ P W γ γ a t₀ ℓ T φ Z w ω) →
          Tendsto (fun T => occJ P W γ γ a t₀ ℓ T φ Z w ω) atTop (𝓝 (charConst γ ℓ ν φ * Hinf w ω))) := by
  obtain ⟨C, c₀, hC, hc₀, h⟩ := eq11_3_of hOCCA hW hγ hγd ha ht₀ hℓ R hp1 hp2 hη hwm hwc hCw hH
  refine ⟨C, c₀, hC, hc₀, fun {𝒵} _ Z ν φ A₁ Ap hZ hφ hA₁ hAp => ?_⟩
  have hwi := MinkowskiContent.Occupation.integrable_of_compact hwm hwc hCw
  have hlim : ∀ b : ℝ, ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => occJ P W γ γ a t₀ ℓ (√(j : ℝ) + b) φ Z w ω) atTop
      (𝓝 (charConst γ ℓ ν φ * Hinf w ω)) := fun b =>
    ae_tendsto_sqrt_of_moment_bound (J := fun T ω => occJ P W γ γ a t₀ ℓ T φ Z w ω)
      (L := fun ω => charConst γ ℓ ν φ * Hinf w ω) hC hc₀ hγ hp1 (by linarith) hA₁ hAp
      (fun T => (MinkowskiContent.Occupation.measurable_occJW γ a ht₀ hℓ γ T hφ.meas hZ.meas
        fun _ => hwm).aemeasurable)
      (aemeasurable_const.mul (aemeasurable_of_isHarmLimCrit hH hwm hwc hCw))
      (fun T hT => h Z ν φ A₁ Ap hZ hφ hA₁ hAp T (by linarith)) b
  refine ⟨⟨fun T => lintegral_tsum_markVar_le_killed hW hγd ha ht₀ hℓ hZ hφ.meas hη hA₁ hφ.one
      (w := fun _ => w) (fun _ => hwm) (B := ∫⁻ x, ‖w x‖ₑ) (fun _ => le_rfl) T,
    fun T => integrable_occJW_killed hW hγd ha ht₀ hℓ hZ hφ.meas hη hA₁ hφ.one (w := fun _ => w)
      (fun _ => hwm) (B := ∫⁻ x, ‖w x‖ₑ) (fun _ => le_rfl) hwi.2.ne T⟩,
    fun T hT => h Z ν φ A₁ Ap hZ hφ hA₁ hAp T (by linarith), hlim, ?_⟩
  obtain ⟨hm, htop, hgap⟩ := sqrt_add_seq 0
  filter_upwards [hlim 0] with ω hω h0 hmono
  exact (thm11_2_monotone_interpolation hγ hm htop hgap h0 hmono hω).2

-- The binder names inside `hOCCA` are OCC-A's verbatim plan statement; they are not referenced.
set_option linter.unusedVariables false in
/-- **OCC-B headline, conditional form** (plan rule D-6): the plan headline `exists_theorem11_2_B_crit` ((11.3) at δ = 0
with the graph's factor `(1+T)^{2p−2}`, constants before the marks) under OCC-A's plan headline `hOCCA` (verbatim). The
binders after `hOCCA` and the conclusion are byte-identical to the plan block. -/
theorem exists_theorem11_2_B_crit_of
    (hOCCA : ∀ {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
      (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
      {a : ℝ} (ha : 0 < a) {ℓ : ℝ} (hℓ : 0 < ℓ) {η : ℝ} (hη : 0 < η) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {w : Rd d → ℝ}
      (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
      {Hinf : (Rd d → ℝ) → Ω → ℝ} (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf),
      ∃ C c₀ : ℝ, 0 ≤ C ∧ 0 < c₀ ∧ ∀ (m : ℝ → ℝ) (A : ℝ), Measurable m →
        (∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) → ∀ T : ℝ, 0 ≤ T →
          ∫⁻ ω, ENNReal.ofReal ((occJbar P W γ γ a t₀ ℓ T m w ω - mConst γ ℓ m * Hinf w ω) ^ 2) ∂P ≤
            ENNReal.ofReal (C * A ^ 2 * Real.exp (-(2 * c₀ * T))))
    (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (R : ℝ) {η p : ℝ} (hp1 : 1 < p) (hp2 : p < 3 / 2)
    (hη : 0 < η) {w : Rd d → ℝ} (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    {Hinf : (Rd d → ℝ) → Ω → ℝ} (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 0 < c₀ ∧ ∀ {𝒵 : Type} [MeasurableSpace 𝒵] (Z : ℕ → Rd d → Ω → 𝒵) (ν : Measure 𝒵)
      (φ : ℝ → 𝒵 → ℝ) (A₁ Ap : ℝ), IsMarks P W R t₀ ℓ Z ν → IsEnvelope ν φ γ η p A₁ Ap → 0 ≤ A₁ → 0 ≤ Ap →
      ∀ T : ℝ, 1 ≤ T →
        ∫⁻ ω, ‖occJ P W γ γ a t₀ ℓ T φ Z w ω - charConst γ ℓ ν φ * Hinf w ω‖ₑ ^ p ∂P ≤
          ENNReal.ofReal (C * (A₁ ^ p * Real.exp (-(c₀ * p * T)) +
            Ap * (1 + T) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * T)))) := by
  obtain ⟨C, c₀, hC, hc₀, h⟩ := eq11_3_of hOCCA hW hγ hγd ha ht₀ hℓ R hp1 hp2 hη hwm hwc hCw hH
  exact ⟨C, c₀, hC, hc₀, fun {𝒵} _ Z ν φ A₁ Ap hZ hφ hA₁ hAp T hT =>
    h Z ν φ A₁ Ap hZ hφ hA₁ hAp T (by linarith)⟩

end CriticalCase.MK.Occupation
