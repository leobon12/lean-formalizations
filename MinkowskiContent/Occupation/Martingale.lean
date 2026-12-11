import MinkowskiContent.Occupation.Resolvent

/-!
# The potential martingale: the `L²` estimate (11.6) (blueprint C.11.2, S4)

Source: [MC] §11, proof of Theorem 11.2 ("The process `M_n = … ` is a martingale in `F_{t_n}` … The martingale isometry
consequently gives (11.6)"); blueprint `blueprint/C.md` **C.11.2 S4 (S4a–S4d)** (**[CHANGED: free bound, δ > 0]** in S4b).

With `q_T = qFun`, `g_T = gFun` (bounded, Borel) and `occ(t, f) = ∫ w(x) e^{dt} f(Y^a_t(x)) 1{t < τ_a(x)} dx` (MC-2):

* `mart … N = Δ_N = Σ_{n<N} occ(t_n, q_T) + occ(t_N, g_T)` (`= M_N − c_φ H^a_{t_N}(w)` of the blueprint);
* `mart_succ_sub` — its increments are `∫ w(x)(V_x − V̄_x) dx` (MC-2's `cVar`) for `f = g_T`, because
  `P_ℓ g_T = g_T − q_T` on `(0, ∞)` (`killedOpR_gFun`);
* `integral_mul_incr_eq_zero` — orthogonality (F4); `integral_sq_mart_le` — **S4a–S4c**:
  `E Δ_N² ≤ (e^{dt₀} ‖w‖₁ sup|g_T|)² + |B₁| 2^d e^{dℓ} C_w ‖w‖₁ e^{−γa} C_G ∫ e^{γz} g_T(z)² dz ≤ martConst · A² e^{−2c₀T}`
  (F5 (b), S0, Lemma 11.1 (a′), S3c);
* `lintegral_enorm_occ_fFun_le` — **S4d**: `E|occ(t_N, F_T)| ≤ ‖w‖₁ Σ_{k ≥ N} (P_{t_k}|q_T|)(a) → 0` (the potential as a sum
  over generations and F4);
* `lintegral_sq_sub_le` — **(11.6)**: `E(J̄_T − c_φ H^a_∞(w))² ≤ martConst · A² e^{−2c₀T}` (Fatou along a subsequence),
  `J̄_T = Σ_n occ(t_n, q_T)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open ConformalDimension.Chaos (bandField)
open MinkowskiContent.Field (filt)
open MinkowskiContent.Killed (harmonicH killedDens killedDriftDens resolventR sampledGreenOne)
open MinkowskiContent.Filtration
open MinkowskiContent.Chaos (IsParam harmLim)

namespace MinkowskiContent.Occupation

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## Elementary facts on `occ` -/

theorem integrable_mul_stepVar (Q a t : ℝ) {f : ℝ → ℝ} {M : ℝ} (hM : ∀ y, |f y| ≤ M) {w : Rd d → ℝ}
    (hw : Integrable w) {ht : 0 ≤ t} (hf : Measurable f) (ω : Ω) :
    Integrable fun x => w x * stepVar P W Q a t f x ω :=
  hw.mul_bdd (c := Real.exp (d * t) * M)
    ((measurable_stepVar_uncurry Q a ht hf).comp measurable_prodMk_right).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_stepVar_le Q a t hM x ω)

/-- `|occ(t, f)| ≤ e^{dt} M ‖w‖₁` for `|f| ≤ M`. -/
theorem abs_occ_le (Q a t : ℝ) {f : ℝ → ℝ} {M : ℝ} (hM : ∀ y, |f y| ≤ M) {w : Rd d → ℝ} (hw : Integrable w)
    (ω : Ω) : |occ P W Q a t f w ω| ≤ Real.exp (d * t) * M * ∫ x, |w x| := by
  rw [occ, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hw.abs.const_mul _) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |w x| * |stepVar P W Q a t f x ω| ≤ |w x| * (Real.exp (d * t) * M) :=
        mul_le_mul_of_nonneg_left (abs_stepVar_le Q a t hM x ω) (abs_nonneg _)
    _ = Real.exp (d * t) * M * |w x| := by ring

theorem stepVar_sub (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a t : ℝ) (f g : ℝ → ℝ) (x : Rd d) (ω : Ω) :
    stepVar P W Q a t (fun y => f y - g y) x ω = stepVar P W Q a t f x ω - stepVar P W Q a t g x ω := by
  by_cases h : ω ∈ alive P W Q a t x <;> simp [stepVar, h, mul_sub]

theorem stepVar_add (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a t : ℝ) (f g : ℝ → ℝ) (x : Rd d) (ω : Ω) :
    stepVar P W Q a t (fun y => f y + g y) x ω = stepVar P W Q a t f x ω + stepVar P W Q a t g x ω := by
  by_cases h : ω ∈ alive P W Q a t x <;> simp [stepVar, h, mul_add]

theorem stepVar_smul (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a t c : ℝ) (f : ℝ → ℝ) (x : Rd d) (ω : Ω) :
    stepVar P W Q a t (fun y => c * f y) x ω = c * stepVar P W Q a t f x ω := by
  by_cases h : ω ∈ alive P W Q a t x <;> simp [stepVar, h]; ring

/-- Linearity of `occ` in `f` (bounded Borel `f, g`, integrable `w`). -/
theorem occ_sub (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) {Mf Mg : ℝ}
    (hMf : ∀ y, |f y| ≤ Mf) (hMg : ∀ y, |g y| ≤ Mg) {w : Rd d → ℝ} (hw : Integrable w) (ω : Ω) :
    occ P W Q a t (fun y => f y - g y) w ω = occ P W Q a t f w ω - occ P W Q a t g w ω := by
  simp only [occ, stepVar_sub, mul_sub]
  exact integral_sub (integrable_mul_stepVar Q a t hMf hw (ht := ht) hf ω)
    (integrable_mul_stepVar Q a t hMg hw (ht := ht) hg ω)

theorem occ_add (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) {Mf Mg : ℝ}
    (hMf : ∀ y, |f y| ≤ Mf) (hMg : ∀ y, |g y| ≤ Mg) {w : Rd d → ℝ} (hw : Integrable w) (ω : Ω) :
    occ P W Q a t (fun y => f y + g y) w ω = occ P W Q a t f w ω + occ P W Q a t g w ω := by
  simp only [occ, stepVar_add, mul_add]
  exact integral_add (integrable_mul_stepVar Q a t hMf hw (ht := ht) hf ω)
    (integrable_mul_stepVar Q a t hMg hw (ht := ht) hg ω)

theorem occ_smul (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a t c : ℝ) (f : ℝ → ℝ) (w : Rd d → ℝ) (ω : Ω) :
    occ P W Q a t (fun y => c * f y) w ω = c * occ P W Q a t f w ω := by
  simp only [occ, stepVar_smul]
  rw [← integral_const_mul]
  congr 1; funext x; ring

/-! ## The martingale `Δ_N` -/

/-- **The potential martingale minus `c_φ H^a`**: `Δ_N = Σ_{n<N} occ(t_n, q_T) + occ(t_N, g_T)`, `t_n = t₀ + nℓ`. -/
def mart (P : Measure Ω) (W : WN d → Ω → ℝ) (γ δ Q a t₀ ℓ T : ℝ) (m : ℝ → ℝ) (w : Rd d → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (∑ n ∈ Finset.range N, occ P W Q a (t₀ + n * ℓ) (qFun γ T m) w ω) +
    occ P W Q a (t₀ + N * ℓ) (gFun γ δ Q ℓ T m) w ω

/-- The increment of `Δ` over `[t_N, t_{N+1}]`. -/
def martIncr (P : Measure Ω) (W : WN d → Ω → ℝ) (γ δ Q a t₀ ℓ T : ℝ) (m : ℝ → ℝ) (w : Rd d → ℝ) (N : ℕ)
    (ω : Ω) : ℝ :=
  ∫ x, w x * cVar P W Q a (t₀ + N * ℓ) (t₀ + (N + 1 : ℕ) * ℓ) (gFun γ δ Q ℓ T m) x ω

section Mart

variable {γ δ Q ℓ η A : ℝ} {m : ℝ → ℝ} {a t₀ T : ℝ} {w : Rd d → ℝ}

theorem grid_succ_sub (t₀ ℓ : ℝ) (N : ℕ) : t₀ + ((N + 1 : ℕ) : ℝ) * ℓ - (t₀ + N * ℓ) = ℓ := by
  push_cast; ring

/-- **The increments of `Δ`** (blueprint S4): `Δ_{N+1} − Δ_N = ∫ w(x)(V_x − V̄_x) dx` with `f = g_T`, by
`P_ℓ g_T = g_T − q_T` on `(0, ∞)`. -/
theorem mart_succ_sub (hp : IsParam d γ δ Q) (hℓ : 0 < ℓ) (hη : 0 < η) (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (ht₀ : 0 ≤ t₀) (hT : 0 ≤ T) (hw : Integrable w)
    (N : ℕ) (ω : Ω) :
    mart P W γ δ Q a t₀ ℓ T m w (N + 1) ω - mart P W γ δ Q a t₀ ℓ T m w N ω =
      martIncr P W γ δ Q a t₀ ℓ T m w N ω := by
  have hγ := hp.γ_pos
  have hδ := hp.δ_pos
  have htN : 0 ≤ t₀ + N * ℓ := by positivity
  have htN1 : 0 ≤ t₀ + ((N + 1 : ℕ) : ℝ) * ℓ := by positivity
  have hgm := measurable_gFun γ δ Q ℓ T hm
  have hqm := measurable_qFun γ T hm
  have hgb := abs_gFun_le hγ hδ hp.Q_eq hℓ hη hm hmA hT
  have hqb := abs_qFun_le_const (T := T) hγ.le hη.le hmA
  have hPg : ∀ y, 0 < y → killedOpR d Q (t₀ + ((N + 1 : ℕ) : ℝ) * ℓ - (t₀ + N * ℓ)) (gFun γ δ Q ℓ T m) y =
      gFun γ δ Q ℓ T m y - qFun γ T m y := by
    intro y hy
    rw [grid_succ_sub]
    exact killedOpR_gFun hp hℓ hη hm hmA T hy
  have e1 : martIncr P W γ δ Q a t₀ ℓ T m w N ω =
      occ P W Q a (t₀ + ((N + 1 : ℕ) : ℝ) * ℓ) (gFun γ δ Q ℓ T m) w ω -
        occ P W Q a (t₀ + N * ℓ) (fun y => gFun γ δ Q ℓ T m y - qFun γ T m y) w ω := by
    rw [martIncr]
    simp only [cVar, mul_sub]
    rw [integral_sub (integrable_mul_stepVar Q a _ hgb hw (ht := htN1) hgm ω)
      (integrable_mul_stepVar Q a _ (abs_killedOpR_le d Q hgb) hw (ht := htN)
        (measurable_killedOpR d Q _ hgm) ω)]
    congr 1
    rw [occ]
    congr 1; funext x
    rw [stepVar_congr_pos Q a htN hPg x ω]
  rw [e1, occ_sub Q a htN hgm hqm hgb hqb hw, mart, mart, Finset.sum_range_succ]
  ring

theorem measurable_mart (hm : Measurable m) (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (hwm : Measurable w) (N : ℕ) :
    Measurable (mart P W γ δ Q a t₀ ℓ T m w N) := by
  refine (Finset.measurable_sum _ fun n _ => ?_).add ?_
  · exact measurable_occ Q a (by positivity) (measurable_qFun γ T hm) hwm
  · exact measurable_occ Q a (by positivity) (measurable_gFun γ δ Q ℓ T hm) hwm

/-- `Δ_N` is `𝓕_{t_N}`-measurable. -/
theorem measurable_mart_filt (hW : IsWhiteNoise P W) (hm : Measurable m) (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ)
    (hwm : Measurable w) (N : ℕ) : Measurable[filt P W (t₀ + N * ℓ)] (mart P W γ δ Q a t₀ ℓ T m w N) := by
  refine (Finset.measurable_sum _ fun n hn => ?_).add ?_
  · have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hn).le
    exact (stronglyMeasurable_occ_filt hW Q a (by positivity) (by nlinarith) (measurable_qFun γ T hm) hwm).measurable
  · exact (stronglyMeasurable_occ_filt hW Q a (by positivity) le_rfl (measurable_gFun γ δ Q ℓ T hm)
      hwm).measurable

/-- A bound on `|Δ_N|`. -/
theorem abs_mart_le (hp : IsParam d γ δ Q) (hℓ : 0 < ℓ) (hη : 0 < η) (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (hT : 0 ≤ T) (hw : Integrable w) (N : ℕ) (ω : Ω) :
    |mart P W γ δ Q a t₀ ℓ T m w N ω| ≤
      (∑ n ∈ Finset.range N, Real.exp (d * (t₀ + n * ℓ)) * A * ∫ x, |w x|) +
        Real.exp (d * (t₀ + N * ℓ)) * (c5Const γ δ ℓ η * A * Real.exp (-(c0Rate γ δ ℓ η * T))) * ∫ x, |w x| := by
  have hqb := abs_qFun_le_const (T := T) hp.γ_pos.le hη.le hmA
  have hgb := abs_gFun_le hp.γ_pos hp.δ_pos hp.Q_eq hℓ hη hm hmA hT
  rw [mart]
  refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun n _ => abs_occ_le Q a _ hqb hw ω)) (abs_occ_le Q a _ hgb hw ω))

end Mart

section MartL2

variable {γ δ Q ℓ η A : ℝ} {m : ℝ → ℝ} {a t₀ T : ℝ} {w : Rd d → ℝ}

/-- The increment as a difference of two occupations. -/
theorem martIncr_eq (hp : IsParam d γ δ Q) (hℓ : 0 < ℓ) (hη : 0 < η) (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (ht₀ : 0 ≤ t₀) (hT : 0 ≤ T) (hw : Integrable w)
    (N : ℕ) (ω : Ω) :
    martIncr P W γ δ Q a t₀ ℓ T m w N ω =
      occ P W Q a (t₀ + ((N + 1 : ℕ) : ℝ) * ℓ) (gFun γ δ Q ℓ T m) w ω -
        occ P W Q a (t₀ + N * ℓ) (killedOpR d Q (t₀ + ((N + 1 : ℕ) : ℝ) * ℓ - (t₀ + N * ℓ)) (gFun γ δ Q ℓ T m))
          w ω := by
  have htN : 0 ≤ t₀ + N * ℓ := by positivity
  have htN1 : 0 ≤ t₀ + ((N + 1 : ℕ) : ℝ) * ℓ := by positivity
  have hgm := measurable_gFun γ δ Q ℓ T hm
  have hgb := abs_gFun_le hp.γ_pos hp.δ_pos hp.Q_eq hℓ hη hm hmA hT
  rw [martIncr]
  simp only [cVar, mul_sub]
  exact integral_sub (integrable_mul_stepVar Q a _ hgb hw (ht := htN1) hgm ω)
    (integrable_mul_stepVar Q a _ (abs_killedOpR_le d Q hgb) hw (ht := htN) (measurable_killedOpR d Q _ hgm) ω)

theorem measurable_martIncr (hm : Measurable m) (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (hwm : Measurable w) (N : ℕ) :
    Measurable (martIncr P W γ δ Q a t₀ ℓ T m w N) := by
  have h : StronglyMeasurable (Function.uncurry fun (x : Rd d) (ω : Ω) =>
      w x * cVar P W Q a (t₀ + N * ℓ) (t₀ + ((N + 1 : ℕ) : ℝ) * ℓ) (gFun γ δ Q ℓ T m) x ω) :=
    ((hwm.comp measurable_fst).mul (measurable_cVar_uncurry Q a (by positivity)
      (by push_cast; nlinarith) (measurable_gFun γ δ Q ℓ T hm))).stronglyMeasurable
  exact h.integral_prod_left.measurable

/-- **Orthogonality** (F4): `E[Δ_N (Δ_{N+1} − Δ_N)] = 0`. -/
theorem integral_mart_mul_martIncr (hW : IsWhiteNoise P W) (hp : IsParam d γ δ Q) (hℓ : 0 < ℓ) (hη : 0 < η)
    (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (ht₀ : 0 ≤ t₀) (hT : 0 ≤ T)
    (hwm : Measurable w) (hw : Integrable w) (N : ℕ) :
    ∫ ω, mart P W γ δ Q a t₀ ℓ T m w N ω * martIncr P W γ δ Q a t₀ ℓ T m w N ω ∂P = 0 := by
  have := hW.isProbabilityMeasure
  have htN : 0 ≤ t₀ + N * ℓ := by positivity
  have hst : t₀ + N * ℓ ≤ t₀ + ((N + 1 : ℕ) : ℝ) * ℓ := by push_cast; nlinarith
  have hgm := measurable_gFun γ δ Q ℓ T hm
  have hgb := abs_gFun_le hp.γ_pos hp.δ_pos hp.Q_eq hℓ hη hm hmA hT
  set Z := mart P W γ δ Q a t₀ ℓ T m w N with hZ
  have hZm : Measurable[filt P W (t₀ + N * ℓ)] Z := measurable_mart_filt hW hm ht₀ hℓ hwm N
  have hZb := abs_mart_le hp hℓ hη hm hmA hT hw N (P := P) (W := W) (a := a) (t₀ := t₀)
  set g := gFun γ δ Q ℓ T m with hg
  set t := t₀ + ((N + 1 : ℕ) : ℝ) * ℓ with ht
  set s := t₀ + N * ℓ with hs
  have hF4 := integral_mul_occ_eq hW Q a htN hst hgm hgb hwm hw hZm hZb
  simp_rw [martIncr_eq hp hℓ hη hm hmA ht₀ hT hw N, mul_sub]
  have hZm' : Measurable Z := hZm.mono (MinkowskiContent.Field.filt_le _) le_rfl
  have hi1 : Integrable (fun ω => Z ω * occ P W Q a t g w ω) P :=
    integrable_of_abs_le (hZm'.mul (measurable_occ Q a (htN.trans hst) hgm hwm)) (C := _ * _) fun ω => by
      rw [abs_mul]; exact mul_le_mul (hZb ω) (abs_occ_le Q a t hgb hw ω) (abs_nonneg _)
        ((abs_nonneg _).trans (hZb ω))
  have hi2 : Integrable (fun ω => Z ω * occ P W Q a s (killedOpR d Q (t - s) g) w ω) P :=
    integrable_of_abs_le (hZm'.mul (measurable_occ Q a htN (measurable_killedOpR d Q _ hgm) hwm)) (C := _ * _)
      fun ω => by
        rw [abs_mul]; exact mul_le_mul (hZb ω) (abs_occ_le Q a s (abs_killedOpR_le d Q hgb) hw ω) (abs_nonneg _)
          ((abs_nonneg _).trans (hZb ω))
  rw [integral_sub hi1 hi2, hF4, sub_self]

/-- A bound on the increment. -/
theorem abs_martIncr_le (hp : IsParam d γ δ Q) (hℓ : 0 < ℓ) (hη : 0 < η) (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (ht₀ : 0 ≤ t₀) (hT : 0 ≤ T) (hw : Integrable w)
    (N : ℕ) (ω : Ω) :
    |martIncr P W γ δ Q a t₀ ℓ T m w N ω| ≤
      Real.exp (d * (t₀ + ((N + 1 : ℕ) : ℝ) * ℓ)) * (c5Const γ δ ℓ η * A * Real.exp (-(c0Rate γ δ ℓ η * T))) *
          (∫ x, |w x|) +
        Real.exp (d * (t₀ + N * ℓ)) * (Real.exp (d * (t₀ + ((N + 1 : ℕ) : ℝ) * ℓ - (t₀ + N * ℓ))) *
          (c5Const γ δ ℓ η * A * Real.exp (-(c0Rate γ δ ℓ η * T)))) * ∫ x, |w x| := by
  have hgb := abs_gFun_le hp.γ_pos hp.δ_pos hp.Q_eq hℓ hη hm hmA hT
  rw [martIncr_eq hp hℓ hη hm hmA ht₀ hT hw N]
  exact (abs_sub _ _).trans (add_le_add (abs_occ_le Q a _ hgb hw ω)
    (abs_occ_le Q a _ (abs_killedOpR_le d Q hgb) hw ω))

theorem mart_succ_eq (hp : IsParam d γ δ Q) (hℓ : 0 < ℓ) (hη : 0 < η) (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (ht₀ : 0 ≤ t₀) (hT : 0 ≤ T) (hw : Integrable w)
    (N : ℕ) (ω : Ω) :
    mart P W γ δ Q a t₀ ℓ T m w (N + 1) ω =
      mart P W γ δ Q a t₀ ℓ T m w N ω + martIncr P W γ δ Q a t₀ ℓ T m w N ω := by
  rw [← mart_succ_sub hp hℓ hη hm hmA ht₀ hT hw N ω]; ring

/-- **The martingale isometry**: `E Δ_{N+1}² = E Δ_N² + E(Δ_{N+1} − Δ_N)²`. -/
theorem integral_sq_mart_succ (hW : IsWhiteNoise P W) (hp : IsParam d γ δ Q) (hℓ : 0 < ℓ) (hη : 0 < η)
    (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (ht₀ : 0 ≤ t₀) (hT : 0 ≤ T)
    (hwm : Measurable w) (hw : Integrable w) (N : ℕ) :
    ∫ ω, mart P W γ δ Q a t₀ ℓ T m w (N + 1) ω ^ 2 ∂P =
      ∫ ω, mart P W γ δ Q a t₀ ℓ T m w N ω ^ 2 ∂P + ∫ ω, martIncr P W γ δ Q a t₀ ℓ T m w N ω ^ 2 ∂P := by
  have := hW.isProbabilityMeasure
  simp_rw [mart_succ_eq hp hℓ hη hm hmA ht₀ hT hw N]
  have hZm : Measurable (mart P W γ δ Q a t₀ ℓ T m w N) := measurable_mart hm ht₀ hℓ hwm N
  have hDm : Measurable (martIncr P W γ δ Q a t₀ ℓ T m w N) := measurable_martIncr hm ht₀ hℓ hwm N
  have hZb := abs_mart_le hp hℓ hη hm hmA hT hw N (P := P) (W := W) (a := a) (t₀ := t₀)
  have hDb := abs_martIncr_le hp hℓ hη hm hmA ht₀ hT hw N (P := P) (W := W) (a := a)
  have hiZ : Integrable (fun ω => mart P W γ δ Q a t₀ ℓ T m w N ω ^ 2) P :=
    integrable_of_abs_le (hZm.pow_const 2) fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hZb ω) 2
  have hiD : Integrable (fun ω => martIncr P W γ δ Q a t₀ ℓ T m w N ω ^ 2) P :=
    integrable_of_abs_le (hDm.pow_const 2) fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hDb ω) 2
  have hiZD : Integrable (fun ω => mart P W γ δ Q a t₀ ℓ T m w N ω * martIncr P W γ δ Q a t₀ ℓ T m w N ω) P :=
    integrable_of_abs_le (hZm.mul hDm) fun ω => by
      rw [abs_mul]; exact mul_le_mul (hZb ω) (hDb ω) (abs_nonneg _) ((abs_nonneg _).trans (hZb ω))
  have e2 : ∀ ω, (mart P W γ δ Q a t₀ ℓ T m w N ω + martIncr P W γ δ Q a t₀ ℓ T m w N ω) ^ 2 =
      mart P W γ δ Q a t₀ ℓ T m w N ω ^ 2 + (2 * (mart P W γ δ Q a t₀ ℓ T m w N ω *
        martIncr P W γ δ Q a t₀ ℓ T m w N ω) + martIncr P W γ δ Q a t₀ ℓ T m w N ω ^ 2) := fun ω => by ring
  simp_rw [e2]
  have h0 := integral_mart_mul_martIncr hW hp hℓ hη hm hmA ht₀ hT hwm hw N (a := a)
  set Z := mart P W γ δ Q a t₀ ℓ T m w N with hZ
  set D := martIncr P W γ δ Q a t₀ ℓ T m w N with hD
  have e3 : ∫ ω, (Z ω ^ 2 + (2 * (Z ω * D ω) + D ω ^ 2)) ∂P =
      ∫ ω, Z ω ^ 2 ∂P + ∫ ω, (2 * (Z ω * D ω) + D ω ^ 2) ∂P := integral_add hiZ ((hiZD.const_mul 2).add hiD)
  have e4 : ∫ ω, (2 * (Z ω * D ω) + D ω ^ 2) ∂P = ∫ ω, 2 * (Z ω * D ω) ∂P + ∫ ω, D ω ^ 2 ∂P :=
    integral_add (hiZD.const_mul 2) hiD
  rw [e3, e4, integral_const_mul, h0]
  ring

end MartL2

section MartBound

variable {γ δ Q ℓ η A : ℝ} {m : ℝ → ℝ} {a t₀ T : ℝ} {w : Rd d → ℝ}

theorem killedOpR_nonneg (d : ℕ) (Q r : ℝ) {f : ℝ → ℝ} (hf0 : ∀ y, 0 ≤ f y) (y : ℝ) : 0 ≤ killedOpR d Q r f y :=
  mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => hf0 _)

/-- S0 for the killed semigroup: `(P_t f)(a) ≤ e^{−γa} E[e^{γ(a+δt+B_t)} f(a+δt+B_t)]` for bounded Borel `f ≥ 0`. -/
theorem ofReal_killedOpR_le (hW : IsWhiteNoise P W) (hp : IsParam d γ δ Q) (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t)
    {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y) {M : ℝ} (hM : ∀ y, f y ≤ M) :
    ENNReal.ofReal (killedOpR d Q t f a) ≤
      ENNReal.ofReal (Real.exp (-(γ * a))) * driftExp δ a t (fun z => ENNReal.ofReal (Real.exp (γ * z) * f z)) := by
  rw [MinkowskiContent.Chaos.ofReal_killedOpR_eq d Q t hf hf0 hM a,
    ← lintegral_alive_eq hW Q ha ht (0 : Rd d) hf.ennreal_ofReal]
  refine (lintegral_alive_le hW hp ha ht (0 : Rd d) hf.ennreal_ofReal).trans (le_of_eq ?_)
  congr 2
  funext z
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- **S4b, the sampled sum** (S0, Lemma 11.1 (a′), S3c): for `T ≥ 0`,
`Σ_{n<N} (P_{t_{n+1}} g_T²)(a) ≤ e^{−γa} C_G C₆ A² e^{−2c₀T}`. -/
theorem sum_killedOpR_gFun_sq_le (hW : IsWhiteNoise P W) (hp : IsParam d γ δ Q) (ha : 0 < a) (ht₀ : 0 ≤ t₀)
    (hℓ : 0 < ℓ) (hη : 0 < η) (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|))
    (hT : 0 ≤ T) (N : ℕ) :
    ∑ n ∈ Finset.range N, killedOpR d Q (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ) (fun y => gFun γ δ Q ℓ T m y ^ 2) a ≤
      Real.exp (-(γ * a)) * greenConst δ ℓ *
        (c6Const γ δ ℓ η * A ^ 2 * Real.exp (-(2 * c0Rate γ δ ℓ η * T))) := by
  have hgm := measurable_gFun γ δ Q ℓ T hm
  have hgb := abs_gFun_le hp.γ_pos hp.δ_pos hp.Q_eq hℓ hη hm hmA hT
  set Mg := c5Const γ δ ℓ η * A * Real.exp (-(c0Rate γ δ ℓ η * T)) with hMg
  have hsq : ∀ y, gFun γ δ Q ℓ T m y ^ 2 ≤ Mg ^ 2 := fun y => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb y) 2
  have hG := greenConst_nonneg hp.δ_pos hℓ
  have hC6 := c6Const_nonneg (δ := δ) (ℓ := ℓ) (η := η) hp.γ_pos
  have hbound0 : 0 ≤ Real.exp (-(γ * a)) * greenConst δ ℓ *
      (c6Const γ δ ℓ η * A ^ 2 * Real.exp (-(2 * c0Rate γ δ ℓ η * T))) := by positivity
  have hF : Measurable fun z => ENNReal.ofReal (Real.exp (γ * z) * gFun γ δ Q ℓ T m z ^ 2) :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul (hgm.pow_const 2)).ennreal_ofReal
  rw [← ENNReal.ofReal_le_ofReal_iff hbound0, ENNReal.ofReal_sum_of_nonneg fun n _ =>
    killedOpR_nonneg d Q _ (fun y => sq_nonneg _) a]
  calc ∑ n ∈ Finset.range N, ENNReal.ofReal (killedOpR d Q (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ)
        (fun y => gFun γ δ Q ℓ T m y ^ 2) a)
      ≤ ∑' n : ℕ, ENNReal.ofReal (killedOpR d Q (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ)
        (fun y => gFun γ δ Q ℓ T m y ^ 2) a) := ENNReal.sum_le_tsum _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(γ * a))) * driftExp δ a ((t₀ + ℓ) + n * ℓ)
        (fun z => ENNReal.ofReal (Real.exp (γ * z) * gFun γ δ Q ℓ T m z ^ 2)) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        have e : t₀ + ((n + 1 : ℕ) : ℝ) * ℓ = (t₀ + ℓ) + n * ℓ := by push_cast; ring
        rw [e]
        exact ofReal_killedOpR_le hW hp ha (by positivity) (hgm.pow_const 2) (fun y => sq_nonneg _) hsq
    _ = ENNReal.ofReal (Real.exp (-(γ * a))) * ∑' n : ℕ, driftExp δ a ((t₀ + ℓ) + n * ℓ)
        (fun z => ENNReal.ofReal (Real.exp (γ * z) * gFun γ δ Q ℓ T m z ^ 2)) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Real.exp (-(γ * a))) * (ENNReal.ofReal (greenConst δ ℓ) *
        ENNReal.ofReal (c6Const γ δ ℓ η * A ^ 2 * Real.exp (-(2 * c0Rate γ δ ℓ η * T)))) := by
        refine mul_le_mul' le_rfl ((tsum_driftExp_le hp.δ_pos hℓ (by linarith) a hF).trans
          (mul_le_mul' le_rfl (lintegral_exp_mul_gFun_sq_le hp.γ_pos hp.δ_pos hp.Q_eq hℓ hη hm hmA hT)))
    _ = ENNReal.ofReal (Real.exp (-(γ * a)) * greenConst δ ℓ *
        (c6Const γ δ ℓ η * A ^ 2 * Real.exp (-(2 * c0Rate γ δ ℓ η * T)))) := by
        rw [← ENNReal.ofReal_mul hG, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1; ring

/-- The constant of (11.6): `(e^{dt₀} C₅ ‖w‖₁)² + |B₁| 2^d e^{dℓ} C_w ‖w‖₁ e^{−γa} C_G C₆`. -/
def martConst (d : ℕ) (γ δ a t₀ ℓ η Cw wL1 : ℝ) : ℝ :=
  (Real.exp (d * t₀) * c5Const γ δ ℓ η * wL1) ^ 2 +
    volume.real (Metric.ball (0 : Rd d) 1) * 2 ^ d * Real.exp (d * ℓ) * Cw * wL1 *
      (Real.exp (-(γ * a)) * greenConst δ ℓ * c6Const γ δ ℓ η)

theorem integral_sq_mart_eq (hW : IsWhiteNoise P W) (hp : IsParam d γ δ Q) (hℓ : 0 < ℓ) (hη : 0 < η)
    (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (ht₀ : 0 ≤ t₀) (hT : 0 ≤ T)
    (hwm : Measurable w) (hw : Integrable w) (N : ℕ) :
    ∫ ω, mart P W γ δ Q a t₀ ℓ T m w N ω ^ 2 ∂P = ∫ ω, mart P W γ δ Q a t₀ ℓ T m w 0 ω ^ 2 ∂P +
      ∑ n ∈ Finset.range N, ∫ ω, martIncr P W γ δ Q a t₀ ℓ T m w n ω ^ 2 ∂P := by
  induction N with
  | zero => simp
  | succ N ih => rw [integral_sq_mart_succ hW hp hℓ hη hm hmA ht₀ hT hwm hw N, ih, Finset.sum_range_succ]; ring

/-- **S4a–S4c**: `E Δ_N² ≤ martConst · A² e^{−2c₀T}` for every `N` (`T ≥ 0`, `|w| ≤ C_w`). -/
theorem integral_sq_mart_le (hW : IsWhiteNoise P W) (hp : IsParam d γ δ Q) (ha : 0 < a) (hℓ : 0 < ℓ)
    (hη : 0 < η) (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (ht₀ : 0 ≤ t₀)
    (hT : 0 ≤ T) (hwm : Measurable w) (hw : Integrable w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) (N : ℕ) :
    ∫ ω, mart P W γ δ Q a t₀ ℓ T m w N ω ^ 2 ∂P ≤
      martConst d γ δ a t₀ ℓ η Cw (∫ x, |w x|) * A ^ 2 * Real.exp (-(2 * c0Rate γ δ ℓ η * T)) := by
  have := hW.isProbabilityMeasure
  have hgm := measurable_gFun γ δ Q ℓ T hm
  have hgb := abs_gFun_le hp.γ_pos hp.δ_pos hp.Q_eq hℓ hη hm hmA hT
  set Mg := c5Const γ δ ℓ η * A * Real.exp (-(c0Rate γ δ ℓ η * T)) with hMg
  have hA := nonneg_of_envelope hmA
  have hCw0 : 0 ≤ Cw := (abs_nonneg _).trans (hCw 0)
  have hw1 : 0 ≤ ∫ x, |w x| := integral_nonneg fun x => abs_nonneg _
  have hB0 : 0 ≤ volume.real (Metric.ball (0 : Rd d) 1) := measureReal_nonneg
  rw [integral_sq_mart_eq hW hp hℓ hη hm hmA ht₀ hT hwm hw N]
  -- the initial term
  have h0 : ∫ ω, mart P W γ δ Q a t₀ ℓ T m w 0 ω ^ 2 ∂P ≤ (Real.exp (d * t₀) * Mg * ∫ x, |w x|) ^ 2 := by
    have hb : ∀ ω, mart P W γ δ Q a t₀ ℓ T m w 0 ω ^ 2 ≤ (Real.exp (d * t₀) * Mg * ∫ x, |w x|) ^ 2 := by
      intro ω
      have h := abs_occ_le Q a (t₀ + ((0 : ℕ) : ℝ) * ℓ) hgb hw ω (P := P) (W := W)
      simp only [Nat.cast_zero, zero_mul, add_zero] at h
      simp only [mart, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, zero_mul, add_zero]
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    calc ∫ ω, mart P W γ δ Q a t₀ ℓ T m w 0 ω ^ 2 ∂P ≤ ∫ _ω, (Real.exp (d * t₀) * Mg * ∫ x, |w x|) ^ 2 ∂P :=
          integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) (integrable_const _)
            (Eventually.of_forall hb)
      _ = (Real.exp (d * t₀) * Mg * ∫ x, |w x|) ^ 2 := by simp
  -- the increments
  have hinc : ∀ n : ℕ, ∫ ω, martIncr P W γ δ Q a t₀ ℓ T m w n ω ^ 2 ∂P ≤
      volume.real (Metric.ball (0 : Rd d) 1) * 2 ^ d * Real.exp (d * ℓ) * Cw * (∫ x, |w x|) *
        killedOpR d Q (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ) (fun y => gFun γ δ Q ℓ T m y ^ 2) a := by
    intro n
    have htn : 0 ≤ t₀ + n * ℓ := by positivity
    have hst : t₀ + n * ℓ ≤ t₀ + ((n + 1 : ℕ) : ℝ) * ℓ := by push_cast; nlinarith
    have h := integral_sq_integral_cVar_le hW Q ha htn hst hgm hgb hwm hw hCw (P := P)
    refine h.trans (le_of_eq ?_)
    have e : (2 * Real.exp (-(t₀ + n * ℓ))) ^ d * Real.exp (d * (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ)) =
        2 ^ d * Real.exp (d * ℓ) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2; push_cast; ring
    calc volume.real (Metric.ball (0 : Rd d) 1) * (2 * Real.exp (-(t₀ + n * ℓ))) ^ d * Cw * (∫ x, |w x|) *
          (Real.exp (d * (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ)) *
            killedOpR d Q (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ) (fun y => gFun γ δ Q ℓ T m y ^ 2) a)
        = volume.real (Metric.ball (0 : Rd d) 1) * ((2 * Real.exp (-(t₀ + n * ℓ))) ^ d *
            Real.exp (d * (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ))) * Cw * (∫ x, |w x|) *
            killedOpR d Q (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ) (fun y => gFun γ δ Q ℓ T m y ^ 2) a := by ring
      _ = _ := by rw [e]; ring
  have hsum := sum_killedOpR_gFun_sq_le hW hp ha ht₀ hℓ hη hm hmA hT N
  have hK : 0 ≤ volume.real (Metric.ball (0 : Rd d) 1) * 2 ^ d * Real.exp (d * ℓ) * Cw * ∫ x, |w x| := by
    positivity
  calc ∫ ω, mart P W γ δ Q a t₀ ℓ T m w 0 ω ^ 2 ∂P +
        ∑ n ∈ Finset.range N, ∫ ω, martIncr P W γ δ Q a t₀ ℓ T m w n ω ^ 2 ∂P
      ≤ (Real.exp (d * t₀) * Mg * ∫ x, |w x|) ^ 2 +
        ∑ n ∈ Finset.range N, volume.real (Metric.ball (0 : Rd d) 1) * 2 ^ d * Real.exp (d * ℓ) * Cw *
          (∫ x, |w x|) * killedOpR d Q (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ) (fun y => gFun γ δ Q ℓ T m y ^ 2) a :=
        add_le_add h0 (Finset.sum_le_sum fun n _ => hinc n)
    _ = (Real.exp (d * t₀) * Mg * ∫ x, |w x|) ^ 2 +
        volume.real (Metric.ball (0 : Rd d) 1) * 2 ^ d * Real.exp (d * ℓ) * Cw * (∫ x, |w x|) *
          ∑ n ∈ Finset.range N, killedOpR d Q (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ) (fun y => gFun γ δ Q ℓ T m y ^ 2) a := by
        rw [Finset.mul_sum]
    _ ≤ (Real.exp (d * t₀) * Mg * ∫ x, |w x|) ^ 2 +
        volume.real (Metric.ball (0 : Rd d) 1) * 2 ^ d * Real.exp (d * ℓ) * Cw * (∫ x, |w x|) *
          (Real.exp (-(γ * a)) * greenConst δ ℓ *
            (c6Const γ δ ℓ η * A ^ 2 * Real.exp (-(2 * c0Rate γ δ ℓ η * T)))) := by gcongr
    _ = martConst d γ δ a t₀ ℓ η Cw (∫ x, |w x|) * A ^ 2 * Real.exp (-(2 * c0Rate γ δ ℓ η * T)) := by
        rw [martConst, hMg]
        have e : Real.exp (-(c0Rate γ δ ℓ η * T)) ^ 2 = Real.exp (-(2 * c0Rate γ δ ℓ η * T)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [show (Real.exp (d * t₀) * (c5Const γ δ ℓ η * A * Real.exp (-(c0Rate γ δ ℓ η * T))) * ∫ x, |w x|) ^ 2 =
          (Real.exp (d * t₀) * c5Const γ δ ℓ η * ∫ x, |w x|) ^ 2 * A ^ 2 *
            Real.exp (-(c0Rate γ δ ℓ η * T)) ^ 2 by ring, e]
        ring

end MartBound

/-! ## S4d: the tail of the potential -/

section Tail

variable {γ δ Q ℓ η A : ℝ} {m : ℝ → ℝ} {a t₀ T : ℝ} {w : Rd d → ℝ}

/-- `F_T = 1{y > 0}(q_T + Φ)`, the bounded potential. -/
def fFun (γ δ Q ℓ T : ℝ) (m : ℝ → ℝ) (y : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator (fun y => qFun γ T m y + potFun δ Q ℓ (qFun γ T m) y) y

theorem measurable_fFun (hm : Measurable m) : Measurable (fFun γ δ Q ℓ T m) :=
  ((measurable_qFun γ T hm).add (measurable_potFun δ Q ℓ (measurable_qFun γ T hm))).indicator measurableSet_Ioi

theorem abs_fFun_le (hp : IsParam d γ δ Q) (hℓ : 0 < ℓ) (hη : 0 < η)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (y : ℝ) :
    |fFun γ δ Q ℓ T m y| ≤ A + 4 * c1Const δ ℓ / η * A * (1 / (2 * δ)) := by
  have hA := nonneg_of_envelope hmA
  have hC := c1Const_nonneg δ hℓ
  have hδ := hp.δ_pos
  rcases le_or_gt y 0 with hy | hy
  · simp only [fFun, indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from not_lt.2 hy), abs_zero]
    positivity
  · rw [fFun, indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy)]
    refine (abs_add_le _ _).trans (add_le_add (abs_qFun_le_const hp.γ_pos.le hη.le hmA y) ?_)
    refine (abs_potFun_le hδ hp.Q_eq hℓ hη (exp_mul_abs_qFun_le (T := T) hmA) hy.le).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (MinkowskiContent.Killed.harmonicH_le_exp_div γ hδ y).trans (div_le_div_of_nonneg_right ?_
      (by positivity))
    rw [Real.exp_le_one_iff]; nlinarith [hp.γ_pos]

/-- `occ(t, g_T) = occ(t, F_T) − c_m H^a_t(w)`. -/
theorem occ_gFun_eq (hp : IsParam d γ δ Q) (hℓ : 0 < ℓ) (hη : 0 < η) (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) {t : ℝ} (ht : 0 ≤ t) (hw : Integrable w) (ω : Ω) :
    occ P W Q a t (gFun γ δ Q ℓ T m) w ω =
      occ P W Q a t (fFun γ δ Q ℓ T m) w ω - mConst γ ℓ m * occ P W Q a t (harmonicH γ δ) w ω := by
  have hpos : ∀ y, 0 < y → gFun γ δ Q ℓ T m y =
      fFun γ δ Q ℓ T m y - mConst γ ℓ m * harmonicHPos γ δ y := by
    intro y hy
    rw [gFun_of_pos γ δ Q ℓ T m hy, fFun, indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy), harmonicHPos_eq hy]
    ring
  have hhb : ∀ y, |mConst γ ℓ m * harmonicHPos γ δ y| ≤ |mConst γ ℓ m| * (1 / (2 * δ)) := fun y => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_harmonicHPos_le hp.γ_pos.le hp.δ_pos y) (abs_nonneg _)
  rw [occ_congr_pos Q a ht hpos, occ_sub Q a ht (g := fun y => mConst γ ℓ m * harmonicHPos γ δ y)
    (measurable_fFun hm) (measurable_const.mul (measurable_harmonicHPos γ δ)) (abs_fFun_le hp hℓ hη hmA) hhb hw,
    occ_smul, occ_congr_pos Q a ht (fun y hy => harmonicHPos_eq hy) w ω]

/-- `‖F_T(y)‖ ≤ |q_T(y)| + Σ_{k ≥ 0} (P_{(k+1)ℓ}|q_T|)(y)` (`[0, ∞]`; the potential as a sum over generations). -/
theorem enorm_fFun_le (hp : IsParam d γ δ Q) (hℓ : 0 < ℓ) (hm : Measurable m) {y : ℝ} (hy : 0 ≤ y) :
    ‖fFun γ δ Q ℓ T m y‖ₑ ≤ ENNReal.ofReal |qFun γ T m y| +
      ∑' k : ℕ, killedOp d Q ((k + 1) * ℓ) (fun z => ENNReal.ofReal |qFun γ T m z|) y := by
  rcases hy.eq_or_lt with h0 | hpos
  · subst h0; simp [fFun]
  rw [fFun, indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hpos)]
  refine (enorm_add_le _ _).trans (add_le_add (le_of_eq (Real.enorm_eq_ofReal_abs _)) ?_)
  rw [← lintegral_potential_eq_tsum hp hℓ hy (measurable_qFun γ T hm).abs.ennreal_ofReal]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioi
    fun z hz => ?_))
  rw [enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_of_nonneg (exp_mul_sampledGreenOne_nonneg δ Q ℓ hy
    (le_of_lt hz))]

/-- The generation sums `b_n = (P_{t_n}|q_T|)(a)`. -/
def genSum (d : ℕ) (γ Q a t₀ ℓ T : ℝ) (m : ℝ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  killedOp d Q (t₀ + n * ℓ) (fun z => ENNReal.ofReal |qFun γ T m z|) a

/-- **The generation sums are summable**: `Σ_n (P_{t_n}|q_T|)(a) ≤ e^{−γa} A (1 + 2C_G/η)`. -/
theorem tsum_genSum_le (hW : IsWhiteNoise P W) (hp : IsParam d γ δ Q) (ha : 0 < a) (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ)
    (hη : 0 < η) (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) :
    ∑' n : ℕ, genSum d γ Q a t₀ ℓ T m n ≤
      ENNReal.ofReal (Real.exp (-(γ * a)) * A) * (1 + ENNReal.ofReal (greenConst δ ℓ) * ENNReal.ofReal (2 / η)) := by
  have hA := nonneg_of_envelope hmA
  have hF : Measurable fun z => ENNReal.ofReal |qFun γ T m z| := (measurable_qFun γ T hm).abs.ennreal_ofReal
  have hterm : ∀ n : ℕ, genSum d γ Q a t₀ ℓ T m n ≤
      ENNReal.ofReal (Real.exp (-(γ * a)) * A) * occKappa δ a η (t₀ + n * ℓ) T := by
    intro n
    have htn : 0 ≤ t₀ + n * ℓ := by positivity
    rw [genSum, ← lintegral_alive_eq hW Q ha htn (0 : Rd d) hF (P := P)]
    refine (lintegral_alive_le hW hp ha htn (0 : Rd d) hF).trans ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [occKappa, ← driftExp_const_mul δ a _ _ (measurable_exp_neg_abs_sub η T)]
    refine driftExp_mono δ a _ fun z => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal (exp_mul_abs_qFun_le hmA z)
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (tsum_occKappa_le hp.δ_pos hℓ ht₀ hη a T)

theorem genSum_ne_top_tsum (hW : IsWhiteNoise P W) (hp : IsParam d γ δ Q) (ha : 0 < a) (ht₀ : 0 ≤ t₀)
    (hℓ : 0 < ℓ) (hη : 0 < η) (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) :
    ∑' n : ℕ, genSum d γ Q a t₀ ℓ T m n ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩))
    (tsum_genSum_le hW hp ha ht₀ hℓ hη hm hmA (P := P) (W := W))

/-- F4 iterated: `E[e^{dt} (P_r f)(Y^a_t(x)) 1{t < τ_a(x)}] = (P_{t+r} f)(a)` (`t, r ≥ 0`, Borel `f ≥ 0`). -/
theorem lintegral_alive_killedOp_eq (hW : IsWhiteNoise P W) (Q : ℝ) (ha : 0 < a) {t r : ℝ} (ht : 0 ≤ t)
    (hr : 0 ≤ r) (x : Rd d) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (alive P W Q a t x).indicator
        (fun ω => ENNReal.ofReal (Real.exp (d * t)) * killedOp d Q r f (height P W Q a t x ω)) ω ∂P =
      killedOp d Q (t + r) f a := by
  have h := lintegral_mul_alive_eq hW Q a ht (le_add_of_nonneg_right hr) x hf (Z := fun _ => 1) measurable_const
  simp only [one_mul, add_sub_cancel_left] at h
  rw [← h, lintegral_alive_eq hW Q ha (by positivity) x hf]

/-- **S4d** (the tail of the potential): `E|occ(t_N, F_T)| ≤ ‖w‖₁ Σ_{k ≥ N} (P_{t_k}|q_T|)(a)`. -/
theorem lintegral_enorm_occ_fFun_le (hW : IsWhiteNoise P W) (hp : IsParam d γ δ Q) (ha : 0 < a) (ht₀ : 0 ≤ t₀)
    (hℓ : 0 < ℓ) (hm : Measurable m) (hwm : Measurable w) (N : ℕ) :
    ∫⁻ ω, ‖occ P W Q a (t₀ + N * ℓ) (fFun γ δ Q ℓ T m) w ω‖ₑ ∂P ≤
      (∫⁻ x, ‖w x‖ₑ) * ∑' k : ℕ, genSum d γ Q a t₀ ℓ T m (k + N) := by
  have := hW.isProbabilityMeasure
  set t := t₀ + N * ℓ with ht
  have ht0 : 0 ≤ t := by positivity
  set F : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal |qFun γ T m z| with hFdef
  have hF : Measurable F := (measurable_qFun γ T hm).abs.ennreal_ofReal
  have hfm := measurable_fFun hm (γ := γ) (δ := δ) (Q := Q) (ℓ := ℓ) (T := T)
  -- one point
  have hpt : ∀ x, ∫⁻ ω, ‖stepVar P W Q a t (fFun γ δ Q ℓ T m) x ω‖ₑ ∂P ≤
      ∑' k : ℕ, genSum d γ Q a t₀ ℓ T m (k + N) := by
    intro x
    have hA := measurableSet_alive (P := P) (W := W) Q a ht0 x
    have e1 : ∀ ω, ‖stepVar P W Q a t (fFun γ δ Q ℓ T m) x ω‖ₑ ≤ (alive P W Q a t x).indicator
        (fun ω => ENNReal.ofReal (Real.exp (d * t)) * F (height P W Q a t x ω)) ω +
        ∑' k : ℕ, (alive P W Q a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t)) *
          killedOp d Q ((k + 1) * ℓ) F (height P W Q a t x ω)) ω := by
      intro ω
      by_cases hω : ω ∈ alive P W Q a t x
      · simp only [stepVar, indicator_of_mem hω, enorm_mul, Real.enorm_of_nonneg (Real.exp_pos _).le]
        rw [ENNReal.tsum_mul_left, ← mul_add]
        exact mul_le_mul' le_rfl (enorm_fFun_le hp hℓ hm (hω t ⟨ht0, le_rfl⟩).le)
      · simp [stepVar, hω]
    calc ∫⁻ ω, ‖stepVar P W Q a t (fFun γ δ Q ℓ T m) x ω‖ₑ ∂P
        ≤ ∫⁻ ω, ((alive P W Q a t x).indicator
            (fun ω => ENNReal.ofReal (Real.exp (d * t)) * F (height P W Q a t x ω)) ω +
          ∑' k : ℕ, (alive P W Q a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t)) *
            killedOp d Q ((k + 1) * ℓ) F (height P W Q a t x ω)) ω) ∂P := lintegral_mono e1
      _ = genSum d γ Q a t₀ ℓ T m (0 + N) + ∑' k : ℕ, genSum d γ Q a t₀ ℓ T m (k + 1 + N) := by
          have hm1 : Measurable fun ω => (alive P W Q a t x).indicator
              (fun ω => ENNReal.ofReal (Real.exp (d * t)) * F (height P W Q a t x ω)) ω :=
            (measurable_const.mul (hF.comp (measurable_height Q a t x))).indicator hA
          rw [lintegral_add_left hm1, lintegral_tsum (f := fun (k : ℕ) ω => (alive P W Q a t x).indicator
              (fun ω => ENNReal.ofReal (Real.exp (d * t)) * killedOp d Q ((k + 1) * ℓ) F (height P W Q a t x ω)) ω)
              fun k => ((measurable_const.mul ((measurable_killedOp d Q _ hF).comp
              (measurable_height Q a t x))).indicator hA).aemeasurable,
            lintegral_alive_eq hW Q ha ht0 x hF]
          congr 1
          · simp [genSum, ht, hFdef]
          · refine tsum_congr fun k => ?_
            rw [lintegral_alive_killedOp_eq hW Q ha ht0 (by positivity) x hF, genSum]
            congr 1; push_cast; ring
      _ = ∑' k : ℕ, genSum d γ Q a t₀ ℓ T m (k + N) := by
          conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  -- integrate over `x`
  calc ∫⁻ ω, ‖occ P W Q a t (fFun γ δ Q ℓ T m) w ω‖ₑ ∂P
      ≤ ∫⁻ ω, (∫⁻ x, ‖w x‖ₑ * ‖stepVar P W Q a t (fFun γ δ Q ℓ T m) x ω‖ₑ) ∂P := by
        refine lintegral_mono fun ω => (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        simp only [enorm_mul]
    _ = ∫⁻ x, ‖w x‖ₑ * ∫⁻ ω, ‖stepVar P W Q a t (fFun γ δ Q ℓ T m) x ω‖ₑ ∂P := by
        have hm2 : AEMeasurable (Function.uncurry fun (ω : Ω) (x : Rd d) =>
            ‖w x‖ₑ * ‖stepVar P W Q a t (fFun γ δ Q ℓ T m) x ω‖ₑ) (P.prod volume) :=
          (((hwm.comp measurable_fst).enorm.mul (measurable_stepVar_uncurry Q a ht0 hfm).enorm).comp
            measurable_swap).aemeasurable
        rw [lintegral_lintegral_swap hm2]
        refine lintegral_congr fun x => ?_
        exact lintegral_const_mul _ (measurable_stepVar Q a ht0 hfm x).enorm
    _ ≤ ∫⁻ x, ‖w x‖ₑ * ∑' k : ℕ, genSum d γ Q a t₀ ℓ T m (k + N) :=
        lintegral_mono fun x => mul_le_mul' le_rfl (hpt x)
    _ = (∫⁻ x, ‖w x‖ₑ) * ∑' k : ℕ, genSum d γ Q a t₀ ℓ T m (k + N) := lintegral_mul_const _ hwm.enorm

/-- Tonelli for the occupation: `E‖occ(t, f)‖ ≤ ∫ |w(x)| E‖V^t_x‖ dx`. -/
theorem lintegral_enorm_occ_le [SFinite P] (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : Measurable f)
    (hwm : Measurable w) :
    ∫⁻ ω, ‖occ P W Q a t f w ω‖ₑ ∂P ≤ ∫⁻ x, ‖w x‖ₑ * ∫⁻ ω, ‖stepVar P W Q a t f x ω‖ₑ ∂P := by
  calc ∫⁻ ω, ‖occ P W Q a t f w ω‖ₑ ∂P
      ≤ ∫⁻ ω, (∫⁻ x, ‖w x‖ₑ * ‖stepVar P W Q a t f x ω‖ₑ) ∂P := by
        refine lintegral_mono fun ω => (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        simp only [enorm_mul]
    _ = ∫⁻ x, ‖w x‖ₑ * ∫⁻ ω, ‖stepVar P W Q a t f x ω‖ₑ ∂P := by
        have hm2 : AEMeasurable (Function.uncurry fun (ω : Ω) (x : Rd d) =>
            ‖w x‖ₑ * ‖stepVar P W Q a t f x ω‖ₑ) (P.prod volume) :=
          (((hwm.comp measurable_fst).enorm.mul (measurable_stepVar_uncurry Q a ht hf).enorm).comp
            measurable_swap).aemeasurable
        rw [lintegral_lintegral_swap hm2]
        refine lintegral_congr fun x => ?_
        exact lintegral_const_mul _ (measurable_stepVar Q a ht hf x).enorm

/-- `E‖occ(t_n, q_T)‖ ≤ ‖w‖₁ (P_{t_n}|q_T|)(a)`. -/
theorem lintegral_enorm_occ_qFun_le (hW : IsWhiteNoise P W) (ha : 0 < a) (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ)
    (hm : Measurable m) (hwm : Measurable w) (n : ℕ) :
    ∫⁻ ω, ‖occ P W Q a (t₀ + n * ℓ) (qFun γ T m) w ω‖ₑ ∂P ≤
      (∫⁻ x, ‖w x‖ₑ) * genSum d γ Q a t₀ ℓ T m n := by
  have := hW.isProbabilityMeasure
  have htn : 0 ≤ t₀ + n * ℓ := by positivity
  have hF : Measurable fun z => ENNReal.ofReal |qFun γ T m z| := (measurable_qFun γ T hm).abs.ennreal_ofReal
  refine (lintegral_enorm_occ_le Q a htn (measurable_qFun γ T hm) hwm).trans (le_of_eq ?_)
  rw [← lintegral_mul_const _ hwm.enorm]
  refine lintegral_congr fun x => ?_
  congr 1
  rw [genSum, ← lintegral_alive_eq hW Q ha htn x hF]
  refine lintegral_congr fun ω => ?_
  by_cases hω : ω ∈ alive P W Q a (t₀ + n * ℓ) x
  · simp only [stepVar, indicator_of_mem hω, enorm_mul, Real.enorm_of_nonneg (Real.exp_pos _).le,
      Real.enorm_eq_ofReal_abs]
  · simp [stepVar, hω]

/-- `J̄_T = Σ_n occ(t_n, q_T)` (the occupation of the mean characteristic). -/
def occJbar (P : Measure Ω) (W : WN d → Ω → ℝ) (γ Q a t₀ ℓ T : ℝ) (m : ℝ → ℝ) (w : Rd d → ℝ) (ω : Ω) : ℝ :=
  ∑' n : ℕ, occ P W Q a (t₀ + n * ℓ) (qFun γ T m) w ω

/-- A.s. absolute convergence of `J̄_T`. -/
theorem ae_summable_occ_qFun (hW : IsWhiteNoise P W) (hp : IsParam d γ δ Q) (ha : 0 < a) (ht₀ : 0 ≤ t₀)
    (hℓ : 0 < ℓ) (hη : 0 < η) (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|))
    (hwm : Measurable w) (hw : Integrable w) :
    ∀ᵐ ω ∂P, ∑' n : ℕ, ‖occ P W Q a (t₀ + n * ℓ) (qFun γ T m) w ω‖ₑ ≠ ∞ := by
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  have hmeas : ∀ n : ℕ, Measurable (occ P W Q a (t₀ + n * ℓ) (qFun γ T m) w) := fun n =>
    measurable_occ Q a (htn n) (measurable_qFun γ T hm) hwm
  have hfin : ∫⁻ ω, ∑' n : ℕ, ‖occ P W Q a (t₀ + n * ℓ) (qFun γ T m) w ω‖ₑ ∂P ≠ ∞ := by
    rw [lintegral_tsum fun n => (hmeas n).enorm.aemeasurable]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hw.2.ne (genSum_ne_top_tsum hW hp ha ht₀ hℓ hη hm hmA))
      ((ENNReal.tsum_le_tsum fun n => lintegral_enorm_occ_qFun_le hW ha ht₀ hℓ hm hwm n).trans
        (le_of_eq ENNReal.tsum_mul_left))
  filter_upwards [ae_lt_top (Measurable.tsum fun n => (hmeas n).enorm) hfin] with ω hω
  exact hω.ne

/-- **(11.6)** (blueprint C.11.2 S4): `E(J̄_T − c_m H^a_∞(w))² ≤ martConst · A² e^{−2c₀T}` (`T ≥ 0`). -/
theorem lintegral_sq_occJbar_sub_le (hW : IsWhiteNoise P W) (hp : IsParam d γ δ Q) (ha : 0 < a) (hℓ : 0 < ℓ)
    (hη : 0 < η) (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (ht₀ : 0 ≤ t₀)
    (hT : 0 ≤ T) (hwm : Measurable w) (hw : Integrable w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) :
    ∫⁻ ω, ENNReal.ofReal ((occJbar P W γ Q a t₀ ℓ T m w ω - mConst γ ℓ m * harmLim P W γ δ Q a w ω) ^ 2) ∂P ≤
      ENNReal.ofReal (martConst d γ δ a t₀ ℓ η Cw (∫ x, |w x|) * A ^ 2 * Real.exp (-(2 * c0Rate γ δ ℓ η * T))) := by
  have := hW.isProbabilityMeasure
  set B := martConst d γ δ a t₀ ℓ η Cw (∫ x, |w x|) * A ^ 2 * Real.exp (-(2 * c0Rate γ δ ℓ η * T)) with hB
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  -- (1) the tail of `F_T` tends to `0` in `L¹`
  have hL1 : Tendsto (fun N : ℕ => ∫⁻ ω, ‖occ P W Q a (t₀ + N * ℓ) (fFun γ δ Q ℓ T m) w ω‖ₑ ∂P) atTop (𝓝 0) := by
    have h0 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_sum_nat_add _ (genSum_ne_top_tsum hW hp ha ht₀ hℓ hη hm
      hmA (T := T))) (Or.inr hw.2.ne) (a := ∫⁻ x, ‖w x‖ₑ)
    rw [mul_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun N => bot_le)
      fun N => lintegral_enorm_occ_fFun_le hW hp ha ht₀ hℓ hm hwm N
  have hTM : TendstoInMeasure P (fun N : ℕ => occ P W Q a (t₀ + N * ℓ) (fFun γ δ Q ℓ T m) w) atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (fun N => (measurable_occ Q a (htn N)
      (measurable_fFun hm) hwm).aestronglyMeasurable) aestronglyMeasurable_const ?_
    convert hL1 using 2 with N
    rw [eLpNorm_one_eq_lintegral_enorm]
    simp
  obtain ⟨ns, hns, hae⟩ := hTM.exists_seq_tendsto_ae
  -- (2) the a.s. limits
  have hH := MinkowskiContent.Chaos.ae_tendsto_harmLim_grid hW hp ha hwm hw hCw ht₀ hℓ
  have hS := ae_summable_occ_qFun hW hp ha ht₀ hℓ hη hm hmA hwm hw (T := T)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun i => mart P W γ δ Q a t₀ ℓ T m w (ns i) ω) atTop
      (𝓝 (occJbar P W γ Q a t₀ ℓ T m w ω - mConst γ ℓ m * harmLim P W γ δ Q a w ω)) := by
    filter_upwards [hae, hH, hS] with ω hω1 hω2 hω3
    have hsum : Summable fun n : ℕ => occ P W Q a (t₀ + n * ℓ) (qFun γ T m) w ω := by
      refine Summable.of_norm ?_
      have := ENNReal.summable_toReal hω3
      exact this
    have hS' : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, occ P W Q a (t₀ + n * ℓ) (qFun γ T m) w ω) atTop
        (𝓝 (occJbar P W γ Q a t₀ ℓ T m w ω)) := hsum.hasSum.tendsto_sum_nat
    have hns' : Tendsto ns atTop atTop := hns.tendsto_atTop
    have e : ∀ i, mart P W γ δ Q a t₀ ℓ T m w (ns i) ω =
        (∑ n ∈ Finset.range (ns i), occ P W Q a (t₀ + n * ℓ) (qFun γ T m) w ω) +
          occ P W Q a (t₀ + (ns i : ℕ) * ℓ) (fFun γ δ Q ℓ T m) w ω -
            mConst γ ℓ m * occ P W Q a (t₀ + (ns i : ℕ) * ℓ) (harmonicH γ δ) w ω := by
      intro i
      rw [mart, occ_gFun_eq hp hℓ hη hm hmA (htn _) hw]
      ring
    simp_rw [e]
    have h3 := (hS'.comp hns').add hω1
    rw [add_zero] at h3
    exact h3.sub ((hω2.comp hns').const_mul _)
  -- (3) Fatou
  have hint : ∀ N : ℕ, ∫⁻ ω, ENNReal.ofReal (mart P W γ δ Q a t₀ ℓ T m w N ω ^ 2) ∂P ≤ ENNReal.ofReal B := by
    intro N
    have hZb := abs_mart_le hp hℓ hη hm hmA hT hw N (P := P) (W := W) (a := a) (t₀ := t₀)
    have hi : Integrable (fun ω => mart P W γ δ Q a t₀ ℓ T m w N ω ^ 2) P :=
      integrable_of_abs_le ((measurable_mart hm ht₀ hℓ hwm N).pow_const 2) fun ω => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hZb ω) 2
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun ω => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_sq_mart_le hW hp ha hℓ hη hm hmA ht₀ hT hwm hw hCw N)
  calc ∫⁻ ω, ENNReal.ofReal ((occJbar P W γ Q a t₀ ℓ T m w ω - mConst γ ℓ m * harmLim P W γ δ Q a w ω) ^ 2) ∂P
      = ∫⁻ ω, liminf (fun i => ENNReal.ofReal (mart P W γ δ Q a t₀ ℓ T m w (ns i) ω ^ 2)) atTop ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim] with ω hω
        exact (((ENNReal.continuous_ofReal.tendsto _).comp (hω.pow 2)).liminf_eq).symm
    _ ≤ liminf (fun i => ∫⁻ ω, ENNReal.ofReal (mart P W γ δ Q a t₀ ℓ T m w (ns i) ω ^ 2) ∂P) atTop :=
        lintegral_liminf_le' fun i => ((measurable_mart hm ht₀ hℓ hwm (ns i)).pow_const 2).ennreal_ofReal.aemeasurable
    _ ≤ ENNReal.ofReal B := liminf_le_of_frequently_le' (Frequently.of_forall fun i => hint (ns i))

end Tail

end MinkowskiContent.Occupation
