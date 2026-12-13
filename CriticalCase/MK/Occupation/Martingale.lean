import CriticalCase.MK.Occupation.Potential

/-!
# The potential martingale at δ = 0 and the `L²` rate (11.6) (packet OCC-A, part 2)

Source: MK §11, proof of Theorem 11.2 (l. 1643–1666), at `Q = γ`, `δ = 0`, `γ² = 2d`; blueprint `blueprint/MK-C.md` §C4
(twin of MinkowskiContent `Occupation/Martingale.lean`, with `g_T = gFun0` built on `h₀` and the limit `H^a_∞`
characterized by `CriticalCase.Chaos.IsHarmLimCrit`). Plan `planning/PACKETS-MK.md` packet OCC-A.

With `t_n = t₀ + nℓ`, `occ(t, f) = ∫ w(x) e^{dt} f(Y^a_t(x)) 1{t < τ_a(x)} dx` and `𝓕_n = 𝓕_{t_n}` (`gridFilt`):

* `occProc … q f N = Σ_{n<N} occ(t_n, q) + occ(t_N, f)`; `martingale_occProc`: a martingale whenever `f, q` are bounded
  Borel with `P_ℓ f = f − q` on `(0, ∞)` (F4);
* `potMart` (`f = F_T`) is the potential martingale `M_N`; `mart0` (`f = g_T`) is `M_N − c_m H^a_{t_N}(w)`;
* `integral_sq_mart0_le`: `E Δ_N² ≤ martConst0 · A² e^{−2c₀T}` (F4 orthogonality, F5 (b), the sampled-potential
  comparison and (11.5));
* `lintegral_enorm_occ_fFun_le_crit`: the remaining occupation `occ(t_N, F_T)` tends to `0` in `L¹`;
* `lintegral_sq_occJbar_sub_le_crit'`: (11.6) with explicit constants (Fatou along a subsequence);
* the nodes `eq11_6`, `thm11_2_potential_martingale`, `thm11_2_increment_localization`;
* `lintegral_sq_occJbar_sub_le_crit_of`: the OCC-A headline, conditional on the four predecessor headlines (plan rule
  D-6; none of the four binders is used by the proof).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

universe u

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Killed (killedDens killedDriftDens sampledGreenOne)
open MinkowskiContent.Field (filt)
open MinkowskiContent.Filtration
open MinkowskiContent.Occupation
open CriticalCase.Chaos (harmonicH0 harmonicH0_nonneg IsHarmLimCrit IsBarrierLimit bandPathFun)
open CriticalCase.MK.Killed (resolventR0)

namespace CriticalCase.MK.Occupation

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## The sampled filtration and the generic occupation martingale -/

/-- The sampled filtration `n ↦ 𝓕_{t₀ + nℓ}` (`ℓ ≥ 0`). -/
def gridFilt (P : Measure Ω) (W : WN d → Ω → ℝ) (t₀ ℓ : ℝ) (hℓ : 0 ≤ ℓ) : Filtration ℕ (‹MeasurableSpace Ω›) where
  seq n := filt P W (t₀ + n * ℓ)
  mono' i j hij := MinkowskiContent.Field.filt_mono (P := P) (W := W) (by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    nlinarith)
  le' n := MinkowskiContent.Field.filt_le (P := P) (W := W) _

theorem gridFilt_apply (P : Measure Ω) (W : WN d → Ω → ℝ) (t₀ ℓ : ℝ) (hℓ : 0 ≤ ℓ) (n : ℕ) :
    gridFilt P W t₀ ℓ hℓ n = filt P W (t₀ + n * ℓ) := rfl

/-- The sampled occupation process `X_N = Σ_{n<N} occ(t_n, q) + occ(t_N, f)`. -/
def occProc (P : Measure Ω) (W : WN d → Ω → ℝ) (γ a t₀ ℓ : ℝ) (q f : ℝ → ℝ) (w : Rd d → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (∑ n ∈ Finset.range N, occ P W γ a (t₀ + n * ℓ) q w ω) + occ P W γ a (t₀ + N * ℓ) f w ω

section Proc

variable {γ a t₀ ℓ : ℝ} {q f : ℝ → ℝ} {w : Rd d → ℝ}

theorem measurable_occProc (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (hq : Measurable q) (hf : Measurable f)
    (hwm : Measurable w) (N : ℕ) : Measurable (occProc P W γ a t₀ ℓ q f w N) := by
  refine (Finset.measurable_sum _ fun n _ => ?_).add ?_
  · exact measurable_occ γ a (by positivity) hq hwm
  · exact measurable_occ γ a (by positivity) hf hwm

/-- `X_N` is `𝓕_{t_N}`-measurable. -/
theorem measurable_occProc_filt (hW : IsWhiteNoise P W) (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (hq : Measurable q)
    (hf : Measurable f) (hwm : Measurable w) (N : ℕ) :
    Measurable[filt P W (t₀ + N * ℓ)] (occProc P W γ a t₀ ℓ q f w N) := by
  refine (Finset.measurable_sum _ fun n hn => ?_).add ?_
  · have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hn).le
    exact (stronglyMeasurable_occ_filt hW γ a (by positivity) (by nlinarith) hq hwm).measurable
  · exact (stronglyMeasurable_occ_filt hW γ a (by positivity) le_rfl hf hwm).measurable

theorem abs_occProc_le {Mq Mf : ℝ} (hMq : ∀ y, |q y| ≤ Mq) (hMf : ∀ y, |f y| ≤ Mf) (hw : Integrable w)
    (N : ℕ) (ω : Ω) :
    |occProc P W γ a t₀ ℓ q f w N ω| ≤
      (∑ n ∈ Finset.range N, Real.exp (d * (t₀ + n * ℓ)) * Mq * ∫ x, |w x|) +
        Real.exp (d * (t₀ + N * ℓ)) * Mf * ∫ x, |w x| := by
  rw [occProc]
  exact (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun n _ => abs_occ_le γ a _ hMq hw ω)) (abs_occ_le γ a _ hMf hw ω))

theorem integrable_occProc [IsFiniteMeasure P] (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (hq : Measurable q)
    (hf : Measurable f) {Mq Mf : ℝ} (hMq : ∀ y, |q y| ≤ Mq) (hMf : ∀ y, |f y| ≤ Mf) (hwm : Measurable w)
    (hw : Integrable w) (N : ℕ) : Integrable (occProc P W γ a t₀ ℓ q f w N) P :=
  integrable_of_abs_le (measurable_occProc ht₀ hℓ hq hf hwm N) (abs_occProc_le hMq hMf hw N)

/-- **The one-step identity** (`P_ℓ f = f − q` on `(0, ∞)`):
`X_{N+1} = X_N + occ(t_{N+1}, f) − occ(t_N, P_{t_{N+1} − t_N} f)`. -/
theorem occProc_succ (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (hq : Measurable q) (hf : Measurable f) {Mq Mf : ℝ}
    (hMq : ∀ y, |q y| ≤ Mq) (hMf : ∀ y, |f y| ≤ Mf) (hP : ∀ y, 0 < y → killedOpR d γ ℓ f y = f y - q y)
    (hw : Integrable w) (N : ℕ) (ω : Ω) :
    occProc P W γ a t₀ ℓ q f w (N + 1) ω = occProc P W γ a t₀ ℓ q f w N ω +
      (occ P W γ a (t₀ + ((N + 1 : ℕ) : ℝ) * ℓ) f w ω -
        occ P W γ a (t₀ + N * ℓ) (killedOpR d γ (t₀ + ((N + 1 : ℕ) : ℝ) * ℓ - (t₀ + N * ℓ)) f) w ω) := by
  have htN : 0 ≤ t₀ + N * ℓ := by positivity
  have hPf : ∀ y, 0 < y → killedOpR d γ (t₀ + ((N + 1 : ℕ) : ℝ) * ℓ - (t₀ + N * ℓ)) f y = f y - q y := by
    intro y hy; rw [grid_succ_sub]; exact hP y hy
  rw [occ_congr_pos γ a htN hPf w ω, occ_sub γ a htN hf hq hMf hMq hw ω, occProc, occProc,
    Finset.sum_range_succ]
  ring

/-- **The generic sampled occupation martingale** (F4): if `f, q` are bounded Borel and `P_ℓ f = f − q` on `(0, ∞)`,
then `X_N = Σ_{n<N} occ(t_n, q) + occ(t_N, f)` is a martingale for `n ↦ 𝓕_{t₀+nℓ}`. -/
theorem martingale_occProc (hW : IsWhiteNoise P W) (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (hq : Measurable q)
    (hf : Measurable f) {Mq Mf : ℝ} (hMq : ∀ y, |q y| ≤ Mq) (hMf : ∀ y, |f y| ≤ Mf)
    (hP : ∀ y, 0 < y → killedOpR d γ ℓ f y = f y - q y) (hwm : Measurable w) (hw : Integrable w) :
    Martingale (occProc P W γ a t₀ ℓ q f w) (gridFilt P W t₀ ℓ hℓ.le) P := by
  have := hW.isProbabilityMeasure
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  refine martingale_of_setIntegral_eq_succ
    (fun N => (measurable_occProc_filt hW ht₀ hℓ hq hf hwm N).stronglyMeasurable)
    (integrable_occProc ht₀ hℓ hq hf hMq hMf hwm hw) fun i s hs => ?_
  have hs' : MeasurableSet[filt P W (t₀ + i * ℓ)] s := hs
  have hst : t₀ + i * ℓ ≤ t₀ + ((i + 1 : ℕ) : ℝ) * ℓ := by push_cast; nlinarith
  have h1 := setIntegral_occ_eq hW γ a (htn i) hst hf hMf hwm hw hs'
  have hiA : Integrable (occ P W γ a (t₀ + ((i + 1 : ℕ) : ℝ) * ℓ) f w) P :=
    integrable_of_abs_le (measurable_occ γ a (htn (i + 1)) hf hwm) (abs_occ_le γ a _ hMf hw)
  have hiB : Integrable (occ P W γ a (t₀ + i * ℓ)
      (killedOpR d γ (t₀ + ((i + 1 : ℕ) : ℝ) * ℓ - (t₀ + i * ℓ)) f) w) P :=
    integrable_of_abs_le (measurable_occ γ a (htn i) (measurable_killedOpR d γ _ hf) hwm)
      (abs_occ_le γ a _ (abs_killedOpR_le d γ hMf) hw)
  have hiAB : Integrable (fun ω => occ P W γ a (t₀ + ((i + 1 : ℕ) : ℝ) * ℓ) f w ω -
      occ P W γ a (t₀ + i * ℓ) (killedOpR d γ (t₀ + ((i + 1 : ℕ) : ℝ) * ℓ - (t₀ + i * ℓ)) f) w ω) P :=
    hiA.sub hiB
  simp_rw [occProc_succ ht₀ hℓ hq hf hMq hMf hP hw i]
  rw [integral_add (integrable_occProc ht₀ hℓ hq hf hMq hMf hwm hw i).integrableOn hiAB.integrableOn,
    integral_sub hiA.integrableOn hiB.integrableOn, h1, sub_self, add_zero]

end Proc

/-! ## The martingales `M_N` and `Δ_N = M_N − c_m H^a_{t_N}(w)` at δ = 0 -/

/-- **The potential martingale** `M_N = Σ_{n<N} occ(t_n, q_T) + occ(t_N, F_T)` (MK l. 1645–1651). -/
def potMart (P : Measure Ω) (W : WN d → Ω → ℝ) (γ a t₀ ℓ T : ℝ) (m : ℝ → ℝ) (w : Rd d → ℝ) : ℕ → Ω → ℝ :=
  occProc P W γ a t₀ ℓ (qFun γ T m) (fFun γ 0 γ ℓ T m) w

/-- `Δ_N = Σ_{n<N} occ(t_n, q_T) + occ(t_N, g_T)` (`= M_N − c_m H^a_{t_N}(w)`, `occ_gFun0_eq`). -/
def mart0 (P : Measure Ω) (W : WN d → Ω → ℝ) (γ a t₀ ℓ T : ℝ) (m : ℝ → ℝ) (w : Rd d → ℝ) : ℕ → Ω → ℝ :=
  occProc P W γ a t₀ ℓ (qFun γ T m) (gFun0 γ ℓ T m) w

/-- The increment of `Δ` over `[t_N, t_{N+1}]`: `∫ w(x) (V_x − V̄_x) dx` with `V_x = e^{dt_{N+1}} g_T(Y_{t_{N+1}}(x)) 1`. -/
def martIncr0 (P : Measure Ω) (W : WN d → Ω → ℝ) (γ a t₀ ℓ T : ℝ) (m : ℝ → ℝ) (w : Rd d → ℝ) (N : ℕ)
    (ω : Ω) : ℝ :=
  ∫ x, w x * cVar P W γ a (t₀ + N * ℓ) (t₀ + (N + 1 : ℕ) * ℓ) (gFun0 γ ℓ T m) x ω

section Mart

variable {γ ℓ η A : ℝ} {m : ℝ → ℝ} {a t₀ T : ℝ} {w : Rd d → ℝ}

/-- `|F_T| ≤ A + (4C₁/η) A / γ`. -/
theorem abs_fFun_le_crit (hγ : 0 < γ) (hℓ : 0 < ℓ) (hη : 0 < η)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (y : ℝ) :
    |fFun γ 0 γ ℓ T m y| ≤ A + 4 * c1Const 0 ℓ / η * A * (1 / γ) := by
  have hA := nonneg_of_envelope hmA
  have hC := c1Const_nonneg 0 hℓ
  rcases le_or_gt y 0 with hy | hy
  · simp only [fFun, indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from not_lt.2 hy), abs_zero]
    positivity
  · rw [fFun, indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy)]
    refine (abs_add_le _ _).trans (add_le_add (abs_qFun_le_const hγ.le hη.le hmA y) ?_)
    exact (abs_potFun_le_crit hℓ hη (exp_mul_abs_qFun_le (T := T) hmA) hy.le).trans
      (mul_le_mul_of_nonneg_left (harmonicH0_le_inv hγ y) (by positivity))

theorem martingale_potMart (hW : IsWhiteNoise P W) (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hℓ : 0 < ℓ)
    (hη : 0 < η) (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (ht₀ : 0 ≤ t₀)
    (hwm : Measurable w) (hw : Integrable w) :
    Martingale (potMart P W γ a t₀ ℓ T m w) (gridFilt P W t₀ ℓ hℓ.le) P :=
  martingale_occProc hW ht₀ hℓ (measurable_qFun γ T hm) (measurable_fFun hm)
    (abs_qFun_le_const hγ.le hη.le hmA) (abs_fFun_le_crit hγ hℓ hη hmA)
    (fun _ hy => killedOpR_fFun_crit hγ hγd hℓ hη hm hmA T hy) hwm hw

theorem martingale_mart0 (hW : IsWhiteNoise P W) (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hℓ : 0 < ℓ)
    (hη : 0 < η) (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (ht₀ : 0 ≤ t₀)
    (hT : 0 ≤ T) (hwm : Measurable w) (hw : Integrable w) :
    Martingale (mart0 P W γ a t₀ ℓ T m w) (gridFilt P W t₀ ℓ hℓ.le) P :=
  martingale_occProc hW ht₀ hℓ (measurable_qFun γ T hm) (measurable_gFun0 γ ℓ T hm)
    (abs_qFun_le_const hγ.le hη.le hmA) (abs_gFun0_le hγ hℓ hη hm hmA hT)
    (fun _ hy => killedOpR_gFun0 hγ hγd hℓ hη hm hmA T hy) hwm hw

/-- The increment as a difference of two occupations. -/
theorem martIncr0_eq (hγ : 0 < γ) (hℓ : 0 < ℓ) (hη : 0 < η) (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (ht₀ : 0 ≤ t₀) (hT : 0 ≤ T) (hw : Integrable w)
    (N : ℕ) (ω : Ω) :
    martIncr0 P W γ a t₀ ℓ T m w N ω =
      occ P W γ a (t₀ + ((N + 1 : ℕ) : ℝ) * ℓ) (gFun0 γ ℓ T m) w ω -
        occ P W γ a (t₀ + N * ℓ) (killedOpR d γ (t₀ + ((N + 1 : ℕ) : ℝ) * ℓ - (t₀ + N * ℓ)) (gFun0 γ ℓ T m))
          w ω := by
  have htN : 0 ≤ t₀ + N * ℓ := by positivity
  have htN1 : 0 ≤ t₀ + ((N + 1 : ℕ) : ℝ) * ℓ := by positivity
  have hgm := measurable_gFun0 γ ℓ T hm
  have hgb := abs_gFun0_le hγ hℓ hη hm hmA hT
  rw [martIncr0]
  simp only [cVar, mul_sub]
  exact integral_sub (integrable_mul_stepVar γ a _ hgb hw (ht := htN1) hgm ω)
    (integrable_mul_stepVar γ a _ (abs_killedOpR_le d γ hgb) hw (ht := htN) (measurable_killedOpR d γ _ hgm) ω)

/-- **The increments of `Δ`** (MK l. 1653–1657): `Δ_{N+1} − Δ_N = ∫ w(x)(V_x − V̄_x) dx` with `f = g_T`. -/
theorem mart0_succ_sub (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hℓ : 0 < ℓ) (hη : 0 < η) (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (ht₀ : 0 ≤ t₀) (hT : 0 ≤ T) (hw : Integrable w)
    (N : ℕ) (ω : Ω) :
    mart0 P W γ a t₀ ℓ T m w (N + 1) ω - mart0 P W γ a t₀ ℓ T m w N ω = martIncr0 P W γ a t₀ ℓ T m w N ω := by
  rw [mart0, occProc_succ ht₀ hℓ (measurable_qFun γ T hm) (measurable_gFun0 γ ℓ T hm)
    (abs_qFun_le_const hγ.le hη.le hmA) (abs_gFun0_le hγ hℓ hη hm hmA hT)
    (fun _ hy => killedOpR_gFun0 hγ hγd hℓ hη hm hmA T hy) hw N ω, martIncr0_eq hγ hℓ hη hm hmA ht₀ hT hw N ω]
  ring

theorem mart0_succ_eq (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hℓ : 0 < ℓ) (hη : 0 < η) (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (ht₀ : 0 ≤ t₀) (hT : 0 ≤ T) (hw : Integrable w)
    (N : ℕ) (ω : Ω) :
    mart0 P W γ a t₀ ℓ T m w (N + 1) ω = mart0 P W γ a t₀ ℓ T m w N ω + martIncr0 P W γ a t₀ ℓ T m w N ω := by
  rw [← mart0_succ_sub hγ hγd hℓ hη hm hmA ht₀ hT hw N ω]; ring

theorem measurable_mart0 (hm : Measurable m) (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (hwm : Measurable w) (N : ℕ) :
    Measurable (mart0 P W γ a t₀ ℓ T m w N) :=
  measurable_occProc ht₀ hℓ (measurable_qFun γ T hm) (measurable_gFun0 γ ℓ T hm) hwm N

theorem measurable_mart0_filt (hW : IsWhiteNoise P W) (hm : Measurable m) (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ)
    (hwm : Measurable w) (N : ℕ) : Measurable[filt P W (t₀ + N * ℓ)] (mart0 P W γ a t₀ ℓ T m w N) :=
  measurable_occProc_filt hW ht₀ hℓ (measurable_qFun γ T hm) (measurable_gFun0 γ ℓ T hm) hwm N

/-- A bound on `|Δ_N|`. -/
theorem abs_mart0_le (hγ : 0 < γ) (hℓ : 0 < ℓ) (hη : 0 < η) (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (hT : 0 ≤ T) (hw : Integrable w) (N : ℕ) (ω : Ω) :
    |mart0 P W γ a t₀ ℓ T m w N ω| ≤
      (∑ n ∈ Finset.range N, Real.exp (d * (t₀ + n * ℓ)) * A * ∫ x, |w x|) +
        Real.exp (d * (t₀ + N * ℓ)) * (c5Const0 γ ℓ η * A * Real.exp (-(c0Rate γ 0 ℓ η * T))) * ∫ x, |w x| :=
  abs_occProc_le (abs_qFun_le_const hγ.le hη.le hmA) (abs_gFun0_le hγ hℓ hη hm hmA hT) hw N ω

theorem measurable_martIncr0 (hm : Measurable m) (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (hwm : Measurable w) (N : ℕ) :
    Measurable (martIncr0 P W γ a t₀ ℓ T m w N) := by
  have h : StronglyMeasurable (Function.uncurry fun (x : Rd d) (ω : Ω) =>
      w x * cVar P W γ a (t₀ + N * ℓ) (t₀ + ((N + 1 : ℕ) : ℝ) * ℓ) (gFun0 γ ℓ T m) x ω) :=
    ((hwm.comp measurable_fst).mul (measurable_cVar_uncurry γ a (by positivity)
      (by push_cast; nlinarith) (measurable_gFun0 γ ℓ T hm))).stronglyMeasurable
  exact h.integral_prod_left.measurable

/-- A bound on the increment. -/
theorem abs_martIncr0_le (hγ : 0 < γ) (hℓ : 0 < ℓ) (hη : 0 < η) (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (ht₀ : 0 ≤ t₀) (hT : 0 ≤ T) (hw : Integrable w)
    (N : ℕ) (ω : Ω) :
    |martIncr0 P W γ a t₀ ℓ T m w N ω| ≤
      Real.exp (d * (t₀ + ((N + 1 : ℕ) : ℝ) * ℓ)) * (c5Const0 γ ℓ η * A * Real.exp (-(c0Rate γ 0 ℓ η * T))) *
          (∫ x, |w x|) +
        Real.exp (d * (t₀ + N * ℓ)) * (Real.exp (d * (t₀ + ((N + 1 : ℕ) : ℝ) * ℓ - (t₀ + N * ℓ))) *
          (c5Const0 γ ℓ η * A * Real.exp (-(c0Rate γ 0 ℓ η * T)))) * ∫ x, |w x| := by
  have hgb := abs_gFun0_le hγ hℓ hη hm hmA hT
  rw [martIncr0_eq hγ hℓ hη hm hmA ht₀ hT hw N]
  exact (abs_sub _ _).trans (add_le_add (abs_occ_le γ a _ hgb hw ω)
    (abs_occ_le γ a _ (abs_killedOpR_le d γ hgb) hw ω))

/-- **Orthogonality** (F4): `E[Δ_N (Δ_{N+1} − Δ_N)] = 0`. -/
theorem integral_mart0_mul_martIncr0 (hW : IsWhiteNoise P W) (hγ : 0 < γ) (hℓ : 0 < ℓ) (hη : 0 < η)
    (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (ht₀ : 0 ≤ t₀) (hT : 0 ≤ T)
    (hwm : Measurable w) (hw : Integrable w) (N : ℕ) :
    ∫ ω, mart0 P W γ a t₀ ℓ T m w N ω * martIncr0 P W γ a t₀ ℓ T m w N ω ∂P = 0 := by
  have := hW.isProbabilityMeasure
  have htN : 0 ≤ t₀ + N * ℓ := by positivity
  have hst : t₀ + N * ℓ ≤ t₀ + ((N + 1 : ℕ) : ℝ) * ℓ := by push_cast; nlinarith
  have hgm := measurable_gFun0 γ ℓ T hm
  have hgb := abs_gFun0_le hγ hℓ hη hm hmA hT
  set Z := mart0 P W γ a t₀ ℓ T m w N with hZ
  have hZm : Measurable[filt P W (t₀ + N * ℓ)] Z := measurable_mart0_filt hW hm ht₀ hℓ hwm N
  have hZb := abs_mart0_le hγ hℓ hη hm hmA hT hw N (P := P) (W := W) (a := a) (t₀ := t₀)
  set g := gFun0 γ ℓ T m with hg
  set t := t₀ + ((N + 1 : ℕ) : ℝ) * ℓ with ht
  set s := t₀ + N * ℓ with hs
  have hF4 := integral_mul_occ_eq hW γ a htN hst hgm hgb hwm hw hZm hZb
  simp_rw [martIncr0_eq hγ hℓ hη hm hmA ht₀ hT hw N, mul_sub]
  have hZm' : Measurable Z := hZm.mono (MinkowskiContent.Field.filt_le _) le_rfl
  have hi1 : Integrable (fun ω => Z ω * occ P W γ a t g w ω) P :=
    integrable_of_abs_le (hZm'.mul (measurable_occ γ a (htN.trans hst) hgm hwm)) (C := _ * _) fun ω => by
      rw [abs_mul]; exact mul_le_mul (hZb ω) (abs_occ_le γ a t hgb hw ω) (abs_nonneg _)
        ((abs_nonneg _).trans (hZb ω))
  have hi2 : Integrable (fun ω => Z ω * occ P W γ a s (killedOpR d γ (t - s) g) w ω) P :=
    integrable_of_abs_le (hZm'.mul (measurable_occ γ a htN (measurable_killedOpR d γ _ hgm) hwm)) (C := _ * _)
      fun ω => by
        rw [abs_mul]; exact mul_le_mul (hZb ω) (abs_occ_le γ a s (abs_killedOpR_le d γ hgb) hw ω) (abs_nonneg _)
          ((abs_nonneg _).trans (hZb ω))
  rw [integral_sub hi1 hi2, hF4, sub_self]

/-- **The martingale isometry**: `E Δ_{N+1}² = E Δ_N² + E(Δ_{N+1} − Δ_N)²`. -/
theorem integral_sq_mart0_succ (hW : IsWhiteNoise P W) (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hℓ : 0 < ℓ)
    (hη : 0 < η) (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (ht₀ : 0 ≤ t₀)
    (hT : 0 ≤ T) (hwm : Measurable w) (hw : Integrable w) (N : ℕ) :
    ∫ ω, mart0 P W γ a t₀ ℓ T m w (N + 1) ω ^ 2 ∂P =
      ∫ ω, mart0 P W γ a t₀ ℓ T m w N ω ^ 2 ∂P + ∫ ω, martIncr0 P W γ a t₀ ℓ T m w N ω ^ 2 ∂P := by
  have := hW.isProbabilityMeasure
  simp_rw [mart0_succ_eq hγ hγd hℓ hη hm hmA ht₀ hT hw N]
  have hZm : Measurable (mart0 P W γ a t₀ ℓ T m w N) := measurable_mart0 hm ht₀ hℓ hwm N
  have hDm : Measurable (martIncr0 P W γ a t₀ ℓ T m w N) := measurable_martIncr0 hm ht₀ hℓ hwm N
  have hZb := abs_mart0_le hγ hℓ hη hm hmA hT hw N (P := P) (W := W) (a := a) (t₀ := t₀)
  have hDb := abs_martIncr0_le hγ hℓ hη hm hmA ht₀ hT hw N (P := P) (W := W) (a := a)
  have hiZ : Integrable (fun ω => mart0 P W γ a t₀ ℓ T m w N ω ^ 2) P :=
    integrable_of_abs_le (hZm.pow_const 2) fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hZb ω) 2
  have hiD : Integrable (fun ω => martIncr0 P W γ a t₀ ℓ T m w N ω ^ 2) P :=
    integrable_of_abs_le (hDm.pow_const 2) fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hDb ω) 2
  have hiZD : Integrable (fun ω => mart0 P W γ a t₀ ℓ T m w N ω * martIncr0 P W γ a t₀ ℓ T m w N ω) P :=
    integrable_of_abs_le (hZm.mul hDm) fun ω => by
      rw [abs_mul]; exact mul_le_mul (hZb ω) (hDb ω) (abs_nonneg _) ((abs_nonneg _).trans (hZb ω))
  have h0 := integral_mart0_mul_martIncr0 hW hγ hℓ hη hm hmA ht₀ hT hwm hw N (a := a)
  set Z := mart0 P W γ a t₀ ℓ T m w N with hZ
  set D := martIncr0 P W γ a t₀ ℓ T m w N with hD
  have e2 : ∀ ω, (Z ω + D ω) ^ 2 = Z ω ^ 2 + (2 * (Z ω * D ω) + D ω ^ 2) := fun ω => by ring
  simp_rw [e2]
  have e3 : ∫ ω, (Z ω ^ 2 + (2 * (Z ω * D ω) + D ω ^ 2)) ∂P =
      ∫ ω, Z ω ^ 2 ∂P + ∫ ω, (2 * (Z ω * D ω) + D ω ^ 2) ∂P := integral_add hiZ ((hiZD.const_mul 2).add hiD)
  have e4 : ∫ ω, (2 * (Z ω * D ω) + D ω ^ 2) ∂P = ∫ ω, 2 * (Z ω * D ω) ∂P + ∫ ω, D ω ^ 2 ∂P :=
    integral_add (hiZD.const_mul 2) hiD
  rw [e3, e4, integral_const_mul, h0]
  ring

/-- **The sampled sum** (the sampled-potential comparison with phase `t₀ + ℓ`, `R₀(a, ·) ≤ 2a`, and (11.5)):
`Σ_{n<N} (P_{t_{n+1}} g_T²)(a) ≤ (2√2/ℓ)(2a e^{−γa}) C₆ A² e^{−2c₀T}`. -/
theorem sum_killedOpR_gFun0_sq_le (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (ha : 0 < a) (ht₀ : 0 ≤ t₀)
    (hℓ : 0 < ℓ) (hη : 0 < η) (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|))
    (hT : 0 ≤ T) (N : ℕ) :
    ∑ n ∈ Finset.range N, killedOpR d γ (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ) (fun y => gFun0 γ ℓ T m y ^ 2) a ≤
      2 * √2 / ℓ * (2 * a * Real.exp (-(γ * a))) *
        (c6Const γ 0 ℓ η * A ^ 2 * Real.exp (-(2 * c0Rate γ 0 ℓ η * T))) := by
  have hgm := measurable_gFun0 γ ℓ T hm
  have hgb := abs_gFun0_le hγ hℓ hη hm hmA hT
  set Mg := c5Const0 γ ℓ η * A * Real.exp (-(c0Rate γ 0 ℓ η * T)) with hMg
  have hsq : ∀ y, gFun0 γ ℓ T m y ^ 2 ≤ Mg ^ 2 := fun y => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb y) 2
  have hC6 := c6Const_nonneg (δ := 0) (ℓ := ℓ) (η := η) hγ
  have hbound0 : 0 ≤ 2 * √2 / ℓ * (2 * a * Real.exp (-(γ * a))) *
      (c6Const γ 0 ℓ η * A ^ 2 * Real.exp (-(2 * c0Rate γ 0 ℓ η * T))) := by positivity
  have hF : Measurable fun z => ENNReal.ofReal (gFun0 γ ℓ T m z ^ 2) := (hgm.pow_const 2).ennreal_ofReal
  have hF2 : Measurable fun z => ENNReal.ofReal (Real.exp (γ * z) * gFun0 γ ℓ T m z ^ 2) :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul (hgm.pow_const 2)).ennreal_ofReal
  rw [← ENNReal.ofReal_le_ofReal_iff hbound0, ENNReal.ofReal_sum_of_nonneg fun n _ =>
    killedOpR_nonneg d γ _ (fun y => sq_nonneg _) a]
  calc ∑ n ∈ Finset.range N, ENNReal.ofReal (killedOpR d γ (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ)
        (fun y => gFun0 γ ℓ T m y ^ 2) a)
      ≤ ∑' n : ℕ, ENNReal.ofReal (killedOpR d γ (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ)
        (fun y => gFun0 γ ℓ T m y ^ 2) a) := ENNReal.sum_le_tsum _
    _ = ∑' n : ℕ, killedOp d γ ((t₀ + ℓ) + n * ℓ) (fun z => ENNReal.ofReal (gFun0 γ ℓ T m z ^ 2)) a := by
        refine tsum_congr fun n => ?_
        have e : t₀ + ((n + 1 : ℕ) : ℝ) * ℓ = (t₀ + ℓ) + n * ℓ := by push_cast; ring
        rw [e, MinkowskiContent.Chaos.ofReal_killedOpR_eq d γ _ (hgm.pow_const 2) (fun y => sq_nonneg _) hsq a]
    _ ≤ ENNReal.ofReal (2 * √2 / ℓ) * ∫⁻ y in Ioi 0, ENNReal.ofReal (Real.exp (γ * (y - a)) * resolventR0 a y) *
          ENNReal.ofReal (gFun0 γ ℓ T m y ^ 2) :=
        tsum_killedOp_le_crit hγd hℓ (by linarith) ha hF
    _ ≤ ENNReal.ofReal (2 * √2 / ℓ) * (ENNReal.ofReal (2 * a * Real.exp (-(γ * a))) *
          ENNReal.ofReal (c6Const γ 0 ℓ η * A ^ 2 * Real.exp (-(2 * c0Rate γ 0 ℓ η * T)))) := by
        refine mul_le_mul' le_rfl ?_
        calc ∫⁻ y in Ioi 0, ENNReal.ofReal (Real.exp (γ * (y - a)) * resolventR0 a y) *
              ENNReal.ofReal (gFun0 γ ℓ T m y ^ 2)
            ≤ ∫⁻ y in Ioi 0, ENNReal.ofReal (2 * a * Real.exp (-(γ * a))) *
                ENNReal.ofReal (Real.exp (γ * y) * gFun0 γ ℓ T m y ^ 2) := by
              refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
              rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le
                  (Killed.resolventR0_nonneg ha.le (le_of_lt hy))),
                ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * a * Real.exp (-(γ * a)))]
              refine ENNReal.ofReal_le_ofReal ?_
              have hR := Killed.resolventR0_le_left a y
              have e : Real.exp (γ * (y - a)) = Real.exp (-(γ * a)) * Real.exp (γ * y) := by
                rw [← Real.exp_add]; ring_nf
              rw [e]
              have hx : 0 ≤ Real.exp (-(γ * a)) * Real.exp (γ * y) * gFun0 γ ℓ T m y ^ 2 := by positivity
              calc Real.exp (-(γ * a)) * Real.exp (γ * y) * resolventR0 a y * gFun0 γ ℓ T m y ^ 2
                  = resolventR0 a y * (Real.exp (-(γ * a)) * Real.exp (γ * y) * gFun0 γ ℓ T m y ^ 2) := by ring
                _ ≤ (2 * a) * (Real.exp (-(γ * a)) * Real.exp (γ * y) * gFun0 γ ℓ T m y ^ 2) :=
                    mul_le_mul_of_nonneg_right hR hx
                _ = 2 * a * Real.exp (-(γ * a)) * (Real.exp (γ * y) * gFun0 γ ℓ T m y ^ 2) := by ring
          _ ≤ ∫⁻ y, ENNReal.ofReal (2 * a * Real.exp (-(γ * a))) *
                ENNReal.ofReal (Real.exp (γ * y) * gFun0 γ ℓ T m y ^ 2) := setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (2 * a * Real.exp (-(γ * a))) *
                ∫⁻ y, ENNReal.ofReal (Real.exp (γ * y) * gFun0 γ ℓ T m y ^ 2) := lintegral_const_mul _ hF2
          _ ≤ ENNReal.ofReal (2 * a * Real.exp (-(γ * a))) *
                ENNReal.ofReal (c6Const γ 0 ℓ η * A ^ 2 * Real.exp (-(2 * c0Rate γ 0 ℓ η * T))) :=
              mul_le_mul' le_rfl (lintegral_exp_mul_gFun0_sq_le hγ hℓ hη hm hmA hT)
    _ = ENNReal.ofReal (2 * √2 / ℓ * (2 * a * Real.exp (-(γ * a))) *
          (c6Const γ 0 ℓ η * A ^ 2 * Real.exp (-(2 * c0Rate γ 0 ℓ η * T)))) := by
        rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * a * Real.exp (-(γ * a))),
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * √2 / ℓ)]
        congr 1; ring

/-- The constant of (11.6) at δ = 0: `(e^{dt₀} C₅⁰ ‖w‖₁)² + |B₁| 2^d e^{dℓ} C_w ‖w‖₁ (2√2/ℓ)(2a e^{−γa}) C₆`. -/
def martConst0 (d : ℕ) (γ a t₀ ℓ η Cw wL1 : ℝ) : ℝ :=
  (Real.exp (d * t₀) * c5Const0 γ ℓ η * wL1) ^ 2 +
    volume.real (Metric.ball (0 : Rd d) 1) * 2 ^ d * Real.exp (d * ℓ) * Cw * wL1 *
      (2 * √2 / ℓ * (2 * a * Real.exp (-(γ * a))) * c6Const γ 0 ℓ η)

theorem martConst0_nonneg (d : ℕ) {γ a t₀ ℓ η Cw wL1 : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hℓ : 0 < ℓ)
    (hCw : 0 ≤ Cw) (hw : 0 ≤ wL1) : 0 ≤ martConst0 d γ a t₀ ℓ η Cw wL1 := by
  have hC6 := c6Const_nonneg (δ := 0) (ℓ := ℓ) (η := η) hγ
  have hB0 : 0 ≤ volume.real (Metric.ball (0 : Rd d) 1) := measureReal_nonneg
  unfold martConst0; positivity

theorem integral_sq_mart0_eq (hW : IsWhiteNoise P W) (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hℓ : 0 < ℓ)
    (hη : 0 < η) (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (ht₀ : 0 ≤ t₀)
    (hT : 0 ≤ T) (hwm : Measurable w) (hw : Integrable w) (N : ℕ) :
    ∫ ω, mart0 P W γ a t₀ ℓ T m w N ω ^ 2 ∂P = ∫ ω, mart0 P W γ a t₀ ℓ T m w 0 ω ^ 2 ∂P +
      ∑ n ∈ Finset.range N, ∫ ω, martIncr0 P W γ a t₀ ℓ T m w n ω ^ 2 ∂P := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [integral_sq_mart0_succ hW hγ hγd hℓ hη hm hmA ht₀ hT hwm hw N, ih, Finset.sum_range_succ]; ring

/-- **The initial value** (MK l. 1652, the sup part of (11.5)): `E Δ_0² ≤ (e^{dt₀} ‖w‖₁ C₅⁰)² A² e^{−2c₀T}`. -/
theorem integral_sq_mart0_zero_le [IsFiniteMeasure P] (hγ : 0 < γ) (hℓ : 0 < ℓ) (hη : 0 < η) (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (hT : 0 ≤ T) (hw : Integrable w) :
    ∫ ω, mart0 P W γ a t₀ ℓ T m w 0 ω ^ 2 ∂P ≤
      P.real univ * (Real.exp (d * t₀) * (c5Const0 γ ℓ η * A * Real.exp (-(c0Rate γ 0 ℓ η * T))) *
        ∫ x, |w x|) ^ 2 := by
  have hgb := abs_gFun0_le hγ hℓ hη hm hmA hT
  set Mg := c5Const0 γ ℓ η * A * Real.exp (-(c0Rate γ 0 ℓ η * T)) with hMg
  have hb : ∀ ω, mart0 P W γ a t₀ ℓ T m w 0 ω ^ 2 ≤ (Real.exp (d * t₀) * Mg * ∫ x, |w x|) ^ 2 := by
    intro ω
    have h := abs_occ_le γ a (t₀ + ((0 : ℕ) : ℝ) * ℓ) hgb hw ω (P := P) (W := W)
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    simp only [mart0, occProc, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, zero_mul, add_zero]
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  calc ∫ ω, mart0 P W γ a t₀ ℓ T m w 0 ω ^ 2 ∂P ≤ ∫ _ω, (Real.exp (d * t₀) * Mg * ∫ x, |w x|) ^ 2 ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) (integrable_const _)
          (Eventually.of_forall hb)
    _ = P.real univ * (Real.exp (d * t₀) * Mg * ∫ x, |w x|) ^ 2 := by
        rw [integral_const, smul_eq_mul]

/-- **S4a–S4c at δ = 0**: `E Δ_N² ≤ martConst0 · A² e^{−2c₀T}` for every `N` (`T ≥ 0`, `|w| ≤ C_w`). -/
theorem integral_sq_mart0_le (hW : IsWhiteNoise P W) (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (ha : 0 < a)
    (hℓ : 0 < ℓ) (hη : 0 < η) (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|))
    (ht₀ : 0 ≤ t₀) (hT : 0 ≤ T) (hwm : Measurable w) (hw : Integrable w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    (N : ℕ) :
    ∫ ω, mart0 P W γ a t₀ ℓ T m w N ω ^ 2 ∂P ≤
      martConst0 d γ a t₀ ℓ η Cw (∫ x, |w x|) * A ^ 2 * Real.exp (-(2 * c0Rate γ 0 ℓ η * T)) := by
  have := hW.isProbabilityMeasure
  have hgm := measurable_gFun0 γ ℓ T hm
  have hgb := abs_gFun0_le hγ hℓ hη hm hmA hT
  set Mg := c5Const0 γ ℓ η * A * Real.exp (-(c0Rate γ 0 ℓ η * T)) with hMg
  have hA := nonneg_of_envelope hmA
  have hCw0 : 0 ≤ Cw := (abs_nonneg _).trans (hCw 0)
  have hw1 : 0 ≤ ∫ x, |w x| := integral_nonneg fun x => abs_nonneg _
  have hB0 : 0 ≤ volume.real (Metric.ball (0 : Rd d) 1) := measureReal_nonneg
  rw [integral_sq_mart0_eq hW hγ hγd hℓ hη hm hmA ht₀ hT hwm hw N]
  have h0 : ∫ ω, mart0 P W γ a t₀ ℓ T m w 0 ω ^ 2 ∂P ≤ (Real.exp (d * t₀) * Mg * ∫ x, |w x|) ^ 2 := by
    have h := integral_sq_mart0_zero_le hγ hℓ hη hm hmA hT hw (P := P) (W := W) (a := a) (t₀ := t₀)
    rwa [probReal_univ, one_mul] at h
  have hinc : ∀ n : ℕ, ∫ ω, martIncr0 P W γ a t₀ ℓ T m w n ω ^ 2 ∂P ≤
      volume.real (Metric.ball (0 : Rd d) 1) * 2 ^ d * Real.exp (d * ℓ) * Cw * (∫ x, |w x|) *
        killedOpR d γ (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ) (fun y => gFun0 γ ℓ T m y ^ 2) a := by
    intro n
    have htn : 0 ≤ t₀ + n * ℓ := by positivity
    have hst : t₀ + n * ℓ ≤ t₀ + ((n + 1 : ℕ) : ℝ) * ℓ := by push_cast; nlinarith
    have h := integral_sq_integral_cVar_le hW γ ha htn hst hgm hgb hwm hw hCw (P := P)
    refine h.trans (le_of_eq ?_)
    have e : (2 * Real.exp (-(t₀ + n * ℓ))) ^ d * Real.exp (d * (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ)) =
        2 ^ d * Real.exp (d * ℓ) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2; push_cast; ring
    calc volume.real (Metric.ball (0 : Rd d) 1) * (2 * Real.exp (-(t₀ + n * ℓ))) ^ d * Cw * (∫ x, |w x|) *
          (Real.exp (d * (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ)) *
            killedOpR d γ (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ) (fun y => gFun0 γ ℓ T m y ^ 2) a)
        = volume.real (Metric.ball (0 : Rd d) 1) * ((2 * Real.exp (-(t₀ + n * ℓ))) ^ d *
            Real.exp (d * (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ))) * Cw * (∫ x, |w x|) *
            killedOpR d γ (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ) (fun y => gFun0 γ ℓ T m y ^ 2) a := by ring
      _ = _ := by rw [e]; ring
  have hsum := sum_killedOpR_gFun0_sq_le hγ hγd ha ht₀ hℓ hη hm hmA hT N (d := d)
  have hK : 0 ≤ volume.real (Metric.ball (0 : Rd d) 1) * 2 ^ d * Real.exp (d * ℓ) * Cw * ∫ x, |w x| := by
    positivity
  calc ∫ ω, mart0 P W γ a t₀ ℓ T m w 0 ω ^ 2 ∂P +
        ∑ n ∈ Finset.range N, ∫ ω, martIncr0 P W γ a t₀ ℓ T m w n ω ^ 2 ∂P
      ≤ (Real.exp (d * t₀) * Mg * ∫ x, |w x|) ^ 2 +
        ∑ n ∈ Finset.range N, volume.real (Metric.ball (0 : Rd d) 1) * 2 ^ d * Real.exp (d * ℓ) * Cw *
          (∫ x, |w x|) * killedOpR d γ (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ) (fun y => gFun0 γ ℓ T m y ^ 2) a :=
        add_le_add h0 (Finset.sum_le_sum fun n _ => hinc n)
    _ = (Real.exp (d * t₀) * Mg * ∫ x, |w x|) ^ 2 +
        volume.real (Metric.ball (0 : Rd d) 1) * 2 ^ d * Real.exp (d * ℓ) * Cw * (∫ x, |w x|) *
          ∑ n ∈ Finset.range N, killedOpR d γ (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ) (fun y => gFun0 γ ℓ T m y ^ 2) a := by
        rw [Finset.mul_sum]
    _ ≤ (Real.exp (d * t₀) * Mg * ∫ x, |w x|) ^ 2 +
        volume.real (Metric.ball (0 : Rd d) 1) * 2 ^ d * Real.exp (d * ℓ) * Cw * (∫ x, |w x|) *
          (2 * √2 / ℓ * (2 * a * Real.exp (-(γ * a))) *
            (c6Const γ 0 ℓ η * A ^ 2 * Real.exp (-(2 * c0Rate γ 0 ℓ η * T)))) := by gcongr
    _ = martConst0 d γ a t₀ ℓ η Cw (∫ x, |w x|) * A ^ 2 * Real.exp (-(2 * c0Rate γ 0 ℓ η * T)) := by
        rw [martConst0, hMg]
        have e : Real.exp (-(c0Rate γ 0 ℓ η * T)) ^ 2 = Real.exp (-(2 * c0Rate γ 0 ℓ η * T)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [show (Real.exp (d * t₀) * (c5Const0 γ ℓ η * A * Real.exp (-(c0Rate γ 0 ℓ η * T))) * ∫ x, |w x|) ^ 2 =
          (Real.exp (d * t₀) * c5Const0 γ ℓ η * ∫ x, |w x|) ^ 2 * A ^ 2 *
            Real.exp (-(c0Rate γ 0 ℓ η * T)) ^ 2 by ring, e]
        ring

end Mart

/-! ## The remaining occupation `occ(t_N, F_T)` -/

section Tail

variable {γ ℓ η A : ℝ} {m : ℝ → ℝ} {a t₀ T : ℝ} {w : Rd d → ℝ}

/-- `occ(t, g_T) = occ(t, F_T) − c_m H^a_t(w)`. -/
theorem occ_gFun0_eq (hγ : 0 < γ) (hℓ : 0 < ℓ) (hη : 0 < η) (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) {t : ℝ} (ht : 0 ≤ t) (hw : Integrable w) (ω : Ω) :
    occ P W γ a t (gFun0 γ ℓ T m) w ω =
      occ P W γ a t (fFun γ 0 γ ℓ T m) w ω - mConst γ ℓ m * occ P W γ a t (harmonicH0 γ) w ω := by
  have hpos : ∀ y, 0 < y → gFun0 γ ℓ T m y =
      fFun γ 0 γ ℓ T m y - mConst γ ℓ m * Filtration.harmonicH0Pos γ y := by
    intro y hy
    rw [gFun0_of_pos γ ℓ T m hy, fFun, indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy),
      Filtration.harmonicH0Pos_eq hy]
    ring
  have hhb : ∀ y, |mConst γ ℓ m * Filtration.harmonicH0Pos γ y| ≤ |mConst γ ℓ m| * (1 / γ) := fun y => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Filtration.abs_harmonicH0Pos_le hγ y) (abs_nonneg _)
  rw [occ_congr_pos γ a ht hpos, occ_sub γ a ht (g := fun y => mConst γ ℓ m * Filtration.harmonicH0Pos γ y)
    (measurable_fFun hm) (measurable_const.mul (Filtration.measurable_harmonicH0Pos γ))
    (abs_fFun_le_crit hγ hℓ hη hmA) hhb hw,
    occ_smul, occ_congr_pos γ a ht (fun y hy => Filtration.harmonicH0Pos_eq hy) w ω]

/-- `Δ_N = M_N − c_m H^a_{t_N}(w)`. -/
theorem mart0_eq_potMart_sub (hγ : 0 < γ) (hℓ : 0 < ℓ) (hη : 0 < η) (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (ht₀ : 0 ≤ t₀) (hw : Integrable w) (N : ℕ) (ω : Ω) :
    mart0 P W γ a t₀ ℓ T m w N ω =
      potMart P W γ a t₀ ℓ T m w N ω - mConst γ ℓ m * occ P W γ a (t₀ + N * ℓ) (harmonicH0 γ) w ω := by
  rw [mart0, potMart, occProc, occProc, occ_gFun0_eq hγ hℓ hη hm hmA (by positivity) hw]
  ring

/-- `‖F_T(y)‖ ≤ |q_T(y)| + Σ_{k ≥ 0} (P_{(k+1)ℓ}|q_T|)(y)` (`[0, ∞]`; the potential as a sum over generations). -/
theorem enorm_fFun_le_crit (hγd : γ ^ 2 = 2 * d) (hℓ : 0 < ℓ) (hm : Measurable m) {y : ℝ} (hy : 0 ≤ y) :
    ‖fFun γ 0 γ ℓ T m y‖ₑ ≤ ENNReal.ofReal |qFun γ T m y| +
      ∑' k : ℕ, killedOp d γ ((k + 1) * ℓ) (fun z => ENNReal.ofReal |qFun γ T m z|) y := by
  rcases hy.eq_or_lt with h0 | hpos
  · subst h0; simp [fFun]
  rw [fFun, indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hpos)]
  refine (enorm_add_le _ _).trans (add_le_add (le_of_eq (Real.enorm_eq_ofReal_abs _)) ?_)
  rw [← lintegral_potential_eq_tsum_crit hγd hℓ hy (measurable_qFun γ T hm).abs.ennreal_ofReal]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioi
    fun z hz => ?_))
  rw [enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_of_nonneg (exp_mul_sampledGreenOne_nonneg 0 γ ℓ hy
    (le_of_lt hz))]

/-- **The remaining occupation is small** (MK l. 1651–1652): `E|occ(t_N, F_T)| ≤ ‖w‖₁ Σ_{k ≥ N} (P_{t_k}|q_T|)(a)`. -/
theorem lintegral_enorm_occ_fFun_le_crit (hW : IsWhiteNoise P W) (hγd : γ ^ 2 = 2 * d) (ha : 0 < a)
    (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (hm : Measurable m) (hwm : Measurable w) (N : ℕ) :
    ∫⁻ ω, ‖occ P W γ a (t₀ + N * ℓ) (fFun γ 0 γ ℓ T m) w ω‖ₑ ∂P ≤
      (∫⁻ x, ‖w x‖ₑ) * ∑' k : ℕ, genSum d γ γ a t₀ ℓ T m (k + N) := by
  have := hW.isProbabilityMeasure
  set t := t₀ + N * ℓ with ht
  have ht0 : 0 ≤ t := by positivity
  set F : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal |qFun γ T m z| with hFdef
  have hF : Measurable F := (measurable_qFun γ T hm).abs.ennreal_ofReal
  have hfm := measurable_fFun hm (γ := γ) (δ := 0) (Q := γ) (ℓ := ℓ) (T := T)
  have hpt : ∀ x, ∫⁻ ω, ‖stepVar P W γ a t (fFun γ 0 γ ℓ T m) x ω‖ₑ ∂P ≤
      ∑' k : ℕ, genSum d γ γ a t₀ ℓ T m (k + N) := by
    intro x
    have hA := measurableSet_alive (P := P) (W := W) γ a ht0 x
    have e1 : ∀ ω, ‖stepVar P W γ a t (fFun γ 0 γ ℓ T m) x ω‖ₑ ≤ (alive P W γ a t x).indicator
        (fun ω => ENNReal.ofReal (Real.exp (d * t)) * F (height P W γ a t x ω)) ω +
        ∑' k : ℕ, (alive P W γ a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t)) *
          killedOp d γ ((k + 1) * ℓ) F (height P W γ a t x ω)) ω := by
      intro ω
      by_cases hω : ω ∈ alive P W γ a t x
      · simp only [stepVar, indicator_of_mem hω, enorm_mul, Real.enorm_of_nonneg (Real.exp_pos _).le]
        rw [ENNReal.tsum_mul_left, ← mul_add]
        exact mul_le_mul' le_rfl (enorm_fFun_le_crit hγd hℓ hm (hω t ⟨ht0, le_rfl⟩).le)
      · simp [stepVar, hω]
    calc ∫⁻ ω, ‖stepVar P W γ a t (fFun γ 0 γ ℓ T m) x ω‖ₑ ∂P
        ≤ ∫⁻ ω, ((alive P W γ a t x).indicator
            (fun ω => ENNReal.ofReal (Real.exp (d * t)) * F (height P W γ a t x ω)) ω +
          ∑' k : ℕ, (alive P W γ a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t)) *
            killedOp d γ ((k + 1) * ℓ) F (height P W γ a t x ω)) ω) ∂P := lintegral_mono e1
      _ = genSum d γ γ a t₀ ℓ T m (0 + N) + ∑' k : ℕ, genSum d γ γ a t₀ ℓ T m (k + 1 + N) := by
          have hm1 : Measurable fun ω => (alive P W γ a t x).indicator
              (fun ω => ENNReal.ofReal (Real.exp (d * t)) * F (height P W γ a t x ω)) ω :=
            (measurable_const.mul (hF.comp (measurable_height γ a t x))).indicator hA
          rw [lintegral_add_left hm1, lintegral_tsum (f := fun (k : ℕ) ω => (alive P W γ a t x).indicator
              (fun ω => ENNReal.ofReal (Real.exp (d * t)) * killedOp d γ ((k + 1) * ℓ) F (height P W γ a t x ω)) ω)
              fun k => ((measurable_const.mul ((measurable_killedOp d γ _ hF).comp
              (measurable_height γ a t x))).indicator hA).aemeasurable,
            lintegral_alive_eq hW γ ha ht0 x hF]
          congr 1
          · simp [genSum, ht, hFdef]
          · refine tsum_congr fun k => ?_
            rw [lintegral_alive_killedOp_eq hW γ ha ht0 (by positivity) x hF, genSum]
            congr 1; push_cast; ring
      _ = ∑' k : ℕ, genSum d γ γ a t₀ ℓ T m (k + N) := by
          conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  calc ∫⁻ ω, ‖occ P W γ a t (fFun γ 0 γ ℓ T m) w ω‖ₑ ∂P
      ≤ ∫⁻ x, ‖w x‖ₑ * ∫⁻ ω, ‖stepVar P W γ a t (fFun γ 0 γ ℓ T m) x ω‖ₑ ∂P :=
        lintegral_enorm_occ_le γ a ht0 hfm hwm
    _ ≤ ∫⁻ x, ‖w x‖ₑ * ∑' k : ℕ, genSum d γ γ a t₀ ℓ T m (k + N) :=
        lintegral_mono fun x => mul_le_mul' le_rfl (hpt x)
    _ = (∫⁻ x, ‖w x‖ₑ) * ∑' k : ℕ, genSum d γ γ a t₀ ℓ T m (k + N) := lintegral_mul_const _ hwm.enorm

/-- The remaining occupation tends to `0` in `L¹`. -/
theorem tendsto_lintegral_enorm_occ_fFun_crit (hW : IsWhiteNoise P W) (hγd : γ ^ 2 = 2 * d) (ha : 0 < a)
    (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (hη : 0 < η) (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (hwm : Measurable w) (hw : Integrable w) :
    Tendsto (fun N : ℕ => ∫⁻ ω, ‖occ P W γ a (t₀ + N * ℓ) (fFun γ 0 γ ℓ T m) w ω‖ₑ ∂P) atTop (𝓝 0) := by
  have h0 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_sum_nat_add _ (genSum_ne_top_tsum_crit hW hγd ha ht₀ hℓ
    hη hm hmA T)) (Or.inr hw.2.ne) (a := ∫⁻ x, ‖w x‖ₑ)
  rw [mul_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun N => bot_le)
    fun N => lintegral_enorm_occ_fFun_le_crit hW hγd ha ht₀ hℓ hm hwm N

end Tail

/-! ## (11.6) with explicit constants -/

/-- A bounded Borel weight with compact support is integrable. -/
theorem integrable_of_bdd_hasCompactSupport_crit {w : Rd d → ℝ} (hwm : Measurable w) {C : ℝ}
    (hC : ∀ x, |w x| ≤ C) (hwc : HasCompactSupport w) : Integrable w := by
  rw [← integrableOn_iff_integrable_of_support_subset (subset_tsupport w)]
  exact IntegrableOn.of_bound hwc.isCompact.measure_lt_top hwm.aestronglyMeasurable C
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

/-- **(11.6) at δ = 0, explicit constants** (MK l. 1643–1666; blueprint MK-C C4): for `T ≥ 0`,
`E(J̄_T − c_m H^a_∞(w))² ≤ martConst0 · A² e^{−2c₀T}`, `c₀ = c0Rate γ 0 ℓ η`, where `H^a_∞` is any characterized limit
(`IsHarmLimCrit`) of the δ = 0 martingale `H^a_t(w)`. -/
theorem lintegral_sq_occJbar_sub_le_crit' (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    {a : ℝ} (ha : 0 < a) {ℓ : ℝ} (hℓ : 0 < ℓ) {η : ℝ} (hη : 0 < η) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {w : Rd d → ℝ}
    (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    {Hinf : (Rd d → ℝ) → Ω → ℝ} (hH : IsHarmLimCrit P W γ a Hinf) {m : ℝ → ℝ} {A : ℝ} (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ ω, ENNReal.ofReal ((occJbar P W γ γ a t₀ ℓ T m w ω - mConst γ ℓ m * Hinf w ω) ^ 2) ∂P ≤
      ENNReal.ofReal (martConst0 d γ a t₀ ℓ η Cw (∫ x, |w x|) * A ^ 2 * Real.exp (-(2 * c0Rate γ 0 ℓ η * T))) := by
  have := hW.isProbabilityMeasure
  have hw : Integrable w := integrable_of_bdd_hasCompactSupport_crit hwm hCw hwc
  set B := martConst0 d γ a t₀ ℓ η Cw (∫ x, |w x|) * A ^ 2 * Real.exp (-(2 * c0Rate γ 0 ℓ η * T)) with hB
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  -- (1) the remaining occupation tends to `0` in `L¹`, hence in measure, hence a.s. along a subsequence
  have hL1 := tendsto_lintegral_enorm_occ_fFun_crit hW hγd ha ht₀ hℓ hη hm hmA hwm hw (T := T)
  have hTM : TendstoInMeasure P (fun N : ℕ => occ P W γ a (t₀ + N * ℓ) (fFun γ 0 γ ℓ T m) w) atTop
      (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (fun N => (measurable_occ γ a (htn N)
      (measurable_fFun hm) hwm).aestronglyMeasurable) aestronglyMeasurable_const ?_
    convert hL1 using 2 with N
    rw [eLpNorm_one_eq_lintegral_enorm]
    simp
  obtain ⟨ns, hns, hae⟩ := hTM.exists_seq_tendsto_ae
  -- (2) the almost-sure limits
  have hgrid : Tendsto (fun N : ℕ => t₀ + (N : ℝ) * ℓ) atTop atTop :=
    tendsto_atTop_add_const_left _ t₀ (tendsto_natCast_atTop_atTop.atTop_mul_const hℓ)
  have hHl := hH w hwm ⟨Cw, hCw⟩ hwc
  have hS := ae_summable_occ_qFun_crit hW hγd ha ht₀ hℓ hη hm hmA hwm hw T
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun i => mart0 P W γ a t₀ ℓ T m w (ns i) ω) atTop
      (𝓝 (occJbar P W γ γ a t₀ ℓ T m w ω - mConst γ ℓ m * Hinf w ω)) := by
    filter_upwards [hae, hHl, hS] with ω hω1 hω2 hω3
    have hsum : Summable fun n : ℕ => occ P W γ a (t₀ + n * ℓ) (qFun γ T m) w ω :=
      Summable.of_norm (ENNReal.summable_toReal hω3)
    have hS' : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, occ P W γ a (t₀ + n * ℓ) (qFun γ T m) w ω) atTop
        (𝓝 (occJbar P W γ γ a t₀ ℓ T m w ω)) := hsum.hasSum.tendsto_sum_nat
    have hns' : Tendsto ns atTop atTop := hns.tendsto_atTop
    have e : ∀ i, mart0 P W γ a t₀ ℓ T m w (ns i) ω =
        (∑ n ∈ Finset.range (ns i), occ P W γ a (t₀ + n * ℓ) (qFun γ T m) w ω) +
          occ P W γ a (t₀ + (ns i : ℕ) * ℓ) (fFun γ 0 γ ℓ T m) w ω -
            mConst γ ℓ m * occ P W γ a (t₀ + (ns i : ℕ) * ℓ) (harmonicH0 γ) w ω := by
      intro i
      rw [mart0, occProc, occ_gFun0_eq hγ hℓ hη hm hmA (htn _) hw]
      ring
    simp_rw [e]
    have h3 := (hS'.comp hns').add hω1
    rw [add_zero] at h3
    exact h3.sub ((hω2.comp (hgrid.comp hns')).const_mul _)
  -- (3) Fatou
  have hint : ∀ N : ℕ, ∫⁻ ω, ENNReal.ofReal (mart0 P W γ a t₀ ℓ T m w N ω ^ 2) ∂P ≤ ENNReal.ofReal B := by
    intro N
    have hZb := abs_mart0_le hγ hℓ hη hm hmA hT hw N (P := P) (W := W) (a := a) (t₀ := t₀)
    have hi : Integrable (fun ω => mart0 P W γ a t₀ ℓ T m w N ω ^ 2) P :=
      integrable_of_abs_le ((measurable_mart0 hm ht₀ hℓ hwm N).pow_const 2) fun ω => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hZb ω) 2
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun ω => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_sq_mart0_le hW hγ hγd ha hℓ hη hm hmA ht₀ hT hwm hw hCw N)
  calc ∫⁻ ω, ENNReal.ofReal ((occJbar P W γ γ a t₀ ℓ T m w ω - mConst γ ℓ m * Hinf w ω) ^ 2) ∂P
      = ∫⁻ ω, liminf (fun i => ENNReal.ofReal (mart0 P W γ a t₀ ℓ T m w (ns i) ω ^ 2)) atTop ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim] with ω hω
        exact (((ENNReal.continuous_ofReal.tendsto _).comp (hω.pow 2)).liminf_eq).symm
    _ ≤ liminf (fun i => ∫⁻ ω, ENNReal.ofReal (mart0 P W γ a t₀ ℓ T m w (ns i) ω ^ 2) ∂P) atTop :=
        lintegral_liminf_le' fun i => ((measurable_mart0 hm ht₀ hℓ hwm (ns i)).pow_const 2).ennreal_ofReal.aemeasurable
    _ ≤ ENNReal.ofReal B := liminf_le_of_frequently_le' (Frequently.of_forall fun i => hint (ns i))

/-! ## Node `MK:eq11.6` (the `L²`-norm form) -/

/-- `∫ f² ≤ B` gives `‖f‖₂ ≤ √B`. -/
theorem eLpNorm_two_le_of_lintegral_sq_le {f : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P ≤ ENNReal.ofReal B) : eLpNorm f 2 P ≤ ENNReal.ofReal (√B) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
  have e : ∀ ω, ‖f ω‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (f ω ^ 2) := by
    intro ω
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two,
      sq_abs]
  simp_rw [e]
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hB (by norm_num)]
  exact ENNReal.rpow_le_rpow h (by norm_num)

/-- **Node `MK:eq11.6`** ((11.6) at P0, MK l. 1659–1666): there are `C ≥ 0` and `c₀ > 0` (depending only on
`a, d, γ, ℓ, η, t₀, w` and the bound `C_w`; not on `m`, `A`, `T`) such that for every mean characteristic `m` with
`|m(u)| ≤ A e^{−γu−η|u|}` and every `T ≥ 1`, `‖J̄_T − c_m H^a_∞(w)‖₂ ≤ C A e^{−c₀T}`
(`C = √martConst0`, `c₀ = c0Rate γ 0 ℓ η`; in fact for every `T ≥ 0`). -/
theorem eq11_6 (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    {a : ℝ} (ha : 0 < a) {ℓ : ℝ} (hℓ : 0 < ℓ) {η : ℝ} (hη : 0 < η) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {w : Rd d → ℝ}
    (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    {Hinf : (Rd d → ℝ) → Ω → ℝ} (hH : IsHarmLimCrit P W γ a Hinf) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 0 < c₀ ∧ ∀ (m : ℝ → ℝ) (A : ℝ), Measurable m →
      (∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) → ∀ T : ℝ, 1 ≤ T →
        eLpNorm (fun ω => occJbar P W γ γ a t₀ ℓ T m w ω - mConst γ ℓ m * Hinf w ω) 2 P ≤
          ENNReal.ofReal (C * A * Real.exp (-(c₀ * T))) := by
  have hCw0 : 0 ≤ Cw := (abs_nonneg _).trans (hCw 0)
  have hw1 : 0 ≤ ∫ x, |w x| := integral_nonneg fun x => abs_nonneg _
  set M := martConst0 d γ a t₀ ℓ η Cw (∫ x, |w x|) with hM
  have hM0 : 0 ≤ M := martConst0_nonneg d hγ ha hℓ hCw0 hw1
  refine ⟨√M, c0Rate γ 0 ℓ η, Real.sqrt_nonneg _, c0Rate_pos_crit hγ hℓ hη, fun m A hm hmA T hT => ?_⟩
  have hA := nonneg_of_envelope hmA
  have h := lintegral_sq_occJbar_sub_le_crit' hW hγ hγd ha hℓ hη ht₀ hwm hwc hCw hH hm hmA
    (le_trans zero_le_one hT)
  have e : M * A ^ 2 * Real.exp (-(2 * c0Rate γ 0 ℓ η * T)) = (√M * A * Real.exp (-(c0Rate γ 0 ℓ η * T))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hM0, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  rw [e] at h
  refine (eLpNorm_two_le_of_lintegral_sq_le (sq_nonneg _) h).trans (le_of_eq ?_)
  rw [Real.sqrt_sq (by positivity)]

/-! ## Node `MK:thm11.2#increment-localization` -/

/-- F5 (a), conditional form: for `|x − x'| ≥ 2e^{−s}` and bounded `𝓕_s`-measurable `Z`,
`E[Z (V_x − V̄_x)(V_{x'} − V̄_{x'})] = 0`. -/
theorem integral_mul_cVar_mul_cVar_eq_zero (hW : IsWhiteNoise P W) (Q a : ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) {x x' : Rd d}
    (hxx : 2 * Real.exp (-s) ≤ dist x x') {Z : Ω → ℝ} (hZ : Measurable[filt P W s] Z) {K : ℝ}
    (hK : ∀ ω, |Z ω| ≤ K) :
    ∫ ω, Z ω * (cVar P W Q a s t f x ω * cVar P W Q a s t f x' ω) ∂P = 0 := by
  have := hW.isProbabilityMeasure
  set c : Rd d → Ω → ℝ := fun y => (alive P W Q a s y).indicator fun _ => (1 : ℝ) with hc
  have hcm : ∀ y, Measurable[filt P W s] (c y) := fun y =>
    measurable_const.indicator (measurableSet_alive_filt hW Q a hs le_rfl y)
  set V : Ω → ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ := fun ω =>
    (((height P W Q a s x ω, c x ω), (height P W Q a s x' ω, c x' ω)), Z ω) with hV
  have hVm : Measurable[filt P W s] V :=
    (((measurable_height_filt hW Q a le_rfl x).prodMk (hcm x)).prodMk
      ((measurable_height_filt hW Q a le_rfl x').prodMk (hcm x'))).prodMk hZ
  set Φ : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) × (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) → ℝ := fun p =>
    p.1.2 * (cFun d Q s t f p.1.1.1 p.2.1 * cFun d Q s t f p.1.1.2 p.2.2) with hΦ
  have hΦm : Measurable Φ :=
    (measurable_snd.comp measurable_fst).mul
      (((measurable_cFun d Q s t hf).comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_fst.comp measurable_snd))).mul ((measurable_cFun d Q s t hf).comp
          ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_snd))))
  have hL : ∀ ω, Z ω * (cVar P W Q a s t f x ω * cVar P W Q a s t f x' ω) =
      Φ (V ω, (-incrPath P W s x ω, -incrPath P W s x' ω)) := by
    intro ω
    simp only [hΦ, hV, hc]
    rw [cVar_eq_cFun Q a hs hst f x ω, cVar_eq_cFun Q a hs hst f x' ω]
  have hZm : Measurable Z := hZ.mono (MinkowskiContent.Field.filt_le s) le_rfl
  have hint : Integrable (fun ω => Φ (V ω, (-incrPath P W s x ω, -incrPath P W s x' ω))) P := by
    refine (integrable_of_abs_le (hZm.mul ((measurable_cVar Q a hs hst hf x).mul (measurable_cVar Q a hs hst hf x')))
      (C := K * (2 * (Real.exp (d * t) * M) * (2 * (Real.exp (d * t) * M)))) fun ω => ?_).congr
        (Eventually.of_forall hL)
    show |Z ω * (cVar P W Q a s t f x ω * cVar P W Q a s t f x' ω)| ≤ _
    rw [abs_mul, abs_mul]
    have h1 := abs_cVar_le (P := P) (W := W) (s := s) (t := t) Q a hM x ω
    have h2 := abs_cVar_le (P := P) (W := W) (s := s) (t := t) Q a hM x' ω
    have h12 : |cVar P W Q a s t f x ω| * |cVar P W Q a s t f x' ω| ≤
        2 * (Real.exp (d * t) * M) * (2 * (Real.exp (d * t) * M)) :=
      mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    exact (mul_le_mul_of_nonneg_left h12 (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hK ω) (mul_self_nonneg _))
  have hR : ∀ ω, ∫ w, Φ (V ω, w) ∂(BouRabeeGwynne.realWienerLaw.prod BouRabeeGwynne.realWienerLaw) = 0 := by
    intro ω
    simp only [hΦ]
    rw [integral_const_mul, integral_prod_mul (f := fun w₁ => cFun d Q s t f (V ω).1.1 w₁)
      (g := fun w₂ => cFun d Q s t f (V ω).1.2 w₂), integral_cFun_eq_zero d Q hf hM, zero_mul, mul_zero]
  simp_rw [hL]
  rw [integral_freeze_pair hW hs hxx hVm hΦm hint]
  simp_rw [hR, integral_zero]

/-- **Finite-range conditional covariance** (F5 (a)): for `|x − x'| ≥ 2e^{−s}`,
`E[(V_x − V̄_x)(V_{x'} − V̄_{x'}) | 𝓕_s] = 0` a.s. -/
theorem condExp_cVar_mul_cVar_eq_zero (hW : IsWhiteNoise P W) (Q a : ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) {x x' : Rd d}
    (hxx : 2 * Real.exp (-s) ≤ dist x x') :
    P[fun ω => cVar P W Q a s t f x ω * cVar P W Q a s t f x' ω | filt P W s] =ᵐ[P] 0 := by
  have := hW.isProbabilityMeasure
  have hle := MinkowskiContent.Field.filt_le (P := P) (W := W) s
  have hi : Integrable (fun ω => cVar P W Q a s t f x ω * cVar P W Q a s t f x' ω) P :=
    integrable_of_abs_le ((measurable_cVar Q a hs hst hf x).mul (measurable_cVar Q a hs hst hf x'))
      (C := 2 * (Real.exp (d * t) * M) * (2 * (Real.exp (d * t) * M))) fun ω => by
        show |cVar P W Q a s t f x ω * cVar P W Q a s t f x' ω| ≤ _
        rw [abs_mul]
        have h1 := abs_cVar_le (P := P) (W := W) (s := s) (t := t) Q a hM x ω
        have h2 := abs_cVar_le (P := P) (W := W) (s := s) (t := t) Q a hM x' ω
        exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hi (fun _ _ _ => integrableOn_zero)
    (fun A hA _ => ?_) stronglyMeasurable_zero.aestronglyMeasurable).symm
  have hAm : MeasurableSet A := hle _ hA
  have h := integral_mul_cVar_mul_cVar_eq_zero hW Q a hs hst hf hM hxx
    (Z := A.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hA) (K := 1) (abs_indicator_one_le A)
  have e : ∀ ω, A.indicator (fun _ => (1 : ℝ)) ω * (cVar P W Q a s t f x ω * cVar P W Q a s t f x' ω) =
      A.indicator (fun ω => cVar P W Q a s t f x ω * cVar P W Q a s t f x' ω) ω := fun ω =>
    indicator_one_mul_eq A (fun ω => cVar P W Q a s t f x ω * cVar P W Q a s t f x' ω) ω
  simp_rw [e] at h
  rw [integral_indicator hAm] at h
  rw [h]
  simp

/-- **The conditional mean of a one-step variable** (F4 at one point): `E[V^t_x | 𝓕_s] = V^s_x[P_{t−s} f]` a.s., i.e.
`V̄_x = E(V_x | 𝓕_s)` and `cVar = V_x − E(V_x | 𝓕_s)`. -/
theorem condExp_stepVar_eq (hW : IsWhiteNoise P W) (Q a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : Rd d)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) :
    P[stepVar P W Q a t f x | filt P W s] =ᵐ[P] stepVar P W Q a s (killedOpR d Q (t - s) f) x := by
  have := hW.isProbabilityMeasure
  have hle := MinkowskiContent.Field.filt_le (P := P) (W := W) s
  have hfi : Integrable (stepVar P W Q a t f x) P :=
    integrable_of_abs_le (measurable_stepVar Q a (hs.trans hst) hf x) (abs_stepVar_le Q a t hM x)
  have hgm : Measurable[filt P W s] (stepVar P W Q a s (killedOpR d Q (t - s) f) x) :=
    measurable_stepVar_filt hW Q a hs le_rfl (measurable_killedOpR d Q _ hf) x
  have hgi : Integrable (stepVar P W Q a s (killedOpR d Q (t - s) f) x) P :=
    integrable_of_abs_le (hgm.mono hle le_rfl) (abs_stepVar_le Q a s (abs_killedOpR_le d Q hM) x)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hfi (fun _ _ _ => hgi.integrableOn) (fun A hA _ => ?_)
    hgm.stronglyMeasurable.aestronglyMeasurable).symm
  have hAm : MeasurableSet A := hle _ hA
  have h := integral_mul_stepVar_eq hW Q a hs hst x hf hM (Z := A.indicator fun _ => (1 : ℝ))
    (measurable_const.indicator hA) (K := 1) (abs_indicator_one_le A)
  simp_rw [indicator_one_mul_eq] at h
  rw [integral_indicator hAm, integral_indicator hAm] at h
  exact h.symm

/-- **Node `MK:thm11.2#increment-localization`** (MK l. 1661–1664 at P0): for the potential martingale's increments
over `[t_n, t_{n+1}]`, with `V_{n,x} = e^{dt_{n+1}} g_T(Y^a_{t_{n+1}}(x)) 1{t_{n+1} < τ_a(x)}`:
(i) `E(V_{n,x} | 𝓕_{t_n}) = e^{dt_n} (P_ℓ g_T)(Y^a_{t_n}(x)) 1{t_n < τ_a(x)}` (so `cVar = V − E(V | 𝓕_{t_n})`);
(ii) `Cov(V_{n,x}, V_{n,y} | 𝓕_{t_n}) = 0` for `|x − y| ≥ 2e^{−t_n}`;
(iii) `E(Δ_{n+1} − Δ_n)² ≤ C e^{dt_{n+1}} E_a[g_T(Y_{t_{n+1}})²; t_{n+1} < τ]` with `C = |B₁| 2^d e^{dℓ} C_w ‖w‖₁`
(`e^{dt} E_a[f(Y_t); t < τ] = killedOpR d γ t f a`). -/
theorem thm11_2_increment_localization (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) {a : ℝ} (ha : 0 < a)
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {w : Rd d → ℝ} (hwm : Measurable w)
    (hw : Integrable w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) {m : ℝ → ℝ} {A : ℝ} (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    (∀ x : Rd d, P[stepVar P W γ a (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ) (gFun0 γ ℓ T m) x | filt P W (t₀ + n * ℓ)] =ᵐ[P]
        stepVar P W γ a (t₀ + n * ℓ) (killedOpR d γ ℓ (gFun0 γ ℓ T m)) x) ∧
      (∀ x y : Rd d, 2 * Real.exp (-(t₀ + n * ℓ)) ≤ dist x y →
        P[fun ω => cVar P W γ a (t₀ + n * ℓ) (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ) (gFun0 γ ℓ T m) x ω *
            cVar P W γ a (t₀ + n * ℓ) (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ) (gFun0 γ ℓ T m) y ω |
          filt P W (t₀ + n * ℓ)] =ᵐ[P] 0) ∧
      ∫ ω, martIncr0 P W γ a t₀ ℓ T m w n ω ^ 2 ∂P ≤
        volume.real (Metric.ball (0 : Rd d) 1) * 2 ^ d * Real.exp (d * ℓ) * Cw * (∫ x, |w x|) *
          killedOpR d γ (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ) (fun y => gFun0 γ ℓ T m y ^ 2) a := by
  have htn : 0 ≤ t₀ + n * ℓ := by positivity
  have hst : t₀ + n * ℓ ≤ t₀ + ((n + 1 : ℕ) : ℝ) * ℓ := by push_cast; nlinarith
  have hgm := measurable_gFun0 γ ℓ T hm
  have hgb := abs_gFun0_le hγ hℓ hη hm hmA hT
  refine ⟨fun x => ?_, fun x y hxy => condExp_cVar_mul_cVar_eq_zero hW γ a htn hst hgm hgb hxy, ?_⟩
  · have h := condExp_stepVar_eq hW γ a htn hst x hgm hgb (P := P)
    rwa [grid_succ_sub] at h
  · have h := integral_sq_integral_cVar_le hW γ ha htn hst hgm hgb hwm hw hCw (P := P)
    refine h.trans (le_of_eq ?_)
    have e : (2 * Real.exp (-(t₀ + n * ℓ))) ^ d * Real.exp (d * (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ)) =
        2 ^ d * Real.exp (d * ℓ) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2; push_cast; ring
    calc volume.real (Metric.ball (0 : Rd d) 1) * (2 * Real.exp (-(t₀ + n * ℓ))) ^ d * Cw * (∫ x, |w x|) *
          (Real.exp (d * (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ)) *
            killedOpR d γ (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ) (fun y => gFun0 γ ℓ T m y ^ 2) a)
        = volume.real (Metric.ball (0 : Rd d) 1) * ((2 * Real.exp (-(t₀ + n * ℓ))) ^ d *
            Real.exp (d * (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ))) * Cw * (∫ x, |w x|) *
            killedOpR d γ (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ) (fun y => gFun0 γ ℓ T m y ^ 2) a := by ring
      _ = _ := by rw [e]; ring

/-! ## Node `MK:thm11.2#potential-martingale` -/

/-- **The remaining occupation is a conditional expectation** (MK l. 1651): for every start `t₀ ≥ 0`,
`occ(t₀, F_T) = E[J̄_T(t₀) | 𝓕_{t₀}]` a.s., where `J̄_T(t₀) = Σ_{j ≥ 0} occ(t₀ + jℓ, q_T)` is the occupation remaining
after `t₀` (for `t₀ = t_n` this is `Σ_{j ≥ n} occ(t_j, q_T)`). -/
theorem condExp_occJbar_eq (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {a : ℝ}
    (ha : 0 < a) {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {w : Rd d → ℝ}
    (hwm : Measurable w) (hw : Integrable w) {m : ℝ → ℝ} {A : ℝ} (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (T : ℝ) :
    occ P W γ a t₀ (fFun γ 0 γ ℓ T m) w =ᵐ[P] P[occJbar P W γ γ a t₀ ℓ T m w | filt P W t₀] := by
  have := hW.isProbabilityMeasure
  have hle := MinkowskiContent.Field.filt_le (P := P) (W := W) t₀
  have htn : ∀ k : ℕ, 0 ≤ t₀ + k * ℓ := fun k => by positivity
  set o : ℕ → Ω → ℝ := fun j => occ P W γ a (t₀ + j * ℓ) (qFun γ T m) w with ho
  set F : ℕ → Ω → ℝ := fun k => occ P W γ a (t₀ + k * ℓ) (fFun γ 0 γ ℓ T m) w with hF
  have hom : ∀ j, Measurable (o j) := fun j => measurable_occ γ a (htn j) (measurable_qFun γ T hm) hwm
  have hFm : ∀ k, Measurable (F k) := fun k => measurable_occ γ a (htn k) (measurable_fFun hm) hwm
  have hFb := abs_fFun_le_crit hγ hℓ hη hmA (T := T)
  have hFi : ∀ k, Integrable (F k) P := fun k => integrable_of_abs_le (hFm k) (abs_occ_le γ a _ hFb hw)
  have hoi : ∀ j, Integrable (o j) P := fun j =>
    integrable_of_abs_le (hom j) (abs_occ_le γ a _ (abs_qFun_le_const hγ.le hη.le hmA) hw)
  have hJi := integrable_occJbar_crit hW hγd ha ht₀ hℓ hη hm hmA hwm hw T
  have hS := ae_summable_occ_qFun_crit hW hγd ha ht₀ hℓ hη hm hmA hwm hw T
  -- the partial sums converge to `J̄_T` in `L¹`
  have hbd : ∀ k : ℕ, ∫⁻ ω, ‖(∑ j ∈ Finset.range k, o j ω) - occJbar P W γ γ a t₀ ℓ T m w ω‖ₑ ∂P ≤
      (∫⁻ x, ‖w x‖ₑ) * ∑' j : ℕ, genSum d γ γ a t₀ ℓ T m (j + k) := by
    intro k
    calc ∫⁻ ω, ‖(∑ j ∈ Finset.range k, o j ω) - occJbar P W γ γ a t₀ ℓ T m w ω‖ₑ ∂P
        ≤ ∫⁻ ω, ∑' j : ℕ, ‖o (j + k) ω‖ₑ ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hS] with ω hω
          have hsum : Summable fun j : ℕ => o j ω := Summable.of_norm (ENNReal.summable_toReal hω)
          have e := hsum.sum_add_tsum_nat_add k
          have e2 : (∑ j ∈ Finset.range k, o j ω) - occJbar P W γ γ a t₀ ℓ T m w ω =
              -∑' j : ℕ, o (j + k) ω := by
            rw [occJbar, ← e]; ring
          rw [e2, enorm_neg]
          exact enorm_tsum_le_tsum_enorm
      _ = ∑' j : ℕ, ∫⁻ ω, ‖o (j + k) ω‖ₑ ∂P := lintegral_tsum fun j => (hom _).enorm.aemeasurable
      _ ≤ ∑' j : ℕ, (∫⁻ x, ‖w x‖ₑ) * genSum d γ γ a t₀ ℓ T m (j + k) :=
          ENNReal.tsum_le_tsum fun j => lintegral_enorm_occ_qFun_le hW ha ht₀ hℓ hm hwm (j + k)
      _ = (∫⁻ x, ‖w x‖ₑ) * ∑' j : ℕ, genSum d γ γ a t₀ ℓ T m (j + k) := ENNReal.tsum_mul_left
  have hL1S : Tendsto (fun k : ℕ => ∫⁻ ω, ‖(∑ j ∈ Finset.range k, o j ω) - occJbar P W γ γ a t₀ ℓ T m w ω‖ₑ ∂P)
      atTop (𝓝 0) := by
    have h0 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_sum_nat_add _ (genSum_ne_top_tsum_crit hW hγd ha ht₀ hℓ
      hη hm hmA T)) (Or.inr hw.2.ne) (a := ∫⁻ x, ‖w x‖ₑ)
    rw [mul_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun k => bot_le) hbd
  have hL1F : Tendsto (fun k : ℕ => ∫⁻ ω, ‖F k ω - (fun _ => (0 : ℝ)) ω‖ₑ ∂P) atTop (𝓝 0) := by
    simp only [sub_zero]
    exact tendsto_lintegral_enorm_occ_fFun_crit hW hγd ha ht₀ hℓ hη hm hmA hwm hw
  have hmart := martingale_potMart hW hγ hγd hℓ hη hm hmA ht₀ hwm hw (P := P) (a := a) (T := T)
  refine ae_eq_condExp_of_forall_setIntegral_eq hle hJi (fun _ _ _ => (hFi 0).integrableOn.congr_fun
    (fun ω _ => by simp [hF]) (hle _ ‹_›)) (fun s hs _ => ?_)
    (stronglyMeasurable_occ_filt hW γ a ht₀ le_rfl (measurable_fFun hm) hwm).aestronglyMeasurable
  have hs0 : MeasurableSet[gridFilt P W t₀ ℓ hℓ.le 0] s := by
    have e : t₀ + ((0 : ℕ) : ℝ) * ℓ = t₀ := by simp
    rw [gridFilt_apply, e]; exact hs
  have hk : ∀ k : ℕ, ∫ ω in s, occ P W γ a t₀ (fFun γ 0 γ ℓ T m) w ω ∂P =
      ∫ ω in s, (∑ j ∈ Finset.range k, o j ω) ∂P + ∫ ω in s, F k ω ∂P := by
    intro k
    have h := hmart.setIntegral_eq (Nat.zero_le k) hs0
    have e0 : ∀ ω, potMart P W γ a t₀ ℓ T m w 0 ω = occ P W γ a t₀ (fFun γ 0 γ ℓ T m) w ω := fun ω => by
      simp [potMart, occProc]
    simp_rw [e0] at h
    rw [h]
    have hiS : Integrable (fun ω => ∑ j ∈ Finset.range k, o j ω) P := integrable_finsetSum _ fun j _ => hoi j
    exact integral_add hiS.integrableOn (hFi k).integrableOn
  have hT1 : Tendsto (fun k : ℕ => ∫ ω in s, (∑ j ∈ Finset.range k, o j ω) ∂P) atTop
      (𝓝 (∫ ω in s, occJbar P W γ γ a t₀ ℓ T m w ω ∂P)) :=
    tendsto_setIntegral_of_L1 _ hJi.aestronglyMeasurable
      (Eventually.of_forall fun k => integrable_finsetSum _ fun j _ => hoi j) hL1S s
  have hT2 : Tendsto (fun k : ℕ => ∫ ω in s, F k ω ∂P) atTop (𝓝 (∫ ω in s, (fun _ => (0 : ℝ)) ω ∂P)) :=
    tendsto_setIntegral_of_L1 _ aestronglyMeasurable_const (Eventually.of_forall hFi) hL1F s
  have hT := hT1.add hT2
  simp only [integral_zero, add_zero] at hT
  have hc : Tendsto (fun k : ℕ => ∫ ω in s, (∑ j ∈ Finset.range k, o j ω) ∂P + ∫ ω in s, F k ω ∂P) atTop
      (𝓝 (∫ ω in s, occ P W γ a t₀ (fFun γ 0 γ ℓ T m) w ω ∂P)) := by
    simp_rw [← hk]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hc hT

/-- **Node `MK:thm11.2#potential-martingale`** (MK l. 1645–1657 at P0), for `T ≥ 0`:
(i) `M_n = Σ_{j<n} occ(t_j, q_T) + occ(t_n, F_T)` is an `(𝓕_{t_n})`-martingale;
(ii) its last term is the conditional expected remaining occupation, `occ(t_n, F_T) = E[Σ_{j≥n} occ(t_j, q_T) | 𝓕_{t_n}]`,
and tends to `0` in `L¹`;
(iii) `Δ_n = M_n − c_m H^a_{t_n}(w)` is a martingale whose initial value satisfies
`E Δ_0² ≤ (e^{dt₀} ‖w‖₁ C₅⁰ A e^{−c₀T})²` (the sup part of (11.5); `c₀ = c0Rate γ 0 ℓ η`);
(iv) its increments are `Δ_{n+1} − Δ_n = ∫ w(x) (V_{n,x} − E(V_{n,x} | 𝓕_{t_n})) dx` (`martIncr0`, with
`thm11_2_increment_localization` (i) identifying `E(V_{n,x} | 𝓕_{t_n})`). -/
theorem thm11_2_potential_martingale (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    {a : ℝ} (ha : 0 < a) {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {w : Rd d → ℝ}
    (hwm : Measurable w) (hw : Integrable w) {m : ℝ → ℝ} {A : ℝ} (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) {T : ℝ} (hT : 0 ≤ T) :
    Martingale (potMart P W γ a t₀ ℓ T m w) (gridFilt P W t₀ ℓ hℓ.le) P ∧
      (∀ n : ℕ, occ P W γ a (t₀ + n * ℓ) (fFun γ 0 γ ℓ T m) w =ᵐ[P]
        P[fun ω => ∑' j : ℕ, occ P W γ a ((t₀ + n * ℓ) + j * ℓ) (qFun γ T m) w ω | filt P W (t₀ + n * ℓ)]) ∧
      Tendsto (fun n : ℕ => ∫⁻ ω, ‖occ P W γ a (t₀ + n * ℓ) (fFun γ 0 γ ℓ T m) w ω‖ₑ ∂P) atTop (𝓝 0) ∧
      (∀ n ω, mart0 P W γ a t₀ ℓ T m w n ω =
        potMart P W γ a t₀ ℓ T m w n ω - mConst γ ℓ m * occ P W γ a (t₀ + n * ℓ) (harmonicH0 γ) w ω) ∧
      Martingale (mart0 P W γ a t₀ ℓ T m w) (gridFilt P W t₀ ℓ hℓ.le) P ∧
      ∫ ω, mart0 P W γ a t₀ ℓ T m w 0 ω ^ 2 ∂P ≤
        (Real.exp (d * t₀) * (∫ x, |w x|) * c5Const0 γ ℓ η) ^ 2 * A ^ 2 * Real.exp (-(2 * c0Rate γ 0 ℓ η * T)) ∧
      (∀ n ω, mart0 P W γ a t₀ ℓ T m w (n + 1) ω - mart0 P W γ a t₀ ℓ T m w n ω =
        martIncr0 P W γ a t₀ ℓ T m w n ω) := by
  have := hW.isProbabilityMeasure
  refine ⟨martingale_potMart hW hγ hγd hℓ hη hm hmA ht₀ hwm hw,
    fun n => condExp_occJbar_eq hW hγ hγd ha hℓ hη (by positivity) hwm hw hm hmA T,
    tendsto_lintegral_enorm_occ_fFun_crit hW hγd ha ht₀ hℓ hη hm hmA hwm hw,
    fun n ω => mart0_eq_potMart_sub hγ hℓ hη hm hmA ht₀ hw n ω,
    martingale_mart0 hW hγ hγd hℓ hη hm hmA ht₀ hT hwm hw, ?_,
    fun n ω => mart0_succ_sub hγ hγd hℓ hη hm hmA ht₀ hT hw n ω⟩
  have h := integral_sq_mart0_zero_le hγ hℓ hη hm hmA hT hw (P := P) (W := W) (a := a) (t₀ := t₀)
  rw [probReal_univ, one_mul] at h
  refine h.trans (le_of_eq ?_)
  have e : Real.exp (-(c0Rate γ 0 ℓ η * T)) ^ 2 = Real.exp (-(2 * c0Rate γ 0 ℓ η * T)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [← e]; ring

/-! ## The OCC-A headline, conditional on the predecessor headlines (plan rule D-6) -/

/-- **OCC-A headline, conditional form** (plan rule D-6 / CR16): the headline `lintegral_sq_occJbar_sub_le_crit`
under the four predecessor headlines (KC-A `lintegral_potential_eq_crit`, OCC-0 `lintegral_centOcc_unit_rpow_le`,
CH-L101 `exists_isHarmLimCrit`, CH-NU `exists_barrierLimit`), copied from the plan as `Prop`-valued binders. None of the
four is used: the proof needs only the landed library lemmas of KC-A, OCC-0 and CH-L101 and the hypothesis `hH`
(`C = martConst0`, `c₀ = c0Rate γ 0 ℓ η`; `lintegral_sq_occJbar_sub_le_crit'`). -/
theorem lintegral_sq_occJbar_sub_le_crit_of
    (_hKCA : ∀ {γ d : ℝ} (_hγd : γ ^ 2 - 2 * d = 0) {y : ℝ} (_hy : 0 ≤ y) {f : ℝ → ℝ≥0∞} (_hf : Measurable f),
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (d * t)) *
          ∫⁻ w in MinkowskiContent.Killed.survSet y γ t.toNNReal, f (y + γ * t + w t.toNNReal)
            ∂BouRabeeGwynne.realWienerLaw =
        ∫⁻ z in Ioi 0, ENNReal.ofReal (Real.exp (γ * (z - y)) * (2 * min y z)) * f z)
    (_hOCC0 : ∀ {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
      (_hW : IsWhiteNoise P W) {γ : ℝ} (_hγ : 0 < γ) (_hγd : γ ^ 2 = 2 * d)
      {a : ℝ} (_ha : 0 < a) {t₀ ℓ : ℝ} (_ht₀ : 0 ≤ t₀) (_hℓ : 0 < ℓ) (R : ℝ) {p : ℝ} (_hp1 : 1 < p) (_hp2 : p < 3 / 2)
      {w : Rd d → ℝ} (_hwm : Measurable w) (_hwc : HasCompactSupport w) {Cw : ℝ} (_hCw : ∀ x, |w x| ≤ Cw),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {𝒵 : Type} [MeasurableSpace 𝒵] (Z : ℕ → Rd d → Ω → 𝒵) (ν : Measure 𝒵) (θ : ℝ → 𝒵 → ℝ)
        (B : ℝ), IsMarks P W R t₀ ℓ Z ν → Measurable (Function.uncurry θ) → (∀ u z, u ∉ Ico (0 : ℝ) 1 → θ u z = 0) →
        (∀ u, ∫⁻ z, ‖θ u z‖ₑ ^ p ∂ν ≤ ENNReal.ofReal B) → ∀ S : ℝ, -1 ≤ S →
          ∫⁻ ω, ‖∑' n : ℕ, ∫ x, w x * centVar P W γ γ a (t₀ + n * ℓ) S θ ν (Z n) x ω‖ₑ ^ p ∂P ≤
            ENNReal.ofReal (C * B * (1 + max S 0) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * S))))
    (_hL101 : ∀ {d : ℕ} [NeZero d] (_hd : 2 ≤ d) {β : ℝ} (_hβ : 0 < β) (_hβd : β ^ 2 = 2 * d)
      {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (_hW : IsWhiteNoise P W) {a : ℝ}
      (_ha : 0 < a),
      ∃ Hinf : (Rd d → ℝ) → Ω → ℝ, IsHarmLimCrit P W β a Hinf ∧ ∀ w : Rd d → ℝ, Measurable w → Measurable (Hinf w))
    (_hNU : ∀ {d : ℕ} [NeZero d] (_hd : 2 ≤ d) {β : ℝ} (_hβ : 0 < β) (_hβd : β ^ 2 = 2 * d)
      {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (_hW : IsWhiteNoise P W) {a : ℝ}
      (_ha : 0 < a),
      ∃ ν : Ω → Measure (Rd d), (∀ B : Set (Rd d), MeasurableSet B → Measurable fun ω => ν ω B) ∧
        (∀ᵐ ω ∂P, IsBarrierLimit d β a (bandPathFun P W ω) (ν ω)) ∧
        ∀ B : Set (Rd d), MeasurableSet B → ∫⁻ ω, ν ω B ∂P = ENNReal.ofReal a * volume B)
    (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    {a : ℝ} (ha : 0 < a) {ℓ : ℝ} (hℓ : 0 < ℓ) {η : ℝ} (hη : 0 < η) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {w : Rd d → ℝ}
    (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    {Hinf : (Rd d → ℝ) → Ω → ℝ} (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 0 < c₀ ∧ ∀ (m : ℝ → ℝ) (A : ℝ), Measurable m →
      (∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) → ∀ T : ℝ, 0 ≤ T →
        ∫⁻ ω, ENNReal.ofReal ((occJbar P W γ γ a t₀ ℓ T m w ω - mConst γ ℓ m * Hinf w ω) ^ 2) ∂P ≤
          ENNReal.ofReal (C * A ^ 2 * Real.exp (-(2 * c₀ * T))) := by
  have hCw0 : 0 ≤ Cw := (abs_nonneg _).trans (hCw 0)
  have hw1 : 0 ≤ ∫ x, |w x| := integral_nonneg fun x => abs_nonneg _
  exact ⟨martConst0 d γ a t₀ ℓ η Cw (∫ x, |w x|), c0Rate γ 0 ℓ η, martConst0_nonneg d hγ ha hℓ hCw0 hw1,
    c0Rate_pos_crit hγ hℓ hη, fun m A hm hmA T hT =>
      lintegral_sq_occJbar_sub_le_crit' hW hγ hγd ha hℓ hη ht₀ hwm hwc hCw hH hm hmA hT⟩

end CriticalCase.MK.Occupation
