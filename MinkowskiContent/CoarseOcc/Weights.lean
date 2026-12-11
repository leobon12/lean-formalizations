import MinkowskiContent.CoarseOcc.Theorem

/-!
# Theorem 12.1: scale-dependent weights, the monotone version, absolute convergence (blueprint C.12.1 Steps 6–7, (i))

Source: [MC] §12, Theorem 12.1 ("The sums are absolutely convergent. The conclusion also holds with uniformly bounded
deterministic weights `w_n` of common compact support and `‖w_n − w‖_∞ → 0`. If the unnormalized sums are nonnegative and
nondecreasing in `T`, convergence holds through all real `T → ∞`."); blueprint `blueprint/C.md` **C.12.1** (i), Steps 6–7.

* `ProfChar.abs` — `|φ|` satisfies (12.1)–(12.2) with the same constants;
* **`theorem12_1_abs`** — (i): for every real `T`, a.s. `Σ_n e^{dt_n} ∫ |w_n||φ(Y^a_{t_n}(x) − T, g_{t_n,x}, Z_n(x))| dx < ∞`
  (with an `L¹` bound), for uniformly bounded weights of common compact support;
* **`theorem12_1_weights`** — (ii) with weights `w_n → w` uniformly (Step 6: the first `N` generations vanish along `T_j`,
  the rest is bounded by `sup_{n≥N}‖w_n − w‖_∞` times the absolute occupation of `|φ|` with weight `1_K`);
* **`theorem12_1_mono`** — (iii): if the unnormalized sums are nonnegative and nondecreasing in `T`, convergence through all
  real `T → ∞` (Step 7, MC-4's interpolation along `T_j = √j`);
* **`theorem12_1`** — the bundle (i)–(iii).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Filtration (height)
open MinkowskiContent.Chaos (IsParam barrier harmLim)
open MinkowskiContent.Profile (PBall prof ProfChar profLaw cPhi)
open MinkowskiContent.Occupation (IsMarks)

namespace MinkowskiContent.CoarseOcc

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
  {𝒵 : Type*} [MeasurableSpace 𝒵] {ρ : ℝ}

/-- `|φ|` satisfies (12.1)–(12.2) with the same constants (`r ≥ 0`). -/
theorem ProfChar.abs {ν : Measure 𝒵} {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {γ η κ C r : ℝ}
    (hφ : ProfChar ν φ γ η κ C r) (hr : 0 ≤ r) : ProfChar ν (fun u g z => |φ u g z|) γ η κ C r where
  measurable := hφ.measurable.abs
  bound u g := by simpa only [abs_abs] using hφ.bound u g
  lip u g g' := (lintegral_mono fun z => ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) hr)).trans (hφ.lip u g g')

/-- **(i), absolute convergence** (blueprint C.12.1 (i); [MC] "The sums are absolutely convergent"): for weights `ws`
bounded by `Cw` and vanishing off the compact `K`, for every real `T`, the absolute series has finite expectation, hence
is a.s. finite. -/
theorem theorem12_1_abs [NeZero d] (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) (hρ : 0 < ρ)
    {R t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C : ℝ} (hη : 0 < η) (hC : 0 ≤ C)
    (hφ1 : ProfChar ν φ γ η κ C 1) {a : ℝ} (ha : 0 < a) {K : Set (Rd d)} (hK : IsCompact K)
    {ws : ℕ → Rd d → ℝ} (hwsm : ∀ n, Measurable (ws n)) {Cw : ℝ} (hCws : ∀ n x, |ws n x| ≤ Cw)
    (hwsK : ∀ n x, x ∉ K → ws n x = 0) (T : ℝ) :
    ∫⁻ ω, ∑' n : ℕ, absGen P W Q a ρ (t₀ + n * ℓ) T φ (Z n) (ws n) ω ∂P ≠ ⊤ ∧
      ∀ᵐ ω ∂P, ∑' n : ℕ, absGen P W Q a ρ (t₀ + n * ℓ) T φ (Z n) (ws n) ω < ⊤ := by
  have := hW.isProbabilityMeasure
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_point_le (P := P) hW hp hρ.le hφ1 hC
  have hCw0 : 0 ≤ Cw := (abs_nonneg _).trans (hCws 0 0)
  set B : ℝ≥0∞ := ENNReal.ofReal Cw * volume K
  have hB : ∀ n, ∫⁻ x, ENNReal.ofReal |ws n x| ≤ B := by
    intro n
    calc ∫⁻ x, ENNReal.ofReal |ws n x| = ∫⁻ x, K.indicator (fun x => ENNReal.ofReal |ws n x|) x :=
          lintegral_congr fun x => by
            by_cases hx : x ∈ K
            · rw [indicator_of_mem hx]
            · rw [indicator_of_notMem hx, hwsK n x hx, abs_zero, ENNReal.ofReal_zero]
      _ ≤ ∫⁻ x, K.indicator (fun _ => ENNReal.ofReal Cw) x :=
          lintegral_mono fun x => indicator_le_indicator (ENNReal.ofReal_le_ofReal (hCws n x))
      _ = B := lintegral_indicator_const hK.isClosed.measurableSet _
  have hBtop : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne
  have h := lintegral_tsum_absGen_le hW hp ha ht₀ hℓ hZ hφ1.measurable hη hK₂0
    (fun t T x _ _ ht hZx hlaw => hK₂ t a T x ht hZx hlaw) hwsm hB T
  have hfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top hBtop ENNReal.ofReal_ne_top) h
  refine ⟨hfin, ?_⟩
  exact ae_lt_top' (Measurable.tsum fun n =>
    measurable_absGen hφ1.measurable Q a _ T (hZ.meas n) (hwsm n)).aemeasurable hfin

/-- **Theorem 12.1 with scale-dependent weights** (blueprint C.12.1 Step 6; [MC] Theorem 12.1): for weights `ws`
bounded by `Cw`, vanishing off the compact `K` and converging uniformly to `w`, a.s. on `E_a(K)`,
`e^{−γT_j} Σ_n e^{dt_n} ∫ ws_n(x) φ(Y^a_{t_n}(x) − T_j, g_{t_n,x}, Z_n(x)) dx → c_φ H^a_∞(w)`, `T_j = √j + b₀`. -/
theorem theorem12_1_weights [NeZero d] (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) (hρ : 0 < ρ)
    {R t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵} [IsProbabilityMeasure ν]
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C P' : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hP' : 1 < P') (hφ1 : ProfChar ν φ γ η κ C 1) (hφP : ProfChar ν φ γ η κ C P') {a : ℝ}
    (ha : 0 < a) {K : Set (Rd d)} (hK : IsCompact K) {w : Rd d → ℝ} (hwm : Measurable w)
    {ws : ℕ → Rd d → ℝ} (hwsm : ∀ n, Measurable (ws n)) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    (hCws : ∀ n x, |ws n x| ≤ Cw) (hwK : ∀ x, x ∉ K → w x = 0) (hwsK : ∀ n x, x ∉ K → ws n x = 0)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |ws n x - w x| ≤ ε) (b₀ : ℝ) :
    ∀ᵐ ω ∂P, ω ∈ barrier P W Q a K →
      Tendsto (fun j : ℕ => profOcc P W γ Q a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z ws ω) atTop
        (𝓝 (cPhi ℓ γ (profLaw d ρ γ) ν φ * harmLim P W γ δ Q a w ω)) := by
  have := hW.isProbabilityMeasure
  have hγ := hp.γ_pos
  have hδ := hp.δ_pos
  have hCw0 : 0 ≤ Cw := (abs_nonneg _).trans (hCw 0)
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hφm := hφ1.measurable
  set v : Rd d → ℝ := K.indicator fun _ => 1 with hv
  have hvm : Measurable v := measurable_const.indicator hKm
  have hv0 : ∀ x, 0 ≤ v x := fun x => by by_cases hx : x ∈ K <;> simp [hv, hx]
  have hv1 : ∀ x, |v x| ≤ 1 := fun x => by by_cases hx : x ∈ K <;> simp [hv, hx]
  have hvK : ∀ x, x ∉ K → v x = 0 := fun x hx => by simp [hv, hx]
  have hbound : ∀ (u : Rd d → ℝ) (c : ℝ), (∀ x, x ∉ K → u x = 0) → (∀ x, |u x| ≤ c) → ∀ x, |u x| ≤ c * v x := by
    intro u c huK huc x
    by_cases hx : x ∈ K
    · simp only [hv, indicator_of_mem hx, mul_one]; exact huc x
    · simp [hv, hx, huK x hx]
  have hwv := hbound w Cw hwK hCw
  have hwsv : ∀ n x, |ws n x| ≤ Cw * v x := fun n => hbound (ws n) Cw (hwsK n) (hCws n)
  have hdiff : ∀ n x, |ws n x - w x| ≤ (2 * Cw) * v x := fun n => hbound (fun x => ws n x - w x) (2 * Cw)
    (fun x hx => by simp [hwsK n x hx, hwK x hx]) fun x => (abs_sub _ _).trans (by linarith [hCws n x, hCw x])
  have hvc : HasCompactSupport v := HasCompactSupport.intro hK hvK
  have hBv : ∫⁻ x, ENNReal.ofReal |v x| ≠ ⊤ := by
    have h := (MinkowskiContent.Occupation.integrable_of_compact hvm hvc hv1).2
    rw [HasFiniteIntegral] at h
    simp_rw [Real.enorm_eq_ofReal_abs] at h
    exact h.ne
  -- the almost sure events
  have E1 := theorem12_1_fixed hW hp hρ ht₀ hℓ hZ hη hκ hC hP' hφ1 hφP ha hK hwm hCw hwK b₀
  have E2 := theorem12_1_fixed hW hp hρ ht₀ hℓ hZ hη hκ hC hP' (ProfChar.abs hφ1 zero_le_one)
    (ProfChar.abs hφP (by linarith)) ha hK hvm hv1 hvK b₀
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_point_le (P := P) hW hp hρ.le hφ1 hC
  have E3 : ∀ᵐ ω ∂P, ∀ n : ℕ, Tendsto (fun j : ℕ => ENNReal.ofReal (Real.exp (-(γ * (√(j : ℝ) + b₀)))) *
      absGen P W Q a ρ (t₀ + n * ℓ) (√(j : ℝ) + b₀) φ (Z n) v ω) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun n => ae_tendsto_zero_of_tsum_lintegral_ne_top' (fun j =>
      (measurable_const.mul (measurable_absGen hφm Q a _ _ (hZ.meas n) hvm)).aemeasurable) ?_
    set cn : ℝ := η * (a + δ * (t₀ + n * ℓ)) + η ^ 2 * (t₀ + n * ℓ)
    refine ne_top_of_le_ne_top (tsum_mul_ofReal_ne_top hBv (C := K₂ * Real.exp (-(γ * a)) * Real.exp (cn - η * b₀))
      (by positivity) (fun j => (Real.exp_pos _).le) (MinkowskiContent.Occupation.summable_exp_neg_mul_sqrt hη))
      (ENNReal.tsum_le_tsum fun j => (lintegral_gen_le hW ht₀ hℓ hZ hφm hη.le hK₂0
        (fun t T x _ _ ht hZx hlaw => hK₂ t a T x ht hZx hlaw) hvm _ n).trans (le_of_eq ?_))
    congr 2
    rw [mul_assoc (K₂ * Real.exp (-(γ * a))), ← Real.exp_add]
    congr 2
    ring
  have E4 : ∀ᵐ ω ∂P, ∀ j : ℕ, ∑' n : ℕ, absGen P W Q a ρ (t₀ + n * ℓ) (√(j : ℝ) + b₀) φ (Z n) v ω ≠ ⊤ := by
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [(theorem12_1_abs hW hp hρ ht₀ hℓ hZ hη hC hφ1 ha hK (ws := fun _ => v) (fun _ => hvm)
      (fun _ => hv1) (fun _ => hvK) _).2] with ω hω
    exact hω.ne
  filter_upwards [E1, E2, E3, E4] with ω h1 h2 h3 h4 hω
  have h1 := h1 hω
  have h2 := h2 hω
  -- the generation values
  set mV : ℕ → ℕ → Rd d → ℝ := fun j n x => Real.exp (d * (t₀ + n * ℓ)) *
    φ (height P W Q a (t₀ + n * ℓ) x ω - (√(j : ℝ) + b₀)) (prof P W ρ (t₀ + n * ℓ) x ω) (Z n x ω) with hmV
  have hmVm : ∀ j n : ℕ, Measurable (mV j n) := fun j n => measurable_const.mul
    ((measurable_pval_uncurry hφm Q a (t₀ + n * ℓ) _ (hZ.meas n)).comp measurable_prodMk_right)
  have hgen_eq : ∀ j n : ℕ, absGen P W Q a ρ (t₀ + n * ℓ) (√(j : ℝ) + b₀) φ (Z n) v ω =
      ∫⁻ x, ENNReal.ofReal (v x * |mV j n x|) := fun j n => lintegral_congr fun x => by
    simp only [hmV]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hv0 x)]
    ring_nf
  have hgen_fin : ∀ j n : ℕ, ∫⁻ x, ENNReal.ofReal (v x * |mV j n x|) ≠ ⊤ := fun j n => by
    rw [← hgen_eq]
    exact ne_top_of_le_ne_top (h4 j) (ENNReal.le_tsum (f := fun n : ℕ =>
      absGen P W Q a ρ (t₀ + n * ℓ) (√(j : ℝ) + b₀) φ (Z n) v ω) n)
  have hintv : ∀ j n : ℕ, Integrable fun x => v x * |mV j n x| := fun j n =>
    ⟨(hvm.mul (hmVm j n).abs).aestronglyMeasurable, by
      rw [HasFiniteIntegral]
      refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) (hgen_fin j n).lt_top
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hv0 x) (abs_nonneg _))]⟩
  have hint_toReal : ∀ j n : ℕ, ∫ x, v x * |mV j n x| =
      (absGen P W Q a ρ (t₀ + n * ℓ) (√(j : ℝ) + b₀) φ (Z n) v ω).toReal := fun j n => by
    rw [hgen_eq, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => mul_nonneg (hv0 x) (abs_nonneg _))
      (hintv j n).1]
  have hsv : ∀ j : ℕ, Summable fun n => ∫ x, v x * |mV j n x| := fun j => by
    simp_rw [hint_toReal j]; exact ENNReal.summable_toReal (h4 j)
  have hdom : ∀ (u : Rd d → ℝ), Measurable u → (∀ x, |u x| ≤ Cw * v x) → ∀ j n : ℕ,
      Integrable fun x => u x * mV j n x := fun u hu huv j n =>
    ((hintv j n).const_mul Cw).mono' (hu.mul (hmVm j n)).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (huv x) (abs_nonneg _))
  have hint_ws : ∀ j n : ℕ, Integrable fun x => ws n x * mV j n x := fun j n => hdom (ws n) (hwsm n) (hwsv n) j n
  have hint_w : ∀ j n : ℕ, Integrable fun x => w x * mV j n x := fun j n => hdom w hwm hwv j n
  -- the occupations in terms of `mV`
  have hS_ws : ∀ j : ℕ, profOcc P W γ Q a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z ws ω =
      Real.exp (-(γ * (√(j : ℝ) + b₀))) * ∑' n, ∫ x, ws n x * mV j n x := fun j => by
    simp only [profOcc]
    congr 1
    refine tsum_congr fun n => ?_
    rw [← integral_const_mul]
    congr 1; funext x; simp only [hmV]; ring
  have hS_w : ∀ j : ℕ, profOcc P W γ Q a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z (fun _ => w) ω =
      Real.exp (-(γ * (√(j : ℝ) + b₀))) * ∑' n, ∫ x, w x * mV j n x := fun j => by
    simp only [profOcc]
    congr 1
    refine tsum_congr fun n => ?_
    rw [← integral_const_mul]
    congr 1; funext x; simp only [hmV]; ring
  have hS_abs : ∀ j : ℕ, profOcc P W γ Q a ρ t₀ ℓ (√(j : ℝ) + b₀) (fun u g z => |φ u g z|) Z (fun _ => v) ω =
      Real.exp (-(γ * (√(j : ℝ) + b₀))) * ∑' n, ∫ x, v x * |mV j n x| := fun j => by
    simp only [profOcc]
    congr 1
    refine tsum_congr fun n => ?_
    rw [← integral_const_mul]
    congr 1; funext x; simp only [hmV]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]; ring
  -- one generation vanishes along `T_j`
  have hgen_lim : ∀ n : ℕ, Tendsto (fun j : ℕ => Real.exp (-(γ * (√(j : ℝ) + b₀))) *
      ∫ x, v x * |mV j n x|) atTop (𝓝 0) := by
    intro n
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h3 n)
    rw [ENNReal.toReal_zero] at h
    refine h.congr fun j => ?_
    simp only [Function.comp_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, hint_toReal]
  -- the core bound
  have hD : ∀ (j N : ℕ) (ε : ℝ), 0 ≤ ε → (∀ n, N ≤ n → ∀ x, |ws n x - w x| ≤ ε * v x) →
      |profOcc P W γ Q a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z ws ω -
          profOcc P W γ Q a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z (fun _ => w) ω| ≤
        (∑ n ∈ Finset.range N, 2 * Cw * (Real.exp (-(γ * (√(j : ℝ) + b₀))) * ∫ x, v x * |mV j n x|)) +
          ε * profOcc P W γ Q a ρ t₀ ℓ (√(j : ℝ) + b₀) (fun u g z => |φ u g z|) Z (fun _ => v) ω := by
    intro j N ε hε0 hε
    have hcore := MinkowskiContent.Occupation.abs_tsum_weights_sub_le (mV := mV j) (hint_ws j) (hint_w j)
      (hintv j) (hsv j) hv0 hwsv hwv hdiff hε0 hε
    rw [hS_ws, hS_w, hS_abs, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(γ * (√(j : ℝ) + b₀))) * |(∑' n, ∫ x, ws n x * mV j n x) - ∑' n, ∫ x, w x * mV j n x|
        ≤ Real.exp (-(γ * (√(j : ℝ) + b₀))) * ((∑ n ∈ Finset.range N, 2 * Cw * ∫ x, v x * |mV j n x|) +
            ε * ∑' n, ∫ x, v x * |mV j n x|) := mul_le_mul_of_nonneg_left hcore (Real.exp_pos _).le
      _ = (∑ n ∈ Finset.range N, 2 * Cw * (Real.exp (-(γ * (√(j : ℝ) + b₀))) * ∫ x, v x * |mV j n x|)) +
            ε * (Real.exp (-(γ * (√(j : ℝ) + b₀))) * ∑' n, ∫ x, v x * |mV j n x|) := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun n _ => by ring
          · ring
  -- the limit
  have hDlim : Tendsto (fun j : ℕ => profOcc P W γ Q a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z ws ω -
      profOcc P W γ Q a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z (fun _ => w) ω) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε' hε'
    set L := cPhi ℓ γ (profLaw d ρ γ) ν (fun u g z => |φ u g z|) * harmLim P W γ δ Q a v ω with hL
    set M := |L| + 1 with hM
    have hM0 : 0 < M := by positivity
    set ε := ε' / (2 * M) with hεdef
    have hε0 : 0 < ε := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hunif ε hε0)
    have hεN : ∀ n, N ≤ n → ∀ x, |ws n x - w x| ≤ ε * v x := fun n hn =>
      hbound (fun x => ws n x - w x) ε (fun x hx => by simp [hwsK n x hx, hwK x hx]) (hN n hn)
    have hJ : ∀ᶠ j : ℕ in atTop,
        profOcc P W γ Q a ρ t₀ ℓ (√(j : ℝ) + b₀) (fun u g z => |φ u g z|) Z (fun _ => v) ω < M :=
      h2.eventually (gt_mem_nhds (by rw [hM]; linarith [le_abs_self L]))
    have hG : Tendsto (fun j : ℕ => ∑ n ∈ Finset.range N, 2 * Cw * (Real.exp (-(γ * (√(j : ℝ) + b₀))) *
        ∫ x, v x * |mV j n x|)) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.range N) fun n _ => (hgen_lim n).const_mul (2 * Cw)
      simpa using this
    have hG' : ∀ᶠ j : ℕ in atTop, ∑ n ∈ Finset.range N, 2 * Cw * (Real.exp (-(γ * (√(j : ℝ) + b₀))) *
        ∫ x, v x * |mV j n x|) < ε' / 2 := hG.eventually (gt_mem_nhds (by positivity))
    obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (hJ.and hG')
    refine ⟨j₁, fun j hj => ?_⟩
    obtain ⟨hJj, hGj⟩ := hj₁ j hj
    rw [Real.dist_eq, sub_zero]
    refine (hD j N ε hε0.le hεN).trans_lt ?_
    have hJ0 : ε * profOcc P W γ Q a ρ t₀ ℓ (√(j : ℝ) + b₀) (fun u g z => |φ u g z|) Z (fun _ => v) ω ≤
        ε * M := mul_le_mul_of_nonneg_left hJj.le hε0.le
    have hεM : ε * M = ε' / 2 := by rw [hεdef]; field_simp
    linarith
  have := h1.add hDlim
  rw [add_zero] at this
  exact this.congr fun j => by ring

/-- **Theorem 12.1, monotone version** (blueprint C.12.1 Step 7; [MC] Theorem 12.1, last sentence): a.s. on `E_a(K)`, if
`T ↦ e^{γT} S_T` (the unnormalized sum) is nonnegative and nondecreasing, then `S_T → c_φ H^a_∞(w)` as `T → ∞`. -/
theorem theorem12_1_mono [NeZero d] (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) (hρ : 0 < ρ)
    {R t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵} [IsProbabilityMeasure ν]
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C P' : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hP' : 1 < P') (hφ1 : ProfChar ν φ γ η κ C 1) (hφP : ProfChar ν φ γ η κ C P') {a : ℝ}
    (ha : 0 < a) {K : Set (Rd d)} (hK : IsCompact K) {w : Rd d → ℝ} (hwm : Measurable w)
    {ws : ℕ → Rd d → ℝ} (hwsm : ∀ n, Measurable (ws n)) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    (hCws : ∀ n x, |ws n x| ≤ Cw) (hwK : ∀ x, x ∉ K → w x = 0) (hwsK : ∀ n x, x ∉ K → ws n x = 0)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |ws n x - w x| ≤ ε) :
    ∀ᵐ ω ∂P, ω ∈ barrier P W Q a K →
      (∀ T, 0 ≤ Real.exp (γ * T) * profOcc P W γ Q a ρ t₀ ℓ T φ Z ws ω) →
      Monotone (fun T => Real.exp (γ * T) * profOcc P W γ Q a ρ t₀ ℓ T φ Z ws ω) →
        Tendsto (fun T => profOcc P W γ Q a ρ t₀ ℓ T φ Z ws ω) atTop
          (𝓝 (cPhi ℓ γ (profLaw d ρ γ) ν φ * harmLim P W γ δ Q a w ω)) := by
  filter_upwards [theorem12_1_weights hW hp hρ ht₀ hℓ hZ hη hκ hC hP' hφ1 hφP ha hK hwm hwsm hCw hCws hwK hwsK
    hunif 0] with ω hω hbar h0 hmono
  exact MinkowskiContent.Occupation.tendsto_of_monotone_of_tendsto_sqrt hp.γ_pos 0 h0 hmono (hω hbar)

/-- **Theorem 12.1, subcritical form** (blueprint C.12.1; [MC] Theorem 12.1), bundled: for marks with (Z1)–(Z3), a
characteristic with (12.1)–(12.2) at `r = 1` and `r = P > 1`, `a > 0`, weights `ws → w` uniformly (bounded by `Cw`,
vanishing off the compact `K`):
(i) for every real `T`, a.s. `Σ_n ∫ e^{dt_n}|ws_n||φ(Y^a_{t_n} − T, g_{t_n,x}, Z_n)| dx < ∞`;
(ii) for every real `b₀`, a.s. on `E_a(K)`, `S_{T_j} → c_φ H^a_∞(w)` along `T_j = √j + b₀`;
(iii) a.s. on `E_a(K)`, if `T ↦ e^{γT}S_T` is nonnegative and nondecreasing, `S_T → c_φ H^a_∞(w)` as `T → ∞`. -/
theorem theorem12_1 [NeZero d] (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) (hρ : 0 < ρ)
    {R t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵} [IsProbabilityMeasure ν]
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C P' : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hP' : 1 < P') (hφ1 : ProfChar ν φ γ η κ C 1) (hφP : ProfChar ν φ γ η κ C P') {a : ℝ}
    (ha : 0 < a) {K : Set (Rd d)} (hK : IsCompact K) {w : Rd d → ℝ} (hwm : Measurable w)
    {ws : ℕ → Rd d → ℝ} (hwsm : ∀ n, Measurable (ws n)) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    (hCws : ∀ n x, |ws n x| ≤ Cw) (hwK : ∀ x, x ∉ K → w x = 0) (hwsK : ∀ n x, x ∉ K → ws n x = 0)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |ws n x - w x| ≤ ε) :
    (∀ T : ℝ, ∀ᵐ ω ∂P, ∑' n : ℕ, absGen P W Q a ρ (t₀ + n * ℓ) T φ (Z n) (ws n) ω < ⊤) ∧
    (∀ b₀ : ℝ, ∀ᵐ ω ∂P, ω ∈ barrier P W Q a K →
      Tendsto (fun j : ℕ => profOcc P W γ Q a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z ws ω) atTop
        (𝓝 (cPhi ℓ γ (profLaw d ρ γ) ν φ * harmLim P W γ δ Q a w ω))) ∧
    (∀ᵐ ω ∂P, ω ∈ barrier P W Q a K →
      (∀ T, 0 ≤ Real.exp (γ * T) * profOcc P W γ Q a ρ t₀ ℓ T φ Z ws ω) →
      Monotone (fun T => Real.exp (γ * T) * profOcc P W γ Q a ρ t₀ ℓ T φ Z ws ω) →
        Tendsto (fun T => profOcc P W γ Q a ρ t₀ ℓ T φ Z ws ω) atTop
          (𝓝 (cPhi ℓ γ (profLaw d ρ γ) ν φ * harmLim P W γ δ Q a w ω))) :=
  ⟨fun T => (theorem12_1_abs hW hp hρ ht₀ hℓ hZ hη hC hφ1 ha hK hwsm hCws hwsK T).2,
    fun b₀ => theorem12_1_weights hW hp hρ ht₀ hℓ hZ hη hκ hC hP' hφ1 hφP ha hK hwm hwsm hCw hCws hwK hwsK
      hunif b₀,
    theorem12_1_mono hW hp hρ ht₀ hℓ hZ hη hκ hC hP' hφ1 hφP ha hK hwm hwsm hCw hCws hwK hwsK hunif⟩

end MinkowskiContent.CoarseOcc
