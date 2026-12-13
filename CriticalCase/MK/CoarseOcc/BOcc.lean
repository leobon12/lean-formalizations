import CriticalCase.MK.CoarseOcc.Theorem
import CriticalCase.MK.CoarseOcc.Window
import CriticalCase.MK.Cube.Interfaces
import CriticalCase.MK.Occupation.TheoremPlug

/-!
# Theorem 12.1 at δ = 0: variable weights, monotone version, and B-OCC at δ = 0 (packet CO0)

Source: MK l. 1790–1803 (Theorem 12.1), l. 1902–1906 (variable weights, monotone version); graph nodes
`MK:thm12.1#variable-weights`, `MK:thm12.1#monotone-all-T`, `MK:thm12.1#absolute-convergence`, `MK:thm12.1`,
`MK:eq12.4` (in `Window124`). Templates: `MinkowskiContent.CoarseOcc.theorem12_1_weights`, `theorem12_1_mono`,
`bOccStatement_holds` (their `IsParam` premise needs δ > 0).

**Early start, then plug-in.** The packet started early (plan rule D-6, ruling CR16), so each theorem was first proved
in an `_of` form whose extra hypotheses are the headlines of CO-M (`isEnvelope_psiW_crit`) and OCC-B
(`exists_theorem11_2_B_crit`), copied from the plan (the `Type*` binders read at `Type`, the universe of `BOccAt`). Both
have since landed; `comHead` and `occbHead` discharge them, and the unconditional theorems below (ending with the
headline `CriticalCase.MK.Crit.bOccAt_crit`, statement byte-identical to the plan) are one-line corollaries.

* `theorem12_1_abs_crit` — (i) at δ = 0: a.s. on `E_a(K)` the absolute series is finite (the killed series has finite
  mean, `#absolute-convergence`; the unkilled one has infinite mean at δ = 0).
* **`theorem12_1_weights_crit_of`** — scale-dependent weights `ws_n → w` uniformly (`#variable-weights`).
* **`theorem12_1_mono_crit_of`** — the monotone version for all real `T → ∞` (`#monotone-all-T`).
* `theorem12_1_crit_of` — the three conclusions bundled (`MK:thm12.1`).
* **`CriticalCase.MK.Crit.bOccAt_crit_of`** — `BOccAt P W γ (profR d) H` for the characterized harmonic limit.
* `comHead`, `occbHead`; `theorem12_1_fixed_crit`, `theorem12_1_weights_crit`, `theorem12_1_mono_crit`,
  `theorem12_1_crit` — the unconditional versions.
* **`CriticalCase.MK.Crit.bOccAt_crit`** — the CO0 headline, unconditional.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (wnsSigma)

namespace CriticalCase.MK.CoarseOcc

open MinkowskiContent
open MinkowskiContent.Filtration (height alive)
open MinkowskiContent.Chaos (barrier)
open MinkowskiContent.Profile (PBall ProfChar prof winProf profLaw cPhi)
open MinkowskiContent.Occupation (IsMarks)
open MinkowskiContent.CoarseOcc (profOcc absGen)

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {𝒵 : Type} [MeasurableSpace 𝒵]
  {ρ : ℝ}

/-- **(i) at δ = 0** (`MK:thm12.1#absolute-convergence`; MK l. 1801, 1855–1856, "the sums are absolutely convergent"): for
weights `ws` bounded by `Cw` and vanishing off the compact `K`, for every real `T`, a.s. on `E_a(K)` the absolute series
`Σ_n ∫ e^{dt_n}|ws_n||φ(Y^a_{t_n} − T, g, Z_n)|` is finite. Route: the killed series has finite mean
(`lintegral_tsum_absGenK_le`: the tuple comparison and the sampled Green bound) and equals the unkilled one on `E_a(K)`. -/
theorem theorem12_1_abs_crit [NeZero d] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    (hρ : 0 < ρ) {R t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hφ1 : ProfChar ν φ γ η κ C 1) {a : ℝ} (ha : 0 < a) {K : Set (Rd d)} (hK : IsCompact K)
    {ws : ℕ → Rd d → ℝ} (hwsm : ∀ n, Measurable (ws n)) {Cw : ℝ} (hCws : ∀ n x, |ws n x| ≤ Cw)
    (hwsK : ∀ n x, x ∉ K → ws n x = 0) (T : ℝ) :
    ∀ᵐ ω ∂P, ω ∈ barrier P W γ a K → ∑' n : ℕ, absGen P W γ a ρ (t₀ + n * ℓ) T φ (Z n) (ws n) ω < ⊤ := by
  have := hW.isProbabilityMeasure
  have hφm := hφ1.measurable
  obtain ⟨A₀, Kp, hA₀, hKp0, hpt⟩ := exists_point_killed_le (d := d) hγ hγd hρ.le hφ1 hη hκ hC
  have hCw0 : 0 ≤ Cw := (abs_nonneg _).trans (hCws 0 0)
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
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
  have h := lintegral_tsum_absGenK_le ha ht₀ hℓ hZ hφm hη hKp0 hA₀
    (fun t T x _ _ ht hZx hlaw => (hpt P W hW t 0 a T x le_rfl ht ha.le hZx hlaw).1) hwsm hB T
  have hfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top hBtop ENNReal.ofReal_ne_top) h
  filter_upwards [ae_lt_top' (Measurable.tsum fun n =>
    measurable_absGenK hφm γ a (htn n) T (hZ.meas n) (hwsm n)).aemeasurable hfin] with ω hω hbar
  have e : ∀ n : ℕ, absGen P W γ a ρ (t₀ + n * ℓ) T φ (Z n) (ws n) ω =
      absGenK P W γ a ρ (t₀ + n * ℓ) T φ (Z n) (ws n) ω := fun n =>
    (absGenK_eq_of_mem_barrier (hwsK n) hbar).symm
  rw [tsum_congr e]
  exact hω

/-- **Theorem 12.1 at δ = 0 with scale-dependent weights** (`MK:thm12.1#variable-weights`; MK l. 1801–1802,
l. 1902–1905), conditional on CO-M's and OCC-B's headlines: for weights `ws` bounded by `Cw`, vanishing off the compact
`K` and converging uniformly to `w`, a.s. on `E_a(K)`, `S_{T_j}(ws) → c_φ H^a_∞(w)` along `T_j = √j + b₀`. The
per-generation vanishing and the finiteness of the absolute series go through the killed generations. -/
theorem theorem12_1_weights_crit_of [NeZero d] (hCOM : COMHead d) (hOCCB : OCCBHead d) (hW : IsWhiteNoise P W)
    {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hρ : 0 < ρ)
    {R t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵} [IsProbabilityMeasure ν]
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C P' : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hP' : 1 < P') (hφ1 : ProfChar ν φ γ η κ C 1) (hφP : ProfChar ν φ γ η κ C P') {a : ℝ}
    (ha : 0 < a) {K : Set (Rd d)} (hK : IsCompact K) {w : Rd d → ℝ} (hwm : Measurable w)
    {ws : ℕ → Rd d → ℝ} (hwsm : ∀ n, Measurable (ws n)) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    (hCws : ∀ n x, |ws n x| ≤ Cw) (hwK : ∀ x, x ∉ K → w x = 0) (hwsK : ∀ n x, x ∉ K → ws n x = 0)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |ws n x - w x| ≤ ε) (b₀ : ℝ) {Hinf : (Rd d → ℝ) → Ω → ℝ}
    (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf) :
    ∀ᵐ ω ∂P, ω ∈ barrier P W γ a K →
      Tendsto (fun j : ℕ => profOcc P W γ γ a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z ws ω) atTop
        (𝓝 (cPhi ℓ γ (profLaw d ρ γ) ν φ * Hinf w ω)) := by
  have := hW.isProbabilityMeasure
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
  have E1 := theorem12_1_fixed_crit_of hCOM hOCCB hW hγ hγd hρ ht₀ hℓ hZ hη hκ hC hP' hφ1 hφP ha hK hwm hCw hwK b₀ hH
  have E2 := theorem12_1_fixed_crit_of hCOM hOCCB hW hγ hγd hρ ht₀ hℓ hZ hη hκ hC hP' (MinkowskiContent.CoarseOcc.ProfChar.abs hφ1 zero_le_one)
    (MinkowskiContent.CoarseOcc.ProfChar.abs hφP (by linarith)) ha hK hvm hv1 hvK b₀ hH
  obtain ⟨A₀, Kp, hA₀, hKp0, hpt⟩ := exists_point_killed_le (d := d) hγ hγd hρ.le hφ1 hη hκ hC
  have hptA : ∀ (t T : ℝ) (x : Rd d) {S : Set (Rd d)} {Zx : Ω → 𝒵}, 0 ≤ t →
      Measurable[wnsSigma P W S (Real.exp (-t))] Zx → P.map Zx = ν →
      ∫⁻ ω, (alive P W γ a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W γ a t x ω - T) (prof P W ρ t x ω) (Zx ω)|)) ω ∂P ≤
        ENNReal.ofReal (Kp * Real.exp (γ * (T - a))) *
          ∫⁻ w in Killed.survSet (a + A₀) 0 t.toNNReal,
            ENNReal.ofReal (Real.exp (-(η * |a + w t.toNNReal - T|))) ∂BouRabeeGwynne.realWienerLaw :=
    fun t T x _ _ ht hZx hlaw => (hpt P W hW t 0 a T x le_rfl ht ha.le hZx hlaw).1
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  -- one killed generation vanishes along `T_j` (summable in `j`)
  have E3 : ∀ᵐ ω ∂P, ∀ n : ℕ, Tendsto (fun j : ℕ => ENNReal.ofReal (Real.exp (-(γ * (√(j : ℝ) + b₀)))) *
      absGenK P W γ a ρ (t₀ + n * ℓ) (√(j : ℝ) + b₀) φ (Z n) v ω) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun n => CoarseOcc.ae_tendsto_zero_of_tsum_lintegral_ne_top' (fun j =>
      (measurable_const.mul (measurable_absGenK hφm γ a (htn n) _ (hZ.meas n) hvm)).aemeasurable) ?_
    set cn : ℝ := η * a + η ^ 2 * (t₀ + n * ℓ) / 2
    refine ne_top_of_le_ne_top (CoarseOcc.tsum_mul_ofReal_ne_top hBv
      (C := Kp * Real.exp (-(γ * a)) * Real.exp (cn - η * b₀))
      (by positivity) (fun j => (Real.exp_pos _).le) (MinkowskiContent.Occupation.summable_exp_neg_mul_sqrt hη))
      (ENNReal.tsum_le_tsum fun j => (lintegral_genK_le ht₀ hℓ hZ hφm hη.le hKp0 hptA hvm _ n).trans
        (le_of_eq ?_))
    congr 2
    rw [mul_assoc (Kp * Real.exp (-(γ * a))), ← Real.exp_add]
    congr 2
    ring
  -- the killed absolute series is a.s. finite for every `j`
  have E4 : ∀ᵐ ω ∂P, ∀ j : ℕ, ∑' n : ℕ, absGenK P W γ a ρ (t₀ + n * ℓ) (√(j : ℝ) + b₀) φ (Z n) v ω ≠ ⊤ := by
    refine ae_all_iff.2 fun j => ?_
    have h := lintegral_tsum_absGenK_le ha ht₀ hℓ hZ hφm hη hKp0 hA₀ hptA (ws := fun _ => v) (fun _ => hvm)
      (B := ∫⁻ x, ENNReal.ofReal |v x|) (fun _ => le_rfl) (√(j : ℝ) + b₀)
    have hm : AEMeasurable (fun ω => ∑' n : ℕ, absGenK P W γ a ρ (t₀ + n * ℓ) (√(j : ℝ) + b₀) φ (Z n) v ω) P :=
      (Measurable.tsum fun n => measurable_absGenK hφm γ a (htn n) _ (hZ.meas n) hvm).aemeasurable
    filter_upwards [ae_lt_top' hm (ne_top_of_le_ne_top (ENNReal.mul_ne_top hBv ENNReal.ofReal_ne_top) h)]
      with ω hω
    exact hω.ne
  filter_upwards [E1, E2, E3, E4] with ω h1 h2 h3 h4 hω
  have h1 := h1 hω
  have h2 := h2 hω
  -- on `E_a(K)` the killed generations are the unkilled ones (`#killing-on-barrier`)
  have h3 : ∀ n : ℕ, Tendsto (fun j : ℕ => ENNReal.ofReal (Real.exp (-(γ * (√(j : ℝ) + b₀)))) *
      absGen P W γ a ρ (t₀ + n * ℓ) (√(j : ℝ) + b₀) φ (Z n) v ω) atTop (𝓝 0) := fun n =>
    (h3 n).congr fun j => by rw [absGenK_eq_of_mem_barrier hvK hω]
  have h4 : ∀ j : ℕ, ∑' n : ℕ, absGen P W γ a ρ (t₀ + n * ℓ) (√(j : ℝ) + b₀) φ (Z n) v ω ≠ ⊤ := fun j => by
    have e : ∀ n : ℕ, absGen P W γ a ρ (t₀ + n * ℓ) (√(j : ℝ) + b₀) φ (Z n) v ω =
        absGenK P W γ a ρ (t₀ + n * ℓ) (√(j : ℝ) + b₀) φ (Z n) v ω := fun n =>
      (absGenK_eq_of_mem_barrier hvK hω).symm
    rw [tsum_congr e]
    exact h4 j
  -- the generation values
  set mV : ℕ → ℕ → Rd d → ℝ := fun j n x => Real.exp (d * (t₀ + n * ℓ)) *
    φ (height P W γ a (t₀ + n * ℓ) x ω - (√(j : ℝ) + b₀)) (prof P W ρ (t₀ + n * ℓ) x ω) (Z n x ω) with hmV
  have hmVm : ∀ j n : ℕ, Measurable (mV j n) := fun j n => measurable_const.mul
    ((CoarseOcc.measurable_pval_uncurry hφm γ a (t₀ + n * ℓ) _ (hZ.meas n)).comp measurable_prodMk_right)
  have hgen_eq : ∀ j n : ℕ, absGen P W γ a ρ (t₀ + n * ℓ) (√(j : ℝ) + b₀) φ (Z n) v ω =
      ∫⁻ x, ENNReal.ofReal (v x * |mV j n x|) := fun j n => lintegral_congr fun x => by
    simp only [hmV]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hv0 x)]
    ring_nf
  have hgen_fin : ∀ j n : ℕ, ∫⁻ x, ENNReal.ofReal (v x * |mV j n x|) ≠ ⊤ := fun j n => by
    rw [← hgen_eq]
    exact ne_top_of_le_ne_top (h4 j) (ENNReal.le_tsum (f := fun n : ℕ =>
      absGen P W γ a ρ (t₀ + n * ℓ) (√(j : ℝ) + b₀) φ (Z n) v ω) n)
  have hintv : ∀ j n : ℕ, Integrable fun x => v x * |mV j n x| := fun j n =>
    ⟨(hvm.mul (hmVm j n).abs).aestronglyMeasurable, by
      rw [HasFiniteIntegral]
      refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) (hgen_fin j n).lt_top
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hv0 x) (abs_nonneg _))]⟩
  have hint_toReal : ∀ j n : ℕ, ∫ x, v x * |mV j n x| =
      (absGen P W γ a ρ (t₀ + n * ℓ) (√(j : ℝ) + b₀) φ (Z n) v ω).toReal := fun j n => by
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
  have hS_ws : ∀ j : ℕ, profOcc P W γ γ a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z ws ω =
      Real.exp (-(γ * (√(j : ℝ) + b₀))) * ∑' n, ∫ x, ws n x * mV j n x := fun j => by
    simp only [profOcc]
    congr 1
    refine tsum_congr fun n => ?_
    rw [← integral_const_mul]
    congr 1; funext x; simp only [hmV]; ring
  have hS_w : ∀ j : ℕ, profOcc P W γ γ a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z (fun _ => w) ω =
      Real.exp (-(γ * (√(j : ℝ) + b₀))) * ∑' n, ∫ x, w x * mV j n x := fun j => by
    simp only [profOcc]
    congr 1
    refine tsum_congr fun n => ?_
    rw [← integral_const_mul]
    congr 1; funext x; simp only [hmV]; ring
  have hS_abs : ∀ j : ℕ, profOcc P W γ γ a ρ t₀ ℓ (√(j : ℝ) + b₀) (fun u g z => |φ u g z|) Z (fun _ => v) ω =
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
      |profOcc P W γ γ a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z ws ω -
          profOcc P W γ γ a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z (fun _ => w) ω| ≤
        (∑ n ∈ Finset.range N, 2 * Cw * (Real.exp (-(γ * (√(j : ℝ) + b₀))) * ∫ x, v x * |mV j n x|)) +
          ε * profOcc P W γ γ a ρ t₀ ℓ (√(j : ℝ) + b₀) (fun u g z => |φ u g z|) Z (fun _ => v) ω := by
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
  have hDlim : Tendsto (fun j : ℕ => profOcc P W γ γ a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z ws ω -
      profOcc P W γ γ a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z (fun _ => w) ω) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε' hε'
    set L := cPhi ℓ γ (profLaw d ρ γ) ν (fun u g z => |φ u g z|) * Hinf v ω with hL
    set M := |L| + 1 with hM
    have hM0 : 0 < M := by positivity
    set ε := ε' / (2 * M) with hεdef
    have hε0 : 0 < ε := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hunif ε hε0)
    have hεN : ∀ n, N ≤ n → ∀ x, |ws n x - w x| ≤ ε * v x := fun n hn =>
      hbound (fun x => ws n x - w x) ε (fun x hx => by simp [hwsK n x hx, hwK x hx]) (hN n hn)
    have hJ : ∀ᶠ j : ℕ in atTop,
        profOcc P W γ γ a ρ t₀ ℓ (√(j : ℝ) + b₀) (fun u g z => |φ u g z|) Z (fun _ => v) ω < M :=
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
    have hJ0 : ε * profOcc P W γ γ a ρ t₀ ℓ (√(j : ℝ) + b₀) (fun u g z => |φ u g z|) Z (fun _ => v) ω ≤
        ε * M := mul_le_mul_of_nonneg_left hJj.le hε0.le
    have hεM : ε * M = ε' / 2 := by rw [hεdef]; field_simp
    linarith
  have := h1.add hDlim
  rw [add_zero] at this
  exact this.congr fun j => by ring

/-- **Theorem 12.1 at δ = 0, monotone version** (`MK:thm12.1#monotone-all-T`; MK l. 1802–1803, 1905–1906): a.s. on `E_a(K)`, if
`T ↦ e^{γT} S_T` is nonnegative and nondecreasing, then `S_T → c_φ H^a_∞(w)` as `T → ∞` through all reals (the
deterministic interpolation `MinkowskiContent.Occupation.tendsto_of_monotone_of_tendsto_sqrt`, δ-free). -/
theorem theorem12_1_mono_crit_of [NeZero d] (hCOM : COMHead d) (hOCCB : OCCBHead d) (hW : IsWhiteNoise P W)
    {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hρ : 0 < ρ)
    {R t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵} [IsProbabilityMeasure ν]
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C P' : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hP' : 1 < P') (hφ1 : ProfChar ν φ γ η κ C 1) (hφP : ProfChar ν φ γ η κ C P') {a : ℝ}
    (ha : 0 < a) {K : Set (Rd d)} (hK : IsCompact K) {w : Rd d → ℝ} (hwm : Measurable w)
    {ws : ℕ → Rd d → ℝ} (hwsm : ∀ n, Measurable (ws n)) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    (hCws : ∀ n x, |ws n x| ≤ Cw) (hwK : ∀ x, x ∉ K → w x = 0) (hwsK : ∀ n x, x ∉ K → ws n x = 0)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |ws n x - w x| ≤ ε) {Hinf : (Rd d → ℝ) → Ω → ℝ}
    (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf) :
    ∀ᵐ ω ∂P, ω ∈ barrier P W γ a K →
      (∀ T, 0 ≤ Real.exp (γ * T) * profOcc P W γ γ a ρ t₀ ℓ T φ Z ws ω) →
      Monotone (fun T => Real.exp (γ * T) * profOcc P W γ γ a ρ t₀ ℓ T φ Z ws ω) →
        Tendsto (fun T => profOcc P W γ γ a ρ t₀ ℓ T φ Z ws ω) atTop
          (𝓝 (cPhi ℓ γ (profLaw d ρ γ) ν φ * Hinf w ω)) := by
  filter_upwards [theorem12_1_weights_crit_of hCOM hOCCB hW hγ hγd hρ ht₀ hℓ hZ hη hκ hC hP' hφ1 hφP ha hK hwm
    hwsm hCw hCws hwK hwsK hunif 0 hH] with ω hω hbar h0 hmono
  exact MinkowskiContent.Occupation.tendsto_of_monotone_of_tendsto_sqrt hγ 0 h0 hmono (hω hbar)

/-- **Theorem 12.1 at δ = 0** (`MK:thm12.1`; MK l. 1790–1803), bundled, conditional on CO-M's and OCC-B's headlines:
(i) for every real `T`, a.s. on `E_a(K)` the absolute series is finite; (ii) for every real `b₀`, a.s. on `E_a(K)`,
`S_{T_j}(ws) → c_φ H^a_∞(w)` along `T_j = √j + b₀`; (iii) a.s. on `E_a(K)`, the monotone version over all real `T`. -/
theorem theorem12_1_crit_of [NeZero d] (hCOM : COMHead d) (hOCCB : OCCBHead d) (hW : IsWhiteNoise P W)
    {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hρ : 0 < ρ)
    {R t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵} [IsProbabilityMeasure ν]
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C P' : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hP' : 1 < P') (hφ1 : ProfChar ν φ γ η κ C 1) (hφP : ProfChar ν φ γ η κ C P') {a : ℝ}
    (ha : 0 < a) {K : Set (Rd d)} (hK : IsCompact K) {w : Rd d → ℝ} (hwm : Measurable w)
    {ws : ℕ → Rd d → ℝ} (hwsm : ∀ n, Measurable (ws n)) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    (hCws : ∀ n x, |ws n x| ≤ Cw) (hwK : ∀ x, x ∉ K → w x = 0) (hwsK : ∀ n x, x ∉ K → ws n x = 0)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |ws n x - w x| ≤ ε) {Hinf : (Rd d → ℝ) → Ω → ℝ}
    (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf) :
    (∀ T : ℝ, ∀ᵐ ω ∂P, ω ∈ barrier P W γ a K →
      ∑' n : ℕ, absGen P W γ a ρ (t₀ + n * ℓ) T φ (Z n) (ws n) ω < ⊤) ∧
    (∀ b₀ : ℝ, ∀ᵐ ω ∂P, ω ∈ barrier P W γ a K →
      Tendsto (fun j : ℕ => profOcc P W γ γ a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z ws ω) atTop
        (𝓝 (cPhi ℓ γ (profLaw d ρ γ) ν φ * Hinf w ω))) ∧
    (∀ᵐ ω ∂P, ω ∈ barrier P W γ a K →
      (∀ T, 0 ≤ Real.exp (γ * T) * profOcc P W γ γ a ρ t₀ ℓ T φ Z ws ω) →
      Monotone (fun T => Real.exp (γ * T) * profOcc P W γ γ a ρ t₀ ℓ T φ Z ws ω) →
        Tendsto (fun T => profOcc P W γ γ a ρ t₀ ℓ T φ Z ws ω) atTop
          (𝓝 (cPhi ℓ γ (profLaw d ρ γ) ν φ * Hinf w ω))) :=
  ⟨fun T => theorem12_1_abs_crit hW hγ hγd hρ ht₀ hℓ hZ hη hκ hC hφ1 ha hK hwsm hCws hwsK T,
    fun b₀ => theorem12_1_weights_crit_of hCOM hOCCB hW hγ hγd hρ ht₀ hℓ hZ hη hκ hC hP' hφ1 hφP ha hK hwm hwsm hCw
      hCws hwK hwsK hunif b₀ hH,
    theorem12_1_mono_crit_of hCOM hOCCB hW hγ hγd hρ ht₀ hℓ hZ hη hκ hC hP' hφ1 hφP ha hK hwm hwsm hCw hCws hwK
      hwsK hunif hH⟩

/-! ## Unconditional versions (CO-M and OCC-B have landed) -/

/-- CO-M's landed headline `CriticalCase.MK.Crit.isEnvelope_psiW_crit`, read at `𝒵 : Type`. -/
theorem comHead (d : ℕ) [NeZero d] : COMHead d := by
  unfold COMHead
  exact @CriticalCase.MK.Crit.isEnvelope_psiW_crit d _

/-- OCC-B's landed headline `CriticalCase.MK.Occupation.exists_theorem11_2_B_crit`, read at `Ω : Type`. -/
theorem occbHead (d : ℕ) : OCCBHead d := by
  unfold OCCBHead
  exact @CriticalCase.MK.Occupation.exists_theorem11_2_B_crit d

/-- **`MK:thm12.1#fixed-weight-limit`** (Theorem 12.1 at δ = 0, fixed weight; it contains the steps
`#apply-thm11.2-psiL` and `#window-borel-cantelli`), unconditional: `theorem12_1_fixed_crit_of` with `comHead` and
`occbHead`. -/
theorem theorem12_1_fixed_crit [NeZero d] (hW : IsWhiteNoise P W)
    {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hρ : 0 < ρ)
    {R t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵} [IsProbabilityMeasure ν]
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C P' : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hP' : 1 < P') (hφ1 : ProfChar ν φ γ η κ C 1) (hφP : ProfChar ν φ γ η κ C P') {a : ℝ}
    (ha : 0 < a) {K : Set (Rd d)} (hK : IsCompact K) {w : Rd d → ℝ} (hwm : Measurable w) {Cw : ℝ}
    (hCw : ∀ x, |w x| ≤ Cw) (hwK : ∀ x, x ∉ K → w x = 0) (b₀ : ℝ) {Hinf : (Rd d → ℝ) → Ω → ℝ}
    (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf) :
    ∀ᵐ ω ∂P, ω ∈ barrier P W γ a K →
      Tendsto (fun j : ℕ => profOcc P W γ γ a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z (fun _ => w) ω) atTop
        (𝓝 (cPhi ℓ γ (profLaw d ρ γ) ν φ * Hinf w ω)) :=
  theorem12_1_fixed_crit_of (comHead d) (occbHead d) hW hγ hγd hρ ht₀ hℓ hZ hη hκ hC hP' hφ1 hφP ha hK hwm hCw hwK b₀ hH

/-- **`MK:thm12.1#variable-weights`** (Theorem 12.1 at δ = 0, weights `ws_n → w` uniformly), unconditional:
`theorem12_1_weights_crit_of` with `comHead` and `occbHead`. -/
theorem theorem12_1_weights_crit [NeZero d] (hW : IsWhiteNoise P W)
    {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hρ : 0 < ρ)
    {R t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵} [IsProbabilityMeasure ν]
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C P' : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hP' : 1 < P') (hφ1 : ProfChar ν φ γ η κ C 1) (hφP : ProfChar ν φ γ η κ C P') {a : ℝ}
    (ha : 0 < a) {K : Set (Rd d)} (hK : IsCompact K) {w : Rd d → ℝ} (hwm : Measurable w)
    {ws : ℕ → Rd d → ℝ} (hwsm : ∀ n, Measurable (ws n)) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    (hCws : ∀ n x, |ws n x| ≤ Cw) (hwK : ∀ x, x ∉ K → w x = 0) (hwsK : ∀ n x, x ∉ K → ws n x = 0)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |ws n x - w x| ≤ ε) (b₀ : ℝ) {Hinf : (Rd d → ℝ) → Ω → ℝ}
    (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf) :
    ∀ᵐ ω ∂P, ω ∈ barrier P W γ a K →
      Tendsto (fun j : ℕ => profOcc P W γ γ a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z ws ω) atTop
        (𝓝 (cPhi ℓ γ (profLaw d ρ γ) ν φ * Hinf w ω)) :=
  theorem12_1_weights_crit_of (comHead d) (occbHead d) hW hγ hγd hρ ht₀ hℓ hZ hη hκ hC hP' hφ1 hφP ha hK hwm hwsm
    hCw hCws hwK hwsK hunif b₀ hH

/-- **`MK:thm12.1#monotone-all-T`** (Theorem 12.1 at δ = 0, all real `T → ∞` for nondecreasing sums), unconditional:
`theorem12_1_mono_crit_of` with `comHead` and `occbHead`. -/
theorem theorem12_1_mono_crit [NeZero d] (hW : IsWhiteNoise P W)
    {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hρ : 0 < ρ)
    {R t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵} [IsProbabilityMeasure ν]
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C P' : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hP' : 1 < P') (hφ1 : ProfChar ν φ γ η κ C 1) (hφP : ProfChar ν φ γ η κ C P') {a : ℝ}
    (ha : 0 < a) {K : Set (Rd d)} (hK : IsCompact K) {w : Rd d → ℝ} (hwm : Measurable w)
    {ws : ℕ → Rd d → ℝ} (hwsm : ∀ n, Measurable (ws n)) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    (hCws : ∀ n x, |ws n x| ≤ Cw) (hwK : ∀ x, x ∉ K → w x = 0) (hwsK : ∀ n x, x ∉ K → ws n x = 0)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |ws n x - w x| ≤ ε) {Hinf : (Rd d → ℝ) → Ω → ℝ}
    (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf) :
    ∀ᵐ ω ∂P, ω ∈ barrier P W γ a K →
      (∀ T, 0 ≤ Real.exp (γ * T) * profOcc P W γ γ a ρ t₀ ℓ T φ Z ws ω) →
      Monotone (fun T => Real.exp (γ * T) * profOcc P W γ γ a ρ t₀ ℓ T φ Z ws ω) →
        Tendsto (fun T => profOcc P W γ γ a ρ t₀ ℓ T φ Z ws ω) atTop
          (𝓝 (cPhi ℓ γ (profLaw d ρ γ) ν φ * Hinf w ω)) :=
  theorem12_1_mono_crit_of (comHead d) (occbHead d) hW hγ hγd hρ ht₀ hℓ hZ hη hκ hC hP' hφ1 hφP ha hK hwm hwsm hCw
    hCws hwK hwsK hunif hH

/-- **`MK:thm12.1`** (Theorem 12.1 at δ = 0, bundled: absolute convergence, limit along `√j + b₀`, all-`T` limit),
unconditional: `theorem12_1_crit_of` with `comHead` and `occbHead`. -/
theorem theorem12_1_crit [NeZero d] (hW : IsWhiteNoise P W)
    {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hρ : 0 < ρ)
    {R t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵} [IsProbabilityMeasure ν]
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C P' : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hP' : 1 < P') (hφ1 : ProfChar ν φ γ η κ C 1) (hφP : ProfChar ν φ γ η κ C P') {a : ℝ}
    (ha : 0 < a) {K : Set (Rd d)} (hK : IsCompact K) {w : Rd d → ℝ} (hwm : Measurable w)
    {ws : ℕ → Rd d → ℝ} (hwsm : ∀ n, Measurable (ws n)) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    (hCws : ∀ n x, |ws n x| ≤ Cw) (hwK : ∀ x, x ∉ K → w x = 0) (hwsK : ∀ n x, x ∉ K → ws n x = 0)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |ws n x - w x| ≤ ε) {Hinf : (Rd d → ℝ) → Ω → ℝ}
    (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf) :
    (∀ T : ℝ, ∀ᵐ ω ∂P, ω ∈ barrier P W γ a K →
      ∑' n : ℕ, absGen P W γ a ρ (t₀ + n * ℓ) T φ (Z n) (ws n) ω < ⊤) ∧
    (∀ b₀ : ℝ, ∀ᵐ ω ∂P, ω ∈ barrier P W γ a K →
      Tendsto (fun j : ℕ => profOcc P W γ γ a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z ws ω) atTop
        (𝓝 (cPhi ℓ γ (profLaw d ρ γ) ν φ * Hinf w ω))) ∧
    (∀ᵐ ω ∂P, ω ∈ barrier P W γ a K →
      (∀ T, 0 ≤ Real.exp (γ * T) * profOcc P W γ γ a ρ t₀ ℓ T φ Z ws ω) →
      Monotone (fun T => Real.exp (γ * T) * profOcc P W γ γ a ρ t₀ ℓ T φ Z ws ω) →
        Tendsto (fun T => profOcc P W γ γ a ρ t₀ ℓ T φ Z ws ω) atTop
          (𝓝 (cPhi ℓ γ (profLaw d ρ γ) ν φ * Hinf w ω))) :=
  theorem12_1_crit_of (comHead d) (occbHead d) hW hγ hγd hρ ht₀ hℓ hZ hη hκ hC hP' hφ1 hφP ha hK hwm hwsm hCw hCws
    hwK hwsK hunif hH

end CriticalCase.MK.CoarseOcc

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric
open MinkowskiContent.Profile (PBall ProfChar prof profLaw cPhi refPairLaw)
open MinkowskiContent.Cube (IsLocalMarks profR)
open MinkowskiContent.Chaos (barrier)
open MinkowskiContent.Filtration (height alive occ)
open MinkowskiContent.Occupation (IsMarks IsEnvelope occJ charConst)

variable {d : ℕ}

set_option linter.unusedVariables false in
/-- **CO0 headline, conditional form** (Theorem 12.1 at δ = 0 in MK-A's B-OCC form, for the characterized harmonic
limit; plan rule D-6, ruling CR16): `bOccAt_crit` with the extra hypotheses `hCOM` (CO-M's headline
`isEnvelope_psiW_crit`, `𝒵 : Type`) and `hOCCB` (OCC-B's headline `exists_theorem11_2_B_crit`, `Ω : Type`). The
remaining binders and the conclusion are those of the plan's headline. -/
theorem bOccAt_crit_of [NeZero d]
    (hCOM : ∀ {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {ρ : ℝ} (hρ : 0 < ρ)
      {𝒵 : Type} [MeasurableSpace 𝒵] {ν : Measure 𝒵} [SFinite ν] {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ}
      {η κ C P' : ℝ} (hφ1 : ProfChar ν φ γ η κ C 1) (hφP : ProfChar ν φ γ η κ C P') (hC : 0 ≤ C) {p : ℝ}
      (hp1 : 1 ≤ p) (hpP : p ≤ P') {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (hη₀η : η₀ ≤ η),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 0 ≤ L →
        Occupation.IsEnvelope ((refPairLaw d ρ L).prod ν) (CoarseOcc.psiW d γ L φ) γ η₀ p
          (K * Real.exp (2 * η₀ ^ 2 * L)) (K * Real.exp ((d * (p - 1) + 2 * η₀ ^ 2) * L)))
    (hOCCB : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
      (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {a : ℝ}
      (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (R : ℝ) {η p : ℝ} (hp1 : 1 < p) (hp2 : p < 3 / 2)
      (hη : 0 < η) {w : Rd d → ℝ} (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
      {Hinf : (Rd d → ℝ) → Ω → ℝ} (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf),
      ∃ C c₀ : ℝ, 0 ≤ C ∧ 0 < c₀ ∧ ∀ {𝒵 : Type} [MeasurableSpace 𝒵] (Z : ℕ → Rd d → Ω → 𝒵) (ν : Measure 𝒵)
        (φ : ℝ → 𝒵 → ℝ) (A₁ Ap : ℝ), IsMarks P W R t₀ ℓ Z ν → IsEnvelope ν φ γ η p A₁ Ap → 0 ≤ A₁ → 0 ≤ Ap →
        ∀ T : ℝ, 1 ≤ T →
          ∫⁻ ω, ‖occJ P W γ γ a t₀ ℓ T φ Z w ω - charConst γ ℓ ν φ * Hinf w ω‖ₑ ^ p ∂P ≤
            ENNReal.ofReal (C * (A₁ ^ p * Real.exp (-(c₀ * p * T)) +
              Ap * (1 + T) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * T)))))
    (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {H : ℝ → (Rd d → ℝ) → Ω → ℝ} (hH : ∀ a : ℝ, 0 < a → CriticalCase.Chaos.IsHarmLimCrit P W γ a (H a)) :
    BOccAt P W γ (profR d) H := by
  intro 𝒵 _ ν _ Z R t₀ ℓ _ ht₀ hℓ hZ φ η κ C p hη hκ hC hp1 hφ1 hφp a b₀ ha K hK w ws M hwm hwsm hwM hwsM hwK
    hwsK hunif
  have hZ' : IsMarks P W R t₀ ℓ Z ν := ⟨hZ.meas, hZ.loc, hZ.law⟩
  have hρ : 0 < profR d := MinkowskiContent.Cube.profR_pos
  have hCOM' : CriticalCase.MK.CoarseOcc.COMHead d := hCOM
  have hOCCB' : CriticalCase.MK.CoarseOcc.OCCBHead d := hOCCB
  have hA : ∀ᵐ ω ∂P, ω ∈ barrier P W γ a K → ∀ j : ℕ,
      ∑' n : ℕ, MinkowskiContent.CoarseOcc.absGen P W γ a (profR d) (t₀ + n * ℓ) (√(j : ℝ) + b₀) φ (Z n) (ws n) ω
        < ⊤ := by
    have h := ae_all_iff.2 fun j : ℕ => CriticalCase.MK.CoarseOcc.theorem12_1_abs_crit hW hγ hγd hρ ht₀ hℓ hZ'
      hη hκ hC hφ1 ha hK hwsm hwsM (fun n x hx => hwsK n x hx) (√(j : ℝ) + b₀)
    filter_upwards [h] with ω hω hbar j
    exact hω j hbar
  filter_upwards [hA, CriticalCase.MK.CoarseOcc.theorem12_1_weights_crit_of hCOM' hOCCB' hW hγ hγd hρ ht₀ hℓ hZ' hη
    hκ hC hp1 hφ1 hφp ha hK hwm hwsm hwM hwsM (fun x hx => hwK x hx) (fun n x hx => hwsK n x hx) hunif b₀
    (hH a ha)] with ω h1 h2 hω
  exact ⟨h1 hω, h2 hω⟩

/-- **CO0 headline** (Theorem 12.1 at δ = 0 in MK-A's B-OCC form, for the characterized harmonic limit). -/
theorem bOccAt_crit [NeZero d] (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {H : ℝ → (Rd d → ℝ) → Ω → ℝ} (hH : ∀ a : ℝ, 0 < a → CriticalCase.Chaos.IsHarmLimCrit P W γ a (H a)) :
    BOccAt P W γ (profR d) H := by
  exact bOccAt_crit_of isEnvelope_psiW_crit CriticalCase.MK.Occupation.exists_theorem11_2_B_crit hd hγ hγd hW hH

end CriticalCase.MK.Crit
