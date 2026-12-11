import MinkowskiContent.Chaos.Martingale

/-!
# The limit `H^a_∞(w)` of the killed harmonic martingale (blueprint C.10.1 (iii), (iv))

Source: [MC] §10, Lemma 10.1; blueprint `blueprint/C.md` **C.10.1** (iii), (iv). `H^a_∞(w)` is a random variable per
test function (no Radon measure), as the blueprint prescribes.

* `harmLim P W γ δ Q a w` — **`H^a_∞(w)`**: the limit of `H^a_n(w)` along the integers where it exists, `0` elsewhere;
  measurable (`measurable_harmLim`), `≥ 0` for `w ≥ 0` (`harmLim_nonneg`), homogeneous (`harmLim_smul`), a.s. additive
  (`ae_harmLim_add`), and it only depends on the class of `w` (`harmLim_congr_ae`).
* **C.10.1 (iii)–(iv)** `ae_tendsto_harmLim`: along **every** monotone sequence of times `s_n ≥ 0` with `s_n → ∞`
  (in particular every grid `t₀ + nℓ`, `ae_tendsto_harmLim_grid`), `H^a_{s_n}(w) → H^a_∞(w)` a.s.; so the a.s. limits
  along any two grids coincide.
* `L²` facts: `memLp_harmLim`, `integral_sq_harmLim_le` (`E H^a_∞(w)² ≤ (h_δ(a) ∫ w)² + harmL2Const · C_w ‖w‖₁`),
  `integral_sq_sub_harmLim_le` (`E(H^a_∞(w) − H^a_t(w))² ≤ V − E H^a_t(w)²`, `V = sup_n E H^a_n(w)²`),
  `tendsto_integral_sq_sub_harmLim` (`L²` convergence as `t → ∞` through the reals), and the mean
  `integral_harmLim` (`E H^a_∞(w) = h_δ(a) ∫ w`).

Proof of the identification (shorter than the blueprint's sorted union of two grids): `E(H_t − H_s)² = E H_t² − E H_s²`
(`0 ≤ s ≤ t`) and `t ↦ E H_t²` is nondecreasing and bounded (C.10.1 (ii)), with supremum `V`; by Fatou, any a.s. limit
`L` of `H_{s_n}` along `s_n → ∞` satisfies `E(L − H_r)² ≤ V − E H_r²` for every `r ≥ 0`; two such limits are therefore
at `L²` distance `≤ 2√(V − E H_r²) → 0`, hence equal a.s. Existence of the a.s. limits: Mathlib's martingale convergence
theorem (`L¹`-bounded by C.10.1 (i)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Field (filt)
open MinkowskiContent.Killed (harmonicH)
open MinkowskiContent.Filtration

namespace MinkowskiContent.Chaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## The definition -/

open Classical in
/-- **`H^a_∞(w)`** (blueprint C.10.1 (iii)): the limit of `H^a_n(w)` along the integers `n → ∞` where it exists, `0`
elsewhere. By `ae_tendsto_harmLim` it is also the a.s. limit along every grid. -/
def harmLim (P : Measure Ω) (W : WN d → Ω → ℝ) (γ δ Q a : ℝ) (w : Rd d → ℝ) (ω : Ω) : ℝ :=
  if h : ∃ c, Tendsto (fun n : ℕ => occ P W Q a n (harmonicH γ δ) w ω) atTop (𝓝 c) then h.choose else 0

theorem harmLim_eq_of_tendsto {γ δ Q a : ℝ} {w : Rd d → ℝ} {ω : Ω} {c : ℝ}
    (h : Tendsto (fun n : ℕ => occ P W Q a n (harmonicH γ δ) w ω) atTop (𝓝 c)) :
    harmLim P W γ δ Q a w ω = c := by
  have hex : ∃ c, Tendsto (fun n : ℕ => occ P W Q a n (harmonicH γ δ) w ω) atTop (𝓝 c) := ⟨c, h⟩
  simp only [harmLim, hex, ↓reduceDIte]
  exact tendsto_nhds_unique hex.choose_spec h

theorem harmLim_of_not {γ δ Q a : ℝ} {w : Rd d → ℝ} {ω : Ω}
    (h : ¬∃ c, Tendsto (fun n : ℕ => occ P W Q a n (harmonicH γ δ) w ω) atTop (𝓝 c)) :
    harmLim P W γ δ Q a w ω = 0 := by
  simp only [harmLim, h, ↓reduceDIte]

theorem measurable_harmLim (γ δ Q a : ℝ) {w : Rd d → ℝ} (hwm : Measurable w) :
    Measurable (harmLim P W γ δ Q a w) := by
  set E := {ω | ∃ c, Tendsto (fun n : ℕ => occ P W Q a n (harmonicH γ δ) w ω) atTop (𝓝 c)} with hE
  have hm : ∀ n : ℕ, Measurable (occ P W Q a n (harmonicH γ δ) w) := fun n =>
    measurable_occ Q a (Nat.cast_nonneg n) (MinkowskiContent.Killed.measurable_harmonicH γ δ) hwm
  have hEm : MeasurableSet E := measurableSet_exists_tendsto hm
  refine measurable_of_tendsto_metrizable (f := fun n => E.indicator (occ P W Q a n (harmonicH γ δ) w))
    (fun n => (hm n).indicator hEm) (tendsto_pi_nhds.2 fun ω => ?_)
  by_cases hω : ω ∈ E
  · simp only [indicator_of_mem hω]
    rw [harmLim_eq_of_tendsto hω.choose_spec]
    exact hω.choose_spec
  · simp only [indicator_of_notMem hω]
    rw [harmLim_of_not hω]
    exact tendsto_const_nhds

/-- **C.10.1 (iv)**: `H^a_∞(w) ≥ 0` for `w ≥ 0` (everywhere). -/
theorem harmLim_nonneg (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) (Q a : ℝ) {w : Rd d → ℝ} (hw0 : ∀ x, 0 ≤ w x) (ω : Ω) :
    0 ≤ harmLim P W γ δ Q a w ω := by
  by_cases h : ∃ c, Tendsto (fun n : ℕ => occ P W Q a n (harmonicH γ δ) w ω) atTop (𝓝 c)
  · rw [harmLim_eq_of_tendsto h.choose_spec]
    exact ge_of_tendsto' h.choose_spec fun n => occ_harmonicH_nonneg γ hδ Q a (Nat.cast_nonneg n) hw0 ω
  · rw [harmLim_of_not h]

/-- `H^a_∞` only depends on the a.e. class of `w`. -/
theorem harmLim_congr_ae (γ δ Q a : ℝ) {w w' : Rd d → ℝ} (hww' : w =ᵐ[volume] w') :
    harmLim P W γ δ Q a w = harmLim P W γ δ Q a w' := by
  have e : ∀ (t : ℝ) (ω : Ω), occ P W Q a t (harmonicH γ δ) w ω = occ P W Q a t (harmonicH γ δ) w' ω := by
    intro t ω
    refine integral_congr_ae ?_
    filter_upwards [hww'] with x hx
    rw [hx]
  funext ω
  by_cases h : ∃ c, Tendsto (fun n : ℕ => occ P W Q a n (harmonicH γ δ) w ω) atTop (𝓝 c)
  · have h' : Tendsto (fun n : ℕ => occ P W Q a n (harmonicH γ δ) w' ω) atTop (𝓝 h.choose) :=
      h.choose_spec.congr fun n => e n ω
    rw [harmLim_eq_of_tendsto h.choose_spec, harmLim_eq_of_tendsto h']
  · have h' : ¬∃ c, Tendsto (fun n : ℕ => occ P W Q a n (harmonicH γ δ) w' ω) atTop (𝓝 c) :=
      fun ⟨c, hc⟩ => h ⟨c, hc.congr fun n => (e n ω).symm⟩
    rw [harmLim_of_not h, harmLim_of_not h']

/-- **C.10.1 (iv), homogeneity**: `H^a_∞(c w) = c H^a_∞(w)` (everywhere). -/
theorem harmLim_smul (γ δ Q a c : ℝ) (w : Rd d → ℝ) (ω : Ω) :
    harmLim P W γ δ Q a (fun x => c * w x) ω = c * harmLim P W γ δ Q a w ω := by
  by_cases hc : c = 0
  · subst hc
    have h0 : Tendsto (fun n : ℕ => occ P W Q a n (harmonicH γ δ) (fun x => 0 * w x) ω) atTop (𝓝 0) := by
      simp_rw [occ_harmonicH_smul, zero_mul]
      exact tendsto_const_nhds
    rw [harmLim_eq_of_tendsto h0, zero_mul]
  by_cases h : ∃ c, Tendsto (fun n : ℕ => occ P W Q a n (harmonicH γ δ) w ω) atTop (𝓝 c)
  · rw [harmLim_eq_of_tendsto h.choose_spec]
    refine harmLim_eq_of_tendsto ?_
    simp_rw [occ_harmonicH_smul]
    exact h.choose_spec.const_mul c
  · have h' : ¬∃ c', Tendsto (fun n : ℕ => occ P W Q a n (harmonicH γ δ) (fun x => c * w x) ω) atTop (𝓝 c') := by
      rintro ⟨c', hc'⟩
      refine h ⟨c⁻¹ * c', ?_⟩
      simp_rw [occ_harmonicH_smul] at hc'
      refine (hc'.const_mul c⁻¹).congr fun n => ?_
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [harmLim_of_not h, harmLim_of_not h', mul_zero]

/-! ## Almost sure convergence along monotone sequences -/

theorem eLpNorm_occ_harmonicH_le (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ}
    (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) :
    eLpNorm (occ P W Q a t (harmonicH γ δ) w) 1 P ≤
      ((harmonicH γ δ a * ∫ x, |w x|).toNNReal : ℝ≥0∞) := by
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
    (integrable_occ_harmonicH hW hp.γ_pos.le hp.δ_pos Q a ht hwm hw)]
  show _ ≤ ENNReal.ofReal _
  refine ENNReal.ofReal_le_ofReal ?_
  simp_rw [Real.norm_eq_abs]
  exact integral_abs_occ_harmonicH_le hW hp ha ht hwm hw

/-- Along every monotone sequence of times `s_n ≥ 0`, `H^a_{s_n}(w)` converges a.s. (Mathlib's martingale
convergence theorem; `L¹`-bounded by C.10.1 (i)). -/
theorem ae_exists_tendsto_occ (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ} (ha : 0 < a)
    {s : ℕ → ℝ} (hs : Monotone s) (hs0 : 0 ≤ s 0) {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) :
    ∀ᵐ ω ∂P, ∃ c, Tendsto (fun n => occ P W Q a (s n) (harmonicH γ δ) w ω) atTop (𝓝 c) := by
  have := hW.isProbabilityMeasure
  have hsn : ∀ n, 0 ≤ s n := fun n => hs0.trans (hs (Nat.zero_le n))
  exact (martingale_occ_harmonicH hW hp a hs hs0 hwm hw).submartingale.exists_ae_tendsto_of_bdd
    fun n => eLpNorm_occ_harmonicH_le hW hp ha (hsn n) hwm hw

/-! ## The `L²` identification -/

/-- `V(w) = sup_n E H^a_n(w)²`, the limit of `E H^a_t(w)²` as `t → ∞`. -/
def harmVar (P : Measure Ω) (W : WN d → Ω → ℝ) (γ δ Q a : ℝ) (w : Rd d → ℝ) : ℝ :=
  ⨆ n : ℕ, ∫ ω, occ P W Q a n (harmonicH γ δ) w ω ^ 2 ∂P

section L2

variable (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ} (ha : 0 < a) {w : Rd d → ℝ}
  (hwm : Measurable w) (hw : Integrable w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
include hW hp ha hwm hw hCw

theorem bddAbove_integral_sq_occ :
    BddAbove (range fun n : ℕ => ∫ ω, occ P W Q a n (harmonicH γ δ) w ω ^ 2 ∂P) :=
  ⟨_, by rintro _ ⟨n, rfl⟩; exact integral_sq_occ_nat_le hW hp ha hwm hw hCw n⟩

theorem integral_sq_occ_le_harmVar {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, occ P W Q a t (harmonicH γ δ) w ω ^ 2 ∂P ≤ harmVar P W γ δ Q a w :=
  (integral_sq_occ_mono hW hp a ht (Nat.le_ceil t) hwm hw).trans
    (le_ciSup (bddAbove_integral_sq_occ hW hp ha hwm hw hCw) ⌈t⌉₊)

theorem harmVar_le : harmVar P W γ δ Q a w ≤
    (harmonicH γ δ a * ∫ x, w x) ^ 2 + harmL2Const d γ δ a * Cw * ∫ x, |w x| :=
  ciSup_le fun n => integral_sq_occ_nat_le hW hp ha hwm hw hCw n

omit ha hCw in
/-- `V − E H_t² → 0` as `t → ∞`: for every `ε > 0` there is `T ≥ 0` with `V − E H_t² < ε` for `t ≥ T`. -/
theorem exists_harmVar_sub_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t, T ≤ t → harmVar P W γ δ Q a w - ∫ ω, occ P W Q a t (harmonicH γ δ) w ω ^ 2 ∂P < ε := by
  obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup (f := fun n : ℕ => ∫ ω, occ P W Q a n (harmonicH γ δ) w ω ^ 2 ∂P)
    (show harmVar P W γ δ Q a w - ε < harmVar P W γ δ Q a w by linarith)
  refine ⟨n, Nat.cast_nonneg n, fun t ht => ?_⟩
  have h := integral_sq_occ_mono hW hp a (Nat.cast_nonneg n) ht hwm hw
  linarith

omit ha hCw in
theorem integrable_sq_sub_occ {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Integrable (fun ω => (occ P W Q a s (harmonicH γ δ) w ω - occ P W Q a t (harmonicH γ δ) w ω) ^ 2) P := by
  have := hW.isProbabilityMeasure
  have hms := measurable_occ (P := P) (W := W) Q a hs (MinkowskiContent.Killed.measurable_harmonicH γ δ) hwm
  have hmt := measurable_occ (P := P) (W := W) Q a ht (MinkowskiContent.Killed.measurable_harmonicH γ δ) hwm
  refine integrable_of_abs_le ((hms.sub hmt).pow_const 2) (C := (Real.exp (d * s) * (1 / (2 * δ)) *
    (∫ x, |w x|) + Real.exp (d * t) * (1 / (2 * δ)) * ∫ x, |w x|) ^ 2) fun ω => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add
    (abs_occ_harmonicH_le hp.γ_pos.le hp.δ_pos Q a hs hw ω) (abs_occ_harmonicH_le hp.γ_pos.le hp.δ_pos Q a ht hw ω))) 2

/-- **Fatou step**: if `H_{s_n} → L` a.s. along times `s_n ≥ 0` with `s_n → ∞`, then for every `r ≥ 0`,
`E(L − H_r)² ≤ V − E H_r²` (in `[0, ∞]`). -/
theorem lintegral_sq_sub_le {s : ℕ → ℝ} (hs0 : ∀ n, 0 ≤ s n) (hsinf : Tendsto s atTop atTop) {L : Ω → ℝ}
    (hL : ∀ᵐ ω ∂P, Tendsto (fun n => occ P W Q a (s n) (harmonicH γ δ) w ω) atTop (𝓝 (L ω))) {r : ℝ}
    (hr : 0 ≤ r) :
    ∫⁻ ω, ENNReal.ofReal ((L ω - occ P W Q a r (harmonicH γ δ) w ω) ^ 2) ∂P ≤
      ENNReal.ofReal (harmVar P W γ δ Q a w - ∫ ω, occ P W Q a r (harmonicH γ δ) w ω ^ 2 ∂P) := by
  have := hW.isProbabilityMeasure
  set Hr := occ P W Q a r (harmonicH γ δ) w with hHr
  set F : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal ((occ P W Q a (s n) (harmonicH γ δ) w ω - Hr ω) ^ 2)
    with hF
  have hFm : ∀ n, AEMeasurable (F n) P := fun n =>
    (((measurable_occ Q a (hs0 n) (MinkowskiContent.Killed.measurable_harmonicH γ δ) hwm).sub
      (measurable_occ Q a hr (MinkowskiContent.Killed.measurable_harmonicH γ δ) hwm)).pow_const 2).ennreal_ofReal.aemeasurable
  calc ∫⁻ ω, ENNReal.ofReal ((L ω - Hr ω) ^ 2) ∂P = ∫⁻ ω, liminf (fun n => F n ω) atTop ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hL] with ω hω
        exact (((ENNReal.continuous_ofReal.tendsto _).comp ((hω.sub_const (Hr ω)).pow 2)).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ ω, F n ω ∂P) atTop := lintegral_liminf_le' hFm
    _ ≤ ENNReal.ofReal (harmVar P W γ δ Q a w - ∫ ω, Hr ω ^ 2 ∂P) := by
        refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
        filter_upwards [hsinf.eventually_ge_atTop r] with n hn
        rw [hF, ← ofReal_integral_eq_lintegral_ofReal (integrable_sq_sub_occ hW hp hwm hw (hs0 n) hr)
          (Eventually.of_forall fun ω => sq_nonneg _), integral_sq_occ_sub_eq hW hp a hr hn hwm hw]
        exact ENNReal.ofReal_le_ofReal (by
          linarith [integral_sq_occ_le_harmVar hW hp ha hwm hw hCw (hs0 n)])

/-- **Uniqueness of the limits**: two a.s. limits of `H^a` along two sequences of times tending to `∞` agree a.s. -/
theorem ae_eq_of_tendsto {s s' : ℕ → ℝ} (hs0 : ∀ n, 0 ≤ s n) (hsinf : Tendsto s atTop atTop)
    (hs0' : ∀ n, 0 ≤ s' n) (hsinf' : Tendsto s' atTop atTop) {L L' : Ω → ℝ}
    (hL : ∀ᵐ ω ∂P, Tendsto (fun n => occ P W Q a (s n) (harmonicH γ δ) w ω) atTop (𝓝 (L ω)))
    (hL' : ∀ᵐ ω ∂P, Tendsto (fun n => occ P W Q a (s' n) (harmonicH γ δ) w ω) atTop (𝓝 (L' ω))) :
    L =ᵐ[P] L' := by
  have hLm : AEMeasurable L P := aemeasurable_of_tendsto_metrizable_ae' (fun n =>
    (measurable_occ Q a (hs0 n) (MinkowskiContent.Killed.measurable_harmonicH γ δ) hwm).aemeasurable) hL
  have hLm' : AEMeasurable L' P := aemeasurable_of_tendsto_metrizable_ae' (fun n =>
    (measurable_occ Q a (hs0' n) (MinkowskiContent.Killed.measurable_harmonicH γ δ) hwm).aemeasurable) hL'
  have hbound : ∀ r : ℝ, 0 ≤ r → ∫⁻ ω, ENNReal.ofReal ((L ω - L' ω) ^ 2) ∂P ≤
      4 * ENNReal.ofReal (harmVar P W γ δ Q a w - ∫ ω, occ P W Q a r (harmonicH γ δ) w ω ^ 2 ∂P) := by
    intro r hr
    set Hr := occ P W Q a r (harmonicH γ δ) w
    have h1 := lintegral_sq_sub_le hW hp ha hwm hw hCw hs0 hsinf hL hr
    have h2 := lintegral_sq_sub_le hW hp ha hwm hw hCw hs0' hsinf' hL' hr
    have hpt : ∀ ω, ENNReal.ofReal ((L ω - L' ω) ^ 2) ≤
        2 * ENNReal.ofReal ((L ω - Hr ω) ^ 2) + 2 * ENNReal.ofReal ((L' ω - Hr ω) ^ 2) := by
      intro ω
      have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [e2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [sq_nonneg (L ω + L' ω - 2 * Hr ω)]
    calc ∫⁻ ω, ENNReal.ofReal ((L ω - L' ω) ^ 2) ∂P
        ≤ ∫⁻ ω, (2 * ENNReal.ofReal ((L ω - Hr ω) ^ 2) + 2 * ENNReal.ofReal ((L' ω - Hr ω) ^ 2)) ∂P :=
          lintegral_mono hpt
      _ ≤ 2 * ∫⁻ ω, ENNReal.ofReal ((L ω - Hr ω) ^ 2) ∂P + 2 * ∫⁻ ω, ENNReal.ofReal ((L' ω - Hr ω) ^ 2) ∂P := by
          rw [← lintegral_const_mul' _ _ (by norm_num), ← lintegral_const_mul' _ _ (by norm_num)]
          exact (lintegral_add_left' (((hLm.sub (measurable_occ Q a hr
            (MinkowskiContent.Killed.measurable_harmonicH γ δ) hwm).aemeasurable).pow_const 2).ennreal_ofReal.const_mul
              _) _).le
      _ ≤ 2 * ENNReal.ofReal (harmVar P W γ δ Q a w - ∫ ω, Hr ω ^ 2 ∂P) +
          2 * ENNReal.ofReal (harmVar P W γ δ Q a w - ∫ ω, Hr ω ^ 2 ∂P) := by gcongr
      _ = 4 * ENNReal.ofReal (harmVar P W γ δ Q a w - ∫ ω, Hr ω ^ 2 ∂P) := by ring
  have hzero : ∫⁻ ω, ENNReal.ofReal ((L ω - L' ω) ^ 2) ∂P = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    obtain ⟨T, hT0, hT⟩ := exists_harmVar_sub_lt hW hp hwm hw (ε := ε / 4) (by positivity)
    refine (hbound T hT0).trans ?_
    rw [zero_add]
    calc 4 * ENNReal.ofReal (harmVar P W γ δ Q a w - ∫ ω, occ P W Q a T (harmonicH γ δ) w ω ^ 2 ∂P)
        ≤ 4 * ENNReal.ofReal (ε / 4) := by gcongr; exact (hT T le_rfl).le
      _ = ε := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_coe_nnreal]
          rw [show ENNReal.ofReal 4 = 4 by norm_num]
          exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have hae := (lintegral_eq_zero_iff' ((hLm.sub hLm').pow_const 2).ennreal_ofReal).1 hzero
  filter_upwards [hae] with ω hω
  have h := ENNReal.ofReal_eq_zero.1 hω
  have : (L ω - L' ω) ^ 2 = 0 := le_antisymm h (sq_nonneg _)
  exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)

/-- **C.10.1 (iii)–(iv)**: along every monotone sequence of times `s_n ≥ 0` with `s_n → ∞`, `H^a_{s_n}(w) → H^a_∞(w)`
a.s. (`a > 0`, `w` Borel, integrable and bounded). -/
theorem ae_tendsto_harmLim {s : ℕ → ℝ} (hs : Monotone s) (hs0 : 0 ≤ s 0) (hsinf : Tendsto s atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n => occ P W Q a (s n) (harmonicH γ δ) w ω) atTop (𝓝 (harmLim P W γ δ Q a w ω)) := by
  have hsn : ∀ n, 0 ≤ s n := fun n => hs0.trans (hs (Nat.zero_le n))
  have hconv := ae_exists_tendsto_occ hW hp ha hs hs0 hwm hw
  have hconvN := ae_exists_tendsto_occ hW hp ha (s := fun n : ℕ => (n : ℝ)) Nat.mono_cast (by simp) hwm hw
  set L : Ω → ℝ := fun ω => limUnder atTop fun n => occ P W Q a (s n) (harmonicH γ δ) w ω with hLdef
  have hL : ∀ᵐ ω ∂P, Tendsto (fun n => occ P W Q a (s n) (harmonicH γ δ) w ω) atTop (𝓝 (L ω)) := by
    filter_upwards [hconv] with ω hω
    exact tendsto_nhds_limUnder hω
  have hN : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => occ P W Q a n (harmonicH γ δ) w ω) atTop
      (𝓝 (harmLim P W γ δ Q a w ω)) := by
    filter_upwards [hconvN] with ω hω
    rw [harmLim_eq_of_tendsto hω.choose_spec]
    exact hω.choose_spec
  have heq := ae_eq_of_tendsto hW hp ha hwm hw hCw hsn hsinf (fun n => Nat.cast_nonneg n)
    tendsto_natCast_atTop_atTop hL hN
  filter_upwards [hL, heq] with ω h1 h2
  rwa [← h2]

/-- **C.10.1 (iii)–(iv) on a grid**: `H^a_{t₀ + nℓ}(w) → H^a_∞(w)` a.s. for every `t₀ ≥ 0`, `ℓ > 0`. -/
theorem ae_tendsto_harmLim_grid {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => occ P W Q a (t₀ + n * ℓ) (harmonicH γ δ) w ω) atTop
      (𝓝 (harmLim P W γ δ Q a w ω)) := by
  refine ae_tendsto_harmLim hW hp ha hwm hw hCw (fun i j hij => ?_) (by simpa using ht₀) ?_
  · have : (i : ℝ) ≤ j := by exact_mod_cast hij
    nlinarith
  · exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hℓ)

/-! ## `L²` properties of the limit -/

theorem lintegral_sq_harmLim_le :
    ∫⁻ ω, ENNReal.ofReal (harmLim P W γ δ Q a w ω ^ 2) ∂P ≤ ENNReal.ofReal (harmVar P W γ δ Q a w) := by
  have := hW.isProbabilityMeasure
  have hN := ae_tendsto_harmLim hW hp ha hwm hw hCw (s := fun n : ℕ => (n : ℝ)) Nat.mono_cast (by simp)
    tendsto_natCast_atTop_atTop
  calc ∫⁻ ω, ENNReal.ofReal (harmLim P W γ δ Q a w ω ^ 2) ∂P
      = ∫⁻ ω, liminf (fun n : ℕ => ENNReal.ofReal (occ P W Q a n (harmonicH γ δ) w ω ^ 2)) atTop ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hN] with ω hω
        exact (((ENNReal.continuous_ofReal.tendsto _).comp (hω.pow 2)).liminf_eq).symm
    _ ≤ liminf (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (occ P W Q a n (harmonicH γ δ) w ω ^ 2) ∂P) atTop :=
        lintegral_liminf_le' fun n => ((measurable_occ Q a (Nat.cast_nonneg n)
          (MinkowskiContent.Killed.measurable_harmonicH γ δ) hwm).pow_const 2).ennreal_ofReal.aemeasurable
    _ ≤ ENNReal.ofReal (harmVar P W γ δ Q a w) := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
        have hi : Integrable (fun ω => occ P W Q a n (harmonicH γ δ) w ω ^ 2) P := by
          refine integrable_of_abs_le ((measurable_occ Q a (Nat.cast_nonneg n)
            (MinkowskiContent.Killed.measurable_harmonicH γ δ) hwm).pow_const 2)
            (C := (Real.exp (d * n) * (1 / (2 * δ)) * ∫ x, |w x|) ^ 2) fun ω => ?_
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_occ_harmonicH_le hp.γ_pos.le hp.δ_pos Q a (Nat.cast_nonneg n) hw ω) 2
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun ω => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (integral_sq_occ_le_harmVar hW hp ha hwm hw hCw (Nat.cast_nonneg n))

/-- `H^a_∞(w) ∈ L²`. -/
theorem memLp_harmLim : MemLp (harmLim P W γ δ Q a w) 2 P := by
  have hm : AEStronglyMeasurable (harmLim P W γ δ Q a w) P :=
    (measurable_harmLim (P := P) (W := W) γ δ Q a hwm).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).2 ⟨hm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg _)]
  exact (lintegral_sq_harmLim_le hW hp ha hwm hw hCw).trans_lt ENNReal.ofReal_lt_top

theorem integrable_harmLim : Integrable (harmLim P W γ δ Q a w) P := by
  have := hW.isProbabilityMeasure
  exact (memLp_harmLim hW hp ha hwm hw hCw).integrable one_le_two

/-- **C.10.1 (ii) for the limit**: `E H^a_∞(w)² ≤ V ≤ (h_δ(a) ∫ w)² + harmL2Const d γ δ a · C_w ‖w‖₁`. -/
theorem integral_sq_harmLim_le :
    ∫ ω, harmLim P W γ δ Q a w ω ^ 2 ∂P ≤
      (harmonicH γ δ a * ∫ x, w x) ^ 2 + harmL2Const d γ δ a * Cw * ∫ x, |w x| := by
  have hV0 : 0 ≤ harmVar P W γ δ Q a w :=
    (integral_nonneg fun ω => sq_nonneg _).trans (integral_sq_occ_le_harmVar hW hp ha hwm hw hCw le_rfl)
  have hi := (memLp_two_iff_integrable_sq
    (measurable_harmLim (P := P) (W := W) γ δ Q a hwm).aestronglyMeasurable (μ := P)).1
    (memLp_harmLim hW hp ha hwm hw hCw)
  refine le_trans ?_ (harmVar_le hW hp ha hwm hw hCw)
  rw [← ENNReal.ofReal_le_ofReal_iff hV0, ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun ω => sq_nonneg _)]
  exact lintegral_sq_harmLim_le hW hp ha hwm hw hCw

/-- `E(H^a_∞(w) − H^a_t(w))² ≤ V − E H^a_t(w)²` (`t ≥ 0`). -/
theorem integral_sq_sub_harmLim_le {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (harmLim P W γ δ Q a w ω - occ P W Q a t (harmonicH γ δ) w ω) ^ 2 ∂P ≤
      harmVar P W γ δ Q a w - ∫ ω, occ P W Q a t (harmonicH γ δ) w ω ^ 2 ∂P := by
  have := hW.isProbabilityMeasure
  have hN := ae_tendsto_harmLim hW hp ha hwm hw hCw (s := fun n : ℕ => (n : ℝ)) Nat.mono_cast (by simp)
    tendsto_natCast_atTop_atTop
  have h := lintegral_sq_sub_le hW hp ha hwm hw hCw (fun n => Nat.cast_nonneg n) tendsto_natCast_atTop_atTop
    hN ht
  have hV : 0 ≤ harmVar P W γ δ Q a w - ∫ ω, occ P W Q a t (harmonicH γ δ) w ω ^ 2 ∂P := by
    linarith [integral_sq_occ_le_harmVar hW hp ha hwm hw hCw ht]
  have hm : AEStronglyMeasurable (fun ω => harmLim P W γ δ Q a w ω - occ P W Q a t (harmonicH γ δ) w ω) P :=
    ((measurable_harmLim γ δ Q a hwm).sub (measurable_occ Q a ht
      (MinkowskiContent.Killed.measurable_harmonicH γ δ) hwm)).aestronglyMeasurable
  have hi : Integrable (fun ω => (harmLim P W γ δ Q a w ω - occ P W Q a t (harmonicH γ δ) w ω) ^ 2) P := by
    refine (memLp_two_iff_integrable_sq hm).1 ?_
    refine (memLp_harmLim hW hp ha hwm hw hCw).sub ?_
    exact memLp_of_bounded (a := -(Real.exp (d * t) * (1 / (2 * δ)) * ∫ x, |w x|))
      (b := Real.exp (d * t) * (1 / (2 * δ)) * ∫ x, |w x|)
      (Eventually.of_forall fun ω => abs_le.1 (abs_occ_harmonicH_le hp.γ_pos.le hp.δ_pos Q a ht hw ω))
      (measurable_occ Q a ht (MinkowskiContent.Killed.measurable_harmonicH γ δ) hwm).aestronglyMeasurable 2
  rw [← ENNReal.ofReal_le_ofReal_iff hV, ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun ω => sq_nonneg _)]
  exact h

/-- **C.10.1 (iii), `L²` convergence**: `E(H^a_∞(w) − H^a_t(w))² → 0` as `t → ∞` through the reals. -/
theorem tendsto_integral_sq_sub_harmLim :
    Tendsto (fun t : ℝ => ∫ ω, (harmLim P W γ δ Q a w ω - occ P W Q a t (harmonicH γ δ) w ω) ^ 2 ∂P) atTop
      (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT0, hT⟩ := exists_harmVar_sub_lt hW hp hwm hw hε
  refine ⟨T, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := hT0.trans ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)]
  exact (integral_sq_sub_harmLim_le hW hp ha hwm hw hCw ht0).trans_lt (hT t ht)

/-- **C.10.1 (iii), the mean**: `E H^a_∞(w) = h_δ(a) ∫ w`. -/
theorem integral_harmLim : ∫ ω, harmLim P W γ δ Q a w ω ∂P = harmonicH γ δ a * ∫ x, w x := by
  have := hW.isProbabilityMeasure
  -- `(E Y)² ≤ E Y²` for `Y = H_∞ − H_t`, and `E H_t = h_δ(a) ∫ w`
  have key : ∀ t : ℝ, 0 ≤ t → (∫ ω, harmLim P W γ δ Q a w ω ∂P - harmonicH γ δ a * ∫ x, w x) ^ 2 ≤
      ∫ ω, (harmLim P W γ δ Q a w ω - occ P W Q a t (harmonicH γ δ) w ω) ^ 2 ∂P := by
    intro t ht
    set Y : Ω → ℝ := fun ω => harmLim P W γ δ Q a w ω - occ P W Q a t (harmonicH γ δ) w ω with hY
    have hHi := integrable_occ_harmonicH hW hp.γ_pos.le hp.δ_pos Q a ht hwm hw (P := P)
    have hYi : Integrable Y P := (integrable_harmLim hW hp ha hwm hw hCw).sub hHi
    have hm : AEStronglyMeasurable Y P := hYi.aestronglyMeasurable
    have hY2 : Integrable (fun ω => Y ω ^ 2) P := by
      refine (memLp_two_iff_integrable_sq hm).1 ?_
      refine (memLp_harmLim hW hp ha hwm hw hCw).sub ?_
      exact memLp_of_bounded (a := -(Real.exp (d * t) * (1 / (2 * δ)) * ∫ x, |w x|))
        (b := Real.exp (d * t) * (1 / (2 * δ)) * ∫ x, |w x|)
        (Eventually.of_forall fun ω => abs_le.1 (abs_occ_harmonicH_le hp.γ_pos.le hp.δ_pos Q a ht hw ω))
        hHi.aestronglyMeasurable 2
    have hEY : ∫ ω, Y ω ∂P = ∫ ω, harmLim P W γ δ Q a w ω ∂P - harmonicH γ δ a * ∫ x, w x := by
      rw [hY, integral_sub (integrable_harmLim hW hp ha hwm hw hCw) hHi, integral_occ_harmonicH hW hp ha ht hwm hw]
    rw [← hEY]
    -- `0 ≤ E(Y − EY)² = EY² − (EY)²`
    set m := ∫ ω, Y ω ∂P
    have h0 : 0 ≤ ∫ ω, (Y ω - m) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    have e : ∀ ω, (Y ω - m) ^ 2 = Y ω ^ 2 - 2 * m * Y ω + m ^ 2 := fun ω => by ring
    simp_rw [e] at h0
    have e1 : ∫ ω, (Y ω ^ 2 - 2 * m * Y ω + m ^ 2) ∂P = ∫ ω, (Y ω ^ 2 - 2 * m * Y ω) ∂P + ∫ ω, m ^ 2 ∂P :=
      integral_add (hY2.sub (hYi.const_mul (2 * m))) (integrable_const _)
    have e2 : ∫ ω, (Y ω ^ 2 - 2 * m * Y ω) ∂P = ∫ ω, Y ω ^ 2 ∂P - ∫ ω, 2 * m * Y ω ∂P :=
      integral_sub hY2 (hYi.const_mul (2 * m))
    rw [e1, e2, integral_const_mul, integral_const, probReal_univ, one_smul] at h0
    nlinarith
  have hsmall : ∀ ε > 0, (∫ ω, harmLim P W γ δ Q a w ω ∂P - harmonicH γ δ a * ∫ x, w x) ^ 2 < ε := by
    intro ε hε
    obtain ⟨T, hT0, hT⟩ := exists_harmVar_sub_lt hW hp hwm hw hε
    exact ((key T hT0).trans (integral_sq_sub_harmLim_le hW hp ha hwm hw hCw hT0)).trans_lt (hT T le_rfl)
  have h0 : (∫ ω, harmLim P W γ δ Q a w ω ∂P - harmonicH γ δ a * ∫ x, w x) ^ 2 = 0 :=
    le_antisymm (le_of_forall_pos_lt_add fun ε hε => by rw [zero_add]; exact hsmall ε hε) (sq_nonneg _)
  exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0)

/-- **C.10.1 (iv), additivity**: `H^a_∞(w₁ + w₂) = H^a_∞(w₁) + H^a_∞(w₂)` a.s. (and the same for any countable family
of linear relations). -/
theorem ae_harmLim_add {w₂ : Rd d → ℝ} (hwm₂ : Measurable w₂) (hw₂ : Integrable w₂) {Cw₂ : ℝ}
    (hCw₂ : ∀ x, |w₂ x| ≤ Cw₂) :
    ∀ᵐ ω ∂P, harmLim P W γ δ Q a (fun x => w x + w₂ x) ω = harmLim P W γ δ Q a w ω + harmLim P W γ δ Q a w₂ ω := by
  have hN := fun {v : Rd d → ℝ} (hvm : Measurable v) (hv : Integrable v) {C : ℝ} (hC : ∀ x, |v x| ≤ C) =>
    ae_tendsto_harmLim hW hp ha hvm hv hC (s := fun n : ℕ => (n : ℝ)) Nat.mono_cast (by simp)
      tendsto_natCast_atTop_atTop
  filter_upwards [hN hwm hw hCw, hN hwm₂ hw₂ hCw₂] with ω h1 h2
  refine harmLim_eq_of_tendsto ((h1.add h2).congr fun n => ?_)
  exact (occ_harmonicH_add hp.γ_pos.le hp.δ_pos Q a (Nat.cast_nonneg n) hw hw₂ ω).symm

end L2

/-! ## Lemma 10.1 (grid form), bundled -/

/-- **Lemma 10.1, grid form** (blueprint C.10.1 (i)–(iv)), for `a > 0` and Borel, integrable, bounded `w`:
(i) the martingale property along every monotone sequence of times `s_n ≥ 0` and the `L¹` bound;
(ii) the uniform `L²` bound; (iii) a.s. convergence along every grid to `H^a_∞(w)` (so the limits along any two grids
coincide: (iv)), `L²` convergence as `t → ∞`, and the mean; (iv) nonnegativity for `w ≥ 0`. -/
theorem lemma10_1 (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ} (ha : 0 < a)
    {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) :
    (∀ (s : ℕ → ℝ) (hs : Monotone s), 0 ≤ s 0 →
      Martingale (fun n => occ P W Q a (s n) (harmonicH γ δ) w) (gridFilt P W hs) P) ∧
    (∀ t : ℝ, 0 ≤ t → ∫ ω, |occ P W Q a t (harmonicH γ δ) w ω| ∂P ≤ harmonicH γ δ a * ∫ x, |w x|) ∧
    (∀ t : ℝ, 0 ≤ t → ∫ ω, occ P W Q a t (harmonicH γ δ) w ω ^ 2 ∂P ≤
      (harmonicH γ δ a * ∫ x, w x) ^ 2 + harmL2Const d γ δ a * Cw * ∫ x, |w x|) ∧
    (∀ t₀ ℓ : ℝ, 0 ≤ t₀ → 0 < ℓ → ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => occ P W Q a (t₀ + n * ℓ) (harmonicH γ δ) w ω) atTop (𝓝 (harmLim P W γ δ Q a w ω))) ∧
    Tendsto (fun t : ℝ => ∫ ω, (harmLim P W γ δ Q a w ω - occ P W Q a t (harmonicH γ δ) w ω) ^ 2 ∂P) atTop
      (𝓝 0) ∧
    ∫ ω, harmLim P W γ δ Q a w ω ∂P = harmonicH γ δ a * ∫ x, w x ∧
    ((∀ x, 0 ≤ w x) → ∀ ω, 0 ≤ harmLim P W γ δ Q a w ω) :=
  ⟨fun _ hs hs0 => martingale_occ_harmonicH hW hp a hs hs0 hwm hw,
    fun _ ht => integral_abs_occ_harmonicH_le hW hp ha ht hwm hw,
    fun _ ht => integral_sq_occ_harmonicH_le hW hp ha hwm hw hCw ht,
    fun _ _ ht₀ hℓ => ae_tendsto_harmLim_grid hW hp ha hwm hw hCw ht₀ hℓ,
    tendsto_integral_sq_sub_harmLim hW hp ha hwm hw hCw,
    integral_harmLim hW hp ha hwm hw hCw,
    fun hw0 ω => harmLim_nonneg γ hp.δ_pos Q a hw0 ω⟩

end MinkowskiContent.Chaos
