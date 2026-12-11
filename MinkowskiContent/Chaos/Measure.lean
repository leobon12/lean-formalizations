import MinkowskiContent.Chaos.Approx
import LBMHigherDim.GMC.VagueSeq

/-!
# The Gaussian multiplicative chaos `M_X` (blueprint C.10.2: Theorem 10.2, subcritical form)

Source: [MC] §10, Theorem 10.2, (10.5), (10.6); blueprint `blueprint/C.md` **C.10.2** (**[CHANGED: no
additive-martingale/Fatou argument; the deficit makes `A_t − ν^a_t → 0` on `E_a(K)` directly]**).

* `chaosMeasure P W γ ω` — **`M_X(ω)`** `= vagueLim (n ↦ A_n(ω))` (LBMHigherDim's `vagueLim`; locally finite for every
  `ω`).
* **(a)** `ae_isVagueLimitSeq_chaosMeasure`: a.s. `A_n → M_X` vaguely (`IsVagueLimitSeq`); `measurable_chaosMeasure`.
* **(c) = (10.5)** `ae_integral_chaosMeasure_eq`: for `f ∈ C_c`, `a > 0` and compact `K ⊇ supp f`: a.s. on `E_a(K)`,
  `∫ f dM_X = ν^a(f) = 2δ e^{γa} H^a_∞(f)`; `ae_tendsto_integral_chaosApprox_chaosMeasure`: along every monotone
  `s_n → ∞` (`s_0 ≥ 0`; e.g. every grid, `…_grid`), a.s. on `E_a(K)`, `A_{s_n}(f) → ∫ f dM_X`.
* **(b)** `lintegral_ofReal_integral_chaosMeasure`, `integral_integral_chaosMeasure`: `E ∫ f dM_X = ∫ f` for
  `f ∈ C_c`, `f ≥ 0`; **the intensity** `bind_chaosMeasure` (`P.bind M_X = Lebesgue`), `lintegral_chaosMeasure_apply`
  (`E M_X(B) = |B|` for Borel `B`), `lintegral_lintegral_chaosMeasure` (`E ∫ g dM_X = ∫ g` for Borel `g ≥ 0`).
* **(d)** `ae_chaosMeasure_null`: `M_X(N) = 0` a.s. for each Lebesgue-null Borel `N`.
* **(e)** `measure_lintegral_chaosMeasure_pos`: `P(∫ g dM_X > 0) > 0` for Borel `g ≥ 0` with `∫ g > 0`.

Proof of (b) (blueprint Step 4): for `f ≥ 0` in `C_c`, `a ↦ ν^a(f)` is nondecreasing (`two_mul_exp_mul_occ_mono`),
`E ν^a(f) = (1 − e^{−2δa}) ∫ f` (C.10.1 (iii), G4), and `ν^a(f) = ∫ f dM_X` once `E_a(supp f)` holds, which happens for
all large integers `a` a.s. (C.10.4); monotone convergence. The intensity measure is locally finite and agrees with
Lebesgue measure on `C_c(ℝ^d, ℝ≥0)`, hence equals it (Riesz uniqueness for regular measures).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open ConformalDimension.Chaos (bandField)
open MinkowskiContent.Killed (harmonicH)
open MinkowskiContent.Filtration
open LBMHigherDim (IsVagueLimitSeq vagueLim)
open GMCTilings (cutoffBall vagueFam)

namespace MinkowskiContent.Chaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **The Gaussian multiplicative chaos `M_X`** (blueprint C.10.2): the vague limit of `A_n = e^{γX_n − γ²n/2} dx`
along the integers (LBMHigherDim's `vagueLim`, `0` if there is none). -/
def chaosMeasure (P : Measure Ω) (W : WN d → Ω → ℝ) (γ : ℝ) (ω : Ω) : Measure (Rd d) :=
  vagueLim fun n : ℕ => chaosApprox P W γ n ω

instance isLocallyFiniteMeasure_chaosMeasure (γ : ℝ) (ω : Ω) : IsLocallyFiniteMeasure (chaosMeasure P W γ ω) :=
  LBMHigherDim.isLocallyFiniteMeasure_vagueLim _

/-- **C.10.2 (a), measurability**: `ω ↦ M_X(ω)` is measurable. -/
theorem measurable_chaosMeasure (γ : ℝ) : Measurable (chaosMeasure P W γ) :=
  LBMHigherDim.measurable_vagueLim (μs := fun k ω => chaosApprox P W γ k ω) (fun _ _ => inferInstance)
    fun k _ hf _ => measurable_integral_chaosApprox γ k hf.measurable

/-! ## Step 1 for compactly supported continuous functions -/

theorem forall_notMem_eq_zero_of_tsupport_subset {f : Rd d → ℝ} {K : Set (Rd d)} (hfK : tsupport f ⊆ K) :
    ∀ x ∉ K, f x = 0 := fun _ hx => image_eq_zero_of_notMem_tsupport fun h => hx (hfK h)

theorem exists_abs_le_of_hasCompactSupport {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩

/-- Step 1 for `f ∈ C_c` with `supp f ⊆ K`: a.s. on `E_a(K)`, `A_{s_n}(f) → ν^a(f)`. -/
theorem ae_tendsto_integral_chaosApprox_cc (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ}
    (ha : 0 < a) {K : Set (Rd d)} (hK : IsCompact K) {f : Rd d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hfK : tsupport f ⊆ K) {s : ℕ → ℝ} (hs : Monotone s) (hs0 : 0 ≤ s 0)
    (hsinf : Tendsto s atTop atTop) :
    ∀ᵐ ω ∂P, ω ∈ barrier P W Q a K →
      Tendsto (fun n => ∫ x, f x ∂(chaosApprox P W γ (s n) ω)) atTop
        (𝓝 (2 * δ * Real.exp (γ * a) * harmLim P W γ δ Q a f ω)) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_hasCompactSupport hf hfc
  exact ae_tendsto_integral_chaosApprox hW hp ha hK hf.measurable (hf.integrable_of_hasCompactSupport hfc) hC
    (forall_notMem_eq_zero_of_tsupport_subset hfK) hs hs0 hsinf

/-! ## Existence of the vague limit (Step 2) -/

/-- If `A_n(f)` converges on `E_a(supp f)` for every integer `a ≥ 1`, then it converges on the barrier event of
C.10.4. -/
theorem exists_tendsto_of_barrier {γ δ Q : ℝ} {f : Rd d → ℝ} (hfc : HasCompactSupport f) {ω : Ω}
    (hbar : ∀ K : Set (Rd d), IsCompact K → ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      (∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → (Q - √(2 * d)) / 2 * t - C₀ ≤ Q * t - bandField P W t x ω) ∧
      (∀ a : ℝ, C₀ < a → ω ∈ barrier P W Q a K) ∧
      (∀ a : ℝ, ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → Real.exp (-(2 * δ * height P W Q a t x ω)) ≤
        Real.exp (2 * δ * (C₀ - a)) * Real.exp (-(2 * δ * ((Q - √(2 * d)) / 2) * t))))
    (hconv : ∀ a : ℕ, ω ∈ barrier P W Q ((a : ℝ) + 1) (tsupport f) →
      Tendsto (fun n : ℕ => ∫ x, f x ∂(chaosApprox P W γ n ω)) atTop
        (𝓝 (2 * δ * Real.exp (γ * ((a : ℝ) + 1)) * harmLim P W γ δ Q ((a : ℝ) + 1) f ω))) :
    ∃ L, Tendsto (fun n : ℕ => ∫ x, f x ∂(chaosApprox P W γ n ω)) atTop (𝓝 L) := by
  obtain ⟨C₀, -, -, hmem, -⟩ := hbar _ hfc.isCompact
  obtain ⟨a, ha⟩ := exists_nat_gt C₀
  exact ⟨_, hconv a (hmem _ (by linarith))⟩

/-- **C.10.2 (a)**: a.s., `A_n → M_X` vaguely along the integers. -/
theorem ae_isVagueLimitSeq_chaosMeasure (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) :
    ∀ᵐ ω ∂P, IsVagueLimitSeq (fun n : ℕ => chaosApprox P W γ n ω) (chaosMeasure P W γ ω) := by
  have hs : Monotone fun n : ℕ => (n : ℝ) := Nat.mono_cast
  have hs0 : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) := by simp
  have hcut : ∀ n a : ℕ, ∀ᵐ ω ∂P, ω ∈ barrier P W Q ((a : ℝ) + 1) (tsupport (cutoffBall d n)) →
      Tendsto (fun k : ℕ => ∫ x, cutoffBall d n x ∂(chaosApprox P W γ k ω)) atTop
        (𝓝 (2 * δ * Real.exp (γ * ((a : ℝ) + 1)) * harmLim P W γ δ Q ((a : ℝ) + 1) (cutoffBall d n) ω)) :=
    fun n a => ae_tendsto_integral_chaosApprox_cc hW hp (by positivity)
      (GMCTilings.hasCompactSupport_cutoffBall n).isCompact (GMCTilings.continuous_cutoffBall n)
      (GMCTilings.hasCompactSupport_cutoffBall n) subset_rfl hs hs0 tendsto_natCast_atTop_atTop
  have hfam : ∀ n j a : ℕ, ∀ᵐ ω ∂P, ω ∈ barrier P W Q ((a : ℝ) + 1) (tsupport (vagueFam d n j)) →
      Tendsto (fun k : ℕ => ∫ x, vagueFam d n j x ∂(chaosApprox P W γ k ω)) atTop
        (𝓝 (2 * δ * Real.exp (γ * ((a : ℝ) + 1)) * harmLim P W γ δ Q ((a : ℝ) + 1) (vagueFam d n j) ω)) :=
    fun n j a => ae_tendsto_integral_chaosApprox_cc hW hp (by positivity)
      (GMCTilings.hasCompactSupport_vagueFam n j).isCompact (GMCTilings.continuous_vagueFam n j)
      (GMCTilings.hasCompactSupport_vagueFam n j) subset_rfl hs hs0 tendsto_natCast_atTop_atTop
  filter_upwards [ae_barrier hW hp, ae_all_iff.2 fun n => ae_all_iff.2 fun a => hcut n a,
    ae_all_iff.2 fun n => ae_all_iff.2 fun j => ae_all_iff.2 fun a => hfam n j a] with ω hbar h1 h2
  obtain ⟨μ, hμ⟩ := LBMHigherDim.exists_isVagueLimitSeq_of_family (fun _ => inferInstance)
    (fun n => exists_tendsto_of_barrier (GMCTilings.hasCompactSupport_cutoffBall n) hbar (h1 n))
    (fun n j => exists_tendsto_of_barrier (GMCTilings.hasCompactSupport_vagueFam n j) hbar (h2 n j))
  rw [chaosMeasure, LBMHigherDim.vagueLim_eq hμ]
  exact hμ

/-! ## (10.5) -/

/-- **C.10.2 (c), (10.5)**: for `f ∈ C_c`, `a > 0` and compact `K ⊇ supp f`: a.s. on `E_a(K)`,
`∫ f dM_X = ν^a(f) = 2δ e^{γa} H^a_∞(f)`. -/
theorem ae_integral_chaosMeasure_eq (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ}
    (ha : 0 < a) {K : Set (Rd d)} (hK : IsCompact K) {f : Rd d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hfK : tsupport f ⊆ K) :
    ∀ᵐ ω ∂P, ω ∈ barrier P W Q a K →
      ∫ x, f x ∂(chaosMeasure P W γ ω) = 2 * δ * Real.exp (γ * a) * harmLim P W γ δ Q a f ω := by
  filter_upwards [ae_isVagueLimitSeq_chaosMeasure hW hp, ae_tendsto_integral_chaosApprox_cc hW hp ha hK hf hfc hfK
    (s := fun n : ℕ => (n : ℝ)) Nat.mono_cast (by simp) tendsto_natCast_atTop_atTop] with ω h1 h2 hω
  exact tendsto_nhds_unique (h1.2 f hf hfc) (h2 hω)

/-- **C.10.2 (c)** along every monotone sequence of times `s_n → ∞` (`s_0 ≥ 0`): a.s. on `E_a(K)`,
`A_{s_n}(f) → ∫ f dM_X` (`f ∈ C_c`, `supp f ⊆ K` compact, `a > 0`). -/
theorem ae_tendsto_integral_chaosApprox_chaosMeasure (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q)
    {a : ℝ} (ha : 0 < a) {K : Set (Rd d)} (hK : IsCompact K) {f : Rd d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hfK : tsupport f ⊆ K) {s : ℕ → ℝ} (hs : Monotone s) (hs0 : 0 ≤ s 0)
    (hsinf : Tendsto s atTop atTop) :
    ∀ᵐ ω ∂P, ω ∈ barrier P W Q a K →
      Tendsto (fun n => ∫ x, f x ∂(chaosApprox P W γ (s n) ω)) atTop (𝓝 (∫ x, f x ∂(chaosMeasure P W γ ω))) := by
  filter_upwards [ae_integral_chaosMeasure_eq hW hp ha hK hf hfc hfK,
    ae_tendsto_integral_chaosApprox_cc hW hp ha hK hf hfc hfK hs hs0 hsinf] with ω h1 h2 hω
  rw [h1 hω]
  exact h2 hω

/-- **C.10.2 (c) on a grid** `t_n = t₀ + nℓ` (`t₀ ≥ 0`, `ℓ > 0`): a.s. on `E_a(K)`, `A_{t_n}(f) → ∫ f dM_X`. -/
theorem ae_tendsto_integral_chaosApprox_chaosMeasure_grid (hW : IsWhiteNoise P W) {γ δ Q : ℝ}
    (hp : IsParam d γ δ Q) {a : ℝ} (ha : 0 < a) {K : Set (Rd d)} (hK : IsCompact K) {f : Rd d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hfK : tsupport f ⊆ K) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀)
    (hℓ : 0 < ℓ) :
    ∀ᵐ ω ∂P, ω ∈ barrier P W Q a K →
      Tendsto (fun n : ℕ => ∫ x, f x ∂(chaosApprox P W γ (t₀ + n * ℓ) ω)) atTop
        (𝓝 (∫ x, f x ∂(chaosMeasure P W γ ω))) := by
  refine ae_tendsto_integral_chaosApprox_chaosMeasure hW hp ha hK hf hfc hfK (fun i j hij => ?_)
    (by simpa using ht₀) (tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hℓ))
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  nlinarith

/-! ## The intensity: (b), (d), (e) -/

/-- **C.10.2 (b)** (`[0, ∞]` form): `E ∫ f dM_X = ∫ f` for `f ≥ 0` in `C_c`. -/
theorem lintegral_ofReal_integral_chaosMeasure (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q)
    {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    ∫⁻ ω, ENNReal.ofReal (∫ x, f x ∂(chaosMeasure P W γ ω)) ∂P = ENNReal.ofReal (∫ x, f x) := by
  have := hW.isProbabilityMeasure
  obtain ⟨C, hC⟩ := exists_abs_le_of_hasCompactSupport hf hfc
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  have hK : IsCompact (tsupport f) := hfc.isCompact
  have hδ := hp.δ_pos
  -- `ν^{a+1}(f)`, `a ∈ ℕ`
  set ν : ℕ → Ω → ℝ := fun a ω =>
    2 * δ * Real.exp (γ * ((a : ℝ) + 1)) * harmLim P W γ δ Q ((a : ℝ) + 1) f ω with hν
  have hapos : ∀ a : ℕ, (0 : ℝ) < (a : ℝ) + 1 := fun a => by positivity
  have hν0 : ∀ a ω, 0 ≤ ν a ω := fun a ω =>
    mul_nonneg (by positivity) (harmLim_nonneg γ hδ Q _ hf0 ω)
  -- monotonicity in `a`, a.s.
  have hconvN : ∀ a : ℕ, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => occ P W Q ((a : ℝ) + 1) n (harmonicH γ δ) f ω) atTop
      (𝓝 (harmLim P W γ δ Q ((a : ℝ) + 1) f ω)) := fun a =>
    ae_tendsto_harmLim hW hp (hapos a) hf.measurable hfi hC (s := fun n : ℕ => (n : ℝ)) Nat.mono_cast
      (by simp) tendsto_natCast_atTop_atTop
  have hmono : ∀ᵐ ω ∂P, Monotone fun a => ν a ω := by
    filter_upwards [ae_all_iff.2 hconvN] with ω hω
    refine monotone_nat_of_le_succ fun a => ?_
    refine le_of_tendsto_of_tendsto' ((hω a).const_mul _) ((hω (a + 1)).const_mul _) fun n => ?_
    exact two_mul_exp_mul_occ_mono hp (by push_cast; linarith) (Nat.cast_nonneg n) hfi hf0 ω
  -- `ν^{a+1}(f) = ∫ f dM_X` for all large `a`, a.s.
  have hev : ∀ᵐ ω ∂P, ∀ᶠ a : ℕ in atTop, ν a ω = ∫ x, f x ∂(chaosMeasure P W γ ω) := by
    filter_upwards [ae_eventually_mem_barrier hW hp, ae_all_iff.2 fun a : ℕ =>
      ae_integral_chaosMeasure_eq hW hp (hapos a) hK hf hfc subset_rfl] with ω hbar h10
    filter_upwards [hbar _ hK] with a ha
    exact (h10 a (barrier_mono (by linarith) subset_rfl ha)).symm
  have hsup : ∀ᵐ ω ∂P, ⨆ a, ENNReal.ofReal (ν a ω) = ENNReal.ofReal (∫ x, f x ∂(chaosMeasure P W γ ω)) := by
    filter_upwards [hmono, hev] with ω hm he
    obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 he
    refine le_antisymm (iSup_le fun a => ?_) (le_iSup_of_le a₀ (by rw [ha₀ a₀ le_rfl]))
    calc ENNReal.ofReal (ν a ω) ≤ ENNReal.ofReal (ν (max a a₀) ω) :=
          ENNReal.ofReal_le_ofReal (hm (le_max_left _ _))
      _ = _ := by rw [ha₀ _ (le_max_right _ _)]
  have hint : ∀ a : ℕ, ∫⁻ ω, ENNReal.ofReal (ν a ω) ∂P =
      ENNReal.ofReal ((1 - Real.exp (-(2 * δ * ((a : ℝ) + 1)))) * ∫ x, f x) := by
    intro a
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_harmLim hW hp (hapos a) hf.measurable hfi hC).const_mul _) (Eventually.of_forall (hν0 a))]
    congr 1
    rw [integral_const_mul, integral_harmLim hW hp (hapos a) hf.measurable hfi hC, ← mul_assoc,
      MinkowskiContent.Killed.two_mul_exp_mul_harmonicH γ hδ.ne']
  have hmeas : ∀ a, AEMeasurable (fun ω => ENNReal.ofReal (ν a ω)) P := fun a =>
    ((measurable_harmLim γ δ Q _ hf.measurable).const_mul _).ennreal_ofReal.aemeasurable
  have hint0 : 0 ≤ ∫ x, f x := integral_nonneg hf0
  calc ∫⁻ ω, ENNReal.ofReal (∫ x, f x ∂(chaosMeasure P W γ ω)) ∂P = ∫⁻ ω, ⨆ a, ENNReal.ofReal (ν a ω) ∂P :=
        lintegral_congr_ae (hsup.mono fun ω h => h.symm)
    _ = ⨆ a, ∫⁻ ω, ENNReal.ofReal (ν a ω) ∂P :=
        lintegral_iSup' hmeas (hmono.mono fun ω h => fun a b hab => ENNReal.ofReal_le_ofReal (h hab))
    _ = ⨆ a : ℕ, ENNReal.ofReal ((1 - Real.exp (-(2 * δ * ((a : ℝ) + 1)))) * ∫ x, f x) := by simp_rw [hint]
    _ = ENNReal.ofReal (∫ x, f x) := by
        refine iSup_eq_of_tendsto (fun a b hab => ENNReal.ofReal_le_ofReal ?_) ?_
        · have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
          have : Real.exp (-(2 * δ * ((b : ℝ) + 1))) ≤ Real.exp (-(2 * δ * ((a : ℝ) + 1))) :=
            Real.exp_le_exp.2 (by nlinarith)
          nlinarith
        · have h : Tendsto (fun a : ℕ => 2 * δ * ((a : ℝ) + 1)) atTop atTop :=
            (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
          have h1 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
          have h2 : Tendsto (fun a : ℕ => (1 - Real.exp (-(2 * δ * ((a : ℝ) + 1)))) * ∫ x, f x) atTop
              (𝓝 ((1 - 0) * ∫ x, f x)) := (tendsto_const_nhds.sub h1).mul_const _
          rw [sub_zero, one_mul] at h2
          exact (ENNReal.continuous_ofReal.tendsto _).comp h2

/-- **C.10.2 (b)** (real form): for `f ≥ 0` in `C_c`, `ω ↦ ∫ f dM_X` is integrable and `E ∫ f dM_X = ∫ f`. -/
theorem integral_integral_chaosMeasure (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q)
    {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    Integrable (fun ω => ∫ x, f x ∂(chaosMeasure P W γ ω)) P ∧
      ∫ ω, ∫ x, f x ∂(chaosMeasure P W γ ω) ∂P = ∫ x, f x := by
  have hm : Measurable fun ω => ∫ x, f x ∂(chaosMeasure P W γ ω) :=
    LBMHigherDim.measurable_integral_vagueLim (μs := fun k ω => chaosApprox P W γ k ω) (fun _ _ => inferInstance)
      (fun k _ hg _ => measurable_integral_chaosApprox γ k hg.measurable) hf hfc
  have h0 : ∀ ω, 0 ≤ ∫ x, f x ∂(chaosMeasure P W γ ω) := fun ω => integral_nonneg hf0
  have hl := lintegral_ofReal_integral_chaosMeasure hW hp hf hfc hf0
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0), hl]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hm.aestronglyMeasurable, hl,
      ENNReal.toReal_ofReal (integral_nonneg hf0)]

/-- **The intensity of `M_X` is Lebesgue measure** (C.10.2 (b)): `P.bind M_X = volume`. -/
theorem bind_chaosMeasure (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) :
    P.bind (chaosMeasure P W γ) = volume := by
  have := hW.isProbabilityMeasure
  have hκ : AEMeasurable (chaosMeasure P W γ) P := (measurable_chaosMeasure γ).aemeasurable
  have hball : ∀ n : ℕ, P.bind (chaosMeasure P W γ) (Metric.closedBall (0 : Rd d) n) < ∞ := by
    intro n
    rw [Measure.bind_apply Metric.isClosed_closedBall.measurableSet hκ]
    calc ∫⁻ ω, chaosMeasure P W γ ω (Metric.closedBall 0 n) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (∫ x, cutoffBall d n x ∂(chaosMeasure P W γ ω)) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [ofReal_integral_eq_lintegral_ofReal ((GMCTilings.continuous_cutoffBall n).integrable_of_hasCompactSupport
            (GMCTilings.hasCompactSupport_cutoffBall n)) (Eventually.of_forall (GMCTilings.cutoffBall_nonneg n)),
            ← lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Metric.closedBall (0 : Rd d) n
          · rw [indicator_of_mem hx, Pi.one_apply, GMCTilings.cutoffBall_eq_one hx, ENNReal.ofReal_one]
          · rw [indicator_of_notMem hx]; exact bot_le
      _ = ENNReal.ofReal (∫ x, cutoffBall d n x) :=
          lintegral_ofReal_integral_chaosMeasure hW hp (GMCTilings.continuous_cutoffBall n)
            (GMCTilings.hasCompactSupport_cutoffBall n) (GMCTilings.cutoffBall_nonneg n)
      _ < ∞ := ENNReal.ofReal_lt_top
  have : IsFiniteMeasureOnCompacts (P.bind (chaosMeasure P W γ)) := ⟨fun K hK => by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Rd d)
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact (measure_mono (hR.trans (Metric.closedBall_subset_closedBall hn))).trans_lt (hball n)⟩
  refine Measure.ext_of_integral_eq_on_compactlySupported_nnreal fun f => ?_
  have hfc : Continuous fun x => (f x : ℝ) := NNReal.continuous_coe.comp f.continuous
  have hfcs : HasCompactSupport fun x => (f x : ℝ) :=
    f.hasCompactSupport.comp_left (g := ((↑) : ℝ≥0 → ℝ)) NNReal.coe_zero
  have hf0 : ∀ x, 0 ≤ (f x : ℝ) := fun x => (f x).2
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hfc.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hfc.aestronglyMeasurable,
    Measure.lintegral_bind hκ hfc.measurable.ennreal_ofReal.aemeasurable]
  congr 1
  rw [← ofReal_integral_eq_lintegral_ofReal (hfc.integrable_of_hasCompactSupport hfcs) (Eventually.of_forall hf0),
    ← lintegral_ofReal_integral_chaosMeasure hW hp hfc hfcs hf0]
  refine lintegral_congr fun ω => ?_
  exact (ofReal_integral_eq_lintegral_ofReal (hfc.integrable_of_hasCompactSupport hfcs)
    (Eventually.of_forall hf0)).symm

/-- **C.10.2 (b)**: `E M_X(B) = |B|` for every Borel `B`. -/
theorem lintegral_chaosMeasure_apply (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q)
    {B : Set (Rd d)} (hB : MeasurableSet B) : ∫⁻ ω, chaosMeasure P W γ ω B ∂P = volume B := by
  rw [← Measure.bind_apply hB (measurable_chaosMeasure γ).aemeasurable, bind_chaosMeasure hW hp]

/-- **C.10.2 (b)**: `E ∫ g dM_X = ∫ g` for every Borel `g ≥ 0`. -/
theorem lintegral_lintegral_chaosMeasure (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q)
    {g : Rd d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ x, g x ∂(chaosMeasure P W γ ω) ∂P = ∫⁻ x, g x := by
  have hga : AEMeasurable g (P.bind (chaosMeasure P W γ)) := by
    rw [bind_chaosMeasure hW hp]; exact hg.aemeasurable
  rw [← Measure.lintegral_bind (measurable_chaosMeasure γ).aemeasurable hga, bind_chaosMeasure hW hp]

/-- **C.10.2 (d)**: every fixed Lebesgue-null Borel set is `M_X`-null a.s. -/
theorem ae_chaosMeasure_null (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {N : Set (Rd d)}
    (hN : MeasurableSet N) (h0 : volume N = 0) : ∀ᵐ ω ∂P, chaosMeasure P W γ ω N = 0 := by
  have h := lintegral_chaosMeasure_apply hW hp hN
  rw [h0] at h
  exact (lintegral_eq_zero_iff ((Measure.measurable_coe hN).comp (measurable_chaosMeasure γ))).1 h

/-- **C.10.2 (e)**: `P(∫ g dM_X > 0) > 0` for every Borel `g ≥ 0` with `∫ g > 0`. -/
theorem measure_lintegral_chaosMeasure_pos (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q)
    {g : Rd d → ℝ≥0∞} (hg : Measurable g) (hpos : 0 < ∫⁻ x, g x) :
    0 < P {ω | 0 < ∫⁻ x, g x ∂(chaosMeasure P W γ ω)} := by
  rw [pos_iff_ne_zero]
  intro h0
  have hae : (fun ω => ∫⁻ x, g x ∂(chaosMeasure P W γ ω)) =ᵐ[P] 0 := by
    rw [EventuallyEq, ae_iff]
    simpa [pos_iff_ne_zero] using h0
  have h := lintegral_lintegral_chaosMeasure hW hp hg (P := P)
  rw [lintegral_congr_ae hae] at h
  simp only [Pi.zero_apply, lintegral_zero] at h
  exact hpos.ne' h.symm

/-! ## Theorem 10.2, bundled -/

/-- **Theorem 10.2, subcritical form** (blueprint C.10.2 (a)–(e); the part-C anchor `theorem10_2_subcritical`
suggested by the blueprint): (a) a.s. `A_n → M_X` vaguely, `M_X` measurable (and locally finite for every `ω`);
(b) `E ∫ f dM_X = ∫ f` for `f ≥ 0` in `C_c`, `E M_X(B) = |B|`; (c) (10.5) on `E_a(K)`, and `A_{t₀+nℓ}(f) → ∫ f dM_X`
along every grid on `E_a(K)`; (d) Lebesgue-null Borel sets are `M_X`-null a.s.; (e) `P(∫ g dM_X > 0) > 0` for Borel
`g ≥ 0` with `∫ g > 0`. -/
theorem theorem10_2_subcritical (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) :
    (∀ᵐ ω ∂P, IsVagueLimitSeq (fun n : ℕ => chaosApprox P W γ n ω) (chaosMeasure P W γ ω)) ∧
    Measurable (chaosMeasure P W γ) ∧
    (∀ f : Rd d → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∫ ω, ∫ x, f x ∂(chaosMeasure P W γ ω) ∂P = ∫ x, f x) ∧
    (∀ B : Set (Rd d), MeasurableSet B → ∫⁻ ω, chaosMeasure P W γ ω B ∂P = volume B) ∧
    (∀ a : ℝ, 0 < a → ∀ K : Set (Rd d), IsCompact K → ∀ f : Rd d → ℝ, Continuous f → HasCompactSupport f →
      tsupport f ⊆ K → (∀ᵐ ω ∂P, ω ∈ barrier P W Q a K →
        ∫ x, f x ∂(chaosMeasure P W γ ω) = 2 * δ * Real.exp (γ * a) * harmLim P W γ δ Q a f ω) ∧
      ∀ t₀ ℓ : ℝ, 0 ≤ t₀ → 0 < ℓ → ∀ᵐ ω ∂P, ω ∈ barrier P W Q a K →
        Tendsto (fun n : ℕ => ∫ x, f x ∂(chaosApprox P W γ (t₀ + n * ℓ) ω)) atTop
          (𝓝 (∫ x, f x ∂(chaosMeasure P W γ ω)))) ∧
    (∀ N : Set (Rd d), MeasurableSet N → volume N = 0 → ∀ᵐ ω ∂P, chaosMeasure P W γ ω N = 0) ∧
    (∀ g : Rd d → ℝ≥0∞, Measurable g → 0 < ∫⁻ x, g x →
      0 < P {ω | 0 < ∫⁻ x, g x ∂(chaosMeasure P W γ ω)}) :=
  ⟨ae_isVagueLimitSeq_chaosMeasure hW hp, measurable_chaosMeasure γ,
    fun _ hf hfc hf0 => (integral_integral_chaosMeasure hW hp hf hfc hf0).2,
    fun _ hB => lintegral_chaosMeasure_apply hW hp hB,
    fun _ ha _ hK _ hf hfc hfK => ⟨ae_integral_chaosMeasure_eq hW hp ha hK hf hfc hfK,
      fun _ _ ht₀ hℓ => ae_tendsto_integral_chaosApprox_chaosMeasure_grid hW hp ha hK hf hfc hfK ht₀ hℓ⟩,
    fun _ hN h0 => ae_chaosMeasure_null hW hp hN h0,
    fun _ hg hpos => measure_lintegral_chaosMeasure_pos hW hp hg hpos⟩

end MinkowskiContent.Chaos
