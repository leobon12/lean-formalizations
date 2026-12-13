import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Martingale.Centering
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# P-CT: convergence of continuous-time martingales (`ext:mart-conv-L2`, `ext:mart-conv-nonneg`)

Packet P-MK-P-CT of `planning/PACKETS-MK.md` (blueprint CHAOS §4.5). Real-time martingale convergence, used by MK
l. 1393 (Lemma 10.1, `H^a_t(w)` as `t → ∞` through the reals) and l. 1477 (Theorem 10.2, additive martingale).

* `measure_exists_grid_lt_abs_le`: maximal inequality on a monotone time grid for a real-time submartingale,
  `μ(∃ k ≤ n, η < |X_{τ k} − X_{τ 0}|) ≤ 10 η⁻¹ E|X_{τ n} − X_{τ 0}|` (Doob decomposition on the grid, Mathlib
  `predictablePart`/`martingalePart`, plus Mathlib `maximal_ineq`).
* `measure_exists_ge_lt_abs_le`: the same over all real `t ≥ N` for right-continuous paths (dyadic grids).
* `ae_exists_tendsto_of_L1`: a right-continuous submartingale that is Cauchy in `L¹` at infinity converges a.s.
* `l1Cauchy_of_cross`: the `L¹`-Cauchy property from `E X_s² ≤ E X_s X_t` and `sup_t E X_t² < ∞`.
* `ae_tendsto_of_rightCont_martingale`: graph contract of `ext:mart-conv-L2` (right-continuous paths; a.s. and `L²`
  limit, closing identity `M_t = E[M_∞ | ℱ_t]`); **headline** `ae_tendsto_of_continuous_martingale`.
* `ae_tendsto_of_rightCont_nonneg_supermartingale`: graph contract of `ext:mart-conv-nonneg` (right-continuous
  nonnegative supermartingale; finite limit with `E M_∞ ≤ E M_0`; route: truncation `Y ∧ K` gives bounded
  submartingales, Markov plus dominated convergence for the truncation level, Fatou); companion
  `ae_tendsto_of_nonneg_martingale` (continuous paths).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalCase.Prob

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- The filtration `k ↦ ℱ (τ k)` along a monotone sequence of times. -/
def gridFiltration (ℱ : Filtration ℝ m0) {τ : ℕ → ℝ} (hτ : Monotone τ) : Filtration ℕ m0 where
  seq k := ℱ (τ k)
  mono' _ _ h := ℱ.mono (hτ h)
  le' k := ℱ.le (τ k)

theorem submartingale_grid [IsFiniteMeasure μ] {ℱ : Filtration ℝ m0} {X : ℝ → Ω → ℝ}
    (hX : Submartingale X ℱ μ) {τ : ℕ → ℝ} (hτ : Monotone τ) :
    Submartingale (fun k => X (τ k) - X (τ 0)) (gridFiltration ℱ hτ) μ := by
  have h1 : Submartingale (fun k => X (τ k)) (gridFiltration ℱ hτ) μ :=
    ⟨fun k => hX.1 (τ k), fun i j hij => hX.2.1 _ _ (hτ hij), fun k => hX.2.2 _⟩
  have h2 : Martingale (fun _ : ℕ => X (τ 0)) (gridFiltration ℱ hτ) μ :=
    martingale_const_fun _ _ (hX.1 (τ 0)) (hX.2.2 _)
  exact h1.sub_martingale h2

/-- Markov's inequality, `ENNReal` form for an a.e. nonnegative integrable function. -/
theorem measure_le_ofReal_integral_div {f : Ω → ℝ} (hf0 : 0 ≤ᵐ[μ] f) (hfi : Integrable f μ)
    {ε : ℝ} (hε : 0 < ε) : μ {ω | ε ≤ f ω} ≤ ENNReal.ofReal ((∫ ω, f ω ∂μ) / ε) := by
  have h := mul_meas_ge_le_lintegral₀ (μ := μ) hfi.1.aemeasurable.ennreal_ofReal (ENNReal.ofReal ε)
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hf0] at h
  have hs : {ω | ε ≤ f ω} ⊆ {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal (f ω)} := fun ω hω =>
    ENNReal.ofReal_le_ofReal hω
  rw [ENNReal.ofReal_div_of_pos hε, ENNReal.le_div_iff_mul_le (by simp [hε]) (by simp), mul_comm]
  exact (by gcongr : ENNReal.ofReal ε * μ {ω | ε ≤ f ω} ≤ _).trans h

/-- Doob's maximal inequality for `f⁺` of a martingale, with the bound `∫ |f n|`. -/
theorem measure_le_sup_pos_le {𝒢 : Filtration ℕ m0} [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hf : Submartingale f 𝒢 μ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    μ {ω | ε ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => (f k ω)⁺} ≤
      ENNReal.ofReal ((∫ ω, |f n ω| ∂μ) / ε) := by
  have hp := hf.pos
  have h := maximal_ineq (μ := μ) hp (fun k ω => by simp [posPart_nonneg]) (ε := ε.toNNReal) n
  rw [Real.coe_toNNReal _ hε.le] at h
  have hI : (∫ ω in {ω | ε ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun k => (f⁺) k ω}, (f⁺) n ω ∂μ) ≤ ∫ ω, |f n ω| ∂μ := by
    refine (setIntegral_le_integral (hp.integrable n) (ae_of_all _ fun ω => ?_)).trans ?_
    · simp [posPart_nonneg]
    · refine integral_mono (hp.integrable n) (hf.integrable n).abs fun ω => ?_
      simp only [Pi.posPart_apply]
      rw [posPart_def]; exact sup_le (le_abs_self _) (abs_nonneg _)
  have hset : {ω | ε ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => (f k ω)⁺}
      = {ω | ε ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => (f⁺) k ω} := rfl
  rw [hset, ENNReal.ofReal_div_of_pos hε, ENNReal.le_div_iff_mul_le (by simp [hε]) (by simp),
    mul_comm]
  exact h.trans (ENNReal.ofReal_le_ofReal hI)


/-- **Grid maximal inequality** for a real-time submartingale along a monotone sequence of times:
`μ(∃ k ≤ n, η < |X_{τ k} − X_{τ 0}|) ≤ 10 η⁻¹ E|X_{τ n} − X_{τ 0}|` (Doob decomposition on the grid plus Mathlib's
`maximal_ineq` for the positive and negative parts of the martingale part, Markov for the predictable part). -/
theorem measure_exists_grid_lt_abs_le [IsProbabilityMeasure μ] {ℱ : Filtration ℝ m0} {X : ℝ → Ω → ℝ}
    (hX : Submartingale X ℱ μ) {τ : ℕ → ℝ} (hτ : Monotone τ) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    μ {ω | ∃ k ≤ n, η < |X (τ k) ω - X (τ 0) ω|} ≤
      ENNReal.ofReal (10 * (∫ ω, |X (τ n) ω - X (τ 0) ω| ∂μ) / η) := by
  set 𝒢 := gridFiltration ℱ hτ
  set Y : ℕ → Ω → ℝ := fun k => X (τ k) - X (τ 0) with hYdef
  have hY : Submartingale Y 𝒢 μ := submartingale_grid hX hτ
  set A := predictablePart Y 𝒢 μ with hAdef
  set Mt := martingalePart Y 𝒢 μ with hMtdef
  have hMt : Martingale Mt 𝒢 μ := martingale_martingalePart hY.1 hY.2.2
  have hmono := hY.monotone_predictablePart
  have hnn := hY.predictablePart_nonneg
  have hdec : ∀ k ω, Y k ω = Mt k ω + A k ω := fun k ω => by simp [hMtdef, hAdef, martingalePart]
  have hAint : Integrable (A n) μ := by
    rw [hAdef, predictablePart]
    exact integrable_finsetSum' _ fun i _ => integrable_condExp
  have hMt0 : ∫ ω, Mt n ω ∂μ = 0 := by
    have h := hMt.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h
    rw [← h, hMtdef, martingalePart_zero]; simp [hYdef]
  have hYint : Integrable (Y n) μ := hY.2.2 n
  set I := ∫ ω, |Y n ω| ∂μ with hI
  have hAI : ∫ ω, A n ω ∂μ ≤ I := by
    have : ∫ ω, A n ω ∂μ = ∫ ω, Y n ω ∂μ := by
      have hsub : ∀ ω, A n ω = Y n ω - Mt n ω := fun ω => by rw [hdec n ω]; ring
      simp_rw [hsub]; rw [integral_sub hYint (hMt.integrable n), hMt0, sub_zero]
    rw [this]; exact integral_mono hYint hYint.abs fun ω => le_abs_self _
  have hAabs : ∫ ω, |A n ω| ∂μ = ∫ ω, A n ω ∂μ :=
    integral_congr_ae (hnn.mono fun ω h => abs_of_nonneg (h n))
  have hMI : ∫ ω, |Mt n ω| ∂μ ≤ 2 * I := by
    have hle : ∀ ω, |Mt n ω| ≤ |Y n ω| + |A n ω| := fun ω => by
      have : Mt n ω = Y n ω - A n ω := by rw [hdec n ω]; ring
      rw [this]; exact abs_sub _ _
    calc ∫ ω, |Mt n ω| ∂μ ≤ ∫ ω, (|Y n ω| + |A n ω|) ∂μ :=
          integral_mono (hMt.integrable n).abs (hYint.abs.add hAint.abs) hle
      _ = I + ∫ ω, A n ω ∂μ := by rw [integral_add hYint.abs hAint.abs, hAabs]
      _ ≤ 2 * I := by linarith
  have hε : (0 : ℝ) < η / 2 := by linarith
  set S1 := {ω | η / 2 ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    fun k => (Mt k ω)⁺}
  set S2 := {ω | η / 2 ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    fun k => ((-Mt) k ω)⁺}
  set S3 := {ω | η / 2 ≤ A n ω}
  have h1 : μ S1 ≤ ENNReal.ofReal (2 * I / (η / 2)) :=
    (measure_le_sup_pos_le hMt.submartingale hε n).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hMI hε.le))
  have h2 : μ S2 ≤ ENNReal.ofReal (2 * I / (η / 2)) := by
    refine (measure_le_sup_pos_le hMt.neg.submartingale hε n).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hε.le))
    simpa [abs_neg] using hMI
  have h3 : μ S3 ≤ ENNReal.ofReal (I / (η / 2)) :=
    (measure_le_ofReal_integral_div (hnn.mono fun ω h => h n) hAint hε).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hAI hε.le))
  have hsub : {ω | ∃ k ≤ n, η < |X (τ k) ω - X (τ 0) ω|} ≤ᵐ[μ] (S1 ∪ S2 ∪ S3 : Set Ω) := by
    filter_upwards [hmono, hnn] with ω hm hn
    rintro ⟨k, hk, hkη⟩
    change η < |Y k ω| at hkη
    have hAk : A k ω ≤ A n ω := hm hk
    have hkmem : k ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk)
    by_cases h3' : η / 2 ≤ A n ω
    · exact Or.inr h3'
    push Not at h3'
    have hY' : |Y k ω| ≤ |Mt k ω| + A n ω := by
      rw [hdec k ω]; calc |Mt k ω + A k ω| ≤ |Mt k ω| + |A k ω| := abs_add_le _ _
        _ = |Mt k ω| + A k ω := by rw [abs_of_nonneg (hn k)]
        _ ≤ _ := by linarith
    have hM : η / 2 < |Mt k ω| := by linarith
    rcases le_or_gt 0 (Mt k ω) with hpos | hneg
    · left; left
      show η / 2 ≤ _
      refine Finset.le_sup'_of_le _ hkmem ?_
      rw [posPart_eq_self.2 hpos]; rw [abs_of_nonneg hpos] at hM; exact hM.le
    · left; right
      show η / 2 ≤ _
      refine Finset.le_sup'_of_le _ hkmem ?_
      have : 0 ≤ (-Mt) k ω := by simp; linarith
      rw [posPart_eq_self.2 this]; rw [abs_of_neg hneg] at hM; simpa using hM.le
  calc μ {ω | ∃ k ≤ n, η < |X (τ k) ω - X (τ 0) ω|} ≤ μ (S1 ∪ S2 ∪ S3) := measure_mono_ae hsub
    _ ≤ μ S1 + μ S2 + μ S3 := (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ ENNReal.ofReal (2 * I / (η / 2)) + ENNReal.ofReal (2 * I / (η / 2)) +
        ENNReal.ofReal (I / (η / 2)) := add_le_add (add_le_add h1 h2) h3
    _ = ENNReal.ofReal (10 * I / η) := by
      have hI0 : 0 ≤ I := integral_nonneg fun ω => abs_nonneg _
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; field_simp; ring


/-- The dyadic grid of mesh `2⁻ᵐ` on `[N, N + m]`, as a monotone sequence of times. -/
def dyadicTime (N : ℝ) (m k : ℕ) : ℝ := N + ((min k (m * 2 ^ m) : ℕ) : ℝ) / 2 ^ m

theorem monotone_dyadicTime (N : ℝ) (m : ℕ) : Monotone (dyadicTime N m) := by
  intro i j hij
  unfold dyadicTime
  gcongr

@[simp] theorem dyadicTime_zero (N : ℝ) (m : ℕ) : dyadicTime N m 0 = N := by simp [dyadicTime]

theorem dyadicTime_succ_two_mul (N : ℝ) {m k : ℕ} (hk : k ≤ m * 2 ^ m) :
    dyadicTime N (m + 1) (2 * k) = dyadicTime N m k := by
  have h1 : min k (m * 2 ^ m) = k := min_eq_left hk
  have h2 : min (2 * k) ((m + 1) * 2 ^ (m + 1)) = 2 * k := by
    apply min_eq_left; rw [pow_succ]; nlinarith [Nat.one_le_two_pow (n := m)]
  simp only [dyadicTime, h1, h2]
  push_cast; rw [pow_succ]; field_simp

theorem le_dyadicTime (N : ℝ) (m k : ℕ) : N ≤ dyadicTime N m k := by
  unfold dyadicTime; have : (0 : ℝ) ≤ ((min k (m * 2 ^ m) : ℕ) : ℝ) / 2 ^ m := by positivity
  linarith

/-- For a right-continuous path, an exceedance at some real time `t ≥ N` is seen on a dyadic grid. -/
theorem exists_dyadic_of_rightCont {g : ℝ → ℝ} {N t η : ℝ} (hNt : N ≤ t)
    (hg : ContinuousWithinAt g (Ici t) t) (hgt : η < g t) :
    ∃ m k, k ≤ m * 2 ^ m ∧ η < g (dyadicTime N m k) := by
  have hev : ∀ᶠ s in 𝓝[≥] t, η < g s := hg.eventually (lt_mem_nhds hgt)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
  have hδ : 0 < u - t := sub_pos.2 hu
  obtain ⟨m1, hm1⟩ := exists_nat_ge (t - N + 1)
  obtain ⟨m2, hm2⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  set m := max m1 m2
  have hpos : (0 : ℝ) < 2 ^ m := by positivity
  have hmesh : 1 / (2 : ℝ) ^ m < u - t := by
    calc 1 / (2 : ℝ) ^ m = (1 / 2) ^ m := by rw [one_div_pow]
      _ ≤ (1 / 2) ^ m2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
      _ < u - t := hm2
  set k := ⌈(t - N) * 2 ^ m⌉₊
  have hk1 : (t - N) * 2 ^ m ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < (t - N) * 2 ^ m + 1 := Nat.ceil_lt_add_one (by nlinarith)
  have hm1' : t - N + 1 ≤ (m : ℝ) := hm1.trans (by exact_mod_cast le_max_left _ _)
  have hkm : k ≤ m * 2 ^ m := by
    have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have : (k : ℝ) ≤ (m : ℝ) * 2 ^ m := by nlinarith
    exact_mod_cast this
  refine ⟨m, k, hkm, hsub ⟨?_, ?_⟩⟩
  · simp only [dyadicTime, min_eq_left hkm]
    have : t - N ≤ (k : ℝ) / 2 ^ m := by rw [le_div_iff₀ hpos]; exact hk1
    linarith
  · simp only [dyadicTime, min_eq_left hkm]
    have : (k : ℝ) / 2 ^ m < t - N + 1 / 2 ^ m := by
      rw [div_lt_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']; exact hk2
    linarith

/-- **Real-time maximal inequality** for a right-continuous submartingale: if `E|X_t − X_N| ≤ δ` for all `t ≥ N`, then
`μ(∃ t ≥ N, η < |X_t − X_N|) ≤ 10 δ / η`. -/
theorem measure_exists_ge_lt_abs_le [IsProbabilityMeasure μ] {ℱ : Filtration ℝ m0}
    {X : ℝ → Ω → ℝ} (hX : Submartingale X ℱ μ)
    (hrc : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t) {N δ η : ℝ} (hη : 0 < η)
    (hδ : ∀ t, N ≤ t → ∫ ω, |X t ω - X N ω| ∂μ ≤ δ) :
    μ {ω | ∃ t, N ≤ t ∧ η < |X t ω - X N ω|} ≤ ENNReal.ofReal (10 * δ / η) := by
  set E : ℕ → Set Ω := fun m =>
    {ω | ∃ k ≤ m * 2 ^ m, η < |X (dyadicTime N m k) ω - X (dyadicTime N m 0) ω|}
  have hE : ∀ m, μ (E m) ≤ ENNReal.ofReal (10 * δ / η) := fun m =>
    (measure_exists_grid_lt_abs_le hX (monotone_dyadicTime N m) hη (m * 2 ^ m)).trans
      (ENNReal.ofReal_le_ofReal (by
        rw [dyadicTime_zero]
        gcongr
        exact hδ _ (le_dyadicTime N m _)))
  have hmono : Monotone E := by
    refine monotone_nat_of_le_succ fun m ω hω => ?_
    obtain ⟨k, hk, hkη⟩ := hω
    refine ⟨2 * k, ?_, ?_⟩
    · rw [pow_succ]; nlinarith [Nat.one_le_two_pow (n := m)]
    · rw [dyadicTime_succ_two_mul N hk]; simpa using hkη
  have hsub : {ω | ∃ t, N ≤ t ∧ η < |X t ω - X N ω|} ⊆ ⋃ m, E m := by
    rintro ω ⟨t, hNt, ht⟩
    obtain ⟨m, k, hk, hkη⟩ := exists_dyadic_of_rightCont (g := fun s => |X s ω - X N ω|) hNt
      (((hrc ω t).sub continuousWithinAt_const).abs) ht
    exact mem_iUnion.2 ⟨m, k, hk, by simpa using hkη⟩
  calc _ ≤ μ (⋃ m, E m) := measure_mono hsub
    _ = ⨆ m, μ (E m) := hmono.measure_iUnion
    _ ≤ _ := iSup_le hE

/-- **Almost-sure convergence** of a right-continuous submartingale which is Cauchy in `L¹` at infinity in the weak
form `∀ ε > 0, ∃ N, ∀ t ≥ N, E|X_t − X_N| ≤ ε`. -/
theorem ae_exists_tendsto_of_L1 [IsProbabilityMeasure μ] {ℱ : Filtration ℝ m0}
    {X : ℝ → Ω → ℝ} (hX : Submartingale X ℱ μ)
    (hrc : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t)
    (hcau : ∀ ε > 0, ∃ N : ℝ, ∀ t, N ≤ t → ∫ ω, |X t ω - X N ω| ∂μ ≤ ε) :
    ∀ᵐ ω ∂μ, ∃ ℓ, Tendsto (fun t => X t ω) atTop (𝓝 ℓ) := by
  have hbad : ∀ j : ℕ,
      μ {ω | ∀ N : ℝ, ∃ t, N ≤ t ∧ 1 / ((j : ℝ) + 1) < |X t ω - X N ω|} = 0 := by
    intro j
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    obtain ⟨N, hN⟩ := hcau (ε / (10 * ((j : ℝ) + 1))) (by positivity)
    calc μ {ω | ∀ N : ℝ, ∃ t, N ≤ t ∧ 1 / ((j : ℝ) + 1) < |X t ω - X N ω|}
          ≤ μ {ω | ∃ t, N ≤ t ∧ 1 / ((j : ℝ) + 1) < |X t ω - X N ω|} :=
          measure_mono fun ω hω => hω N
      _ ≤ ENNReal.ofReal (10 * (ε / (10 * ((j : ℝ) + 1))) / (1 / ((j : ℝ) + 1))) :=
          measure_exists_ge_lt_abs_le hX hrc hj hN
      _ = 0 + ε := by
          rw [zero_add]
          have : 10 * ((ε : ℝ) / (10 * ((j : ℝ) + 1))) / (1 / ((j : ℝ) + 1)) = ε := by
            field_simp
          rw [this, ENNReal.ofReal_coe_nnreal]
  have hae : ∀ᵐ ω ∂μ, ∀ j : ℕ,
      ω ∉ {ω | ∀ N : ℝ, ∃ t, N ≤ t ∧ 1 / ((j : ℝ) + 1) < |X t ω - X N ω|} :=
    ae_all_iff.2 fun j => measure_eq_zero_iff_ae_notMem.1 (hbad j)
  filter_upwards [hae] with ω hω
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  have := hω j
  simp only [not_forall, not_exists, not_and, not_lt] at this
  obtain ⟨N, hN⟩ := this
  exact ⟨N, fun t ht => by rw [Real.dist_eq]; exact (hN t ht).trans_lt hj⟩


/-! ### `L²` bookkeeping -/

theorem eLpNorm_two_eq_sqrt {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (√(∫ ω, f ω ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  congr 1
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_eq_rpow, one_div]

theorem integral_abs_le_sqrt [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω, |f ω| ∂μ ≤ √(∫ ω, f ω ^ 2 ∂μ) := by
  have hv := variance_nonneg |f| μ
  rw [variance_eq_sub hf.abs] at hv
  have : |f| ^ 2 = fun ω => f ω ^ 2 := funext fun ω => by simp [sq_abs]
  rw [this] at hv
  change 0 ≤ (∫ ω, f ω ^ 2 ∂μ) - (∫ ω, |f ω| ∂μ) ^ 2 at hv
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

/-- `E(X_t − X_s)² ≤ E X_t² − E X_s²` from the cross inequality `E X_s² ≤ E X_s X_t` (equality for martingales;
inequality for nonnegative submartingales). -/
theorem integral_sub_sq_le {X : ℝ → Ω → ℝ} (hL2 : ∀ t, MemLp (X t) 2 μ) {s t : ℝ}
    (hcross : ∫ ω, X s ω ^ 2 ∂μ ≤ ∫ ω, X s ω * X t ω ∂μ) :
    ∫ ω, (X t ω - X s ω) ^ 2 ∂μ ≤ ∫ ω, X t ω ^ 2 ∂μ - ∫ ω, X s ω ^ 2 ∂μ := by
  have hst : Integrable (fun ω => X s ω * X t ω) μ := (hL2 s).integrable_mul (hL2 t)
  have h1 := (hL2 t).integrable_sq
  have h2 := (hL2 s).integrable_sq
  have : (fun ω => (X t ω - X s ω) ^ 2) =
      fun ω => X t ω ^ 2 - 2 * (X s ω * X t ω) + X s ω ^ 2 := funext fun ω => by ring
  have e1 : ∫ ω, X t ω ^ 2 - 2 * (X s ω * X t ω) + X s ω ^ 2 ∂μ =
      ∫ ω, X t ω ^ 2 - 2 * (X s ω * X t ω) ∂μ + ∫ ω, X s ω ^ 2 ∂μ :=
    integral_add (h1.sub (hst.const_mul 2)) h2
  have e2 : ∫ ω, X t ω ^ 2 - 2 * (X s ω * X t ω) ∂μ =
      ∫ ω, X t ω ^ 2 ∂μ - ∫ ω, 2 * (X s ω * X t ω) ∂μ := integral_sub h1 (hst.const_mul 2)
  rw [this, e1, e2, integral_const_mul]
  linarith

/-- The `L¹`-Cauchy property at infinity from the cross inequality and a uniform `L²` bound. -/
theorem l1Cauchy_of_cross [IsProbabilityMeasure μ] {X : ℝ → Ω → ℝ} (hL2 : ∀ t, MemLp (X t) 2 μ)
    (hcross : ∀ s t, s ≤ t → ∫ ω, X s ω ^ 2 ∂μ ≤ ∫ ω, X s ω * X t ω ∂μ) {C : ℝ}
    (hC : ∀ t, ∫ ω, X t ω ^ 2 ∂μ ≤ C) :
    Monotone (fun t => ∫ ω, X t ω ^ 2 ∂μ) ∧
      Tendsto (fun t => ∫ ω, X t ω ^ 2 ∂μ) atTop (𝓝 (⨆ u, ∫ ω, X u ω ^ 2 ∂μ)) ∧
      (∀ s t, s ≤ t → ∫ ω, (X t ω - X s ω) ^ 2 ∂μ ≤ (⨆ u, ∫ ω, X u ω ^ 2 ∂μ) - ∫ ω, X s ω ^ 2 ∂μ) ∧
      ∀ ε > 0, ∃ N : ℝ, ∀ t, N ≤ t → ∫ ω, |X t ω - X N ω| ∂μ ≤ ε := by
  set a : ℝ → ℝ := fun t => ∫ ω, X t ω ^ 2 ∂μ with ha
  have hmono : Monotone a := fun s t hst => by
    have h := integral_sub_sq_le hL2 (hcross s t hst)
    have h0 : 0 ≤ ∫ ω, (X t ω - X s ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    simp only [ha]; linarith
  have hbdd : BddAbove (range a) := ⟨C, by rintro _ ⟨t, rfl⟩; exact hC t⟩
  have htend : Tendsto a atTop (𝓝 (⨆ u, a u)) := tendsto_atTop_ciSup hmono hbdd
  have hinc : ∀ s t, s ≤ t → ∫ ω, (X t ω - X s ω) ^ 2 ∂μ ≤ (⨆ u, a u) - a s := fun s t hst =>
    (integral_sub_sq_le hL2 (hcross s t hst)).trans (by
      have := le_ciSup hbdd t; simp only [ha] at this ⊢; linarith)
  refine ⟨hmono, htend, hinc, fun ε hε => ?_⟩
  have hev : ∀ᶠ s in atTop, (⨆ u, a u) - ε ^ 2 < a s :=
    htend.eventually (lt_mem_nhds (by nlinarith))
  obtain ⟨N, hN⟩ := hev.exists
  refine ⟨N, fun t hNt => ?_⟩
  refine (integral_abs_le_sqrt ((hL2 t).sub (hL2 N))).trans ?_
  rw [Real.sqrt_le_left hε.le]
  exact (hinc N t hNt).trans (by linarith)

/-- `E X_s X_t = E X_s²` for an `L²` martingale (`s ≤ t`). -/
theorem integral_mul_eq_of_martingale [IsFiniteMeasure μ] {ℱ : Filtration ℝ m0} {M : ℝ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (hL2 : ∀ t, MemLp (M t) 2 μ) {s t : ℝ} (hst : s ≤ t) :
    ∫ ω, M s ω * M t ω ∂μ = ∫ ω, M s ω ^ 2 ∂μ := by
  have hint : Integrable (M s * M t) μ := (hL2 s).integrable_mul (hL2 t)
  rw [← integral_condExp (ℱ.le s) (f := fun ω => M s ω * M t ω)]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (hM.1 s) hint (hM.integrable t),
    hM.2 s t hst] with ω h1 h2
  simp only [Pi.mul_apply] at h1
  rw [show (fun ω => M s ω * M t ω) = M s * M t from rfl, h1, h2, sq]

/-- `E X_s² ≤ E X_s X_t` for a nonnegative `L²` submartingale (`s ≤ t`). -/
theorem integral_sq_le_mul_of_submartingale [IsFiniteMeasure μ] {ℱ : Filtration ℝ m0}
    {X : ℝ → Ω → ℝ} (hX : Submartingale X ℱ μ) (hL2 : ∀ t, MemLp (X t) 2 μ)
    (hnn : ∀ t ω, 0 ≤ X t ω) {s t : ℝ} (hst : s ≤ t) :
    ∫ ω, X s ω ^ 2 ∂μ ≤ ∫ ω, X s ω * X t ω ∂μ := by
  have hint : Integrable (X s * X t) μ := (hL2 s).integrable_mul (hL2 t)
  rw [← integral_condExp (ℱ.le s) (f := fun ω => X s ω * X t ω)]
  refine integral_mono_ae (hL2 s).integrable_sq integrable_condExp ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (hX.1 s) hint (hX.integrable t),
    hX.2.1 s t hst] with ω h1 h2
  rw [show (fun ω => X s ω * X t ω) = X s * X t from rfl, h1]
  simp only [Pi.mul_apply, sq]
  exact mul_le_mul_of_nonneg_left h2 (hnn s ω)


/-! ### `L²`-bounded martingales -/

/-- **`ext:mart-conv-L2`, full graph contract** (right-continuous paths): an `L²`-bounded right-continuous martingale
converges almost surely and in `L²` to some `M' ∈ L²`, and `M_t = E[M' | ℱ_t]` for every `t`. -/
theorem ae_tendsto_of_rightCont_martingale {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ m0} {M : ℝ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (hrc : ∀ ω t, ContinuousWithinAt (fun s => M s ω) (Ici t) t) (hL2 : ∀ t, MemLp (M t) 2 μ)
    {C : ℝ} (hC : ∀ t, ∫ ω, M t ω ^ 2 ∂μ ≤ C) :
    ∃ M' : Ω → ℝ, MemLp M' 2 μ ∧ (∀ᵐ ω ∂μ, Tendsto (fun t => M t ω) atTop (𝓝 (M' ω))) ∧
      Tendsto (fun t => eLpNorm (M t - M') 2 μ) atTop (𝓝 0) ∧
      ∀ t, M t =ᵐ[μ] μ[M' | ℱ t] := by
  obtain ⟨-, htend, hinc, hcau⟩ := l1Cauchy_of_cross hL2
    (fun s t hst => (integral_mul_eq_of_martingale hM hL2 hst).ge) hC
  set a : ℝ → ℝ := fun t => ∫ ω, M t ω ^ 2 ∂μ
  set L := ⨆ u, a u
  have hconv := ae_exists_tendsto_of_L1 hM.submartingale hrc hcau
  obtain ⟨M', hM'⟩ : ∃ M' : Ω → ℝ, M' = fun ω => limUnder atTop (fun t => M t ω) := ⟨_, rfl⟩
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun t => M t ω) atTop (𝓝 (M' ω)) :=
    hconv.mono fun ω h => by rw [hM']; exact tendsto_nhds_limUnder h
  have hseq : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => M n ω) atTop (𝓝 (M' ω)) :=
    hlim.mono fun ω h => h.comp tendsto_natCast_atTop_atTop
  have hM'm : AEStronglyMeasurable M' μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ => (hL2 n).1) hseq
  -- `L²` distance to the limit
  have hdist : ∀ t, eLpNorm (M t - M') 2 μ ≤ ENNReal.ofReal (√(L - a t)) := by
    intro t
    have hfat := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (fun n : ℕ => ((hL2 t).sub (hL2 n)).1)
      (M t - M') (hseq.mono fun ω h => (tendsto_const_nhds (x := M t ω)).sub h)
    refine hfat.trans (liminf_le_of_frequently_le' ?_)
    obtain ⟨n0, hn0⟩ := exists_nat_ge t
    refine (eventually_atTop.2 ⟨n0, fun n hn => ?_⟩).frequently
    rw [eLpNorm_sub_comm, eLpNorm_two_eq_sqrt ((hL2 n).sub (hL2 t))]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hinc t n (hn0.trans (by exact_mod_cast hn))))
  have hzero : Tendsto (fun t => ENNReal.ofReal (√(L - a t))) atTop (𝓝 0) := by
    have : Tendsto (fun t => √(L - a t)) atTop (𝓝 (√(L - L))) :=
      (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub htend)
    simpa using ENNReal.tendsto_ofReal this
  have hL2conv : Tendsto (fun t => eLpNorm (M t - M') 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero (fun _ => zero_le) hdist
  have hM'L2 : MemLp M' 2 μ := by
    have h0 : MemLp (M 0 - M') 2 μ :=
      ⟨(hL2 0).1.sub hM'm, (hdist 0).trans_lt ENNReal.ofReal_lt_top⟩
    simpa using (hL2 0).sub h0
  refine ⟨M', hM'L2, hlim, hL2conv, fun t => ?_⟩
  -- the closing identity `M_t = E[M' | ℱ_t]`
  have hle : ∀ s, t ≤ s → eLpNorm (μ[M' | ℱ t] - M t) 2 μ ≤ eLpNorm (M s - M') 2 μ := by
    intro s hts
    have h1 : μ[M' | ℱ t] - M t =ᵐ[μ] μ[M' - M s | ℱ t] := by
      filter_upwards [condExp_sub (hM'L2.integrable one_le_two) (hM.integrable s) (ℱ t),
        hM.2 t s hts] with ω h1 h2
      simp only [Pi.sub_apply] at h1 ⊢; rw [h1, h2]
    rw [eLpNorm_congr_ae h1, eLpNorm_sub_comm (M s)]
    exact eLpNorm_condExp_le_eLpNorm _ one_le_two
  have h0 : eLpNorm (μ[M' | ℱ t] - M t) 2 μ = 0 := by
    refine le_antisymm ?_ zero_le
    exact ge_of_tendsto hL2conv (eventually_atTop.2 ⟨t, fun s hs => hle s hs⟩)
  have hae := (eLpNorm_eq_zero_iff ((integrable_condExp (m := ℱ t) (f := M')).1.sub
    (hL2 t).1) two_ne_zero).1 h0
  filter_upwards [hae] with ω hω
  simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hω
  exact hω.symm

/-- **P-CT headline** (`ext:mart-conv-L2`; `ext:mart-conv-nonneg` is its companion `ae_tendsto_of_nonneg_martingale`). -/
theorem ae_tendsto_of_continuous_martingale {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ m0} {M : ℝ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (hc : ∀ ω, Continuous fun t => M t ω) (hL2 : ∀ t, MemLp (M t) 2 μ) {C : ℝ}
    (hC : ∀ t, ∫ ω, M t ω ^ 2 ∂μ ≤ C) :
    ∃ M' : Ω → ℝ, MemLp M' 2 μ ∧ (∀ᵐ ω ∂μ, Tendsto (fun t => M t ω) atTop (𝓝 (M' ω))) ∧
      Tendsto (fun t => eLpNorm (M t - M') 2 μ) atTop (𝓝 0) := by
  obtain ⟨M', h1, h2, h3, -⟩ := ae_tendsto_of_rightCont_martingale hM
    (fun ω t => (hc ω).continuousAt.continuousWithinAt) hL2 hC
  exact ⟨M', h1, h2, h3⟩


/-! ### Nonnegative supermartingales -/

/-- `E Y_t ≤ E Y_0` for a supermartingale (`0 ≤ t`). -/
theorem integral_le_integral_zero_of_supermartingale [IsFiniteMeasure μ] {ℱ : Filtration ℝ m0}
    {Y : ℝ → Ω → ℝ} (hY : Supermartingale Y ℱ μ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Y t ω ∂μ ≤ ∫ ω, Y 0 ω ∂μ := by
  have h := hY.setIntegral_le ht (MeasurableSet.univ (m := ℱ 0))
  simpa only [setIntegral_univ] using h

/-- Truncations of a nonnegative right-continuous supermartingale converge almost surely. -/
theorem ae_exists_tendsto_min_of_supermartingale [IsProbabilityMeasure μ] {ℱ : Filtration ℝ m0}
    {Y : ℝ → Ω → ℝ} (hY : Supermartingale Y ℱ μ) (hnn : ∀ t ω, 0 ≤ Y t ω)
    (hrc : ∀ ω t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t) {K : ℝ} (hK : 0 < K) :
    ∀ᵐ ω ∂μ, ∃ ℓ, Tendsto (fun t => min (Y t ω) K) atTop (𝓝 ℓ) := by
  set Z : ℝ → Ω → ℝ := ((-Y) ⊔ fun _ _ => -K) + fun _ _ => K with hZdef
  have hZ : Submartingale Z ℱ μ :=
    (hY.neg.sup (martingale_const ℱ μ (-K)).submartingale).add_martingale
      (martingale_const ℱ μ K)
  have hZapp : ∀ t ω, Z t ω = K - min (Y t ω) K := fun t ω => by
    simp only [hZdef, Pi.add_apply, Pi.sup_apply, Pi.neg_apply]
    rw [max_neg_neg]; ring
  have hZnn : ∀ t ω, 0 ≤ Z t ω := fun t ω => by rw [hZapp]; linarith [min_le_right (Y t ω) K]
  have hZle : ∀ t ω, Z t ω ≤ K := fun t ω => by
    rw [hZapp]; linarith [le_min (hnn t ω) hK.le]
  have hL2 : ∀ t, MemLp (Z t) 2 μ := fun t =>
    MemLp.of_bound (hZ.integrable t).1 K (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hZnn t ω)]; exact hZle t ω)
  have hC : ∀ t, ∫ ω, Z t ω ^ 2 ∂μ ≤ K ^ 2 := fun t => by
    calc ∫ ω, Z t ω ^ 2 ∂μ ≤ ∫ _ω, K ^ 2 ∂μ :=
          integral_mono (hL2 t).integrable_sq (integrable_const _) fun ω => by
            have := hZnn t ω; have := hZle t ω; nlinarith
      _ = K ^ 2 := by simp
  obtain ⟨-, -, -, hcau⟩ := l1Cauchy_of_cross hL2
    (fun s t hst => integral_sq_le_mul_of_submartingale hZ hL2 hZnn hst) hC
  have hZrc : ∀ ω t, ContinuousWithinAt (fun s => Z s ω) (Ici t) t := fun ω t => by
    have : (fun s => Z s ω) = fun s => K - min (Y s ω) K := funext fun s => hZapp s ω
    rw [this]; exact continuousWithinAt_const.sub ((hrc ω t).min continuousWithinAt_const)
  filter_upwards [ae_exists_tendsto_of_L1 hZ hZrc hcau] with ω ⟨ℓ, hℓ⟩
  refine ⟨K - ℓ, ?_⟩
  have := (tendsto_const_nhds (x := K)).sub hℓ
  refine this.congr fun t => ?_
  simp only [hZapp]; ring

/-- **`ext:mart-conv-nonneg`, full graph contract** (right-continuous paths): a nonnegative right-continuous
supermartingale converges almost surely to a finite (integrable, nonnegative) limit `Y'` with `E Y' ≤ E Y_0`. -/
theorem ae_tendsto_of_rightCont_nonneg_supermartingale {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ m0} {Y : ℝ → Ω → ℝ}
    (hY : Supermartingale Y ℱ μ) (hnn : ∀ t ω, 0 ≤ Y t ω)
    (hrc : ∀ ω t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t) :
    ∃ Y' : Ω → ℝ, Integrable Y' μ ∧ (∀ ω, 0 ≤ Y' ω) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t => Y t ω) atTop (𝓝 (Y' ω))) ∧ ∫ ω, Y' ω ∂μ ≤ ∫ ω, Y 0 ω ∂μ := by
  have hY0 : 0 ≤ ∫ ω, Y 0 ω ∂μ := integral_nonneg fun ω => hnn 0 ω
  -- truncated limits and their expectations
  have htr : ∀ c : ℕ, ∀ᵐ ω ∂μ, Tendsto (fun t => min (Y t ω) ((c : ℝ) + 1)) atTop
      (𝓝 (limUnder atTop fun t => min (Y t ω) ((c : ℝ) + 1))) := fun c =>
    (ae_exists_tendsto_min_of_supermartingale hY hnn hrc (by positivity)).mono
      fun ω h => tendsto_nhds_limUnder h
  have hmark : ∀ c : ℕ, μ {ω | (c : ℝ) + 1 ≤ limUnder atTop fun t => min (Y t ω) ((c : ℝ) + 1)}
      ≤ ENNReal.ofReal ((∫ ω, Y 0 ω ∂μ) / ((c : ℝ) + 1)) := by
    intro c
    set K : ℝ := (c : ℝ) + 1
    have hK : 0 < K := by positivity
    set ℓ : Ω → ℝ := fun ω => limUnder atTop fun t => min (Y t ω) K
    have hseq : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => min (Y n ω) K) atTop (𝓝 (ℓ ω)) :=
      (htr c).mono fun ω h => h.comp tendsto_natCast_atTop_atTop
    have hFm : ∀ n : ℕ, AEStronglyMeasurable (fun ω => min (Y n ω) K) μ := fun n =>
      (hY.integrable n).1.inf aestronglyMeasurable_const
    have hℓm : AEStronglyMeasurable ℓ μ := aestronglyMeasurable_of_tendsto_ae atTop hFm hseq
    have hℓnn : 0 ≤ᵐ[μ] ℓ := hseq.mono fun ω h =>
      ge_of_tendsto' h fun n => le_min (hnn _ ω) hK.le
    have hdom := tendsto_integral_of_dominated_convergence (fun _ => K) hFm (integrable_const K)
      (fun n => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hnn _ ω) hK.le)]; exact min_le_right _ _)
      hseq
    have hℓY : ∫ ω, ℓ ω ∂μ ≤ ∫ ω, Y 0 ω ∂μ := le_of_tendsto' hdom fun n =>
      ((integral_mono ((hY.integrable n).inf (integrable_const K)) (hY.integrable n)
        fun ω => min_le_left _ _).trans
        (integral_le_integral_zero_of_supermartingale hY (Nat.cast_nonneg n)))
    exact (measure_le_ofReal_integral_div hℓnn
        (Integrable.mono' (integrable_const K) hℓm (hseq.mono fun ω h => by
          rw [Real.norm_eq_abs]
          refine abs_le.2 ⟨?_, ?_⟩
          · exact (neg_nonpos.2 hK.le).trans (ge_of_tendsto' h fun n => le_min (hnn _ ω) hK.le)
          · exact le_of_tendsto' h fun n => min_le_right _ _)) hK).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hℓY hK.le))
  -- the bad set where every truncated limit sits at its truncation level is null
  have hbad : μ {ω | ∀ c : ℕ, (c : ℝ) + 1 ≤ limUnder atTop fun t => min (Y t ω) ((c : ℝ) + 1)} = 0 := by
    refine le_antisymm ?_ zero_le
    have hlim : Tendsto (fun c : ℕ => ENNReal.ofReal ((∫ ω, Y 0 ω ∂μ) / ((c : ℝ) + 1))) atTop
        (𝓝 0) := by
      have : Tendsto (fun c : ℕ => (∫ ω, Y 0 ω ∂μ) / ((c : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := ∫ ω, Y 0 ω ∂μ)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa using ENNReal.tendsto_ofReal this
    have hsub : ∀ c : ℕ,
        {ω | ∀ c : ℕ, (c : ℝ) + 1 ≤ limUnder atTop fun t => min (Y t ω) ((c : ℝ) + 1)} ⊆
          {ω | (c : ℝ) + 1 ≤ limUnder atTop fun t => min (Y t ω) ((c : ℝ) + 1)} :=
      fun c ω hω => hω c
    exact ge_of_tendsto hlim (Eventually.of_forall fun c =>
      (measure_mono (hsub c)).trans (hmark c))
  have hconv : ∀ᵐ ω ∂μ, ∃ ℓ, Tendsto (fun t => Y t ω) atTop (𝓝 ℓ) := by
    filter_upwards [ae_all_iff.2 htr, measure_eq_zero_iff_ae_notMem.1 hbad] with ω hω hnot
    simp only [not_forall, not_le] at hnot
    obtain ⟨c, hc⟩ := hnot
    refine ⟨_, (hω c).congr' ?_⟩
    have hev : ∀ᶠ t in atTop, min (Y t ω) ((c : ℝ) + 1) < (c : ℝ) + 1 :=
      (hω c).eventually (gt_mem_nhds hc)
    filter_upwards [hev] with t ht
    exact min_eq_left (le_of_lt (lt_of_not_ge fun h => (min_eq_right h ▸ ht).false))
  -- the limit
  obtain ⟨Y', hY'⟩ : ∃ Y' : Ω → ℝ, Y' = fun ω => max (limUnder atTop fun t => Y t ω) 0 :=
    ⟨_, rfl⟩
  have hY'nn : ∀ ω, 0 ≤ Y' ω := fun ω => by rw [hY']; exact le_max_right _ _
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun t => Y t ω) atTop (𝓝 (Y' ω)) := by
    filter_upwards [hconv] with ω hω
    have h := tendsto_nhds_limUnder hω
    have h0 : 0 ≤ limUnder atTop (fun t => Y t ω) := ge_of_tendsto' h fun t => hnn t ω
    rw [hY']; simp only [max_eq_left h0]; exact h
  have hseq : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => Y n ω) atTop (𝓝 (Y' ω)) :=
    hlim.mono fun ω h => h.comp tendsto_natCast_atTop_atTop
  have hY'm : AEStronglyMeasurable Y' μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ => (hY.integrable n).1) hseq
  -- Fatou
  have hfatou : ∫⁻ ω, ENNReal.ofReal (Y' ω) ∂μ ≤ ENNReal.ofReal (∫ ω, Y 0 ω ∂μ) := by
    have hle := lintegral_liminf_le' (μ := μ) (u := atTop)
      (fun n : ℕ => (hY.integrable n).1.aemeasurable.ennreal_ofReal)
    have hcongr : ∫⁻ ω, ENNReal.ofReal (Y' ω) ∂μ =
        ∫⁻ ω, liminf (fun n : ℕ => ENNReal.ofReal (Y n ω)) atTop ∂μ :=
      lintegral_congr_ae (hseq.mono fun ω h => (ENNReal.tendsto_ofReal h).liminf_eq.symm)
    rw [hcongr]
    refine hle.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_))
    rw [← ofReal_integral_eq_lintegral_ofReal (hY.integrable n)
      (ae_of_all _ fun ω => hnn _ ω)]
    exact ENNReal.ofReal_le_ofReal
      (integral_le_integral_zero_of_supermartingale hY (Nat.cast_nonneg n))
  have hY'0 : 0 ≤ᵐ[μ] Y' := ae_of_all _ hY'nn
  have hint : Integrable Y' μ :=
    ⟨hY'm, (hasFiniteIntegral_iff_ofReal hY'0).2 (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨Y', hint, hY'nn, hlim, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hY'0 hY'm]
  calc (∫⁻ ω, ENNReal.ofReal (Y' ω) ∂μ).toReal ≤ (ENNReal.ofReal (∫ ω, Y 0 ω ∂μ)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
    _ = ∫ ω, Y 0 ω ∂μ := ENNReal.toReal_ofReal hY0

/-- **`ext:mart-conv-nonneg`** (P-CT companion; continuous paths): a nonnegative continuous supermartingale (in
particular a nonnegative continuous martingale) converges almost surely to a finite limit `Y'` with `E Y' ≤ E Y_0`. -/
theorem ae_tendsto_of_nonneg_martingale {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ m0} {Y : ℝ → Ω → ℝ} (hY : Supermartingale Y ℱ μ)
    (hnn : ∀ t ω, 0 ≤ Y t ω) (hc : ∀ ω, Continuous fun t => Y t ω) :
    ∃ Y' : Ω → ℝ, Integrable Y' μ ∧ (∀ ω, 0 ≤ Y' ω) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t => Y t ω) atTop (𝓝 (Y' ω))) ∧ ∫ ω, Y' ω ∂μ ≤ ∫ ω, Y 0 ω ∂μ :=
  ae_tendsto_of_rightCont_nonneg_supermartingale hY hnn
    fun ω _ => (hc ω).continuousAt.continuousWithinAt

end CriticalCase.Prob
