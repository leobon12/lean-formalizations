import ConformalDimension.Radial.AnchorsDecomp

/-!
# Lemma B7.1 and Corollary B7.2 (adaptive radial anchors)

Blueprint B, §B7. Let `S₀ ≤ S₁ ≤ … ≤ S_{N−1}` be finite stopping times of the forward filtration
`𝔊_t = σ(𝔉₀, w|_{[0,t]})` (`fwdFilt d`) under `P_*`, with `S_{n+1} − S_n ≥ 1`, and `Ξ_t = Σ_{l≥0} e^{−l} osc_{[t+l,t+l+1]} w`
(`radialXi`). For every `β ≥ 0` there is `K_β` (independent of `N` and of the `S_n`) with

  `E_* exp(β Σ_{n<N} Ξ_{S_n}) ≤ K_β^N`    (`anchors_exp_moment`, **Lemma B7.1**),
  `P_*(Ξ_{S_n} > x_n for all n < N) ≤ K_β^N e^{−β Σ x_n}`    (`anchors_exceedance`, **Corollary B7.2**).

Proof: the pathwise decomposition (`sum_xiE_le_decomp`) bounds `Σ_n Ξ_{S_n}` by `C_dec Σ_m Θ_m`, `Θ_m = Ξ_{S_m}` of the
forward path stopped at `S_{m+1}` (so `Θ_m` is `𝔊_{S_{m+1}}`-measurable, `measurable_stopAt_stopping`) and
`Θ_m ≤ Ξ_{S_m}(w) = Ξ_0(increments after S_m)`; the strong Markov property under `P_*`
(`lintegral_mul_realShift_fwdFilt`) gives `E_*[X e^{βC_dec Θ_m}] ≤ K E_*[X]` for `𝔊_{S_m}`-measurable `X`, and the
backward induction (`lintegral_prod_le_pow_of_chain`) gives `K^N`; `K = E e^{βC_dec Ξ_0(V)} < ∞`
(`lintegral_exp_xiE_lt_top`). **[CHANGED: the blueprint's backward induction with the windows split at `S_N` is organized
as one pathwise inequality plus an abstract iteration over the stopping-time σ-algebras.]**
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open LBMHigherDim LBMHigherDim.DMS HigherDimLQGMetric GMCTilings

/-- **Backward induction over a chain of σ-algebras**: if `Y_m` is `𝔉_{m+1}`-measurable (`m + 1 < N`) and
`E[X Y_m] ≤ K E[X]` for `𝔉_m`-measurable `X ≥ 0`, then `E ∏_{m<N} Y_m ≤ K^N`. -/
theorem lintegral_prod_le_pow_of_chain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (N : ℕ) (𝔉 : ℕ → MeasurableSpace Ω) (h𝔉 : ∀ m m', m ≤ m' → m' < N → 𝔉 m ≤ 𝔉 m')
    (Y : ℕ → Ω → ℝ≥0∞) (hY : ∀ m, m + 1 < N → Measurable[𝔉 (m + 1)] (Y m)) {K : ℝ≥0∞}
    (hK : ∀ m < N, ∀ X : Ω → ℝ≥0∞, Measurable[𝔉 m] X → ∫⁻ ω, X ω * Y m ω ∂P ≤ K * ∫⁻ ω, X ω ∂P) :
    ∫⁻ ω, ∏ m ∈ Finset.range N, Y m ω ∂P ≤ K ^ N := by
  suffices h : ∀ k ≤ N, ∫⁻ ω, ∏ m ∈ Finset.range k, Y m ω ∂P ≤ K ^ k from h N le_rfl
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hX : Measurable[𝔉 k] fun ω => ∏ m ∈ Finset.range k, Y m ω := by
      refine Finset.measurable_prod (f := fun m ω => Y m ω) _ fun m hm => ?_
      have hm' := Finset.mem_range.1 hm
      exact (hY m (by omega)).mono (h𝔉 (m + 1) k (by omega) (by omega)) le_rfl
    simp_rw [Finset.prod_range_succ]
    calc ∫⁻ ω, (∏ m ∈ Finset.range k, Y m ω) * Y k ω ∂P
        ≤ K * ∫⁻ ω, ∏ m ∈ Finset.range k, Y m ω ∂P := hK k (by omega) _ hX
      _ ≤ K * K ^ k := mul_le_mul' le_rfl (ih (by omega))
      _ = K ^ (k + 1) := by rw [pow_succ, mul_comm]

section Anchors

variable {d : ℕ} {a ξ : ℝ} {μG : Measure (DistRd d)} [IsProbabilityMeasure μG]

theorem measurable_xiE_extF_uncurry :
    Measurable fun q : ℝ≥0∞ × C(ℝ≥0, ℝ) => xiE (extF q.2) q.1.toReal :=
  measurable_xiE_uncurry.comp (f := fun q : ℝ≥0∞ × C(ℝ≥0, ℝ) => ((extF q.2, q.1.toReal) : C(ℝ, ℝ) × ℝ))
    ((measurable_extF.comp measurable_snd).prodMk (ENNReal.measurable_toReal.comp measurable_fst))

/-- **Lemma B7.1 (adaptive radial anchors)**: for every `β ≥ 0` there is `K_β ≥ 0` such that for every `N` and all
finite stopping times `S_0, …, S_{N−1}` of the forward filtration `𝔊_t = σ(𝔉₀, w|_{[0,t]})` with
`S_{n+1} − S_n ≥ 1`: `E_* exp(β Σ_{n<N} Ξ_{S_n}) ≤ K_β^N`. -/
theorem anchors_exp_moment (hξ : 0 < ξ) (ha : 0 < a) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) (S : ℕ → envSpace d → ℝ≥0∞), (∀ n, IsStoppingTime (fwdFilt d) (S n)) →
      (∀ n, ∀ᵐ ω ∂(palmLaw d a ξ μG), S n ω ≠ ⊤) → (∀ n, n + 1 < N → ∀ ω, S n ω + 1 ≤ S (n + 1) ω) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (β * ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal))
          ∂(palmLaw d a ξ μG) ≤ ENNReal.ofReal (K ^ N) := by
  obtain ⟨Cd, hCdE⟩ : ∃ Cd : ℝ, decompC = ENNReal.ofReal Cd :=
    ⟨decompC.toReal, (ENNReal.ofReal_toReal decompC_lt_top.ne).symm⟩
  have hCd : 0 ≤ Cd := by
    by_contra h
    push Not at h
    have : decompC = 0 := by rw [hCdE, ENNReal.ofReal_of_nonpos h.le]
    have hpos : decompC ≠ 0 := by
      unfold decompC
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
      · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      · exact ENNReal.inv_ne_zero.2 (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
      · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
      · exact ENNReal.inv_ne_zero.2 (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
    exact hpos this
  obtain ⟨K₀, hK₀def⟩ : ∃ K₀ : ℝ≥0∞,
      K₀ = ∫⁻ V, ENNReal.ofReal (Real.exp (β * Cd * (xiE (extF V) 0).toReal)) ∂(driftBMLaw a 0) := ⟨_, rfl⟩
  have hK₀ : K₀ < ∞ := by rw [hK₀def]; exact lintegral_exp_xiE_lt_top ha.le (β * Cd)
  refine ⟨K₀.toReal, ENNReal.toReal_nonneg, fun N S hS hfin hsep => ?_⟩
  have := isProbabilityMeasure_palmLaw (μG := μG) hξ ha
  -- the stopped paths and the factors
  obtain ⟨v, hv⟩ : ∃ v : ℕ → envSpace d → C(ℝ, ℝ), ∀ m ω, v m ω =
      if m + 1 < N then extF (stopAt (S (m + 1) ω).toNNReal (fwdPath ω.1)) else extF (fwdPath ω.1) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℕ → envSpace d → ℝ≥0∞, ∀ m ω, Y m ω =
      ENNReal.ofReal (Real.exp (β * Cd * (xiE (v m ω) (S m ω).toReal).toReal)) := ⟨_, fun _ _ => rfl⟩
  have hs0 : ∀ m ω, 0 ≤ (S m ω).toReal := fun m ω => ENNReal.toReal_nonneg
  have hsep' : ∀ ω, (∀ n, S n ω ≠ ⊤) → ∀ m, m + 1 < N → (S m ω).toReal + 1 ≤ (S (m + 1) ω).toReal :=
    fun ω hω m h => by
      have h1 := ENNReal.toReal_mono (hω (m + 1)) (hsep m h ω)
      rwa [ENNReal.toReal_add (hω m) ENNReal.one_ne_top, ENNReal.toReal_one] at h1
  -- `Θ_m ≤ Ξ_{S_m}(w)` and finiteness on `Ω_good`
  have hvle : ∀ ω, ∀ m, xiE (v m ω) (S m ω).toReal ≤ xiE (extF (fwdPath ω.1)) (S m ω).toReal := fun ω m => by
    rw [hv]
    split_ifs
    · exact xiE_extF_stopAt_le _ _ (hs0 m ω)
    · exact le_rfl
  have hfinXi : ∀ ω ∈ goodSet d a, ∀ t, 0 ≤ t → xiE (extF (fwdPath ω.1)) t < ∞ := fun ω hω t ht => by
    rw [xiE_extF_fwdPath _ ht]; exact xiE_lt_top ha hω t
  -- Step 1: the pathwise bound
  have hpt : ∀ᵐ ω ∂(palmLaw d a ξ μG),
      ENNReal.ofReal (Real.exp (β * ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal)) ≤
        ∏ m ∈ Finset.range N, Y m ω := by
    filter_upwards [ae_goodSet_palmLaw, ae_all_iff.2 hfin] with ω hω hfinω
    have hdec := sum_xiE_le_decomp (s := fun n => (S n ω).toReal) (hsep' ω hfinω) (extF (fwdPath ω.1))
      (fun m => v m ω) (fun m _ x hx1 hx2 => by
        rw [hv]
        split_ifs with h
        · have hx0 : 0 ≤ x := (hs0 m ω).trans hx1
          rw [extF_apply, extF_apply, stopAt_apply, min_eq_left]
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx0, ENNReal.coe_toNNReal_eq_toReal]
          exact hx2 h
        · rfl)
    have hfin1 : ∀ n, xiE (extF (fwdPath ω.1)) (S n ω).toReal ≠ ⊤ := fun n => (hfinXi ω hω _ (hs0 n ω)).ne
    have hfin2 : ∀ m, xiE (v m ω) (S m ω).toReal ≠ ⊤ := fun m =>
      ne_top_of_le_ne_top (hfin1 m) (hvle ω m)
    have hsum : ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal ≤
        Cd * ∑ m ∈ Finset.range N, (xiE (v m ω) (S m ω).toReal).toReal := by
      have e1 : ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal =
          (∑ n ∈ Finset.range N, xiE (extF (fwdPath ω.1)) (S n ω).toReal).toReal := by
        rw [ENNReal.toReal_sum fun n _ => hfin1 n]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [radialXi_eq_toReal, xiE_extF_fwdPath _ (hs0 n ω)]
      have e2 : Cd * ∑ m ∈ Finset.range N, (xiE (v m ω) (S m ω).toReal).toReal =
          (decompC * ∑ m ∈ Finset.range N, xiE (v m ω) (S m ω).toReal).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun m _ => hfin2 m, hCdE, ENNReal.toReal_ofReal hCd]
      rw [e1, e2]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top decompC_lt_top.ne
        (ENNReal.sum_ne_top.2 fun m _ => hfin2 m)) hdec
    calc ENNReal.ofReal (Real.exp (β * ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal))
        ≤ ENNReal.ofReal (Real.exp (β * (Cd * ∑ m ∈ Finset.range N, (xiE (v m ω) (S m ω).toReal).toReal))) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsum hβ))
      _ = ∏ m ∈ Finset.range N, Y m ω := by
          rw [← mul_assoc, Finset.mul_sum, Real.exp_sum,
            ENNReal.ofReal_prod_of_nonneg fun m _ => (Real.exp_pos _).le]
          exact Finset.prod_congr rfl fun m _ => (hYdef m ω).symm
  -- Step 2: the iteration
  have hmono : ∀ m m', m ≤ m' → m' < N → S m ≤ S m' := fun m m' hmm' hm' ω => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmm'
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hsep (m + k) (by omega) ω
      exact h1.trans ((le_self_add).trans h2)
  have hY : ∀ m, m + 1 < N → Measurable[(hS (m + 1)).measurableSpace] (Y m) := fun m hm => by
    have h1 : Measurable[(hS (m + 1)).measurableSpace] (S m) :=
      (hS m).measurable.mono ((hS m).measurableSpace_mono (hS (m + 1)) (hmono m (m + 1) (by omega) hm)) le_rfl
    have h2 := measurable_stopAt_stopping (hS (m + 1))
    have e : Y m = fun ω => ENNReal.ofReal (Real.exp (β * Cd *
        (xiE (extF (stopAt (S (m + 1) ω).toNNReal (fwdPath ω.1))) (S m ω).toReal).toReal)) := by
      funext ω; rw [hYdef, hv]; simp only [hm, ↓reduceIte]
    rw [e]
    have h3 : Measurable[(hS (m + 1)).measurableSpace] fun ω : envSpace d =>
        ((S m ω, stopAt (S (m + 1) ω).toNNReal (fwdPath ω.1)) : ℝ≥0∞ × C(ℝ≥0, ℝ)) := h1.prodMk h2
    have h4 := Measurable.comp (g := fun q : ℝ≥0∞ × C(ℝ≥0, ℝ) => xiE (extF q.2) q.1.toReal)
      (f := fun ω : envSpace d => ((S m ω, stopAt (S (m + 1) ω).toNNReal (fwdPath ω.1)) : ℝ≥0∞ × C(ℝ≥0, ℝ)))
      measurable_xiE_extF_uncurry h3
    have h5 : Measurable fun x : ℝ≥0∞ => ENNReal.ofReal (Real.exp (β * Cd * x.toReal)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul ENNReal.measurable_toReal))
    exact Measurable.comp (g := fun x : ℝ≥0∞ => ENNReal.ofReal (Real.exp (β * Cd * x.toReal))) h5 h4
  have hK : ∀ m < N, ∀ X : envSpace d → ℝ≥0∞, Measurable[(hS m).measurableSpace] X →
      ∫⁻ ω, X ω * Y m ω ∂(palmLaw d a ξ μG) ≤ ENNReal.ofReal K₀.toReal * ∫⁻ ω, X ω ∂(palmLaw d a ξ μG) := by
    intro m _ X hX
    have hF : Measurable fun V' : C(ℝ≥0, ℝ) => ENNReal.ofReal (Real.exp (β * Cd * (xiE (extF V') 0).toReal)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
        (ENNReal.measurable_toReal.comp (measurable_xiE_uncurry.comp
          (f := fun V' : C(ℝ≥0, ℝ) => ((extF V', (0 : ℝ)) : C(ℝ, ℝ) × ℝ))
          (measurable_extF.prodMk measurable_const)))))
    have hSM := lintegral_mul_realShift_fwdFilt (μG := μG) hξ ha (hS m) (hfin m) hX hF
    have hle : ∀ᵐ ω ∂(palmLaw d a ξ μG), X ω * Y m ω ≤ X ω * ENNReal.ofReal (Real.exp (β * Cd *
        (xiE (extF (realShift (S m ω).toNNReal (fwdPath ω.1))) 0).toReal)) := by
      filter_upwards [ae_goodSet_palmLaw] with ω hω
      rw [hYdef]
      refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hβ hCd))))
      rw [xiE_extF_realShift, ENNReal.coe_toNNReal_eq_toReal]
      exact ENNReal.toReal_mono (hfinXi ω hω _ (hs0 m ω)).ne (hvle ω m)
    refine (lintegral_mono_ae hle).trans (le_of_eq ?_)
    rw [hSM, ← hK₀def, ENNReal.ofReal_toReal hK₀.ne, mul_comm]
  have hiter := lintegral_prod_le_pow_of_chain (P := palmLaw d a ξ μG) N (fun m => (hS m).measurableSpace)
    (fun m m' hmm' hm' => (hS m).measurableSpace_mono (hS m') (hmono m m' hmm' hm')) Y hY hK
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (β * ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal))
        ∂(palmLaw d a ξ μG) ≤ ∫⁻ ω, ∏ m ∈ Finset.range N, Y m ω ∂(palmLaw d a ξ μG) := lintegral_mono_ae hpt
    _ ≤ ENNReal.ofReal K₀.toReal ^ N := hiter
    _ = ENNReal.ofReal (K₀.toReal ^ N) := (ENNReal.ofReal_pow ENNReal.toReal_nonneg N).symm

/-- **Corollary B7.2 (radial exceedances at anchors)**: with `K_β` of Lemma B7.1, for stopping times as there and reals
`x_n`: `P_*(Ξ_{S_n} > x_n for all n < N) ≤ K_β^N e^{−β Σ_{n<N} x_n}`. -/
theorem anchors_exceedance (hξ : 0 < ξ) (ha : 0 < a) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) (S : ℕ → envSpace d → ℝ≥0∞), (∀ n, IsStoppingTime (fwdFilt d) (S n)) →
      (∀ n, ∀ᵐ ω ∂(palmLaw d a ξ μG), S n ω ≠ ⊤) → (∀ n, n + 1 < N → ∀ ω, S n ω + 1 ≤ S (n + 1) ω) →
      ∀ x : ℕ → ℝ, palmLaw d a ξ μG {ω | ∀ n < N, x n < radialXi ω.1 (S n ω).toReal} ≤
        ENNReal.ofReal (K ^ N * Real.exp (-(β * ∑ n ∈ Finset.range N, x n))) := by
  obtain ⟨K, hK0, hK⟩ := anchors_exp_moment (μG := μG) hξ ha hβ
  refine ⟨K, hK0, fun N S hS hfin hsep x => ?_⟩
  set E := {ω : envSpace d | ∀ n < N, x n < radialXi ω.1 (S n ω).toReal}
  have hSm : ∀ n, Measurable (S n) := fun n => (hS n).measurable'
  have hXi : ∀ n, Measurable fun ω : envSpace d => radialXi ω.1 (S n ω).toReal := fun n =>
    measurable_radialXi_uncurry.comp (f := fun ω : envSpace d => ((ω.1, (S n ω).toReal) : C(ℝ, ℝ) × ℝ))
      (measurable_fst.prodMk (ENNReal.measurable_toReal.comp (hSm n)))
  have hE : MeasurableSet E := by
    have : E = ⋂ n ∈ Finset.range N, {ω | x n < radialXi ω.1 (S n ω).toReal} := by
      ext ω; simp [E]
    rw [this]
    exact Finset.measurableSet_biInter _ fun n _ => measurableSet_lt measurable_const (hXi n)
  set c := Real.exp (-(β * ∑ n ∈ Finset.range N, x n))
  have hpt : ∀ ω, E.indicator 1 ω ≤
      ENNReal.ofReal c * ENNReal.ofReal (Real.exp (β * ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal)) := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω, Pi.one_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      have : ∑ n ∈ Finset.range N, x n ≤ ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal :=
        Finset.sum_le_sum fun n hn => (hω n (Finset.mem_range.1 hn)).le
      nlinarith
    · rw [indicator_of_notMem hω]; exact bot_le
  calc palmLaw d a ξ μG E = ∫⁻ ω, E.indicator 1 ω ∂(palmLaw d a ξ μG) := (lintegral_indicator_one hE).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal c * ENNReal.ofReal (Real.exp (β * ∑ n ∈ Finset.range N,
          radialXi ω.1 (S n ω).toReal)) ∂(palmLaw d a ξ μG) := lintegral_mono hpt
    _ = ENNReal.ofReal c * ∫⁻ ω, ENNReal.ofReal (Real.exp (β * ∑ n ∈ Finset.range N,
          radialXi ω.1 (S n ω).toReal)) ∂(palmLaw d a ξ μG) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (K ^ N) := mul_le_mul' le_rfl (hK N S hS hfin hsep)
    _ = ENNReal.ofReal (K ^ N * c) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

end Anchors

end ConformalDimension.Radial
