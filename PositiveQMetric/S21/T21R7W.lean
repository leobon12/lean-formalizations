import PositiveQMetric.S21.T21R7WLevel

/-!
# T21-R7W (3/3): SV-21.3's unit-ratio window in every dimension

**`t21r7w_unitRatioWindow`**: for every admissible parameter set with `Q ≥ 0` there is `Λ₀ > 0`
with `S21UnitRatioWindow p Λ` for every `Λ ≥ Λ₀`, in **every** dimension (in particular `d ≥ 4`).
No decoupling of the failure events (`S21UnitWindowDecoupling`, I15's input R7) is used.

Proof (Gaussian concentration instead of σ-algebra decoupling). Fix the window `W`, the chain
centre `c`, chain radii `r_j ∈ [4·64^j, 256·64^j)` and a dense sequence `e`. For a choice `τ` of
one flag and one dense point per level, `X(τ) = ∑_{j ∈ W} 1{flag_j, e_{n_j} ∈ cell_j}·Y_j(e_{n_j})`
with `Y_j(z) = h_{r_j}(c) − h_{64^j}(z)`:
* `X` is a centred Gaussian process (`t21r7w_isGaussianProcess_sum`);
* `Var X(τ) ≤ |W| K_d 9/7` (`t21r7w_level_cov`, `t21r7w_sum_geom`);
* every `X(τ)` is at most `∑_j S_j` with `E S_j ≤ m` (`t21r7w_level_sup`), so
  `E sup_k X(u_k) ≤ |W| m`;
* a unit-ratio failure at level `j` gives `Y_j(e_n) > 2A` at a dense point of the cell
  (`t21r7w_fail_dense`), so more than `|W|/64` failing levels give `sup X > A|W|/32`;
* Borell–TIS (`LQGMetric.SupTail.borellTIS_iSup_seq`) with `A = 32 (m + √(2V·rate))` gives
  probability `≤ exp(−rate |W|)`, `rate = 1 + 2d log 64`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- The exponent of Borell–TIS at `t = n s`, `σ² = n V`, `s = √(2 V rate)`. -/
theorem t21r7w_exp_bound {n V rate s : ℝ} (hn : 0 < n) (hV : 0 < V) (hr : 0 ≤ rate)
    (hs : s = Real.sqrt (2 * V * rate)) :
    -(n * s) ^ 2 / (2 * Real.sqrt (n * V) ^ 2) = -rate * n := by
  have h1 : (0 : ℝ) ≤ 2 * V * rate := by positivity
  have h2 : (0 : ℝ) ≤ n * V := by positivity
  rw [hs, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
  field_simp

set_option maxHeartbeats 400000 in
/-- **SV-21.3's unit-ratio window in every dimension** (T21-R7W). -/
theorem t21r7w_unitRatioWindow (p : Parameters) (hQ : 0 ≤ Q p) :
    ∃ Λ₀ : ℝ, 0 < Λ₀ ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ → S21UnitRatioWindow p Λ := by
  classical
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have hh := hnorm.1
  have hξ : 0 < p.ξ.1 := p.ξ.2
  obtain ⟨m, hm0, hlev⟩ := t21r7w_level_sup p
  set K := t21r7wK p.d with hK
  have hK0 : 0 < K := t21r7wK_pos p.d
  set V := K * (9 / 7) with hV
  have hV0 : 0 < V := by positivity
  set rate := 1 + 2 * (p.d : ℝ) * Real.log 64 with hrate
  have hl64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have hrate0 : 0 < rate := by positivity
  set s := Real.sqrt (2 * V * rate) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  set A := 32 * (m + s) with hA
  have hA0 : 0 < A := by positivity
  set Λ₀ := Real.exp (p.ξ.1 * Q p * Real.log 256 + 2 * p.ξ.1 * A) with hΛ₀
  refine ⟨Λ₀, Real.exp_pos _, fun Λ hΛ => ?_⟩
  have hΛpos : 0 < Λ := lt_of_lt_of_le (Real.exp_pos _) hΛ
  have hlogΛ : p.ξ.1 * Q p * Real.log 256 + 2 * p.ξ.1 * A ≤ Real.log Λ := by
    have := Real.log_le_log (Real.exp_pos _) hΛ
    rwa [Real.log_exp] at this
  intro ρ hρ
  set η₀ := min (1 / 64) (ρ / 512) with hη₀
  have hη₀pos : 0 < η₀ := lt_min (by norm_num) (by positivity)
  set W₀ := Real.logb 64 η₀⁻¹ + 1 with hW₀
  refine ⟨Real.exp (rate * W₀) + 1, by positivity, fun R hR η hη0 hη1 c hc => ?_⟩
  set W := HigherDimLQGMetric.scaleWin η R with hWdef
  by_cases hsmall : η₀ ≤ η
  · -- short windows go into the constant
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hWle : (W.ncard : ℝ) ≤ W₀ := by
      have h1 := s21_scaleWin_ncard_le hη0 (by linarith) hR
      have h2 : Real.logb 64 η⁻¹ ≤ Real.logb 64 η₀⁻¹ :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity)
          ((inv_le_inv₀ hη0 hη₀pos).mpr hsmall)
      rw [hW₀]; linarith
    have h1 : 1 ≤ Real.exp (rate * W₀) * Real.exp (-rate * W.ncard) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc (1 : ℝ) ≤ Real.exp (rate * W₀) * Real.exp (-rate * W.ncard) := h1
      _ ≤ (Real.exp (rate * W₀) + 1) * Real.exp (-rate * W.ncard) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          linarith
  push Not at hsmall
  have hηρ : η < ρ / 512 := hsmall.trans_le (min_le_right _ _)
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hη0 hR
  set Wf := hWfin.toFinset with hWf
  have hmemWf : ∀ j, j ∈ Wf ↔ j ∈ W := fun j => Set.Finite.mem_toFinset hWfin
  have hdepth : ∀ j ∈ W, 4 * (64 : ℝ) ^ j ≤ ρ * R / 128 := by
    intro j hj
    have hup : (64 : ℝ) ^ j ≤ η * R := hj.2
    have : η * R ≤ ρ / 512 * R := mul_le_mul_of_nonneg_right hηρ.le hR.le
    linarith
  set rad : ℤ → ℝ := fun j => ρ * R / 128 * 64⁻¹ ^ s21Depth (ρ * R / 128) j with hrad
  have hrad0 : ∀ j, 0 < rad j := fun j => by positivity
  have hradlo : ∀ j ∈ W, (64 : ℝ) ^ j ≤ rad j := fun j hj => by
    have := s21Depth_spec (hdepth j hj)
    have h64 : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
    show (64 : ℝ) ^ j ≤ ρ * R / 128 * 64⁻¹ ^ s21Depth (ρ * R / 128) j
    linarith
  have hradhi : ∀ j ∈ W, rad j ≤ 256 * (64 : ℝ) ^ j := fun j hj =>
    (s21Depth_radius_lt (hdepth j hj)).le
  -- the dense sequence and the level variables
  set e : ℕ → Space p.d := TopologicalSpace.denseSeq (Space p.d) with he
  have hed : DenseRange e := TopologicalSpace.denseRange_denseSeq _
  set μ := normLGFLaw p.d with hμ
  set T := (↥Wf → Bool × ℕ)
  set coef : T → ↥Wf → ℝ := fun τ i =>
    if (τ i).1 = true ∧ cubicalRadius (e (τ i).2 - c) < 9 / 16 * (64 : ℝ) ^ (i : ℤ) then 1 else 0
    with hcoef
  set X : T → Distribution p.d → ℝ := fun τ g => ∑ i, coef τ i *
    (sphereAvg g (rad (i : ℤ)) c - sphereAvg g ((64 : ℝ) ^ (i : ℤ)) (e (τ i).2)) with hX
  have hXG : IsGaussianProcess X μ :=
    t21r7w_isGaussianProcess_sum p (fun i : ↥Wf => (i : ℤ)) rad hrad0 c e T coef
      (fun τ i => (τ i).2)
  set Good : Distribution p.d → Prop := fun g =>
    ContinuousOn (fun q : ℝ × Space p.d => sphereAvg g q.1 q.2) (Ioi 0 ×ˢ univ) with hGood
  have hGoodae : ∀ᵐ g ∂μ, Good g := (hh.ae_continuousOn_sphereAvg hd2).mono fun g hg => hg.2
  set X' : T → Distribution p.d → ℝ := fun τ g => if Good g then X τ g else 0 with hX'
  have hXX' : ∀ τ, X τ =ᵐ[μ] X' τ := fun τ => hGoodae.mono fun g hg => by simp [hX', hg]
  have hX'G : IsGaussianProcess X' μ := hXG.congr hXX'
  -- centred
  have hYG : ∀ (j : ℤ) (n : ℕ), HasGaussianLaw
      (fun g : Distribution p.d => sphereAvg g (rad j) c - sphereAvg g ((64 : ℝ) ^ j) (e n)) μ ∧
      ∫ g, (sphereAvg g (rad j) c - sphereAvg g ((64 : ℝ) ^ j) (e n)) ∂μ = 0 := fun j n =>
    hh.hasGaussianLaw_sphereAvg_sub hd2 (hrad0 j) (zpow_pos (by norm_num) j) c (e n)
  have hX'0 : ∀ τ, ∫ g, X' τ g ∂μ = 0 := by
    intro τ
    rw [← integral_congr_ae (hXX' τ)]
    simp only [hX]
    rw [integral_finsetSum _ fun (i : ↥Wf) _ =>
      ((hYG i (τ i).2).1.integrable.const_mul (coef τ i))]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, (hYG i (τ i).2).2, mul_zero]
  -- variances
  have hvar : ∀ τ, Var[X' τ; μ] ≤ (Real.sqrt (Wf.card * V)) ^ 2 := by
    intro τ
    rw [Real.sq_sqrt (by positivity), ← variance_congr (hXX' τ)]
    have hmem : ∀ i : ↥Wf, MemLp (fun g : Distribution p.d => coef τ i *
        (sphereAvg g (rad (i : ℤ)) c - sphereAvg g ((64 : ℝ) ^ (i : ℤ)) (e (τ i).2))) 2 μ :=
      fun i => (hYG i (τ i).2).1.memLp_two.const_mul _
    simp only [hX]
    rw [variance_fun_sum hmem]
    have hterm : ∀ i k : ↥Wf, cov[fun g : Distribution p.d => coef τ i *
        (sphereAvg g (rad (i : ℤ)) c - sphereAvg g ((64 : ℝ) ^ (i : ℤ)) (e (τ i).2)),
        fun g => coef τ k *
        (sphereAvg g (rad (k : ℤ)) c - sphereAvg g ((64 : ℝ) ^ (k : ℤ)) (e (τ k).2)); μ] ≤
        K * (1 / 8 : ℝ) ^ ((i : ℤ) - k).natAbs := by
      intro i k
      rw [covariance_const_mul_left, covariance_const_mul_right]
      have hpos : 0 ≤ K * (1 / 8 : ℝ) ^ ((i : ℤ) - k).natAbs := by positivity
      by_cases hi : (τ i).1 = true ∧ cubicalRadius (e (τ i).2 - c) < 9 / 16 * (64 : ℝ) ^ (i : ℤ)
      · by_cases hk : (τ k).1 = true ∧
            cubicalRadius (e (τ k).2 - c) < 9 / 16 * (64 : ℝ) ^ (k : ℤ)
        · have hiW := (hmemWf i).1 i.2
          have hkW := (hmemWf k).1 k.2
          have hc := t21r7w_level_cov p (hradlo _ hiW) (hradhi _ hiW) (hradlo _ hkW)
            (hradhi _ hkW) hi.2 hk.2
          simp only [hcoef, hi, hk, and_self, ↓reduceIte, one_mul]
          exact (le_abs_self _).trans hc
        · simp only [hcoef, hk, ↓reduceIte, zero_mul, mul_zero]; exact hpos
      · simp only [hcoef, hi, ↓reduceIte, zero_mul]; exact hpos
    calc ∑ i : ↥Wf, ∑ k : ↥Wf, cov[_, _; μ]
        ≤ ∑ i : ↥Wf, ∑ k : ↥Wf, K * (1 / 8 : ℝ) ^ ((i : ℤ) - k).natAbs :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hterm i k
      _ ≤ ∑ _i : ↥Wf, K * (9 / 7) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ hK0.le
          rw [Finset.sum_coe_sort Wf (fun k : ℤ => (1 / 8 : ℝ) ^ ((i : ℤ) - k).natAbs)]
          exact t21r7w_sum_geom Wf i
      _ = Wf.card * V := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hV]
  -- the level suprema
  set S : ↥Wf → Distribution p.d → ℝ := fun i g => ⨆ n, t21r7wPhi p i c (rad i) e n g with hS
  have hSint : ∀ i : ↥Wf, Integrable (S i) μ ∧ ∫ g, S i g ∂μ ≤ m := fun i =>
    hlev i c (rad i) (hradlo _ ((hmemWf i).1 i.2)) (hradhi _ ((hmemWf i).1 i.2)) e
  have hS0 : ∀ i g, 0 ≤ S i g := fun i g =>
    Real.iSup_nonneg fun n => t21r7wPhi_nonneg p i c (rad i) e n g
  have hbdd : ∀ g, Good g → ∀ i : ↥Wf,
      BddAbove (range fun n => t21r7wPhi p i c (rad i) e n g) := by
    intro g hg i
    have hpos64 : 0 < (64 : ℝ) ^ (i : ℤ) := zpow_pos (by norm_num) _
    have h1 : Continuous ((fun q : ℝ × Space p.d => sphereAvg g q.1 q.2) ∘
        fun z' : Space p.d => ((64 : ℝ) ^ (i : ℤ), z')) :=
      hg.comp_continuous (continuous_const.prodMk continuous_id)
        (fun z' => ⟨mem_Ioi.2 hpos64, mem_univ _⟩)
    have hcY : Continuous fun z' : Space p.d =>
        sphereAvg g (rad i) c - sphereAvg g ((64 : ℝ) ^ (i : ℤ)) z' := continuous_const.sub h1
    obtain ⟨M, hM⟩ := (isCompact_closedBall c (Real.sqrt p.d * (64 : ℝ) ^ (i : ℤ))).bddAbove_image
      hcY.continuousOn
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp only [t21r7wPhi]
    split_ifs with hcell
    · refine max_le_max ?_ le_rfl
      refine hM ⟨e n, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 := norm_le_sqrt_mul_cubicalRadius (e n - c)
      have h2 : Real.sqrt p.d * cubicalRadius (e n - c) ≤
          Real.sqrt p.d * (9 / 16 * (64 : ℝ) ^ (i : ℤ)) :=
        mul_le_mul_of_nonneg_left hcell.le (Real.sqrt_nonneg _)
      nlinarith [Real.sqrt_nonneg (p.d : ℝ)]
    · exact le_max_right _ _
  have hX'le : ∀ τ g, X' τ g ≤ ∑ i, S i g := by
    intro τ g
    by_cases hg : Good g
    · simp only [hX', hg, ↓reduceIte, hX]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : (τ i).1 = true ∧ cubicalRadius (e (τ i).2 - c) < 9 / 16 * (64 : ℝ) ^ (i : ℤ)
      · simp only [hcoef, hi, and_self, ↓reduceIte, one_mul]
        refine le_trans ?_ (le_ciSup (hbdd g hg i) (τ i).2)
        simp only [t21r7wPhi, hi.2, ↓reduceIte]
        exact le_max_left _ _
      · simp only [hcoef, hi, ↓reduceIte, zero_mul]
        exact hS0 i g
    · simp only [hX', hg, ↓reduceIte]
      exact Finset.sum_nonneg fun i _ => hS0 i g
  -- Borell–TIS
  obtain ⟨u, hu⟩ := exists_surjective_nat T
  have hb : ∀ g, BddAbove (range fun k => X' (u k) g) := fun g =>
    ⟨∑ i, S i g, by rintro _ ⟨k, rfl⟩; exact hX'le _ g⟩
  have hC : ∀ n, ∫ g, LQGMetric.SupTail.seqMax X' u n g ∂μ ≤ Wf.card * m := by
    intro n
    have hint : Integrable (fun g => ∑ i, S i g) μ :=
      integrable_finsetSum _ fun i _ => (hSint i).1
    calc ∫ g, LQGMetric.SupTail.seqMax X' u n g ∂μ ≤ ∫ g, ∑ i, S i g ∂μ :=
          integral_mono (LQGMetric.SupTail.integrable_seqMax hX'G n) hint
            fun g => ciSup_le fun _ => hX'le _ g
      _ = ∑ i, ∫ g, S i g ∂μ := integral_finsetSum _ fun i _ => (hSint i).1
      _ ≤ ∑ _i : ↥Wf, m := Finset.sum_le_sum fun i _ => (hSint i).2
      _ = Wf.card * m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  obtain ⟨-, hFle⟩ := LQGMetric.SupTail.integrable_iSup_of_seqMax hX'G hb hC
  set t := (Wf.card : ℝ) * s with ht
  have hBT := LQGMetric.SupTail.borellTIS_iSup_seq hX'G hX'0 hb hC (fun k => hvar (u k))
    (t := t) (by positivity)
  -- the window event
  have hcardW : (W.ncard : ℝ) = Wf.card := by
    rw [hWf, ← Set.ncard_eq_toFinset_card W hWfin]
  have hsub : {g | ((W.ncard : ℕ) : ℝ) < 64 * ({j ∈ W | ¬ ∀ z : Space p.d,
        cubicalRadius (z - c) < 9 / 16 * (64 : ℝ) ^ j →
          s21Unit p (rad j) c g ≤ Λ * s21Unit p ((64 : ℝ) ^ j) z g}.ncard : ℝ)} ⊆
      {g | ¬ Good g} ∪
        {g | t ≤ (⨆ k, X' (u k) g) - ∫ g', (⨆ k, X' (u k) g') ∂μ} := by
    intro g hg
    by_cases hgood : Good g
    swap
    · exact Or.inl hgood
    refine Or.inr ?_
    set F := Wf.filter (fun j => ¬ ∀ z : Space p.d,
        cubicalRadius (z - c) < 9 / 16 * (64 : ℝ) ^ j →
          s21Unit p (rad j) c g ≤ Λ * s21Unit p ((64 : ℝ) ^ j) z g) with hF
    have hFset : {j ∈ W | ¬ ∀ z : Space p.d, cubicalRadius (z - c) < 9 / 16 * (64 : ℝ) ^ j →
        s21Unit p (rad j) c g ≤ Λ * s21Unit p ((64 : ℝ) ^ j) z g} = (F : Set ℤ) := by
      ext j
      simp only [hF, Finset.coe_filter, Set.mem_ofPred_eq, hmemWf]
    have hgF : (Wf.card : ℝ) < 64 * F.card := by
      have := hg
      simp only [Set.mem_ofPred_eq, hFset, Set.ncard_coe_finset] at this
      rwa [hcardW] at this
    have hex : ∀ i : ↥Wf, (i : ℤ) ∈ F → ∃ n, cubicalRadius (e n - c) < 9 / 16 * (64 : ℝ) ^ (i : ℤ) ∧
        2 * A < sphereAvg g (rad i) c - sphereAvg g ((64 : ℝ) ^ (i : ℤ)) (e n) := by
      intro i hiF
      have hiW := (hmemWf i).1 i.2
      exact t21r7w_fail_dense p hQ hed hgood (hrad0 i) (hradhi _ hiW) hΛpos hlogΛ
        (Finset.mem_filter.1 hiF).2
    choose! nf hnf using hex
    set τ : T := fun i => (decide ((i : ℤ) ∈ F), nf i) with hτ
    have hcoefτ : ∀ i : ↥Wf, coef τ i = if (i : ℤ) ∈ F then 1 else 0 := by
      intro i
      by_cases hiF : (i : ℤ) ∈ F
      · simp only [hcoef, hτ, hiF, decide_true, true_and, (hnf i hiF).1, ↓reduceIte]
      · simp only [hcoef, hτ, hiF, decide_false, Bool.false_eq_true, false_and, ↓reduceIte]
    have hXτ : 2 * A * F.card ≤ X τ g := by
      have h1 : ∀ i : ↥Wf, (if (i : ℤ) ∈ F then (2 * A) else 0) ≤ coef τ i *
          (sphereAvg g (rad (i : ℤ)) c - sphereAvg g ((64 : ℝ) ^ (i : ℤ)) (e (τ i).2)) := by
        intro i
        rw [hcoefτ i]
        by_cases hiF : (i : ℤ) ∈ F
        · simp only [hiF, ↓reduceIte, one_mul, hτ]
          exact (hnf i hiF).2.le
        · simp only [hiF, ↓reduceIte, zero_mul, le_refl]
      have h2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ↥Wf)) => h1 i
      have h3 : ∑ i : ↥Wf, (if (i : ℤ) ∈ F then (2 * A) else 0) = 2 * A * F.card := by
        have hfilt : Wf.filter (fun j => j ∈ F) = F := by
          rw [Finset.filter_mem_eq_inter]
          exact Finset.inter_eq_right.2 (Finset.filter_subset _ _)
        rw [Finset.sum_coe_sort Wf (fun j : ℤ => if j ∈ F then (2 * A) else 0),
          ← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [h3] at h2
      exact h2
    obtain ⟨k₀, hk₀⟩ := hu τ
    have hsup : X τ g ≤ ⨆ k, X' (u k) g := by
      refine le_trans (le_of_eq ?_) (le_ciSup (hb g) k₀)
      simp only [hk₀, hX', hgood, ↓reduceIte]
    show t ≤ (⨆ k, X' (u k) g) - ∫ g', (⨆ k, X' (u k) g') ∂μ
    have hFc : (Wf.card : ℝ) / 64 < F.card := by linarith
    have hAF : 2 * A * ((Wf.card : ℝ) / 64) ≤ 2 * A * F.card :=
      mul_le_mul_of_nonneg_left hFc.le (by positivity)
    have hmW : ∫ g', (⨆ k, X' (u k) g') ∂μ ≤ Wf.card * m := hFle
    rw [ht, hA] at *
    nlinarith
  -- conclusion
  have hset : {g | ((W.ncard : ℕ) : ℝ) < 64 * ({j ∈ HigherDimLQGMetric.scaleWin η R |
      ¬ ∀ z : Space p.d, cubicalRadius (z - c) < 9 / 16 * (64 : ℝ) ^ j →
        s21Unit p (ρ * R / 128 * 64⁻¹ ^ s21Depth (ρ * R / 128) j) c g ≤
          Λ * s21Unit p ((64 : ℝ) ^ j) z g}.ncard : ℝ)} ⊆
      {g | ¬ Good g} ∪ {g | t ≤ (⨆ k, X' (u k) g) - ∫ g', (⨆ k, X' (u k) g') ∂μ} := hsub
  refine (measure_mono hset).trans ((measure_union_le _ _).trans ?_)
  have hbad : μ {g | ¬ Good g} = 0 := by rw [← ae_iff]; exact hGoodae
  rw [hbad, zero_add, ← ofReal_measureReal (measure_ne_top _ _)]
  have hfinal : Real.exp (-t ^ 2 / (2 * Real.sqrt (Wf.card * V) ^ 2)) ≤
      Real.exp (-rate * Wf.card) := by
    rcases Nat.eq_zero_or_pos Wf.card with h0 | hpos
    · simp [ht, h0]
    · have hc : (0 : ℝ) < Wf.card := Nat.cast_pos.2 hpos
      exact Real.exp_le_exp.2 (le_of_eq (t21r7w_exp_bound hc hV0 hrate0.le hs))
  refine (ENNReal.ofReal_le_ofReal hBT).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hcardW]
  refine hfinal.trans ?_
  have := Real.exp_pos (-rate * Wf.card)
  have := Real.exp_pos (rate * W₀)
  nlinarith

/-- The threshold `Λ₀` of `t21r7w_unitRatioWindow` (junk `1` when `Q < 0`). -/
def t21r7wLambda (p : Parameters) : ℝ :=
  if h : 0 ≤ Q p then Classical.choose (t21r7w_unitRatioWindow p h) else 1

theorem t21r7wLambda_pos (p : Parameters) : 0 < t21r7wLambda p := by
  unfold t21r7wLambda
  split_ifs with h
  · exact (Classical.choose_spec (t21r7w_unitRatioWindow p h)).1
  · exact one_pos

/-- **The window at every ratio above the threshold**, every dimension. -/
theorem t21r7w_unitRatioWindow_of_le (p : Parameters) (hQ : 0 ≤ Q p) {Λ : ℝ}
    (hΛ : t21r7wLambda p ≤ Λ) : S21UnitRatioWindow p Λ := by
  unfold t21r7wLambda at hΛ
  split_ifs at hΛ
  exact (Classical.choose_spec (t21r7w_unitRatioWindow p hQ)).2 Λ hΛ

/-- **The window for `d ≥ 4`** (the brief's target), at every `Λ ≥ t21r7wLambda p`. -/
theorem t21r7w_unitRatioWindow_d4 (p : Parameters) (_hd4 : 4 ≤ p.d) (hQ : 0 ≤ Q p) {Λ : ℝ}
    (hΛ : t21r7wLambda p ≤ Λ) : S21UnitRatioWindow p Λ :=
  t21r7w_unitRatioWindow_of_le p hQ hΛ

end PositiveQMetric

#print axioms PositiveQMetric.t21r7w_unitRatioWindow
#print axioms PositiveQMetric.t21r7w_unitRatioWindow_of_le
#print axioms PositiveQMetric.t21r7w_unitRatioWindow_d4
