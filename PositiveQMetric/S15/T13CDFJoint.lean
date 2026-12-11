import PositiveQMetric.S15.T13CDFTail
import LQGMetric.Gaussian.SupTailBorell

/-!
# T13-CDF, part 3: the joint tail of the level suprema over any set of levels (Borell–TIS)

Along the 64-adic chain `t_k = 2^{6(j - k - 1)}` about a centre `x`, let `S` be a nonempty finite set
of levels. The probability that **every** level `k ∈ S` has a site `z` of the cell
`‖z - x‖_∞ < γ t_k` (`γ ≤ 1`) with `h_{4t_k}(x) - h_{t_k}(z) > a` is at most
`exp(-((a - M) #S)² / (2 V #S))` (`t13cdf_joint_tail`), with `M, V` independent of `x`, `j`, `S`.

Proof: the sums `X(τ) = ∑_{k ∈ S} (h_{4t_k}(x) - h_{t_k}(z_k(τ_k)))`, `τ` running over choices of
one point of a countable dense subset of each cell, form a centred Gaussian process
(`t13cdf_isGaussianProcess_sum`, from the field library's joint Gaussianity of sphere averages); each
has variance `≤ V #S` (`t13cdf_variance_sum_le`: covariance decay across levels), and every finite
maximum is dominated by `∑_{k ∈ S} Ψ_k` with `E Ψ_k ≤ M` (`t13cdf_level_sup`). Borell–TIS
(`LQGMetric.SupTail.borellTIS_iSup_seq`, Adler–Taylor Thm 2.1.1, proved in LQGMetric) then bounds the
upper tail of `sup X`, and on the event above `sup X > a #S` by continuity of the sphere averages.
No annulus and no Lemma 2.3 enters: the bound holds in every dimension `d ≥ 2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S15

open HigherDimLQGMetric

/-- **Sums of level variables form a centred Gaussian process** (`d ≥ 2`, any LGF). -/
theorem t13cdf_isGaussianProcess_sum {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) {T : Type*} (S : Finset ℕ)
    (r ρ : ℕ → ℝ) (hr : ∀ k, 0 < r k) (hρ : ∀ k, 0 < ρ k) (x : Space d) (z : T → ℕ → Space d) :
    IsGaussianProcess (fun τ ω => ∑ k ∈ S,
      (sphereAvg (h ω) (r k) x - sphereAvg (h ω) (ρ k) (z τ k))) P ∧
    ∀ τ, ∫ ω, (∑ k ∈ S, (sphereAvg (h ω) (r k) x - sphereAvg (h ω) (ρ k) (z τ k))) ∂P = 0 := by
  constructor
  · classical
    have hY := (hh.isGaussianProcess_sphereAvg_sub hd).comp_right Sum.inl
    set q : T → ℕ → SphPair d := fun τ k => ⟨((r k, x), (ρ k, z τ k)), hr k, hρ k⟩ with hq
    refine hY.of_isGaussianProcess fun τ => ⟨S.image (q τ),
      { toFun v := ∑ k ∈ S.attach, v ⟨q τ k.1, Finset.mem_image_of_mem _ k.2⟩
        map_add' v w := by simp [Finset.sum_add_distrib]
        map_smul' c v := by simp [Finset.mul_sum]
        cont := continuous_finsetSum _ fun k _ => continuous_apply _ }, fun ω => ?_⟩
    simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Finset.restrict]
    rw [← Finset.sum_attach S]
    rfl
  · intro τ
    rw [integral_finsetSum S fun k _ =>
      (hh.hasGaussianLaw_sphereAvg_sub hd (hr k) (hρ k) x (z τ k)).1.integrable]
    exact Finset.sum_eq_zero fun k _ => (hh.hasGaussianLaw_sphereAvg_sub hd (hr k) (hρ k) x
      (z τ k)).2

/-- The 2-adic form of the 64-adic chain scales: `t_{k'} = 64^{-(k'-k)} t_k` for `k ≤ k'`. -/
theorem t13cdf_scale_ratio (j : ℤ) (k k' : ℕ) (hkk : k ≤ k') :
    (2 : ℝ) ^ (6 * (j - ((k' : ℤ) + 1))) / (2 : ℝ) ^ (6 * (j - ((k : ℤ) + 1))) =
      (1 / 64 : ℝ) ^ (k' - k) := by
  rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have e : 6 * (j - ((k' : ℤ) + 1)) - 6 * (j - ((k : ℤ) + 1)) = (-6) * ((k' - k : ℕ) : ℤ) := by
    rw [Nat.cast_sub hkk]; ring
  rw [e, zpow_mul, zpow_natCast]
  norm_num

open Classical in
/-- **Joint tail over a set of levels** (`d ≥ 2`, any LGF, cell `γ ≤ 1`): Borell–TIS for the sum
of the level suprema. -/
theorem t13cdf_joint_tail {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) :
    ∃ M V : ℝ, 0 ≤ M ∧ 0 < V ∧ ∀ (x : Space d) (j : ℤ) (γ : ℝ), γ ≤ 1 →
      ∀ S : Finset ℕ, S.Nonempty → ∀ a : ℝ, M ≤ a →
      P {ω | ∀ k ∈ S, ∃ z : Space d,
          cubicalRadius (z - x) < γ * (2 : ℝ) ^ (6 * (j - ((k : ℤ) + 1))) ∧
          a < sphereAvg (h ω) (4 * (2 : ℝ) ^ (6 * (j - ((k : ℤ) + 1)))) x -
            sphereAvg (h ω) ((2 : ℝ) ^ (6 * (j - ((k : ℤ) + 1)))) z} ≤
        ENNReal.ofReal (Real.exp (-((a - M) * S.card) ^ 2 / (2 * (V * S.card)))) := by
  have hP : IsProbabilityMeasure P := hh.gaussian.isProbabilityMeasure
  obtain ⟨M, hM0, hlev⟩ := t13cdf_level_sup hd hh
  obtain ⟨V, hV0, hvar⟩ := t13cdf_variance_sum_le hd
  refine ⟨M, V, hM0, hV0, fun x j γ hγ S hSne a ha => ?_⟩
  set t : ℕ → ℝ := fun k => (2 : ℝ) ^ (6 * (j - ((k : ℤ) + 1))) with htdef
  have ht0 : ∀ k, 0 < t k := fun k => zpow_pos (by norm_num) _
  have hsd0 : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  -- the dense sites of each cell
  set e : ℕ → Space d := TopologicalSpace.denseSeq (Space d) with he
  set w : ℕ → ℕ → Space d := fun k i => if cubicalRadius (e i - x) < γ * t k then e i else x
    with hwdef
  have hw : ∀ k i, ‖w k i - x‖ ≤ Real.sqrt d * t k := by
    intro k i
    simp only [hwdef]
    split_ifs with hc
    · have h1 := norm_le_sqrt_mul_cubicalRadius (e i - x)
      have h2 : Real.sqrt d * cubicalRadius (e i - x) ≤ Real.sqrt d * (γ * t k) :=
        mul_le_mul_of_nonneg_left hc.le hsd0
      have h3 : γ * t k ≤ t k := by nlinarith [ht0 k]
      nlinarith
    · rw [sub_self, norm_zero]; positivity
  choose Ψ hΨm hΨ0 hΨE hΨae using fun k : ℕ => hlev (6 * (j - ((k : ℤ) + 1))) x (w k) (hw k)
  -- the index set: one dense site per level of `S`
  set zτ : (S → ℕ) → ℕ → Space d := fun τ k => if hk : k ∈ S then w k (τ ⟨k, hk⟩) else x
    with hzτ
  have hzτ_norm : ∀ τ k, ‖x - zτ τ k‖ ≤ Real.sqrt d * t k := by
    intro τ k
    rw [norm_sub_rev]
    simp only [hzτ]
    split_ifs with hk
    · exact hw k _
    · rw [sub_self, norm_zero]; exact mul_nonneg hsd0 (ht0 k).le
  set X₀ : (S → ℕ) → Ω → ℝ := fun τ ω => ∑ k ∈ S,
    (sphereAvg (h ω) (4 * t k) x - sphereAvg (h ω) (t k) (zτ τ k)) with hX₀
  obtain ⟨hX₀G, hX₀c⟩ := t13cdf_isGaussianProcess_sum hd hh S (fun k => 4 * t k) t
    (fun k => by linarith [ht0 k]) ht0 x zτ
  -- the good event and the modified process
  set Good : Set Ω := {ω | ∀ k ∈ S, ∀ i, sphereAvg (h ω) (4 * t k) x -
    sphereAvg (h ω) (t k) (w k i) ≤ Ψ k ω} with hGood
  have hGoodae : ∀ᵐ ω ∂P, ω ∈ Good := by
    filter_upwards [ae_all_iff.2 hΨae] with ω hω k _ i
    exact hω k i
  set X : (S → ℕ) → Ω → ℝ := fun τ ω => if ω ∈ Good then X₀ τ ω else 0 with hXdef
  have hXae : ∀ τ, X₀ τ =ᵐ[P] X τ := fun τ => by
    filter_upwards [hGoodae] with ω hω
    simp only [hXdef, hω, ↓reduceIte]
  have hX : IsGaussianProcess X P := hX₀G.congr hXae
  have h0 : ∀ τ, ∫ ω, X τ ω ∂P = 0 := fun τ => by
    rw [← integral_congr_ae (hXae τ)]
    exact hX₀c τ
  have hle : ∀ τ ω, X τ ω ≤ ∑ k ∈ S, Ψ k ω := by
    intro τ ω
    by_cases hω : ω ∈ Good
    · simp only [hXdef, hω, ↓reduceIte, hX₀]
      refine Finset.sum_le_sum fun k hk => ?_
      have := hω k hk (τ ⟨k, hk⟩)
      simp only [hzτ, hk, ↓reduceDIte]
      exact this
    · simp only [hXdef, hω, ↓reduceIte]
      exact Finset.sum_nonneg fun k _ => hΨ0 k ω
  obtain ⟨u, hu⟩ := exists_surjective_nat (S → ℕ)
  have hb : ∀ ω, BddAbove (range fun i => X (u i) ω) := fun ω =>
    ⟨∑ k ∈ S, Ψ k ω, by rintro _ ⟨i, rfl⟩; exact hle _ ω⟩
  have hΨi : ∀ k, Integrable (Ψ k) P := fun k =>
    ⟨(hΨm k).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ (hΨ0 k))).2
      ((hΨE k).trans_lt ENNReal.ofReal_lt_top)⟩
  have hΨint : ∀ k, ∫ ω, Ψ k ω ∂P ≤ M := fun k => by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hΨ0 k)) (hΨm k).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hM0 (hΨE k)
  have hsumi : Integrable (fun ω => ∑ k ∈ S, Ψ k ω) P := integrable_finsetSum S fun k _ => hΨi k
  have hC : ∀ N, ∫ ω, LQGMetric.SupTail.seqMax X u N ω ∂P ≤ M * S.card := by
    intro N
    calc ∫ ω, LQGMetric.SupTail.seqMax X u N ω ∂P ≤ ∫ ω, ∑ k ∈ S, Ψ k ω ∂P :=
          integral_mono (LQGMetric.SupTail.integrable_seqMax hX N) hsumi
            fun ω => ciSup_le fun i => hle _ ω
      _ = ∑ k ∈ S, ∫ ω, Ψ k ω ∂P := integral_finsetSum S fun k _ => hΨi k
      _ ≤ ∑ _k ∈ S, M := Finset.sum_le_sum fun k _ => hΨint k
      _ = M * S.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  set σ : ℝ := Real.sqrt (V * S.card) with hσ
  have hσ2 : σ ^ 2 = V * S.card := Real.sq_sqrt (by positivity)
  have hvarX : ∀ i, Var[X (u i); P] ≤ σ ^ 2 := by
    intro i
    rw [← variance_congr (hXae (u i)), hσ2]
    exact hvar hh x t (zτ (u i)) ht0
      (fun k k' hkk => t13cdf_scale_ratio j k k' hkk) (hzτ_norm (u i)) S
  have hta : 0 ≤ (a - M) * S.card := mul_nonneg (by linarith) hcard.le
  have hBT := LQGMetric.SupTail.borellTIS_iSup_seq hX h0 hb hC hvarX hta
  obtain ⟨-, hEsup⟩ := LQGMetric.SupTail.integrable_iSup_of_seqMax hX hb hC
  -- the inclusion
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | ∀ k ∈ S, ∃ z : Space d,
      cubicalRadius (z - x) < γ * (2 : ℝ) ^ (6 * (j - ((k : ℤ) + 1))) ∧
      a < sphereAvg (h ω) (4 * (2 : ℝ) ^ (6 * (j - ((k : ℤ) + 1)))) x -
        sphereAvg (h ω) ((2 : ℝ) ^ (6 * (j - ((k : ℤ) + 1)))) z} →
      ω ∈ {ω | (a - M) * S.card ≤ (⨆ i, X (u i) ω) - ∫ ω', (⨆ i, X (u i) ω') ∂P} := by
    filter_upwards [hGoodae, hh.ae_continuousOn_sphereAvg hd] with ω hωG hωc
    intro hall
    have hall' : ∀ k ∈ S, ∃ z : Space d, cubicalRadius (z - x) < γ * t k ∧
        a < sphereAvg (h ω) (4 * t k) x - sphereAvg (h ω) (t k) z := hall
    have hfind : ∀ k ∈ S, ∃ i, cubicalRadius (e i - x) < γ * t k ∧
        a < sphereAvg (h ω) (4 * t k) x - sphereAvg (h ω) (t k) (e i) := by
      intro k hk
      obtain ⟨z, hz, hlt⟩ := hall' k hk
      have hcont : Continuous fun y : Space d => sphereAvg (h ω) (t k) y := by
        have h2 : Continuous ((fun q : ℝ × Space d => sphereAvg (h ω) q.1 q.2) ∘
            fun y : Space d => (t k, y)) :=
          hωc.2.comp_continuous (continuous_const.prodMk continuous_id)
            (fun y => Set.mk_mem_prod (mem_Ioi.mpr (ht0 k)) (mem_univ _))
        simpa only [Function.comp_def] using h2
      have hO : IsOpen {y : Space d | cubicalRadius (y - x) < γ * t k ∧
          a < sphereAvg (h ω) (4 * t k) x - sphereAvg (h ω) (t k) y} :=
        (isOpen_lt (continuous_cubicalRadius.comp (continuous_id.sub continuous_const))
          continuous_const).inter (isOpen_lt continuous_const (continuous_const.sub hcont))
      obtain ⟨i, hi⟩ :=
        (TopologicalSpace.denseRange_denseSeq (Space d)).exists_mem_open hO ⟨z, hz, hlt⟩
      exact ⟨i, hi⟩
    choose! ι hι using hfind
    obtain ⟨i₀, hi₀⟩ := hu (fun k : S => ι k.1)
    have hXi : X (u i₀) ω = ∑ k ∈ S,
        (sphereAvg (h ω) (4 * t k) x - sphereAvg (h ω) (t k) (e (ι k))) := by
      simp only [hXdef, hωG, ↓reduceIte, hX₀, hi₀]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [hzτ, hk, ↓reduceDIte, hwdef, (hι k hk).1, ↓reduceIte]
    have hlt : a * S.card < X (u i₀) ω := by
      rw [hXi]
      calc a * S.card = ∑ _k ∈ S, a := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ < _ := Finset.sum_lt_sum_of_nonempty hSne fun k hk => (hι k hk).2
    have hsup : X (u i₀) ω ≤ ⨆ i, X (u i) ω := le_ciSup (hb ω) i₀
    show (a - M) * S.card ≤ (⨆ i, X (u i) ω) - ∫ ω', (⨆ i, X (u i) ω') ∂P
    nlinarith
  calc P {ω | ∀ k ∈ S, ∃ z : Space d,
          cubicalRadius (z - x) < γ * (2 : ℝ) ^ (6 * (j - ((k : ℤ) + 1))) ∧
          a < sphereAvg (h ω) (4 * (2 : ℝ) ^ (6 * (j - ((k : ℤ) + 1)))) x -
            sphereAvg (h ω) ((2 : ℝ) ^ (6 * (j - ((k : ℤ) + 1)))) z}
      ≤ P {ω | (a - M) * S.card ≤ (⨆ i, X (u i) ω) - ∫ ω', (⨆ i, X (u i) ω') ∂P} :=
        measure_mono_ae hsub
    _ = ENNReal.ofReal (P.real
          {ω | (a - M) * S.card ≤ (⨆ i, X (u i) ω) - ∫ ω', (⨆ i, X (u i) ω') ∂P}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-((a - M) * S.card) ^ 2 / (2 * σ ^ 2))) :=
        ENNReal.ofReal_le_ofReal hBT
    _ = ENNReal.ofReal (Real.exp (-((a - M) * S.card) ^ 2 / (2 * (V * S.card)))) := by
        rw [hσ2]

end PositiveQMetric.S15
