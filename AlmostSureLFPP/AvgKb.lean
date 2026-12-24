import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Step C9, first part: averages over rows (Krylov-Bogoliubov)

`y n j` are points of a metrizable space with `θ (y n j) = y n (j+1)`; every sequence `y (m k) (j k)`, `m k → ∞`, `l ≤ j k ≤ u`, has a subsequence with a limit in the compact set `X`. Then the averages of `f n j ≤ 1` over `l n ≤ j ≤ u n` tend to `0`, if for every shift invariant probability measure on `X` almost every
`x` has the property: `f (m k) (j k) → 0` whenever `y (m k) (j k) → x`. The points `y n j` are not in `X`: they are replaced by nearest points. (`Proofs.Clo12.avg_tendsto_zero` is the case of one orbit in `X`.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal BoundedContinuousFunction

namespace AlmostSureLFPP.Avg

theorem ev_of_seq {l u : ℕ → ℕ} {p : ℕ → ℕ → Prop}
    (h : ∀ m j : ℕ → ℕ, Tendsto m atTop atTop → (∀ k, j k ∈ Finset.Icc (l (m k)) (u (m k))) → ∃ k, p (m k) (j k)) : ∀ᶠ n in atTop, ∀ j ∈ Finset.Icc (l n) (u n), p n j := by
  by_contra hcon
  have hf : ∃ᶠ n in atTop, ∃ j ∈ Finset.Icc (l n) (u n), ¬ p n j := (not_eventually.1 hcon).mono fun n hn => by push Not at hn; exact hn
  obtain ⟨m, hm, hm'⟩ := extraction_of_frequently_atTop hf
  choose j hj hp using hm'
  obtain ⟨k, hk⟩ := h m j hm.tendsto_atTop hj
  exact hp k hk

section
variable {X : Type*} [MeasurableSpace X] {l u : ℕ → ℕ}

/-- the average of the point masses at `x n j`, `l n ≤ j ≤ u n` -/
def avgM (x : ℕ → ℕ → X) (l u : ℕ → ℕ) (n : ℕ) : Measure X := (((u n + 1 - l n : ℕ) : ℝ≥0∞))⁻¹ • ∑ j ∈ Finset.Icc (l n) (u n), Measure.dirac (x n j)

theorem avgM_apply (x : ℕ → ℕ → X) (n : ℕ) {C : Set X} (hC : MeasurableSet C) : avgM x l u n C = (((u n + 1 - l n : ℕ) : ℝ≥0∞))⁻¹ * ∑ j ∈ Finset.Icc (l n) (u n), C.indicator 1 (x n j) := by
  rw [avgM, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  simp only [Measure.dirac_apply' _ hC]

theorem avgM_one (x : ℕ → ℕ → X) {n : ℕ} (hn : 0 < u n + 1 - l n) {C : Set X} (hC : MeasurableSet C) (h : ∀ j ∈ Finset.Icc (l n) (u n), x n j ∈ C) : avgM x l u n C = 1 := by
  rw [avgM_apply x n hC, Finset.sum_congr rfl fun j hj => indicator_of_mem (h j hj) _]
  simp only [Pi.one_apply, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top _)

theorem prob_avgM (x : ℕ → ℕ → X) {n : ℕ} (hn : 0 < u n + 1 - l n) : IsProbabilityMeasure (avgM x l u n) := ⟨avgM_one x hn MeasurableSet.univ fun _ _ => mem_univ _⟩

variable [TopologicalSpace X] [BorelSpace X]

theorem integral_avgM (x : ℕ → ℕ → X) (n : ℕ) (φ : X →ᵇ ℝ) : ∫ z, φ z ∂avgM x l u n = ((u n + 1 - l n : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.Icc (l n) (u n), φ (x n j) := by
  have hm := φ.continuous.measurable.stronglyMeasurable
  rw [avgM, integral_smul_measure, integral_finsetSum_measure fun j _ => φ.integrable _]
  simp only [integral_dirac' _ _ hm, smul_eq_mul]
  congr 1
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]

theorem shift_avgM {σ : X → X} (hσ : Continuous σ) (x : ℕ → ℕ → X) {n : ℕ} (hn : 0 < u n + 1 - l n) (φ : X →ᵇ ℝ) {η : ℝ} (h : ∀ j ∈ Finset.Icc (l n) (u n), |φ (σ (x n j)) - φ (x n (j + 1))| ≤ η) :
    |∫ z, φ.compContinuous ⟨σ, hσ⟩ z ∂avgM x l u n - ∫ z, φ z ∂avgM x l u n| ≤ η + 2 * ‖φ‖ * ((u n + 1 - l n : ℕ) : ℝ)⁻¹ := by
  have hN : (0 : ℝ) < ((u n + 1 - l n : ℕ) : ℝ) := by exact_mod_cast hn
  rw [integral_avgM, integral_avgM, ← mul_sub, ← Finset.sum_sub_distrib]
  have h1 : ∑ j ∈ Finset.Icc (l n) (u n), (φ.compContinuous ⟨σ, hσ⟩ (x n j) - φ (x n j)) = ∑ j ∈ Finset.Icc (l n) (u n), (φ (σ (x n j)) - φ (x n (j + 1))) + (φ (x n (u n + 1)) - φ (x n (l n))) := by
    have h2 := Finset.sum_Ico_sub (fun j => φ (x n j)) (show l n ≤ u n + 1 by omega)
    rw [← h2, show Finset.Ico (l n) (u n + 1) = Finset.Icc (l n) (u n) by ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (sub_add_sub_cancel _ _ _).symm
  have h3 : |∑ j ∈ Finset.Icc (l n) (u n), (φ (σ (x n j)) - φ (x n (j + 1)))| ≤ ((u n + 1 - l n : ℕ) : ℝ) * η := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans_eq ?_)
    rw [Nat.card_Icc, nsmul_eq_mul]
  have h4 := φ.norm_coe_le_norm (x n (u n + 1))
  have h5 := φ.norm_coe_le_norm (x n (l n))
  rw [Real.norm_eq_abs] at h4 h5
  have h6 := abs_sub (φ (x n (u n + 1))) (φ (x n (l n)))
  rw [h1, abs_mul, abs_of_pos (inv_pos.2 hN)]
  calc _ ≤ ((u n + 1 - l n : ℕ) : ℝ)⁻¹ * (((u n + 1 - l n : ℕ) : ℝ) * η + 2 * ‖φ‖) := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h3 (by linarith))) (inv_pos.2 hN).le
    _ = _ := by field_simp

end

theorem kb {Y : Type*} [TopologicalSpace Y] [MetrizableSpace Y] {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {ι : X → Y} (hι : Continuous ι) (hinj : Function.Injective ι)
    {θ : Y → Y} (hθ : Continuous θ) {σ : X → X} (hσ : Continuous σ) (hισ : ∀ x, ι (σ x) = θ (ι x)) {y : ℕ → ℕ → Y} (hy : ∀ n j, y n (j + 1) = θ (y n j)) {l u : ℕ → ℕ} (hN : Tendsto (fun n => u n + 1 - l n) atTop atTop)
    (hsub : ∀ m j : ℕ → ℕ, Tendsto m atTop atTop → (∀ k, j k ∈ Finset.Icc (l (m k)) (u (m k))) → ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ x, Tendsto (fun k => y (m (r k)) (j (r k))) atTop (𝓝 (ι x)))
    {f : ℕ → ℕ → ℝ≥0∞} (hf : ∀ n j, f n j ≤ 1)
    (H : ∀ Pi : Measure X, IsProbabilityMeasure Pi → MeasurePreserving σ Pi Pi →
      (∀ᵐ x ∂Pi, ∃ m j : ℕ → ℕ, Tendsto m atTop atTop ∧ (∀ k, j k ∈ Finset.Icc (l (m k)) (u (m k))) ∧ Tendsto (fun k => y (m k) (j k)) atTop (𝓝 (ι x))) →
      ∀ᵐ x ∂Pi, ∀ m j : ℕ → ℕ, Tendsto m atTop atTop → (∀ k, j k ∈ Finset.Icc (l (m k)) (u (m k))) → Tendsto (fun k => y (m k) (j k)) atTop (𝓝 (ι x)) → Tendsto (fun k => f (m k) (j k)) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ j ∈ Finset.Icc (l n) (u n), f n j) / ((u n + 1 - l n : ℕ) : ℝ≥0∞)) atTop (𝓝 0) := by
  let _ := metrizableSpaceMetric Y
  have hemb : IsClosedEmbedding ι := hι.isClosedEmbedding hinj
  have : MetrizableSpace X := hemb.isEmbedding.metrizableSpace
  let _ := metrizableSpaceMetric X
  have hN0 : ∀ᶠ n in atTop, 0 < u n + 1 - l n := hN.eventually (eventually_gt_atTop 0)
  have : Nonempty X := by
    obtain ⟨n₀, h0⟩ := eventually_atTop.1 hN0
    obtain ⟨-, -, x, -⟩ := hsub (fun k => n₀ + k) (fun k => l (n₀ + k)) (tendsto_add_atTop_nat n₀ |>.congr fun k => add_comm _ _) fun k => by
      have := h0 (n₀ + k) (by omega)
      exact Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
    exact ⟨x⟩
  -- nearest points
  have hx : ∀ n j, ∃ x : X, ∀ z, dist (y n j) (ι x) ≤ dist (y n j) (ι z) := fun n j => by
    obtain ⟨x, -, h⟩ := isCompact_univ.exists_isMinOn univ_nonempty (f := fun z : X => dist (y n j) (ι z)) (by fun_prop)
    exact ⟨x, fun z => h (mem_univ z)⟩
  choose x hx using hx
  have key1 : ∀ {m j : ℕ → ℕ} {z : X}, Tendsto (fun k => y (m k) (j k)) atTop (𝓝 (ι z)) → Tendsto (fun k => x (m k) (j k)) atTop (𝓝 z) := fun {m j z} h => by
    refine hemb.isInducing.tendsto_nhds_iff.2 (tendsto_iff_dist_tendsto_zero.2 ?_)
    have h1 := (tendsto_iff_dist_tendsto_zero.1 h).const_mul 2
    rw [mul_zero] at h1
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h1
    have h2 := dist_triangle_left (ι (x (m k) (j k))) (ι z) (y (m k) (j k))
    have h3 := hx (m k) (j k) z
    change dist (ι (x (m k) (j k))) (ι z) ≤ _
    linarith
  have key2 : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ j ∈ Finset.Icc (l n) (u n), dist (y n j) (ι (x n j)) < η := fun η hη => ev_of_seq fun m j hm hj => by
    obtain ⟨r, hr, z, hz⟩ := hsub m j hm hj
    have h1 := hz.dist ((hι.tendsto z).comp (key1 (m := fun k => m (r k)) (j := fun k => j (r k)) hz))
    rw [dist_self] at h1
    obtain ⟨k, hk⟩ := (h1.eventually (gt_mem_nhds hη)).exists
    exact ⟨r k, hk⟩
  -- points of accumulation
  have acc : ∀ (q : ℕ → ℕ → Prop) (z : X), (∀ N : ℕ, z ∈ closure {w | ∃ n ≥ N, ∃ j ∈ Finset.Icc (l n) (u n), q n j ∧ w = x n j}) →
      ∃ m j : ℕ → ℕ, Tendsto m atTop atTop ∧ (∀ k, j k ∈ Finset.Icc (l (m k)) (u (m k))) ∧ (∀ k, q (m k) (j k)) ∧ Tendsto (fun k => y (m k) (j k)) atTop (𝓝 (ι z)) := fun q z hz => by
    have h1 : ∀ k : ℕ, ∃ n ≥ k, ∃ j ∈ Finset.Icc (l n) (u n), q n j ∧ dist (x n j) z < 1 / ((k : ℝ) + 1) := fun k => by
      obtain ⟨w, ⟨n, hn, j, hj, hq, rfl⟩, hw⟩ := Metric.mem_closure_iff.1 (hz k) _ (Nat.one_div_pos_of_nat (n := k))
      exact ⟨n, hn, j, hj, hq, by rwa [dist_comm]⟩
    choose m hm j hj hq hd using h1
    have hm' : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
    refine ⟨m, j, hm', hj, hq, ?_⟩
    have h2 : Tendsto (fun k => x (m k) (j k)) atTop (𝓝 z) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => (hd k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    have h3 := tendsto_iff_dist_tendsto_zero.1 ((hι.tendsto z).comp h2)
    refine Metric.tendsto_atTop'.2 fun η hη => ?_
    obtain ⟨K, hK⟩ := eventually_atTop.1 ((hm'.eventually (key2 (η / 2) (half_pos hη))).and (h3.eventually (gt_mem_nhds (half_pos hη))))
    refine ⟨K, fun k hk => ?_⟩
    have h4 := (hK k hk.le).1 (j k) (hj k)
    have h5 : dist (ι (x (m k) (j k))) (ι z) < η / 2 := (hK k hk.le).2
    linarith [dist_triangle (y (m k) (j k)) (ι (x (m k) (j k))) (ι z)]
  -- the averages
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  by_contra hcon
  have hfr := not_eventually.1 hcon
  let L : Filter ℕ := atTop ⊓ 𝓟 {n | ¬ (∑ j ∈ Finset.Icc (l n) (u n), f n j) / ((u n + 1 - l n : ℕ) : ℝ≥0∞) ≤ ε}
  have hne : L.NeBot := frequently_mem_iff_neBot.1 hfr
  let 𝒰 := Ultrafilter.of L
  have h𝒰 : (𝒰 : Filter ℕ) ≤ L := Ultrafilter.of_le L
  have h𝒰' : (𝒰 : Filter ℕ) ≤ atTop := h𝒰.trans inf_le_left
  classical
  let π : ℕ → ProbabilityMeasure X := fun n => if h : 0 < u n + 1 - l n then ⟨avgM x l u n, prob_avgM x h⟩ else ⟨Measure.dirac (Classical.arbitrary X), inferInstance⟩
  have hπ : ∀ {n}, 0 < u n + 1 - l n → (π n : Measure X) = avgM x l u n := fun {n} h => congrArg (fun q : ProbabilityMeasure X => (q : Measure X)) (dite_eq_left h)
  obtain ⟨Pi, -, hPi⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map π) (by simp)
  have hlim : Tendsto π 𝒰 (𝓝 Pi) := hPi
  have hint := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim
  have hinv : MeasurePreserving σ (Pi : Measure X) Pi := by
    refine ⟨hσ.measurable, ?_⟩
    have : IsProbabilityMeasure ((Pi : Measure X).map σ) := (Measure.isProbabilityMeasure_map_iff hσ.measurable.aemeasurable).2 inferInstance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
    rw [integral_map hσ.measurable.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
    have h1 := (hint (φ.compContinuous ⟨σ, hσ⟩)).sub (hint φ)
    refine eq_of_abs_sub_le_all fun η hη => ?_
    refine le_of_tendsto h1.abs ?_
    have h2 : ∀ᶠ n in atTop, ∀ j ∈ Finset.Icc (l n) (u n), |φ (σ (x n j)) - φ (x n (j + 1))| ≤ η / 2 := ev_of_seq fun m j hm hj => by
      obtain ⟨r, hr, z, hz⟩ := hsub m j hm hj
      have h3 : Tendsto (fun k => y (m (r k)) (j (r k) + 1)) atTop (𝓝 (ι (σ z))) := by
        simp only [hy, hισ]; exact (hθ.tendsto _).comp hz
      have h4 := key1 (m := fun k => m (r k)) (j := fun k => j (r k) + 1) h3
      have h5 := key1 (m := fun k => m (r k)) (j := fun k => j (r k)) hz
      have h6 := (((φ.continuous.comp hσ).tendsto z).comp h5).sub ((φ.continuous.tendsto _).comp h4)
      have h7 := h6.abs
      simp only [Function.comp_apply, sub_self, abs_zero] at h7
      obtain ⟨k, hk⟩ := (h7.eventually (gt_mem_nhds (half_pos hη))).exists
      exact ⟨r k, hk.le⟩
    have h3 : Tendsto (fun n => 2 * ‖φ‖ * ((u n + 1 - l n : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hN)).const_mul (2 * ‖φ‖)
      rw [mul_zero] at this; exact this
    refine h𝒰' ?_
    filter_upwards [h2, hN0, h3.eventually (gt_mem_nhds (half_pos hη))] with n h4 h5 h6
    rw [hπ h5]
    exact (shift_avgM hσ x h5 φ h4).trans (by linarith)
  have hacc : ∀ᵐ z ∂(Pi : Measure X), ∃ m j : ℕ → ℕ, Tendsto m atTop atTop ∧ (∀ k, j k ∈ Finset.Icc (l (m k)) (u (m k))) ∧ Tendsto (fun k => y (m k) (j k)) atTop (𝓝 (ι z)) := by
    have h1 : ∀ N : ℕ, ∀ᵐ z ∂(Pi : Measure X), z ∈ closure {w | ∃ n ≥ N, ∃ j ∈ Finset.Icc (l n) (u n), True ∧ w = x n j} := fun N => by
      have hc : IsClosed (closure {w | ∃ n ≥ N, ∃ j ∈ Finset.Icc (l n) (u n), True ∧ w = x n j}) := isClosed_closure
      have h2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hc
      have h3 : ∀ᶠ n in (𝒰 : Filter ℕ), (π n : Measure X) (closure {w | ∃ n ≥ N, ∃ j ∈ Finset.Icc (l n) (u n), True ∧ w = x n j}) = 1 := h𝒰' (by
        filter_upwards [hN0, eventually_ge_atTop N] with n h3 h4
        rw [hπ h3]
        exact avgM_one x h3 hc.measurableSet fun j hj => subset_closure ⟨n, h4, j, hj, trivial, rfl⟩)
      rw [limsup_congr h3, limsup_const] at h2
      exact (prob_compl_eq_zero_iff hc.measurableSet).2 (le_antisymm prob_le_one h2)
    filter_upwards [ae_all_iff.2 h1] with z hz
    obtain ⟨m, j, h2, h3, -, h4⟩ := acc _ z hz
    exact ⟨m, j, h2, h3, h4⟩
  -- the closed sets
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  let C : ℕ → Set X := fun N => closure {w | ∃ n ≥ N, ∃ j ∈ Finset.Icc (l n) (u n), ε / 2 ≤ f n j ∧ w = x n j}
  have hCa : Antitone C := fun N N' h => closure_mono fun w ⟨n, hn, hw⟩ => ⟨n, h.trans hn, hw⟩
  have hC0 : (Pi : Measure X) (⋂ N, C N) = 0 := by
    refine measure_mono_null (fun z hz => ?_) (ae_iff.1 (H Pi inferInstance hinv hacc))
    intro h
    obtain ⟨m, j, h1, h2, h3, h4⟩ := acc _ z fun N => mem_iInter.1 hz N
    obtain ⟨k, hk⟩ := ((h m j h1 h2 h4).eventually (gt_mem_nhds hε2)).exists
    exact absurd hk (not_lt.2 (h3 k))
  have hC1 : Tendsto (fun N => (Pi : Measure X) (C N)) atTop (𝓝 0) := by
    rw [← hC0]
    exact tendsto_measure_iInter_atTop (fun N => isClosed_closure.measurableSet.nullMeasurableSet) hCa ⟨0, measure_ne_top _ _⟩
  obtain ⟨N, hN1⟩ := (hC1.eventually (gt_mem_nhds hε2)).exists
  have h5 := eventually_lt_of_limsup_lt ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (isClosed_closure : IsClosed (C N))).trans_lt hN1)
  have h𝒰2 : ∀ᶠ n in (𝒰 : Filter ℕ), ¬ (∑ j ∈ Finset.Icc (l n) (u n), f n j) / ((u n + 1 - l n : ℕ) : ℝ≥0∞) ≤ ε := h𝒰 (mem_inf_of_right (mem_principal_self _))
  have h𝒰3 : ∀ᶠ n in (𝒰 : Filter ℕ), 0 < u n + 1 - l n := h𝒰' hN0
  have h𝒰4 : ∀ᶠ n in (𝒰 : Filter ℕ), N ≤ n := h𝒰' (eventually_ge_atTop N)
  obtain ⟨n, h6, h7, h8, h9⟩ := (h5.and (h𝒰2.and (h𝒰3.and h𝒰4))).exists
  refine h7 ?_
  rw [hπ h8, avgM_apply _ _ isClosed_closure.measurableSet] at h6
  have hn0 : ((u n + 1 - l n : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast h8.ne'
  have h10 : ∑ j ∈ Finset.Icc (l n) (u n), f n j ≤ ((u n + 1 - l n : ℕ) : ℝ≥0∞) * (ε / 2) + ∑ j ∈ Finset.Icc (l n) (u n), (C N).indicator 1 (x n j) := by
    refine (Finset.sum_le_sum (g := fun j => ε / 2 + (C N).indicator 1 (x n j)) fun j hj => ?_).trans_eq (by rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul])
    by_cases h : ε / 2 ≤ f n j
    · rw [indicator_of_mem (subset_closure ⟨n, h9, j, hj, h, rfl⟩ : x n j ∈ C N)]
      exact (hf n j).trans le_add_self
    · exact (not_le.1 h).le.trans le_self_add
  rw [div_eq_mul_inv, mul_comm]
  refine (mul_le_mul' le_rfl h10).trans ?_
  rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top _), one_mul]
  exact (add_le_add le_rfl h6.le).trans_eq (ENNReal.add_halves ε)

end AlmostSureLFPP.Avg
