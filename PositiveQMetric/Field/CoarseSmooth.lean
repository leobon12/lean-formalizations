import PositiveQMetric.Field.CoarseRegularity
import PositiveQMetric.Field.CoarseDifferenceQuotients
import PositiveQMetric.Field.CoarseAssembly
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Smooth versions of the large-scale field -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric Topology

namespace PositiveQMetric

/-- Euclidean coordinate directions used for the countable family of all partial derivatives. -/
def coarseCoordinate {d : ℕ} (i : Fin d) : Space d := WithLp.toLp 2 (Pi.single i (1 : ℝ))

/-- Order zero is the anchored field (2.2); positive orders are its literal derivative vectors. -/
def coarseJetVector {d : ℕ} (K : NoiseKernel d) :
    (n : ℕ) → (Fin n → Fin d) → Space d → WhiteNoiseIndex d
  | 0, _, x => coarseVector K ⟨1, zero_lt_one⟩ x
  | n + 1, v, x => coarseDerivativeVector K n (fun j => coarseCoordinate (v j)) x

theorem coarseJetVector_add_smul_sub {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin n → Fin d) (i : Fin d) (x : Space d) (h : ℝ) :
    coarseJetVector K n v (x + h • coarseCoordinate i) - coarseJetVector K n v x =
      h • coarseDQVector K n (fun j => coarseCoordinate (v j)) (coarseCoordinate i) x h := by
  cases n with
  | zero =>
    have hv : (fun j : Fin 0 => coarseCoordinate (v j)) = Fin.elim0 := by
      funext j
      exact Fin.elim0 j
    simpa only [coarseJetVector, hv] using coarseVector_add_smul_sub K (coarseCoordinate i) x h
  | succ n =>
    exact coarseDerivativeVector_add_smul_sub K n (fun j => coarseCoordinate (v j))
      (coarseCoordinate i) x h

theorem coarseJetVector_DQ_zero {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin n → Fin d) (i : Fin d) (x : Space d) :
    coarseDQVector K n (fun j => coarseCoordinate (v j)) (coarseCoordinate i) x 0 =
      coarseJetVector K (n + 1) (Fin.cons i v) x := by
  rw [coarseDQVector_zero]
  have hv : (fun j : Fin (n + 1) => coarseCoordinate ((Fin.cons i v : Fin (n + 1) → Fin d) j)) =
      (Fin.cons (coarseCoordinate i) (fun j : Fin n => coarseCoordinate (v j)) :
        Fin (n + 1) → Space d) := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  simp only [coarseJetVector, hv]

theorem exists_coarseJetVersions {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) :
    ∃ Y : (n : ℕ) → (Fin n → Fin d) → Space d → Ω → ℝ,
      (∀ n v ω, Continuous fun x => Y n v x ω) ∧
      (∀ n v x, Measurable (Y n v x)) ∧
      ∀ n v x, Y n v x =ᵐ[P] W (coarseJetVector K n v x) := by
  have he : ∀ n : ℕ, ∀ v : Fin n → Fin d,
      ∃ Y : Space d → Ω → ℝ, (∀ ω, Continuous fun x => Y x ω) ∧
        (∀ x, Measurable (Y x)) ∧ ∀ x, Y x =ᵐ[P] W (coarseJetVector K n v x) := by
    intro n v
    cases n with
    | zero =>
      obtain ⟨g, hg⟩ := exists_coarseVersion hW K
      exact ⟨g, hg.continuous, hg.measurable, hg.ae_eq⟩
    | succ n => exact exists_coarseDerivativeVersion hW K n (fun j => coarseCoordinate (v j))
  classical
  let Y := fun n v => Classical.choose (he n v)
  exact ⟨Y, fun n v => (Classical.choose_spec (he n v)).1,
    fun n v => (Classical.choose_spec (he n v)).2.1,
    fun n v => (Classical.choose_spec (he n v)).2.2⟩

theorem norm_fin_tail_le {d : ℕ} (q : Fin (d + 1) → ℝ) : ‖Fin.tail q‖ ≤ ‖q‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg q)).2
  intro i
  exact norm_le_pi_norm q i.succ

/-- Jointly continuous difference-quotient processes, including their values at zero. -/
theorem exists_coarseDQVersion {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (n : ℕ) (v : Fin n → Space d) (e : Space d) :
    ∃ D : Space d → ℝ → Ω → ℝ,
      (∀ ω, Continuous fun p : Space d × ℝ => D p.1 p.2 ω) ∧
      (∀ x h, Measurable (D x h)) ∧
      ∀ x h, D x h =ᵐ[P] W (coarseDQVector K n v e x h) := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_kernelDerivative K (n + 1) (Fin.cons e v))
    (contDiff_kernelDerivative K (n + 1) (Fin.cons e v))
    (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])
  obtain ⟨ρ, hρ0, hρ⟩ := exists_derivative_support_radius K (n + 1) (Fin.cons e v)
  set u : (Fin (d + 1) → ℝ) → WhiteNoiseIndex d :=
    fun q => coarseDQVector K n v e (WithLp.toLp 2 (Fin.tail q)) (q 0)
  have hu : ∀ R : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ q ∈ QuantumZipper.KolmD.boxD R,
      ∀ q' ∈ QuantumZipper.KolmD.boxD R, ‖u q - u q'‖ ^ 2 ≤ c * ‖q - q'‖ ^ 2 := by
    intro R
    set S : ℝ := (√(d : ℝ) + ‖e‖) * R
    set A : ℝ := (L : ℝ) * (√(d : ℝ) + ‖e‖) *
      ‖coarseEnvelopeVector (d := d) (S + ρ)‖
    refine ⟨A ^ 2, sq_nonneg _, fun q hq q' hq' => ?_⟩
    have hqr : ∀ a ∈ QuantumZipper.KolmD.boxD R,
        ‖(WithLp.toLp 2 (Fin.tail a) : Space d)‖ + |a 0| * ‖e‖ ≤ S := by
      intro a ha
      have haR : ‖a‖ ≤ (R : ℝ) := (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)).2 ha
      have ht := (norm_toLp_le_sqrt_dim_mul_norm (Fin.tail a)).trans
        (mul_le_mul_of_nonneg_left ((norm_fin_tail_le a).trans haR) (Real.sqrt_nonneg _))
      have h0 : |a 0| ≤ R := ha 0
      calc
        _ ≤ √(d : ℝ) * R + (R : ℝ) * ‖e‖ :=
          add_le_add ht (mul_le_mul_of_nonneg_right h0 (norm_nonneg _))
        _ = S := by dsimp only [S]; ring
    have hb := norm_coarseDQVector_sub_le K n v e hL hρ (hqr q hq) (hqr q' hq')
    have hx : ‖(WithLp.toLp 2 (Fin.tail q) : Space d) - WithLp.toLp 2 (Fin.tail q')‖ ≤
        √(d : ℝ) * ‖q - q'‖ := by
      rw [← WithLp.toLp_sub]
      exact (norm_toLp_le_sqrt_dim_mul_norm (Fin.tail (q - q'))).trans
        (mul_le_mul_of_nonneg_left (norm_fin_tail_le (q - q')) (Real.sqrt_nonneg _))
    have hh : |q 0 - q' 0| ≤ ‖q - q'‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q - q') 0
    have hb' : ‖u q - u q'‖ ≤ A * ‖q - q'‖ := by
      refine hb.trans ?_
      calc
        _ ≤ ((L : ℝ) * (√(d : ℝ) * ‖q - q'‖ + ‖q - q'‖ * ‖e‖)) *
            ‖coarseEnvelopeVector (d := d) (S + ρ)‖ := by gcongr
        _ = A * ‖q - q'‖ := by dsimp only [A]; ring
    calc
      ‖u q - u q'‖ ^ 2 ≤ (A * ‖q - q'‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb' 2
      _ = A ^ 2 * ‖q - q'‖ ^ 2 := mul_pow _ _ _
  obtain ⟨Y, hYc, hYm, hY⟩ := exists_whiteNoiseVersion_of_local_bound hW u hu
  have hp : Continuous fun p : Space d × ℝ =>
      (Fin.cons p.2 (WithLp.ofLp p.1) : Fin (d + 1) → ℝ) := by
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.cons_zero] using (continuous_snd : Continuous fun p : Space d × ℝ => p.2)
    · simpa only [Fin.cons_succ, Function.comp_def] using (continuous_apply i).comp
        ((PiLp.continuous_ofLp 2 _).comp (continuous_fst : Continuous fun p : Space d × ℝ => p.1))
  refine ⟨fun x h => Y (Fin.cons h (WithLp.ofLp x)), fun ω => (hYc ω).comp hp,
    fun x h => hYm _, fun x h => ?_⟩
  simpa only [u, Fin.tail_cons, Fin.cons_zero, WithLp.toLp_ofLp] using
    hY (Fin.cons h (WithLp.ofLp x))

private theorem ae_forall_eq_continuous {T Ω : Type*} [TopologicalSpace T] [TopologicalSpace.SeparableSpace T]
    [MeasurableSpace Ω] {P : Measure Ω} {X Y : T → Ω → ℝ}
    (hX : ∀ ω, Continuous fun t => X t ω) (hY : ∀ ω, Continuous fun t => Y t ω)
    (he : ∀ t, X t =ᵐ[P] Y t) : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense T
  have : Countable S := hSc.to_subtype
  have h : ∀ᵐ ω ∂P, ∀ t : S, X t ω = Y t ω := ae_all_iff.2 fun t => he t
  filter_upwards [h] with ω hω
  have ht := Continuous.ext_on hSd (hX ω) (hY ω) fun t ht => hω ⟨t, ht⟩
  exact fun t => congrFun ht t

theorem ae_coarseJet_increment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (n : ℕ) (v : Fin n → Fin d) (i : Fin d)
    {Y : Space d → Ω → ℝ} (hYc : ∀ ω, Continuous fun x => Y x ω)
    (hY : ∀ x, Y x =ᵐ[P] W (coarseJetVector K n v x))
    {D : Space d → ℝ → Ω → ℝ}
    (hDc : ∀ ω, Continuous fun p : Space d × ℝ => D p.1 p.2 ω)
    (hD : ∀ x h, D x h =ᵐ[P]
      W (coarseDQVector K n (fun j => coarseCoordinate (v j)) (coarseCoordinate i) x h)) :
    ∀ᵐ ω ∂P, ∀ (x : Space d) (h : ℝ),
      Y (x + h • coarseCoordinate i) ω - Y x ω = h * D x h ω := by
  have he : ∀ p : Space d × ℝ,
      (fun ω => Y (p.1 + p.2 • coarseCoordinate i) ω - Y p.1 ω) =ᵐ[P]
        fun ω => p.2 * D p.1 p.2 ω := by
    intro p
    have hs := hW.sub_ae (coarseJetVector K n v (p.1 + p.2 • coarseCoordinate i))
      (coarseJetVector K n v p.1)
    rw [coarseJetVector_add_smul_sub] at hs
    filter_upwards [hY (p.1 + p.2 • coarseCoordinate i), hY p.1, hD p.1 p.2, hs,
      hW.smul_ae p.2 (coarseDQVector K n (fun j => coarseCoordinate (v j))
        (coarseCoordinate i) p.1 p.2)] with ω h1 h2 h3 h4 h5
    rw [h1, h2, h3]
    exact h4.symm.trans h5
  have h := ae_forall_eq_continuous
    (fun ω => ((hYc ω).comp (continuous_fst.add (continuous_snd.smul continuous_const))).sub
      ((hYc ω).comp continuous_fst))
    (fun ω => continuous_snd.mul (hDc ω)) he
  filter_upwards [h] with ω hω x a
  exact hω (x, a)

theorem ae_coarseJet_DQ_zero {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (K : NoiseKernel d) (n : ℕ) (v : Fin n → Fin d) (i : Fin d)
    {Y : Space d → Ω → ℝ} (hYc : ∀ ω, Continuous fun x => Y x ω)
    (hY : ∀ x, Y x =ᵐ[P] W (coarseJetVector K (n + 1) (Fin.cons i v) x))
    {D : Space d → ℝ → Ω → ℝ}
    (hDc : ∀ ω, Continuous fun p : Space d × ℝ => D p.1 p.2 ω)
    (hD : ∀ x h, D x h =ᵐ[P]
      W (coarseDQVector K n (fun j => coarseCoordinate (v j)) (coarseCoordinate i) x h)) :
    ∀ᵐ ω ∂P, ∀ x : Space d, D x 0 ω = Y x ω := by
  apply ae_forall_eq_continuous
    (fun ω => (hDc ω).comp (continuous_id.prodMk continuous_const)) hYc
  intro x
  have h := hD x 0
  rw [coarseJetVector_DQ_zero] at h
  exact h.trans (hY x).symm

/-- The smooth version asserted after (2.2), for every admissible source kernel and the
original white noise. All derivative versions are placed on one countable full event. -/
theorem exists_smooth_coarseVersion {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) :
    ∃ g : Space d → Ω → ℝ, IsCoarseVersion P W K g ∧
      ∀ ω, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => g x ω) := by
  classical
  obtain ⟨Y, hYc, hYm, hY⟩ := exists_coarseJetVersions hW K
  have hDe : ∀ n : ℕ, ∀ v : Fin n → Fin d, ∀ i : Fin d,
      ∃ D : Space d → ℝ → Ω → ℝ,
        (∀ ω, Continuous fun p : Space d × ℝ => D p.1 p.2 ω) ∧
        (∀ x h, Measurable (D x h)) ∧
        ∀ x h, D x h =ᵐ[P]
          W (coarseDQVector K n (fun j => coarseCoordinate (v j)) (coarseCoordinate i) x h) :=
    fun n v i => exists_coarseDQVersion hW K n (fun j => coarseCoordinate (v j)) (coarseCoordinate i)
  choose D hDc hDm hD using hDe
  have hinc : ∀ᵐ ω ∂P, ∀ (n : ℕ) (v : Fin n → Fin d) (i : Fin d) (x : Space d) (h : ℝ),
      Y n v (x + h • coarseCoordinate i) ω - Y n v x ω = h * D n v i x h ω := by
    exact ae_all_iff.2 fun n => ae_all_iff.2 fun v => ae_all_iff.2 fun i =>
      ae_coarseJet_increment hW K n v i (hYc n v) (hY n v) (hDc n v i) (hD n v i)
  have hzero : ∀ᵐ ω ∂P, ∀ (n : ℕ) (v : Fin n → Fin d) (i : Fin d) (x : Space d),
      D n v i x 0 ω = Y (n + 1) (Fin.cons i v) x ω := by
    exact ae_all_iff.2 fun n => ae_all_iff.2 fun v => ae_all_iff.2 fun i =>
      ae_coarseJet_DQ_zero K n v i (hYc (n + 1) (Fin.cons i v))
        (hY (n + 1) (Fin.cons i v)) (hDc n v i) (hD n v i)
  let A : Ω → Prop := fun ω =>
    (∀ (n : ℕ) (v : Fin n → Fin d) (i : Fin d) (x : Space d) (h : ℝ),
      Y n v (x + h • coarseCoordinate i) ω - Y n v x ω = h * D n v i x h ω) ∧
    (∀ (n : ℕ) (v : Fin n → Fin d) (i : Fin d) (x : Space d),
      D n v i x 0 ω = Y (n + 1) (Fin.cons i v) x ω)
  let B : Set Ω := {ω | ¬ A ω}
  let G : Set Ω := (toMeasurable P B)ᶜ
  have hGm : MeasurableSet G := (measurableSet_toMeasurable P B).compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    rw [ae_iff]
    have he : {a | a ∉ G} = toMeasurable P B := by
      ext a
      simp only [G, mem_compl_iff, not_not, Set.mem_setOf_eq]
    rw [he, measure_toMeasurable]
    exact ae_iff.mp (hinc.and hzero)
  have hGt : ∀ ω ∈ G, A ω := by
    intro ω hω
    by_contra hn
    exact hω (subset_toMeasurable P B hn)
  let F : (n : ℕ) → (Fin n → Fin d) → Space d → Ω → ℝ :=
    fun n v x => G.indicator (Y n v x)
  have hFc : ∀ n v ω, Continuous fun x => F n v x ω := by
    intro n v ω
    by_cases hω : ω ∈ G
    · simpa only [F, indicator_of_mem hω] using hYc n v ω
    · simp only [F, indicator_of_notMem hω]
      exact continuous_const
  have hFd : ∀ ω n v i x, HasDerivAt
      (fun t : ℝ => F n v (x + t • coarseCoordinate i) ω)
        (F (n + 1) (Fin.cons i v) x ω) 0 := by
    intro ω n v i x
    by_cases hω : ω ∈ G
    · simp only [F, indicator_of_mem hω]
      have hlim : Tendsto (fun t : ℝ => D n v i x t ω) (𝓝 0)
          (𝓝 (Y (n + 1) (Fin.cons i v) x ω)) := by
        have hc : Continuous fun t : ℝ => D n v i x t ω :=
          (hDc n v i ω).comp ((continuous_const : Continuous fun _ : ℝ => x).prodMk continuous_id)
        have ht := hc.tendsto (0 : ℝ)
        rwa [(hGt ω hω).2 n v i x] at ht
      apply hasDerivAt_iff_tendsto_slope.2
      apply (hlim.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ (0 : ℝ) := ht
      simp only [slope, sub_zero, zero_smul, add_zero, smul_eq_mul, vsub_eq_sub]
      rw [(hGt ω hω).1 n v i x t]
      field_simp [ht0]
    · simp only [F, indicator_of_notMem hω]
      exact hasDerivAt_const 0 0
  refine ⟨fun x => F 0 Fin.elim0 x, ⟨hFc 0 Fin.elim0,
    fun x => (hYm 0 Fin.elim0 x).indicator hGm, fun x => ?_⟩, fun ω => ?_⟩
  · filter_upwards [hGae, hY 0 Fin.elim0 x] with ω hω heq
    simpa only [F, indicator_of_mem hω, coarseJetVector, coarseIntegral] using heq
  · exact contDiff_of_continuous_coordinate_derivatives
      (fun n v x => F n v x ω) (fun n v => hFc n v ω) (hFd ω)

end PositiveQMetric
