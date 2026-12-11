import PositiveQMetric.Field.KernelBand
import PositiveQMetric.Field.Coarse

/-! # Fine and pinned coarse vectors for the arbitrary kernel

The algebra and support arguments retain the kernel parameter in the corresponding
`HigherDimLQGMetric.WNSplit.Vectors` lemmas. Public positive-scale adapters below take
`MemLp.toLp` only after proving integrability.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace ENNReal
namespace PositiveQMetric.KernelBand
open HigherDimLFPP (Rd WN scaleKernel bandFun bandVecM IsPairable)
open HigherDimLQGMetric
variable {d : ℕ} (K : NoiseKernel d)
include K

/-- Internal measure-level adapter, used only with proved pairability below. -/
def allScaleVector (f : Rd d → ℝ) : WN d :=
  bandVecM K.1 (Ioi 0) (posM f) (posM (-f))

/-- The fine vector `k^f_{(0,b)} = bandVecM K (0, b) (f⁺ dz) (f⁻ dz)` of a function `f`. -/
def wnsFine (b : ℝ) (f : Rd d → ℝ) : WN d :=
  bandVecM K.1 (Ioo 0 b) (posM f) (posM (-f))

/-- The coarse point vector at `x` for the cutoff `b`: `coarse(δ_x − θ) − fine(θ)`. -/
def wnsPt (b : ℝ) (x : Rd d) : WN d :=
  bandVecM K.1 (Ici b) (Measure.dirac x) (posM (theta d)) -
    bandVecM K.1 (Ioo 0 b) (posM (theta d)) 0

/-- The coarse vector of a test function: `gramVec (φ − (∫ φ) θ) − k^φ_{(0,b)}`. -/
def wnsCoarse (b : ℝ) (φ : TestRd d) : WN d := allScaleVector K (subTheta φ) - wnsFine K b φ

/-- The explicit representative of `wnsPt K b x`:
`(t, y) ↦ 1_{t ≥ b} K_t(x − y) − 1_{t ≥ b} (θ ⋆ K_t)(y) − 1_{0 < t < b} (θ ⋆ K_t)(y)`. -/
def wnsPtRep (b : ℝ) (x : Rd d) (p : ℝ × Rd d) : ℝ :=
  (Ici b).indicator (fun t => scaleKernel K.1 t (x - p.2)) p.1 -
    wnsFn K (Ici b) (theta d : Rd d → ℝ) p - wnsFn K (Ioo 0 b) (theta d : Rd d → ℝ) p

/-! ## Pairability -/

theorem wns_isPairable_theta_fine [NeZero d] {b : ℝ} (hb : 0 < b) :
    IsPairable K.1 (Ioo 0 b) (posM (theta d)) 0 := by
  obtain ⟨Mθ, hθ⟩ := wns_exists_isBddSupp_theta (d := d)
  rw [IsPairable, HigherDimLFPP.bandFun_zero_measure, sub_zero,
    bandFun_posM_eq_wnsFn K hθ wns_theta_nonneg]
  exact memLp_wnsFn_theta K hb

theorem memLp_wnsFn_fine [NeZero d] {b : ℝ} (hb : 0 < b) (φ : TestRd d) :
    MemLp (wnsFn K (Ioo 0 b) (φ : Rd d → ℝ)) 2 volume := by
  obtain ⟨M, D, hS⟩ := exists_isBddSupp_subTheta φ
  have h1 : MemLp (wnsFn K (Ioo 0 b) (subTheta φ)) 2 volume :=
    memLp_wnsFn_of_subset K measurableSet_Ioo Ioo_subset_Ioi_self
      (memLp_wnsFn_Ioi K hS (integral_subTheta φ))
  have h2 := memLp_wnsFn_theta K (d := d) hb
  have hφi : Integrable (φ : Rd d → ℝ) := integrable_testOn φ
  have hθi : Integrable (theta d : Rd d → ℝ) := integrable_testOn (theta d)
  have e : wnsFn K (Ioo 0 b) (φ : Rd d → ℝ) =
      wnsFn K (Ioo 0 b) (subTheta φ) + (∫ y, φ y) • wnsFn K (Ioo 0 b) (theta d : Rd d → ℝ) := by
    funext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, wnsFn]
    by_cases ht : p.1 ∈ Ioo 0 b
    · rw [indicator_of_mem ht, indicator_of_mem ht, indicator_of_mem ht,
        show subTheta φ = fun z => φ z - (∫ y, φ y) * theta d z from rfl,
        wnsConv_sub_mul K p.1 p.2 hφi hθi]
      ring
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, indicator_of_notMem ht]
      ring
  rw [e]
  exact h1.add (h2.const_smul _)

theorem wns_isPairable_fine [NeZero d] {b : ℝ} (hb : 0 < b) (φ : TestRd d) :
    IsPairable K.1 (Ioo 0 b) (posM φ) (posM (-(φ : Rd d → ℝ))) := by
  obtain ⟨M, D, hφ'⟩ := exists_isBddSupp_testOn φ
  have hφ : IsBddSupp (φ : Rd d → ℝ) M D := hφ'
  rw [IsPairable, bandFun_posM_sub_eq_wnsFn K hφ]
  exact memLp_wnsFn_fine K hb φ

theorem wns_isPairable_pt {b : ℝ} (hb : 0 < b) (x : Rd d) :
    IsPairable K.1 (Ici b) (Measure.dirac x) (posM (theta d)) := by
  obtain ⟨Mθ, hθ⟩ := wns_exists_isBddSupp_theta (d := d)
  have := isFiniteMeasure_posM hθ
  refine HigherDimLFPP.isPairable_of_subset_Ici K.2 measurableSet_Ici hb subset_rfl
    _ _ ?_ (D := max ‖x‖ 1) ?_ ?_
  · rw [posM_real_univ_of_nonneg hθ wns_theta_nonneg, integral_theta, probReal_univ]
  · exact (ae_dirac_iff (measurableSet_le continuous_norm.measurable measurable_const)).2
      (le_max_left _ _)
  · exact (ae_posM_norm_le hθ).mono fun z hz => hz.trans (le_max_right _ _)

/-! ## Representatives -/

theorem coeFn_wnsFine [NeZero d] {b : ℝ} (hb : 0 < b) (φ : TestRd d) :
    (wnsFine K b φ : ℝ × Rd d → ℝ) =ᵐ[volume] wnsFn K (Ioo 0 b) (φ : Rd d → ℝ) := by
  obtain ⟨M, D, hφ'⟩ := exists_isBddSupp_testOn φ
  have hφ : IsBddSupp (φ : Rd d → ℝ) M D := hφ'
  have h := HigherDimLFPP.coeFn_bandVecM (wns_isPairable_fine K hb φ)
  rw [bandFun_posM_sub_eq_wnsFn K hφ] at h
  exact h

theorem wns_coeFn_gramVec_subTheta [NeZero d] (φ : TestRd d) :
    (allScaleVector K (subTheta φ) : ℝ × Rd d → ℝ) =ᵐ[volume] wnsFn K (Ioi 0) (subTheta φ) := by
  obtain ⟨M, D, hS⟩ := exists_isBddSupp_subTheta φ
  have h := HigherDimLFPP.coeFn_bandVecM (wns_isPairable_Ioi_posM K hS (integral_subTheta φ))
  rw [bandFun_posM_sub_eq_wnsFn K hS] at h
  exact h

theorem wns_bandFun_dirac_apply (S : Set ℝ) (x : Rd d) (p : ℝ × Rd d) :
    bandFun K.1 S (Measure.dirac x) p =
      S.indicator (fun t => scaleKernel K.1 t (x - p.2)) p.1 := by
  simp only [HigherDimLFPP.bandFun_apply, HigherDimLFPP.scaleConv, integral_dirac]

theorem coeFn_wnsPt [NeZero d] {b : ℝ} (hb : 0 < b) (x : Rd d) :
    (wnsPt K b x : ℝ × Rd d → ℝ) =ᵐ[volume] wnsPtRep K b x := by
  obtain ⟨Mθ, hθ⟩ := wns_exists_isBddSupp_theta (d := d)
  filter_upwards [Lp.coeFn_sub
      (bandVecM K.1 (Ici b) (Measure.dirac x) (posM (theta d)))
      (bandVecM K.1 (Ioo 0 b) (posM (theta d)) 0),
    HigherDimLFPP.coeFn_bandVecM (wns_isPairable_pt K hb x),
    HigherDimLFPP.coeFn_bandVecM (wns_isPairable_theta_fine K (d := d) hb)] with p h1 h2 h3
  simp only [wnsPt]
  rw [h1, Pi.sub_apply, h2, h3]
  simp only [Pi.sub_apply, HigherDimLFPP.bandFun_zero_measure, Pi.zero_apply, sub_zero,
    wnsPtRep]
  rw [bandFun_posM_eq_wnsFn K hθ wns_theta_nonneg, bandFun_posM_eq_wnsFn K hθ wns_theta_nonneg,
    wns_bandFun_dirac_apply K]

theorem measurable_wnsPtRep (b : ℝ) :
    Measurable fun q : Rd d × (ℝ × Rd d) => wnsPtRep K b q.1 q.2 := by
  classical
  obtain ⟨Mθ, hθ⟩ := wns_exists_isBddSupp_theta (d := d)
  have hκ := K.2
  have hK : Measurable fun q : Rd d × (ℝ × Rd d) => scaleKernel K.1 q.2.1 (q.1 - q.2.2) := by
    unfold scaleKernel
    exact (measurable_snd.fst.pow_const _).mul (hκ.continuous.measurable.comp
      (measurable_snd.fst.inv.smul (measurable_fst.sub measurable_snd.snd)))
  have h1 : Measurable fun q : Rd d × (ℝ × Rd d) =>
      (Ici b).indicator (fun t => scaleKernel K.1 t (q.1 - q.2.2)) q.2.1 := by
    simp only [indicator_apply]
    exact Measurable.ite (measurableSet_Ici.preimage measurable_snd.fst) hK measurable_const
  exact (h1.sub ((measurable_wnsFn K measurableSet_Ici hθ).comp measurable_snd)).sub
    ((measurable_wnsFn K measurableSet_Ioo hθ).comp measurable_snd)

/-- **The coarse vector is the integral of the point vectors** (pointwise identity of
representatives): `∫ φ(x) wnsPtRep K b x p dx = wnsFn K (0, ∞) (φ − (∫ φ) θ) p − wnsFn K (0, b) φ p`. -/
theorem integral_mul_wnsPtRep {b : ℝ} (hb : 0 < b) (φ : TestRd d) (p : ℝ × Rd d) :
    ∫ x, φ x * wnsPtRep K b x p =
      wnsFn K (Ioi 0) (subTheta φ) p - wnsFn K (Ioo 0 b) (φ : Rd d → ℝ) p := by
  obtain ⟨t, y⟩ := p
  have hφi : Integrable (φ : Rd d → ℝ) := integrable_testOn φ
  have hθi : Integrable (theta d : Rd d → ℝ) := integrable_testOn (theta d)
  have hsub : wnsConv K t y (subTheta φ) =
      wnsConv K t y (φ : Rd d → ℝ) - (∫ y, φ y) * wnsConv K t y (theta d : Rd d → ℝ) := by
    rw [show subTheta φ = fun z => φ z - (∫ y, φ y) * theta d z from rfl,
      wnsConv_sub_mul K t y hφi hθi]
  rcases lt_or_ge t b with htb | hbt
  · have h1 : t ∉ Ici b := fun h => absurd (mem_Ici.1 h) (not_le.2 htb)
    rcases le_or_gt t 0 with ht0 | ht0
    · have h2 : t ∉ Ioo 0 b := fun h => absurd h.1 (not_lt.2 ht0)
      have h3 : t ∉ Ioi 0 := fun h => absurd (mem_Ioi.1 h) (not_lt.2 ht0)
      have e : (fun x => φ x * wnsPtRep K b x (t, y)) = fun _ => 0 := by
        funext x
        simp only [wnsPtRep, wnsFn, indicator_of_notMem h1, indicator_of_notMem h2, sub_self,
          mul_zero]
      rw [e, integral_zero]
      simp only [wnsFn, indicator_of_notMem h2, indicator_of_notMem h3, sub_self]
    · have h2 : t ∈ Ioo 0 b := ⟨ht0, htb⟩
      have h3 : t ∈ Ioi 0 := ht0
      have e : (fun x => φ x * wnsPtRep K b x (t, y)) =
          fun x => -wnsConv K t y (theta d : Rd d → ℝ) * φ x := by
        funext x
        simp only [wnsPtRep, wnsFn, indicator_of_notMem h1, indicator_of_mem h2]
        ring
      rw [e, integral_const_mul]
      simp only [wnsFn, indicator_of_mem h2, indicator_of_mem h3]
      rw [hsub]
      ring
  · have h1 : t ∈ Ici b := hbt
    have h2 : t ∉ Ioo 0 b := fun h => absurd h.2 (not_lt.2 hbt)
    have h3 : t ∈ Ioi 0 := lt_of_lt_of_le hb hbt
    have e : (fun x => φ x * wnsPtRep K b x (t, y)) =
        fun x => scaleKernel K.1 t (x - y) * φ x -
          wnsConv K t y (theta d : Rd d → ℝ) * φ x := by
      funext x
      simp only [wnsPtRep, wnsFn, indicator_of_mem h1, indicator_of_notMem h2]
      ring
    rw [e, integral_sub (integrable_scaleKernel_mul_wns K t y hφi) (hφi.const_mul _),
      integral_const_mul]
    simp only [wnsFn, indicator_of_mem h3, indicator_of_notMem h2, sub_zero]
    rw [hsub]
    unfold wnsConv
    ring

theorem coeFn_wnsCoarse [NeZero d] {b : ℝ} (hb : 0 < b) (φ : TestRd d) :
    (wnsCoarse K b φ : ℝ × Rd d → ℝ) =ᵐ[volume] fun p => ∫ x, φ x * wnsPtRep K b x p := by
  filter_upwards [Lp.coeFn_sub (allScaleVector K (subTheta φ)) (wnsFine K b φ), wns_coeFn_gramVec_subTheta K φ,
    coeFn_wnsFine K hb φ] with p h1 h2 h3
  rw [wnsCoarse, h1, Pi.sub_apply, h2, h3, integral_mul_wnsPtRep K hb φ p]

/-! ## Finite range of the fine vectors -/

/-- **Finite range** (MA3 D-WN′ (2)): if `tsupport φ ⊆ B(w, ρ)` then `k^φ_{(0,b)}` vanishes a.e.
outside `(0, b) × B(w, ρ + ρ₀ b)`. -/
theorem ae_wnsFine_eq_zero [NeZero d] {b : ℝ} (hb : 0 < b) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρ : ∀ v : Rd d, ρ₀ ≤ ‖v‖ → K.1 v = 0) (φ : TestRd d) {w : Rd d} {ρ : ℝ}
    (hφ : tsupport (φ : Rd d → ℝ) ⊆ ball w ρ) :
    ∀ᵐ p ∂(volume : Measure (ℝ × Rd d)), p ∉ Ioo 0 b ×ˢ ball w (ρ + ρ₀ * b) →
      (wnsFine K b φ : ℝ × Rd d → ℝ) p = 0 := by
  filter_upwards [coeFn_wnsFine K hb φ] with p hp hpn
  rw [hp]
  by_cases ht : p.1 ∈ Ioo 0 b
  · have hy : ρ + ρ₀ * b ≤ ‖p.2 - w‖ := by
      by_contra h
      exact hpn (mem_prod.2 ⟨ht, by rw [mem_ball, dist_eq_norm]; exact not_le.1 h⟩)
    refine wnsFn_eq_zero_of_far K subset_rfl hρ₀ hρ (fun z hz => ?_) hy
    have h := hφ (subset_tsupport _ hz)
    rwa [mem_ball, dist_eq_norm] at h
  · simp only [wnsFn, indicator_of_notMem ht]


end PositiveQMetric.KernelBand
