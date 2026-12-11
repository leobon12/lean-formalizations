import ParameterizedWalk.Capacity.FineSupportQuasiOpen

/-!
# Full support charges every neighbourhood: step 1 of bridge B2 (packet PW2-C1)

Let `µ` have the decay condition on a bounded open `D ⊆ ℝ^d`, `d ≥ 2`, and let the PCAF `A = measurePCAF µ D` have full
support (`HasFullSupport D A`). Let `G ⊆ O` be open with `µ(O \ G) = 0`, `B̄_R(z) ⊆ D`, `r < R`, and let
`K_m = innerSet (G ∩ B_r(z)) m` be the compact sets increasing to `G ∩ B_r(z)`. Then for every compact
`K ⊆ O ∩ B_r(z)` some `m` gives

  `u_m = E_·[e^{-m A^{(m)}_{T}}] < 1/2` on `K`  (`exists_feynmanKacValue_innerSet_lt_on`),

where `A^{(m)} = measurePCAF (µ|_{K_m}) D` and `T` is the exit time from `B_R(z)`. This is the probabilistic input of
bridge B2: `1 - u_m` is the Green potential of a measure carried by `K_m ⊆ G`, and it exceeds `1/2` on `K`.

Proof. For `x ∈ O ∩ B_r(z)`:
* `A = A^{µ|_{O ∩ B_r}}` before the exit from `O ∩ B_r(z)` (`measurePCAF_restrict_eq`), and `µ|_{O ∩ B_r} = µ|_{G'}`,
  `G' = G ∩ B_r(z)`; full support gives `A^{µ|_{G'}}_T > 0` a.s.;
* `A^{µ|_{G'}} = A^{(m)} + A^{µ|_{G' \ K_m}}` a.s. (`ae_measurePCAF_add`), and `E_x[A^{µ|_{G' \ K_m}}_T] ≤
  ∫_{B_R} G_{B_R}(x,·) d(µ|_{G' \ K_m}) → 0` (Revuz formula and the finiteness of the Green potential);
* `u_m(x) ≤ P(A^{µ|_{G'}}_T ≤ 2η) + P(A^{µ|_{G'\K_m}}_T > η) + e^{-mη}`;
* `u_m` is continuous and decreasing in `m`, so a compactness argument gives one `m` for all of `K`.
-/

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### Additivity of the PCAF in the measure -/

/-- Where the approximations of both measures converge, the PCAF is additive in the measure. -/
theorem measurePCAF_add_of_tendsto (hd : 1 ≤ d) {μ₁ μ₂ : Measure (Euc d)} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] {D : Set (Euc d)} {f : BrownianPath d} {t : ℝ≥0} {L₁ L₂ : ℝ}
    (h₁ : Tendsto (fun k => pcafApprox μ₁ (dyadicScale k) D f t) atTop (𝓝 L₁))
    (h₂ : Tendsto (fun k => pcafApprox μ₂ (dyadicScale k) D f t) atTop (𝓝 L₂)) :
    measurePCAF (μ₁ + μ₂) D f t = measurePCAF μ₁ D f t + measurePCAF μ₂ D f t := by
  have hL₁ : 0 ≤ L₁ := ge_of_tendsto' h₁ fun k => pcafApprox_nonneg hd (dyadicScale_ne_zero k) f t
  have hL₂ : 0 ≤ L₂ := ge_of_tendsto' h₂ fun k => pcafApprox_nonneg hd (dyadicScale_ne_zero k) f t
  have h₁₂ : Tendsto (fun k => pcafApprox (μ₁ + μ₂) (dyadicScale k) D f t) atTop (𝓝 (L₁ + L₂)) :=
    (h₁.add h₂).congr fun k => (pcafApprox_add_measure hd (dyadicScale_ne_zero k)).symm
  rw [measurePCAF_eq_toNNReal_of_tendsto h₁₂, measurePCAF_eq_toNNReal_of_tendsto h₁,
    measurePCAF_eq_toNNReal_of_tendsto h₂, Real.toNNReal_add hL₁ hL₂]

/-- **Additivity in the measure**, almost surely and at all times. -/
theorem ae_measurePCAF_add (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {μ₁ μ₂ : Measure (Euc d)} {δ C : ℝ} (hμ₁ : μ₁ Dᶜ = 0) (hμ₂ : μ₂ Dᶜ = 0) (h₁ : DecayCondition D μ₁ δ C)
    (h₂ : DecayCondition D μ₂ δ C) {x : Euc d} (hx : x ∈ D) :
    ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0, measurePCAF (μ₁ + μ₂) D (startAt x ω) t =
      measurePCAF μ₁ D (startAt x ω) t + measurePCAF μ₂ D (startAt x ω) t := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hfin₁, R₁, A₁, hA₁, hDR₁, hμR₁, hglobal₁⟩ := h₁.setup hd1 hDb hμ₁
  obtain ⟨hfin₂, R₂, A₂, hA₂, hDR₂, hμR₂, hglobal₂⟩ := h₂.setup hd1 hDb hμ₂
  filter_upwards [ae_tendstoUniformly_pcafApprox hd hμR₁ hA₁.le h₁.1 h₁.2.1 hglobal₁ hD hDR₁ hx,
    ae_tendstoUniformly_pcafApprox hd hμR₂ hA₂.le h₂.1 h₂.2.1 hglobal₂ hD hDR₂ hx] with ω hω₁ hω₂ t
  obtain ⟨ℓ₁, hℓ₁⟩ := hω₁
  obtain ⟨ℓ₂, hℓ₂⟩ := hω₂
  exact measurePCAF_add_of_tendsto hd1 (hℓ₁.tendsto_at t) (hℓ₂.tendsto_at t)

/-! ### Compact sets exhausting an open set -/

/-- `K_m = {x : 1/(m+1) ≤ dist(x, Sᶜ)}`. -/
def innerSet (S : Set (Euc d)) (m : ℕ) : Set (Euc d) :=
  {x | 1 / ((m : ℝ) + 1) ≤ infDist x Sᶜ}

theorem isClosed_innerSet (S : Set (Euc d)) (m : ℕ) : IsClosed (innerSet S m) :=
  isClosed_le continuous_const (continuous_infDist_pt _)

theorem innerSet_subset (S : Set (Euc d)) (m : ℕ) : innerSet S m ⊆ S := by
  intro x hx
  by_contra hxS
  have h0 : infDist x Sᶜ = 0 := infDist_zero_of_mem hxS
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hx' : 1 / ((m : ℝ) + 1) ≤ infDist x Sᶜ := hx
  linarith

theorem innerSet_mono (S : Set (Euc d)) : Monotone (innerSet S) := by
  intro m m' hmm' x hx
  have hx' : 1 / ((m : ℝ) + 1) ≤ infDist x Sᶜ := hx
  show 1 / ((m' : ℝ) + 1) ≤ infDist x Sᶜ
  refine le_trans ?_ hx'
  have : (m : ℝ) ≤ m' := by exact_mod_cast hmm'
  gcongr

theorem exists_mem_innerSet {S : Set (Euc d)} (hS : IsOpen S) (hSc : Sᶜ.Nonempty) {x : Euc d} (hx : x ∈ S) :
    ∃ m : ℕ, x ∈ innerSet S m := by
  have hpos : 0 < infDist x Sᶜ := (hS.isClosed_compl.notMem_iff_infDist_pos hSc).1 fun h => h hx
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
  exact ⟨m, hm.le⟩

theorem isCompact_innerSet {S : Set (Euc d)} (hS : Bornology.IsBounded S) (m : ℕ) : IsCompact (innerSet S m) :=
  isCompact_of_isClosed_isBounded (isClosed_innerSet S m) (hS.subset (innerSet_subset S m))

/-- The complement of a ball is nonempty. -/
theorem compl_ball_nonempty (hd : 1 ≤ d) (z : Euc d) (r : ℝ) : (ball z r)ᶜ.Nonempty := by
  have := nontrivial_euc hd
  obtain ⟨y, hy⟩ := NormedSpace.exists_lt_norm ℝ (Euc d) (‖z‖ + |r|)
  refine ⟨y, fun hyB => ?_⟩
  rw [mem_ball, dist_eq_norm] at hyB
  have h1 : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by
    calc ‖y‖ = ‖(y - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
  have h2 := le_abs_self r
  linarith

/-! ### The charge before the exit from a ball -/

/-- `A_T(B^x)`: the PCAF of `µ` at the exit time `T` from `B_R(q)`, for the path started at `x`. -/
noncomputable def exitCharge (μ : Measure (Euc d)) (D : Set (Euc d)) (q : Euc d) (R : ℝ) (x : Euc d)
    (ω : BrownianPath d) : ℝ≥0 :=
  measurePCAF μ D (startAt x ω) (pathExitTime (ball q R) (startAt x ω)).toNNReal

/-- With `g ≡ 1` on `B̄`, the Feynman–Kac value is `E_x[e^{-λ A_T}]`. -/
theorem feynmanKacValue_eq_integral_exitCharge (hd : 1 ≤ d) {μ : Measure (Euc d)} {D : Set (Euc d)} {q : Euc d}
    {R lam : ℝ} (hR : 0 < R) {g : Euc d → ℝ} (hg1 : ∀ y ∈ closedBall q R, g y = 1) {x : Euc d}
    (hx : x ∈ closedBall q R) :
    feynmanKacValue (measurePCAF μ D) lam g (ball q R) x =
      ∫ ω, Real.exp (-(lam * (exitCharge μ D q R x ω : ℝ))) ∂euclideanWienerLaw d :=
  feynmanKacValue_eq_integral_exp hd hR hg1 hx _

section Charge

variable {μ : Measure (Euc d)} {D : Set (Euc d)} {δ C : ℝ}


theorem restrict_compl_eq_zero_of (hμ : μ Dᶜ = 0) (S : Set (Euc d)) : (μ.restrict S) Dᶜ = 0 :=
  nonpos_iff_eq_zero.1 ((Measure.restrict_le_self _).trans hμ.le)

variable (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C)
include hd hD hDb hμ h

/-- The PCAF evaluated at the exit time from a ball is a.e.-measurable. -/
theorem aemeasurable_exitCharge {q : Euc d} {R : ℝ} {x : Euc d} (hx : x ∈ D) :
    AEMeasurable (exitCharge μ D q R x) (euclideanWienerLaw d) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hfin, -⟩ := h.setup hd1 hDb hμ
  have hcA : ∀ᵐ ω ∂euclideanWienerLaw d, Continuous (measurePCAF μ D (startAt x ω)) := by
    filter_upwards [(isRevuzPCAF_measurePCAF_of_decayCondition hd hD hDb hμ h).pathwise x hx] with ω hω
      using hω.2.2.1
  exact aemeasurable_comp_time (measurable_measurePCAF hd1 hD) hcA
    (isStoppingTime_pathExitTime isOpen_ball x).measurable'.ennreal_toNNReal

/-- **Revuz bound**: the expected charge before the exit from a ball is at most the Green potential. -/
theorem lintegral_exitCharge_le {q : Euc d} {R : ℝ} (hR : 0 < R) (hBD : ball q R ⊆ D) {x : Euc d}
    (hx : x ∈ ball q R) :
    ∫⁻ ω, (exitCharge μ D q R x ω : ℝ≥0∞) ∂euclideanWienerLaw d ≤
      ∫⁻ y in ball q R, ENNReal.ofReal (ballGreen d q R x y) ∂μ := by
  have hrev := (isRevuzPCAF_measurePCAF_of_decayCondition hd hD hDb hμ h).revuz (ball q R) isOpen_ball hBD _
    (isGreenFunction_ball hd hR) x hx
  refine le_trans ?_ hrev.le
  unfold brownianLIntegral
  refine lintegral_mono fun ω => ?_
  unfold valueUpTo
  refine le_iSup_of_le (pathExitTime (ball q R) (startAt x ω)).toNNReal ?_
  split_ifs with hle
  · exact le_rfl
  · exact absurd ENNReal.coe_toNNReal_le_self hle

omit hD hDb hμ in
/-- The Green potential of `µ` is finite on the closed ball. -/
theorem lintegral_ballGreen_lt_top {q : Euc d} {R : ℝ} (hR : 0 < R) (hBD : ball q R ⊆ D) {x : Euc d}
    (hx : x ∈ closedBall q R) : ∫⁻ y in ball q R, ENNReal.ofReal (ballGreen d q R x y) ∂μ < ⊤ := by
  have hd1 : 1 ≤ d := by omega
  have hB := HasDecayBound.of_decayCondition h hd1 hBD isBounded_ball
  exact (integrableOn_ballGreen hd hR h.2.1
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) ((h.2.2.1.le).trans (le_max_left _ _))) hB hx).lintegral_lt_top

/-- **Monotonicity in the measure** for restrictions to nested sets, almost surely and at all times. -/
theorem ae_measurePCAF_restrict_mono {K K' : Set (Euc d)} (hK : MeasurableSet K) (hKK' : K ⊆ K') {x : Euc d}
    (hx : x ∈ D) : ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0,
      measurePCAF (μ.restrict K) D (startAt x ω) t ≤ measurePCAF (μ.restrict K') D (startAt x ω) t := by
  have h' := ae_measurePCAF_restrict_le hd hD hDb (restrict_compl_eq_zero_of hμ K') (decayCondition_restrict h) K hx
  rwa [Measure.restrict_restrict hK, inter_eq_left.2 hKK'] at h'

end Charge

/-! ### The main estimate -/

section Main

variable {μ : Measure (Euc d)} {D : Set (Euc d)} {δ C : ℝ}
variable (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C)
include hd hD hDb hμ h

/-- The Feynman–Kac values `u_m` of the PCAFs of `µ|_{K_m}` (with `λ = m`) decrease in `m`. -/
theorem feynmanKacValue_innerSet_anti {z : Euc d} {R : ℝ} (hR : 0 < R) (hBD : closedBall z R ⊆ D)
    (S : Set (Euc d)) {g : Euc d → ℝ} (hg1 : ∀ y ∈ closedBall z R, g y = 1) {m m' : ℕ} (hmm' : m ≤ m')
    {x : Euc d} (hx : x ∈ closedBall z R) :
    feynmanKacValue (measurePCAF (μ.restrict (innerSet S m')) D) (m' : ℝ) g (ball z R) x ≤
      feynmanKacValue (measurePCAF (μ.restrict (innerSet S m)) D) (m : ℝ) g (ball z R) x := by
  have hd1 : 1 ≤ d := by omega
  have hxD : x ∈ D := hBD hx
  rw [feynmanKacValue_eq_integral_exitCharge hd1 hR hg1 hx, feynmanKacValue_eq_integral_exitCharge hd1 hR hg1 hx]
  have hX : ∀ k : ℕ, AEMeasurable (exitCharge (μ.restrict (innerSet S k)) D z R x) (euclideanWienerLaw d) :=
    fun k => aemeasurable_exitCharge hd hD hDb (restrict_compl_eq_zero_of hμ _) (decayCondition_restrict h) hxD
  have hint : ∀ k : ℕ, Integrable (fun ω => Real.exp (-((k : ℝ) *
      (exitCharge (μ.restrict (innerSet S k)) D z R x ω : ℝ)))) (euclideanWienerLaw d) := by
    intro k
    refine Integrable.of_bound (C := 1) (Real.measurable_exp.comp_aemeasurable
      (((hX k).coe_nnreal_real.const_mul (k : ℝ)).neg)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (Nat.cast_nonneg k) (NNReal.coe_nonneg _)
  refine integral_mono_ae (hint m') (hint m) ?_
  filter_upwards [ae_measurePCAF_restrict_mono hd hD hDb hμ h (isClosed_innerSet S m).measurableSet
    (innerSet_mono S hmm') hxD] with ω hω
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have h1 : (m : ℝ) ≤ m' := by exact_mod_cast hmm'
  have h2 : (exitCharge (μ.restrict (innerSet S m)) D z R x ω : ℝ) ≤
      exitCharge (μ.restrict (innerSet S m')) D z R x ω := by
    exact_mod_cast hω (pathExitTime (ball z R) (startAt x ω)).toNNReal
  exact mul_le_mul h1 h2 (NNReal.coe_nonneg _) (Nat.cast_nonneg m')

variable (hfs : HasFullSupport D (measurePCAF μ D))
include hfs

/-- **Step 1 of bridge B2** (pointwise): for `x ∈ O ∩ B_r(z)`, some `u_m(x) < 1/2`. -/
theorem exists_feynmanKacValue_innerSet_lt {z : Euc d} {r R : ℝ} (hR : 0 < R) (hrR : r < R)
    (hBD : closedBall z R ⊆ D) {G O : Set (Euc d)} (hG : IsOpen G) (hO : IsOpen O) (hGO : G ⊆ O)
    (hOG : μ (O \ G) = 0) {g : Euc d → ℝ} (hg1 : ∀ y ∈ closedBall z R, g y = 1) {x : Euc d}
    (hx : x ∈ O ∩ ball z r) :
    ∃ m : ℕ, feynmanKacValue (measurePCAF (μ.restrict (innerSet (G ∩ ball z r) m)) D) (m : ℝ) g (ball z R) x <
      1 / 2 := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hfin, -⟩ := h.setup hd1 hDb hμ
  have hxR : x ∈ ball z R := ball_subset_ball hrR.le hx.2
  have hxB : x ∈ closedBall z R := ball_subset_closedBall hxR
  have hxD : x ∈ D := hBD hxB
  have hBD' : ball z R ⊆ D := ball_subset_closedBall.trans hBD
  set P := euclideanWienerLaw d with hP
  set G' := G ∩ ball z r with hG'
  set ν : Measure (Euc d) := μ.restrict G' with hν
  set K : ℕ → Set (Euc d) := innerSet G' with hK
  have hKm : ∀ m, MeasurableSet (K m) := fun m => (isClosed_innerSet G' m).measurableSet
  have hνD : ν Dᶜ = 0 := restrict_compl_eq_zero_of hμ G'
  have hνh : DecayCondition D ν δ C := decayCondition_restrict h
  have hG'c : G'ᶜ.Nonempty :=
    (compl_ball_nonempty hd1 z r).mono (compl_subset_compl.2 inter_subset_right)
  -- the measures
  have hrestr : ∀ m, ν.restrict (K m) = μ.restrict (K m) := fun m => by
    rw [hν, Measure.restrict_restrict (hKm m), inter_eq_left.2 (innerSet_subset G' m)]
  have hsplit : ∀ m, μ.restrict (K m) + ν.restrict (K m)ᶜ = ν := fun m => by
    rw [← hrestr m, Measure.restrict_add_restrict_compl (hKm m)]
  have hrestrO : μ.restrict (O ∩ ball z r) = ν := by
    rw [hν]
    refine Measure.restrict_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
    · refine measure_mono_null ?_ hOG
      intro y hy
      exact ⟨hy.1.1, fun hyG => hy.2 ⟨hyG, hy.1.2⟩⟩
    · refine measure_mono_null ?_ measure_empty
      intro y hy
      exact (hy.2 ⟨hGO hy.1.1, hy.1.2⟩).elim
  -- (1) the charge of `ν` before `T` is positive
  have hAν := isRevuzPCAF_measurePCAF_of_decayCondition hd hD hDb hνD hνh
  have hpos : ∀ᵐ ω ∂P, 0 < exitCharge ν D z R x ω := by
    filter_upwards [hfs x hxD, hAν.pathwise x hxD, ae_startAt_zero x,
      ae_pathExitTime_ne_top hd1 (isBounded_ball (x := z) (r := R)) x] with ω hfull hpw h0 hfinT
    set τ := pathExitTime (O ∩ ball z r) (startAt x ω) with hτ
    have hτpos : 0 < τ := continuousExitTime_pos_of_mem (hO.inter isOpen_ball) (by simpa [h0] using hx)
    have hτW : τ ≤ pathExitTime (ball z R) (startAt x ω) :=
      continuousExitTime_mono (inter_subset_right.trans (ball_subset_ball hrR.le)) 0 _
    have hτfin : τ ≠ ⊤ := ne_top_of_le_ne_top hfinT hτW
    have hτ0 : 0 < τ.toNNReal := ENNReal.toNNReal_pos hτpos.ne' hτfin
    set t₀ : ℝ≥0 := τ.toNNReal / 2 with ht₀
    have ht₀pos : 0 < t₀ := by positivity
    have ht₀τ : (t₀ : ℝ≥0∞) < τ := by
      rw [← ENNReal.coe_toNNReal hτfin, ENNReal.coe_lt_coe]
      exact NNReal.half_lt_self hτ0.ne'
    have ht₀W : t₀ ≤ (pathExitTime (ball z R) (startAt x ω)).toNNReal := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfinT]
      exact ht₀τ.le.trans hτW
    have heq : measurePCAF μ D (startAt x ω) t₀ = measurePCAF ν D (startAt x ω) t₀ := by
      rw [measurePCAF_restrict_eq hd1 (hO.inter isOpen_ball) ht₀τ, hrestrO]
    calc 0 < measurePCAF μ D (startAt x ω) t₀ := hfull t₀ ht₀pos
      _ = measurePCAF ν D (startAt x ω) t₀ := heq
      _ ≤ exitCharge ν D z R x ω := hpw.2.1 ht₀W
  -- (2) additivity
  have hadd : ∀ m, ∀ᵐ ω ∂P, (exitCharge ν D z R x ω : ℝ) =
      exitCharge (μ.restrict (K m)) D z R x ω + exitCharge (ν.restrict (K m)ᶜ) D z R x ω := by
    intro m
    filter_upwards [ae_measurePCAF_add hd hD hDb (restrict_compl_eq_zero_of hμ (K m))
      (restrict_compl_eq_zero_of hνD (K m)ᶜ) (decayCondition_restrict h) (decayCondition_restrict hνh) hxD] with ω hω
    have := hω (pathExitTime (ball z R) (startAt x ω)).toNNReal
    rw [hsplit m] at this
    unfold exitCharge
    rw [this, NNReal.coe_add]
  -- (3) the remainders charge little
  have hlim : ∀ η : ℝ, 0 < η →
      Tendsto (fun m => P {ω | η < (exitCharge (ν.restrict (K m)ᶜ) D z R x ω : ℝ)}) atTop (𝓝 0) := by
    intro η hη
    set F : Euc d → ℝ≥0∞ := fun y => ENNReal.ofReal (ballGreen d z R x y) with hF
    have hfinF : ∫⁻ y, F y ∂(ν.restrict (ball z R)) ≠ ⊤ :=
      (lintegral_ballGreen_lt_top hd hνh hR hBD' hxB).ne
    have hνK : Tendsto (fun m => ν (K m)ᶜ) atTop (𝓝 0) := by
      have hlim0 := tendsto_measure_iInter_atTop (μ := ν) (s := fun m => (K m)ᶜ)
        (fun m => (hKm m).compl.nullMeasurableSet)
        (fun m m' hmm' => compl_subset_compl.2 (innerSet_mono G' hmm'))
        (⟨0, measure_ne_top _ _⟩ : ∃ i : ℕ, ν (K i)ᶜ ≠ ⊤)
      have h0 : ν (⋂ m, (K m)ᶜ) = 0 := by
        rw [hν, Measure.restrict_apply (MeasurableSet.iInter fun m => (hKm m).compl)]
        refine measure_mono_null (fun y hy => ?_) measure_empty
        obtain ⟨hyK, hyG⟩ := hy
        obtain ⟨m, hm⟩ := exists_mem_innerSet (hG.inter isOpen_ball) hG'c hyG
        exact (mem_iInter.1 hyK m) hm
      rw [h0] at hlim0
      exact hlim0
    have hνWK : Tendsto (fun m => (ν.restrict (ball z R)) (K m)ᶜ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hνK (fun m => zero_le)
        (fun m => Measure.restrict_apply_le _ _)
    have hG0 := tendsto_setLIntegral_zero hfinF hνWK
    have hη' : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.2 hη).ne'
    have hbound : ∀ m, P {ω | η < (exitCharge (ν.restrict (K m)ᶜ) D z R x ω : ℝ)} ≤
        (∫⁻ y in (K m)ᶜ, F y ∂(ν.restrict (ball z R))) / ENNReal.ofReal η := by
      intro m
      have hXr := aemeasurable_exitCharge hd hD hDb (restrict_compl_eq_zero_of hνD (K m)ᶜ)
        (decayCondition_restrict hνh) (q := z) (R := R) hxD
      calc P {ω | η < (exitCharge (ν.restrict (K m)ᶜ) D z R x ω : ℝ)}
          ≤ P {ω | ENNReal.ofReal η ≤ (exitCharge (ν.restrict (K m)ᶜ) D z R x ω : ℝ≥0∞)} := by
            refine measure_mono fun ω hω => ?_
            have hω' : η < (exitCharge (ν.restrict (K m)ᶜ) D z R x ω : ℝ) := hω
            show ENNReal.ofReal η ≤ (exitCharge (ν.restrict (K m)ᶜ) D z R x ω : ℝ≥0∞)
            rw [← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal hω'.le
        _ ≤ (∫⁻ ω, (exitCharge (ν.restrict (K m)ᶜ) D z R x ω : ℝ≥0∞) ∂P) / ENNReal.ofReal η :=
            meas_ge_le_lintegral_div hXr.coe_nnreal_ennreal hη' ENNReal.ofReal_ne_top
        _ ≤ (∫⁻ y in (K m)ᶜ, F y ∂(ν.restrict (ball z R))) / ENNReal.ofReal η := by
            gcongr
            calc ∫⁻ ω, (exitCharge (ν.restrict (K m)ᶜ) D z R x ω : ℝ≥0∞) ∂P
                ≤ ∫⁻ y in ball z R, F y ∂(ν.restrict (K m)ᶜ) :=
                  lintegral_exitCharge_le hd hD hDb (restrict_compl_eq_zero_of hνD (K m)ᶜ)
                    (decayCondition_restrict hνh) hR hBD' hxR
              _ = ∫⁻ y in (K m)ᶜ, F y ∂(ν.restrict (ball z R)) := by
                  rw [Measure.restrict_comm (μ := ν) (t := ball z R) (hKm m).compl]
    have hdiv := ENNReal.Tendsto.div_const hG0 (Or.inr hη')
    rw [ENNReal.zero_div] at hdiv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv (fun m => zero_le) hbound
  -- (4) choice of `η`
  have hXaem : AEMeasurable (fun ω => (exitCharge ν D z R x ω : ℝ)) P :=
    (aemeasurable_exitCharge hd hD hDb hνD hνh hxD).coe_nnreal_real
  set E : ℕ → Set (BrownianPath d) := fun k => {ω | (exitCharge ν D z R x ω : ℝ) ≤ 1 / ((k : ℝ) + 1)} with hE
  have hEm : ∀ k, NullMeasurableSet (E k) P := fun k => nullMeasurableSet_le hXaem aemeasurable_const
  have hEanti : Antitone E := by
    intro k k' hkk' ω hω
    have hω' : (exitCharge ν D z R x ω : ℝ) ≤ 1 / ((k' : ℝ) + 1) := hω
    show (exitCharge ν D z R x ω : ℝ) ≤ 1 / ((k : ℝ) + 1)
    refine hω'.trans ?_
    have : (k : ℝ) ≤ k' := by exact_mod_cast hkk'
    gcongr
  have hE0 : P (⋂ k, E k) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hpos)
    show ¬ 0 < exitCharge ν D z R x ω
    intro hpos'
    have hpos'' : (0 : ℝ) < exitCharge ν D z R x ω := by exact_mod_cast hpos'
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos''
    have hωk : (exitCharge ν D z R x ω : ℝ) ≤ 1 / ((k : ℝ) + 1) := mem_iInter.1 hω k
    linarith
  have hlimE := tendsto_measure_iInter_atTop hEm hEanti ⟨0, measure_ne_top _ _⟩
  rw [hE0] at hlimE
  have h6 : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 6) := ENNReal.ofReal_pos.2 (by norm_num)
  obtain ⟨k, hk⟩ := (hlimE.eventually_lt_const h6).exists
  set η : ℝ := 1 / (2 * ((k : ℝ) + 1)) with hη
  have hηpos : 0 < η := by positivity
  have h2η : 2 * η = 1 / ((k : ℝ) + 1) := by rw [hη]; field_simp
  -- (5) choice of `m`
  have hexp : Tendsto (fun m : ℕ => Real.exp (-((m : ℝ) * η))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hηpos))
  obtain ⟨m, hm1, hm2⟩ := (((hlim η hηpos).eventually_lt_const h6).and
    (hexp.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 6))).exists
  refine ⟨m, ?_⟩
  -- (6) the estimate
  have hXm := aemeasurable_exitCharge hd hD hDb (restrict_compl_eq_zero_of hμ (K m)) (decayCondition_restrict h)
    (q := z) (R := R) hxD
  have hint : Integrable (fun ω => Real.exp (-((m : ℝ) * (exitCharge (μ.restrict (K m)) D z R x ω : ℝ)))) P := by
    refine Integrable.of_bound (C := 1) (Real.measurable_exp.comp_aemeasurable
      ((hXm.coe_nnreal_real.const_mul (m : ℝ)).neg)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (Nat.cast_nonneg m) (NNReal.coe_nonneg _)
  set E' : Set (BrownianPath d) := {ω | (exitCharge (μ.restrict (K m)) D z R x ω : ℝ) ≤ η} with hE'
  have hE'm : NullMeasurableSet E' P := nullMeasurableSet_le hXm.coe_nnreal_real aemeasurable_const
  have hE'sub : P E' ≤ P (E k) + P {ω | η < (exitCharge (ν.restrict (K m)ᶜ) D z R x ω : ℝ)} := by
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [hadd m] with ω hω hωE'
    have hωE'' : (exitCharge (μ.restrict (K m)) D z R x ω : ℝ) ≤ η := hωE'
    by_cases hr : η < (exitCharge (ν.restrict (K m)ᶜ) D z R x ω : ℝ)
    · exact Or.inr hr
    · left
      show (exitCharge ν D z R x ω : ℝ) ≤ 1 / ((k : ℝ) + 1)
      rw [hω, ← h2η]
      push Not at hr
      linarith
  have hu : ENNReal.ofReal (feynmanKacValue (measurePCAF (μ.restrict (K m)) D) (m : ℝ) g (ball z R) x) ≤
      P (E k) + P {ω | η < (exitCharge (ν.restrict (K m)ᶜ) D z R x ω : ℝ)} +
        ENNReal.ofReal (Real.exp (-((m : ℝ) * η))) := by
    rw [feynmanKacValue_eq_integral_exitCharge hd1 hR hg1 hxB,
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => (Real.exp_pos _).le)]
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (-((m : ℝ) * (exitCharge (μ.restrict (K m)) D z R x ω : ℝ)))) ∂P
        ≤ ∫⁻ ω, (E'.indicator 1 ω + ENNReal.ofReal (Real.exp (-((m : ℝ) * η)))) ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω ∈ E'
          · rw [indicator_of_mem hω, Pi.one_apply]
            refine le_trans ?_ le_self_add
            refine ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_))
            exact mul_nonneg (Nat.cast_nonneg m) (NNReal.coe_nonneg _)
          · rw [indicator_of_notMem hω, zero_add]
            have hω' : η < (exitCharge (μ.restrict (K m)) D z R x ω : ℝ) := not_le.1 hω
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
            exact mul_le_mul_of_nonneg_left hω'.le (Nat.cast_nonneg m)
      _ = P E' + ENNReal.ofReal (Real.exp (-((m : ℝ) * η))) := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator_one₀ hE'm, lintegral_const,
            measure_univ, mul_one]
      _ ≤ P (E k) + P {ω | η < (exitCharge (ν.restrict (K m)ᶜ) D z R x ω : ℝ)} +
            ENNReal.ofReal (Real.exp (-((m : ℝ) * η))) := by gcongr
  have hsum : P (E k) + P {ω | η < (exitCharge (ν.restrict (K m)ᶜ) D z R x ω : ℝ)} +
      ENNReal.ofReal (Real.exp (-((m : ℝ) * η))) < ENNReal.ofReal (1 / 2) := by
    have h3 : ENNReal.ofReal (Real.exp (-((m : ℝ) * η))) < ENNReal.ofReal (1 / 6) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hm2
    calc _ < ENNReal.ofReal (1 / 6) + ENNReal.ofReal (1 / 6) + ENNReal.ofReal (1 / 6) :=
          ENNReal.add_lt_add (ENNReal.add_lt_add hk hm1) h3
      _ = ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 (hu.trans_lt hsum)

/-- **Step 1 of bridge B2**: for a compact `K ⊆ O ∩ B_r(z)`, one `m` gives `u_m < 1/2` on all of `K`. -/
theorem exists_feynmanKacValue_innerSet_lt_on {z : Euc d} {r R : ℝ} (hR : 0 < R) (hrR : r < R)
    (hBD : closedBall z R ⊆ D) {G O : Set (Euc d)} (hG : IsOpen G) (hO : IsOpen O) (hGO : G ⊆ O)
    (hOG : μ (O \ G) = 0) {g : Euc d → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (hg1 : ∀ y ∈ closedBall z R, g y = 1) {K : Set (Euc d)} (hK : IsCompact K) (hKO : K ⊆ O ∩ ball z r) :
    ∃ m : ℕ, ∀ x ∈ K, feynmanKacValue (measurePCAF (μ.restrict (innerSet (G ∩ ball z r) m)) D) (m : ℝ) g
      (ball z R) x < 1 / 2 := by
  set U : ℕ → Set (Euc d) := fun m => ball z R ∩ {x | feynmanKacValue (measurePCAF (μ.restrict
    (innerSet (G ∩ ball z r) m)) D) (m : ℝ) g (ball z R) x < 1 / 2} with hU
  have hUo : ∀ m, IsOpen (U m) := fun m => isOpen_ball.inter (isOpen_lt (continuous_feynmanKacValue hd hD hDb
    (restrict_compl_eq_zero_of hμ _) (decayCondition_restrict h) (Nat.cast_nonneg m) hR hBD hg hgc) continuous_const)
  have hUmono : Monotone U := fun m m' hmm' x hx =>
    ⟨hx.1, lt_of_le_of_lt (feynmanKacValue_innerSet_anti hd hD hDb hμ h hR hBD _ hg1 hmm'
      (ball_subset_closedBall hx.1)) hx.2⟩
  have hcover : K ⊆ ⋃ m, U m := fun x hx => by
    obtain ⟨m, hm⟩ := exists_feynmanKacValue_innerSet_lt hd hD hDb hμ h hfs hR hrR hBD hG hO hGO hOG hg1 (hKO hx)
    exact mem_iUnion.2 ⟨m, ball_subset_ball hrR.le (hKO hx).2, hm⟩
  obtain ⟨m, hm⟩ := hK.elim_directed_cover U hUo hcover hUmono.directed_le
  exact ⟨m, fun x hx => (hm hx).2⟩

end Main

end ParameterizedWalk
