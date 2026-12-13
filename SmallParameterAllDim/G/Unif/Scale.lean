import SmallParameterAllDim.G.Unif.Input
import HigherDimLQGContinuity.Norm.Scaling
import HigherDimLQGContinuity.Norm.PinGauss
import HigherDimLQGContinuity.Param.Lipschitz
import HigherDimLQGMetric.Shell.Across
import HigherDimLQGMetric.Sharp.ScaledMetric
import GaussianLQG.Probability.Gaussian

/-!
# G §3, the scaling argument (packet PG-SC of `planning/PLAN-G.md`)

G Lemma 3.1 ((3.4)–(3.10)) and the moment part of Proposition 3.2 for every `d ≥ 2`, with G's fixed-parameter `K(P)`
replaced by the unit-scale input `UnitScaleInput` (packet PG-IN, `G/Unif/Input.lean`; PLAN-G finding PG-S1: no entropy
bootstrap, no log-Sobolev inequality).

* `holderGrowth β ρ = A = 1 ∨ sup_n 2^{-2n} A_{2^{n+2}}` (G (3.4), Hölder exponent `β` in place of `α = 1/4`),
  `crossDecay ρ = I = 1 ∧ inf_n 2^{-n/4} L_n` (G (3.5)), `sepInfRd ρ K δ = J(K, δ)` (G Lemma 3.1).
* `uniform_scale_moments_of_input`: for every order `p ≥ 1`, `E A^p` and `E I^{-p}` are bounded uniformly for small `ξ`
  (G (3.9) and the claim for `I`). Route: exact dilation covariance about `0` (HigherDimLQGContinuity `rho_scaling_of`,
  every `d ≥ 2`; `A_{4r}(ρ) ≤ r^{a-β} e^{ξ h_r(0)} A_4(ρ')`, `L ≥ r^a e^{ξ h_r(0)} L'`, with `ρ'` the metric of the
  recentred field, which has the normalized law: `recentre_law`), Cauchy–Schwarz with the Gaussian factor
  (`E e^{t h_r(0)} = e^{t² Var/2}`, `Var h_r(0) ≤ |log r| + K_d`), the order-`2p` unit-scale moments of the input, and a
  geometric series in `n` (window: `√(2d) ξ ≤ 1/4`, so `3/4 ≤ a_ξ ≤ 5/4` as in G §3, and `p ξ² ≤ 1/4`).
* `uniform_sepInf_moments_of_input`: `E J(B̄_R, δ)^{-p}` bounded uniformly for small `ξ`. Route (simpler than G's
  (3.10)): a finite `δ/4`-net `T` of `B̄_R`; for a length metric every pair at Euclidean distance `≥ δ` crosses one of
  the annuli `B̄(z, δ/2) ∖ B(z, δ/4)`, `z ∈ T` (`acrossDist_le_of_isLength`), so `J^{-p} ≤ Σ_{z ∈ T} L_z^{-p}` and the
  input's crossing moments at the finitely many centres conclude. No Hölder moment and no scaling are needed.

Conventions: moments are `lintegral`s of `[0, ∞]`-valued quantities (HigherDimLQGContinuity ruling N5).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)

variable {d : ℕ}

/-- `A = 1 ∨ sup_n 2^{-2n} A_{2^{n+2}}`, Hölder exponent β (G (3.4)). -/
def holderGrowth (β : ℝ) (ρ : ContMetric d) : ℝ≥0∞ :=
  max 1 (⨆ n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * n) * holderConstRd ρ.1 (Metric.closedBall 0 (2 ^ (n + 2))) β)

/-- `I = 1 ∧ inf_n 2^{-n/4} L_n`, `L_n = ρ(∂B_{2^{n+2}}, ∂B_{2^{n+3}})` (G (3.5)). -/
def crossDecay (ρ : ContMetric d) : ℝ≥0∞ :=
  min 1 (⨅ n : ℕ, ENNReal.ofReal (2 ^ (-(n : ℝ) / 4)) *
    HigherDimLQGMetric.acrossDist ρ 0 (2 ^ (n + 2)) (2 ^ (n + 3)))

/-- `J(K, δ) = inf_{x,y ∈ K, |x-y| ≥ δ} ρ(x,y)` (G Lemma 3.1). -/
def sepInfRd (ρ : ContMetric d) (K : Set (Rd d)) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ x ∈ K, ⨅ y ∈ K, ⨅ (_ : δ ≤ ‖x - y‖), ENNReal.ofReal (ρ.1 (x, y))

/-! ## Deterministic lemmas -/

/-- Hölder constants under a dilation `x ↦ r x` with a multiplicative factor. -/
theorem holderConstRd_dilate_le {F G : Rd d × Rd d → ℝ} {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hF : ∀ x y : Rd d, F (r • x, r • y) = c * G (x, y)) (R β : ℝ) :
    holderConstRd F (Metric.closedBall 0 (r * R)) β ≤
      ENNReal.ofReal (c * (r ^ β)⁻¹) * holderConstRd G (Metric.closedBall 0 R) β := by
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hxy => ?_
  have hr0 : r ≠ 0 := hr.ne'
  set x' : Rd d := r⁻¹ • x
  set y' : Rd d := r⁻¹ • y
  have hxx : x = r • x' := by simp [x', smul_smul, hr0]
  have hyy : y = r • y' := by simp [y', smul_smul, hr0]
  have hx' : x' ∈ Metric.closedBall (0 : Rd d) R := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rw [hxx, norm_smul, Real.norm_of_nonneg hr.le] at hx
    exact le_of_mul_le_mul_left hx hr
  have hy' : y' ∈ Metric.closedBall (0 : Rd d) R := by
    rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
    rw [hyy, norm_smul, Real.norm_of_nonneg hr.le] at hy
    exact le_of_mul_le_mul_left hy hr
  have hxy' : x' ≠ y' := fun h => hxy (by rw [hxx, hyy, h])
  have hnorm : ‖x - y‖ = r * ‖x' - y'‖ := by
    rw [hxx, hyy, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
  have hpos : 0 < ‖x' - y'‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy')
  have hval : F (x, y) / ‖x - y‖ ^ β = c * (r ^ β)⁻¹ * (G (x', y') / ‖x' - y'‖ ^ β) := by
    rw [hxx, hyy, hF, ← hxx, ← hyy, hnorm, Real.mul_rpow hr.le hpos.le]
    have h1 : 0 < r ^ β := Real.rpow_pos_of_pos hr β
    have h2 : 0 < ‖x' - y'‖ ^ β := Real.rpow_pos_of_pos hpos β
    field_simp
  rw [hval, ENNReal.ofReal_mul (mul_nonneg hc (inv_nonneg.2 (Real.rpow_nonneg hr.le β)))]
  gcongr
  exact ofReal_div_le_holderConstRd G hx' hy' hxy'

/-- Crossing distances under a dilation `x ↦ r x` with a multiplicative factor (lower bound). -/
theorem acrossDist_dilate_ge {ρ ρ' : ContMetric d} {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hF : ∀ x y : Rd d, ρ.1 (r • x, r • y) = c * ρ'.1 (x, y)) (a b : ℝ) :
    ENNReal.ofReal c * acrossDist ρ' 0 a b ≤ acrossDist ρ 0 (r * a) (r * b) := by
  refine le_iInf₂ fun u hu => le_iInf₂ fun v hv => ?_
  have hr0 : r ≠ 0 := hr.ne'
  have huu : u = r • (r⁻¹ • u) := by simp [smul_smul, hr0]
  have hvv : v = r • (r⁻¹ • v) := by simp [smul_smul, hr0]
  have hu' : r⁻¹ • u ∈ Metric.sphere (0 : Rd d) a := by
    rw [mem_sphere_zero_iff_norm] at hu ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), hu]
    field_simp
  have hv' : r⁻¹ • v ∈ Metric.sphere (0 : Rd d) b := by
    rw [mem_sphere_zero_iff_norm] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), hv]
    field_simp
  rw [huu, hvv, hF, ENNReal.ofReal_mul hc]
  gcongr
  exact iInf₂_le_of_le _ hu' (iInf₂_le _ hv')

/-- For a length metric, a pair `x ∈ B̄(z, a)`, `|y - z| ≥ b` (`a < b`) is at distance at least the crossing distance of
the annulus (adapted from `HigherDimLQGMetric.acrossDist_eq_setDistIn`, `V = univ`). -/
theorem acrossDist_le_of_isLength (D : ContMetric d) (hD : D.IsLength) {z x y : Rd d} {a b : ℝ} (hab : a < b)
    (hx : ‖x - z‖ ≤ a) (hy : b ≤ ‖y - z‖) :
    acrossDist D z a b ≤ ENNReal.ofReal (D.1 (x, y)) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨P, hPc, hPa, hPb, hlen⟩ :=
    (D.isLength_iff_curves.mp hD) x y ε (by exact_mod_cast hε)
  set f : ℝ → ℝ := fun t => ‖P t - z‖ with hf
  have hfc : ContinuousOn f (Icc 0 1) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).comp_continuousOn hPc
  have hfa : f 0 ≤ a := by simpa only [hf, hPa] using hx
  have hfb : b ≤ f 1 := by simpa only [hf, hPb] using hy
  obtain ⟨t₂, ht₂, hft₂, hbef⟩ := LQGMetric.MetricGeometry.exists_first_hit (P := f) hfc
    (isClosed_Ici (a := b)) ⟨1, ⟨zero_le_one, le_rfl⟩, hfb⟩
  have hft₂' : b ≤ f t₂ := hft₂
  have hat₂ : 0 < t₂ := by
    rcases ht₂.1.eq_or_lt with h | h
    · rw [← h] at hft₂'; linarith
    · exact h
  have hf2 : f t₂ = b := by
    refine le_antisymm ?_ hft₂'
    have hne : (𝓝[Ico 0 t₂] t₂).NeBot := right_nhdsWithin_Ico_neBot hat₂
    have hcw : ContinuousWithinAt f (Ico 0 t₂) t₂ :=
      (hfc t₂ ht₂).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht₂.2))
    exact le_of_tendsto hcw (eventually_nhdsWithin_of_forall fun t ht =>
      (not_le.1 fun h => hbef t ht (mem_Ici.2 h)).le)
  set S : Set ℝ := Icc 0 t₂ ∩ f ⁻¹' Iic a with hS
  have hSc : IsClosed S :=
    (hfc.mono (Icc_subset_Icc le_rfl ht₂.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  have hSne : S.Nonempty := ⟨0, ⟨le_rfl, hat₂.le⟩, mem_Iic.2 hfa⟩
  have hSb : BddAbove S := ⟨t₂, fun t ht => ht.1.2⟩
  set t₁ := sSup S with ht₁def
  have ht₁S : t₁ ∈ S := hSc.csSup_mem hSne hSb
  have hft₁ : f t₁ ≤ a := ht₁S.2
  have hafter : ∀ t ∈ Ioc t₁ t₂, a < f t := fun t ht => by
    by_contra hc
    exact absurd (le_csSup hSb ⟨⟨ht₁S.1.1.trans ht.1.le, ht.2⟩,
      mem_Iic.2 (not_lt.1 hc)⟩) (not_le.2 ht.1)
  have ht₁₂ : t₁ < t₂ := by
    rcases ht₁S.1.2.eq_or_lt with h | h
    · rw [h, hf2] at hft₁; linarith
    · exact h
  have hf1 : f t₁ = a := by
    refine le_antisymm hft₁ ?_
    have hne : (𝓝[Ioc t₁ t₂] t₁).NeBot := left_nhdsWithin_Ioc_neBot ht₁₂
    have hcw : ContinuousWithinAt f (Ioc t₁ t₂) t₁ :=
      (hfc t₁ ⟨ht₁S.1.1, ht₁S.1.2.trans ht₂.2⟩).mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₁S.1.1 ht₂.2))
    exact ge_of_tendsto hcw (eventually_nhdsWithin_of_forall fun t ht => (hafter t ht).le)
  have hsub12 : Icc t₁ t₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht₁S.1.1 ht₂.2
  have hmaps : MapsTo P (Icc t₁ t₂) univ := fun _ _ => mem_univ _
  have hx' : P t₁ ∈ Metric.sphere z a := mem_sphere_iff_norm.2 hf1
  have hy' : P t₂ ∈ Metric.sphere z b := mem_sphere_iff_norm.2 hf2
  calc
    acrossDist D z a b ≤ ENNReal.ofReal (D.1 (P t₁, P t₂)) := iInf₂_le_of_le _ hx' (iInf₂_le _ hy')
    _ ≤ D.internal univ (P t₁) (P t₂) := D.ofReal_le_internal univ _ _
    _ ≤ D.len P t₁ t₂ := D.internal_le_len ht₁₂.le (hPc.mono hsub12) hmaps
    _ ≤ D.len P 0 1 := eVariationOn.mono _ hsub12
    _ ≤ ENNReal.ofReal (D.1 (x, y)) + ENNReal.ofReal ε := hlen
    _ = ENNReal.ofReal (D.1 (x, y)) + ε := by rw [ENNReal.ofReal_coe_nnreal]

/-- Net bound for the separated infimum: if the balls `B(z, δ/4)`, `z ∈ T`, cover `K`, then for a length metric
`J(K, δ) ≥ min_{z ∈ T} ρ(∂B(z, δ/4), ∂B(z, δ/2))`. -/
theorem biInf_acrossDist_le_sepInfRd (D : ContMetric d) (hD : D.IsLength) {K T : Set (Rd d)} {δ : ℝ}
    (hδ : 0 < δ) (hT : K ⊆ ⋃ z ∈ T, Metric.ball z (δ / 4)) :
    (⨅ z ∈ T, acrossDist D z (δ / 4) (δ / 2)) ≤ sepInfRd D K δ := by
  refine le_iInf₂ fun x hx => le_iInf₂ fun y _ => le_iInf fun hxy => ?_
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hT hx)
  rw [Metric.mem_ball, dist_eq_norm] at hxz
  refine iInf₂_le_of_le z hz (acrossDist_le_of_isLength D hD (by linarith) hxz.le ?_)
  have h1 : ‖x - y‖ ≤ ‖x - z‖ + ‖y - z‖ := by
    calc ‖x - y‖ = ‖(x - z) - (y - z)‖ := by congr 1; abel
      _ ≤ ‖x - z‖ + ‖y - z‖ := norm_sub_le _ _
  linarith

/-! ## Elementary `ℝ≥0∞` inequalities -/

theorem iSup_rpow_le_tsum {ι : Type*} (f : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ i, f i) ^ p ≤ ∑' i, f i ^ p := by
  rw [← ENNReal.le_rpow_inv_iff hp]
  refine iSup_le fun i => ?_
  rw [ENNReal.le_rpow_inv_iff hp]
  exact ENNReal.le_tsum (f := fun i => f i ^ p) i

theorem biSup_rpow_le_sum {ι : Type*} (T : Finset ι) (f : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ i ∈ T, f i) ^ p ≤ ∑ i ∈ T, f i ^ p := by
  rw [← ENNReal.le_rpow_inv_iff hp]
  refine iSup₂_le fun i hi => ?_
  rw [ENNReal.le_rpow_inv_iff hp]
  exact Finset.single_le_sum (f := fun i => f i ^ p) (fun _ _ => zero_le) hi

theorem max_one_rpow_le (s : ℝ≥0∞) (p : ℝ) : (max 1 s) ^ p ≤ 1 + s ^ p := by
  rcases le_total 1 s with h | h
  · rw [max_eq_right h]; exact le_add_self
  · rw [max_eq_left h, ENNReal.one_rpow]; exact le_self_add

theorem inv_min_one_le (m : ℝ≥0∞) : (min 1 m)⁻¹ ≤ max 1 m⁻¹ := by
  rcases le_total 1 m with h | h
  · rw [min_eq_left h, inv_one]; exact le_max_left _ _
  · rw [min_eq_right h]; exact le_max_right _ _

theorem lintegral_mul_rpow_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ a, (f a * g a) ^ p ∂μ ≤
      (∫⁻ a, f a ^ (2 * p) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, g a ^ (2 * p) ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two (hf.pow_const p)
    (hg.pow_const p)
  simp only [Pi.mul_apply] at h
  calc ∫⁻ a, (f a * g a) ^ p ∂μ = ∫⁻ a, f a ^ p * g a ^ p ∂μ := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
    _ ≤ _ := h
    _ = _ := by simp_rw [← ENNReal.rpow_mul, mul_comm p 2]

/-! ## Gaussian and scaling inputs (every `d ≥ 2`) -/

/-- `E e^{t h_r(0)} = e^{t² Var h_r(0) / 2}` under `normLGFLaw d`, as a lower integral (every `d ≥ 2`; the `d ≥ 3`
version is `HigherDimLQGContinuity.lintegral_exp_mul_pair_sphereAvg`). -/
theorem lintegral_exp_mul_sphereAvg (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (t * sphereAvg g r 0)) ∂(normLGFLaw d) =
      ENNReal.ofReal (Real.exp (Var[fun g : DistRd d => sphereAvg g r 0; normLGFLaw d] * t ^ 2 / 2)) := by
  have := (normLGFLaw_spec_holds d hd).1
  obtain ⟨hG, h0⟩ := hasGaussianLaw_sphereAvg_normLGFLaw hd hr
  have hmap := hG.map_eq_gaussianReal
  rw [h0] at hmap
  have hlaw : ProbabilityTheory.HasLaw (fun g : DistRd d => sphereAvg g r 0)
      (ProbabilityTheory.gaussianReal 0 (Var[fun g : DistRd d => sphereAvg g r 0; normLGFLaw d]).toNNReal)
      (normLGFLaw d) := ⟨hG.aemeasurable, hmap⟩
  have hi := GaussianLQG.integrable_exp_mul_of_hasLaw_gaussianReal hlaw t
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun g => (Real.exp_pos _).le)]
  have h := integral_exp_mul_sphereAvg_pinLaw hd (s₀ := 1) one_pos hr 0 t
  rw [pinLaw_one hd] at h
  exact congrArg ENNReal.ofReal h

/-- Dilation covariance of `rho` about the origin under the normalized law (every `d ≥ 2`;
`HigherDimLQGContinuity.rho_scaling_of` with `s = s₀ = 1`, `z = 0`). -/
theorem ae_rho_dilate (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (distExp d ξ) D) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ g ∂(normLGFLaw d), ∀ x y : Rd d, (rho D g).1 (r • x, r • y) =
      (r ^ phiXi d ξ * Real.exp (ξ * sphereAvg g r 0)) * (rho D (recentre 1 r 0 g)).1 (x, y) := by
  have h := rho_scaling_of hd hξ hD (s := 1) one_pos hr (0 : Rd d)
  rw [pinLaw_one hd] at h
  filter_upwards [h] with g hg x y
  have := hg.1 x y
  simpa only [add_zero, scaleS, one_mul] using this

/-- The recentred field `g(r ·) - g_r(0)` has the normalized law. -/
theorem lintegral_comp_recentre (hd : 2 ≤ d) {X : DistRd d → ℝ≥0∞} (hX : Measurable X) {r : ℝ} (hr : 0 < r) :
    ∫⁻ g, X (recentre 1 r 0 g) ∂(normLGFLaw d) = ∫⁻ g, X g ∂(normLGFLaw d) := by
  have h := recentre_law hd (s := 1) (s₀ := 1) one_pos one_pos hr (0 : Rd d)
  rw [pinLaw_one hd] at h
  rw [← lintegral_map hX (measurable_recentre 1 r 0), h]

/-- One scale of G (3.8): if `Y ≤ c e^{t h_r(0)} X(g(r ·) - g_r(0))` a.s., then
`E Y^p ≤ c^p e^{p² t² (|log r| + K)} (E X^{2p})^{1/2}` (Cauchy–Schwarz and the Gaussian moment generating function). -/
theorem lintegral_scale_term_le (hd : 2 ≤ d) {K : ℝ}
    (hK : ∀ s : ℝ, 0 < s → Var[fun h : DistRd d => sphereAvg h s 0; normLGFLaw d] ≤ |Real.log s| + K)
    {r : ℝ} (hr : 0 < r) (t : ℝ) {c : ℝ} (hc : 0 ≤ c) {p : ℝ} (hp : 0 ≤ p)
    {X : DistRd d → ℝ≥0∞} (hX : Measurable X) {M : ℝ}
    (hM : ∫⁻ g, X g ^ (2 * p) ∂(normLGFLaw d) ≤ ENNReal.ofReal M) {Y : DistRd d → ℝ≥0∞}
    (hY : ∀ᵐ g ∂(normLGFLaw d), Y g ≤ ENNReal.ofReal c *
      (ENNReal.ofReal (Real.exp (t * sphereAvg g r 0)) * X (recentre 1 r 0 g))) :
    ∫⁻ g, Y g ^ p ∂(normLGFLaw d) ≤
      ENNReal.ofReal (c ^ p * Real.exp (p ^ 2 * t ^ 2 * (|Real.log r| + K))) * ENNReal.ofReal M ^ (1 / 2 : ℝ) := by
  set E : DistRd d → ℝ≥0∞ := fun g => ENNReal.ofReal (Real.exp (t * sphereAvg g r 0)) with hEdef
  have hEm : Measurable E :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_sphereAvg_left r 0).const_mul t))
  have hXr : Measurable fun g => X (recentre 1 r 0 g) := hX.comp (measurable_recentre 1 r 0)
  -- the Gaussian factor
  have hE2 : (∫⁻ g, E g ^ (2 * p) ∂(normLGFLaw d)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.exp (p ^ 2 * t ^ 2 * (|Real.log r| + K))) := by
    have heq : ∀ g, E g ^ (2 * p) = ENNReal.ofReal (Real.exp ((2 * p * t) * sphereAvg g r 0)) := by
      intro g
      rw [hEdef, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
      congr 2
      ring
    simp_rw [heq]
    rw [lintegral_exp_mul_sphereAvg hd hr, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num),
      ← Real.exp_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hv := hK r hr
    have h4 : 0 ≤ (2 * p * t) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hv h4]
  have hX2 : (∫⁻ g, X (recentre 1 r 0 g) ^ (2 * p) ∂(normLGFLaw d)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal M ^ (1 / 2 : ℝ) := by
    rw [lintegral_comp_recentre hd (X := fun g => X g ^ (2 * p)) (hX.pow_const _) hr]
    exact ENNReal.rpow_le_rpow hM (by norm_num)
  calc ∫⁻ g, Y g ^ p ∂(normLGFLaw d)
      ≤ ∫⁻ g, (ENNReal.ofReal c * (E g * X (recentre 1 r 0 g))) ^ p ∂(normLGFLaw d) :=
        lintegral_mono_ae (hY.mono fun g hg => ENNReal.rpow_le_rpow hg hp)
    _ = ENNReal.ofReal c ^ p * ∫⁻ g, (E g * X (recentre 1 r 0 g)) ^ p ∂(normLGFLaw d) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top)]
    _ ≤ ENNReal.ofReal c ^ p * ((∫⁻ g, E g ^ (2 * p) ∂(normLGFLaw d)) ^ (1 / 2 : ℝ) *
          (∫⁻ g, X (recentre 1 r 0 g) ^ (2 * p) ∂(normLGFLaw d)) ^ (1 / 2 : ℝ)) := by
        gcongr
        exact lintegral_mul_rpow_le_sqrt hEm.aemeasurable hXr.aemeasurable hp
    _ ≤ ENNReal.ofReal c ^ p * (ENNReal.ofReal (Real.exp (p ^ 2 * t ^ 2 * (|Real.log r| + K))) *
          ENNReal.ofReal M ^ (1 / 2 : ℝ)) := by gcongr
    _ = _ := by
        rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg hc hp, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc p)]

/-! ## Numerics of the dyadic sums -/

theorem two_pow_eq_exp (n : ℕ) : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
  rw [← Real.exp_log (pow_pos two_pos n), Real.log_pow]

theorem abs_log_two_pow (n : ℕ) : |Real.log ((2 : ℝ) ^ n)| = n * Real.log 2 := by
  rw [Real.log_pow, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg one_le_two))]

theorem two_pow_rpow_eq_exp (n : ℕ) (a : ℝ) : ((2 : ℝ) ^ n) ^ a = Real.exp (n * Real.log 2 * a) := by
  rw [Real.rpow_def_of_pos (pow_pos two_pos n), Real.log_pow]

/-- The ratio of the dyadic series: `q = e^{-log 2 / 4} < 1`. -/
def qRat : ℝ := Real.exp (-(Real.log 2) / 4)

theorem qRat_lt_one : qRat < 1 := by
  rw [qRat, ← Real.exp_zero]
  have := Real.log_pos one_lt_two
  exact Real.exp_lt_exp.2 (by linarith)

theorem exp_term_le {p ξ K e : ℝ} (n : ℕ) (hp : 0 ≤ p) (he : p * e + p ^ 2 * ξ ^ 2 ≤ -1 / 4)
    (hpξ : p * ξ ^ 2 ≤ 1 / 4) :
    (Real.exp (n * Real.log 2 * e)) ^ p * Real.exp (p ^ 2 * ξ ^ 2 * (|Real.log ((2 : ℝ) ^ n)| + K)) ≤
      Real.exp (p * max K 0 / 4) * qRat ^ n := by
  rw [← Real.exp_mul, ← Real.exp_add, qRat, ← Real.exp_nat_mul, ← Real.exp_add, abs_log_two_pow]
  refine Real.exp_le_exp.2 ?_
  have hL : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg one_le_two)
  have h1 : p ^ 2 * ξ ^ 2 * K ≤ p ^ 2 * ξ ^ 2 * max K 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have h2 : p ^ 2 * ξ ^ 2 * max K 0 ≤ p / 4 * max K 0 := by
    refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
    nlinarith
  have h3 : (n : ℝ) * Real.log 2 * (p * e + p ^ 2 * ξ ^ 2) ≤ (n : ℝ) * Real.log 2 * (-1 / 4) :=
    mul_le_mul_of_nonneg_left he hL
  nlinarith

/-- The common bound `1 + e^{p K₊/4} M^{1/2} (1 - q)^{-1}` of the two dyadic series. -/
def seriesBound (p K M : ℝ) : ℝ≥0∞ :=
  1 + ENNReal.ofReal (Real.exp (p * max K 0 / 4)) * ENNReal.ofReal M ^ (1 / 2 : ℝ) *
    (1 - ENNReal.ofReal qRat)⁻¹

theorem seriesBound_ne_top (p K M : ℝ) : seriesBound p K M ≠ ⊤ := by
  have hq : ENNReal.ofReal qRat < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 qRat_lt_one
  have h1 : (1 - ENNReal.ofReal qRat)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq).ne'
  refine ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)) h1⟩

/-- Summing the scale terms: if `E Y_n^p ≤ c_n^p e^{p²ξ²(|log 2ⁿ| + K)} M^{1/2}` with `c_n = e^{n log 2 · e}`, then
`E (1 ∨ sup_n Y_n)^p ≤ seriesBound p K M`. -/
theorem lintegral_max_one_iSup_le (hd : 2 ≤ d) {p ξ K M e : ℝ} (hp : 1 ≤ p)
    (he : p * e + p ^ 2 * ξ ^ 2 ≤ -1 / 4) (hpξ : p * ξ ^ 2 ≤ 1 / 4) {Y : ℕ → DistRd d → ℝ≥0∞}
    (hYm : ∀ n, Measurable (Y n))
    (hY : ∀ n, ∫⁻ g, Y n g ^ p ∂(normLGFLaw d) ≤
      ENNReal.ofReal ((Real.exp (n * Real.log 2 * e)) ^ p *
        Real.exp (p ^ 2 * ξ ^ 2 * (|Real.log ((2 : ℝ) ^ n)| + K))) * ENNReal.ofReal M ^ (1 / 2 : ℝ)) :
    ∫⁻ g, (max 1 (⨆ n, Y n g)) ^ p ∂(normLGFLaw d) ≤ seriesBound p K M := by
  have := (normLGFLaw_spec_holds d hd).1
  have hp0 : 0 < p := by linarith
  calc ∫⁻ g, (max 1 (⨆ n, Y n g)) ^ p ∂(normLGFLaw d)
      ≤ ∫⁻ g, (1 + ∑' n, Y n g ^ p) ∂(normLGFLaw d) :=
        lintegral_mono fun g => (max_one_rpow_le _ p).trans (add_le_add_right (iSup_rpow_le_tsum _ hp0) _)
    _ = 1 + ∑' n, ∫⁻ g, Y n g ^ p ∂(normLGFLaw d) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum fun n => ((hYm n).pow_const p).aemeasurable]
    _ ≤ 1 + ∑' n : ℕ, ENNReal.ofReal (Real.exp (p * max K 0 / 4)) * ENNReal.ofReal M ^ (1 / 2 : ℝ) *
          ENNReal.ofReal qRat ^ n := by
        gcongr with n
        refine (hY n).trans ?_
        have hq0 : 0 ≤ qRat := (Real.exp_pos _).le
        rw [mul_right_comm (ENNReal.ofReal (Real.exp (p * max K 0 / 4))), ← ENNReal.ofReal_pow hq0,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (exp_term_le n hp0.le he hpξ)) zero_le
    _ = seriesBound p K M := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, seriesBound]

/-! ## Measurability -/

theorem measurable_holder_rho {D : DistRd d → ContMetric d} (hD : Measurable D) (K : Set (Rd d)) (β : ℝ) :
    Measurable fun g => holderConstRd (rho D g).1 K β :=
  (measurable_holderConstRd_cont K β).comp (measurable_subtype_coe.comp (measurable_rho hD))

theorem continuous_acrossDist_fun (z : Rd d) (a b : ℝ) :
    Continuous fun F : C(Rd d × Rd d, ℝ) =>
      ⨅ u ∈ Metric.sphere z a, ⨅ v ∈ Metric.sphere z b, ENNReal.ofReal (F (u, v)) := by
  have hK : IsCompact (Metric.sphere z a ×ˢ Metric.sphere z b) :=
    (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hf : Continuous (fun q : C(Rd d × Rd d, ℝ) × (Rd d × Rd d) => ENNReal.ofReal (q.1 q.2)) :=
    ENNReal.continuous_ofReal.comp continuous_eval
  convert hK.continuous_sInf
    (f := fun (F : C(Rd d × Rd d, ℝ)) (p : Rd d × Rd d) => ENNReal.ofReal (F p)) hf using 1
  funext F
  rw [sInf_image, biInf_prod]

theorem measurable_acrossDist_rho {D : DistRd d → ContMetric d} (hD : Measurable D) (z : Rd d) (a b : ℝ) :
    Measurable fun g => acrossDist (rho D g) z a b :=
  (continuous_acrossDist_fun z a b).measurable.comp (measurable_subtype_coe.comp (measurable_rho hD))

/-! ## G (3.7)–(3.9): the Hölder growth `A` -/

theorem lintegral_holderGrowth_le (hd : 2 ≤ d) {ξ β : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (distExp d ξ) D) {K : ℝ}
    (hK : ∀ s : ℝ, 0 < s → Var[fun h : DistRd d => sphereAvg h s 0; normLGFLaw d] ≤ |Real.log s| + K)
    {p : ℝ} (hp : 1 ≤ p) (hβ : 0 ≤ β) (ha : phiXi d ξ ≤ 5 / 4) (hpξ : p * ξ ^ 2 ≤ 1 / 4) {M : ℝ}
    (hM : ∫⁻ g, holderConstRd (rho D g).1 (Metric.closedBall 0 4) β ^ (2 * p) ∂(normLGFLaw d) ≤
      ENNReal.ofReal M) :
    ∫⁻ g, holderGrowth β (rho D g) ^ p ∂(normLGFLaw d) ≤ seriesBound p K M := by
  set a := phiXi d ξ with hadef
  set X : DistRd d → ℝ≥0∞ := fun g => holderConstRd (rho D g).1 (Metric.closedBall 0 4) β with hXdef
  have hXm : Measurable X := measurable_holder_rho hD.measurable _ _
  set Y : ℕ → DistRd d → ℝ≥0∞ := fun n g =>
    (2 : ℝ≥0∞)⁻¹ ^ (2 * n) * holderConstRd (rho D g).1 (Metric.closedBall 0 (2 ^ (n + 2))) β with hYdef
  have hYm : ∀ n, Measurable (Y n) := fun n => (measurable_holder_rho hD.measurable _ _).const_mul _
  refine lintegral_max_one_iSup_le hd (e := a - β - 2) hp ?_ hpξ hYm fun n => ?_
  · nlinarith
  have hr : (0 : ℝ) < 2 ^ n := pow_pos two_pos n
  refine lintegral_scale_term_le hd hK hr ξ (Real.exp_pos _).le (by linarith) hXm hM ?_
  filter_upwards [ae_rho_dilate hd hξ hD hr] with g hg
  have h1 := holderConstRd_dilate_le hr
    (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le) hg 4 β
  rw [show (2 : ℝ) ^ n * 4 = 2 ^ (n + 2) by ring] at h1
  have hcoef : (2 : ℝ≥0∞)⁻¹ ^ (2 * n) *
      ENNReal.ofReal ((2 ^ n) ^ a * Real.exp (ξ * sphereAvg g (2 ^ n) 0) * ((2 ^ n) ^ β)⁻¹) =
      ENNReal.ofReal (Real.exp (n * Real.log 2 * (a - β - 2))) *
        ENNReal.ofReal (Real.exp (ξ * sphereAvg g (2 ^ n) 0)) := by
    have h2 : (2 : ℝ≥0∞)⁻¹ ^ (2 * n) = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (2 * n)) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [two_pow_rpow_eq_exp, two_pow_rpow_eq_exp, inv_pow, two_pow_eq_exp, ← Real.exp_neg, ← Real.exp_neg,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  calc Y n g ≤ (2 : ℝ≥0∞)⁻¹ ^ (2 * n) *
        (ENNReal.ofReal ((2 ^ n) ^ a * Real.exp (ξ * sphereAvg g (2 ^ n) 0) * ((2 ^ n) ^ β)⁻¹) *
          X (recentre 1 (2 ^ n) 0 g)) := by
        simp only [hYdef, hXdef]
        gcongr
    _ = _ := by rw [← mul_assoc, hcoef, mul_assoc]

/-! ## G Lemma 3.1, the claim for `I` -/

theorem lintegral_crossDecay_inv_le (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (distExp d ξ) D) {K : ℝ}
    (hK : ∀ s : ℝ, 0 < s → Var[fun h : DistRd d => sphereAvg h s 0; normLGFLaw d] ≤ |Real.log s| + K)
    {p : ℝ} (hp : 1 ≤ p) (ha : 3 / 4 ≤ phiXi d ξ) (hpξ : p * ξ ^ 2 ≤ 1 / 4) {M : ℝ}
    (hM : ∫⁻ g, (acrossDist (rho D g) 0 4 8)⁻¹ ^ (2 * p) ∂(normLGFLaw d) ≤ ENNReal.ofReal M) :
    ∫⁻ g, (crossDecay (rho D g))⁻¹ ^ p ∂(normLGFLaw d) ≤ seriesBound p K M := by
  set a := phiXi d ξ with hadef
  set X : DistRd d → ℝ≥0∞ := fun g => (acrossDist (rho D g) 0 4 8)⁻¹ with hXdef
  have hXm : Measurable X := (measurable_acrossDist_rho hD.measurable _ _ _).inv
  set Y : ℕ → DistRd d → ℝ≥0∞ := fun n g =>
    (ENNReal.ofReal (2 ^ (-(n : ℝ) / 4)) * acrossDist (rho D g) 0 (2 ^ (n + 2)) (2 ^ (n + 3)))⁻¹ with hYdef
  have hYm : ∀ n, Measurable (Y n) := fun n =>
    ((measurable_acrossDist_rho hD.measurable _ _ _).const_mul _).inv
  have hp0 : 0 < p := by linarith
  calc ∫⁻ g, (crossDecay (rho D g))⁻¹ ^ p ∂(normLGFLaw d)
      ≤ ∫⁻ g, (max 1 (⨆ n, Y n g)) ^ p ∂(normLGFLaw d) := by
        refine lintegral_mono fun g => ENNReal.rpow_le_rpow ?_ hp0.le
        refine (inv_min_one_le _).trans (le_of_eq ?_)
        rw [ENNReal.inv_iInf]
    _ ≤ seriesBound p K M := by
      refine lintegral_max_one_iSup_le hd (e := 1 / 4 - a) hp ?_ hpξ hYm fun n => ?_
      · nlinarith
      have hr : (0 : ℝ) < 2 ^ n := pow_pos two_pos n
      refine (lintegral_scale_term_le hd hK hr (-ξ) (c := Real.exp (n * Real.log 2 * (1 / 4 - a)))
        (Real.exp_pos _).le hp0.le hXm hM ?_).trans_eq (by rw [neg_sq])
      filter_upwards [ae_rho_dilate hd hξ hD hr] with g hg
      set S := ((2 : ℝ) ^ n) ^ a * Real.exp (ξ * sphereAvg g (2 ^ n) 0) with hSdef
      have hS : 0 < ((2 : ℝ) ^ n) ^ a * Real.exp (ξ * sphereAvg g (2 ^ n) 0) :=
        mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _)
      have h1 := acrossDist_dilate_ge hr hS.le hg 4 8
      rw [show (2 : ℝ) ^ n * 4 = 2 ^ (n + 2) by ring, show (2 : ℝ) ^ n * 8 = 2 ^ (n + 3) by ring] at h1
      have hw : (0 : ℝ) < 2 ^ (-(n : ℝ) / 4) := Real.rpow_pos_of_pos two_pos _
      calc Y n g ≤ (ENNReal.ofReal (2 ^ (-(n : ℝ) / 4)) *
            (ENNReal.ofReal (((2 : ℝ) ^ n) ^ a * Real.exp (ξ * sphereAvg g (2 ^ n) 0)) *
              acrossDist (rho D (recentre 1 (2 ^ n) 0 g)) 0 4 8))⁻¹ := by
            simp only [hYdef]
            exact ENNReal.inv_le_inv.2 (by gcongr)
        _ = ENNReal.ofReal (Real.exp (n * Real.log 2 * (1 / 4 - a))) *
              (ENNReal.ofReal (Real.exp (-ξ * sphereAvg g (2 ^ n) 0)) *
                X (recentre 1 (2 ^ n) 0 g)) := by
            have hpos : 0 < 2 ^ (-(n : ℝ) / 4) * (((2 : ℝ) ^ n) ^ a * Real.exp (ξ * sphereAvg g (2 ^ n) 0)) :=
              mul_pos hw hS
            rw [← mul_assoc, ← ENNReal.ofReal_mul hw.le,
              ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hpos).ne') (Or.inl ENNReal.ofReal_ne_top),
              ← ENNReal.ofReal_inv_of_pos hpos, ← mul_assoc (ENNReal.ofReal (Real.exp _)),
              ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            congr 2
            rw [Real.rpow_def_of_pos two_pos, two_pow_rpow_eq_exp, ← Real.exp_add, ← Real.exp_add,
              ← Real.exp_neg, ← Real.exp_add]
            congr 1
            ring

/-! ## Main statements (PLAN-G PG-SC) -/

theorem le_ofReal_toReal_of_le {x y : ℝ≥0∞} (hy : y ≠ ⊤) {C : ℝ} (hC : y.toReal ≤ C) (hxy : x ≤ y) :
    x ≤ ENNReal.ofReal C :=
  hxy.trans ((ENNReal.ofReal_toReal hy).symm.le.trans (ENNReal.ofReal_le_ofReal hC))

/-- **G Lemma 3.1 / Proposition 3.2, scaling part**: uniform moments of `A` (G (3.4)) and of `I⁻¹` (G (3.5)), from the
unit-scale input, for every `d ≥ 2`. -/
theorem uniform_scale_moments_of_input (hd : 2 ≤ d) {ξ₁ β : ℝ} (hI : UnitScaleInput d ξ₁ β) :
    ∀ p : ℝ, 1 ≤ p → ∃ ξp C : ℝ, 0 < ξp ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξp,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
        ∫⁻ g, holderGrowth β (rho D g) ^ p ∂(normLGFLaw d) ≤ ENNReal.ofReal C ∧
        ∫⁻ g, (crossDecay (rho D g))⁻¹ ^ p ∂(normLGFLaw d) ≤ ENNReal.ofReal C := by
  intro p hp
  obtain ⟨K, hK⟩ := exists_variance_sphereAvg_le (d := d) hd
  obtain ⟨ξh, Ch, hξh, hCh⟩ := hI.holder (2 * p) (by linarith)
  obtain ⟨ξc, Cc, hξc, hCc⟩ := hI.cross 0 4 8 (2 * p) (by norm_num) (by norm_num) (by linarith)
  set s := Real.sqrt (2 * d) with hsdef
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hp0 : 0 < p := by linarith
  refine ⟨min (min ξ₁ (min ξh ξc)) (min (1 / (4 * (s + 1))) (1 / (4 * p))),
    max (seriesBound p K Ch).toReal (seriesBound p K Cc).toReal, ?_, ?_⟩
  · exact lt_min (lt_min hI.pos (lt_min hξh hξc)) (lt_min (by positivity) (by positivity))
  intro ξ hξ D hD
  have hξ0 : 0 < ξ := hξ.1
  have hξ1 : ξ ≤ ξ₁ := hξ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hξh' : ξ ≤ ξh := hξ.2.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hξc' : ξ ≤ ξc := hξ.2.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hξs : ξ ≤ 1 / (4 * (s + 1)) := hξ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξp : ξ ≤ 1 / (4 * p) := hξ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the parameter window
  have hsξ : s * ξ ≤ 1 / 4 := by
    have h1 : (s + 1) * ξ ≤ 1 / 4 := by
      rw [le_div_iff₀ (by positivity)] at hξs
      nlinarith
    nlinarith
  have hξle1 : ξ ≤ 1 := by
    have : 1 / (4 * (s + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hpξ : p * ξ ^ 2 ≤ 1 / 4 := by
    have h1 : p * ξ ≤ 1 / 4 := by
      rw [le_div_iff₀ (by positivity)] at hξp
      nlinarith
    nlinarith
  have ha_up : phiXi d ξ ≤ 5 / 4 := by
    have := phiXi_le_one_add_sqrt_mul hd hξ0.le
    rw [← hsdef] at this; linarith
  have ha_lo : 3 / 4 ≤ phiXi d ξ := by
    have := one_sub_sqrt_mul_le_phiXi hd hξ0.le
    rw [← hsdef] at this; linarith
  constructor
  · refine le_ofReal_toReal_of_le (seriesBound_ne_top _ _ _) (le_max_left _ _) ?_
    exact lintegral_holderGrowth_le hd hξ0 hD hK hp hI.beta_pos.le ha_up hpξ
      (hCh ξ ⟨hξ0, le_min hξ1 hξh'⟩ D hD)
  · refine le_ofReal_toReal_of_le (seriesBound_ne_top _ _ _) (le_max_right _ _) ?_
    exact lintegral_crossDecay_inv_le hd hξ0 hD hK hp ha_lo hpξ (hCc ξ ⟨hξ0, le_min hξ1 hξc'⟩ D hD)

/-- **G Lemma 3.1, the separated infimum** `J(B̄_R, δ)`: uniform inverse moments of every order, from the unit-scale
crossing moments at finitely many centres (a finite `δ/4`-net of `B̄_R`) and the length property; no scaling. -/
theorem uniform_sepInf_moments_of_input (hd : 2 ≤ d) {ξ₁ β : ℝ} (hI : UnitScaleInput d ξ₁ β) :
    ∀ R δ p : ℝ, 0 < R → 0 < δ → 1 ≤ p → ∃ ξp C : ℝ, 0 < ξp ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξp,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
        ∫⁻ g, (sepInfRd (rho D g) (Metric.closedBall 0 R) δ)⁻¹ ^ p ∂(normLGFLaw d) ≤ ENNReal.ofReal C := by
  intro R δ p _hR hδ hp
  have hp0 : 0 < p := by linarith
  obtain ⟨T, -, hTfin, hTcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : Rd d) R)
    (by positivity : (0 : ℝ) < δ / 4)
  set Tf := hTfin.toFinset with hTf
  have hcov : Metric.closedBall (0 : Rd d) R ⊆ ⋃ z ∈ (Tf : Set (Rd d)), Metric.ball z (δ / 4) := by
    rw [hTf, Set.Finite.coe_toFinset]; exact hTcov
  choose ξq Kq hξq hKq using fun z : Rd d =>
    hI.cross z (δ / 4) (δ / 2) p (by positivity) (by linarith) hp0
  obtain ⟨ε, hε, hεle⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Tf, ε ≤ ξq z := by
    by_cases hT : Tf.Nonempty
    · exact ⟨Tf.inf' hT ξq, (Finset.lt_inf'_iff hT).2 fun z _ => hξq z, fun z hz => Finset.inf'_le _ hz⟩
    · exact ⟨1, one_pos, fun z hz => (hT ⟨z, hz⟩).elim⟩
  refine ⟨min ξ₁ ε, ∑ z ∈ Tf, max (Kq z) 0, lt_min hI.pos hε, fun ξ hξ D hD => ?_⟩
  have hspec := normLGFLaw_spec_holds d hd
  have := hspec.1
  have hlen : ∀ᵐ g ∂(normLGFLaw d), (rho D g).IsLength := by
    filter_upwards [hD.length (normLGFLaw d) id hspec.2.1.1.isLGFPlusCont] with g hg
    exact ContMetric.isLength_smul _ hg
  calc ∫⁻ g, (sepInfRd (rho D g) (Metric.closedBall 0 R) δ)⁻¹ ^ p ∂(normLGFLaw d)
      ≤ ∫⁻ g, ∑ z ∈ Tf, (acrossDist (rho D g) z (δ / 4) (δ / 2))⁻¹ ^ p ∂(normLGFLaw d) := by
        refine lintegral_mono_ae (hlen.mono fun g hg => ?_)
        refine (ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.2
          (biInf_acrossDist_le_sepInfRd (rho D g) hg hδ hcov)) hp0.le).trans ?_
        simp only [Finset.mem_coe]
        rw [ENNReal.inv_iInf]
        simp_rw [ENNReal.inv_iInf]
        exact biSup_rpow_le_sum Tf _ hp0
    _ = ∑ z ∈ Tf, ∫⁻ g, (acrossDist (rho D g) z (δ / 4) (δ / 2))⁻¹ ^ p ∂(normLGFLaw d) :=
        lintegral_finsetSum _ fun z _ =>
          ((measurable_acrossDist_rho hD.measurable _ _ _).inv.pow_const _)
    _ ≤ ∑ z ∈ Tf, ENNReal.ofReal (max (Kq z) 0) := by
        refine Finset.sum_le_sum fun z hz => (hKq z ξ ⟨hξ.1, ?_⟩ D hD).trans
          (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        exact le_min (hξ.2.trans (min_le_left _ _)) (hξ.2.trans ((min_le_right _ _).trans (hεle z hz)))
    _ = ENNReal.ofReal (∑ z ∈ Tf, max (Kq z) 0) :=
        (ENNReal.ofReal_sum_of_nonneg fun z _ => le_max_right _ _).symm

end SmallParameterAllDim.G
