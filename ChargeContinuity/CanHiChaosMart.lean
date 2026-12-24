import ChargeContinuity.CanHiChaosCov
import ChargeContinuity.CanHiChaosThick
import NonposCharge.Proofs.S03InvLab
import LBMHigherDim.GMC.Martingale

/-!
# The approximations of the chaos are a martingale (paper, page 7)

For a starting depth `k` (the field `X_k = X - H_k`): `apxK S β k n = exp(-β H_{k,k+n}(x) - β² n (log 2)/2) dx` and `chaosK S β k` is its vague limit; for `k = 0` these are `chaosApprox`, `chaos` (`chaosK_zero`).
* `setLIntegral_massK_succ`, `martingale_massK`: the masses of test functions are martingales for the noise of the scales in `(2^{-k-n}, 2^{-k})`.
* `ae_isVagueLimitSeq_apxK`: almost surely the vague limit exists. Every dimension, every real `β`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric NonposCharge NonposCharge.Proofs
open scoped ENNReal NNReal

namespace ChargeContinuity.CanHi

/-! ### Measurability for any `σ`-algebra on the probability space -/

section Gen
variable {d : ℕ} {Ω : Type*} (m : MeasurableSpace Ω) {u : Space d → Ω → ℝ}

theorem gen_uncurry (hc : ∀ ω, Continuous fun x => u x ω) (hm : ∀ x, Measurable (u x)) : Measurable fun p : Ω × Space d => u p.2 p.1 :=
  (measurable_uncurry_of_continuous_of_measurable (u := u) hc hm).comp measurable_swap

theorem gen_dens (hm : ∀ x, Measurable (u x)) (β c : ℝ) (x : Space d) : Measurable fun ω => ENNReal.ofReal (Real.exp (-β * u x ω - c)) :=
  (((hm x).const_mul (-β)).sub_const _).exp.ennreal_ofReal

theorem gen_mass (hc : ∀ ω, Continuous fun x => u x ω) (hm : ∀ x, Measurable (u x)) (β c : ℝ) {g : Space d → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun ω => ∫⁻ x, g x * ENNReal.ofReal (Real.exp (-β * u x ω - c)) :=
  ((hg.comp measurable_snd).mul (((gen_uncurry m hc hm).const_mul (-β)).sub_const _).exp.ennreal_ofReal).lintegral_prod_right'

theorem gen_ind {s : Set Ω} (hs : MeasurableSet s) (hm : ∀ x, Measurable (u x)) (β c : ℝ) (a : ℝ≥0∞) (x : Space d) :
    Measurable fun ω => s.indicator 1 ω * (a * ENNReal.ofReal (Real.exp (-β * u x ω - c))) :=
  (measurable_one.indicator hs).mul (measurable_const.mul (gen_dens m hm β c x))

end Gen

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem le_add_nat (k : ℝ) (n : ℕ) : k ≤ k + n := le_add_of_nonneg_right n.cast_nonneg

def densR (S : Setup K P) (β k : ℝ) (n : ℕ) (x : Space d) (ω : Ω) : ℝ := Real.exp (-β * S.H k (k + n) x ω - β ^ 2 / 2 * (n * Real.log 2))

def apxK (S : Setup K P) (β k : ℝ) (n : ℕ) (ω : Ω) : Measure (Space d) := volume.withDensity fun x => ENNReal.ofReal (densR S β k n x ω)

/-- **The chaos of `-X_k` at `β`**, `X_k = X - H_k`: the vague limit of `exp(-β H_{k,k+n} - β² n (log 2)/2) dx`. -/
def chaosK (S : Setup K P) (β k : ℝ) (ω : Ω) : Measure (Space d) := LBMHigherDim.vagueLim fun n => apxK S β k n ω

theorem apxK_zero (S : Setup K P) (β : ℝ) (n : ℕ) (ω : Ω) : apxK S β 0 n ω = chaosApprox S β n ω := by
  simp only [apxK, densR, chaosApprox, zero_add]

theorem chaosK_zero (S : Setup K P) (β : ℝ) (ω : Ω) : chaosK S β 0 ω = chaos S β ω := by
  simp only [chaosK, chaos, apxK_zero]

theorem densR_pos (S : Setup K P) (β k : ℝ) (n : ℕ) (x : Space d) (ω : Ω) : 0 < densR S β k n x ω := Real.exp_pos _

theorem continuous_densR' (S : Setup K P) (β k : ℝ) (n : ℕ) (ω : Ω) : Continuous fun x => densR S β k n x ω :=
  Real.continuous_exp.comp ((continuous_const.mul (S.continuous_H (le_add_nat k n) ω)).sub continuous_const)

instance isLocallyFiniteMeasure_apxK (S : Setup K P) (β k : ℝ) (n : ℕ) (ω : Ω) : IsLocallyFiniteMeasure (apxK S β k n ω) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (continuous_densR' S β k n ω)

instance isLocallyFiniteMeasure_chaosK (S : Setup K P) (β k : ℝ) (ω : Ω) : IsLocallyFiniteMeasure (chaosK S β k ω) := LBMHigherDim.isLocallyFiniteMeasure_vagueLim _

/-! ### The noise of the scales `(2^{-t}, 2^{-s})` -/

/-- the scales `(2^{-t}, 2^{-s}]` -/
def stripe (d : ℕ) (s t : ℝ) : Set (ℝ × Space d) := Ioc ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-s)) ×ˢ univ

omit [NeZero d] in
theorem stripe_disjoint (r s t : ℝ) : Disjoint (stripe d r s) (stripe d s t) := disjoint_left.2 fun _ h1 h2 => (h1.1.1.trans_le h2.1.2).false

/-- the completed `σ`-algebra of the noise of the scales `(2^{-t}, 2^{-s}]` -/
@[instance_reducible] def Nz (S : Setup K P) (s t : ℝ) : MeasurableSpace Ω := noiseBlockSigma P S.W (stripe d s t)

theorem Nz_le (S : Setup K P) (s t : ℝ) : Nz S s t ≤ mΩ := HigherDimLQGMetric.wnsComplete_le _ P

theorem Nz_mono (S : Setup K P) {s s' t t' : ℝ} (h1 : s' ≤ s) (h2 : t ≤ t') : Nz S s t ≤ Nz S s' t' :=
  noiseBlockSigma_mono (prod_mono_left (Ioc_subset_Ioc (scale_le h2) (scale_le h1)))

omit [NeZero d] in
/-- the noise in two disjoint sets of scales and places is independent -/
theorem two_blocks {W : WhiteNoiseIndex d → Ω → ℝ} (hW : HigherDimLFPP.IsWhiteNoise P W) {A B : Set (ℝ × Space d)} (h : Disjoint A B) :
    Indep (noiseBlockSigma P W A) (noiseBlockSigma P W B) P := by
  let E : Bool → Set (ℝ × Space d) := fun b => bif b then A else B
  have hE : Pairwise fun i j => Disjoint (E i) (E j) := by
    rintro (_ | _) (_ | _) h'
    · exact absurd rfl h'
    · exact h.symm
    · exact h
    · exact absurd rfl h'
  have h1 := (iIndep_noiseBlockSigma hW E hE).indep (show true ≠ false by decide)
  exact h1

theorem indep_Nz (S : Setup K P) (r s t : ℝ) : Indep (Nz S r s) (Nz S s t) P := two_blocks S.whiteNoise (stripe_disjoint r s t)

theorem measurable_H_Nz (S : Setup K P) {s t : ℝ} (hst : s ≤ t) (x : Space d) : Measurable[Nz S s t] (S.H s t x) := by
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  exact (measurable_noiseBlockSigma (S.measurable_H hst x) (bandKer_supported hR (mem_univ x) s t) ((S.band_le hst).ae_eq x)).mono
    (noiseBlockSigma_mono (prod_mono_right (subset_univ _))) le_rfl

theorem measurable_densR_amb (S : Setup K P) (β k : ℝ) (n : ℕ) : Measurable fun p : Ω × Space d => densR S β k n p.2 p.1 :=
  (((measurable_band_uncurry S (le_add_nat k n)).const_mul (-β)).sub_const _).exp

/-! ### The masses -/

/-- the mass `∫ g dμ_n` for `g ≥ 0` -/
def massK (S : Setup K P) (β k : ℝ) (n : ℕ) (g : Space d → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ := ∫⁻ x, g x * ENNReal.ofReal (densR S β k n x ω)

theorem measurable_massK (S : Setup K P) (β k : ℝ) (n : ℕ) {g : Space d → ℝ≥0∞} (hg : Measurable g) : Measurable[Nz S k (k + n)] (massK S β k n g) :=
  gen_mass (Nz S k (k + n)) (S.continuous_H (le_add_nat k n)) (measurable_H_Nz S (le_add_nat k n)) β _ hg

theorem lintegral_apxK (S : Setup K P) (β k : ℝ) (n : ℕ) {g : Space d → ℝ≥0∞} (hg : Measurable g) (ω : Ω) : ∫⁻ x, g x ∂(apxK S β k n ω) = massK S β k n g ω := by
  rw [apxK, lintegral_withDensity_eq_lintegral_mul _ (continuous_densR' S β k n ω).measurable.ennreal_ofReal hg]
  exact lintegral_congr fun x => mul_comm _ _

/-- the density of the last scale -/
def inc (S : Setup K P) (β k : ℝ) (n : ℕ) (x : Space d) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-β * S.H (k + n) (k + (n + 1 : ℕ)) x ω - β ^ 2 / 2 * Real.log 2))

theorem le_succ_depth (k : ℝ) (n : ℕ) : k + n ≤ k + (n + 1 : ℕ) := by push_cast; linarith

theorem lintegral_inc (S : Setup K P) (β k : ℝ) (n : ℕ) (x : Space d) : ∫⁻ ω, inc S β k n x ω ∂P = 1 := by
  have h : ∀ ω, inc S β k n x ω = ENNReal.ofReal (Real.exp (-(β ^ 2 / 2 * Real.log 2))) * ENNReal.ofReal (Real.exp (-β * S.H (k + n) (k + (n + 1 : ℕ)) x ω)) := fun ω => by
    rw [inc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  simp only [h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_band S (-β) (le_succ_depth k n) x, ← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.rpow_def_of_pos two_pos, ← Real.exp_add]
  rw [show -(β ^ 2 / 2 * Real.log 2) + Real.log 2 * ((-β) ^ 2 * (k + (n + 1 : ℕ) - (k + n)) / 2) = 0 by push_cast; ring, Real.exp_zero, ENNReal.ofReal_one]

theorem ae_densR_succ (S : Setup K P) (β k : ℝ) (n : ℕ) : ∀ᵐ ω ∂P, ∀ x, ENNReal.ofReal (densR S β k (n + 1) x ω) = ENNReal.ofReal (densR S β k n x ω) * inc S β k n x ω := by
  filter_upwards [ae_band_add S (le_add_nat k n) (le_succ_depth k n)] with ω h x
  rw [inc, densR, densR, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, h x]
  congr 2; push_cast; ring

/-- **The martingale step.** -/
theorem setLIntegral_massK_succ (S : Setup K P) (β k : ℝ) (n : ℕ) {g : Space d → ℝ≥0∞} (hg : Measurable g) {s : Set Ω} (hs : MeasurableSet[Nz S k (k + n)] s) :
    ∫⁻ ω in s, massK S β k (n + 1) g ω ∂P = ∫⁻ ω in s, massK S β k n g ω ∂P := by
  have := S.isProbabilityMeasure
  have hsm : MeasurableSet s := Nz_le S _ _ s hs
  set A : Ω → Space d → ℝ≥0∞ := fun ω x => s.indicator 1 ω * (g x * ENNReal.ofReal (densR S β k n x ω)) with hA
  have hAm : Measurable fun p : Ω × Space d => A p.1 p.2 :=
    ((measurable_one.indicator hsm).comp measurable_fst).mul ((hg.comp measurable_snd).mul (measurable_densR_amb S β k n).ennreal_ofReal)
  have hEm : Measurable fun p : Ω × Space d => inc S β k n p.2 p.1 := (((measurable_band_uncurry S (le_succ_depth k n)).const_mul (-β)).sub_const _).exp.ennreal_ofReal
  have hL : ∀ᵐ ω ∂P, s.indicator (massK S β k (n + 1) g) ω = ∫⁻ x, A ω x * inc S β k n x ω := by
    filter_upwards [ae_densR_succ S β k n] with ω h
    by_cases hω : ω ∈ s
    · simp only [indicator_of_mem hω, hA, Pi.one_apply, one_mul, massK]
      exact lintegral_congr fun x => by rw [h x, mul_assoc]
    · simp [indicator_of_notMem hω, hA]
  have hR : ∀ ω, s.indicator (massK S β k n g) ω = ∫⁻ x, A ω x := fun ω => by
    by_cases hω : ω ∈ s
    · simp only [indicator_of_mem hω, hA, Pi.one_apply, one_mul, massK]
    · simp [indicator_of_notMem hω, hA]
  rw [← lintegral_indicator hsm, ← lintegral_indicator hsm, lintegral_congr_ae hL, lintegral_congr hR, lintegral_lintegral_swap (f := fun ω x => A ω x * inc S β k n x ω) (hAm.mul hEm).aemeasurable,
    lintegral_lintegral_swap (f := A) hAm.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hAx : Measurable[Nz S k (k + n)] fun ω => A ω x := gen_ind (Nz S k (k + n)) hs (measurable_H_Nz S (le_add_nat k n)) β _ (g x) x
  have hEx : Measurable[Nz S (k + n) (k + (n + 1 : ℕ))] fun ω => inc S β k n x ω := gen_dens (Nz S (k + n) (k + (n + 1 : ℕ))) (measurable_H_Nz S (le_succ_depth k n)) β _ x
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (Nz_le S _ _) (Nz_le S _ _) (indep_Nz S k (k + n) (k + (n + 1 : ℕ))) hAx hEx, lintegral_inc, mul_one]

theorem lintegral_massK (S : Setup K P) (β k : ℝ) (n : ℕ) {g : Space d → ℝ≥0∞} (hg : Measurable g) : ∫⁻ ω, massK S β k n g ω ∂P = ∫⁻ x, g x := by
  have := S.isProbabilityMeasure
  induction n with
  | zero => simp [massK, densR, S.band_self]
  | succ n ih =>
    have h := setLIntegral_massK_succ S β k n hg (s := univ) MeasurableSet.univ
    rwa [Measure.restrict_univ, ih] at h

theorem massK_lt_top (S : Setup K P) (β k : ℝ) (n : ℕ) {f : Space d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) (ω : Ω) :
    massK S β k n (fun x => ENNReal.ofReal (f x)) ω < ∞ := by
  have h := ((hf.mul (continuous_densR' S β k n ω)).integrable_of_hasCompactSupport (μ := volume) (hfc.mul_right)).lintegral_lt_top
  refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) h
  rw [Pi.mul_apply, ENNReal.ofReal_mul (hf0 x)]

theorem integral_apxK (S : Setup K P) (β k : ℝ) (n : ℕ) {f : Space d → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) (ω : Ω) :
    ∫ x, f x ∂(apxK S β k n ω) = (massK S β k n (fun x => ENNReal.ofReal (f x)) ω).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable, lintegral_apxK S β k n hf.measurable.ennreal_ofReal]

/-- the filtration of the scales above `2^{-k-n}` -/
def filK (S : Setup K P) (k : ℝ) : Filtration ℕ mΩ where
  seq n := Nz S k (k + n)
  mono' m n hmn := Nz_mono S le_rfl (by have : (m : ℝ) ≤ n := by exact_mod_cast hmn
                                        linarith)
  le' _ := Nz_le S _ _

/-- **The masses of a test function are a martingale.** -/
theorem martingale_massK (S : Setup K P) (β k : ℝ) {f : Space d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    Martingale (fun n ω => (massK S β k n (fun x => ENNReal.ofReal (f x)) ω).toReal) (filK S k) P := by
  have := S.isProbabilityMeasure
  have hg : Measurable fun x => ENNReal.ofReal (f x) := hf.measurable.ennreal_ofReal
  have hm : ∀ n, Measurable (massK S β k n fun x => ENNReal.ofReal (f x)) := fun n => (measurable_massK S β k n hg).mono (Nz_le S _ _) le_rfl
  refine martingale_of_setIntegral_eq_succ (fun n => ?_) (fun n => ?_) (fun n s hs => ?_)
  · exact (measurable_massK S β k n hg).ennreal_toReal.stronglyMeasurable
  · refine integrable_toReal_of_lintegral_ne_top (hm n).aemeasurable ?_
    rw [lintegral_massK S β k n hg]
    exact (hf.integrable_of_hasCompactSupport hfc).lintegral_lt_top.ne
  · rw [integral_toReal (hm n).aemeasurable (ae_of_all _ fun ω => massK_lt_top S β k n hf hfc hf0 ω),
      integral_toReal (hm (n + 1)).aemeasurable (ae_of_all _ fun ω => massK_lt_top S β k (n + 1) hf hfc hf0 ω), setLIntegral_massK_succ S β k n hg hs]

theorem eLpNorm_massK_le (S : Setup K P) (β k : ℝ) {f : Space d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) (n : ℕ) :
    eLpNorm (fun ω => (massK S β k n (fun x => ENNReal.ofReal (f x)) ω).toReal) 1 P ≤ ((∫⁻ x, ENNReal.ofReal (f x)).toNNReal : ℝ≥0) := by
  rw [eLpNorm_one_eq_lintegral_enorm, ENNReal.coe_toNNReal (hf.integrable_of_hasCompactSupport hfc).lintegral_lt_top.ne, ← lintegral_massK S β k n hf.measurable.ennreal_ofReal]
  refine (lintegral_congr fun ω => ?_).le
  rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (massK_lt_top S β k n hf hfc hf0 ω).ne]

theorem ae_tendsto_of_nonneg (S : Setup K P) (β k : ℝ) {f : Space d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    ∀ᵐ ω ∂P, ∃ L, Tendsto (fun n => ∫ x, f x ∂(apxK S β k n ω)) atTop (𝓝 L) := by
  have := S.isProbabilityMeasure
  filter_upwards [(martingale_massK S β k hf hfc hf0).submartingale.ae_tendsto_limitProcess (eLpNorm_massK_le S β k hf hfc hf0)] with ω hω
  exact ⟨_, hω.congr fun n => (integral_apxK S β k n hf hf0 ω).symm⟩

/-- **Almost surely the chaos exists as a vague limit**: every dimension, every starting depth, every real `β`. -/
theorem ae_isVagueLimitSeq_apxK (S : Setup K P) (β k : ℝ) : ∀ᵐ ω ∂P, LBMHigherDim.IsVagueLimitSeq (fun n => apxK S β k n ω) (chaosK S β k ω) := by
  have h1 : ∀ᵐ ω ∂P, ∀ n, ∃ L, Tendsto (fun j => ∫ x, GMCTilings.cutoffBall d n x ∂(apxK S β k j ω)) atTop (𝓝 L) :=
    ae_all_iff.2 fun n => ae_tendsto_of_nonneg S β k (GMCTilings.continuous_cutoffBall n) (GMCTilings.hasCompactSupport_cutoffBall n) (GMCTilings.cutoffBall_nonneg n)
  have h2 : ∀ᵐ ω ∂P, ∀ n j, ∃ L, Tendsto (fun i => ∫ x, GMCTilings.vagueFam d n j x ∂(apxK S β k i ω)) atTop (𝓝 L) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun j => ?_
    set f := GMCTilings.vagueFam d n j
    have hf : Continuous f := GMCTilings.continuous_vagueFam n j
    have hfc : HasCompactSupport f := GMCTilings.hasCompactSupport_vagueFam n j
    have hc1 : HasCompactSupport fun x => max (f x) 0 := hfc.comp_left (g := fun t : ℝ => max t 0) (by simp)
    have hc2 : HasCompactSupport fun x => max (-f x) 0 := hfc.neg.comp_left (g := fun t : ℝ => max t 0) (by simp)
    filter_upwards [ae_tendsto_of_nonneg S β k (hf.max continuous_const) hc1 fun x => le_max_right _ _, ae_tendsto_of_nonneg S β k (hf.neg.max continuous_const) hc2 fun x => le_max_right _ _]
      with ω ⟨L₁, h₁⟩ ⟨L₂, h₂⟩
    refine ⟨L₁ - L₂, (h₁.sub h₂).congr fun i => ?_⟩
    rw [← integral_sub ((hf.max continuous_const).integrable_of_hasCompactSupport hc1) ((hf.neg.max continuous_const).integrable_of_hasCompactSupport hc2)]
    exact integral_congr_ae (ae_of_all _ fun x => max_zero_sub_eq_self (f x))
  filter_upwards [h1, h2] with ω h1 h2
  exact LBMHigherDim.isVagueLimitSeq_vagueLim (LBMHigherDim.exists_isVagueLimitSeq_of_family (fun j => isLocallyFiniteMeasure_apxK S β k j ω) h1 h2)

end ChargeContinuity.CanHi
