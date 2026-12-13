import SmallParameterAllDim.R2.UE2.LfppUnit
import SmallParameterAllDim.R2.Continuum.Canonical
import GaussianLQG.Uniform.Limit

/-!
# The unit-annulus crossing of the canonical planar metric: every order on one window (packet RB-UE2, part 2)

GaussianLQG's passage to the limit (`UniformLimit.lintegral_le_of_canonical`, blueprint A.7) re-run for the unit-annulus
crossing `crossC` of `LfppUnit.lean` instead of the separated infimum `sepInf`:

* the normalization `(4B)⁻¹ λ_n ≤ 𝔞_{2⁻ⁿ} ≤ 2B λ_n` comes from (★) at the **single** order `p = 1`
  (`StarBound.lfppUniformMoments_lambda` at `p = 1`, `UniformLimit.aEps_bounds`); its window `γ₁` does not depend on
  the order of the crossing moment;
* `E[crossC(λ_n⁻¹ D^{2⁻ⁿ}_h)^{-p}] ≤ C_p` for `ξ ≤ 1/8` (`unitCross_lfpp`, every `p ≥ 1`);
* a.s. convergence along a subsequence, upper semicontinuity of `crossC` (`crossC_inv_le_liminf`) and Fatou.

Result (`canonCross_all`): one window `γ ∈ (0, γ₂]` on which `E[crossC(D^γ)^{-p}] ≤ C_p` for **every** `p ≥ 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace SmallParameterAllDim.R2.UE2

open GaussianLQG GaussianLQG.UniformLimit LQGMetric LQGMetric.DDDF

/-! ### `crossC` as an infimum over pairs; measurability; semicontinuity -/

/-- The pairs of the two circles of the unit annulus. -/
def crossPairs : Set (ℂ × ℂ) := {p | p.1 ∈ Metric.sphere cz (1 / 2) ∧ p.2 ∈ Metric.sphere cz (11 / 5)}

theorem crossC_eq_biInf_pairs (d : ℂ × ℂ → ℝ) :
    crossC d = ⨅ p ∈ crossPairs, ENNReal.ofReal (d p) := by
  unfold crossC
  refine le_antisymm (le_iInf₂ fun p hp => ?_) (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_)
  · exact iInf₂_le_of_le p.1 hp.1 (iInf₂_le_of_le p.2 hp.2 le_rfl)
  · exact iInf₂_le (f := fun (p : ℂ × ℂ) (_ : p ∈ crossPairs) => ENNReal.ofReal (d p)) (x, y) ⟨hx, hy⟩

theorem measurable_crossC_cont : Measurable fun d : C(ℂ × ℂ, ℝ) => crossC d := by
  simp_rw [crossC_eq_biInf_pairs]
  exact measurable_biInf_of_continuousOn _
    (fun d => (ENNReal.continuous_ofReal.comp d.continuous).continuousOn) measurable_ofReal_eval

theorem measurable_crossC_contMetric : Measurable fun d : ContMetric => crossC d.1 :=
  measurable_crossC_cont.comp measurable_subtype_coe

theorem aemeasurable_crossC {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : α → ℂ × ℂ → ℝ}
    (hc : ∀ᵐ a ∂μ, Continuous (X a)) (hm : ∀ q, AEMeasurable (fun a => X a q) μ) :
    AEMeasurable (fun a => crossC (X a)) μ := by
  obtain ⟨T, hTc, hTS, hST⟩ := TopologicalSpace.exists_countable_dense_subset crossPairs
  have : Countable T := hTc.to_subtype
  have hF : AEMeasurable (fun a => ⨅ q : T, ENNReal.ofReal (X a q)) μ :=
    AEMeasurable.iInf fun q => (hm q).ennreal_ofReal
  refine hF.congr ?_
  filter_upwards [hc] with a ha
  rw [crossC_eq_biInf_pairs, biInf_eq_biInf_of_subset_closure
    (F := fun q => ENNReal.ofReal (X a q)) hTS hST
    (ENNReal.continuous_ofReal.comp ha).continuousOn, iInf_subtype']

theorem crossC_le_ofReal {d : ℂ × ℂ → ℝ} {z w : ℂ} (hz : z ∈ Metric.sphere cz (1 / 2))
    (hw : w ∈ Metric.sphere cz (11 / 5)) : crossC d ≤ ENNReal.ofReal (d (z, w)) :=
  iInf₂_le_of_le z hz (iInf₂_le_of_le w hw le_rfl)

/-- If `d' ≤ a d` (with `a > 0`) then `crossC(d)⁻¹ ≤ a crossC(d')⁻¹`. -/
theorem crossC_inv_le_ofReal_mul {d d' : ℂ × ℂ → ℝ} {a : ℝ} (ha : 0 < a) (h : ∀ q, d' q ≤ a * d q) :
    (crossC d)⁻¹ ≤ ENNReal.ofReal a * (crossC d')⁻¹ := by
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha).ne'
  refine crossC_inv_le fun z hz w hw => ?_
  have h1 : crossC d' ≤ ENNReal.ofReal a * ENNReal.ofReal (d (z, w)) := by
    rw [← ENNReal.ofReal_mul ha.le]
    exact (crossC_le_ofReal hz hw).trans (ENNReal.ofReal_le_ofReal (h (z, w)))
  have h2 : (ENNReal.ofReal a * ENNReal.ofReal (d (z, w)))⁻¹ ≤ (crossC d')⁻¹ :=
    ENNReal.inv_le_inv.2 h1
  rw [ENNReal.mul_inv (Or.inl ha0) (Or.inl ENNReal.ofReal_ne_top)] at h2
  calc (ENNReal.ofReal (d (z, w)))⁻¹
      = ENNReal.ofReal a * ((ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal (d (z, w)))⁻¹) :=
        (ENNReal.mul_inv_cancel_left ha0 ENNReal.ofReal_ne_top).symm
    _ ≤ ENNReal.ofReal a * (crossC d')⁻¹ := by gcongr

/-- **Upper semicontinuity of the crossing**, in inverse form: if `f_k → d` pointwise and `crossC(f_k)⁻¹ ≤ b_k`, then
`crossC(d)⁻¹ ≤ liminf b_k`. -/
theorem crossC_inv_le_liminf {f : ℕ → ℂ × ℂ → ℝ} {d : ℂ × ℂ → ℝ}
    (hf : ∀ q, Tendsto (fun k => f k q) atTop (𝓝 (d q))) {b : ℕ → ℝ≥0∞}
    (hb : ∀ k, (crossC (f k))⁻¹ ≤ b k) : (crossC d)⁻¹ ≤ liminf b atTop := by
  refine crossC_inv_le fun z hz w hw => ?_
  have ht : Tendsto (fun k => (ENNReal.ofReal (f k (z, w)))⁻¹) atTop
      (𝓝 (ENNReal.ofReal (d (z, w)))⁻¹) :=
    (ENNReal.tendsto_ofReal (hf (z, w))).inv
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun k =>
    (ENNReal.inv_le_inv.2 (crossC_le_ofReal hz hw)).trans (hb k))

/-! ### The passage to the limit -/

/-- **Every order on one window, for the canonical metric.** There is `γ₂ ∈ (0, 2)` such that for every `p ≥ 1`
there is `C < ∞` with `E[crossC(D^γ_h)^{-p}] ≤ C` under `normGFFLaw`, for every `γ ∈ (0, γ₂]` (`D^γ = canon γ`). -/
theorem canonCross_all : ∃ γ₂ : ℝ, 0 < γ₂ ∧ γ₂ < 2 ∧ ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ γ ∈ Ioc (0 : ℝ) γ₂,
      ∫⁻ h, (crossC (Continuum.canon γ h).1)⁻¹ ^ p ∂normGFFLaw ≤ C := by
  obtain ⟨W, h₀, hW, hh, hae⟩ := DG.exists_wn_wholePlaneGFF
  have hP := hW.isProbabilityMeasure
  have hN := FieldCmp.isNormalizedWPGFF_norm hh
  have hstar := StarBound.lfppUniformMoments_lambda Uniform.ifaceHolderMomentU_holds hW hh hae
  obtain ⟨γ₁, hγ₁, H₁⟩ := hstar 1 le_rfl
  obtain ⟨C₁, hC₁, H₁'⟩ := H₁ normDisk isCompact_normDisk 1 one_pos
  set B : ℝ := C₁.toReal + 1 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨min γ₁ (1 / 8), lt_min hγ₁ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun p hp => ?_⟩
  have hp0 : 0 < p := by linarith
  obtain ⟨Cu, hCu, HU⟩ := unitCross_lfpp hp
  refine ⟨ENNReal.ofReal (2 * B) ^ p * Cu,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top) hCu, fun γ hγ => ?_⟩
  obtain ⟨hγ0, hγle⟩ := hγ
  have hγ₁' : γ ≤ γ₁ := hγle.trans (min_le_left _ _)
  have hγ8 : γ ≤ 1 / 8 := hγle.trans (min_le_right _ _)
  have hγ2 : γ < 2 := by linarith
  set ξ := xiGamma γ with hξdef
  have hξ : ξ ∈ Ioc (0 : ℝ) (1 / 8) := by
    obtain ⟨h1, h2⟩ := StarBound.xiGamma_mem_Ioc hγ0 hγ2
    exact ⟨h1, h2.trans hγ8⟩
  set c : ℕ → ℝ := fun n => lambdaN ξ W LQGDimension.ExistAsm.stdP n with hcdef
  have hc : ∀ n, 0 < c n := fun n => lambdaN_pos hW n
  have hr : ∀ n, 1 ≤ n → (4 * B)⁻¹ * c n ≤ aEps ξ ((2 : ℝ)⁻¹ ^ n) ∧
      aEps ξ ((2 : ℝ)⁻¹ ^ n) ≤ 2 * B * c n := by
    intro n hn
    obtain ⟨hA, hI⟩ := H₁' γ ⟨hγ0, hγ₁'⟩ n hn
    simp only [ENNReal.rpow_one] at hA hI
    exact aEps_bounds (by positivity) (hc n) hC₁ hA hI
  have HK : ∀ n, ∫⁻ g, (crossC (fun q => (c n)⁻¹ * lfppDist ξ ((2 : ℝ)⁻¹ ^ n) g q))⁻¹ ^ p
      ∂normGFFLaw ≤ Cu := fun n =>
    (StarBound.lintegral_normGFFLaw_le hN
      (fun g => (crossC (fun q => (c n)⁻¹ * lfppDist ξ ((2 : ℝ)⁻¹ ^ n) g q))⁻¹ ^ p)).trans
      (HU hW hh hae ξ hξ n)
  -- convergence along a subsequence
  have := isProbabilityMeasure_normGFFLaw
  have hconv := tendstoInProbLU_comp ((Continuum.canon_spec hγ0 hγ2).2 normGFFLaw id
    (isGFFPlusBddCont_of_isWholePlaneGFF isWholePlaneGFF_id_normGFFLaw)) tendsto_two_inv_pow_succ
  obtain ⟨ns, -, haeY⟩ := exists_subseq_ae_tendsto hconv
  set m : ℕ → ℕ := fun k => ns k + 1
  have hm1 : ∀ k, 1 ≤ m k := fun k => Nat.le_add_left 1 (ns k)
  set ε : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ m k
  have hε0 : ∀ k, ε k ≠ 0 := fun k => pow_ne_zero _ (by norm_num)
  set a : ℕ → ℝ := fun k => aEps ξ (ε k)
  have ha : ∀ k, 0 < a k := fun k =>
    lt_of_lt_of_le (mul_pos (by positivity) (hc (m k))) (hr (m k) (hm1 k)).1
  set X : ℕ → DistC → ℂ × ℂ → ℝ := fun k g q => (c (m k))⁻¹ * lfppDist ξ (ε k) g q
  set Y : ℕ → DistC → ℂ × ℂ → ℝ := fun k g q => (a k)⁻¹ * lfppDist ξ (ε k) g q
  have hYD : ∀ᵐ g ∂normGFFLaw, ∀ q, Tendsto (fun k => Y k g q) atTop
      (𝓝 ((Continuum.canon γ g).1 q)) := haeY
  have hXY : ∀ k g q, X k g q ≤ (2 * B) * Y k g q := fun k g q =>
    inv_mul_le_mul_inv_mul (by positivity) (hc (m k)) ENNReal.toReal_nonneg (ha k) (hr (m k) (hm1 k)).2
  have hpow : Monotone fun x : ℝ≥0∞ => x ^ p := ENNReal.monotone_rpow_of_nonneg hp0.le
  set v : ℕ → DistC → ℝ≥0∞ := fun k g => ENNReal.ofReal (2 * B) * (crossC (X k g))⁻¹ with hv
  have hpt : ∀ᵐ g ∂normGFFLaw,
      (crossC (Continuum.canon γ g).1)⁻¹ ^ p ≤ liminf (fun k => v k g ^ p) atTop := by
    filter_upwards [hYD] with g hg
    have h1 : (crossC (Continuum.canon γ g).1)⁻¹ ≤ liminf (fun k => v k g) atTop :=
      crossC_inv_le_liminf hg fun k => crossC_inv_le_ofReal_mul (by positivity) fun q => hXY k g q
    calc (crossC (Continuum.canon γ g).1)⁻¹ ^ p ≤ (liminf (fun k => v k g) atTop) ^ p :=
          ENNReal.rpow_le_rpow h1 hp0.le
      _ = liminf (fun k => v k g ^ p) atTop :=
          hpow.map_liminf_of_continuousAt _ ENNReal.continuous_rpow_const.continuousAt
  have hmeas : ∀ k, AEMeasurable (fun g => v k g ^ p) normGFFLaw := fun k =>
    ((aemeasurable_crossC (ae_continuous_lfppDist (hε0 k) _)
      (aemeasurable_lfppDist_apply (hε0 k) _)).inv.const_mul _).pow_const p
  calc ∫⁻ g, (crossC (Continuum.canon γ g).1)⁻¹ ^ p ∂normGFFLaw
      ≤ ∫⁻ g, liminf (fun k => v k g ^ p) atTop ∂normGFFLaw := lintegral_mono_ae hpt
    _ ≤ liminf (fun k => ∫⁻ g, v k g ^ p ∂normGFFLaw) atTop := lintegral_liminf_le' hmeas
    _ ≤ ENNReal.ofReal (2 * B) ^ p * Cu := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
        simp only [hv, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
        gcongr
        exact HK (m k)

end SmallParameterAllDim.R2.UE2
