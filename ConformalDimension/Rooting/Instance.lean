import ConformalDimension.Rooting.Continuous
import ConformalDimension.Rooting.Transfer
import ConformalDimension.Chaos.NormCov

/-!
# The instance of the rooting identity used by Proposition 7.2 (blueprint C §C.7.3.1 "Instance", §C.7.3.5;
packet PC4a item 2)

White noise `W` on `(Ω, P)`, `h̄ = hbar P W` (PC1: the normalized white-noise LGF), `H` a jointly continuous band field
(`IsBandField P W H`, PC1: `H_t(y) = W(bandT t y)` a.s., continuous in `(t, y) ∈ ℝ × ℝ^d`), `µ = canonGMC γ h̄`.

* `kbar φ`: the white-noise vector of `⟨h̄, φ⟩` (`hbar_ae`); **`isJointField_hbar_wn`**: any family `Z_i =ᵐ W(v_i)` of
  white-noise functionals with continuous covariance densities `⟪kbar φ, v_i⟫ = ∫ φ c_i` forms a joint field with `h̄`
  (joint Gaussianity from the isonormal process; no other input).
* `inner_kbar_bandT`: `⟪kbar φ, bandT t y⟫ = ∫ φ c_{t,y}` (PC1's `covariance_hbar_bandT`); `isJointField_band`,
  `isJointField_band_add` (band field plus any extra white-noise family, e.g. the constants `c'_y` of
  C.7.3.2 once their densities are computed).
* **`lintegral_canonGMC_rooted_band`** (the form Proposition 7.2 applies): for every Borel `G ≥ 0` on
  `(DistRd d × C(ℝ × ℝ^d, ℝ)) × ℝ^d`,
  `E ∫ G((h̄, H), x) µ(dx) = ∫ w_γ(x) E G((h̄ + γK̄(x,·), H + γ c_·(x)), x) dx`, where `(H + γc(x))(t, y) = H_t(y) +
  γ c_{t,y}(x)`; at the root, `(H + γc(x))(t, x) = H_t(x) + γ(t − b_x(t))` for `t ≥ 0` (`rootedBand_self`),
  `0 ≤ b_x(t) ≤ log 2 + 2^d + 4` (PC1's `bX_nonneg`, `bX_le`).
* **`lintegral_canonGMC_rooted_band_add`**: the same with an additional continuous white-noise field `Z` on a
  second-countable locally compact `T₂` (`G` on `(DistRd d × (C(ℝ × ℝ^d, ℝ) × C(T₂, ℝ))) × ℝ^d`).
* Transfer (blueprint C §C.5.1.2 with additional noise, continuous form): `IsJointField.ae_rooted_null_cont` (Borel null
  sets of `(h̄, Y) ∈ DistRd d × C(T, ℝ)`), `ae_rooted_null_band` (of `(h̄, H) ∈ DistRd d × C(ℝ × ℝ^d, ℝ)`).
* `h₁(0)`: `sphereAvg_lgfReal_ae_eq_neg_hbar_theta`: a.s. `h₁(0) = −⟨h̄, θ⟩`, so `h₁(0)` is a functional of `h̄`; under
  rooting it becomes `−⟨h̄ + γK̄(x,·), θ⟩ = h₁(0) − γ u_θ(x)` (`neg_add_insF_theta`, `u_θ = kernelPotC d θ`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ConformalDimension.Rooting

open HigherDimLQGMetric LBMHigherDim ConformalDimension.Chaos ConformalDimension.Field
open HigherDimLFPP (Rd WN IsWhiteNoise)

variable {d : ℕ}

/-! ### Continuous functions from functions -/

open Classical in
/-- `f` as a continuous map (`0` if `f` is not continuous). -/
def contOf {T : Type*} [TopologicalSpace T] (f : T → ℝ) : C(T, ℝ) :=
  if hf : Continuous f then ⟨f, hf⟩ else 0

theorem contOf_apply {T : Type*} [TopologicalSpace T] {f : T → ℝ} (hf : Continuous f) (t : T) : contOf f t = f t := by
  simp [contOf, hf]

/-! ### White-noise joint fields -/

/-- The white-noise vector of the pairing `⟨h̄, φ⟩`: `gramVec(φ − (∫φ)θ) − (∫φ) sphVecLim`. -/
def kbar (d : ℕ) [NeZero d] (φ : TestRd d) : WN d := gramVec (subTheta φ) - (∫ x, φ x) • sphVecLim d

section WN

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **White-noise joint fields**: a family of white-noise functionals `Z_i =ᵐ W(v_i)` whose covariances with `h̄` have
continuous densities forms a joint field with `h̄`. -/
theorem isJointField_hbar_wn [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {ι : Type*} (v : ι → WN d)
    (Z : ι → Ω → ℝ) (hZm : ∀ i, Measurable (Z i)) (hZ : ∀ i, Z i =ᵐ[P] W (v i)) (cZ : ι → C(Rd d, ℝ))
    (hcZ : ∀ i (φ : TestRd d), inner ℝ (kbar d φ) (v i) = ∫ x, φ x * cZ i x) :
    IsJointField P (hbar P W) Z cZ where
  normalized := isNormalizedLGF_hbar hd hW
  gaussian := by
    refine (hW.isGaussianProcess_comp (Sum.elim (kbar d) v)).congr fun i => ?_
    rcases i with φ | i
    · exact (hbar_ae hd hW φ).symm
    · exact (hZ i).symm
  measurable := hZm
  centered := fun i => by
    rw [integral_congr_ae (hZ i)]
    exact hW.integral_eq_zero (v i)
  cov := fun i φ => by
    rw [HigherDimLFPP.covariance_congr_ae (hbar_ae hd hW φ) (hZ i), hW.cov_eq]
    exact hcZ i φ

/-- The covariance density of the band field as an inner product: `⟪kbar φ, bandT t y⟫ = ∫ φ c_{t,y}`. -/
theorem inner_kbar_bandT [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (φ : TestRd d) (t : ℝ) (y : Rd d) :
    inner ℝ (kbar d φ) (bandT t y) = ∫ x, φ x * cTY t y x := by
  rw [← hW.cov_eq, kbar, ← HigherDimLFPP.covariance_congr_ae (hbar_ae hd hW φ) (EventuallyEq.refl _ _)]
  exact covariance_hbar_bandT hd hW φ t y

end WN

/-- `x ↦ c_{t,y}(x)` as a continuous function. -/
def cTYC (t : ℝ) (y : Rd d) : C(Rd d, ℝ) :=
  ⟨fun x => cTY t y x, continuous_cTY.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩

/-- `(t, y) ↦ c_{t,y}(x)` as a continuous function on `ℝ × ℝ^d` (the shift of the band field under rooting at `x`). -/
def cTYx (x : Rd d) : C(ℝ × Rd d, ℝ) :=
  ⟨fun p => cTY p.1 p.2 x, continuous_cTY.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))⟩

theorem cTYC_apply (t : ℝ) (y x : Rd d) : cTYC t y x = cTY t y x := rfl

theorem cTYx_apply (x : Rd d) (p : ℝ × Rd d) : cTYx x p = cTY p.1 p.2 x := rfl

/-- The band field as a continuous field on `ℝ × ℝ^d`. -/
def bandC {Ω : Type*} (H : ℝ → Rd d → Ω → ℝ) (ω : Ω) : C(ℝ × Rd d, ℝ) := contOf fun p => H p.1 p.2 ω

section Band

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {H : ℝ → Rd d → Ω → ℝ}

theorem bandC_apply (hH : IsBandField P W H) (ω : Ω) (p : ℝ × Rd d) : bandC H ω p = H p.1 p.2 ω :=
  contOf_apply (hH.continuous ω) p

/-- **The band field is a joint field with `h̄`** (densities `c_{t,y}`). -/
theorem isJointField_band [NeZero d] (hH : IsBandField P W H) (hd : 2 ≤ d) (hW : IsWhiteNoise P W) :
    IsJointField P (hbar P W) (fun p : ℝ × Rd d => H p.1 p.2) (fun p => cTYC p.1 p.2) :=
  isJointField_hbar_wn hd hW (fun p : ℝ × Rd d => bandT p.1 p.2) _ (fun p => hH.measurable p.1 p.2)
    (fun p => hH.ae_eq p.1 p.2) _ fun p φ => inner_kbar_bandT hd hW φ p.1 p.2

/-- **The band field and an additional white-noise family are a joint field with `h̄`.** -/
theorem isJointField_band_add [NeZero d] (hH : IsBandField P W H) (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    {ι : Type*} (v : ι → WN d) (Z : ι → Ω → ℝ) (hZm : ∀ i, Measurable (Z i)) (hZ : ∀ i, Z i =ᵐ[P] W (v i))
    (cZ : ι → C(Rd d, ℝ)) (hcZ : ∀ i (φ : TestRd d), inner ℝ (kbar d φ) (v i) = ∫ x, φ x * cZ i x) :
    IsJointField P (hbar P W) (Sum.elim (fun p : ℝ × Rd d => H p.1 p.2) Z)
      (Sum.elim (fun p : ℝ × Rd d => cTYC p.1 p.2) cZ) :=
  isJointField_hbar_wn hd hW (Sum.elim (fun p : ℝ × Rd d => bandT p.1 p.2) v) _
    (fun i => by rcases i with p | i; exacts [hH.measurable p.1 p.2, hZm i])
    (fun i => by rcases i with p | i; exacts [hH.ae_eq p.1 p.2, hZ i]) _
    (fun i φ => by rcases i with p | i; exacts [inner_kbar_bandT hd hW φ p.1 p.2, hcZ i φ])

/-- **The rooting identity for the band field** (blueprint C §C.7.3.1, instance; the form used by Proposition 7.2):
for every Borel `G ≥ 0` on `(DistRd d × C(ℝ × ℝ^d, ℝ)) × ℝ^d`,
`E ∫ G((h̄, H), x) µ(dx) = ∫ w_γ(x) E G((h̄ + γK̄(x,·), H + γ c_·(x)), x) dx`. -/
theorem lintegral_canonGMC_rooted_band [NeZero d] (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d)
    [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) (hH : IsBandField P W H)
    {G : (DistRd d × C(ℝ × Rd d, ℝ)) × Rd d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, ∫⁻ x, G ((hbar P W ω, bandC H ω), x) ∂(canonGMC γ (hbar P W ω)) ∂P =
      ∫⁻ x, ENNReal.ofReal (gmcWeight d γ x) *
        ∫⁻ ω, G ((hbar P W ω + GMCTilings.Normalizer.insF γ x, bandC H ω + γ • cTYx x), x) ∂P :=
  (isJointField_band hH hd hW).lintegral_canonGMC_rooted_cont_of_subcritical hd hγ hγ2 (bandC H)
    (fun ω p => bandC_apply hH ω p) cTYx (fun _ _ => rfl) hG

/-- The rooted band field at the root: `(H + γc(x))(t, x) = H_t(x) + γ(t − b_x(t))` for `t ≥ 0`. -/
theorem rootedBand_self (hH : IsBandField P W H) (γ : ℝ) (ω : Ω) (x : Rd d) {t : ℝ} (ht : 0 ≤ t) :
    (bandC H ω + γ • cTYx x) (t, x) = H t x ω + γ * (t - bX t x) := by
  rw [ContinuousMap.add_apply, ContinuousMap.smul_apply, bandC_apply hH, cTYx_apply, smul_eq_mul, cTY_self ht]

/-- The restriction maps `C(T₁ ⊕ T₂, ℝ) → C(T₁, ℝ) × C(T₂, ℝ)`. -/
def splitC {T₁ T₂ : Type*} [TopologicalSpace T₁] [TopologicalSpace T₂] (f : C(T₁ ⊕ T₂, ℝ)) : C(T₁, ℝ) × C(T₂, ℝ) :=
  (f.comp ⟨Sum.inl, continuous_inl⟩, f.comp ⟨Sum.inr, continuous_inr⟩)

theorem measurable_splitC {T₁ T₂ : Type*} [TopologicalSpace T₁] [TopologicalSpace T₂] [SecondCountableTopology T₁]
    [LocallyCompactSpace T₁] [SecondCountableTopology T₂] [LocallyCompactSpace T₂] :
    Measurable (splitC : C(T₁ ⊕ T₂, ℝ) → C(T₁, ℝ) × C(T₂, ℝ)) := by
  refine Measurable.prodMk ?_ ?_
  · exact ContinuousMap.measurable_iff_eval.2 fun t => ContinuousMap.measurable_eval (Sum.inl t)
  · exact ContinuousMap.measurable_iff_eval.2 fun t => ContinuousMap.measurable_eval (Sum.inr t)

/-- **The rooting identity for the band field and an additional continuous white-noise field** `Z` on a
second-countable locally compact `T₂` (e.g. `T₂ = ℝ^d` for the constants `c'_y` of C.7.3.2): for every Borel `G ≥ 0`
on `(DistRd d × (C(ℝ × ℝ^d, ℝ) × C(T₂, ℝ))) × ℝ^d`,
`E ∫ G((h̄, (H, Z)), x) µ(dx) = ∫ w_γ(x) E G((h̄ + γK̄(x,·), (H + γc(x), Z + γc^Z(x))), x) dx`. -/
theorem lintegral_canonGMC_rooted_band_add [NeZero d] (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d)
    [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) (hH : IsBandField P W H) {T₂ : Type*} [TopologicalSpace T₂]
    [SecondCountableTopology T₂] [LocallyCompactSpace T₂] (v : T₂ → WN d) (Z : T₂ → Ω → ℝ)
    (hZm : ∀ i, Measurable (Z i)) (hZ : ∀ i, Z i =ᵐ[P] W (v i)) (hZc : ∀ ω, Continuous fun i => Z i ω)
    (cZ : T₂ → C(Rd d, ℝ)) (hcZc : ∀ x, Continuous fun i => cZ i x)
    (hcZ : ∀ i (φ : TestRd d), inner ℝ (kbar d φ) (v i) = ∫ x, φ x * cZ i x)
    {G : (DistRd d × (C(ℝ × Rd d, ℝ) × C(T₂, ℝ))) × Rd d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, ∫⁻ x, G ((hbar P W ω, (bandC H ω, contOf fun i => Z i ω)), x) ∂(canonGMC γ (hbar P W ω)) ∂P =
      ∫⁻ x, ENNReal.ofReal (gmcWeight d γ x) *
        ∫⁻ ω, G ((hbar P W ω + GMCTilings.Normalizer.insF γ x,
          (bandC H ω + γ • cTYx x, (contOf fun i => Z i ω) + γ • contOf fun i => cZ i x)), x) ∂P := by
  have hJ := isJointField_band_add hH hd hW v Z hZm hZ cZ hcZ
  set Yc : Ω → C((ℝ × Rd d) ⊕ T₂, ℝ) := fun ω => ⟨Sum.elim (fun p => H p.1 p.2 ω) fun i => Z i ω,
    (hH.continuous ω).sumElim (hZc ω)⟩ with hYc
  set cc : Rd d → C((ℝ × Rd d) ⊕ T₂, ℝ) := fun x => ⟨Sum.elim (fun p => cTY p.1 p.2 x) fun i => cZ i x,
    (cTYx x).continuous.sumElim (hcZc x)⟩ with hcc
  have hG' : Measurable fun p : (DistRd d × C((ℝ × Rd d) ⊕ T₂, ℝ)) × Rd d => G ((p.1.1, splitC p.1.2), p.2) :=
    hG.comp (((measurable_fst.comp measurable_fst).prodMk (measurable_splitC.comp (measurable_snd.comp
      measurable_fst))).prodMk measurable_snd)
  have key := hJ.lintegral_canonGMC_rooted_cont_of_subcritical hd hγ hγ2 Yc
    (fun ω i => by rcases i with p | i <;> rfl) cc (fun x i => by rcases i with p | i <;> rfl) hG'
  have e1 : ∀ ω, splitC (Yc ω) = (bandC H ω, contOf fun i => Z i ω) := fun ω => by
    refine Prod.ext ?_ ?_
    · ext p
      exact (bandC_apply hH ω p).symm
    · ext i
      exact (contOf_apply (hZc ω) i).symm
  have e2 : ∀ ω x, splitC (Yc ω + γ • cc x) =
      (bandC H ω + γ • cTYx x, (contOf fun i => Z i ω) + γ • contOf fun i => cZ i x) := fun ω x => by
    refine Prod.ext ?_ ?_
    · ext p
      simp only [splitC, ContinuousMap.comp_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        ContinuousMap.coe_mk, Sum.elim_inl, bandC_apply hH, cTYx_apply, hYc, hcc]
      rfl
    · ext i
      simp only [splitC, ContinuousMap.comp_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        ContinuousMap.coe_mk, Sum.elim_inr, contOf_apply (hZc ω), contOf_apply (hcZc x), hYc, hcc]
      rfl
  simp only [e1, e2] at key
  exact key

end Band

/-! ### The transfer lemma for continuous fields and for the band field -/

section TransferCont

variable {T : Type*} [TopologicalSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d} {Y : T → Ω → ℝ} {c : T → C(Rd d, ℝ)} {α : ℝ}

/-- **The transfer lemma for continuous fields**: a Borel null set of `(h̄, Y) ∈ DistRd d × C(T, ℝ)` is null for the
rooted pair `(h̄ + αK̄(x,·), Y + αc(x))`, for Lebesgue-a.e. root `x`. -/
theorem IsJointField.ae_rooted_null_cont (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α)
    (hfm : CanonFirstMoment d α) [IsProbabilityMeasure P] (hJ : IsJointField P h Y c) (Yc : Ω → C(T, ℝ))
    (hYc : ∀ ω t, Yc ω t = Y t ω) (cc : Rd d → C(T, ℝ)) (hcc : ∀ x t, cc x t = c t x)
    {N : Set (DistRd d × C(T, ℝ))} (hN : MeasurableSet N) (h0 : P {ω | (h ω, Yc ω) ∈ N} = 0) :
    ∀ᵐ x ∂(volume : Measure (Rd d)),
      P {ω | (h ω + GMCTilings.Normalizer.insF α x, Yc ω + α • cc x) ∈ N} = 0 := by
  have hmh := hJ.measurable_h
  have hG : Measurable fun p : (DistRd d × C(T, ℝ)) × Rd d => N.indicator (1 : DistRd d × C(T, ℝ) → ℝ≥0∞) p.1 :=
    (measurable_one.indicator hN).comp measurable_fst
  have key := hJ.lintegral_canonGMC_rooted_cont hd hin hfm Yc hYc cc hcc hG
  have hz : ∀ᵐ ω ∂P, N.indicator (1 : DistRd d × C(T, ℝ) → ℝ≥0∞) (h ω, Yc ω) = 0 := by
    have : ∀ᵐ ω ∂P, ω ∉ {ω | (h ω, Yc ω) ∈ N} := measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [this] with ω hω
    exact indicator_of_notMem hω _
  have hL : ∫⁻ ω, ∫⁻ z, N.indicator (1 : DistRd d × C(T, ℝ) → ℝ≥0∞) (h ω, Yc ω) ∂(canonGMC α (h ω)) ∂P = 0 := by
    refine (lintegral_congr_ae (g := fun _ => (0 : ℝ≥0∞)) ?_).trans lintegral_zero
    filter_upwards [hz] with ω hω
    rw [hω, lintegral_zero]
  rw [hL] at key
  -- joint measurability of the rooted pair
  have hY2 : Measurable fun q : Rd d × Ω => Yc q.2 + α • cc q.1 := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, hYc, hcc, smul_eq_mul]
    exact ((hJ.measurable t).comp measurable_snd).add (((c t).continuous.measurable.comp measurable_fst).const_mul α)
  have hsh : Measurable fun q : Rd d × Ω => (h q.2 + GMCTilings.Normalizer.insF α q.1, Yc q.2 + α • cc q.1) :=
    (GMCTilings.Normalizer.measurable_add_insF hd α (hmh.comp measurable_snd) measurable_fst).prodMk hY2
  have hm : Measurable fun x : Rd d => ∫⁻ ω, N.indicator (1 : DistRd d × C(T, ℝ) → ℝ≥0∞)
      (h ω + GMCTilings.Normalizer.insF α x, Yc ω + α • cc x) ∂P :=
    ((measurable_one.indicator hN).comp hsh).lintegral_prod_right'
  filter_upwards [ae_eq_zero_of_lintegral_gmcWeight_mul_eq_zero α hm key.symm] with x hx
  have hmeas : MeasurableSet {ω | (h ω + GMCTilings.Normalizer.insF α x, Yc ω + α • cc x) ∈ N} :=
    (hsh.comp (measurable_const.prodMk measurable_id)) hN
  rw [← hx, ← lintegral_indicator_one hmeas]
  rfl

end TransferCont

/-- **The transfer lemma for the band field**: a Borel null set of `(h̄, H) ∈ DistRd d × C(ℝ × ℝ^d, ℝ)` is null for the
rooted pair `(h̄ + γK̄(x,·), H + γc(x))`, for Lebesgue-a.e. root `x` (`0 < γ`, `γ² < 2d`). -/
theorem ae_rooted_null_band [NeZero d] (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {H : ℝ → Rd d → Ω → ℝ}
    [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) (hH : IsBandField P W H)
    {N : Set (DistRd d × C(ℝ × Rd d, ℝ))} (hN : MeasurableSet N) (h0 : P {ω | (hbar P W ω, bandC H ω) ∈ N} = 0) :
    ∀ᵐ x ∂(volume : Measure (Rd d)),
      P {ω | (hbar P W ω + GMCTilings.Normalizer.insF γ x, bandC H ω + γ • cTYx x) ∈ N} = 0 :=
  (isJointField_band hH hd hW).ae_rooted_null_cont hd (canonIsGMCOfInput_of_sq_lt_two_mul hd hγ hγ2)
    (canonFirstMoment_of_sq_lt_two_mul hd hγ2) (bandC H) (fun ω p => bandC_apply hH ω p) cTYx (fun _ _ => rfl) hN h0

/-! ### `h₁(0)` is a functional of `h̄` -/

section SphereAvg

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem gramVec_zero : gramVec (0 : Rd d → ℝ) = 0 := by
  rw [gramVec, neg_zero, HigherDimLFPP.bandVecM_self]

theorem subTheta_theta : subTheta (theta d) = 0 := by
  funext u
  simp [subTheta, integral_theta]

/-- The white-noise LGF is `θ`-normalized: a.s. `⟨h, θ⟩ = 0`. -/
theorem lgfReal_theta_ae [NeZero d] (hW : IsWhiteNoise P W) :
    (fun ω => lgfReal P W ω (theta d)) =ᵐ[P] 0 := by
  filter_upwards [lgfReal_ae hW (theta d), wn_ae_zero hW] with ω h1 h2
  rw [h1, subTheta_theta, gramVec_zero]
  exact h2

/-- **`h₁(0) = −⟨h̄, θ⟩` almost surely.** -/
theorem sphereAvg_lgfReal_ae_eq_neg_hbar_theta [NeZero d] (hW : IsWhiteNoise P W) :
    (fun ω => sphereAvg (lgfReal P W ω) 1 0) =ᵐ[P] fun ω => -(hbar P W ω (theta d)) := by
  filter_upwards [lgfReal_theta_ae hW] with ω h
  rw [hbar_apply, integral_theta, mul_one, show lgfReal P W ω (theta d) = 0 from h]
  ring

/-- Under rooting, `−⟨h̄, θ⟩` becomes `−⟨h̄ + γK̄(x,·), θ⟩ = −⟨h̄, θ⟩ − γ u_θ(x)`. -/
theorem neg_add_insF_theta (hd : 2 ≤ d) (g : DistRd d) (γ : ℝ) (x : Rd d) :
    -((g + GMCTilings.Normalizer.insF γ x) (theta d)) = -(g (theta d)) - γ * kernelPotC d (theta d) x := by
  show -(g (theta d) + GMCTilings.Normalizer.insF γ x (theta d)) = _
  rw [insF_apply_eq_kernelPotC hd]
  ring

end SphereAvg

end ConformalDimension.Rooting
