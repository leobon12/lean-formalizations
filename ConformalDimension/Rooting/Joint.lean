import LBMHigherDim.GMC.Path.Rooted

/-!
# The joint field and its Cameron–Martin shifts (blueprint C §C.7.3.1, steps 1–3; packet PC4a item 1)

A normalized LGF `h̄` and a family `Y = (Y_s)_{s ∈ S}` of real random variables (any index type `S`) form a **joint field**
(`IsJointField`) when the pairings of `h̄` and `Y` together form a centred Gaussian process indexed by `TestRd d ⊕ S`
(`jProc`) and every covariance `Cov(⟨h̄, φ⟩, Y_s)` has a continuous density `c_s`: `Cov(⟨h̄, φ⟩, Y_s) = ∫ φ c_s`.

For a linear combination `L = Σ_{i ∈ J} a_i X_i` of the joint coordinates (`X = jProc h̄ Y`), the covariance of `⟨h̄, φ⟩`
with `L` is `∫ φ u` for the continuous function `u = uJ c J a = Σ_{i ∈ J} a_i ρ_i` (`ρ_{inl m} = kernelPot m`,
`ρ_{inr s} = c_s`; `jDens`). This file proves:

* `IsJointField.lintegral_mul_tilt_dist` (step 2, Cameron–Martin): `E[G(h̄) e^{L − Var L/2}] = E[G(h̄ + u)]` for every
  Borel `G ≥ 0` on distributions (QuantumZipper's Gaussian-process tilt `PalmNorm.lintegral_mul_tiltDensity` with index
  set `TestRd d ⊕ S`, and LBM's Doob–Dynkin factorization through the pairings);
* `IsJointField.map_addFun_ac`: hence `law(h̄ + u) ≪ law(h̄)`;
* `ae_canonGMC_addFun_of_ac` (step 2, LBM's `ae_canonGMC_addFun_kernelPotC` with the Cameron–Martin direction replaced
  by any continuous `u` with `law(h̄ + u) ≪ law(h̄)`): `canonGMC α (h̄ + u) = e^{αu} canonGMC α h̄` a.s.;
* `IsJointField.lintegral_exp_mul_canonGMC` and `IsJointField.lintegral_exp_rootShift` (step 3): both
  `E[e^L µ(D)]` and `∫_D w_α(x) E[e^{L(ζ + ι(x))}] dx` equal `e^{Var L/2} ∫_D e^{α u} w_α`, where `ζ = (h̄, Y)` and
  `ι(x) = (αK̄(x,·), αc(x))` is the rooting shift (`rootShift`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ConformalDimension.Rooting

open HigherDimLQGMetric LBMHigherDim
open HigherDimLFPP (Rd)
open QuantumZipper.CameronMartin (comb covShift covNorm tiltDensity covK)

variable {d : ℕ}

/-! ### The joint space and the joint process -/

/-- The coordinates of a point `(g, y)` of the joint space: the pairings of `g`, and `y`. -/
def jCoord {S : Type*} (ξ : DistRd d × (S → ℝ)) : TestRd d ⊕ S → ℝ :=
  Sum.elim (fun φ => ξ.1 φ) ξ.2

/-- The joint point `ζ(ω) = (h(ω), Y(ω))`. -/
def jPt {Ω S : Type*} (h : Ω → DistRd d) (Y : S → Ω → ℝ) (ω : Ω) : DistRd d × (S → ℝ) :=
  (h ω, fun s => Y s ω)

/-- The joint process: the pairings of `h` and the family `Y`, indexed by `TestRd d ⊕ S`. -/
def jProc {Ω S : Type*} (h : Ω → DistRd d) (Y : S → Ω → ℝ) : TestRd d ⊕ S → Ω → ℝ :=
  Sum.elim (fun φ ω => h ω φ) Y

/-- The covariance densities of the joint coordinates: `kernelPot m` for the pairing with `m`, `c s` for `Y s`. -/
def jDens {S : Type*} (c : S → C(Rd d, ℝ)) : TestRd d ⊕ S → C(Rd d, ℝ) :=
  Sum.elim (kernelPotC d) c

/-- **The rooting shift at `x`**: `(g, y) ↦ (g + αK̄(x,·), y + αc(x))`. -/
def rootShift {S : Type*} (α : ℝ) (c : S → C(Rd d, ℝ)) (x : Rd d) (ξ : DistRd d × (S → ℝ)) :
    DistRd d × (S → ℝ) :=
  (ξ.1 + GMCTilings.Normalizer.insF α x, fun s => ξ.2 s + α * c s x)

theorem jProc_apply {Ω S : Type*} (h : Ω → DistRd d) (Y : S → Ω → ℝ) (i : TestRd d ⊕ S) (ω : Ω) :
    jProc h Y i ω = jCoord (jPt h Y ω) i := by
  cases i <;> rfl

theorem jCoord_rootShift (hd : 2 ≤ d) {S : Type*} (α : ℝ) (c : S → C(Rd d, ℝ)) (x : Rd d)
    (ξ : DistRd d × (S → ℝ)) (i : TestRd d ⊕ S) :
    jCoord (rootShift α c x ξ) i = jCoord ξ i + α * jDens c i x := by
  cases i with
  | inl φ =>
    show ξ.1 φ + GMCTilings.Normalizer.insF α x φ = ξ.1 φ + α * kernelPotC d φ x
    rw [insF_apply_eq_kernelPotC hd]
  | inr s => rfl

theorem measurable_jCoord {S : Type*} : Measurable (jCoord : DistRd d × (S → ℝ) → (TestRd d ⊕ S → ℝ)) := by
  refine measurable_pi_iff.2 fun i => ?_
  cases i with
  | inl φ => exact (measurable_distOn_apply φ).comp measurable_fst
  | inr s => exact (measurable_pi_apply s).comp measurable_snd

/-- The rooting shift is jointly measurable in `(x, ξ)`. -/
theorem measurable_rootShift (hd : 2 ≤ d) {S : Type*} (α : ℝ) (c : S → C(Rd d, ℝ)) :
    Measurable fun q : Rd d × (DistRd d × (S → ℝ)) => rootShift α c q.1 q.2 := by
  refine Measurable.prodMk ?_ ?_
  · exact GMCTilings.Normalizer.measurable_add_insF hd α (measurable_fst.comp measurable_snd) measurable_fst
  · refine measurable_pi_iff.2 fun s => ?_
    exact ((measurable_pi_apply s).comp (measurable_snd.comp measurable_snd)).add
      (((c s).continuous.measurable.comp measurable_fst).const_mul α)

/-- **The joint field**: `h` is a normalized LGF, the pairings of `h` and the family `Y` form a centred Gaussian process,
and `Cov(⟨h, φ⟩, Y_s) = ∫ φ c_s` with `c_s` continuous. -/
structure IsJointField {Ω S : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → DistRd d) (Y : S → Ω → ℝ)
    (c : S → C(Rd d, ℝ)) : Prop where
  normalized : IsNormalizedLGF h P
  gaussian : IsGaussianProcess (jProc h Y) P
  measurable : ∀ s, Measurable (Y s)
  centered : ∀ s, ∫ ω, Y s ω ∂P = 0
  cov : ∀ s (φ : TestRd d), cov[fun ω => h ω φ, Y s; P] = ∫ x, φ x * c s x

section Joint

variable {Ω S : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d} {Y : S → Ω → ℝ}
  {c : S → C(Rd d, ℝ)}

theorem IsJointField.measurable_h (hJ : IsJointField P h Y c) : Measurable h :=
  hJ.normalized.1.measurable

theorem IsJointField.measurable_jPt (hJ : IsJointField P h Y c) : Measurable (jPt h Y) :=
  hJ.measurable_h.prodMk (measurable_pi_iff.2 hJ.measurable)

theorem IsJointField.measurable_jProc (hJ : IsJointField P h Y c) (i : TestRd d ⊕ S) : Measurable (jProc h Y i) := by
  cases i with
  | inl φ => exact (measurable_distOn_apply φ).comp hJ.measurable_h
  | inr s => exact hJ.measurable s

theorem IsJointField.integral_jProc (hd : 2 ≤ d) (hJ : IsJointField P h Y c) (i : TestRd d ⊕ S) :
    ∫ ω, jProc h Y i ω ∂P = 0 := by
  cases i with
  | inl φ => exact (GMCTilings.IsNormalizedLGF.isCovField hd hJ.normalized).centered φ
  | inr s => exact hJ.centered s

/-- The pairing of a test function with `kernelPot m` is the covariance form. -/
theorem integral_mul_kernelPotC (hd : 2 ≤ d) (φ m : TestRd d) :
    ∫ x, φ x * kernelPotC d m x = GMCTilings.covBil φ m := by
  have h1 := addFun_kernelPotC_apply hd (0 : DistRd d) m φ
  rw [addFun_apply] at h1
  simpa using h1

/-- `Cov(⟨h, φ⟩, X_i) = ∫ φ ρ_i` for every joint coordinate `i`. -/
theorem IsJointField.covK_inl (hd : 2 ≤ d) (hJ : IsJointField P h Y c) (φ : TestRd d) (i : TestRd d ⊕ S) :
    covK (jProc h Y) P (Sum.inl φ) i = ∫ x, φ x * jDens c i x := by
  cases i with
  | inl m =>
    show cov[fun ω => h ω φ, fun ω => h ω m; P] = ∫ x, φ x * kernelPotC d m x
    rw [(GMCTilings.IsNormalizedLGF.isCovField hd hJ.normalized).cov φ m, integral_mul_kernelPotC hd]
  | inr s => exact hJ.cov s φ

end Joint

/-! ### Directions: finite linear combinations of the joint coordinates -/

section Dir

variable {I : Type*}

/-- The finitely supported coefficient vector `a` restricted to `J`. -/
def dir (J : Finset I) (a : I → ℝ) : I →₀ ℝ := Finsupp.indicator J fun i _ => a i

theorem dir_apply_of_mem {J : Finset I} (a : I → ℝ) {i : I} (hi : i ∈ J) : dir J a i = a i := by
  rw [dir, Finsupp.indicator_of_mem hi]

theorem support_dir_subset (J : Finset I) (a : I → ℝ) : (dir J a).support ⊆ J :=
  Finsupp.support_indicator_subset _ _

theorem sum_dir_mul {J : Finset I} (a : I → ℝ) (f : I → ℝ) :
    ∑ i ∈ J, dir J a i * f i = ∑ i ∈ J, a i * f i :=
  Finset.sum_congr rfl fun i hi => by rw [dir_apply_of_mem a hi]

theorem covShift_eq_sum_subset {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : I → Ω → ℝ}
    {J : Finset I} (σ : I →₀ ℝ) (hσ : σ.support ⊆ J) (j : I) :
    covShift X P σ j = ∑ i ∈ J, σ i * covK X P j i := by
  unfold covShift
  refine Finset.sum_subset hσ fun i _ hi => ?_
  rw [Finsupp.notMem_support_iff.mp hi, zero_mul]

theorem comb_dir {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : I → Ω → ℝ}
    (hX : IsGaussianProcess X P) (J : Finset I) (a : I → ℝ) (ω : Ω) :
    comb X (dir J a) ω = ∑ i ∈ J, a i * X i ω := by
  rw [QuantumZipper.CameronMartin.comb_eq_sum_subset hX _ (support_dir_subset J a), sum_dir_mul]

theorem covShift_dir {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : I → Ω → ℝ}
    (J : Finset I) (a : I → ℝ) (j : I) :
    covShift X P (dir J a) j = ∑ i ∈ J, a i * covK X P j i := by
  rw [covShift_eq_sum_subset _ (support_dir_subset J a), sum_dir_mul]

end Dir

/-! ### The shift function `u = Σ a_i ρ_i` -/

/-- `u = Σ_{i ∈ J} a_i ρ_i`, the covariance density of `⟨h, ·⟩` with `L = Σ_{i ∈ J} a_i X_i`. -/
def uJ {S : Type*} (c : S → C(Rd d, ℝ)) (J : Finset (TestRd d ⊕ S)) (a : TestRd d ⊕ S → ℝ) : C(Rd d, ℝ) :=
  ∑ i ∈ J, a i • jDens c i

theorem uJ_apply {S : Type*} (c : S → C(Rd d, ℝ)) (J : Finset (TestRd d ⊕ S)) (a : TestRd d ⊕ S → ℝ) (x : Rd d) :
    uJ c J a x = ∑ i ∈ J, a i * jDens c i x := by
  simp [uJ, ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul]

section Shift

variable {Ω S : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d} {Y : S → Ω → ℝ}
  {c : S → C(Rd d, ℝ)}

/-- `covShift` at a pairing coordinate is the pairing with `u`. -/
theorem IsJointField.covShift_inl (hd : 2 ≤ d) (hJ : IsJointField P h Y c) (J : Finset (TestRd d ⊕ S))
    (a : TestRd d ⊕ S → ℝ) (φ : TestRd d) :
    covShift (jProc h Y) P (dir J a) (Sum.inl φ) = ∫ x, φ x * uJ c J a x := by
  rw [covShift_dir]
  simp_rw [hJ.covK_inl hd φ, uJ_apply, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ =>
    integrable_testOn_mul φ (g := fun x => a i * jDens c i x) (continuous_const.mul (jDens c i).continuous)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  ring

/-- **Cameron–Martin for the joint field, on distributions**: `E[G(h) e^{L − Var L/2}] = E[G(h + u)]`. -/
theorem IsJointField.lintegral_mul_tilt_dist (hd : 2 ≤ d) (hJ : IsJointField P h Y c) (J : Finset (TestRd d ⊕ S))
    (a : TestRd d ⊕ S → ℝ) {G : DistRd d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (h ω) * ENNReal.ofReal (tiltDensity (jProc h Y) P (dir J a) ω) ∂P =
      ∫⁻ ω, G (addFun (h ω) (uJ c J a)) ∂P := by
  obtain ⟨Φ, hΦ, e⟩ := exists_eq_comp_pairings hG
  set Φ' : (TestRd d ⊕ S → ℝ) → ℝ≥0∞ := fun z => Φ fun φ => z (Sum.inl φ) with hΦ'
  have hΦ'm : Measurable Φ' := hΦ.comp (measurable_pi_iff.2 fun φ => measurable_pi_apply (Sum.inl φ))
  have key := QuantumZipper.PalmNorm.lintegral_mul_tiltDensity hJ.gaussian hJ.measurable_jProc
    (hJ.integral_jProc hd) (dir J a) Φ' hΦ'm
  simp only [hΦ'] at key
  have e1 : ∀ ω, (Φ fun φ => jProc h Y (Sum.inl φ) ω) = G (h ω) := fun ω => by rw [e]; rfl
  have e2 : ∀ ω, (Φ fun φ => jProc h Y (Sum.inl φ) ω + covShift (jProc h Y) P (dir J a) (Sum.inl φ)) =
      G (addFun (h ω) (uJ c J a)) := fun ω => by
    rw [e]
    congr 1
    funext φ
    rw [addFun_apply, hJ.covShift_inl hd J a φ]
    rfl
  simp only [e1, e2] at key
  exact key

/-- **The shifted field is absolutely continuous**: `law(h + u) ≪ law(h)`, on the canonical space. -/
theorem IsJointField.map_addFun_ac (hd : 2 ≤ d) [IsProbabilityMeasure P] (hJ : IsJointField P h Y c)
    (J : Finset (TestRd d ⊕ S)) (a : TestRd d ⊕ S → ℝ) :
    (normLGFLaw d).map (fun g => addFun g (uJ c J a)) ≪ normLGFLaw d := by
  have hmh := hJ.measurable_h
  have hsh : Measurable fun g : DistRd d => addFun g (uJ c J a) := measurable_addFun_const _
  rw [← hJ.normalized.map_eq_normLGFLaw hd, Measure.map_map hsh hmh]
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.map_apply (hsh.comp hmh) hA]
  rw [Measure.map_apply hmh hA] at h0
  have e := hJ.lintegral_mul_tilt_dist hd J a (G := A.indicator 1) (measurable_one.indicator hA)
  have hz : (fun ω => A.indicator (1 : DistRd d → ℝ≥0∞) (h ω)) =ᵐ[P] 0 := by
    have : ∀ᵐ ω ∂P, ω ∉ h ⁻¹' A := measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [this] with ω hω
    exact indicator_of_notMem (show h ω ∉ A from hω) _
  have hl : ∫⁻ ω, A.indicator (1 : DistRd d → ℝ≥0∞) (h ω) *
      ENNReal.ofReal (tiltDensity (jProc h Y) P (dir J a) ω) ∂P = 0 := by
    refine (lintegral_congr_ae (g := fun _ => (0 : ℝ≥0∞)) ?_).trans lintegral_zero
    filter_upwards [hz] with ω hω
    rw [show A.indicator (1 : DistRd d → ℝ≥0∞) (h ω) = 0 from hω, zero_mul]
  rw [hl] at e
  have e2 : ∫⁻ ω, A.indicator (1 : DistRd d → ℝ≥0∞) (addFun (h ω) (uJ c J a)) ∂P =
      P ((fun g => addFun g (uJ c J a)) ∘ h ⁻¹' A) := by
    rw [← lintegral_indicator_one ((hsh.comp hmh) hA)]
    rfl
  rw [← e2, ← e]

end Shift

/-! ### The canonical GMC of an absolutely continuous shift -/

/-- One test function: a.s. `∫ ψ dΨ_α(g + u) = ∫ ψ e^{αu} dΨ_α(g)` for a continuous `u` with `law(g + u) ≪ law(g)`. -/
theorem ae_integral_canonGMC_addFun_of_ac (hd : 2 ≤ d) {α : ℝ} (hin : CanonIsGMCOfInput.{0} d α)
    (u : C(Rd d, ℝ)) (hac : (normLGFLaw d).map (fun g => addFun g u) ≪ normLGFLaw d)
    {ψ : Rd d → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ∀ᵐ g ∂(normLGFLaw d), ∫ x, ψ x ∂(canonGMC α (addFun g u)) = ∫ x, ψ x ∂(gmcAddFun α g u) := by
  have := (normLGFLaw_spec d hd).1
  have hN := (normLGFLaw_spec d hd).2.1
  -- the shifted approximations converge to `∫ ψ e^{αu} dΨ_α(g)`
  have hR := isGMCOf_gmcAddFun hd hin hN (f := fun _ => u) (u.continuous.measurable.comp measurable_snd) ψ hψ hψc
    (subset_univ _)
  obtain ⟨ns, hns, haeR⟩ := hR.exists_seq_tendsto_ae'
  -- the unshifted approximations converge to `∫ ψ dΨ_α(g)`, along a subsequence of `ns`
  have hL := (hin hN ψ hψ hψc (subset_univ _)).comp hns
  obtain ⟨ms, hms, haeL⟩ := hL.exists_seq_tendsto_ae
  -- transport the latter to the shifted field
  have haeL' := ae_of_ae_map (measurable_addFun_const u).aemeasurable (hac.ae_le haeL)
  filter_upwards [haeR, haeL'] with g hgR hgL
  refine tendsto_nhds_unique hgL ?_
  exact hgR.comp hms.tendsto_atTop

/-- **`Ψ_α(g + u) = e^{αu} Ψ_α(g)` almost surely**, for every continuous `u` with `law(g + u) ≪ law(g)` (LBM's
`ae_canonGMC_addFun_kernelPotC`, which is the case `u = kernelPot m`). -/
theorem ae_canonGMC_addFun_of_ac (hd : 2 ≤ d) {α : ℝ} (hin : CanonIsGMCOfInput.{0} d α) (u : C(Rd d, ℝ))
    (hac : (normLGFLaw d).map (fun g => addFun g u) ≪ normLGFLaw d) :
    ∀ᵐ g ∂(normLGFLaw d), canonGMC α (addFun g u) = gmcAddFun α g u := by
  have hall : ∀ᵐ g ∂(normLGFLaw d), ∀ n k, ∫ x, GMCTilings.vagueFam d n k x ∂(canonGMC α (addFun g u)) =
      ∫ x, GMCTilings.vagueFam d n k x ∂(gmcAddFun α g u) := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro k
    exact ae_integral_canonGMC_addFun_of_ac hd hin u hac (GMCTilings.continuous_vagueFam n k)
      (GMCTilings.hasCompactSupport_vagueFam n k)
  filter_upwards [hall] with g hg
  have := isLocallyFiniteMeasure_canonGMC hd α (addFun g u)
  have := isLocallyFiniteMeasure_canonGMC hd α g
  have : IsLocallyFiniteMeasure (gmcAddFun α g u) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (Real.continuous_exp.comp (continuous_const.mul u.continuous))
  exact ext_of_integral_vagueFam_eq hg

end ConformalDimension.Rooting
