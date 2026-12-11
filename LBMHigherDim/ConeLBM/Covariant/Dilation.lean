import LBMHigherDim.ConeLBM.Covariant.SphNull
import LBMHigherDim.ConeLBM.Palm.Height

/-!
# The dilation invariance of the sphere average of the cone at the origin (`ConeSphereDilationInput`)

**`coneSphereDilationInput`**: CLBM2's named input `ConeSphereDilationInput d` holds for every `d` (blueprint L6, Lemma L6.5 (a) at
`x = 0`, Lemma L6.4 (b) with `z = 0`, `U = I`). The good set is
`G = {f : f_sph ∈ sphNullSet d, f ∈ sphUCSet d, T f sublinear}` (`T` GMCTilings' Borel version of `conePath α`), measurable.
On `G` (deterministic, `coneDilation_of_mem`):
* the bump sphere averages at `0` converge uniformly on compacts of radii (`sphUCSet`), so the radial profile is continuous;
* `f = R[S] + f_sph` (`S = conePath α f`, GMCTilings' `eq_radialDist_add_sphericalPart`);
* `⟨f(c ·), sphMol 2^{-n} 0 r⟩ = ⟨f, sphMol (c 2^{-n}) 0 (cr)⟩` (HigherDimLQGMetric's `affineComp_apply_sphMol`): the radial
  part converges to `R[S](cr)` (`exists_abs_distOfFun_sphMol_sub_le`), the spherical part to `0` (`tendsto_apply_sphMol_of_mem`,
  through all real scales); and `R[S](cr) = f_{cr}(0)`.
The cone lies in `G` a.s.: its spherical part has the law of that of the LGF (`ae_sphericalPart_mem_sphNullSet`), its cone path
is sublinear (LBM-CONE's `recordLaw_lgfRadialLaw`), and then `sphUCSet` holds deterministically (`mem_sphUCSet`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The fields whose bump sphere averages at `0` are uniformly Cauchy on compacts of radii (through rational radii). -/
def sphUCSet (d : ℕ) : Set (DistRd d) :=
  {f | ∀ m k : ℕ, ∃ N : ℕ, ∀ n n' : ℕ, N ≤ n → N ≤ n' → ∀ R : ℚ, 1 / ((m : ℝ) + 1) ≤ (R : ℝ) →
    (R : ℝ) ≤ (m : ℝ) + 1 → |sphereAvgSeq f (R : ℝ) 0 n - sphereAvgSeq f (R : ℝ) 0 n'| ≤ 1 / ((k : ℝ) + 1)}

theorem measurableSet_sphUCSet : MeasurableSet (sphUCSet d) := by
  refine measurableSet_setOf.2 ?_
  refine Measurable.forall fun m => Measurable.forall fun k => Measurable.exists fun N =>
    Measurable.forall fun n => Measurable.forall fun n' => Measurable.imp measurable_const
      (Measurable.imp measurable_const (Measurable.forall fun R => Measurable.imp measurable_const
        (Measurable.imp measurable_const ?_)))
  simp_rw [sphereAvgSeq_eq_apply_sphMol]
  exact measurableSet_setOf.1 (measurableSet_le ((measurable_distOn_apply _).sub
    (measurable_distOn_apply _)).abs measurable_const)

/-- `R ∈ (1/(m+1), m+1)` for `m > max R R⁻¹`. -/
theorem mem_Ioo_of_max_lt {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : max R R⁻¹ < m) :
    R ∈ Ioo (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1) := by
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨?_, by linarith [le_max_left R R⁻¹]⟩
  rw [div_lt_iff₀ hm0]
  have h1 : R⁻¹ < (m : ℝ) + 1 := by linarith [le_max_right R R⁻¹]
  have := (inv_lt_iff_one_lt_mul₀ hR).1 h1
  linarith

/-- On `sphUCSet d`, `R ↦ f_R(0)` is continuous on `(0, ∞)`. -/
theorem continuousOn_sphereAvg_of_mem {f : DistRd d} (hf : f ∈ sphUCSet d) :
    ContinuousOn (fun R => sphereAvg f R 0) (Ioi 0) := by
  intro R₀ hR₀
  obtain ⟨m, hm⟩ := exists_nat_gt (max R₀ R₀⁻¹)
  set s := Ioo (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1) with hsdef
  have hs : IsOpen s := isOpen_Ioo
  have hR₀s : R₀ ∈ s := mem_Ioo_of_max_lt hR₀ hm
  have hcF : ∀ n, Continuous fun R : ℝ => sphereAvgSeq f R 0 n := fun n =>
    (continuous_sphereAvgSeq f n).comp (f := fun R : ℝ => ((R, (0 : Rd d)) : ℝ × Rd d))
      (continuous_id.prodMk (continuous_const (y := (0 : Rd d))))
  have hUC : UniformCauchySeqOn (fun n R => sphereAvgSeq f R 0 n) atTop s := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro η hη
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
    obtain ⟨N, hN⟩ := hf m k
    refine ⟨N, fun n hn n' hn' R hR => ?_⟩
    rw [Real.dist_eq]
    refine lt_of_le_of_lt ?_ hk
    have hcl : R ∈ closure (s ∩ range ((↑) : ℚ → ℝ)) :=
      Rat.denseRange_cast.open_subset_closure_inter hs hR
    have hcont : Continuous fun R : ℝ => |sphereAvgSeq f R 0 n - sphereAvgSeq f R 0 n'| :=
      ((hcF n).sub (hcF n')).abs
    refine ContinuousWithinAt.closure_le hcl hcont.continuousWithinAt continuousWithinAt_const ?_
    rintro x ⟨⟨hx1, hx2⟩, ⟨q, rfl⟩⟩
    exact hN n n' hn hn' q hx1.le hx2.le
  have hlim : ∀ R ∈ s, Tendsto (fun n => sphereAvgSeq f R 0 n) atTop (𝓝 (sphereAvg f R 0)) := fun R hR =>
    tendsto_sphereAvgSeq_sphereAvg (cauchySeq_tendsto_of_complete (hUC.cauchySeq hR))
  have hcon : ContinuousOn (fun R => sphereAvg f R 0) s :=
    (hUC.tendstoUniformlyOn_of_tendsto hlim).continuousOn (Frequently.of_forall fun n => (hcF n).continuousOn)
  exact (hcon.continuousAt (hs.mem_nhds hR₀s)).continuousWithinAt

/-- On `sphUCSet d` the radial profile is continuous. -/
theorem continuous_radialProfile_of_mem {f : DistRd d} (hf : f ∈ sphUCSet d) :
    Continuous (GMCTilings.radialProfile f) :=
  (continuousOn_sphereAvg_of_mem hf).comp_continuous (Real.continuous_exp.comp continuous_neg)
    fun t => Real.exp_pos _

/-- `c 2^{-n} → 0⁺`. -/
theorem tendsto_mul_two_pow_inv {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => c * ((2 : ℝ) ^ n)⁻¹) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
  · have h : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
      simp_rw [← inv_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h.const_mul c
  · show 0 < c * ((2 : ℝ) ^ n)⁻¹
    positivity

/-- Pointwise version of `exists_abs_distOfFun_sphMol_sub_le`. -/
theorem tendsto_distOfFun_sphMol (hd : 1 ≤ d) {v : ℝ → ℝ} (hc : ContinuousOn v (Ioi 0))
    (hL : LocallyIntegrable (fun x : Rd d => v ‖x‖) volume) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun ε => GMCTilings.distOfFun (fun x : Rd d => v ‖x‖) (sphMol ε 0 R)) (𝓝[>] 0) (𝓝 (v R)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ, hδ, h⟩ := exists_abs_distOfFun_sphMol_sub_le hd hc hL hR (half_pos hη) (b := R)
  refine ⟨δ, hδ, fun ε hε hεδ => ?_⟩
  have hε0 : 0 < ε := hε
  rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hεδ
  rw [Real.dist_eq]
  exact (h ε hε0 hεδ R ⟨le_rfl, le_rfl⟩).trans_lt (half_lt_self hη)

/-- On `sphNullSet d` the bump sphere averages at `0` vanish in the limit. -/
theorem tendsto_sphereAvgSeq_of_mem_sphNullSet {g : DistRd d} (hg : g ∈ sphNullSet d) {r : ℝ} (hr : 0 < r) :
    Tendsto (sphereAvgSeq g r 0) atTop (𝓝 0) := by
  have h := (tendsto_apply_sphMol_of_mem hg hr).comp (tendsto_mul_two_pow_inv one_pos)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, one_mul]
  rw [sphereAvgSeq_eq_apply_sphMol]

/-- **The dilation identity** (deterministic; blueprint L6, Lemma L6.4 (b) at `x = 0` with Lemma L6.5 (a)): if the radial
profile of `f` is continuous, its cone path is sublinear and its spherical part lies in `sphNullSet d`, then for every
`c, r > 0` the bump sphere averages of `f(c ·)` at `0` converge to `f_{cr}(0)`. -/
theorem tendsto_sphereAvgSeq_affineComp (hd : 1 ≤ d) {α : ℝ} {f : DistRd d}
    (hc : Continuous (GMCTilings.radialProfile f)) (hS : GMCTilings.Cone.IsSublinear (GMCTilings.conePath α f))
    (hg : GMCTilings.sphericalPart f ∈ sphNullSet d) {c : ℝ} (hc0 : 0 < c) {r : ℝ} (hr : 0 < r) :
    Tendsto (sphereAvgSeq (affineComp c 0 f) r 0) atTop (𝓝 (sphereAvg f (c * r) 0)) := by
  set S := GMCTilings.conePath α f with hSdef
  set g := GMCTilings.sphericalPart f with hgdef
  have hdec : f = GMCTilings.Cone.radialDist α S + g := GMCTilings.Cone.eq_radialDist_add_sphericalPart hd hc
  have hg1 : ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq g r 0) atTop (𝓝 0) := fun r hr =>
    tendsto_sphereAvgSeq_of_mem_sphNullSet hg hr
  have hcr : 0 < c * r := mul_pos hc0 hr
  have hval : sphereAvg f (c * r) 0 = GMCTilings.Cone.radialValue α S (c * r) := by
    conv_lhs => rw [hdec]
    exact GMCTilings.Cone.sphereAvg_radialDist_add hd hS hg1 hcr
  rw [hval]
  have h1 := (tendsto_distOfFun_sphMol hd (GMCTilings.Cone.continuousOn_radialValue α S)
    (GMCTilings.Cone.locallyIntegrable_radialFun hd α hS) hcr).comp (tendsto_mul_two_pow_inv hc0)
  have h2 := (tendsto_apply_sphMol_of_mem hg hcr).comp (tendsto_mul_two_pow_inv hc0)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [sphereAvgSeq_eq_apply_sphMol, affineComp_apply_sphMol hc0 (by positivity), smul_zero, add_zero]
  conv_rhs => rw [hdec]
  rfl

/-- **`sphUCSet` from the decomposition** (deterministic): continuous profile, sublinear cone path, spherical part in
`sphNullSet d`. -/
theorem mem_sphUCSet (hd : 1 ≤ d) {α : ℝ} {f : DistRd d} (hc : Continuous (GMCTilings.radialProfile f))
    (hS : GMCTilings.Cone.IsSublinear (GMCTilings.conePath α f)) (hg : GMCTilings.sphericalPart f ∈ sphNullSet d) :
    f ∈ sphUCSet d := by
  intro m k
  set S := GMCTilings.conePath α f with hSdef
  set g := GMCTilings.sphericalPart f with hgdef
  have hdec : f = GMCTilings.Cone.radialDist α S + g := GMCTilings.Cone.eq_radialDist_add_sphericalPart hd hc
  have ha0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  set η : ℝ := 1 / ((k : ℝ) + 1) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hrad⟩ := exists_abs_distOfFun_sphMol_sub_le hd (GMCTilings.Cone.continuousOn_radialValue α S)
    (GMCTilings.Cone.locallyIntegrable_radialFun hd α hS) ha0 (by positivity : (0 : ℝ) < η / 4)
    (b := (m : ℝ) + 1)
  obtain ⟨N₁, hN₁⟩ := hg m (4 * k + 3)
  have hpow : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    simp_rw [← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (hpow.eventually (gt_mem_nhds (lt_min hδ (by positivity : (0 : ℝ) < 1 / ((N₁ : ℝ) + 1)))))
  refine ⟨N₂, fun n n' hn hn' R hRa hRb => ?_⟩
  have h4 : 1 / (((4 * k + 3 : ℕ) : ℝ) + 1) = η / 4 := by
    rw [hη]; push_cast; field_simp; ring
  have key : ∀ j : ℕ, N₂ ≤ j →
      |sphereAvgSeq f (R : ℝ) 0 j - GMCTilings.Cone.radialValue α S (R : ℝ)| ≤ η / 2 := by
    intro j hj
    have hε := hN₂ j hj
    have h1 := hrad ((2 : ℝ) ^ j)⁻¹ (by positivity) (hε.trans_le (min_le_left _ _)) R ⟨hRa, hRb⟩
    have hq : ((((2 : ℚ) ^ j)⁻¹ : ℚ) : ℝ) = ((2 : ℝ) ^ j)⁻¹ := by push_cast; ring
    have h2 := hN₁ (((2 : ℚ) ^ j)⁻¹) R (by rw [hq]; positivity) (by rw [hq]; exact hε.trans_le (min_le_right _ _))
      hRa hRb
    rw [hq, h4] at h2
    have hsplit : sphereAvgSeq f (R : ℝ) 0 j =
        GMCTilings.distOfFun (fun x : Rd d => GMCTilings.Cone.radialValue α S ‖x‖) (sphMol ((2 : ℝ) ^ j)⁻¹ 0 R) +
          g (sphMol ((2 : ℝ) ^ j)⁻¹ 0 R) := by
      rw [sphereAvgSeq_eq_apply_sphMol]
      conv_lhs => rw [hdec]
      rfl
    rw [hsplit, add_sub_right_comm]
    calc _ ≤ |GMCTilings.distOfFun (fun x : Rd d => GMCTilings.Cone.radialValue α S ‖x‖)
            (sphMol ((2 : ℝ) ^ j)⁻¹ 0 R) - GMCTilings.Cone.radialValue α S (R : ℝ)| +
          |g (sphMol ((2 : ℝ) ^ j)⁻¹ 0 R)| := abs_add_le _ _
      _ ≤ η / 4 + η / 4 := add_le_add h1 h2
      _ ≤ η / 2 := by linarith
  calc |sphereAvgSeq f (R : ℝ) 0 n - sphereAvgSeq f (R : ℝ) 0 n'|
      ≤ |sphereAvgSeq f (R : ℝ) 0 n - GMCTilings.Cone.radialValue α S (R : ℝ)| +
        |sphereAvgSeq f (R : ℝ) 0 n' - GMCTilings.Cone.radialValue α S (R : ℝ)| := by
        rw [abs_sub_comm (sphereAvgSeq f (R : ℝ) 0 n')]
        exact abs_sub_le _ _ _
    _ ≤ η / 2 + η / 2 := add_le_add (key n hn) (key n' hn')
    _ = 1 / ((k : ℝ) + 1) := add_halves η

/-- **`ConeSphereDilationInput d` holds** (blueprint L6, Lemma L6.5 (a) at the origin; CLBM2's named input): a.s. the cone lies
in the measurable set `G` of fields with a continuous radial profile whose dilates `f(c ·)` have bump sphere averages at `0`
converging to `f_{cr}(0)`, for every `c, r > 0`. -/
theorem coneSphereDilationInput.{u} : ConeSphereDilationInput.{u} d := by
  intro _ γ hγ Ω _ P _ hs hcone
  have hd2 := hγ.two_le
  have hd1 : 1 ≤ d := by omega
  set α := GMCTilings.alpha d γ with hα
  set κ := GMCTilings.coupling d γ - GMCTilings.alpha d γ with hκdef
  have hκ : 0 < κ := coupling_sub_alpha_pos hγ
  obtain ⟨T, hTm, hTe⟩ := GMCTilings.Cone.exists_measurable_conePath (d := d) α
  set G : Set (DistRd d) := GMCTilings.sphericalPart ⁻¹' sphNullSet d ∩
    (sphUCSet d ∩ T ⁻¹' {S | GMCTilings.Cone.IsSublinear S}) with hG
  have hGm : MeasurableSet G :=
    (GMCTilings.Cone.measurable_sphericalPart measurableSet_sphNullSet).inter
      (measurableSet_sphUCSet.inter (hTm GMCTilings.Cone.measurableSet_isSublinear))
  -- the spherical part
  have h1 : ∀ᵐ ω ∂P, GMCTilings.sphericalPart (hs ω) ∈ sphNullSet d := by
    have hL : ∀ᵐ g ∂(GMCTilings.sphericalLaw d), g ∈ sphNullSet d :=
      (ae_map_iff GMCTilings.Cone.measurable_sphericalPart.aemeasurable measurableSet_sphNullSet).2
        (ae_sphericalPart_mem_sphNullSet hd2)
    rw [← hcone.spherical_law] at hL
    exact ae_of_ae_map (GMCTilings.Cone.measurable_sphericalPart.comp hcone.measurable).aemeasurable hL
  -- the cone path is sublinear
  have h2 : ∀ᵐ ω ∂P, GMCTilings.Cone.IsSublinear (GMCTilings.conePath α (hs ω)) := by
    have hP := recordLaw_lgfRadialLaw hd2 hκ
    have hrec : ∀ᵐ S ∂(GMCTilings.coneRadialLaw d κ), GMCTilings.Cone.IsSublinear S := by
      rw [GMCTilings.Cone.coneRadialLaw_eq_palmLaw]
      exact hP.ae_sublinear_palmLaw
    have hae_eq : (fun ω => GMCTilings.conePath α (hs ω)) =ᵐ[P] fun ω => T (hs ω) := by
      filter_upwards [hcone.continuous_radial] with ω hω
      exact (hTe _ hω).symm
    have hmeasC : AEMeasurable (fun ω => GMCTilings.conePath α (hs ω)) P :=
      ((hTm.comp hcone.measurable).aemeasurable).congr hae_eq.symm
    refine ae_of_ae_map hmeasC ?_
    rw [hcone.radial_law]
    exact hrec
  refine ⟨G, hGm, ?_, fun f hf => ?_⟩
  · filter_upwards [h1, h2, hcone.continuous_radial] with ω hω1 hω2 hc
    refine ⟨hω1, mem_sphUCSet hd1 hc hω2 hω1, ?_⟩
    show GMCTilings.Cone.IsSublinear (T (hs ω))
    rw [hTe _ hc]
    exact hω2
  · obtain ⟨hf1, hf2, hf3⟩ := hf
    have hc := continuous_radialProfile_of_mem hf2
    have hS : GMCTilings.Cone.IsSublinear (GMCTilings.conePath α f) := by
      rw [← hTe _ hc]
      exact hf3
    exact ⟨hc, fun c hc0 r hr => tendsto_sphereAvgSeq_affineComp hd1 hc hS hf1 hc0 hr⟩

/-- `ConeHeightInput d` (blueprint L6, Lemma L6.12) holds: CLBM2's `coneHeightInput_of_dilation`. -/
theorem coneHeightInput.{u} : ConeHeightInput.{u} d := coneHeightInput_of_dilation coneSphereDilationInput

end LBMHigherDim
