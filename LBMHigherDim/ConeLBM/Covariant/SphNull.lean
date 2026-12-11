import LBMHigherDim.ConeLBM.Covariant.SphMolCont
import LBMHigherDim.Cone.RadialTwo
import GMCTilings.Cone.Spherical

/-!
# The spherical part of the LGF annihilates the mollified spheres at every scale (blueprint L6, Lemma L6.5 (a) at `x = 0`)

`sphNullSet d`: the distributions `g` with `⟨g, sphMol ε 0 R⟩ → 0` as `ε → 0`, uniformly for `R` in compacts of `(0,∞)`,
written through rational `(ε, R)` only, hence a **measurable** set (`measurableSet_sphNullSet`). By the continuity in the
scale (`continuousOn_apply_sphMol`), every `g ∈ sphNullSet d` satisfies `⟨g, sphMol ε 0 R⟩ → 0` as `ε → 0` through all reals,
for every `R > 0` (`tendsto_apply_sphMol_of_mem`).

**`ae_sphericalPart_mem_sphNullSet`** (`d ≥ 2`): the spherical part of the normalized LGF lies in `sphNullSet d` a.s.
Proof: HigherDimLQGMetric's Kolmogorov process `Z(ε, log r, z) = ⟨h, sphMol ε z r⟩` (`ε ∈ (0,1]`), `h_r(z)` (`ε = 0`) has a
continuous modification `Y`; a.s. `Y = Z` on the countable set of rational `(ε, R)` and the slices `ε = 2^{-n}`, so
`Y(0, log R, 0) = h_R(0)` and, by the uniform continuity of `Y` on compacts, `⟨h, sphMol ε 0 R⟩ → h_R(0)` uniformly on
rational points; the radial part `R[S]` (`S` the radial path) does the same (`exists_abs_distOfFun_sphMol_sub_le`); and
`h = R[S] + h_sph` (GMCTilings' `eq_radialDist_add_sphericalPart`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The distributions whose mollified spheres at `0` vanish as the scale goes to `0`, uniformly on rational points. -/
def sphNullSet (d : ℕ) : Set (DistRd d) :=
  {g | ∀ m k : ℕ, ∃ N : ℕ, ∀ ε R : ℚ, 0 < (ε : ℝ) → (ε : ℝ) < 1 / ((N : ℝ) + 1) →
    1 / ((m : ℝ) + 1) ≤ (R : ℝ) → (R : ℝ) ≤ (m : ℝ) + 1 → |g (sphMol (ε : ℝ) 0 (R : ℝ))| ≤ 1 / ((k : ℝ) + 1)}

theorem measurableSet_sphNullSet : MeasurableSet (sphNullSet d) := by
  refine measurableSet_setOf.2 ?_
  refine Measurable.forall fun m => Measurable.forall fun k => Measurable.exists fun N =>
    Measurable.forall fun ε => Measurable.forall fun R => ?_
  refine Measurable.imp measurable_const (Measurable.imp measurable_const
    (Measurable.imp measurable_const (Measurable.imp measurable_const ?_)))
  exact measurableSet_setOf.1 (measurableSet_le (measurable_distOn_apply _).abs measurable_const)

/-- On `sphNullSet d`, `⟨g, sphMol ε 0 R⟩ → 0` as `ε → 0⁺` through all reals, for every `R > 0`. -/
theorem tendsto_apply_sphMol_of_mem {g : DistRd d} (hg : g ∈ sphNullSet d) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun ε => g (sphMol ε 0 R)) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨m, hm⟩ := exists_nat_gt (max R R⁻¹)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
  obtain ⟨N, hN⟩ := hg m k
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hRm : R < (m : ℝ) + 1 := by linarith [le_max_left R R⁻¹]
  have hRm' : 1 / ((m : ℝ) + 1) < R := by
    rw [div_lt_iff₀ hm0]
    have h1 : R⁻¹ < (m : ℝ) + 1 := by linarith [le_max_right R R⁻¹]
    have := (inv_lt_iff_one_lt_mul₀ hR).1 h1
    linarith
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun ε hε hεδ => ?_⟩
  have hε0 : 0 < ε := hε
  rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hεδ
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt ?_ hk
  -- the open box around `(ε, R)` and its rational points
  set U : Set (ℝ × ℝ) := Ioo 0 (1 / ((N : ℝ) + 1)) ×ˢ Ioo (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1) with hU
  have hUo : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hxU : (ε, R) ∈ U := ⟨⟨hε0, hεδ⟩, ⟨hRm', hRm⟩⟩
  have hD : Dense (range (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ))) :=
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
  have hcl : (ε, R) ∈ closure (U ∩ range (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ))) :=
    hD.open_subset_closure_inter hUo hxU
  have hcont : ContinuousAt (fun p : ℝ × ℝ => |g (sphMol p.1 0 p.2)|) (ε, R) :=
    ((continuousOn_apply_sphMol g).continuousAt
      ((isOpen_lt continuous_const continuous_fst).mem_nhds hε0)).abs
  refine ContinuousWithinAt.closure_le hcl hcont.continuousWithinAt continuousWithinAt_const ?_
  rintro p ⟨⟨⟨hp1, hp1'⟩, ⟨hp2, hp2'⟩⟩, ⟨⟨q₁, q₂⟩, rfl⟩⟩
  exact hN q₁ q₂ hp1 hp1' hp2.le hp2'.le

/-- `Z(qPar ε a z) = ⟨h, sphMol ε z e^a⟩` for `ε ∈ (0, 1]`. -/
theorem kolmProc_qPar_of_mem {Ω : Type*} (h : Ω → DistRd d) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (a : ℝ) (z : Rd d)
    (ω : Ω) : kolmProc h (qPar ε a z) ω = h ω (sphMol ε z (Real.exp a)) := by
  rw [kolmProc]
  simp only [kPt, qPar_zero, qPar_one, kParZ_qPar, clampT_of_mem hε.le hε1]
  exact sphProc_of_ne _ hε.ne' _ _

/-- The radial value of the radial path is the sphere average. -/
theorem radialValue_conePath_zero {f : DistRd d} (hc : Continuous (GMCTilings.radialProfile f)) {R : ℝ} (hR : 0 < R) :
    GMCTilings.Cone.radialValue 0 (GMCTilings.conePath 0 f) R = sphereAvg f R 0 := by
  rw [GMCTilings.Cone.radialValue, GMCTilings.Cone.conePath_apply hc, GMCTilings.radialProfile, neg_neg,
    Real.exp_log hR]
  ring

/-- **The spherical part of the normalized LGF lies in `sphNullSet d`** (`d ≥ 2`), almost surely. -/
theorem ae_sphericalPart_mem_sphNullSet (hd : 2 ≤ d) :
    ∀ᵐ H ∂normLGFLaw d, GMCTilings.sphericalPart H ∈ sphNullSet d := by
  have hd1 : 1 ≤ d := by omega
  have hh := GMCTilings.Cone.isWholeSpaceLGF_normLGFLaw (d := d) hd
  have hZm : ∀ q, Measurable (kolmProc (id : DistRd d → DistRd d) q) := fun q =>
    (measurable_sphProc _ _ _).comp hh.measurable
  have hpos : ((d + 2 : ℕ) : ℝ) < ((d + 3 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨Y, hYc, -, hYZ⟩ := LQGMetric.WhiteNoise.exists_meas_continuous_modification_N
    (P := normLGFLaw d) (Z := kolmProc id) hZm (p := 2 * (d + 3)) (by omega) hpos
    (hh.momentBound_kolmProc hd)
  have hcount : ∀ᵐ H ∂normLGFLaw d, ∀ ε R : ℚ,
      Y (qPar (ε : ℝ) (Real.log (R : ℝ)) 0) H = kolmProc id (qPar (ε : ℝ) (Real.log (R : ℝ)) 0) H := by
    rw [ae_all_iff]; intro ε
    rw [ae_all_iff]; intro R
    exact hYZ _
  filter_upwards [hcount, GMCTilings.Cone.ae_isRegularField_normLGFLaw hd,
    GMCTilings.Cone.ae_sublinear_radialPath hd (radialInput_lgfRadialLaw' hd).sublinear] with H hY hreg hsub
  intro m k
  have hc := hreg.continuous
  set S := GMCTilings.conePath 0 H with hSdef
  have hS0 : S = GMCTilings.radialPath H := by
    rw [hSdef]; ext t; simp [GMCTilings.conePath]
  have hS : GMCTilings.Cone.IsSublinear S := hS0 ▸ hsub
  have hdec : H = GMCTilings.Cone.radialDist 0 S + GMCTilings.sphericalPart H :=
    GMCTilings.Cone.eq_radialDist_add_sphericalPart (α := 0) hd1 hc
  set a : ℝ := 1 / ((m : ℝ) + 1) with ha
  set b : ℝ := (m : ℝ) + 1 with hb
  have ha0 : 0 < a := by positivity
  set η : ℝ := 1 / ((k : ℝ) + 1) with hη
  have hη0 : 0 < η := by positivity
  -- the radial part
  obtain ⟨δ₂, hδ₂, hrad⟩ := exists_abs_distOfFun_sphMol_sub_le hd1 (GMCTilings.Cone.continuousOn_radialValue 0 S)
    (GMCTilings.Cone.locallyIntegrable_radialFun hd1 0 hS) ha0 (half_pos hη0) (b := b)
  -- the continuous version, uniformly continuous on a compact box
  set F : ℝ × ℝ → ℝ := fun p => Y (qPar (d := d) p.1 p.2 0) H with hF
  have hFc : Continuous F := (hYc H).comp ((continuous_qPar (d := d)).comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  have hUC := (isCompact_Icc (a := ((0 : ℝ), Real.log a)) (b := ((1 : ℝ), Real.log b))).uniformContinuousOn_of_continuous
    hFc.continuousOn
  obtain ⟨δ₁, hδ₁, hδ⟩ := Metric.uniformContinuousOn_iff.1 hUC (η / 2) (half_pos hη0)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min (lt_min hδ₁ hδ₂) one_pos)
  refine ⟨N, fun ε R hε hεN hRa hRb => ?_⟩
  have hεδ : (ε : ℝ) < min (min δ₁ δ₂) 1 := hεN.trans hN
  have hε1 : (ε : ℝ) ≤ 1 := (hεδ.trans_le (min_le_right _ _)).le
  have hεδ₁ : (ε : ℝ) < δ₁ := hεδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεδ₂ : (ε : ℝ) < δ₂ := hεδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hR0 : 0 < (R : ℝ) := ha0.trans_le hRa
  have hlogR : Real.log (R : ℝ) ∈ Icc (Real.log a) (Real.log b) :=
    ⟨Real.log_le_log ha0 hRa, Real.log_le_log hR0 hRb⟩
  -- `F(ε, log R) = ⟨H, sphMol ε 0 R⟩`
  have hFε : F ((ε : ℝ), Real.log (R : ℝ)) = H (sphMol (ε : ℝ) 0 (R : ℝ)) := by
    simp only [hF]
    rw [hY ε R, kolmProc_qPar_of_mem id hε hε1, Real.exp_log hR0]
    rfl
  -- `F(0, log R) = H_R(0)`
  have hF0 : F (0, Real.log (R : ℝ)) = sphereAvg H (R : ℝ) 0 := by
    have htend : Tendsto (fun n : ℕ => (((2 : ℝ) ^ n)⁻¹, Real.log (R : ℝ))) atTop (𝓝 (0, Real.log (R : ℝ))) := by
      refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
      simp_rw [← inv_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h1 := (hFc.tendsto _).comp htend
    have h2 : (F ∘ fun n : ℕ => (((2 : ℝ) ^ n)⁻¹, Real.log (R : ℝ))) = sphereAvgSeq H (R : ℝ) 0 := by
      funext n
      have hq := hY (((2 : ℚ) ^ n)⁻¹) R
      push_cast at hq
      simp only [Function.comp_apply, hF]
      rw [hq, kolmProc_qPar_two_pow_inv, Real.exp_log hR0]
      rfl
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (hreg.tendsto _ hR0)
  have hclose : |F ((ε : ℝ), Real.log (R : ℝ)) - F (0, Real.log (R : ℝ))| < η / 2 := by
    have := hδ ((ε : ℝ), Real.log (R : ℝ)) ⟨⟨hε.le, hlogR.1⟩, ⟨hε1, hlogR.2⟩⟩ (0, Real.log (R : ℝ))
      ⟨⟨le_rfl, hlogR.1⟩, ⟨zero_le_one, hlogR.2⟩⟩ (by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero, abs_of_pos hε]
        exact max_lt hεδ₁ hδ₁)
    rwa [Real.dist_eq] at this
  have hr := hrad ε hε hεδ₂ R ⟨hRa, hRb⟩
  rw [radialValue_conePath_zero hc hR0] at hr
  have hsplit : GMCTilings.sphericalPart H (sphMol (ε : ℝ) 0 (R : ℝ)) =
      H (sphMol (ε : ℝ) 0 (R : ℝ)) - GMCTilings.distOfFun (fun x : Rd d => GMCTilings.Cone.radialValue 0 S ‖x‖)
        (sphMol (ε : ℝ) 0 (R : ℝ)) := by
    conv_rhs => rw [hdec]
    simp only [ContinuousLinearMap.add_apply]
    exact (add_sub_cancel_left _ _).symm
  rw [hsplit, ← hFε]
  rw [← hF0] at hr
  calc |F ((ε : ℝ), Real.log (R : ℝ)) - GMCTilings.distOfFun (fun x : Rd d => GMCTilings.Cone.radialValue 0 S ‖x‖)
        (sphMol (ε : ℝ) 0 (R : ℝ))|
      ≤ |F ((ε : ℝ), Real.log (R : ℝ)) - F (0, Real.log (R : ℝ))| +
        |GMCTilings.distOfFun (fun x : Rd d => GMCTilings.Cone.radialValue 0 S ‖x‖) (sphMol (ε : ℝ) 0 (R : ℝ)) -
          F (0, Real.log (R : ℝ))| := by
        rw [abs_sub_comm (GMCTilings.distOfFun _ _)]
        exact abs_sub_le _ _ _
    _ ≤ η / 2 + η / 2 := add_le_add hclose.le hr
    _ = η := add_halves η

end LBMHigherDim
