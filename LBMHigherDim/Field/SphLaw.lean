import LBMHigherDim.Field.SphPath
import LBMHigherDim.Field.Variance
import GMCTilings.Cone.Measurable

/-!
# Stationarity and sublinearity of the spherical average process (blueprint L4, Lemma L4.8(b), (f))

For a whole-space LGF `h`, `d ≥ 2` and any centre `x`, with `S = S^x = sphPath (h ·) x` and GMCTilings' frozen
`pathShift r S = S(r + ·) − S(r)`:

* `isomComp_refl`, `simComp_one_refl`: `h ∘ id = h`, `simComp c id z h = h(c· + z)`;
* `ae_pathShift_sphPath`: a.s. `θ_r S^x(h) = S^0(h(e^{−r}· + x))` (scaling, Lemma 3.3 at all radii at once);
* **`map_pathShift_sphPath`** (Lemma L4.8(b), first half, every `d ≥ 2`): `θ_r S^x` has the law `lgfRadialLaw d`, the law of `S^x`;
* **`ae_sublinear_sphPath`** (Lemma L4.8(f), `d ≥ 3`): a.s. `S^x_t / t → 0` as `t → ±∞` (GMCTilings' `ae_sublinear_lgfRadialLaw`
  transported by `map_sphPath`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem isomComp_refl (g : DistRd d) : isomComp (LinearIsometryEquiv.refl ℝ (Rd d)) g = g := by
  ext φ
  rw [isomComp_apply']
  rfl

theorem simComp_one_refl (c : ℝ) (z : Rd d) (g : DistRd d) :
    simComp c (LinearIsometryEquiv.refl ℝ (Rd d)) z g = affineComp c z g := by
  rw [simComp_eq, isomComp_refl]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- A.s. the shifted spherical average process at `x` is the process at `0` of the rescaled field `h(e^{−r}· + x)`. -/
theorem _root_.HigherDimLQGMetric.IsWholeSpaceLGF.ae_pathShift_sphPath (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P)
    (x : Rd d) (r : ℝ) :
    ∀ᵐ ω ∂P, pathShift r (sphPath (h ω) x) = sphPath (affineComp (Real.exp (-r)) x (h ω)) 0 := by
  have hc := Real.exp_pos (-r)
  filter_upwards [hh.ae_sphereAvg_simComp hd hc (LinearIsometryEquiv.refl ℝ (Rd d)) x,
    hh.ae_continuousOn_sphereAvg hd] with ω hω hcont
  simp only [simComp_one_refl, LinearIsometryEquiv.coe_refl, id_eq, smul_zero, add_zero] at hω
  -- the path of `h` at `x` is continuous
  have hS : Continuous fun t : ℝ => sphereAvg (h ω) (Real.exp (-t)) x - sphereAvg (h ω) 1 x := by
    have hm : Continuous fun t : ℝ => ((Real.exp (-t), x) : ℝ × Rd d) := by fun_prop
    exact (hcont.2.comp_continuous hm fun t => ⟨Real.exp_pos _, mem_univ _⟩).sub continuous_const
  have e : (fun u : ℝ => sphereAvg (affineComp (Real.exp (-r)) x (h ω)) (Real.exp (-u)) 0 -
      sphereAvg (affineComp (Real.exp (-r)) x (h ω)) 1 0) =
      fun u => (sphereAvg (h ω) (Real.exp (-(r + u))) x - sphereAvg (h ω) 1 x) -
        (sphereAvg (h ω) (Real.exp (-r)) x - sphereAvg (h ω) 1 x) := by
    funext u
    rw [hω _ (Real.exp_pos _), hω _ one_pos, smul_zero, add_zero, mul_one, ← Real.exp_add, neg_add]
    ring
  have hS' : Continuous fun u : ℝ => sphereAvg (affineComp (Real.exp (-r)) x (h ω)) (Real.exp (-u)) 0 -
      sphereAvg (affineComp (Real.exp (-r)) x (h ω)) 1 0 := by
    rw [e]
    exact (hS.comp (continuous_const.add continuous_id)).sub continuous_const
  ext u
  have h1 : sphPath (h ω) x = ⟨_, hS⟩ := by unfold sphPath; rw [dif_pos hS]
  have h2 : sphPath (affineComp (Real.exp (-r)) x (h ω)) 0 = ⟨_, hS'⟩ := by unfold sphPath; rw [dif_pos hS']
  rw [h1, h2, pathShift]
  simp only [ContinuousMap.coe_mk]
  exact (congrFun e u).symm

/-- **Lemma L4.8(b)** (stationary increments, every `d ≥ 2`): `θ_r S^x` has the law `lgfRadialLaw d` (= the law of `S^x`). -/
theorem map_pathShift_sphPath (hd : 2 ≤ d) [IsProbabilityMeasure P] (hh : IsWholeSpaceLGF h P) (x : Rd d) (r : ℝ) :
    P.map (fun ω => pathShift r (sphPath (h ω) x)) = lgfRadialLaw d := by
  rw [Measure.map_congr (hh.ae_pathShift_sphPath hd x r)]
  exact map_sphPath hd (hh.affineComp (Real.exp_pos _) x) 0

/-- Lemma L4.8(b) as a statement about laws: `θ_r S^x` and `S^x` have the same law. -/
theorem map_pathShift_sphPath_eq (hd : 2 ≤ d) [IsProbabilityMeasure P] (hh : IsWholeSpaceLGF h P) (x : Rd d) (r : ℝ) :
    P.map (fun ω => pathShift r (sphPath (h ω) x)) = P.map (fun ω => sphPath (h ω) x) := by
  rw [map_pathShift_sphPath hd hh x r, map_sphPath hd hh x]

/-- **Lemma L4.8(f)** (`d ≥ 3`): a.s. `S^x` is sublinear (`S^x_t / t → 0` as `t → ±∞`). -/
theorem ae_sublinear_sphPath (hd : 3 ≤ d) [IsProbabilityMeasure P] (hh : IsWholeSpaceLGF h P) (x : Rd d) :
    ∀ᵐ ω ∂P, Sublinear (sphPath (h ω) x) := by
  have hd2 : 2 ≤ d := by omega
  have := ae_sublinear_lgfRadialLaw hd
  rw [← map_sphPath hd2 hh x, ae_map_iff (aemeasurable_sphPath' hd2 hh x) measurableSet_sublinear] at this
  exact this

end LBMHigherDim
