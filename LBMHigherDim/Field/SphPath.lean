import LBMHigherDim.Field.Zoom
import LBMHigherDim.Prototype.Sphere
import GMCTilings.Cone.Spherical

/-!
# The spherical average process at a general centre (blueprint L4, Definition L4.7, Lemma L4.8(c); L0, Definition L0.4(e))

`S^x_t = h_{e^{−t}}(x) − h_1(x)` is the prototype `sphPath (h ω) x`; GMCTilings' frozen `radialPath f` is the centre-`0` path
`t ↦ f_{e^{−t}}(0)` (without subtracting `f_1(0)`).

* `sphPath_zero_eq_radialPath_of`: `sphPath f 0 = radialPath f` whenever `f_1(0) = 0` (deterministic);
* **`ae_sphPath_zero_eq_radialPath'`** (prototype `ae_sphPath_zero_eq_radialPath`, every `d`);
* `sphPath_eq_radialPath_normAt`: the general-centre bridge `S^x(f) = radialPath(f^x)`, `f^x = f(· + x) − f_1(x)` (`normAt`),
  whenever the defining sequences of `f_r(x)` converge for all `r > 0`;
* `IsWholeSpaceLGF.isNormalizedLGF_normAt`: `h^x` is a normalized LGF;
* **`aemeasurable_sphPath'`** (prototype `aemeasurable_sphPath`, with `2 ≤ d`) and **`map_sphPath`** (Lemma L4.8(c)): for every
  whole-space LGF `h` and every centre `x`, the law of `S^x` is `lgfRadialLaw d`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

open Classical in
/-- `(if Continuous f then f else 0) = (if Continuous g then g else 0)` when `f = g`. -/
theorem dite_continuous_congr {f g : ℝ → ℝ} (e : f = g) :
    (if hc : Continuous f then (⟨f, hc⟩ : C(ℝ, ℝ)) else 0) = (if hc : Continuous g then (⟨g, hc⟩ : C(ℝ, ℝ)) else 0) := by
  subst e; rfl

/-- `S^0(f) = radialPath f` when `f_1(0) = 0`. -/
theorem sphPath_zero_eq_radialPath_of {f : DistRd d} (hf : sphereAvg f 1 0 = 0) : sphPath f 0 = radialPath f := by
  have e : (fun t : ℝ => sphereAvg f (Real.exp (-t)) 0 - sphereAvg f 1 0) = GMCTilings.radialProfile f := by
    funext t; rw [hf, sub_zero, GMCTilings.radialProfile]
  unfold sphPath radialPath
  exact dite_continuous_congr e

/-- **`ae_sphPath_zero_eq_radialPath`** (prototype statement verbatim): for a normalized LGF, a.s. `S^0 = radialPath`. -/
theorem ae_sphPath_zero_eq_radialPath' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, sphPath (h ω) 0 = GMCTilings.radialPath (h ω) := by
  filter_upwards [hh.2] with ω hω
  exact sphPath_zero_eq_radialPath_of hω

/-- The sphere averages of `f^x = f(· + x) − f_1(x)` at the origin, when the defining sequences of `f_r(x)` converge. -/
theorem sphereAvg_normAt_zero (hd : 1 ≤ d) {f : DistRd d} {x : Rd d} {r : ℝ}
    (hconv : ∃ a, Tendsto (sphereAvgSeq f r x) atTop (𝓝 a)) :
    sphereAvg (normAt x f) r 0 = sphereAvg f r x - sphereAvg f 1 x := by
  have hc : Tendsto (sphereAvgSeq (affineComp 1 x f) r 0) atTop (𝓝 (sphereAvg f r x)) := by
    have := tendsto_sphereAvgSeq_sphereAvg hconv
    refine this.congr fun n => ?_
    rw [sphereAvgSeq_affineComp_one, zero_add]
  rw [normAt, sphereAvg_addConst_of_tendsto hd hc, sphereAvg_affineComp_one, zero_add, sub_eq_add_neg]

/-- **General-centre bridge**: `S^x(f) = radialPath(f^x)` when the defining sequences of `f_r(x)` converge for all `r > 0`. -/
theorem sphPath_eq_radialPath_normAt (hd : 1 ≤ d) {f : DistRd d} {x : Rd d}
    (hconv : ∀ r : ℝ, 0 < r → ∃ a, Tendsto (sphereAvgSeq f r x) atTop (𝓝 a)) :
    sphPath f x = radialPath (normAt x f) := by
  have e : (fun t : ℝ => sphereAvg f (Real.exp (-t)) x - sphereAvg f 1 x) =
      GMCTilings.radialProfile (normAt x f) := by
    funext t
    rw [GMCTilings.radialProfile, sphereAvg_normAt_zero hd (hconv _ (Real.exp_pos _))]
  unfold sphPath radialPath
  exact dite_continuous_congr e

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- `h^x = h(· + x) − h_1(x)` is a normalized LGF, for every whole-space LGF `h` (`d ≥ 2`). -/
theorem _root_.HigherDimLQGMetric.IsWholeSpaceLGF.isNormalizedLGF_normAt (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P)
    (x : Rd d) : IsNormalizedLGF (fun ω => normAt x (h ω)) P := by
  have hA := hh.affineComp one_pos x
  have := hA.isNormalizedLGF_normalize (by omega) (hA.ae_exists_tendsto_sphereAvgSeq hd one_pos 0)
  have e : (fun ω => addConst (affineComp 1 x (h ω)) (-sphereAvg (affineComp 1 x (h ω)) 1 0)) =
      fun ω => normAt x (h ω) := by
    funext ω
    rw [normAt, sphereAvg_affineComp_one, zero_add]
  rwa [e] at this

/-- A.s. `S^x(h) = radialPath(h^x)` (`d ≥ 2`, any whole-space LGF). -/
theorem _root_.HigherDimLQGMetric.IsWholeSpaceLGF.ae_sphPath_eq_radialPath_normAt (hd : 2 ≤ d)
    (hh : IsWholeSpaceLGF h P) (x : Rd d) : ∀ᵐ ω ∂P, sphPath (h ω) x = radialPath (normAt x (h ω)) := by
  filter_upwards [hh.ae_continuousOn_sphereAvg hd] with ω hω
  exact sphPath_eq_radialPath_normAt (by omega) fun r hr => ⟨_, hω.1 r hr x⟩

/-- The law of a normalized LGF is `normLGFLaw d`. -/
theorem _root_.HigherDimLQGMetric.IsNormalizedLGF.map_eq_normLGFLaw (hd : 2 ≤ d) [IsProbabilityMeasure P]
    (hh : IsNormalizedLGF h P) : P.map h = normLGFLaw d :=
  (normLGFLaw_spec d hd).2.2 _ ((Measure.isProbabilityMeasure_map_iff hh.1.measurable.aemeasurable).2 inferInstance) hh.map_id

/-- **`aemeasurable_sphPath`** (prototype; `2 ≤ d` added): `ω ↦ S^x(h ω)` is a.e.-measurable. -/
theorem aemeasurable_sphPath' (hd : 2 ≤ d) [IsProbabilityMeasure P] (hh : IsWholeSpaceLGF h P) (x : Rd d) :
    AEMeasurable (fun ω => sphPath (h ω) x) P := by
  have hn := hh.isNormalizedLGF_normAt hd x
  have hrad : AEMeasurable radialPath (P.map fun ω => normAt x (h ω)) := by
    rw [hn.map_eq_normLGFLaw hd]
    exact GMCTilings.Cone.aemeasurable_radialPath hd
  exact (hrad.comp_aemeasurable hn.1.measurable.aemeasurable).congr
    ((hh.ae_sphPath_eq_radialPath_normAt hd x).mono fun ω hω => hω.symm)

/-- **Lemma L4.8(c)**: for every whole-space LGF `h` and every centre `x`, `S^x` has the law `lgfRadialLaw d`. -/
theorem map_sphPath (hd : 2 ≤ d) [IsProbabilityMeasure P] (hh : IsWholeSpaceLGF h P) (x : Rd d) :
    P.map (fun ω => sphPath (h ω) x) = lgfRadialLaw d := by
  have hn := hh.isNormalizedLGF_normAt hd x
  have hlaw := hn.map_eq_normLGFLaw hd
  rw [Measure.map_congr (hh.ae_sphPath_eq_radialPath_normAt hd x), lgfRadialLaw, ← hlaw]
  have hrad : AEMeasurable radialPath (P.map fun ω => normAt x (h ω)) := by
    rw [hlaw]; exact GMCTilings.Cone.aemeasurable_radialPath hd
  exact (AEMeasurable.map_map_of_aemeasurable hrad hn.1.measurable.aemeasurable).symm

end LBMHigherDim
