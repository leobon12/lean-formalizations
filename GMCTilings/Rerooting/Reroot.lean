import GMCTilings.Rerooting.Height
import GMCTilings.Interfaces.Inputs

/-!
# The rerooting map on (field, LBM path), and the reduction of (5.2) to the invariance of `𝕄` (block F)

On `E = DistRd d × C(ℝ, ℝ^d)`:
* `flowX`, the dilation `a_τ(f, X) = (f(e^{-τ} ·) - Qτ, e^τ X)`, with no change of LBM time; `rerootX t (f, X) = (f(X_t + ·), X_{t+·} - X_t)`. They commute exactly, and neither involves the clock.
* `secX`, the section; `map_secX_rerootX_eq`: if the suspension of `C` by `flowX` is preserved by `rerootX t`, then `Sec ∘ rerootX t` preserves `C`, and `Sec (rerootX t x)` is the rerooting at the scale `R = exp (tmHat (rerootX t x))`, a Borel function of `x`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace GMCTilings
namespace Rerooting

open Cone HigherDimLQGMetric BouRabeeGwynne
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The two-sided paths. -/
abbrev PathR (d : ℕ) := C(ℝ, Euc d)

/-- The dilation of an LBM path. -/
noncomputable def dilX (r : Ioi (0 : ℝ)) (X : PathR d) : PathR d := ((r : ℝ)⁻¹) • X

/-- `a_τ` on `(f, X)`. -/
noncomputable def flowX (Q τ : ℝ) (x : DistRd d × PathR d) : DistRd d × PathR d := flowW Q dilX τ x

/-- The recentred time shift of a path. -/
noncomputable def shiftR (t : ℝ) (X : PathR d) : PathR d := ⟨fun s => X (t + s) - X t, by fun_prop⟩

@[simp] theorem shiftR_apply (t s : ℝ) (X : PathR d) : shiftR t X s = X (t + s) - X t := rfl

/-- `T_t(f, X) = (f(X_t + ·), X_{t+·} - X_t)`. -/
noncomputable def rerootX (t : ℝ) (x : DistRd d × PathR d) : DistRd d × PathR d :=
  (affineComp 1 (x.2 t) x.1, shiftR t x.2)

theorem coneMove_coneMove (Q : ℝ) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (f : DistRd d) :
    coneMove Q 0 r 0 (coneMove Q 0 r' 0 f) = coneMove Q 0 (r * r') 0 f := by
  simp only [coneMove]
  rw [affineComp_addConst hr, addConst_addConst, affineComp_affineComp]
  simp only [smul_zero, add_zero]
  rw [mul_comm r' r, Real.log_mul hr.ne' hr'.ne']
  congr 1
  ring

theorem flowX_flowX (Q τ τ' : ℝ) (x : DistRd d × PathR d) : flowX Q τ (flowX Q τ' x) = flowX Q (τ + τ') x := by
  refine Prod.ext ?_ ?_
  · simp only [flowX, flowW]
    rw [coneMove_coneMove Q (Real.exp_pos _) (Real.exp_pos _), ← Real.exp_add, neg_add]
  · show (Real.exp (-τ))⁻¹ • (Real.exp (-τ'))⁻¹ • x.2 = (Real.exp (-(τ + τ')))⁻¹ • x.2
    rw [smul_smul, ← mul_inv, ← Real.exp_add, neg_add]

theorem flowX_zero (Q : ℝ) (x : DistRd d × PathR d) : flowX Q 0 x = x := by
  refine Prod.ext ?_ ?_
  · simp [flowX, flowW, coneMove, affineComp_one_zero, addConst_zero]
  · show (Real.exp (-0))⁻¹ • x.2 = x.2
    simp

theorem measurable_toPathR {Y : Type*} [MeasurableSpace Y] {g : Y → PathR d} (h : ∀ s, Measurable fun y => g y s) : Measurable g :=
  ContinuousMap.measurable_iff_eval.2 h

theorem measurable_evalR (s : ℝ) : Measurable fun X : PathR d => X s := ContinuousMap.measurable_eval s

/-- `(z, g) ↦ g(z + ·)` is jointly Borel. -/
theorem measurable_affineComp_one : Measurable fun p : Euc d × DistRd d => affineComp 1 p.1 p.2 := by
  refine measurable_distOn_iff.2 fun φ => ?_
  simp_rw [affineComp_apply]
  simp only [one_pow, inv_one, one_mul]
  have hu : Measurable (Function.uncurry fun (z : Euc d) (g : DistRd d) => g (testAffinePull 1 z φ)) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun g => ?_) fun z => measurable_distOn_apply _
    have hc := GMCTilings.continuousOn_testAffinePull (d := d) φ
    have hcont : Continuous fun z : Euc d => testAffinePull 1 z φ :=
      hc.comp_continuous (continuous_const.prodMk continuous_id) fun z => ⟨by simp, trivial⟩
    exact g.continuous.comp hcont
  exact hu

theorem measurable_flowX_uncurry (Q : ℝ) : Measurable fun p : ℝ × (DistRd d × PathR d) => flowX Q p.1 p.2 := by
  refine Measurable.prodMk ?_ ?_
  · have h : Measurable fun p : ℝ × (DistRd d × PathR d) => ((p.1, p.2.1) : ℝ × DistRd d) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have h2 : Measurable fun p : ℝ × (DistRd d × PathR d) => flowF Q p.1 p.2.1 :=
      Measurable.comp (g := fun p : ℝ × DistRd d => flowF Q p.1 p.2) (f := fun p : ℝ × (DistRd d × PathR d) => ((p.1, p.2.1) : ℝ × DistRd d))
        (measurable_flowF_uncurry (d := d) Q) h
    exact h2
  · refine measurable_toPathR fun s => ?_
    have : Measurable fun p : ℝ × (DistRd d × PathR d) => (Real.exp (-p.1))⁻¹ • p.2.2 s :=
      (Real.measurable_exp.comp measurable_fst.neg).inv.smul ((measurable_evalR s).comp (measurable_snd.comp measurable_snd))
    exact this

theorem measurable_rerootX (t : ℝ) : Measurable (rerootX (d := d) t) := by
  refine Measurable.prodMk ?_ ?_
  · have h : Measurable fun x : DistRd d × PathR d => ((x.2 t, x.1) : Euc d × DistRd d) :=
      ((measurable_evalR t).comp measurable_snd).prodMk measurable_fst
    exact Measurable.comp (g := fun p : Euc d × DistRd d => affineComp 1 p.1 p.2) measurable_affineComp_one h
  · refine measurable_toPathR fun s => ?_
    exact ((measurable_evalR (t + s)).comp measurable_snd).sub ((measurable_evalR t).comp measurable_snd)

/-- `T_t a_τ = a_τ T_t`, exactly. -/
theorem rerootX_flowX (Q t τ : ℝ) (x : DistRd d × PathR d) : rerootX t (flowX Q τ x) = flowX Q τ (rerootX t x) := by
  refine Prod.ext ?_ ?_
  · have hr : 0 < Real.exp (-τ) := Real.exp_pos _
    show affineComp 1 ((Real.exp (-τ))⁻¹ • x.2 t) (coneMove Q 0 (Real.exp (-τ)) 0 x.1) = coneMove Q 0 (Real.exp (-τ)) 0 (affineComp 1 (x.2 t) x.1)
    simp only [coneMove]
    rw [affineComp_addConst one_pos, affineComp_affineComp, affineComp_affineComp, smul_smul, mul_inv_cancel₀ hr.ne']
    simp
  · ext s i
    simp [rerootX, flowX, flowW, dilX, smul_sub]

/-- The height on `E`. -/
noncomputable def heightX (κ : ℝ) (T : DistRd d → C(ℝ, ℝ)) (x : DistRd d × PathR d) : ℝ := heightOf κ T x.1

/-- The section. -/
noncomputable def secX (Q κ : ℝ) (T : DistRd d → C(ℝ, ℝ)) : DistRd d × PathR d → DistRd d × PathR d := secHat (flowX Q) (heightX κ T)

/-- The scale of the rerooting. -/
noncomputable def scaleX (Q κ : ℝ) (T : DistRd d → C(ℝ, ℝ)) (t : ℝ) (x : DistRd d × PathR d) : ℝ :=
  Real.exp (tmHat (flowX Q) (heightX κ T) (rerootX t x))

theorem measurable_heightX {κ : ℝ} (hκ : 0 < κ) {T : DistRd d → C(ℝ, ℝ)} (hT : Measurable T) : Measurable (heightX κ T) :=
  (measurable_heightOf hκ hT).comp measurable_fst

theorem measurable_scaleX {Q κ : ℝ} (hκ : 0 < κ) {T : DistRd d → C(ℝ, ℝ)} (hT : Measurable T) (t : ℝ) : Measurable (scaleX (d := d) Q κ T t) :=
  Real.measurable_exp.comp ((measurable_tmHat (measurable_flowX_uncurry Q) (measurable_heightX hκ hT)).comp (measurable_rerootX t))

/-- The section after the rerooting is the rerooting at the scale `R`. -/
theorem secX_rerootX (Q κ : ℝ) (T : DistRd d → C(ℝ, ℝ)) (t : ℝ) (x : DistRd d × PathR d) :
    secX Q κ T (rerootX t x) =
      (coneMove Q (x.2 t) (scaleX Q κ T t x) 0 x.1, (scaleX Q κ T t x)⁻¹ • shiftR t x.2) := by
  set c := tmHat (flowX Q) (heightX κ T) (rerootX t x) with hc
  have hR : scaleX Q κ T t x = Real.exp c := rfl
  refine Prod.ext ?_ ?_
  · show coneMove Q 0 (Real.exp (- -c)) 0 (affineComp 1 (x.2 t) x.1) = _
    rw [hR, neg_neg]
    simp only [coneMove]
    rw [affineComp_affineComp]
    simp
  · show (Real.exp (- -c))⁻¹ • shiftR t x.2 = _
    rw [hR, neg_neg]

/-- **The reduction**: if `rerootX t` preserves the suspension of `C`, and `C` sits at height `0`, then `Sec ∘ rerootX t` preserves `C`. -/
theorem map_secX_rerootX_eq {Q κ : ℝ} (hκ : 0 < κ) {T : DistRd d → C(ℝ, ℝ)} (hT : Measurable T) {C : Measure (DistRd d × PathR d)} [IsProbabilityMeasure C]
    (hC : ∀ᵐ ξ ∂C, ∀ᵐ τ : ℝ, heightOf κ T (flowF Q τ ξ.1) = τ) (t : ℝ)
    (hTM : (suspension (ENNReal.ofReal κ) C (flowX Q)).map (rerootX t) = suspension (ENNReal.ofReal κ) C (flowX Q)) :
    C.map (secX Q κ T ∘ rerootX t) = C :=
  map_secHat_eq (measurable_flowX_uncurry Q) (measurable_heightX hκ hT) (measurable_rerootX t) (by simpa using hκ) ENNReal.ofReal_ne_top
    (flowX_flowX Q) (flowX_zero Q) hC hTM (fun x τ => rerootX_flowX Q t τ x)

end Rerooting
end GMCTilings
