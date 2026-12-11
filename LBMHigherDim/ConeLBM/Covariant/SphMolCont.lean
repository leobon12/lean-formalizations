import HigherDimLQGMetric.ConvField.ParamTest
import HigherDimLQGMetric.Sphere.Scaling
import HigherDimLQGMetric.Sphere.Cont
import GMCTilings.GMC.Det

/-!
# Mollified sphere averages at a continuous scale (blueprint L6, Definition L6.3 (a), Lemma L6.4 (a), (b))

HigherDimLQGMetric's `sphMol ε z r = σ_{z,r} * ψ_ε` is the mollified sphere at the scale `ε`. For every distribution `g`,
`(ε, r) ↦ ⟨g, sphMol ε 0 r⟩` is continuous on `ε > 0` (**`continuousOn_apply_sphMol`**: the bumps `y ↦ ψ₀(ε⁻¹ y − x)` depend
continuously on `(ε, x)` in `𝓓(ℝ^d)` — HigherDimLQGMetric's `continuous_testFamK` — and `⟨g, sphMol⟩` is their sphere integral).
For a radial function `x ↦ v(|x|)`, continuous off `0` and locally integrable, the pairings converge to `v(r)` as `ε → 0`,
uniformly for `r` in compacts of `(0, ∞)` (**`exists_abs_ofFun_sphMol_sub_le`**).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric TopologicalSpace

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `ψ₀(s • y − x)` is jointly smooth in `((s, x), y)`. -/
theorem contDiff_bumpTest_smul_sub_uncurry :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry fun (p : ℝ × Rd d) (y : Rd d) => bumpTest 0 0 (p.1 • y - p.2)) :=
  (bumpTest (d := d) 0 0).contDiff.comp ((contDiff_fst.fst.smul contDiff_snd).sub contDiff_fst.snd)

theorem testAffinePull_bumpTest_apply {ε : ℝ} (hε : ε ≠ 0) (x y : Rd d) :
    testAffinePull ε 0 (bumpTest 0 x) y = bumpTest 0 0 (ε⁻¹ • y - x) := by
  rw [testAffinePull_apply hε, sub_zero, bumpTest_apply_sub]

/-- `(ε, x) ↦ ⟨g, ψ₀(ε⁻¹ · − x)⟩` is continuous on `ε > 0`. -/
theorem continuousOn_apply_testAffinePull_bumpTest (g : DistRd d) :
    ContinuousOn (fun p : ℝ × Rd d => g (testAffinePull p.1 0 (bumpTest 0 p.2))) {p | 0 < p.1} := by
  intro p₀ hp₀
  have hs0 : 0 < p₀.1 := hp₀
  set δ : ℝ := p₀.1 / 2 with hδ
  have hδ0 : 0 < δ := half_pos hs0
  let S := closedBall p₀ δ
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hS1 : ∀ p : S, δ ≤ (p : ℝ × Rd d).1 ∧ (p : ℝ × Rd d).1 ≤ p₀.1 + δ := by
    intro p
    have h := mem_closedBall.1 p.2
    have h1 : dist (p : ℝ × Rd d).1 p₀.1 ≤ δ := (le_max_left _ _).trans (Prod.dist_eq.symm.le.trans h)
    rw [Real.dist_eq, abs_le] at h1
    constructor <;> linarith
  have hS2 : ∀ p : S, ‖(p : ℝ × Rd d).2‖ ≤ ‖p₀.2‖ + δ := by
    intro p
    have h := mem_closedBall.1 p.2
    have h1 : dist (p : ℝ × Rd d).2 p₀.2 ≤ δ := (le_max_right _ _).trans (Prod.dist_eq.symm.le.trans h)
    have := norm_le_norm_add_norm_sub' (p : ℝ × Rd d).2 p₀.2
    rw [dist_eq_norm] at h1
    linarith
  set Rk : ℝ := (1 + ‖p₀.2‖ + δ) * (p₀.1 + δ) with hRk
  let K : Compacts (Rd d) := ⟨closedBall 0 Rk, isCompact_closedBall _ _⟩
  let Ψ : S → Rd d → ℝ := fun p y => bumpTest 0 0 ((p : ℝ × Rd d).1⁻¹ • y - (p : ℝ × Rd d).2)
  have hs : ∀ p : S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Ψ p) := fun p =>
    (bumpTest (d := d) 0 0).contDiff.comp ((contDiff_const_smul _).sub contDiff_const)
  have hK : ∀ p : S, ∀ y ∉ (K : Set (Rd d)), Ψ p y = 0 := by
    intro p y hy
    have hy' : Rk < ‖y‖ := by simpa [K] using hy
    obtain ⟨hp1, hp2⟩ := hS1 p
    have hpos : 0 < (p : ℝ × Rd d).1 := hδ0.trans_le hp1
    refine bumpTest_zero_eq_zero 0 ?_
    have hnorm : ‖((p : ℝ × Rd d).1)⁻¹ • y‖ = ((p : ℝ × Rd d).1)⁻¹ * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
    have h1 : ‖((p : ℝ × Rd d).1)⁻¹ • y‖ - ‖(p : ℝ × Rd d).2‖ ≤
        ‖((p : ℝ × Rd d).1)⁻¹ • y - (p : ℝ × Rd d).2‖ := norm_sub_norm_le _ _
    have h2 : (1 + ‖p₀.2‖ + δ) < ((p : ℝ × Rd d).1)⁻¹ * ‖y‖ := by
      rw [inv_mul_eq_div, lt_div_iff₀ hpos]
      calc (1 + ‖p₀.2‖ + δ) * (p : ℝ × Rd d).1 ≤ Rk := by
            rw [hRk]; exact mul_le_mul_of_nonneg_left hp2 (by positivity)
        _ < ‖y‖ := hy'
    have := hS2 p
    linarith
  have hD : ∀ i : ℕ, Continuous fun q : S × Rd d => iteratedFDeriv ℝ i (Ψ q.1) q.2 := by
    intro i
    have h := l2b_continuous_iteratedFDeriv_snd (contDiff_bumpTest_smul_sub_uncurry (d := d)) i
    have hinv : Continuous fun q : S × Rd d => ((q.1 : ℝ × Rd d).1)⁻¹ :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).inv₀ fun q =>
        (hδ0.trans_le (hS1 q.1).1).ne'
    have hm : Continuous fun q : S × Rd d =>
        ((((q.1 : ℝ × Rd d).1)⁻¹, (q.1 : ℝ × Rd d).2), q.2) :=
      (hinv.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd
    have key : (fun q : S × Rd d => iteratedFDeriv ℝ i (Ψ q.1) q.2) =
        (fun p : (ℝ × Rd d) × Rd d =>
          iteratedFDeriv ℝ i (fun y => bumpTest (d := d) 0 0 (p.1.1 • y - p.1.2)) p.2) ∘
        (fun q : S × Rd d => ((((q.1 : ℝ × Rd d).1)⁻¹, (q.1 : ℝ × Rd d).2), q.2)) := rfl
    rw [key]
    exact h.comp hm
  have hc := continuous_testFamK K Ψ hs hK hD
  have e : (fun p : S => testAffinePull (p : ℝ × Rd d).1 0 (bumpTest 0 (p : ℝ × Rd d).2)) =
      ofSuppRd K ∘ testFamK K Ψ hs hK := by
    funext p
    refine TestFunction.ext fun y => ?_
    show testAffinePull (p : ℝ × Rd d).1 0 (bumpTest 0 (p : ℝ × Rd d).2) y = Ψ p y
    rw [testAffinePull_bumpTest_apply (hδ0.trans_le (hS1 p).1).ne']
  have h1 : Continuous fun p : S => testAffinePull (p : ℝ × Rd d).1 0 (bumpTest 0 (p : ℝ × Rd d).2) := by
    rw [e]
    exact (ofSuppRd K).continuous.comp hc
  have h2 : Continuous fun p : S => g (testAffinePull (p : ℝ × Rd d).1 0 (bumpTest 0 (p : ℝ × Rd d).2)) :=
    (map_continuous g).comp h1
  exact ((continuousOn_iff_continuous_domRestrict.2 h2).continuousAt
    (closedBall_mem_nhds _ hδ0)).continuousWithinAt

/-- `⟨g, sphMol ε 0 R⟩ = ε^{-d} ∫ ⟨g, ψ₀(ε⁻¹ · − (R/ε) u)⟩ dσ(u)` (`ε > 0`). -/
theorem apply_sphMol_eq_integral (g : DistRd d) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    g (sphMol ε 0 R) =
      (ε ^ d)⁻¹ * ∫ u, g (testAffinePull ε 0 (bumpTest 0 ((R / ε) • u))) ∂(unitSphereProb d) := by
  have h := sphereAvgSeq_eq_apply_sphBump (g.comp (testAffinePull ε 0)) (R / ε) 0 0
  simp only [sphereAvgSeq, zero_add] at h
  rw [sphMol, map_smul, smul_eq_mul]
  congr 1
  exact h.symm

/-- **Continuity in the scale** (blueprint L6, proof of Lemma L6.4 (a)): `(ε, R) ↦ ⟨g, sphMol ε 0 R⟩` is continuous on
`ε > 0`, for every distribution `g`. -/
theorem continuousOn_apply_sphMol (g : DistRd d) :
    ContinuousOn (fun p : ℝ × ℝ => g (sphMol p.1 0 p.2)) {p | 0 < p.1} := by
  have hU : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  haveI : LocallyCompactSpace {p : ℝ × ℝ | 0 < p.1} := hU.locallyCompactSpace
  let G : {p : ℝ × ℝ | 0 < p.1} → Rd d → ℝ := fun p u =>
    g (testAffinePull (p : ℝ × ℝ).1 0 (bumpTest 0 (((p : ℝ × ℝ).2 / (p : ℝ × ℝ).1) • u)))
  have hm : Continuous fun q : {p : ℝ × ℝ | 0 < p.1} × Rd d =>
      (((q.1 : ℝ × ℝ).1, ((q.1 : ℝ × ℝ).2 / (q.1 : ℝ × ℝ).1) • q.2) : ℝ × Rd d) := by
    have h1 : Continuous fun q : {p : ℝ × ℝ | 0 < p.1} × Rd d => (q.1 : ℝ × ℝ).1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous fun q : {p : ℝ × ℝ | 0 < p.1} × Rd d => (q.1 : ℝ × ℝ).2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
    exact h1.prodMk ((h2.div h1 fun q => (q.1.2 : 0 < (q.1 : ℝ × ℝ).1).ne').smul continuous_snd)
  have hG : Continuous (Function.uncurry G) :=
    (continuousOn_apply_testAffinePull_bumpTest g).comp_continuous hm fun q => q.1.2
  have hint := continuous_integral_unitSphereProb hG
  rw [continuousOn_iff_continuous_restrict]
  have e : domRestrict {p : ℝ × ℝ | 0 < p.1} (fun p : ℝ × ℝ => g (sphMol p.1 0 p.2)) =
      fun p : {p : ℝ × ℝ | 0 < p.1} => (((p : ℝ × ℝ).1 ^ d)⁻¹) * ∫ u, G p u ∂(unitSphereProb d) := by
    funext p
    exact apply_sphMol_eq_integral g p.2 _
  rw [e]
  refine Continuous.mul ?_ hint
  exact ((continuous_fst.comp continuous_subtype_val).pow d).inv₀ fun p => pow_ne_zero _ (p.2 : 0 < (p : ℝ × ℝ).1).ne'

/-- The support of `sphMol ε 0 R`: the annulus `||y| − R| < ε`. -/
theorem sphMol_eq_zero_of_le {ε : ℝ} (hε : 0 < ε) {R : ℝ} (hR : 0 ≤ R) {y : Rd d} (hy : ε ≤ |‖y‖ - R|) :
    sphMol ε 0 R y = 0 := by
  rw [sphMol_apply hε.ne']
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
  have hb : bumpTest 0 0 (ε⁻¹ • (y - (0 + R • u))) = 0 := by
    refine bumpTest_zero_eq_zero 0 ?_
    rw [zero_add, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), inv_mul_eq_div, le_div_iff₀ hε, one_mul]
    calc ε ≤ |‖y‖ - R| := hy
      _ = |‖y‖ - ‖R • u‖| := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hR]
      _ ≤ ‖y - R • u‖ := abs_norm_sub_norm_le _ _
  rw [hb, mul_zero]
  rfl

/-- **Radial functions** (uniform in the radius): for `v` continuous on `(0, ∞)` with `x ↦ v(|x|)` locally integrable,
`⟨v(|·|), sphMol ε 0 R⟩ → v(R)` as `ε → 0`, uniformly for `R ∈ [a, b]`, `a > 0`. -/
theorem exists_abs_distOfFun_sphMol_sub_le (hd : 1 ≤ d) {v : ℝ → ℝ} (hc : ContinuousOn v (Ioi 0))
    (hL : LocallyIntegrable (fun x : Rd d => v ‖x‖) volume) {a b : ℝ} (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ → ∀ R ∈ Icc a b,
      |GMCTilings.distOfFun (fun x : Rd d => v ‖x‖) (sphMol ε 0 R) - v R| ≤ η := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hUC := (isCompact_Icc (a := a / 2) (b := b + a / 2)).uniformContinuousOn_of_continuous
    (hc.mono fun x hx => lt_of_lt_of_le ha2 hx.1)
  obtain ⟨δ₁, hδ₁, hδ⟩ := Metric.uniformContinuousOn_iff.1 hUC η hη
  refine ⟨min δ₁ (a / 2), lt_min hδ₁ ha2, fun ε hε hεδ R hR => ?_⟩
  have hεδ₁ : ε < δ₁ := hεδ.trans_le (min_le_left _ _)
  have hεa : ε < a / 2 := hεδ.trans_le (min_le_right _ _)
  set φ := sphMol ε 0 R with hφ
  have hφi : Integrable (fun x => φ x) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hint1 : Integrable (fun x => φ x * v ‖x‖) :=
    hL.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  have hint2 : Integrable (fun x => φ x * v R) := hφi.mul_const _
  have hvR : v R = ∫ x, φ x * v R := by rw [integral_mul_const, hφ, integral_sphMol hd hε, one_mul]
  rw [GMCTilings.distOfFun_apply hL, hvR, ← integral_sub hint1 hint2, ← Real.norm_eq_abs]
  calc ‖∫ x, (φ x * v ‖x‖ - φ x * v R)‖ ≤ ∫ x, η * φ x :=
        norm_integral_le_of_norm_le (hφi.const_mul η) (ae_of_all _ fun x => ?_)
    _ = η := by rw [integral_const_mul, hφ, integral_sphMol hd hε, mul_one]
  by_cases hx : ε ≤ |‖x‖ - R|
  · rw [hφ, sphMol_eq_zero_of_le hε (ha.le.trans hR.1) hx]
    simp
  · push Not at hx
    have hφ0 : 0 ≤ φ x := sphMol_nonneg hε _ _ _
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg hφ0, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hφ0
    rw [abs_lt] at hx
    have hxm : ‖x‖ ∈ Icc (a / 2) (b + a / 2) := ⟨by linarith [hR.1], by linarith [hR.2]⟩
    have hRm : R ∈ Icc (a / 2) (b + a / 2) := ⟨by linarith [hR.1], by linarith [hR.2]⟩
    have h := hδ _ hxm _ hRm (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq] at h
    exact h.le

end LBMHigherDim
