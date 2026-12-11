import MinkowskiContent.Field.Coupling
import HigherDimLQGMetric.Metric.WeylAxioms
import HigherDimLQGMetric.Sharp.ScaledMetric
import ConformalDimension.Covariant.Construction
import GMCTilings.GMC.Moll

/-!
# Exact scaling of fine metrics (3.4) and the a.e.-translation identities (blueprint A §A3.5, §A2.3)

Source: [MC] §3, (3.4), and §13 ((13.4) is used "for a.e. x"); blueprint `blueprint/A.md` §A3.5 and §A2.3.

Let `D` be a strong exponential metric at `(ξ, Q)` (`IsStrongExpMetric d ξ Q D`).

* `ae_affine_eq_smul` (axiom (IV) + constants): for an LGF-plus-continuous field `g`, `r > 0`, `z`: a.s.
  `D_g(r · + z, r · + z) = e^{ξ Q log r} D_{g(r · + z)}` as continuous metrics.
* **(3.4)** `ae_affine_fineX_eq`: a.s. `D_{X^{<r}}(r · + z, r · + z) = e^{-ξ Q t} D_{X'_{t,z}}` (`r = e^{-t}`);
  `ae_internal_fineX_eq`: the same for all internal metrics,
  `D^{z + rU}_{X^{<r}}(z + r u, z + r v) = e^{-ξ Q t} D^U_{X'_{t,z}}(u, v)`;
  `map_affine_fineX`: `law(D_{X^{<r}}(r · + z, r · + z)) = law(e^{-ξ Q t} D_X)` on `ContMetric d` (`t ≥ 0`).
* **(A2.3)** `ae_ae_affine_eq_smul`: a.s., for Lebesgue-a.e. `z`, `D_g(r · + z, r · + z) = e^{ξ Q log r} D_{g(r · + z)}`
  (one null set in `ω`; Tonelli on the measurable set of good `(ω, z)`); `ae_ae_affine_fineX_eq` (fine fields) and
  `ae_forall_ae_affine_fineX_eq` (countably many scales at once).
* Weyl relations: `ae_weylScale_fineX` (a.s., for every `g`, `D_{X+g} = e^{ξ(X_t + g)} · D_{X^{<e^{-t}}}`) and
  `ae_weylScale_hbar` (a.s. `D_{h̄} = e^{ξ F} · D_X`).
* `measurable_affineComp_uncurry`: `(z, h) ↦ h(r · + z)` is jointly measurable.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd TestRd ofCont addFun addConst affineComp testAffinePull ContMetric
  IsStrongExpMetric IsLGFPlusCont weylScale)

namespace MinkowskiContent.Field

variable {d : ℕ} {ξ Q : ℝ} {D : DistRd d → ContMetric d}

/-! ## Preliminaries -/

/-- `C D` depends only on the value of `C`. -/
theorem contMetric_smul_congr (D₀ : ContMetric d) {C C' : ℝ} (hC : 0 < C) (hC' : 0 < C')
    (h : C = C') : D₀.smul C hC = D₀.smul C' hC' := by
  subst h; rfl

/-- `D(r · + z, r · + z)` depends only on the value of `r`. -/
theorem contMetric_affine_congr (D₀ : ContMetric d) {r r' : ℝ} (hr : r ≠ 0) (hr' : r' ≠ 0) (h : r = r')
    (z : Rd d) : D₀.affine r hr z = D₀.affine r' hr' z := by
  subst h; rfl

theorem contMetric_smul_one (D₀ : ContMetric d) (h : (0 : ℝ) < 1) : D₀.smul 1 h = D₀ :=
  Subtype.ext (ContinuousMap.ext fun p => by
    change 1 * D₀.1 p = D₀.1 p
    rw [one_mul])

/-- `(z, h) ↦ h(r · + z)` is jointly measurable (`r > 0`). -/
theorem measurable_affineComp_uncurry {r : ℝ} (hr : 0 < r) :
    Measurable fun q : Rd d × DistRd d => affineComp r q.1 q.2 := by
  refine HigherDimLQGMetric.measurable_distOn_iff.2 fun φ => ?_
  simp_rw [HigherDimLQGMetric.affineComp_apply]
  refine measurable_const.mul ?_
  have hu : Measurable (Function.uncurry fun (z : Rd d) (g : DistRd d) => g (testAffinePull r z φ)) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun g => ?_)
      fun z => HigherDimLQGMetric.measurable_distOn_apply _
    have hc := GMCTilings.continuousOn_testAffinePull (d := d) φ
    have hcont : Continuous fun z : Rd d => testAffinePull r z φ :=
      hc.comp_continuous (f := fun z : Rd d => (r, z)) (by fun_prop) fun z => ⟨hr, trivial⟩
    exact (map_continuous g).comp hcont
  exact hu

/-- The image of an open set under `u ↦ c u + z` (`c ≠ 0`) is open. -/
theorem isOpen_image_affine {c : ℝ} (hc : c ≠ 0) (z : Rd d) {V : Set (Rd d)} (hV : IsOpen V) :
    IsOpen ((fun u => c • u + z) '' V) := by
  have e : (fun u => c • u + z) '' V = (fun x => c⁻¹ • (x - z)) ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa [smul_smul, hc] using hu
    · intro hx
      exact ⟨c⁻¹ • (x - z), hx, by simp [smul_smul, hc]⟩
  rw [e]
  exact hV.preimage (by fun_prop)

/-- `D ↦ C D` is measurable on `ContMetric d`. -/
theorem measurable_contMetric_smul {C : ℝ} (hC : 0 < C) :
    Measurable fun D₀ : ContMetric d => D₀.smul C hC :=
  ConformalDimension.Covariant.measurable_contMetric_iff.2 fun p =>
    measurable_const.mul ((ContinuousMap.measurable_eval p).comp measurable_subtype_coe)

/-! ## Axiom (IV) at a fixed point -/

section Fixed

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Axiom (IV) with constants**: for an LGF-plus-continuous `g`, `r > 0` and `z`, a.s.
`D_g(r · + z, r · + z) = e^{ξ Q log r} D_{g(r · + z)}`. -/
theorem ae_affine_eq_smul (hD : IsStrongExpMetric d ξ Q D) {g : Ω → DistRd d}
    (hg : IsLGFPlusCont g P) {r : ℝ} (hr : 0 < r) (z : Rd d) :
    ∀ᵐ ω ∂P, (D (g ω)).affine r hr.ne' z =
      (D (affineComp r z (g ω))).smul (Real.exp (ξ * (Q * Real.log r))) (Real.exp_pos _) := by
  filter_upwards [hD.coord P g hg r hr z,
    hD.ae_apply_addFun_const (isLGFPlusCont_affineComp hg hr z)] with ω h1 h2
  refine Subtype.ext (ContinuousMap.ext fun p => ?_)
  obtain ⟨u, v⟩ := p
  change (D (g ω)).1 (r • u + z, r • v + z) =
    Real.exp (ξ * (Q * Real.log r)) * (D (affineComp r z (g ω))).1 (u, v)
  rw [h1 u v, HigherDimLQGMetric.addConst, h2]

end Fixed

/-! ## (3.4): exact scaling of the fine metrics -/

section Fine

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **(3.4)**: a.s. `D_{X^{<r}}(r · + z, r · + z) = e^{-ξ Q t} D_{X'_{t,z}}` as continuous metrics (`r = e^{-t}`). -/
theorem ae_affine_fineX_eq [NeZero d] (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W)
    (t : ℝ) (z : Rd d) :
    ∀ᵐ ω ∂P, (D (fineX P W t ω)).affine (Real.exp (-t)) (Real.exp_pos (-t)).ne' z =
      (D (fineShift P W t z ω)).smul (Real.exp (-(ξ * Q * t))) (Real.exp_pos _) := by
  have := hW.isProbabilityMeasure
  filter_upwards [ae_affine_eq_smul hD (isLGFPlusCont_fineX hW t) (Real.exp_pos (-t)) z] with ω hω
  rw [hω]
  exact contMetric_smul_congr _ _ _ (by rw [Real.log_exp]; ring_nf)

/-- **(3.4) for internal metrics**: a.s., for every `U`, `u`, `v`,
`D^{z + rU}_{X^{<r}}(z + r u, z + r v) = e^{-ξ Q t} D^U_{X'_{t,z}}(u, v)` (`r = e^{-t}`). -/
theorem ae_internal_fineX_eq [NeZero d] (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W)
    (t : ℝ) (z : Rd d) :
    ∀ᵐ ω ∂P, ∀ (U : Set (Rd d)) (u v : Rd d),
      (D (fineX P W t ω)).internal ((fun x => Real.exp (-t) • x + z) '' U)
          (Real.exp (-t) • u + z) (Real.exp (-t) • v + z) =
        ENNReal.ofReal (Real.exp (-(ξ * Q * t))) * (D (fineShift P W t z ω)).internal U u v := by
  filter_upwards [ae_affine_fineX_eq hD hW t z] with ω hω U u v
  rw [← HigherDimLQGMetric.ContMetric.internal_affine (Real.exp_pos (-t)).ne', hω,
    HigherDimLQGMetric.ContMetric.internal_smul]

/-- **(3.4), law form**: for `t ≥ 0`, `D_{X^{<r}}(r · + z, r · + z)` has the law of `e^{-ξ Q t} D_X` on
`ContMetric d` (`r = e^{-t}`). -/
theorem map_affine_fineX [NeZero d] (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {t : ℝ}
    (ht : 0 ≤ t) (z : Rd d) :
    P.map (fun ω => (D (fineX P W t ω)).affine (Real.exp (-t)) (Real.exp_pos (-t)).ne' z) =
      P.map (fun ω => (D (fieldX P W ω)).smul (Real.exp (-(ξ * Q * t))) (Real.exp_pos _)) := by
  have hG : Measurable fun k : DistRd d => (D k).smul (Real.exp (-(ξ * Q * t))) (Real.exp_pos _) :=
    (measurable_contMetric_smul (Real.exp_pos (-(ξ * Q * t)))).comp hD.measurable
  rw [Measure.map_congr (ae_affine_fineX_eq hD hW t z)]
  have e1 : (fun ω => (D (fineShift P W t z ω)).smul (Real.exp (-(ξ * Q * t))) (Real.exp_pos _)) =
      (fun k : DistRd d => (D k).smul (Real.exp (-(ξ * Q * t))) (Real.exp_pos _)) ∘
        fineShift P W t z := rfl
  have e2 : (fun ω => (D (fieldX P W ω)).smul (Real.exp (-(ξ * Q * t))) (Real.exp_pos _)) =
      (fun k : DistRd d => (D k).smul (Real.exp (-(ξ * Q * t))) (Real.exp_pos _)) ∘ fieldX P W := rfl
  rw [e1, e2, ← Measure.map_map hG (measurable_fineShift hW t z),
    ← Measure.map_map hG (measurable_fieldX hW), map_fineShift hW ht z]

/-- **Stationarity of the metric** (part B's interface I-A1(a)): `D_X(· + z, · + z)` has the law of `D_X` on
`ContMetric d`. -/
theorem map_affine_fieldX [NeZero d] (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W)
    (z : Rd d) :
    P.map (fun ω => (D (fieldX P W ω)).affine 1 one_ne_zero z) = P.map (fun ω => D (fieldX P W ω)) := by
  have h := map_affine_fineX hD hW le_rfl z
  have e1 : (fun ω => (D (fineX P W 0 ω)).affine (Real.exp (-0)) (Real.exp_pos (-0)).ne' z) =
      fun ω => (D (fieldX P W ω)).affine 1 one_ne_zero z := by
    funext ω
    rw [fineX_zero]
    exact contMetric_affine_congr _ _ _ (by rw [neg_zero, Real.exp_zero]) z
  have e2 : (fun ω => (D (fieldX P W ω)).smul (Real.exp (-(ξ * Q * 0))) (Real.exp_pos _)) =
      fun ω => D (fieldX P W ω) := by
    funext ω
    rw [contMetric_smul_congr _ _ one_pos (by rw [mul_zero, neg_zero, Real.exp_zero]),
      contMetric_smul_one]
  rwa [e1, e2] at h

/-- **Weyl relation of the fine fields**: a.s., for every continuous `g`,
`D_{X+g} = e^{ξ (X_t + g)} · D_{X^{<e^{-t}}}`. -/
theorem ae_weylScale_fineX [NeZero d] (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W)
    (t : ℝ) :
    ∀ᵐ ω ∂P, ∀ (g : C(Rd d, ℝ)) (x y : Rd d),
      weylScale ξ (coarseC P W t ω + g) (D (fineX P W t ω)) x y =
        ENNReal.ofReal ((D (addFun (fieldX P W ω) g)).1 (x, y)) := by
  have := hW.isProbabilityMeasure
  filter_upwards [hD.weyl P (fineX P W t) (isLGFPlusCont_fineX hW t)] with ω hω g x y
  rw [hω, addFun, addFun, HigherDimLQGMetric.ofCont_add, fieldX_eq_addFun t ω, addFun, add_assoc]

/-- **Scale recursion for internal metrics** (part B's interface I-A1(b)): a.s., for every continuous `g`, open `V`,
and `a ≤ ξ (X_t + g) ≤ b` on `z + rV` (`r = e^{-t}`), for all `u, v`:
`e^a e^{-ξ Q t} D^V_{X'_{t,z}}(u, v) ≤ D^{z+rV}_{X+g}(z + r u, z + r v) ≤ e^b e^{-ξ Q t} D^V_{X'_{t,z}}(u, v)`. -/
theorem ae_internal_scale_recursion [NeZero d] (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) (t : ℝ) (z : Rd d) :
    ∀ᵐ ω ∂P, ∀ (g : C(Rd d, ℝ)) (V : Set (Rd d)), IsOpen V → ∀ a b : ℝ,
      (∀ x ∈ (fun u => Real.exp (-t) • u + z) '' V,
        a ≤ ξ * (ConformalDimension.Chaos.bandField P W t x ω + g x)) →
      (∀ x ∈ (fun u => Real.exp (-t) • u + z) '' V,
        ξ * (ConformalDimension.Chaos.bandField P W t x ω + g x) ≤ b) →
      ∀ u v : Rd d,
        ENNReal.ofReal (Real.exp a) * (ENNReal.ofReal (Real.exp (-(ξ * Q * t))) *
            (D (fineShift P W t z ω)).internal V u v) ≤
          (D (addFun (fieldX P W ω) g)).internal ((fun u => Real.exp (-t) • u + z) '' V)
            (Real.exp (-t) • u + z) (Real.exp (-t) • v + z) ∧
        (D (addFun (fieldX P W ω) g)).internal ((fun u => Real.exp (-t) • u + z) '' V)
            (Real.exp (-t) • u + z) (Real.exp (-t) • v + z) ≤
          ENNReal.ofReal (Real.exp b) * (ENNReal.ofReal (Real.exp (-(ξ * Q * t))) *
            (D (fineShift P W t z ω)).internal V u v) := by
  filter_upwards [ae_weylScale_fineX hD hW t, ae_internal_fineX_eq hD hW t z] with ω hw hi
    g V hV a b ha hb u v
  have hU := isOpen_image_affine (Real.exp_pos (-t)).ne' z hV
  have h := HigherDimLQGMetric.internal_mem_Icc_of_le (D (addFun (fieldX P W ω) g))
    (fun x y => (hw g x y).symm) hU (f := coarseC P W t ω + g) (a := a) (b := b)
    (fun x hx => by simpa only [ContinuousMap.add_apply, coarseC_apply] using ha x hx)
    (fun x hx => by simpa only [ContinuousMap.add_apply, coarseC_apply] using hb x hx)
    (Real.exp (-t) • u + z) (Real.exp (-t) • v + z)
  rw [hi V u v] at h
  exact h

/-- **Joint measurability of the rescaled fine field** in `(z, ω)`. -/
theorem measurable_fineShift_uncurry [NeZero d] (hW : IsWhiteNoise P W) (t : ℝ) :
    Measurable fun q : Rd d × Ω => fineShift P W t q.1 q.2 :=
  (measurable_affineComp_uncurry (Real.exp_pos (-t))).comp
    (measurable_fst.prodMk ((measurable_fineX hW t).comp measurable_snd))

/-- **Axioms for `X + g`** (part B's interface I-A8): a.s., simultaneously for every continuous `g`,
`D_{X+g} = e^{ξ g} · D_X`. -/
theorem ae_weylScale_fieldX [NeZero d] (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, ∀ (g : C(Rd d, ℝ)) (x y : Rd d),
      weylScale ξ g (D (fieldX P W ω)) x y = ENNReal.ofReal ((D (addFun (fieldX P W ω) g)).1 (x, y)) := by
  have := hW.isProbabilityMeasure
  exact hD.weyl P (fieldX P W) (isLGFPlusCont_fieldX hW)

/-- `D_X` and `D_{X^{<e^{-t}}}` are a.s. length metrics. -/
theorem ae_isLength_fineX [NeZero d] (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (t : ℝ) :
    ∀ᵐ ω ∂P, (D (fineX P W t ω)).IsLength := by
  have := hW.isProbabilityMeasure
  exact hD.length P (fineX P W t) (isLGFPlusCont_fineX hW t)

theorem ae_isLength_fieldX [NeZero d] (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, (D (fieldX P W ω)).IsLength := by
  have := hW.isProbabilityMeasure
  exact hD.length P (fieldX P W) (isLGFPlusCont_fieldX hW)

/-- **Weyl relation of the coupling**: a.s. `D_{h̄} = e^{ξ F} · D_X`. -/
theorem ae_weylScale_hbar [NeZero d] (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, ∀ x y : Rd d, weylScale ξ (couplingF P W ω) (D (fieldX P W ω)) x y =
      ENNReal.ofReal ((D (ConformalDimension.Chaos.hbar P W ω)).1 (x, y)) := by
  have := hW.isProbabilityMeasure
  filter_upwards [hD.weyl P (fieldX P W) (isLGFPlusCont_fieldX hW)] with ω hω x y
  rw [hω, hbar_eq_addFun]

end Fine

/-! ## (A2.3): a.e. translations on one event -/

section AeTranslation

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **(A2.3)**: for an LGF-plus-continuous `g` and `r > 0`: a.s., for Lebesgue-a.e. `z`,
`D_g(r · + z, r · + z) = e^{ξ Q log r} D_{g(r · + z)}`. -/
theorem ae_ae_affine_eq_smul (hD : IsStrongExpMetric d ξ Q D) {g : Ω → DistRd d}
    (hg : IsLGFPlusCont g P) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure (Rd d)), (D (g ω)).affine r hr.ne' z =
      (D (affineComp r z (g ω))).smul (Real.exp (ξ * (Q * Real.log r))) (Real.exp_pos _) := by
  have hgm := hg.measurable
  have hF₁ : Measurable fun q : Ω × Rd d => (D (g q.1)).affine r hr.ne' q.2 := by
    refine ConformalDimension.Covariant.measurable_contMetric_iff.2 fun p => ?_
    have hm : Measurable fun q : Ω × Rd d =>
        ((D (g q.1)), ((r • p.1 + q.2, r • p.2 + q.2) : Rd d × Rd d)) :=
      (hD.measurable.comp (hgm.comp measurable_fst)).prodMk
        ((measurable_const.add measurable_snd).prodMk (measurable_const.add measurable_snd))
    exact ConformalDimension.Covariant.measurable_contMetric_eval.comp hm
  have hF₂ : Measurable fun q : Ω × Rd d =>
      (D (affineComp r q.2 (g q.1))).smul (Real.exp (ξ * (Q * Real.log r))) (Real.exp_pos _) :=
    (measurable_contMetric_smul (Real.exp_pos (ξ * (Q * Real.log r)))).comp (hD.measurable.comp
      ((measurable_affineComp_uncurry hr).comp (measurable_snd.prodMk (hgm.comp measurable_fst))))
  have hS : MeasurableSet {q : Ω × Rd d | (D (g q.1)).affine r hr.ne' q.2 =
      (D (affineComp r q.2 (g q.1))).smul (Real.exp (ξ * (Q * Real.log r))) (Real.exp_pos _)} :=
    measurableSet_eq_fun hF₁ hF₂
  exact (Measure.ae_ae_comm hS).2 (ae_of_all _ fun z => ae_affine_eq_smul hD hg hr z)

variable {W : WN d → Ω → ℝ}

/-- **(A2.3) for the fine fields**: a.s., for Lebesgue-a.e. `z`,
`D_{X^{<r}}(r · + z, r · + z) = e^{-ξ Q t} D_{X'_{t,z}}` (`r = e^{-t}`). -/
theorem ae_ae_affine_fineX_eq [NeZero d] (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W)
    (t : ℝ) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure (Rd d)),
      (D (fineX P W t ω)).affine (Real.exp (-t)) (Real.exp_pos (-t)).ne' z =
        (D (fineShift P W t z ω)).smul (Real.exp (-(ξ * Q * t))) (Real.exp_pos _) := by
  filter_upwards [ae_ae_affine_eq_smul hD (isLGFPlusCont_fineX hW t) (Real.exp_pos (-t))] with ω hω
  filter_upwards [hω] with z hz
  rw [hz]
  exact contMetric_smul_congr _ _ _ (by rw [Real.log_exp]; ring_nf)

/-- **(A2.3), countably many scales on one event**: a.s., for every `n` and Lebesgue-a.e. `z`, the identity of
`ae_ae_affine_fineX_eq` holds at `t = ts n`. -/
theorem ae_forall_ae_affine_fineX_eq [NeZero d] (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) (ts : ℕ → ℝ) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ᵐ z ∂(volume : Measure (Rd d)),
      (D (fineX P W (ts n) ω)).affine (Real.exp (-ts n)) (Real.exp_pos (-ts n)).ne' z =
        (D (fineShift P W (ts n) z ω)).smul (Real.exp (-(ξ * Q * ts n))) (Real.exp_pos _) :=
  ae_all_iff.2 fun n => ae_ae_affine_fineX_eq hD hW (ts n)

end AeTranslation

end MinkowskiContent.Field
