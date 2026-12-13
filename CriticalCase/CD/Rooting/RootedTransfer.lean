import CriticalCase.CD.Rooting.RootedField
import CriticalCase.Chaos.KilledPlug
import HigherDimLQGMetric.Field.Measurable

/-!
# Transfer of almost sure properties to the rooted field (PLAN-CD-ENDGAME step TR)

Source: CD l. 822–825 ("rooted topology"); plan `planning/PLAN-CD-ENDGAME.md` step TR (ruling CR28), normative statement
`planning/drafts/PLAN-CD-ENDGAME/Probe.lean` (`-- STEP TR`). Report: `planning/reports/P-CD-E-TR.md`.

* `measurable_rootedTriple`: the map `(x, q) ↦ (x, rootedBand P W x q, rootedField P W x q)` is jointly measurable, for
  every white noise and every `q` (no exceptional set). The density part goes through the `C(…)`-valued band path `bandE`,
  the parametric integral `rootFieldDens_eq_integral`, and Mathlib's `Distribution.ofFun_apply_eq_ite` (the set of
  parameters where the density is locally integrable is measurable, `measurableSet_locIntSetY`).
* `ae_ae_rooted_of_ae_of` (early start, rule D-6): step TR under FS's probe statement `FieldRootingStatement`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD.Rooting

open ConformalDimension ConformalDimension.Radial ConformalDimension.Graph HigherDimLQGMetric

variable {d : ℕ} [NeZero d]

/-! ## 1. The rooted density as a function of a topological parameter -/

/-- The parameter space: root, radial path, band path. -/
abbrev RootParam (d : ℕ) : Type := Rd d × C(ℝ≥0, ℝ) × C(ℝ × Rd d, ℝ)

/-- The shift path read off a parameter `y = (x, b, f)`: `ζ_s = γ_c s + b_{s⁺} − f(s, x)`. -/
def rootPathY (y : RootParam d) (s : ℝ) : ℝ :=
  Real.sqrt (2 * d) * s + y.2.1 s.toNNReal - y.2.2 (s, y.1)

/-- The rooted density read off a parameter. -/
def rootDensY (y : RootParam d) (z : Rd d) : ℝ :=
  CriticalCase.CD.Rooting.rootFieldDens y.1 (rootPathY y) z

omit [NeZero d] in
theorem continuous_rootPathY : Continuous fun r : RootParam d × ℝ => rootPathY r.1 r.2 := by
  unfold rootPathY
  refine (continuous_const.mul continuous_snd).add ?_ |>.sub ?_
  · exact continuous_eval.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
      (continuous_real_toNNReal.comp continuous_snd))
  · exact continuous_eval.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
      (continuous_snd.prodMk (continuous_fst.comp continuous_fst)))

omit [NeZero d] in
theorem measurable_sphD_uncurry : Measurable fun p : Rd d × ℝ => CriticalCase.CD.Rooting.sphD p.1 p.2 := by
  have hc : Continuous fun r : (Rd d × ℝ) × Rd d => CriticalCase.CD.Rooting.kDer (r.2 - r.1.1) r.1.2 :=
    CriticalCase.CD.Rooting.continuous_kDer.comp
      ((continuous_snd.sub (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst))
  exact (hc.measurable.stronglyMeasurable.integral_prod_right' (ν := unitSphereProb d)).measurable

omit [NeZero d] in
theorem measurable_rootDensY : Measurable fun r : RootParam d × Rd d => rootDensY r.1 r.2 := by
  have e : (fun r : RootParam d × Rd d => rootDensY r.1 r.2) = fun r =>
      -∫ s in Ioi (0 : ℝ), (CriticalCase.CD.Rooting.kDer (r.2 - r.1.1) s -
        CriticalCase.CD.Rooting.sphD r.1.1 s) * rootPathY r.1 s := by
    funext r
    exact CriticalCase.CD.Rooting.rootFieldDens_eq_integral _ _ _
  rw [e]
  have h1 : Measurable fun u : (RootParam d × Rd d) × ℝ => CriticalCase.CD.Rooting.kDer (u.1.2 - u.1.1.1) u.2 :=
    (CriticalCase.CD.Rooting.continuous_kDer.comp
      ((continuous_snd.comp continuous_fst |>.sub (continuous_fst.comp (continuous_fst.comp continuous_fst))).prodMk
        continuous_snd)).measurable
  have h2 : Measurable fun u : (RootParam d × Rd d) × ℝ => CriticalCase.CD.Rooting.sphD u.1.1.1 u.2 :=
    measurable_sphD_uncurry.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  have h3 : Measurable fun u : (RootParam d × Rd d) × ℝ => rootPathY u.1.1 u.2 :=
    (continuous_rootPathY.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).measurable
  have hg := ((h1.sub h2).mul h3).stronglyMeasurable
  exact (hg.integral_prod_right' (ν := (volume : Measure ℝ).restrict (Ioi 0))).measurable.neg

/-- The parameters at which the rooted density is locally integrable. -/
def locIntSetY (d : ℕ) [NeZero d] : Set (RootParam d) := {y | LocallyIntegrable (rootDensY y)}

omit [NeZero d] in
/-- Local integrability of a measurable function on `ℝ^d`, by countably many balls. -/
theorem locallyIntegrable_iff_lintegral_closedBall {f : Rd d → ℝ} (hf : Measurable f) :
    LocallyIntegrable f ↔ ∀ n : ℕ, ∫⁻ z in closedBall (0 : Rd d) n, ‖f z‖ₑ < ∞ := by
  constructor
  · intro h n
    exact (h.integrableOn_isCompact (isCompact_closedBall 0 n)).2
  · intro h
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : Rd d)
    obtain ⟨n, hn⟩ := exists_nat_ge r
    have hI : IntegrableOn f (closedBall (0 : Rd d) n) := ⟨hf.aestronglyMeasurable, h n⟩
    exact hI.mono_set (hr.trans (closedBall_subset_closedBall hn))

theorem locIntSetY_eq :
    locIntSetY d = ⋂ n : ℕ, {y | ∫⁻ z in closedBall (0 : Rd d) n, ‖rootDensY y z‖ₑ < ∞} := by
  refine Set.ext fun y => ?_
  have hmy : Measurable (rootDensY y) := Measurable.of_uncurry_left (f := rootDensY) measurable_rootDensY
  have h := locallyIntegrable_iff_lintegral_closedBall hmy
  rw [Set.mem_iInter]
  exact h

theorem measurableSet_locIntSetY : MeasurableSet (locIntSetY d) := by
  rw [locIntSetY_eq]
  refine MeasurableSet.iInter fun n => ?_
  have hm : Measurable fun r : RootParam d × Rd d => ‖rootDensY r.1 r.2‖ₑ := measurable_rootDensY.enorm
  exact measurableSet_lt (hm.lintegral_prod_right' (ν := (volume : Measure (Rd d)).restrict (closedBall 0 n)))
    measurable_const

/-- **Measurability of the rooted shift distribution** in the parameter. -/
theorem measurable_distOfFun_rootDensY :
    Measurable fun y : RootParam d => GMCTilings.distOfFun (rootDensY y) := by
  classical
  refine measurable_distOn_iff.2 fun φ => ?_
  have hint : Measurable fun y : RootParam d => ∫ z, φ z * rootDensY y z := by
    have hφ : Measurable fun r : RootParam d × Rd d => φ r.2 := (φ.continuous.comp continuous_snd).measurable
    exact ((hφ.mul measurable_rootDensY).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Rd d)))).measurable
  have e : (fun y : RootParam d => GMCTilings.distOfFun (rootDensY y) φ) =
      fun y => if y ∈ locIntSetY d then ∫ z, φ z * rootDensY y z else 0 := by
    funext y
    unfold GMCTilings.distOfFun
    rw [Distribution.ofFun_apply_eq_ite]
    simp only [locIntSetY, mem_ofPred_eq, TopologicalSpace.Opens.coe_top, locallyIntegrableOn_univ, smul_eq_mul]
    by_cases h : LocallyIntegrable (rootDensY y) <;> simp only [h, ite_true, ite_false]
  rw [e]
  exact Measurable.ite measurableSet_locIntSetY hint measurable_const

/-! ## 2. The rooted triple -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- The parameter of the rooted field at `(x, q)`. -/
def rootParamOf (P : Measure Ω) (W : WN d → Ω → ℝ) (r : Rd d × (Ω × C(ℝ≥0, ℝ))) : RootParam d :=
  (r.1, r.2.2, CriticalCase.Chaos.Rooting.bandE P W r.2.1)

omit [NeZero d] in
theorem measurable_rootParamOf (P : Measure Ω) (W : WN d → Ω → ℝ) : Measurable (rootParamOf P W) :=
  measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk
    ((CriticalCase.Chaos.Rooting.measurable_bandE P W).comp (measurable_fst.comp measurable_snd)))

theorem rootedField_eq (P : Measure Ω) (W : WN d → Ω → ℝ) (x : Rd d) (q : Ω × C(ℝ≥0, ℝ)) :
    rootedField P W x q = ConformalDimension.Chaos.hbar P W q.1 +
      GMCTilings.distOfFun (rootDensY (rootParamOf P W (x, q))) := rfl

omit [NeZero d] in
theorem rootedBand_eq (P : Measure Ω) (W : WN d → Ω → ℝ) (x : Rd d) (q : Ω × C(ℝ≥0, ℝ)) :
    rootedBand P W x q = CriticalCase.Chaos.Rooting.rootE (Real.sqrt (2 * d)) (rootParamOf P W (x, q)) := rfl

/-- **Joint measurability of the rooted triple** `(x, q) ↦ (x, rootedBand x q, rootedField x q)` (every `q`; the
measurability FS was asked to export, proved here directly). -/
theorem measurable_rootedTriple {P : Measure Ω} {W : WN d → Ω → ℝ} (hd : 2 ≤ d) (hW : IsWhiteNoise P W) :
    Measurable fun r : Rd d × (Ω × C(ℝ≥0, ℝ)) => (r.1, rootedBand P W r.1 r.2, rootedField P W r.1 r.2) := by
  have hT := measurable_rootParamOf (d := d) P W
  have e : (fun r : Rd d × (Ω × C(ℝ≥0, ℝ)) => (r.1, rootedBand P W r.1 r.2, rootedField P W r.1 r.2)) =
      fun r => (r.1, CriticalCase.Chaos.Rooting.rootE (Real.sqrt (2 * d)) (rootParamOf P W r),
        ConformalDimension.Chaos.hbar P W r.2.1 + GMCTilings.distOfFun (rootDensY (rootParamOf P W r))) := by
    funext r
    rw [rootedBand_eq, rootedField_eq]
  rw [e]
  have hB := (CriticalCase.Chaos.Rooting.measurable_rootE (d := d) (Real.sqrt (2 * d))).comp hT
  have hh : Measurable (ConformalDimension.Chaos.hbar P W) :=
    (ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW).1.measurable
  have hD := (measurable_distOfFun_rootDensY (d := d)).comp hT
  have hF := (hh.comp (measurable_fst.comp measurable_snd)).add hD
  exact measurable_fst.prodMk (hB.prodMk hF)

/-! ## 3. Step TR -/

/-- FS's probe statement (`lintegral_rooting_crit_field`, `planning/drafts/PLAN-CD-ENDGAME/Probe.lean`, `-- STEP FS`)
copied verbatim as a proposition, the probe's section variables `{d} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P} {W}`
bound in front. Early-start hypothesis (rule D-6); plug (checked in `planning/drafts/P-CD-E-TR/PlugCheck.lean`):
`by intro d _ Ω _ P W _ hd hW L hL Z hZm hZ Q hQ Ψ hΨ; exact lintegral_rooting_crit_field hd hW hL hZm hZ hQ hΨ`. -/
def FieldRootingStatement : Prop :=
  ∀ {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (_hd : 2 ≤ d) (_hW : IsWhiteNoise P W)
    {L : ℝ} (_hL : 0 < L) {Z : Ω → Measure (Rd d)} (_hZm : Measurable Z)
    (_hZ : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsBarrierLimit d (Real.sqrt (2 * d)) L
      (CriticalCase.Chaos.bandPathFun P W ω) (Z ω))
    {Q : Measure C(ℝ≥0, ℝ)} (_hQ : CriticalCase.Prob.IsQL L Q)
    {Ψ : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ≥0∞}
    (_hΨ : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => Ψ p.1 p.2.1 p.2.2),
    ∫⁻ ω, ∫⁻ x, Ψ x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
        (ConformalDimension.Chaos.hbar P W ω) ∂(Z ω) ∂P =
      ENNReal.ofReal L * ∫⁻ x, ∫⁻ q, Ψ x (rootedBand P W x q) (rootedField P W x q) ∂(P.prod Q)

variable {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Step TR** (CD l. 822–825, "rooted topology"), early-start form under FS (`FieldRootingStatement`). A property `E`
of (root, band field, field), measurable jointly, that holds almost surely at every point of the unrooted field holds,
for Lebesgue-a.e. root `x`, `P ⊗ Q_L`-almost surely for the field rooted at `x`. Statement otherwise verbatim from the
probe (`-- STEP TR`). -/
theorem ae_ae_rooted_of_ae_of (hFS : FieldRootingStatement) [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hW : IsWhiteNoise P W)
    {L : ℝ} (hL : 0 < L) {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q)
    {E : Rd d → (ℝ × Rd d → ℝ) → DistRd d → Prop}
    (hE : MeasurableSet {p : Rd d × (ℝ × Rd d → ℝ) × DistRd d | E p.1 p.2.1 p.2.2})
    (hEP : ∀ᵐ ω ∂P, ∀ x, E x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
      (ConformalDimension.Chaos.hbar P W ω)) :
    ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂(P.prod Q), E x (rootedBand P W x q) (rootedField P W x q) := by
  have := hQ.1
  have hγ : 0 < Real.sqrt (2 * d) :=
    Real.sqrt_pos.2 (mul_pos two_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))))
  have hγd : Real.sqrt (2 * d) ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
  obtain ⟨Z, hZB, hZ, -⟩ := CriticalCase.Chaos.exists_barrierLimit hd hγ hγd hW hL
  have hZm : Measurable Z := Measure.measurable_of_measurable_coe _ hZB
  set S : Set (Rd d × (ℝ × Rd d → ℝ) × DistRd d) := {p | E p.1 p.2.1 p.2.2} with hSdef
  set Ψ : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ≥0∞ := fun x f h => Sᶜ.indicator 1 (x, f, h) with hΨdef
  have hΨ : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => Ψ p.1 p.2.1 p.2.2 :=
    measurable_one.indicator hE.compl
  have hR := hFS hd hW hL hZm hZ hQ hΨ
  have hL0 : ∫⁻ ω, ∫⁻ x, Ψ x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
      (ConformalDimension.Chaos.hbar P W ω) ∂(Z ω) ∂P = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hEP] with ω hω
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    have hmem : (x, (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω),
        ConformalDimension.Chaos.hbar P W ω) ∉ Sᶜ := fun h => h (hω x)
    simp only [Ψ, Set.indicator_of_notMem hmem]
  rw [hL0, eq_comm, mul_eq_zero, ENNReal.ofReal_eq_zero] at hR
  have hR' := hR.resolve_left (not_le.2 hL)
  set g : Rd d → Ω × C(ℝ≥0, ℝ) → ℝ≥0∞ := fun x q => Ψ x (rootedBand P W x q) (rootedField P W x q) with hgdef
  have hgm : Measurable fun r : Rd d × (Ω × C(ℝ≥0, ℝ)) => g r.1 r.2 := hΨ.comp (measurable_rootedTriple hd hW)
  have hgx : ∀ x, Measurable (g x) := fun x => hgm.comp (measurable_const.prodMk measurable_id)
  have hmx : Measurable fun x => ∫⁻ q, g x q ∂(P.prod Q) := hgm.lintegral_prod_right'
  rw [lintegral_eq_zero_iff hmx] at hR'
  filter_upwards [hR'] with x hx
  rw [Pi.zero_apply, lintegral_eq_zero_iff (hgx x)] at hx
  filter_upwards [hx] with q hq
  by_contra hne
  have hmem : (x, rootedBand P W x q, rootedField P W x q) ∈ Sᶜ := hne
  have h1 : g x q = 1 := by simp only [g, Ψ, Set.indicator_of_mem hmem, Pi.one_apply]
  rw [Pi.zero_apply] at hq
  exact one_ne_zero (h1.symm.trans hq)

end CriticalCase.CD.Rooting
