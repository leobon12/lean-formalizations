import PositiveQMetric.Bridges.IndepMixedTest
import PositiveQMetric.Interfaces.TransferInputs
import PositiveQMetric.Interfaces.I11CanonicalRigidity
import PositiveQMetric.S14.BridgedReplica
import PositiveQMetric.S14.B_Scaling
import PositiveQMetric.S14.MeshAssemblyBase
import PositiveQMetric.Field.AnnularBlock
import HigherDimLQGMetric.Events.Locality

/-!
# INDEP-1: locality of mixed success modulo constants (E-24's sandwich, `0 < A`)

For a pair of canonical `PreStrong` rules `(D, E)`, every coefficient pair `(ε, A)` with `0 < A`,
centre `z` and level `m`, there is an event `F` measurable for the field restricted to the
Euclidean annulus `ann z (r/4) (b r)` (`r = 2^{-m}`, `b = 3√d + 1`) **modulo constants**, with

* `¬ MixedSuccess(ε, A) → h ∈ F` a.s., and
* `h ∈ F → ¬ MixedSuccess(ε/2, A/2)` a.s.

(`mixedLocalTest_pos`). The construction, for `O = workingAnnulus z r`:

1. **The field modulo constants.** `g h = h − h_r(z)` (sphere average). Its restriction to `O`
   has a version `G` measurable for the mean-zero pairings in the annulus
   (`HigherDimLQGMetric.exists_measurable_recentered_restrict`), and `g` is an LGF plus a
   continuous function, so each rule's locality (`PreStrong.locality`) gives a measurable code
   of the internal metric of `D (g h)` on `O` from `restrictTo O (g h)`.
2. **The rational array** of that code (`codeArr`) decodes, through S12's rational envelope
   (Proposition 12.11 / (12.6), for canonical rules: `IndepCanonicalGeometry`, from
   `XferS11Inputs`), to `κ · internal_O(D h)` with `κ = e^{-ξ h_r(z)}` (Weyl's rule for the
   constant, `ae_rule_addConst`): `ae_arrIdent`.
3. **The test** `MixedTest` of the pair of arrays is invariant under `κ`; its failure set is
   universally measurable, so it has a measurable version along the code map
   (`S14.allArm_success_local_version`); (I') and (S') of `IndepMixedTest` give the sandwich.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.Bridges

open Assembly S14 Interfaces

/-! ### Canonical geometry (Proposition 12.7, Lemma 12.10) -/

/-- **Named input (canonical geometry).** Bounded balls, germ access and local intrinsic rational
density for every canonical rule, `normLGFLaw`-a.e. (Proposition 12.7, Lemma 12.10 on every
realization, transferred by the projection). Discharged from `XferS11Inputs` by
`indepCanonicalGeometry_of_xfer`. -/
def IndepCanonicalGeometry (p : Parameters) : Prop :=
  ∀ D : Rule p, Canonical p D → ∀ᵐ h ∂i11Law p,
    MetricBallsBoundedInput (D h).toExtMetric ∧ BoundedPathGermAccessInput (D h).toExtMetric ∧
      LocalIntrinsicRationalDensityInput (D h).toExtMetric

theorem indepCanonicalGeometry_of_xfer {p : Parameters} (H : XferS11Inputs p) :
    IndepCanonicalGeometry p := fun D hD => by
  filter_upwards [I13CanonicalBoundedBallsInput_holds H D hD, xfer_ae_boundedPathGermAccess H hD,
    xfer_ae_localIntrinsicRationalDensity H hD] with h h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-! ### Weyl's rule for a random constant -/

/-- **Weyl's rule for a constant**, on the pinned law: `D (h + c) = e^{ξ c} D h` for every
measurable or non-measurable choice of the constant `c h`. -/
theorem ae_rule_addConst {p : Parameters} {D : Rule p} (hD : PreStrong p D)
    (c : Distribution p.d → ℝ) :
    ∀ᵐ h ∂i11Law p, ∀ x y : Space p.d,
      D (HigherDimLQGMetric.addConst h (c h)) (x, y) =
        ENNReal.ofReal (Real.exp (p.ξ.1 * c h)) * D h (x, y) := by
  have hid := (i11_isNormalizedLGF_id p).1.isLGFPlusCont
  filter_upwards [hD.weyl (i11Law p) id hid, hD.length (i11Law p) id hid] with h hw hl x y
  have h1 := hw (ContinuousMap.const (Space p.d) (c h)) x y
  rw [HigherDimLQGMetric.addFun_const] at h1
  change D (HigherDimLQGMetric.addConst h (c h)) (x, y) =
    (D h).toExtMetric.weightedDistOn (fun _ => Real.exp (p.ξ.1 * c h)) univ (x, y) at h1
  rw [h1, (D h).toExtMetric.weightedDistOn_const univ (Real.exp_pos _) ⟨x, mem_univ _⟩
    ⟨y, mem_univ _⟩, (D h).toExtMetric.internal_univ hl]
  rfl

/-! ### Rational arrays of a local code -/

open Classical in
/-- The rational array of a local code on `U` (`⊤` off `U`). -/
def codeArr {d : ℕ} {U : TopologicalSpace.Opens (Space d)}
    (F : HigherDimLQGMetric.DistOn U → (U × U → ℝ≥0∞)) (s : HigherDimLQGMetric.DistOn U) :
    RatArr d := fun pq =>
  if hp : HigherDimLFPP.ratPt pq.1 ∈ (U : Set (Space d)) then
    if hq : HigherDimLFPP.ratPt pq.2 ∈ (U : Set (Space d)) then F s (⟨_, hp⟩, ⟨_, hq⟩) else ⊤
  else ⊤

theorem measurable_codeArr {d : ℕ} {U : TopologicalSpace.Opens (Space d)}
    {F : HigherDimLQGMetric.DistOn U → (U × U → ℝ≥0∞)} (hF : Measurable F) :
    Measurable (codeArr F) := by
  refine measurable_pi_iff.mpr fun pq => ?_
  by_cases hp : HigherDimLFPP.ratPt pq.1 ∈ (U : Set (Space d))
  · by_cases hq : HigherDimLFPP.ratPt pq.2 ∈ (U : Set (Space d))
    · have e : (fun s => codeArr F s pq) = fun s => F s (⟨_, hp⟩, ⟨_, hq⟩) :=
        funext fun s => by simp [codeArr, hp, hq]
      rw [e]
      exact (measurable_pi_apply _).comp hF
    · have e : (fun s => codeArr F s pq) = fun _ => ⊤ :=
        funext fun s => by simp [codeArr, hp, hq]
      rw [e]
      exact measurable_const
  · have e : (fun s => codeArr F s pq) = fun _ => ⊤ :=
      funext fun s => by simp [codeArr, hp]
    rw [e]
    exact measurable_const

/-! ### The working annulus on `Space d` -/

theorem isOpen_workingAnnulus {d : ℕ} (z : Fin d → ℝ) (r : ℝ) :
    IsOpen (workingAnnulus z r) :=
  (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
    (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)

theorem isOpen_coordImage {d : ℕ} {O : Set (Fin d → ℝ)} (hO : IsOpen O) :
    IsOpen (coordEquiv d '' O) := by
  have e : coordEquiv d '' O = (WithLp.ofLp : Space d → (Fin d → ℝ)) ⁻¹' O := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hu
      exact ⟨WithLp.ofLp u, hu, rfl⟩
  rw [e]
  exact hO.preimage (PiLp.continuous_ofLp 2 _)

/-- The working annulus as an open set of `Space d`. -/
def workOpen {d : ℕ} (z : Fin d → ℝ) (r : ℝ) : TopologicalSpace.Opens (Space d) :=
  ⟨coordEquiv d '' workingAnnulus z r, isOpen_coordImage (isOpen_workingAnnulus z r)⟩

/-- The outer constant of the annulus. -/
def mlB (d : ℕ) : ℝ := 3 * Real.sqrt d + 2

theorem mlB_gt (d : ℕ) : (1 / 4 : ℝ) < mlB d := by
  unfold mlB
  have := Real.sqrt_nonneg (d : ℝ)
  linarith

/-- The (Euclidean) field annulus of `(z, r)`. -/
def fieldAnn {d : ℕ} (z : Fin d → ℝ) (r : ℝ) : TopologicalSpace.Opens (Space d) :=
  ⟨HigherDimLQGMetric.ann (WithLp.toLp 2 z) (1 / 4 * r) (mlB d * r),
    HigherDimLQGMetric.isOpen_ann _ _ _⟩

theorem workOpen_le_fieldAnn {d : ℕ} (z : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    workOpen z r ≤ fieldAnn z r := by
  rintro u ⟨x, ⟨hx1, hx2⟩, rfl⟩
  change 1 / 4 * r < ‖coordEquiv d x - coordEquiv d z‖ ∧
    ‖coordEquiv d x - coordEquiv d z‖ < mlB d * r
  have hsub : coordEquiv d x - coordEquiv d z = coordEquiv d (x - z) := rfl
  rw [hsub]
  have hlo := norm_le_norm_coordEquiv (x - z)
  have hhi := norm_coordEquiv_le (x - z)
  have hs := Real.sqrt_nonneg (d : ℝ)
  constructor
  · linarith
  · unfold mlB
    have : Real.sqrt d * ‖x - z‖ ≤ Real.sqrt d * (3 * r) :=
      mul_le_mul_of_nonneg_left hx2.le hs
    nlinarith

theorem sphere_subset_fieldAnn {d : ℕ} (z : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    Metric.sphere (coordEquiv d z) r ⊆ (fieldAnn z r : Set (Space d)) := by
  intro u hu
  rw [mem_sphere_iff_norm] at hu
  change 1 / 4 * r < ‖u - coordEquiv d z‖ ∧ ‖u - coordEquiv d z‖ < mlB d * r
  rw [hu]
  have h1 := mlB_gt d
  unfold mlB at h1 ⊢
  have hs := Real.sqrt_nonneg (d : ℝ)
  constructor <;> nlinarith

/-! ### The decoded arrays -/

/-- The factor `e^{-ξ h_r(z)}` of the field modulo constants. -/
def pinFactor (p : Parameters) (z : Fin p.d → ℝ) (r : ℝ) (h : Distribution p.d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (p.ξ.1 * -HigherDimLQGMetric.sphereAvg h r (coordEquiv p.d z)))

theorem pinFactor_ne_zero (p : Parameters) (z : Fin p.d → ℝ) (r : ℝ) (h : Distribution p.d) :
    pinFactor p z r h ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

theorem pinFactor_ne_top (p : Parameters) (z : Fin p.d → ℝ) (r : ℝ) (h : Distribution p.d) :
    pinFactor p z r h ≠ ⊤ := ENNReal.ofReal_ne_top

/-- **Decoding one rule modulo constants.** For any version `G` of the restriction of the
recentred field to the working annulus, the rational array of `D`'s local code at `G h`
decodes to `e^{-ξ h_r(z)}` times the actual internal metric of `D h` on the working annulus. -/
theorem ae_arrIdent (p : Parameters) (hgeo : IndepCanonicalGeometry p) {D : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (z : Fin p.d → ℝ) (r : ℝ)
    (G : Distribution p.d → HigherDimLQGMetric.DistOn (workOpen z r))
    (hGae : ∀ᵐ h ∂i11Law p, G h = HigherDimLQGMetric.restrictTo (workOpen z r)
      (HigherDimLQGMetric.addConst h
        (-HigherDimLQGMetric.sphereAvg h r (coordEquiv p.d z)))) :
    ∃ Φ : HigherDimLQGMetric.DistOn (workOpen z r) → RatArr p.d, Measurable Φ ∧
      ∀ᵐ h ∂i11Law p, ArrIdent (LSCMetric.toFin (D h)).toExtMetric z r (pinFactor p z r h)
        (Φ (G h)) := by
  have hcm : Measurable fun h : Distribution p.d =>
      -HigherDimLQGMetric.sphereAvg h r (coordEquiv p.d z) :=
    (HigherDimLQGMetric.measurable_sphereAvg_left r (coordEquiv p.d z)).neg
  have hid := (i11_isNormalizedLGF_id p).1.isLGFPlusCont
  have hg : HigherDimLQGMetric.IsLGFPlusCont (fun h : Distribution p.d =>
      HigherDimLQGMetric.addConst h (-HigherDimLQGMetric.sphereAvg h r (coordEquiv p.d z)))
      (i11Law p) := hid.addConst hcm
  obtain ⟨F, hF, hloc⟩ := hDpre.locality (i11Law p) _ hg (workOpen z r)
  refine ⟨codeArr F, measurable_codeArr hF, ?_⟩
  filter_upwards [hGae, hloc, ae_rule_addConst hDpre
    (fun h => -HigherDimLQGMetric.sphereAvg h r (coordEquiv p.d z)), hgeo D hD]
    with h hGh hlh hwh hgh
  intro x hx y hy
  have hx' : coordEquiv p.d x ∈ workOpen z r := mem_image_of_mem _ hx
  have hy' : coordEquiv p.d y ∈ workOpen z r := mem_image_of_mem _ hy
  have hκ0 := pinFactor_ne_zero p z r h
  have hκt := pinFactor_ne_top p z r h
  -- the code is `κ` times the internal metric of `D h` on the working annulus
  have hcode : ∀ w : (workOpen (d := p.d) z r) × (workOpen (d := p.d) z r),
      F (G h) w = pinFactor p z r h *
        (D h).toExtMetric.internal (workOpen (d := p.d) z r : Set (Space p.d)) w := by
    intro w
    have e1 := hlh w
    have e := S14.internal_image_of_dist_eq (D h) _ (Equiv.refl _) hκ0 hκt (fun x y => hwh x y)
      (workOpen (d := p.d) z r : Set (Space p.d)) w.1 w.2
    rw [Equiv.coe_refl, image_id] at e
    rw [hGh]
    exact e1.symm.trans e
  have h1 := envArr_eq_rationalEnvelope (workOpen (d := p.d) z r).isOpen (fun w => F (G h) w)
    (codeArr F (G h)) (fun pq hp hq => by simp [codeArr, hp, hq]) x y hx' hy'
  rw [h1]
  simp only [hcode]
  rw [rationalEnvelope_const_mul _ hκ0 hκt,
    ← intrinsic_eq_rationalEnvelope (D h) hgh.1 hgh.2.1 hgh.2.2 (workOpen (d := p.d) z r).isOpen,
    internalEDist_toFin]
  rfl

/-! ### The sandwich for one annulus -/

/-- **E-24's sandwich for one annulus of any radius, `0 < A`.** -/
theorem mixedLocalTest_pos_r (p : Parameters) (hgeo : IndepCanonicalGeometry p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (ε A : ℝ) (hA : 0 < A) (z : Fin p.d → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (fieldAnn z r : Set (Space p.d))] F ∧
      (∀ᵐ h ∂i11Law p, ¬ S14.MixedSuccess (S14.LSCMetric.toFin (D h)).toExtMetric
        (S14.LSCMetric.toFin (E h)).toExtMetric ε A 3 z r → h ∈ F) ∧
      (∀ᵐ h ∂i11Law p, h ∈ F → ¬ S14.MixedSuccess (S14.LSCMetric.toFin (D h)).toExtMetric
        (S14.LSCMetric.toFin (E h)).toExtMetric (ε / 2) (A / 2) 3 z r) := by
  obtain ⟨G, hGm, hGae⟩ := HigherDimLQGMetric.exists_measurable_recentered_restrict
    (i11_two_le_dim p) (i11_isNormalizedLGF_id p).1 (workOpen z r) (fieldAnn z r)
    (workOpen_le_fieldAnn z hr) (coordEquiv p.d z) hr (sphere_subset_fieldAnn z hr)
  obtain ⟨ΦD, hΦD, hidD⟩ := ae_arrIdent p hgeo hD hDpre z r G hGae
  obtain ⟨ΦE, hΦE, hidE⟩ := ae_arrIdent p hgeo hE hEpre z r G hGae
  have hκ : Measurable[restrictionSigma (id : Distribution p.d → Distribution p.d)
      (fieldAnn z r : Set (Space p.d))] (fun h => (ΦD (G h), ΦE (G h))) :=
    (hΦD.comp hGm).prodMk (hΦE.comp hGm)
  have hκamb : Measurable (fun h => (ΦD (G h), ΦE (G h))) :=
    hκ.mono (restrictionSigma_le_ambient measurable_id _) le_rfl
  obtain ⟨B, hBm, hBae, -⟩ := S14.allArm_success_local_version (i11Law p) _ hκamb
    (uMeasurableSet_mixedTest_failure z r ε A)
  have hid := (i11_isNormalizedLGF_id p).1.isLGFPlusCont
  have hgD := hgeo D hD
  have hgE := hgeo E hE
  refine ⟨(fun h => (ΦD (G h), ΦE (G h))) ⁻¹' B, hκ hBm, ?_, ?_⟩
  · filter_upwards [hBae, hidD, hidE, hgD, hgE] with h hB hd he hgd hge hns
    have hmem : ¬ MixedTest z r ε A (ΦD (G h), ΦE (G h)) := fun ht =>
      hns (mixedSuccess_of_mixedTest (s := (ΦD (G h), ΦE (G h))) _ _
        (continuous_val_toFin (D h) hgd.1) (continuous_val_toFin (E h) hge.1) hr
        (pinFactor_ne_zero p z r h) (pinFactor_ne_top p z r h) hd he ht)
    have e : (¬ MixedTest z r ε A (ΦD (G h), ΦE (G h))) = ((ΦD (G h), ΦE (G h)) ∈ B) := hB
    rw [e] at hmem
    exact hmem
  · filter_upwards [hBae, hidD, hidE, hgE, hEpre.length (i11Law p) id hid] with h hB hd he hge
      hlE hF hms
    have e : (¬ MixedTest z r ε A (ΦD (G h), ΦE (G h))) = ((ΦD (G h), ΦE (G h)) ∈ B) := hB
    have hF' : (ΦD (G h), ΦE (G h)) ∈ B := hF
    rw [← e] at hF'
    exact hF' (mixedTest_of_mixedSuccess (s := (ΦD (G h), ΦE (G h))) _ _
      (continuous_val_toFin (E h) hge.1) (isLength_toFin (E h) hlE) hr
      (pinFactor_ne_zero p z r h) (pinFactor_ne_top p z r h) hd he hA hms)

/-- **E-24's sandwich for one dyadic annulus, `0 < A`**, in the form of
`E24MixedSuccessLocalTestInput` with `a = 1/4`, `b = 3√d + 2`. -/
theorem mixedLocalTest_pos (p : Parameters) (hgeo : IndepCanonicalGeometry p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (ε A : ℝ) (hA : 0 < A) (z : Fin p.d → ℝ) (m : ℕ) :
    ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (HigherDimLQGMetric.ann (WithLp.toLp 2 z) (1 / 4 * (2⁻¹ : ℝ) ^ m)
          (mlB p.d * (2⁻¹ : ℝ) ^ m))] F ∧
      (∀ᵐ h ∂i11Law p, ¬ S14.MixedSuccess (S14.LSCMetric.toFin (D h)).toExtMetric
        (S14.LSCMetric.toFin (E h)).toExtMetric ε A 3 z ((2⁻¹ : ℝ) ^ m) → h ∈ F) ∧
      (∀ᵐ h ∂i11Law p, h ∈ F → ¬ S14.MixedSuccess (S14.LSCMetric.toFin (D h)).toExtMetric
        (S14.LSCMetric.toFin (E h)).toExtMetric (ε / 2) (A / 2) 3 z ((2⁻¹ : ℝ) ^ m)) :=
  mixedLocalTest_pos_r p hgeo hD hDpre hE hEpre ε A hA z (r := (2⁻¹ : ℝ) ^ m) (by positivity)

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.ae_rule_addConst
#print axioms PositiveQMetric.Bridges.ae_arrIdent
#print axioms PositiveQMetric.Bridges.mixedLocalTest_pos_r
#print axioms PositiveQMetric.Bridges.mixedLocalTest_pos
