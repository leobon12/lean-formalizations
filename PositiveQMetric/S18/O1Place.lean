import PositiveQMetric.S18.O1PlaceCert
import PositiveQMetric.S18.O1CertSSplit3
import PositiveQMetric.S18.B2_22
import PositiveQMetric.S18.O1LimCfg

/-!
# O1-Place: configurations and placement (QAUDIT-9 §N4.1, ruling Q72)

Lemma 13.28's uniformity (paper 4160–4170, by Prop. 13.11's compactness route, 3335–3341) compares the realization
at a placed label `(w, r)` (`w = z + v (j+σ)`, `r = 64^(j+σ)`) across levels `j` and centres `z`. §N4.1 replaces the
translation input (T) of `S18/O1Unif.lean` by **configurations**: the recentred, rescaled pair of metrics and the
success bits of an enumerated annulus menu, at unit scale. This file gives the vocabulary and the two
one-directional placement lemmas.

* `O1Cfg d` — two unit-normalized lower-semicontinuous metrics and a bit sequence (O1-Lim's structure,
  `S18/O1LimCfg.lean`, imported).
* `o1cfgAt p D E c ann E0 a C₀ H r w h` — the configuration of `h` at `(w, r)`:
  `A(x, y) = s⁻¹ · D_h(w + r x, w + r y)` and `B(x, y) = s⁻¹ · E_h(w + r x, w + r y)`, with `s = s_r(w)` the raw
  unit `c(r) e^{ξ h_r(w)}` (`i11RawUnit`); bit `i` is the success `O1AnnSucc B` of menu annulus `ann i` with the
  anchors `x_i + ρ_i E0` and the annulus' own raw unit relative to `s` (as in `o1DensEvent`).
* `o1cfgEvent G σ ARev b₂ β ϑ` — unit marks ∩ scale at relaxation `ϑ ≥ 0`.
* `o1cfgGood K₀ ann ξ c₁ Λ κ strict` — the unit certified set: `o1slackGood`'s body at placement `(0, 1)` (unit
  thresholds `c ≡ 1`), with unit eligibility, every chart annulus among the annuli with bit `true`, and, if `strict`,
  the lower tests and route bounds with room `κ`.
* **`o1cfg_event_placed`**: a.s. (in fact everywhere), marks ∩ scale at the level is carried to the unit event at
  `ϑ = 0`.
* **`o1cfg_good_placed`**: a.s., a configuration in the unit certified set certifies the realization at the level
  (`o1slackGood`).

The proof of `o1cfg_good_placed` is the affine image of a wall certificate (`S18/O1PlaceCert.lean`) with unit
`k = c(r)`: at a realization where the Weyl identity and the length property hold (PreStrong, a.s.),
`D(t18wlRec r w h)(w + r x, w + r y) = c(r) · A(x, y)` (`o1cfg_rec_rel`, through `s18b2_addConst_eq_scale`), and the
placed template `o1certPlaceC7S ξ c c₁ τ w r` is the image of the unit placement `o1certPlaceC7S ξ 1 c₁ τ 0 1`
with thresholds multiplied by `c(r)`, codes rescaled by `t18Rescale w r (c r)`.

**Deviations from §N's typing** (each forced; see the report):
* `o1cfgEvent` takes the shift `σ`: the unit trial radius is `64^{-σ}`.
* `o1cfgEvent` keeps `ARev` as an index but cannot use it: the cap of the relaxed reverse witness
  (`T18D1R4DistRW`) is relative to the raw unit at the *trial centre*, `s_{64^j}(x)`, whose ratio to `s_r(w)` is
  not a function of the configuration. The unit event records the cap as finiteness of the witness' `B`-distance.
* `o1cfgGood` takes the menu `ann`: "every chart annulus of the certificate among the annuli with bit `true`" needs
  the menu's geometry.
* `o1cfg_event_placed` and `o1cfg_good_placed` do not need `G.v J = 64^J • G.v 0`: every object of the slack input
  is placed at `w = z + v (j+σ)` itself, so the direction of `v` never enters the unit configuration.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. Configurations -/

/-! The carrier `O1Cfg d` (two unit-normalized lsc metrics `A`, `B` and the success bits `bit : ℕ → Bool`) is the
landed `S18/O1LimCfg.lean` structure (O1-Lim), imported here, not redefined. -/

/-- `u` if `u > 0`, else `1` (a guard making the normalization total). -/
def o1cfgPos (u : ℝ) : ℝ := if 0 < u then u else 1

theorem o1cfgPos_pos (u : ℝ) : 0 < o1cfgPos u := by
  unfold o1cfgPos
  split_ifs with h
  · exact h
  · exact one_pos

theorem o1cfgPos_of_pos {u : ℝ} (hu : 0 < u) : o1cfgPos u = u := by
  simp [o1cfgPos, hu]

/-- The placement `u ↦ w + r u` as a homeomorphism (the identity if `r = 0`, a guard). -/
def o1cfgAff {d : ℕ} (w : Space d) (r : ℝ) : Space d ≃ₜ Space d :=
  if hr : r ≠ 0 then t18o1Aff w hr else Homeomorph.refl _

theorem o1cfgAff_eq {d : ℕ} (w : Space d) {r : ℝ} (hr : r ≠ 0) : o1cfgAff w r = t18o1Aff w hr := by
  simp [o1cfgAff, hr]

theorem o1cfgAff_coe {d : ℕ} (w : Space d) {r : ℝ} (hr : r ≠ 0) : ⇑(o1cfgAff w r) = t18o1Pt w r := by
  rw [o1cfgAff_eq w hr, t18o1Aff_coe]

/-- Pull a lower-semicontinuous metric back along a homeomorphism and divide it by `u > 0`. -/
def o1cfgPull {d : ℕ} (M : LSCMetric (Space d)) (φ : Space d ≃ₜ Space d) (u : ℝ) (hu : 0 < u) :
    LSCMetric (Space d) :=
  ⟨fun q => ENNReal.ofReal u⁻¹ * M (φ q.1, φ q.2),
    ((M.toExtMetric.comapEquiv φ.toEquiv).scale u⁻¹ (inv_pos.2 hu)).isExtMetric,
    by
      have h1 : LowerSemicontinuous (fun q : Space d × Space d => M (φ q.1, φ q.2)) :=
        M.lowerSemicontinuous.comp ((φ.continuous.comp continuous_fst).prodMk
          (φ.continuous.comp continuous_snd))
      exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous h1
        fun a b hab => mul_le_mul_right hab _⟩

theorem o1cfgPull_apply {d : ℕ} (M : LSCMetric (Space d)) (φ : Space d ≃ₜ Space d) (u : ℝ) (hu : 0 < u)
    (x y : Space d) :
    (o1cfgPull M φ u hu).toExtMetric (x, y) = ENNReal.ofReal u⁻¹ * M.toExtMetric (φ x, φ y) := rfl

/-- The pull-back relation `M(φ x, φ y) = u · (pull)(x, y)`. -/
theorem o1cfgPull_rel {d : ℕ} (M : LSCMetric (Space d)) (φ : Space d ≃ₜ Space d) (u : ℝ) (hu : 0 < u)
    (x y : Space d) :
    M.toExtMetric (φ x, φ y) = ENNReal.ofReal u * (o1cfgPull M φ u hu).toExtMetric (x, y) := by
  rw [o1cfgPull_apply, ← mul_assoc, ← ENNReal.ofReal_mul hu.le, mul_inv_cancel₀ hu.ne',
    ENNReal.ofReal_one, one_mul]

open Classical in
/-- **The configuration of `h` at `(w, r)`**: `A(x, y) = s⁻¹ · D_h(w + r x, w + r y)`, `B` likewise with `E`
(`s = s_r(w)`, the raw unit); bit `i` is the success of the menu annulus `ann i` (centre, radius in unit
coordinates) for `B`, with anchors `x_i + ρ_i E0` and the annulus' own raw unit `s_{rρ_i}(w + r x_i)` relative to
`s` (the success clause of `o1DensEvent`, read at unit scale). -/
def o1cfgAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ann : ℕ → Space p.d × ℝ) (E0 : Finset (Space p.d))
    (a C₀ H r : ℝ) (w : Space p.d) (h : Distribution p.d) : O1Cfg p.d where
  A := o1cfgPull (D h) (o1cfgAff w r) (o1cfgPos (i11RawUnit p c r w h)) (o1cfgPos_pos _)
  B := o1cfgPull (E h) (o1cfgAff w r) (o1cfgPos (i11RawUnit p c r w h)) (o1cfgPos_pos _)
  bit := fun i => decide (O1AnnSucc
    (o1cfgPull (E h) (o1cfgAff w r) (o1cfgPos (i11RawUnit p c r w h)) (o1cfgPos_pos _)).toExtMetric
    (ann i).1 (ann i).2 ((fun e => (ann i).1 + (ann i).2 • e) '' (E0 : Set (Space p.d)))
    (i11RawUnit p c (r * (ann i).2) (t18o1Pt w r (ann i).1) h / o1cfgPos (i11RawUnit p c r w h)) a C₀ H)

theorem o1cfgAt_bit (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ann : ℕ → Space p.d × ℝ)
    (E0 : Finset (Space p.d)) (a C₀ H r : ℝ) (w : Space p.d) (h : Distribution p.d) (i : ℕ) :
    (o1cfgAt p D E c ann E0 a C₀ H r w h).bit i = true ↔
      O1AnnSucc (o1cfgAt p D E c ann E0 a C₀ H r w h).B.toExtMetric (ann i).1 (ann i).2
        ((fun e => (ann i).1 + (ann i).2 • e) '' (E0 : Set (Space p.d)))
        (i11RawUnit p c (r * (ann i).2) (t18o1Pt w r (ann i).1) h / o1cfgPos (i11RawUnit p c r w h))
        a C₀ H := by
  classical
  simp [o1cfgAt]

/-! ## §2. The unit event -/

/-- **The unit distance witness** at the trial centre `x`, radius `R`, ratio `c`: a pair on the two middle levels
of the capped constraint with finite `B`-internal distance and `c · B_int ≤ A_int` (the reverse witness of
`T18D1R4DistWitness` for the pair `(B, A)`; its cap is recorded as finiteness). -/
def O1CfgWit {d : ℕ} (A B : ExtMetric (Space d)) (x : Space d) (R c : ℝ) : Prop :=
  ∃ a b : cappedConstraint x R, cubicalRadius ((a : Space d) - x) = R ∧
    cubicalRadius ((b : Space d) - x) = 2 * R ∧
    B.internal (cappedConstraint x R) (a, b) < ⊤ ∧
    ENNReal.ofReal c * B.internal (cappedConstraint x R) (a, b) ≤ A.internal (cappedConstraint x R) (a, b)

/-- **Unit marks ∩ scale at relaxation `ϑ ≥ 0`** (`ϑ = 0`: the image of `o1slackEvent`, `o1cfg_event_placed`).
Marks: every box `B(u_i, θb + ϑ)` contains a trial centre with the unit witness at radius `64^{-σ}` and ratio
`(1 − ϑ) ρ' b₂`. Scale: every trial pair of every point of every box `B(u_i, θb)` has `B`-internal distance
`≥ β − ϑ`. The index `ARev` is not used (module docstring). -/
def o1cfgEvent {d : ℕ} {K₀ : T18C7Consts} (G : O1SlackGeom d K₀) (σ : ℤ) (_ARev b₂ β ϑ : ℝ) :
    Set (O1Cfg d) :=
  {y | (∀ i, ∃ x ∈ Metric.closedBall (G.u i) (G.θb + ϑ),
      O1CfgWit y.A.toExtMetric y.B.toExtMetric x ((64 : ℝ) ^ (-σ)) ((1 - ϑ) * (G.ρ' * b₂))) ∧
    ∀ i, ∀ x ∈ Metric.closedBall (G.u i) G.θb, ∀ a b : cappedConstraint x ((64 : ℝ) ^ (-σ)),
      cubicalRadius ((a : Space d) - x) = (64 : ℝ) ^ (-σ) →
      cubicalRadius ((b : Space d) - x) = 2 * (64 : ℝ) ^ (-σ) →
      ENNReal.ofReal (β - ϑ) ≤ y.B.toExtMetric.internal (cappedConstraint x ((64 : ℝ) ^ (-σ))) (a, b)}

/-! ## §3. The unit certified set -/

/-- **Unit eligibility** (R4-a's eligible set, `t18pdc3bEligible`, for the unit metric `A`): the pairs of `θ.El`
whose incoming code and reversed outgoing code are arms of `θ`'s class for `A`'s arm metric `A[θ.K]`. -/
def o1cfgEligible {d : ℕ} (A : LSCMetric (Space d)) (θ : T18PDc3bArmData d) :
    Set (S17.ArmCode (Space d) × S17.ArmCode (Space d)) :=
  {PQ | PQ ∈ θ.base.El ∧
    T18PDc3bArm (fun x y => A.toExtMetric.weightedDistOn (fun _ => 1) θ.K (x, y)) θ.A0 θ.A1 PQ.1 ∧
    T18PDc3bArm (fun x y => A.toExtMetric.weightedDistOn (fun _ => 1) θ.K (x, y)) θ.A0 θ.A1
      (t18pdc3bRev PQ.2)}

/-- **`O1RealCertWith` at unit scale**: its body with the unit metrics `(A, B)` in place of the recentred
`(D, E)`, and unit eligibility. -/
def O1CfgCertWith {d : ℕ} (A B : LSCMetric (Space d)) (θ : T18PDc3bArmData d)
    (cert : S17.WallCertificate (Space d)) (eligibleX : Set (Space d × Space d)) : Prop :=
  cert.weight = ⇑θ.base.w.toContinuousMap ∧ cert.profile = θ.base.f ∧ cert.W = θ.base.W ∧
    cert.U = θ.base.U ∧ cert.Ui = θ.base.Ui ∧ cert.A = θ.base.A ∧ cert.b = θ.base.b ∧
    cert.c1 = θ.base.c1 ∧ cert.a = θ.base.a ∧ cert.buffers = θ.base.buffers ∧
    ENNReal.ofReal cert.ε₀ = θ.base.rInactive ∧ ENNReal.ofReal cert.rRest = θ.base.rGeneral ∧
    cert.outerWall.constraint ⊆ θ.base.B ∧ (∀ i, closure (cert.leafOuter i) ⊆ θ.base.B) ∧
    (∀ R s, closure (cert.cutOuter R s) ⊆ θ.base.B) ∧ cert.body ⊆ θ.base.B ∧ cert.L ⊆ θ.base.B ∧
    (∀ n i, Disjoint (θ.base.other n i) cert.W) ∧ (∀ n i, Disjoint (θ.base.other n i) cert.U) ∧
    0 ≤ cert.b ∧
    cert.Valid A B eligibleX ∧
    Continuous (cert.weight ∘ A.toExtMetric.val) ∧
    ∀ PQ ∈ o1cfgEligible A θ, (PQ.1.1 0, PQ.2.1 1) ∈ eligibleX

/-- A gate `(outer, hole, J)` is charted by `N > 0` menu annuli with bit `true`: pairwise disjoint working sets,
the hole inside every inner ball `|· − x_k| ≤ ρ_k`, every outer ball `|· − x_k| ≤ 2ρ_k` inside `outer`, every
working set inside the contact locations `J` (the geometry of S17's `eventually_gateAccess`, with O1's annuli). -/
def O1CfgAnnIn {d : ℕ} (ann : ℕ → Space d × ℝ) (bit : ℕ → Bool) (outer hole J : Set (Space d)) : Prop :=
  ∃ (N : ℕ) (idx : Fin N → ℕ), 0 < N ∧ (∀ k, bit (idx k) = true) ∧
    Pairwise (fun k l => Disjoint (o1Work (ann (idx k)).1 (ann (idx k)).2)
      (o1Work (ann (idx l)).1 (ann (idx l)).2)) ∧
    ∀ k, hole ⊆ {v | cubicalRadius (v - (ann (idx k)).1) ≤ (ann (idx k)).2} ∧
      {v | cubicalRadius (v - (ann (idx k)).1) ≤ 2 * (ann (idx k)).2} ⊆ outer ∧
      o1Work (ann (idx k)).1 (ann (idx k)).2 ⊆ J

/-- **Every chart annulus of the certificate is among the annuli with bit `true`**: every leaf gate and every cut
gate is charted by successful menu annuli. -/
def O1CfgChartBits {d : ℕ} (ann : ℕ → Space d × ℝ) (bit : ℕ → Bool)
    (cert : S17.WallCertificate (Space d)) : Prop :=
  (∀ i, O1CfgAnnIn ann bit (cert.leafOuter i) (cert.leafHole i) (cert.leafJ i)) ∧
    ∀ R s, O1CfgAnnIn ann bit (cert.cutOuter R s) (cert.cutHole R s) (cert.cutJ R s)

/-- **Room `κ`** in the lower tests and the route bounds (the strict form, for persistence). -/
def O1CfgRoom {d : ℕ} (A B : LSCMetric (Space d)) (cert : S17.WallCertificate (Space d)) (κ : ℝ) : Prop :=
  (∀ x y : cert.outerWall.constraint, cert.outerWall.coordinate x = cert.outerWall.low →
    cert.outerWall.coordinate y = cert.outerWall.high →
    ENNReal.ofReal (cert.aWall + κ) ≤ A.toExtMetric.internal cert.outerWall.constraint (x, y)) ∧
  (∀ R s, ∀ x y : (cert.cutWall R s).constraint,
    (cert.cutWall R s).coordinate x = (cert.cutWall R s).low →
    (cert.cutWall R s).coordinate y = (cert.cutWall R s).high →
    ENNReal.ofReal (cert.cutWallLow R s + κ) ≤
      A.toExtMetric.internal (cert.cutWall R s).constraint (x, y)) ∧
  (∀ R x y (hx : x ∈ cert.cutK R) (hy : y ∈ cert.cutK R),
    x ∈ cert.cutJ R false → y ∈ cert.cutJ R true →
    ENNReal.ofReal (cert.cutLow R + κ) ≤ A.toExtMetric.internal (cert.cutK R) (⟨x, hx⟩, ⟨y, hy⟩)) ∧
  (∀ i p q, p ∈ cert.leafH i → q ∈ cert.leafH i →
    ∃ γ : Path (B.toExtMetric.pt p) (B.toExtMetric.pt q),
      (∀ t, γ t ∈ B.toExtMetric.pt '' cert.leafK i) ∧
      pathLength γ + ENNReal.ofReal κ ≤ ENNReal.ofReal (cert.stub i)) ∧
  (∀ i j p q, p ∈ cert.leafH i → q ∈ cert.leafH j →
    ∃ γ : Path (B.toExtMetric.pt p) (B.toExtMetric.pt q),
      (∀ t, γ t ∈ B.toExtMetric.pt '' cert.buffers cert.genIndex) ∧
      pathLength γ + ENNReal.ofReal κ ≤ ENNReal.ofReal cert.LT) ∧
  (∀ R p q, p ∈ cert.cutH R false → q ∈ cert.cutH R true →
    ∃ γ : Path (B.toExtMetric.pt p) (B.toExtMetric.pt q),
      (∀ t, B.toExtMetric.val (γ t) ∈ cert.upperTube ∩ cert.U) ∧
      pathLength γ + ENNReal.ofReal κ ≤ ENNReal.ofReal (cert.markUpper R + 2 * cert.ηcut))

/-- **The unit certified set** (`o1slackGood`'s body at placement `(0, 1)`): a `Λ`-bounded template, placed at
unit scale with unit thresholds (`c ≡ 1`), has a certificate for the configuration's metrics with unit
eligibility, slack at `2κ`, carrier margin `κ`, a continuous coordinate map of `A`, every chart annulus among the
menu annuli with bit `true`, and, if `strict`, room `κ` in the lower tests and route bounds. -/
def o1cfgGood {d : ℕ} (K₀ : T18C7Consts) (ann : ℕ → Space d × ℝ) (ξ c₁ Λ κ : ℝ) (strict : Bool) :
    Set (O1Cfg d) :=
  {y | ∃ (τ : T18C7Consts × (T18O1Template d × Set (Space d)))
      (cert : S17.WallCertificate (Space d)) (eX : Set (Space d × Space d)),
    O1TplBnd K₀ Λ τ ∧
    O1CfgCertWith y.A y.B (o1certPlaceC7S ξ (fun _ => 1) c₁ τ 0 1) cert eX ∧
    O1RobustSlack cert ξ (2 * κ) ∧
    {x | ∃ z ∈ cert.Z, cubicalRadius (x - z) ≤ κ} ⊆ cert.Lin ∪ ⋃ i, cert.leafHole i ∧
    Continuous y.A.toExtMetric.val ∧
    O1CfgChartBits ann y.bit cert ∧
    (strict = true → O1CfgRoom y.A y.B cert κ)}

/-- The strict certified set is inside the non-strict one. -/
theorem o1cfgGood_strict_sub {d : ℕ} (K₀ : T18C7Consts) (ann : ℕ → Space d × ℝ) (ξ c₁ Λ κ : ℝ) :
    o1cfgGood (d := d) K₀ ann ξ c₁ Λ κ true ⊆ o1cfgGood K₀ ann ξ c₁ Λ κ false := by
  rintro y ⟨τ, cert, eX, h1, h2, h3, h4, h5, h6, -⟩
  exact ⟨τ, cert, eX, h1, h2, h3, h4, h5, h6, fun h => absurd h (by decide)⟩

/-! ## §4. Affine geometry of the placement -/

section Geometry

variable {d : ℕ}

theorem o1cfg_pt_sub (w : Space d) (r : ℝ) (a b : Space d) :
    t18o1Pt w r a - t18o1Pt w r b = r • (a - b) := by
  simp only [t18o1Pt, smul_sub]
  abel

theorem o1cfg_cr_pt (w : Space d) {r : ℝ} (hr : 0 < r) (a b : Space d) :
    cubicalRadius (t18o1Pt w r a - t18o1Pt w r b) = r * cubicalRadius (a - b) := by
  rw [o1cfg_pt_sub, t18o1_cr_smul, abs_of_pos hr]

theorem o1cfg_dist_pt (w : Space d) {r : ℝ} (hr : 0 < r) (a b : Space d) :
    dist (t18o1Pt w r a) (t18o1Pt w r b) = r * dist a b := by
  rw [dist_eq_norm, dist_eq_norm, o1cfg_pt_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]

theorem o1cfg_pt_unit (w : Space d) {r : ℝ} (hr : r ≠ 0) (x : Space d) :
    t18o1Pt w r (r⁻¹ • (x - w)) = x := by
  simp [t18o1Pt, smul_smul, mul_inv_cancel₀ hr]

/-- Placing the unit placement: `(w + r·)(0 + 1·S) = w + r S`. -/
theorem o1cfg_img (w : Space d) {r : ℝ} (hr : r ≠ 0) (S : Set (Space d)) :
    t18o1Aff w hr '' (t18o1Pt 0 1 '' S) = t18o1Pt w r '' S := by
  rw [image_image]
  congr 1
  funext u
  simp [t18o1Aff_coe, t18o1Pt]

/-- Capped constraints are placed onto capped constraints. -/
theorem o1cfg_capped_image (w : Space d) {r : ℝ} (hr : 0 < r) (x₁ : Space d) (R : ℝ) :
    t18o1Pt w r '' cappedConstraint x₁ R = cappedConstraint (t18o1Pt w r x₁) (r * R) := by
  ext y
  rw [t18o1_mem_pt_image w hr.ne' _ y]
  have hy : cubicalRadius (y - t18o1Pt w r x₁) = r * cubicalRadius (r⁻¹ • (y - w) - x₁) := by
    rw [← o1cfg_cr_pt w hr, o1cfg_pt_unit w hr.ne']
  simp only [cappedConstraint, mem_ofPred_eq, hy]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩

/-- Internal distances along an equality of sets. -/
theorem o1cfg_internal_congr {α : Type*} (M : ExtMetric α) {U V : Set α} (hUV : U = V) (x y : U)
    (x' y' : V) (hx : (x : α) = x') (hy : (y : α) = y') :
    M.internal U (x, y) = M.internal V (x', y') := by
  subst hUV
  rw [Subtype.ext hx, Subtype.ext hy]

/-- **Internal distances in placed capped constraints**: if `M(w + r x, w + r y) = s · Mu(x, y)`, the
`M`-internal distance in `cappedConstraint (w + r x₁) (r R')` is `s` times the `Mu`-internal distance in
`cappedConstraint x₁ R'`. -/
theorem o1cfg_internal_capped {M Mu : ExtMetric (Space d)} (w : Space d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hM : ∀ x y, M (t18o1Pt w r x, t18o1Pt w r y) = ENNReal.ofReal s * Mu (x, y))
    (x₁ : Space d) (R' : ℝ) {x : Space d} {R : ℝ} (hx : x = t18o1Pt w r x₁) (hR : R = r * R')
    (a b : cappedConstraint x R) (a₁ b₁ : cappedConstraint x₁ R')
    (ha : (a : Space d) = t18o1Pt w r a₁) (hb : (b : Space d) = t18o1Pt w r b₁) :
    M.internal (cappedConstraint x R) (a, b) =
      ENNReal.ofReal s * Mu.internal (cappedConstraint x₁ R') (a₁, b₁) := by
  subst hx hR
  set φ := t18o1Aff w hr.ne'
  have hM' : ∀ x y, M (φ.toEquiv x, φ.toEquiv y) = ENNReal.ofReal s * Mu (x, y) := hM
  have hset : cappedConstraint (t18o1Pt w r x₁) (r * R') = φ.toEquiv '' cappedConstraint x₁ R' :=
    (o1cfg_capped_image w hr x₁ R').symm
  have ha' : (a : Space d) ∈ φ.toEquiv '' cappedConstraint x₁ R' := hset ▸ a.2
  have hb' : (b : Space d) ∈ φ.toEquiv '' cappedConstraint x₁ R' := hset ▸ b.2
  rw [o1cfg_internal_congr M hset a b ⟨a, ha'⟩ ⟨b, hb'⟩ rfl rfl]
  exact o1pl_internal_image hs hM' _ a₁ b₁ ⟨a, ha'⟩ ⟨b, hb'⟩ ha hb

end Geometry

/-! ## §5. Marks ∩ scale at the level give the unit event -/

/-- The defining relation of the configuration: `D_h(w + r x, w + r y) = s · A(x, y)` for the raw unit `s > 0`. -/
theorem o1cfgAt_relA (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ann : ℕ → Space p.d × ℝ)
    (E0 : Finset (Space p.d)) (a C₀ H : ℝ) {r : ℝ} (hr : r ≠ 0) (w : Space p.d) (h : Distribution p.d)
    (hs : 0 < i11RawUnit p c r w h) (x y : Space p.d) :
    (D h).toExtMetric (t18o1Pt w r x, t18o1Pt w r y) =
      ENNReal.ofReal (i11RawUnit p c r w h) * (o1cfgAt p D E c ann E0 a C₀ H r w h).A.toExtMetric (x, y) := by
  have := o1cfgPull_rel (D h) (o1cfgAff w r) _ (o1cfgPos_pos (i11RawUnit p c r w h)) x y
  rw [o1cfgAff_coe w hr] at this
  have e : ENNReal.ofReal (o1cfgPos (i11RawUnit p c r w h)) = ENNReal.ofReal (i11RawUnit p c r w h) := by
    rw [o1cfgPos_of_pos hs]
  rw [this, e]
  rfl

theorem o1cfgAt_relB (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ann : ℕ → Space p.d × ℝ)
    (E0 : Finset (Space p.d)) (a C₀ H : ℝ) {r : ℝ} (hr : r ≠ 0) (w : Space p.d) (h : Distribution p.d)
    (hs : 0 < i11RawUnit p c r w h) (x y : Space p.d) :
    (E h).toExtMetric (t18o1Pt w r x, t18o1Pt w r y) =
      ENNReal.ofReal (i11RawUnit p c r w h) * (o1cfgAt p D E c ann E0 a C₀ H r w h).B.toExtMetric (x, y) := by
  have := o1cfgPull_rel (E h) (o1cfgAff w r) _ (o1cfgPos_pos (i11RawUnit p c r w h)) x y
  rw [o1cfgAff_coe w hr] at this
  have e : ENNReal.ofReal (o1cfgPos (i11RawUnit p c r w h)) = ENNReal.ofReal (i11RawUnit p c r w h) := by
    rw [o1cfgPos_of_pos hs]
  rw [this, e]
  rfl

theorem o1cfg_ofReal_mul_lt_top {s : ℝ} (hs : 0 < s) {x : ℝ≥0∞} (h : ENNReal.ofReal s * x < ⊤) : x < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun hx => ?_
  rw [hx, ENNReal.mul_top (o1pl_k0 hs)] at h
  exact lt_irrefl _ h

/-- **Marks ∩ scale at `(σ, β, z, j)` give the unit event at `ϑ = 0`**, at every realization (deterministic form). -/
theorem o1cfg_event_placed_at (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ann : ℕ → Space p.d × ℝ)
    (E0 : Finset (Space p.d)) (a C₀ H : ℝ) {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (ARev b₂ β : ℝ)
    (σ j : ℤ) (z : Space p.d) (h : Distribution p.d) (hc : 0 < c ((64 : ℝ) ^ (j + σ)))
    (hev : h ∈ o1slackEvent p D E c ARev b₂ G σ β z j) :
    o1cfgAt p D E c ann E0 a C₀ H ((64 : ℝ) ^ (j + σ)) (z + G.v (j + σ)) h ∈
      o1cfgEvent G σ ARev b₂ β 0 := by
  obtain ⟨hmarks, hscale⟩ := hev
  have hR : (64 : ℝ) ^ j = (64 : ℝ) ^ (j + σ) * (64 : ℝ) ^ (-σ) := by
    rw [← zpow_add₀ (by norm_num : (64 : ℝ) ≠ 0)]
    congr 1
    ring
  set r : ℝ := (64 : ℝ) ^ (j + σ) with hrdef
  set R' : ℝ := (64 : ℝ) ^ (-σ) with hR'def
  set w : Space p.d := z + G.v (j + σ) with hwdef
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hR'0 : 0 < R' := zpow_pos (by norm_num) _
  set s : ℝ := i11RawUnit p c r w h with hsdef
  have hs : 0 < s := mul_pos hc (Real.exp_pos _)
  set y := o1cfgAt p D E c ann E0 a C₀ H r w h with hydef
  have hA := o1cfgAt_relA p D E c ann E0 a C₀ H hr.ne' w h hs
  have hB := o1cfgAt_relB p D E c ann E0 a C₀ H hr.ne' w h hs
  have hcen : ∀ i, o1placedCen G.v G.u i z (j + σ) = t18o1Pt w r (G.u i) := fun i => rfl
  -- membership of placed points in placed capped constraints
  have hmemP : ∀ (x₁ : Space p.d) (a₁ : cappedConstraint x₁ R'),
      t18o1Pt w r a₁ ∈ cappedConstraint (t18o1Pt w r x₁) ((64 : ℝ) ^ j) := by
    intro x₁ a₁
    rw [hR, ← o1cfg_capped_image w hr]
    exact mem_image_of_mem _ a₁.2
  have hmemU : ∀ (x₁ : Space p.d) (a' : Space p.d),
      a' ∈ cappedConstraint (t18o1Pt w r x₁) ((64 : ℝ) ^ j) → r⁻¹ • (a' - w) ∈ cappedConstraint x₁ R' := by
    intro x₁ a' ha'
    rw [hR, ← o1cfg_capped_image w hr, t18o1_mem_pt_image w hr.ne'] at ha'
    exact ha'
  refine ⟨fun i => ?_, fun i x₁ hx₁ a₁ b₁ ha₁ hb₁ => ?_⟩
  · -- marks
    simp only [o1pMarks, mem_iInter, mem_iUnion] at hmarks
    obtain ⟨x, hx, hW⟩ := hmarks i
    obtain ⟨a', b', ha', hb', hcap, hlt⟩ := hW
    set x₁ : Space p.d := r⁻¹ • (x - w) with hx₁def
    have hxe : x = t18o1Pt w r x₁ := (o1cfg_pt_unit w hr.ne' x).symm
    have ha₁ : r⁻¹ • ((a' : Space p.d) - w) ∈ cappedConstraint x₁ R' :=
      hmemU x₁ a' (hxe ▸ a'.2)
    have hb₁ : r⁻¹ • ((b' : Space p.d) - w) ∈ cappedConstraint x₁ R' :=
      hmemU x₁ b' (hxe ▸ b'.2)
    have hae : (a' : Space p.d) = t18o1Pt w r (r⁻¹ • ((a' : Space p.d) - w)) :=
      (o1cfg_pt_unit w hr.ne' _).symm
    have hbe : (b' : Space p.d) = t18o1Pt w r (r⁻¹ • ((b' : Space p.d) - w)) :=
      (o1cfg_pt_unit w hr.ne' _).symm
    have hintE := o1cfg_internal_capped w hr hs hB x₁ R' hxe hR a' b' ⟨_, ha₁⟩ ⟨_, hb₁⟩ hae hbe
    have hintD := o1cfg_internal_capped w hr hs hA x₁ R' hxe hR a' b' ⟨_, ha₁⟩ ⟨_, hb₁⟩ hae hbe
    refine ⟨x₁, ?_, ⟨_, ha₁⟩, ⟨_, hb₁⟩, ?_, ?_, ?_, ?_⟩
    · -- the trial centre lies in the unit box
      rw [Metric.mem_closedBall, add_zero]
      rw [Metric.mem_closedBall, hcen, hxe, o1cfg_dist_pt w hr] at hx
      nlinarith
    · have h1 : r * cubicalRadius ((r⁻¹ • ((a' : Space p.d) - w)) - x₁) = r * R' := by
        rw [← o1cfg_cr_pt w hr, ← hae, ← hxe, ha', hR]
      exact mul_left_cancel₀ hr.ne' h1
    · have h1 : r * cubicalRadius ((r⁻¹ • ((b' : Space p.d) - w)) - x₁) = r * (2 * R') := by
        rw [← o1cfg_cr_pt w hr, ← hbe, ← hxe, hb', hR]
        ring
      exact mul_left_cancel₀ hr.ne' h1
    · have hfin : (i11Metric E h).internal (cappedConstraint x ((64 : ℝ) ^ j)) (a', b') < ⊤ :=
        hcap.trans_lt ENNReal.ofReal_lt_top
      change (E h).toExtMetric.internal _ _ < ⊤ at hfin
      rw [hintE] at hfin
      exact o1cfg_ofReal_mul_lt_top hs hfin
    · change ENNReal.ofReal (G.ρ' * b₂) * (E h).toExtMetric.internal _ _ <
        (D h).toExtMetric.internal _ _ at hlt
      rw [hintE, hintD, mul_left_comm] at hlt
      rw [sub_zero, one_mul]
      exact ((ENNReal.mul_lt_mul_iff_right (o1pl_k0 hs) ENNReal.ofReal_ne_top).mp hlt).le
  · -- scale
    have hx : t18o1Pt w r x₁ ∈ Metric.closedBall (o1placedCen G.v G.u i z (j + σ)) (G.θb * r) := by
      rw [Metric.mem_closedBall, hcen, o1cfg_dist_pt w hr]
      rw [Metric.mem_closedBall] at hx₁
      nlinarith
    have hra : cubicalRadius ((t18o1Pt w r a₁ : Space p.d) - t18o1Pt w r x₁) = (64 : ℝ) ^ j := by
      rw [o1cfg_cr_pt w hr, ha₁, hR]
    have hrb : cubicalRadius ((t18o1Pt w r b₁ : Space p.d) - t18o1Pt w r x₁) = 2 * (64 : ℝ) ^ j := by
      rw [o1cfg_cr_pt w hr, hb₁, hR]
      ring
    have hsc := hscale i _ hx ⟨_, hmemP x₁ a₁⟩ ⟨_, hmemP x₁ b₁⟩ hra hrb
    change ENNReal.ofReal (β * s) ≤ (E h).toExtMetric.internal _ _ at hsc
    rw [o1cfg_internal_capped w hr hs hB x₁ R' rfl hR ⟨_, hmemP x₁ a₁⟩ ⟨_, hmemP x₁ b₁⟩ a₁ b₁ rfl rfl]
      at hsc
    rw [sub_zero]
    rcases le_or_gt β 0 with hβ | hβ
    · rw [ENNReal.ofReal_of_nonpos hβ]
      exact bot_le
    · rw [ENNReal.ofReal_mul hβ.le, mul_comm] at hsc
      exact (ENNReal.mul_le_mul_iff_right (o1pl_k0 hs) ENNReal.ofReal_ne_top).mp hsc

/-- **§N4.1, the event**: almost surely (in fact at every realization), marks ∩ scale at the level is carried to
the unit event at relaxation `0`. -/
theorem o1cfg_event_placed (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ann : ℕ → Space p.d × ℝ)
    (E0 : Finset (Space p.d)) (a C₀ H : ℝ) {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (ARev b₂ β : ℝ)
    (σ j : ℤ) (z : Space p.d) (hc : 0 < c ((64 : ℝ) ^ (j + σ))) :
    ∀ᵐ h ∂i11Law p, h ∈ o1slackEvent p D E c ARev b₂ G σ β z j →
      o1cfgAt p D E c ann E0 a C₀ H ((64 : ℝ) ^ (j + σ)) (z + G.v (j + σ)) h ∈
        o1cfgEvent G σ ARev b₂ β 0 :=
  Filter.Eventually.of_forall fun h hev =>
    o1cfg_event_placed_at p D E c ann E0 a C₀ H G ARev b₂ β σ j z h hc hev

/-! ## §6. Placing a unit certificate -/

section Codes

variable {d : ℕ}

/-- The unit placement `(0, 1)` with unit clock is the identity on codes. -/
theorem o1cfg_rescale_unit (code : S17.ArmCode (Space d)) : t18Rescale 0 1 1 code = code := by
  refine Prod.ext (ContinuousMap.ext fun t => ?_) ?_
  · simp [t18Rescale]
  · simp [t18Rescale]

theorem o1cfg_rescale_rev (w : Space d) (r k : ℝ) (code : S17.ArmCode (Space d)) :
    t18Rescale w r k (t18pdc3bRev code) = t18pdc3bRev (t18Rescale w r k code) := rfl

theorem o1cfg_pt_rescale (w : Space d) {r : ℝ} (hr : r ≠ 0) (k : ℝ) (code : S17.ArmCode (Space d))
    (t : unitInterval) : t18o1Pt w r ((t18Rescale w r k code).1 t) = code.1 t :=
  o1cfg_pt_unit w hr (code.1 t)

theorem o1cfg_unit_img (S : Set (Space d)) : t18o1Pt 0 1 '' S = S := by
  have : t18o1Pt (0 : Space d) 1 = id := by
    funext u
    simp [t18o1Pt]
  rw [this, image_id]

/-- **C7's class at `(w, r)` with clock unit `k` goes to C7's class at `(0, 1)` with clock unit `1`** under the
rescaling of codes `t18Rescale w r k`. -/
theorem o1cfg_class_unit {w : Space d} {r k : ℝ} (hr : 0 < r) {ρc H α β ℓm ℓp : ℝ}
    {PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d)}
    (h : PQ ∈ t18CodeClassC7 w r k ρc H α β ℓm ℓp) :
    (t18Rescale w r k PQ.1, t18Rescale w r k PQ.2) ∈ t18CodeClassC7 0 1 1 ρc H α β ℓm ℓp := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hrng : ∀ code : S17.ArmCode (Space d), range code.1 ⊆ {x | ρc * r ≤ cubicalRadius (x - w)} →
      range (t18Rescale w r k code).1 ⊆ {x | ρc * 1 ≤ cubicalRadius (x - 0)} := by
    intro code hc
    rintro _ ⟨t, rfl⟩
    have ht : ρc * r ≤ cubicalRadius (code.1 t - w) := hc ⟨t, rfl⟩
    show ρc * 1 ≤ cubicalRadius (r⁻¹ • (code.1 t - w) - 0)
    rw [sub_zero, t18o1_cr_smul, abs_of_pos (inv_pos.mpr hr)]
    have hr' := hr.ne'
    calc ρc * 1 = r⁻¹ * (ρc * r) := by field_simp
      _ ≤ r⁻¹ * cubicalRadius (code.1 t - w) := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hr.le)
  refine ⟨?_, ?_, ?_, ?_, hrng _ h5, hrng _ h6⟩
  · rw [o1cfg_rescale_unit]
    exact h1
  · rw [o1cfg_rescale_unit]
    exact h2
  · show PQ.1.2 / k / 1 ∈ Icc ℓm ℓp
    rw [div_one]
    exact h3
  · show PQ.2.2 / k / 1 ∈ Icc ℓm ℓp
    rw [div_one]
    exact h4

/-- **Arms at `(w, r)` go to arms at `(0, 1)`** when the arm metrics are related by the factor `k` under the
placement map. -/
theorem o1cfg_arm_unit {δ δ' : Space d → Space d → ℝ≥0∞} {w : Space d} {r k : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hδ : ∀ x y, δ' (t18o1Pt w r x) (t18o1Pt w r y) = ENNReal.ofReal k * δ x y)
    {A0 A1 : Set (Space d)} {code : S17.ArmCode (Space d)}
    (h : T18PDc3bArm δ' (t18o1Pt w r '' A0) (t18o1Pt w r '' A1) code) :
    T18PDc3bArm δ (t18o1Pt 0 1 '' A0) (t18o1Pt 0 1 '' A1) (t18Rescale w r k code) := by
  obtain ⟨h0, h1, hs⟩ := h
  rw [o1cfg_unit_img, o1cfg_unit_img]
  rw [t18o1_mem_pt_image w hr.ne'] at h0 h1
  refine ⟨h0, h1, ?_⟩
  set φ := (t18o1Aff w hr.ne').toEquiv with hφ
  have hδ' : ∀ x y, δ' (φ x) (φ y) = ENNReal.ofReal k * δ x y := hδ
  have hP : φ ∘ IccExtend zero_le_one (t18Rescale w r k code).1 = IccExtend zero_le_one code.1 := by
    funext s
    exact o1cfg_pt_unit w hr.ne' (code.1 (projIcc 0 1 zero_le_one s))
  have hs' : Appendix.MetricSpeedBound δ' (φ ∘ IccExtend zero_le_one (t18Rescale w r k code).1)
      code.2.toNNReal 0 1 := by
    rw [hP]
    exact hs
  exact o1pl_speedBound_symm hk hδ' hs'

end Codes

/-- **The certificate of a unit configuration, placed at `(w, r)`**: if the recentred metrics at `(w, r)` are `k`
times the unit metrics under the placement map, and `c r = k`, then the image certificate (all regions, buffers,
routes, charts placed, all metric constants times `k`) is a certificate of `O1RealCertWith` at `(w, r)`, with the
placed eligible pairs. -/
theorem o1cfg_certWith_placed {p : Parameters} (D E : Rule p) {r k : ℝ} (hr : 0 < r) (hk : 0 < k)
    (c : ℝ → ℝ) (hck : c r = k) (ξ c₁ : ℝ) (τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d)))
    (w : Space p.d) (h : Distribution p.d) (A B : LSCMetric (Space p.d))
    (hA : ∀ x y, (D (t18wlRec r w h)).toExtMetric (t18o1Pt w r x, t18o1Pt w r y) =
      ENNReal.ofReal k * A.toExtMetric (x, y))
    (hB : ∀ x y, (E (t18wlRec r w h)).toExtMetric (t18o1Pt w r x, t18o1Pt w r y) =
      ENNReal.ofReal k * B.toExtMetric (x, y))
    {cert : S17.WallCertificate (Space p.d)} {eX : Set (Space p.d × Space p.d)}
    (hcw : O1CfgCertWith A B (o1certPlaceC7S ξ (fun _ => 1) c₁ τ 0 1) cert eX) :
    O1RealCertWith D E r w (o1certPlaceC7S ξ c c₁ τ w r) h (cert.o1place (t18o1Aff w hr.ne') k hk)
      (Prod.map (t18o1Aff w hr.ne') (t18o1Aff w hr.ne') '' eX) := by
  obtain ⟨hw, hf, hW, hU, hUi, hAc, hb, hc1, ha, hbuf, hε, hrr, hoB, hlB, hcB, hbB, hLB, hoW, hoU, hb0,
    hval, hcont, hel⟩ := hcw
  set φ := t18o1Aff w hr.ne' with hφ
  have himg : ∀ S : Set (Space p.d), φ '' (t18o1Pt 0 1 '' S) = t18o1Pt w r '' S :=
    fun S => o1cfg_img w hr.ne' S
  have hsymm : ∀ x, φ.symm x = r⁻¹ • (x - w) := t18o1Aff_symm_apply w hr.ne'
  have hA' : ∀ x y, (D (t18wlRec r w h)).toExtMetric (φ.toEquiv x, φ.toEquiv y) =
      ENNReal.ofReal k * A.toExtMetric (x, y) := hA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- weight
    rw [WallCertificate.o1place_weight, hw]
    funext x
    show Real.exp (-ξ * τ.2.1.f ((1 : ℝ)⁻¹ • (φ.symm x - 0))) = Real.exp (-ξ * τ.2.1.f (r⁻¹ • (x - w)))
    rw [hsymm, inv_one, one_smul, sub_zero]
  · -- profile
    funext x
    show cert.profile (φ.symm x) = τ.2.1.f (r⁻¹ • (x - w))
    rw [hf]
    show τ.2.1.f ((1 : ℝ)⁻¹ • (φ.symm x - 0)) = _
    rw [hsymm, inv_one, one_smul, sub_zero]
  · show φ '' cert.W = t18o1Pt w r '' τ.2.1.W
    rw [hW]
    exact himg _
  · show φ '' cert.U = t18o1Pt w r '' τ.2.1.U
    rw [hU]
    exact himg _
  · show φ '' cert.Ui = t18o1Pt w r '' τ.2.1.Ui
    rw [hUi]
    exact himg _
  · show k * cert.A = τ.1.A' * c r
    rw [hAc, hck]
    show k * (τ.1.A' * 1) = τ.1.A' * k
    ring
  · show k * cert.b = τ.1.b' * c r
    rw [hb, hck]
    show k * (τ.1.b' * 1) = τ.1.b' * k
    ring
  · exact hc1
  · show k * cert.a = τ.1.a' * c r
    rw [ha, hck]
    show k * (τ.1.a' * 1) = τ.1.a' * k
    ring
  · show (fun n => φ '' cert.buffers n) = fun n => t18o1Pt w r '' τ.2.1.buffers n
    rw [hbuf]
    funext n
    exact himg _
  · show ENNReal.ofReal (k * cert.ε₀) = ENNReal.ofReal (τ.1.rI * c r)
    rw [ENNReal.ofReal_mul hk.le, hε, hck]
    show ENNReal.ofReal k * ENNReal.ofReal (τ.1.rI * 1) = ENNReal.ofReal (τ.1.rI * k)
    rw [mul_one, mul_comm τ.1.rI k, ENNReal.ofReal_mul hk.le]
  · show ENNReal.ofReal (k * cert.rRest) = ENNReal.ofReal (τ.1.rG * c r)
    rw [ENNReal.ofReal_mul hk.le, hrr, hck]
    show ENNReal.ofReal k * ENNReal.ofReal (τ.1.rG * 1) = ENNReal.ofReal (τ.1.rG * k)
    rw [mul_one, mul_comm τ.1.rG k, ENNReal.ofReal_mul hk.le]
  · show φ '' cert.outerWall.constraint ⊆ t18o1Pt w r '' τ.2.1.B
    rw [← himg]
    exact image_mono hoB
  · intro i
    show closure (φ '' cert.leafOuter i) ⊆ t18o1Pt w r '' τ.2.1.B
    rw [← himg]
    exact o1pl_closure_image_sub φ (hlB i)
  · intro R s
    show closure (φ '' cert.cutOuter R s) ⊆ t18o1Pt w r '' τ.2.1.B
    rw [← himg]
    exact o1pl_closure_image_sub φ (hcB R s)
  · show φ '' cert.body ⊆ t18o1Pt w r '' τ.2.1.B
    rw [← himg]
    exact image_mono hbB
  · show φ '' cert.L ⊆ t18o1Pt w r '' τ.2.1.B
    rw [← himg]
    exact image_mono hLB
  · intro n i
    show Disjoint (t18o1Pt w r '' τ.2.1.other n i) (φ '' cert.W)
    rw [← himg]
    exact o1pl_disjoint_image φ (hoW n i)
  · intro n i
    show Disjoint (t18o1Pt w r '' τ.2.1.other n i) (φ '' cert.U)
    rw [← himg]
    exact o1pl_disjoint_image φ (hoU n i)
  · exact mul_nonneg hk.le hb0
  · exact cert.valid_o1place φ hk hA hB hval
  · have hfun : (cert.o1place φ k hk).weight ∘ (D (t18wlRec r w h)).toExtMetric.val =
        (cert.weight ∘ A.toExtMetric.val) ∘
          (o1plEquiv A.toExtMetric (D (t18wlRec r w h)).toExtMetric φ.toEquiv).symm := by
      funext x
      rfl
    rw [hfun]
    exact hcont.comp (o1pl_lip_symm hk hA').continuous
  · -- eligibility
    intro PQ hPQ
    obtain ⟨hEl, harm1, harm2⟩ := hPQ
    have hEl' : PQ ∈ t18CodeClassC7 w r k τ.1.ρc τ.1.Hm τ.1.αm τ.1.βm τ.1.ℓm τ.1.ℓp := by
      rw [← hck]
      exact hEl
    have hδ : ∀ x y, t18pdc3bArmMetric D r w (t18o1Pt w r '' τ.2.1.K) h (t18o1Pt w r x) (t18o1Pt w r y) =
        ENNReal.ofReal k *
          (fun x y => A.toExtMetric.weightedDistOn (fun _ => 1) (t18o1Pt 0 1 '' τ.2.1.K) (x, y)) x y := by
      intro x y
      show (D (t18wlRec r w h)).toExtMetric.weightedDistOn (fun _ => 1) (t18o1Pt w r '' τ.2.1.K)
          (t18o1Pt w r x, t18o1Pt w r y) = _
      rw [← himg]
      exact o1pl_weightedDistOn_image hk hA' (fun _ => 1) (fun _ => 1) (fun _ => rfl) _ x y
    have hu : (t18Rescale w r k PQ.1, t18Rescale w r k PQ.2) ∈
        o1cfgEligible A (o1certPlaceC7S ξ (fun _ => 1) c₁ τ 0 1) :=
      ⟨o1cfg_class_unit hr hEl', o1cfg_arm_unit hr hk hδ (A0 := τ.2.1.A0) (A1 := τ.2.1.A1) harm1,
        o1cfg_arm_unit hr hk hδ (A0 := τ.2.1.A0) (A1 := τ.2.1.A1) harm2⟩
    refine ⟨_, hel _ hu, ?_⟩
    exact Prod.ext (o1cfg_pt_rescale w hr.ne' k PQ.1 0) (o1cfg_pt_rescale w hr.ne' k PQ.2 1)

/-- The slack of a certificate is unchanged by placement (every reserve is homogeneous of degree one in the
metric constants). -/
theorem o1cfg_robustSlack_placed {X : Type*} [MetricSpace X] (cert : S17.WallCertificate X) (φ : X ≃ₜ X)
    {k : ℝ} (hk : 0 < k) {ξ t : ℝ} (h : O1RobustSlack cert ξ t) :
    O1RobustSlack (cert.o1place φ k hk) ξ t where
  wall := o1pl_scale_lt hk h.wall (by dsimp only [WallCertificate.o1place]; ring)
    (by dsimp only [WallCertificate.o1place]; ring)
  cutWall := fun R s => o1pl_scale_lt hk (h.cutWall R s) (by dsimp only [WallCertificate.o1place]; ring)
    (by dsimp only [WallCertificate.o1place]; ring)
  insertion := o1pl_scale_lt hk h.insertion (by dsimp only [WallCertificate.o1place]; ring)
    (by dsimp only [WallCertificate.o1place]; ring)
  shortcut := fun R => o1pl_scale_lt hk (h.shortcut R) (by dsimp only [WallCertificate.o1place]; ring)
    (by dsimp only [WallCertificate.o1place]; ring)
  threshold := fun R => o1pl_scale_lt hk (h.threshold R) rfl
    (by dsimp only [WallCertificate.o1place]; ring)
  cutoff := o1pl_scale_le hk h.cutoff (by dsimp only [WallCertificate.o1place]; ring) rfl

/-- The carrier margin `κ` at unit scale is the margin `r κ` after placement. -/
theorem o1cfg_carrier_placed {d : ℕ} (cert : S17.WallCertificate (Space d)) (w : Space d) {r k : ℝ}
    (hr : 0 < r) (hk : 0 < k) {κ : ℝ}
    (h : {x | ∃ z ∈ cert.Z, cubicalRadius (x - z) ≤ κ} ⊆ cert.Lin ∪ ⋃ i, cert.leafHole i) :
    {x | ∃ z ∈ (cert.o1place (t18o1Aff w hr.ne') k hk).Z, cubicalRadius (x - z) ≤ r * κ} ⊆
      (cert.o1place (t18o1Aff w hr.ne') k hk).Lin ∪
        ⋃ i, (cert.o1place (t18o1Aff w hr.ne') k hk).leafHole i := by
  rintro x ⟨_, ⟨z₀, hz₀, rfl⟩, hxz⟩
  have hxe : x = t18o1Pt w r (r⁻¹ • (x - w)) := (o1cfg_pt_unit w hr.ne' x).symm
  have hle : cubicalRadius (r⁻¹ • (x - w) - z₀) ≤ κ := by
    have h1 : r * cubicalRadius (r⁻¹ • (x - w) - z₀) ≤ r * κ := by
      rw [← o1cfg_cr_pt w hr, ← hxe]
      exact hxz
    exact le_of_mul_le_mul_left h1 hr
  rcases h ⟨z₀, hz₀, hle⟩ with hL | hH
  · exact Or.inl ⟨_, hL, o1cfg_pt_unit w hr.ne' x⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hH
    exact Or.inr (mem_iUnion.mpr ⟨i, _, hi, o1cfg_pt_unit w hr.ne' x⟩)

/-- Continuity of the coordinate map is carried by the placement. -/
theorem o1cfg_val_placed {d : ℕ} {A D' : LSCMetric (Space d)} (φ : Space d ≃ₜ Space d) {k : ℝ} (hk : 0 < k)
    (hA : ∀ x y, D'.toExtMetric (φ x, φ y) = ENNReal.ofReal k * A.toExtMetric (x, y))
    (hc : Continuous A.toExtMetric.val) : Continuous D'.toExtMetric.val := by
  have hA' : ∀ x y, D'.toExtMetric (φ.toEquiv x, φ.toEquiv y) = ENNReal.ofReal k * A.toExtMetric (x, y) := hA
  have hfun : D'.toExtMetric.val =
      (φ ∘ A.toExtMetric.val) ∘ (o1plEquiv A.toExtMetric D'.toExtMetric φ.toEquiv).symm := by
    funext x
    exact (φ.apply_symm_apply x).symm
  rw [hfun]
  exact (φ.continuous.comp hc).comp (o1pl_lip_symm hk hA').continuous

/-! ## §7. The recentred metric and the certified set -/

/-- **The Weyl/coordinate-change identity at a good field**: at a field where Weyl scaling and the length property
hold, `D_{h − h_r(w)}(w + r x, w + r y) = c(r) · A(x, y)` whenever `D_h(w + r x, w + r y) = s · A(x, y)` for the raw
unit `s = c(r) e^{ξ h_r(w)}`. -/
theorem o1cfg_rec_rel (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (r : ℝ) (w : Space p.d)
    (h : Distribution p.d)
    (hW : ∀ (f : C(Space p.d, ℝ)) (x y : Space p.d), D (addFun h f) (x, y) =
      (D h).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y))
    (hL : (D h).toExtMetric.IsLength) (M : LSCMetric (Space p.d))
    (hM : ∀ x y, (D h).toExtMetric (t18o1Pt w r x, t18o1Pt w r y) =
      ENNReal.ofReal (i11RawUnit p c r w h) * M.toExtMetric (x, y)) (x y : Space p.d) :
    (D (t18wlRec r w h)).toExtMetric (t18o1Pt w r x, t18o1Pt w r y) =
      ENNReal.ofReal (c r) * M.toExtMetric (x, y) := by
  have e : (D (addConst h (-sphereAvg h r w))).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * -sphereAvg h r w)) (Real.exp_pos _) :=
    s18b2_addConst_eq_scale (fun g => (D g).toExtMetric) h (fun f x y => hW f x y) hL _
  show (D (addConst h (-sphereAvg h r w))).toExtMetric (t18o1Pt w r x, t18o1Pt w r y) = _
  rw [e, ExtMetric.scale_apply, hM, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 2
  have h1 : Real.exp (p.ξ.1 * -sphereAvg h r w) * Real.exp (p.ξ.1 * sphereAvg h r w) = 1 := by
    rw [← Real.exp_add]
    simp
  show Real.exp (p.ξ.1 * -sphereAvg h r w) * (c r * Real.exp (p.ξ.1 * sphereAvg h r w)) = c r
  rw [mul_left_comm, h1, mul_one]

/-- **§N4.1, the certified set, at one realization**: if the configuration at `(z + v(j+σ), 64^{j+σ})` is in the
unit certified set and the field satisfies Weyl scaling and the length property for both rules, the realization
is certified at the level (`o1slackGood`), with the same `Λ` and `κ`. -/
theorem o1cfg_good_placed_at (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ann : ℕ → Space p.d × ℝ)
    (E0 : Finset (Space p.d)) (a C₀ H c₁ : ℝ) (K₀ : T18C7Consts) (v : ℤ → Space p.d) (σ j : ℤ)
    (z : Space p.d) (Λ κ : ℝ) (h : Distribution p.d) (hc : 0 < c ((64 : ℝ) ^ (j + σ)))
    (hWD : ∀ (f : C(Space p.d, ℝ)) (x y : Space p.d), D (addFun h f) (x, y) =
      (D h).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y))
    (hLD : (D h).toExtMetric.IsLength)
    (hWE : ∀ (f : C(Space p.d, ℝ)) (x y : Space p.d), E (addFun h f) (x, y) =
      (E h).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y))
    (hLE : (E h).toExtMetric.IsLength)
    (hy : o1cfgAt p D E c ann E0 a C₀ H ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h ∈
      o1cfgGood K₀ ann p.ξ.1 c₁ Λ κ false) :
    h ∈ o1slackGood p D E c c₁ K₀ v σ j z Λ κ := by
  obtain ⟨τ, cert, eX, hτ, hcw, hrs, hcar, hcont, -, -⟩ := hy
  have hr : 0 < (64 : ℝ) ^ (j + σ) := zpow_pos (by norm_num) _
  have hs : 0 < i11RawUnit p c ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h := mul_pos hc (Real.exp_pos _)
  have hA := o1cfgAt_relA p D E c ann E0 a C₀ H hr.ne' (z + v (j + σ)) h hs
  have hB := o1cfgAt_relB p D E c ann E0 a C₀ H hr.ne' (z + v (j + σ)) h hs
  have hA' := o1cfg_rec_rel p D c _ _ h hWD hLD _ hA
  have hB' := o1cfg_rec_rel p E c _ _ h hWE hLE _ hB
  exact ⟨τ, cert.o1place (t18o1Aff (z + v (j + σ)) hr.ne') _ hc, _, hτ,
    o1cfg_certWith_placed D E hr hc c rfl p.ξ.1 c₁ τ _ h _ _ hA' hB' hcw,
    o1cfg_robustSlack_placed cert _ hc hrs, o1cfg_carrier_placed cert _ hr hc hcar,
    o1cfg_val_placed (t18o1Aff (z + v (j + σ)) hr.ne') hc hA' hcont⟩

/-- **§N4.1, the certified set**: almost surely, if the configuration at the level is in the unit certified set
(non-strict), the realization is certified at the level. Only Weyl scaling and the length property of the two
pre-strong rules are used (no canonicity, no `hv`). -/
theorem o1cfg_good_placed (p : Parameters) {D E : Rule p} (hD : PreStrong p D) (hE : PreStrong p E)
    (c : ℝ → ℝ) (ann : ℕ → Space p.d × ℝ) (E0 : Finset (Space p.d)) (a C₀ H c₁ : ℝ) (K₀ : T18C7Consts)
    (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d) (Λ κ : ℝ) (hc : 0 < c ((64 : ℝ) ^ (j + σ))) :
    ∀ᵐ h ∂i11Law p,
      o1cfgAt p D E c ann E0 a C₀ H ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h ∈
          o1cfgGood K₀ ann p.ξ.1 c₁ Λ κ false →
        h ∈ o1slackGood p D E c c₁ K₀ v σ j z Λ κ := by
  have hh := i11_isNormalizedLGF_id p
  filter_upwards [hD.weyl (i11Law p) id hh.1.isLGFPlusCont, hD.length (i11Law p) id hh.1.isLGFPlusCont,
    hE.weyl (i11Law p) id hh.1.isLGFPlusCont, hE.length (i11Law p) id hh.1.isLGFPlusCont]
    with h hWD hLD hWE hLE hy
  exact o1cfg_good_placed_at p D E c ann E0 a C₀ H c₁ K₀ v σ j z Λ κ h hc (fun f x y => hWD f x y) hLD
    (fun f x y => hWE f x y) hLE hy

/-- The profile's positivity discharges `hc` (`I11RescalingProfile`). -/
theorem o1cfg_good_placed_of_profile (p : Parameters) {D E : Rule p} (hD : PreStrong p D)
    (hE : PreStrong p E) {c : ℝ → ℝ} (hcp : I11RescalingProfile p E c) (ann : ℕ → Space p.d × ℝ)
    (E0 : Finset (Space p.d)) (a C₀ H c₁ : ℝ) (K₀ : T18C7Consts) (v : ℤ → Space p.d) (σ j : ℤ)
    (z : Space p.d) (Λ κ : ℝ) :
    ∀ᵐ h ∂i11Law p,
      o1cfgAt p D E c ann E0 a C₀ H ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h ∈
          o1cfgGood K₀ ann p.ξ.1 c₁ Λ κ false →
        h ∈ o1slackGood p D E c c₁ K₀ v σ j z Λ κ :=
  o1cfg_good_placed p hD hE c ann E0 a C₀ H c₁ K₀ v σ j z Λ κ (hcp _ (zpow_pos (by norm_num) _)).1

#print axioms o1cfg_event_placed
#print axioms o1cfg_good_placed
#print axioms o1cfg_good_placed_of_profile
#print axioms o1cfg_certWith_placed
#print axioms o1cfg_rec_rel

end PositiveQMetric
