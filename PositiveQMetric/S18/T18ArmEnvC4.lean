import PositiveQMetric.S18.T18WorkR4
import PositiveQMetric.S19.Rescaling
import PositiveQMetric.S13.Geodesics
import PositiveQMetric.S19.ShellMesh
import PositiveQMetric.S18.CappedDensity
import PositiveQMetric.S18.CappedToBuffered
import PositiveQMetric.S18.NormalizedExit
import PositiveQMetric.Interfaces.I11CanonicalRigidity
import HigherDimLQGMetric.Sphere.Var

/-!
# F4-Arms: the arm environment of field 4 — lemma L4 and its marginal (QAUDIT-9 §H2.5, §H4)

**Part 1 (lemma L4, PROVED).** `t18_harms_of_armEnv`: from `T18ArmEnv p D H α β z r h`
(`S18/T18WorkR4.lean:45`), R-El's eligible set (`t18ElR4 H α β ⊆ θ.base.El`) and the geometry of the
two arms of a recentred geodesic `P` at each designated contact (an *arm piece*: a `κ`-isometric
piece of `P` for the recentred metric, inside `θ.K` and inside `T18ArmEnv`'s region, with the
contact in `θ.A0` and the far end in `θ.A1`), the `harms` input of `t18pdc3bR4_designated`
holds. The incoming arm is read backward from the entrance contact, the outgoing arm forward from
the last visit; their clocks are their recentred lengths. Moduli come from `T18ArmEnv`, the speed
bound from the isometry (the arm metric `D[K]` is at most the length of a `K`-path:
`ExtMetric.weightedDistOn_le_weightedLen`; note that `t18pdc3bR4_dist_le_armMetric` is the
*opposite* inequality and cannot give the speed bound), the ends from the arm-piece data.
`t18_designated_of_armEnv` composes L4 with `t18pdc3bR4_designated`.

**Part 2 (the marginal, FALSE as typed).** `T18ArmEnvMarginal p D α β` is the arm marginal that
D1-R4's `t18d1r4_goodLevels_RW_of_restoreOn` takes as `h₃`. Under the consumer's own inputs
(`PreStrong`, a.s. bounded balls, `S18MiddleCrossingQuantileInput`, `0 < c 1`) it is false for all
`α β`: `t18_armEnv_failure_lower` (for every `H` the environment at `(0, 64^{J+1})` fails with
probability `> q/2` at some level, `q` = standard Gaussian mass of `(−∞, −1)`),
`t18_armEnv_marginal_false`, `t18_armEnv_h3_false`. Cause: `T18ArmEnv`'s region
`{cubicalRadius ≤ 2}` is the fixed cube at the origin while the metric is only multiplied by
`e^{−ξ h_r(z)}`; a shell crossing of the unit cube then has recentred length
`≈ e^{ξ(h_1(0) − h_r(0))}`, unbounded in probability as `r → 0`.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry ProbabilityTheory

/-! ## Isometric pieces -/

/-- A `κ`-isometric parametrization is `κ`-Lipschitz. -/
theorem t18ae_lip {E : Type*} [PseudoEMetricSpace E] {f : ℝ → E} {s : Set ℝ} {κ : ℝ}
    (hκ : 0 ≤ κ)
    (hgeo : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → edist (f x) (f y) = ENNReal.ofReal (κ * (y - x))) :
    LipschitzOnWith κ.toNNReal f s := by
  have key : ∀ x ∈ s, ∀ y ∈ s, x ≤ y →
      edist (f x) (f y) ≤ (κ.toNNReal : ℝ≥0∞) * edist x y := by
    intro x hx y hy hxy
    rw [hgeo x hx y hy hxy, edist_dist, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hxy), ENNReal.ofReal_mul hκ]
    rfl
  intro x hx y hy
  rcases le_total x y with hxy | hxy
  · exact key x hx y hy hxy
  · rw [edist_comm, edist_comm x]
    exact key y hy x hx hxy

/-- The length of a `κ`-isometric piece on a subinterval. -/
theorem t18ae_curveLength {E : Type*} [PseudoEMetricSpace E] {f : ℝ → E} {a b κ : ℝ}
    (hκ : 0 ≤ κ)
    (hgeo : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      edist (f x) (f y) = ENNReal.ofReal (κ * (y - x)))
    {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    curveLength f x y = ENNReal.ofReal (κ * (y - x)) := by
  apply le_antisymm
  · have hl := ((t18ae_lip hκ hgeo).mono (Icc_subset_Icc hax hyb)).comp_eVariationOn_le
      (g := id) (s := Icc x y) (mapsTo_id _)
    rw [eVariationOn_id_Icc] at hl
    calc curveLength f x y = eVariationOn (f ∘ id) (Icc x y) := rfl
      _ ≤ _ := hl
      _ = ENNReal.ofReal (κ * (y - x)) := by
        rw [ENNReal.ofReal_mul hκ]
        rfl
  · have := edist_le_curveLength f hxy
    rwa [hgeo x ⟨hax, hxy.trans hyb⟩ y ⟨hax.trans hxy, hyb⟩ hxy] at this

/-- An isometric parametrization of `[0, L]` has unit speed. -/
theorem t18ae_unitSpeed {E : Type*} [PseudoEMetricSpace E] {f : ℝ → E} {L : ℝ}
    (hgeo : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, x ≤ y → edist (f x) (f y) = ENNReal.ofReal (y - x)) :
    HasUnitSpeedOn f (Icc 0 L) := by
  have hgeo' : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, x ≤ y →
      edist (f x) (f y) = ENNReal.ofReal (1 * (y - x)) := by
    intro x hx y hy hxy
    rw [one_mul]
    exact hgeo x hx y hy hxy
  rw [HasUnitSpeedOn, hasConstantSpeedOnWith_iff_ordered]
  intro x hx y hy hxy
  rw [inter_eq_right.2 (Icc_subset_Icc hx.1 hy.2), NNReal.coe_one]
  exact t18ae_curveLength zero_le_one hgeo' hx.1 hxy hy.2

/-! ## Arm pieces of a recentred geodesic -/

/-- **An arm piece** of the path `P` on `[a, b]` for the metric `A`: `a < b`, `P` is
(Euclidean-)continuous on `[a, b]`, `κ`-isometric there for `A` (a geodesic piece run at speed
`κ`), stays inside the arm constraint `K`, and inside `T18ArmEnv`'s region
`{cubicalRadius ≤ 2}`. -/
def T18ArmPiece {d : ℕ} (A : ExtMetric (Space d)) (K : Set (Space d)) (κ : ℝ) (P : ℝ → Space d)
    (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn P (Icc a b) ∧
    (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → A (P x, P y) = ENNReal.ofReal (κ * (y - x))) ∧
    MapsTo P (Icc a b) K ∧ ∀ x ∈ Icc a b, cubicalRadius (P x) ≤ 2

theorem t18ae_affine_mem {a b : ℝ} (hab : a ≤ b) (u : unitInterval) :
    a + (u : ℝ) * (b - a) ∈ Icc a b := by
  have h0 := u.2.1
  have h1 := u.2.2
  constructor <;> nlinarith

/-- The forward code of the piece on `[a, b]`: `u ↦ P (a + u (b − a))`. -/
def t18aeCode {d : ℕ} (P : ℝ → Space d) {a b : ℝ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)) :
    C(unitInterval, Space d) :=
  ⟨fun u => P (a + (u : ℝ) * (b - a)),
    hP.comp_continuous (by fun_prop) (t18ae_affine_mem hab)⟩

@[simp] theorem t18aeCode_apply {d : ℕ} (P : ℝ → Space d) {a b : ℝ} (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b)) (u : unitInterval) :
    t18aeCode P hab hP u = P (a + (u : ℝ) * (b - a)) := rfl

theorem t18aeCode_zero {d : ℕ} (P : ℝ → Space d) {a b : ℝ} (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b)) : t18aeCode P hab hP 0 = P a := by
  simp

theorem t18aeCode_one {d : ℕ} (P : ℝ → Space d) {a b : ℝ} (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b)) : t18aeCode P hab hP 1 = P b := by
  simp

/-- The forward code of a `κ`-isometric piece (`κ > 0`) is a unit-speed geodesic of length
`κ (b − a)` in the sense of `T18UnitSpeedGeodesic`. -/
theorem t18ae_unitSpeedGeodesic {d : ℕ} (A : ExtMetric (Space d)) {P : ℝ → Space d}
    {a b κ : ℝ} (hκ : 0 < κ) (hab : a < b) (hP : ContinuousOn P (Icc a b))
    (hgeo : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → A (P x, P y) = ENNReal.ofReal (κ * (y - x))) :
    T18UnitSpeedGeodesic A (t18aeCode P hab.le hP) (κ * (b - a)) := by
  have hL : 0 < κ * (b - a) := mul_pos hκ (sub_pos.2 hab)
  refine ⟨hL, ?_, ?_⟩
  · -- on `[0, L]` the curve is `t ↦ P (a + t/κ)`
    have hval : ∀ t ∈ Icc 0 (κ * (b - a)),
        IccExtend zero_le_one (t18aeCode P hab.le hP) (t / (κ * (b - a))) = P (a + t / κ) := by
      intro t ht
      have hmem : t / (κ * (b - a)) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 hL.le, (div_le_one hL).2 ht.2⟩
      rw [IccExtend_of_mem _ _ hmem, t18aeCode_apply]
      have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
      congr 1
      field_simp
    have hmemP : ∀ t ∈ Icc 0 (κ * (b - a)), a + t / κ ∈ Icc a b := by
      intro t ht
      refine ⟨by have := div_nonneg ht.1 hκ.le; linarith, ?_⟩
      have : t / κ ≤ b - a := by rw [div_le_iff₀ hκ]; linarith [ht.2]
      linarith
    apply t18ae_unitSpeed
    intro x hx y hy hxy
    simp only [Function.comp_apply]
    rw [hval x hx, hval y hy, ExtMetric.edist_pt,
      hgeo _ (hmemP x hx) _ (hmemP y hy) (by have := div_le_div_of_nonneg_right hxy hκ.le; linarith)]
    congr 1
    field_simp
    ring
  · rw [t18aeCode_zero, t18aeCode_one]
    exact hgeo a (left_mem_Icc.2 hab.le) b (right_mem_Icc.2 hab.le) hab.le

/-- **Moduli from the arm environment**: the forward code of an arm piece (recentred metric) is
in the (13.16) class with the environment's constants. -/
theorem t18ae_modulus_of_armEnv {p : Parameters} {D : Rule p} {H α β : ℝ} {z : Space p.d}
    {r : ℝ} {h : Distribution p.d} (henv : T18ArmEnv p D H α β z r h)
    {K : Set (Space p.d)} {κ : ℝ} (hκ : 0 < κ) {P : ℝ → Space p.d} {a b : ℝ}
    (hpc : T18ArmPiece (D (t18wlRec r z h)).toExtMetric K κ P a b) :
    T18PDc3bModulus H α β (t18aeCode P hpc.1.le hpc.2.1, κ * (b - a)) := by
  obtain ⟨hab, hP, hgeo, -, hB⟩ := hpc
  refine henv _ _ (fun u => ?_) (t18ae_unitSpeedGeodesic _ hκ hab hP hgeo)
  rw [t18aeCode_apply]
  exact hB _ (t18ae_affine_mem hab.le u)

/-- (13.16) is invariant under reversal of the code. -/
theorem t18ae_modulus_rev {d : ℕ} {H α β : ℝ} {c : S17.ArmCode (Space d)}
    (hc : T18PDc3bModulus H α β c) : T18PDc3bModulus H α β (t18pdc3bRev c) := by
  intro s t
  have h := hc (unitInterval.symm s) (unitInterval.symm t)
  simp only [unitInterval.coe_symm_eq] at h
  have e : |(1 - (t : ℝ)) - (1 - (s : ℝ))| = |(t : ℝ) - s| := by
    rw [show (1 - (t : ℝ)) - (1 - (s : ℝ)) = -((t : ℝ) - s) by ring, abs_neg]
  rw [e] at h
  exact h

theorem t18ae_rev_apply {d : ℕ} (c : S17.ArmCode (Space d)) (u : unitInterval) :
    (t18pdc3bRev c).1 u = c.1 (unitInterval.symm u) := rfl

/-- **The arm metric along an arm piece**: `D[K](P x, P y) ≤ κ |y − x|` (the arm metric is at most
the length of a `K`-path). -/
theorem t18ae_armMetric_le {p : Parameters} (D : Rule p) (r : ℝ) (z : Space p.d)
    (K : Set (Space p.d)) (g : Distribution p.d) {P : ℝ → Space p.d} {a b κ : ℝ} (hκ : 0 ≤ κ)
    (hgeo : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      (D (t18wlRec r z g)).toExtMetric (P x, P y) = ENNReal.ofReal (κ * (y - x)))
    (hK : MapsTo P (Icc a b) K) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    t18pdc3bArmMetric D r z K g (P x) (P y) ≤ ENNReal.ofReal (κ * |y - x|) := by
  set A := (D (t18wlRec r z g)).toExtMetric with hA
  have hgeoE : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      edist ((A.pt ∘ P) x) ((A.pt ∘ P) y) = ENNReal.ofReal (κ * (y - x)) := hgeo
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      t18pdc3bArmMetric D r z K g (P x) (P y) ≤ ENNReal.ofReal (κ * (y - x)) := by
    intro x hx y hy hxy
    have hc : A.IsCurve P x y :=
      ⟨hxy, ((t18ae_lip hκ hgeoE).continuousOn).mono (Icc_subset_Icc hx.1 hy.2)⟩
    have hm : MapsTo P (Icc x y) K := hK.mono_left (Icc_subset_Icc hx.1 hy.2)
    calc t18pdc3bArmMetric D r z K g (P x) (P y)
        = A.weightedDistOn (fun _ => 1) K (P x, P y) := rfl
      _ ≤ A.weightedLen (fun _ => 1) P x y := A.weightedDistOn_le_weightedLen _ K hc hm
      _ ≤ ENNReal.ofReal 1 * curveLength (A.pt ∘ P) x y :=
          weightedLength_le_ofReal_mul_curveLength (fun _ _ => le_rfl)
      _ = curveLength (A.pt ∘ P) x y := by rw [ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (κ * (y - x)) := t18ae_curveLength hκ hgeoE hx.1 hxy hy.2
  rcases le_total x y with hxy | hxy
  · rw [abs_of_nonneg (sub_nonneg.2 hxy)]
    exact key x hx y hy hxy
  · rw [abs_of_nonpos (sub_nonpos.2 hxy), neg_sub]
    have hc : t18pdc3bArmMetric D r z K g (P x) (P y) = t18pdc3bArmMetric D r z K g (P y) (P x) :=
      weylDistOn_comm _ _
    rw [hc]
    exact key y hy x hx hxy

/-- A speed bound for any code whose points run affinely along an arm piece. -/
theorem t18ae_speed {d : ℕ} (δ : Space d → Space d → ℝ≥0∞) {P : ℝ → Space d} {a b κ : ℝ}
    (hκ : 0 ≤ κ) (hab : a ≤ b)
    (hδ : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, δ (P x) (P y) ≤ ENNReal.ofReal (κ * |y - x|))
    (c : C(unitInterval, Space d)) (φ : ℝ → ℝ) (hc : ∀ u : unitInterval, c u = P (φ u))
    (hφ : ∀ u : unitInterval, φ u ∈ Icc a b) (hφd : ∀ u v : ℝ, |φ v - φ u| = (b - a) * |v - u|) :
    Appendix.MetricSpeedBound δ (IccExtend zero_le_one c) (κ * (b - a)).toNNReal 0 1 := by
  intro s hs t ht
  rw [IccExtend_of_mem _ _ hs, IccExtend_of_mem _ _ ht, hc, hc]
  refine (hδ _ (hφ _) _ (hφ _)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [hφd, Real.coe_toNNReal _ (mul_nonneg hκ (sub_nonneg.2 hab)), Real.dist_eq,
    abs_sub_comm t s]
  ring

/-- **Eligibility of the two arms** (core of L4): an incoming arm piece on `[a₁, b₁]` (contact
`P b₁ ∈ A0`, far end `P a₁ ∈ A1`) read backward, and an outgoing arm piece on `[a₂, b₂]` (contact
`P a₂ ∈ A0`, far end `P b₂ ∈ A1`), whose forward codes are in the (13.16) class, give an eligible
pair at `h` for R-El, starting at `P b₁` and ending at `P a₂`. -/
theorem t18_eligible_of_pieces {p : Parameters} (D : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18PDc3bArmData p.d) {h : Distribution p.d} {H α β κ : ℝ} (hκ : 0 < κ)
    (hEl : t18ElR4 H α β ⊆ θ.base.El) {P : ℝ → Space p.d} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : T18ArmPiece (D (t18wlRec r z h)).toExtMetric θ.K κ P a₁ b₁)
    (h₂ : T18ArmPiece (D (t18wlRec r z h)).toExtMetric θ.K κ P a₂ b₂)
    (hA0₁ : P b₁ ∈ θ.A0) (hA1₁ : P a₁ ∈ θ.A1) (hA0₂ : P a₂ ∈ θ.A0) (hA1₂ : P b₂ ∈ θ.A1)
    (hmod₁ : T18PDc3bModulus H α β (t18aeCode P h₁.1.le h₁.2.1, κ * (b₁ - a₁)))
    (hmod₂ : T18PDc3bModulus H α β (t18aeCode P h₂.1.le h₂.2.1, κ * (b₂ - a₂))) :
    (h, (t18pdc3bRev (t18aeCode P h₁.1.le h₁.2.1, κ * (b₁ - a₁)),
      t18pdc3bRev (t18aeCode P h₂.1.le h₂.2.1, κ * (b₂ - a₂)))) ∈ t18pdc3bEligible D r z θ := by
  have hab₁ := h₁.1
  have hP₁ := h₁.2.1
  have hgeo₁ := h₁.2.2.1
  have hK₁ := h₁.2.2.2.1
  have hab₂ := h₂.1
  have hP₂ := h₂.2.1
  have hgeo₂ := h₂.2.2.1
  have hK₂ := h₂.2.2.2.1
  have hδ₁ := fun x hx y hy => t18ae_armMetric_le D r z θ.K h hκ.le hgeo₁ hK₁ (x := x) (y := y) hx hy
  have hδ₂ := fun x hx y hy => t18ae_armMetric_le D r z θ.K h hκ.le hgeo₂ hK₂ (x := x) (y := y) hx hy
  refine ⟨hEl ⟨t18ae_modulus_rev hmod₁, t18ae_modulus_rev (t18ae_modulus_rev hmod₂)⟩, ?_, ?_⟩
  · -- the incoming arm, read backward from the contact `P b₁`
    refine ⟨?_, ?_, ?_⟩
    · show t18aeCode P hab₁.le hP₁ (unitInterval.symm 0) ∈ θ.A0
      rw [unitInterval.symm_zero, t18aeCode_one]
      exact hA0₁
    · show t18aeCode P hab₁.le hP₁ (unitInterval.symm 1) ∈ θ.A1
      rw [unitInterval.symm_one, t18aeCode_zero]
      exact hA1₁
    · refine t18ae_speed _ hκ.le hab₁.le hδ₁ _ (fun u => a₁ + (1 - u) * (b₁ - a₁)) (fun u => ?_)
        (fun u => ?_) (fun u v => ?_)
      · show t18aeCode P hab₁.le hP₁ (unitInterval.symm u) = _
        rw [t18aeCode_apply, unitInterval.coe_symm_eq]
      · exact t18ae_affine_mem hab₁.le (unitInterval.symm u)
      · rw [show a₁ + (1 - v) * (b₁ - a₁) - (a₁ + (1 - u) * (b₁ - a₁)) =
          -((b₁ - a₁) * (v - u)) by ring, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.2 hab₁.le)]
  · -- the outgoing arm, read forward from the contact `P a₂`
    refine ⟨?_, ?_, ?_⟩
    · show t18aeCode P hab₂.le hP₂ (unitInterval.symm (unitInterval.symm 0)) ∈ θ.A0
      rw [unitInterval.symm_symm, t18aeCode_zero]
      exact hA0₂
    · show t18aeCode P hab₂.le hP₂ (unitInterval.symm (unitInterval.symm 1)) ∈ θ.A1
      rw [unitInterval.symm_symm, t18aeCode_one]
      exact hA1₂
    · refine t18ae_speed _ hκ.le hab₂.le hδ₂ _ (fun u => a₂ + u * (b₂ - a₂)) (fun u => ?_)
        (fun u => ?_) (fun u v => ?_)
      · show t18aeCode P hab₂.le hP₂ (unitInterval.symm (unitInterval.symm u)) = _
        rw [unitInterval.symm_symm, t18aeCode_apply]
      · exact t18ae_affine_mem hab₂.le u
      · rw [show a₂ + v * (b₂ - a₂) - (a₂ + u * (b₂ - a₂)) = (b₂ - a₂) * (v - u) by ring,
          abs_mul, abs_of_nonneg (sub_nonneg.2 hab₂.le)]

/-- **Lemma L4 (QAUDIT-9 §H2.5): `harms` from the arm environment.** If `T18ArmEnv` holds at
`(z, r)`, the label's eligible set contains R-El's modulus set, and at every designated entrance
`τ` of the path `P` into `Γ` the path has an incoming arm piece `[τ₁, τ]` (contact `P τ ∈ A0`, far
end `P τ₁ ∈ A1`) and an outgoing arm piece `[λ, l₁]` from the last visit `λ` (contact
`P λ ∈ A0`, far end `P l₁ ∈ A1`) — `κ`-isometric pieces of the recentred metric inside `K` and
inside the environment's region — then the `harms` hypothesis of `t18pdc3bR4_designated` holds. -/
theorem t18_harms_of_armEnv {p : Parameters} (D : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18PDc3bArmData p.d) {h : Distribution p.d} {H α β κ : ℝ} (hκ : 0 < κ)
    (henv : T18ArmEnv p D H α β z r h) (hEl : t18ElR4 H α β ⊆ θ.base.El)
    (P : ℝ → Space p.d) (L : ℝ) (Γ : Set (Space p.d))
    (hgeom : ∀ τ ∈ Ioo 0 L, P τ ∈ Γ → ∀ σ, 0 ≤ σ → σ < τ → (∀ s ∈ Ico σ τ, P s ∉ Γ) →
      (∃ τ₁, T18ArmPiece (D (t18wlRec r z h)).toExtMetric θ.K κ P τ₁ τ ∧
          P τ ∈ θ.A0 ∧ P τ₁ ∈ θ.A1) ∧
      (∃ l₁, T18ArmPiece (D (t18wlRec r z h)).toExtMetric θ.K κ P (s18pdLastVisit P L Γ) l₁ ∧
          P (s18pdLastVisit P L Γ) ∈ θ.A0 ∧ P l₁ ∈ θ.A1)) :
    ∀ τ ∈ Ioo 0 L, P τ ∈ Γ → ∀ σ, 0 ≤ σ → σ < τ → (∀ s ∈ Ico σ τ, P s ∉ Γ) →
      ∃ PQ, (h, PQ) ∈ t18pdc3bEligible D r z θ ∧ PQ.1.1 0 = P τ ∧
        PQ.2.1 1 = P (s18pdLastVisit P L Γ) := by
  intro τ hτ hΓ σ hσ0 hστ hgap
  obtain ⟨⟨τ₁, h₁, hA0₁, hA1₁⟩, ⟨l₁, h₂, hA0₂, hA1₂⟩⟩ := hgeom τ hτ hΓ σ hσ0 hστ hgap
  refine ⟨_, t18_eligible_of_pieces D r z θ hκ hEl h₁ h₂ hA0₁ hA1₁ hA0₂ hA1₂
    (t18ae_modulus_of_armEnv henv hκ h₁) (t18ae_modulus_of_armEnv henv hκ h₂), ?_, ?_⟩
  · show t18aeCode P h₁.1.le h₁.2.1 (unitInterval.symm 0) = P τ
    rw [unitInterval.symm_zero, t18aeCode_one]
  · show t18aeCode P h₂.1.le h₂.2.1 (unitInterval.symm 1) = _
    rw [unitInterval.symm_one, t18aeCode_zero]

/-- **L4 composed with `t18pdc3bR4_designated`**: R4-a's working event at the label, the arm
environment and the arm geometry give the core's insertion bound at every designated pair. -/
theorem t18_designated_of_armEnv {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18PDc3bArmData p.d) {h : Distribution p.d} (hh : h ∈ t18pdc3bEvent D E r z θ)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsc : (D (t18wlRec r z h)).toExtMetric = (D h).toExtMetric.scale c₀ hc₀)
    {ξ : ℝ} {f : Space p.d → ℝ} {S : Set (Space p.d)} (hUiS : θ.base.Ui ⊆ S)
    (hw : ∀ x ∈ θ.base.Ui, θ.base.w.toContinuousMap x = Real.exp (-ξ * f x))
    {H α β κ : ℝ} (hκ : 0 < κ) (henv : T18ArmEnv p D H α β z r h)
    (hEl : t18ElR4 H α β ⊆ θ.base.El) (P : ℝ → Space p.d) (L : ℝ) (Γ : Set (Space p.d))
    (hgeom : ∀ τ ∈ Ioo 0 L, P τ ∈ Γ → ∀ σ, 0 ≤ σ → σ < τ → (∀ s ∈ Ico σ τ, P s ∉ Γ) →
      (∃ τ₁, T18ArmPiece (D (t18wlRec r z h)).toExtMetric θ.K κ P τ₁ τ ∧
          P τ ∈ θ.A0 ∧ P τ₁ ∈ θ.A1) ∧
      (∃ l₁, T18ArmPiece (D (t18wlRec r z h)).toExtMetric θ.K κ P (s18pdLastVisit P L Γ) l₁ ∧
          P (s18pdLastVisit P L Γ) ∈ θ.A0 ∧ P l₁ ∈ θ.A1)) :
    ∀ τ ∈ Ioo 0 L, P τ ∈ Γ → ∀ σ, 0 ≤ σ → σ < τ → (∀ s ∈ Ico σ τ, P s ∉ Γ) →
      (D h).toExtMetric.weightedDistOn (fun x => Real.exp (-ξ * f x)) S
        (P τ, P (s18pdLastVisit P L Γ)) < ENNReal.ofReal (θ.base.a / c₀ / 2) :=
  t18pdc3bR4_designated D E r z θ hh hc₀ hsc hUiS hw P L Γ
    (t18_harms_of_armEnv D r z θ hκ henv hEl P L Γ hgeom)

/-- **Scaling bridge for the arm pieces**: a unit-speed isometric piece of `D h` is a `c₀`-isometric
piece of the recentred metric `c₀ · D h` (the common path, recentred). -/
theorem t18ae_isom_scale {p : Parameters} (D : Rule p) (r : ℝ) (z : Space p.d)
    {h : Distribution p.d} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsc : (D (t18wlRec r z h)).toExtMetric = (D h).toExtMetric.scale c₀ hc₀)
    {P : ℝ → Space p.d} {a b : ℝ}
    (hgeo : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → (D h).toExtMetric (P x, P y) =
      ENNReal.ofReal (y - x)) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      (D (t18wlRec r z h)).toExtMetric (P x, P y) = ENNReal.ofReal (c₀ * (y - x)) := by
  intro x hx y hy hxy
  rw [hsc, ExtMetric.scale_apply, hgeo x hx y hy hxy, ENNReal.ofReal_mul hc₀.le]

/-! ## Part 2: the arm marginal as typed is FALSE

`T18ArmEnv p D H α β z r h` (`S18/T18WorkR4.lean:45`) recentres the metric only by the additive
constant `h_r(z)` (`t18wlRec r z h = h − h_r(z)`, so the metric is `e^{−ξ h_r(z)} · D h`,
`t18wl_rec_eq_scale_ae`), but its region `{cubicalRadius ≤ 2}` is the fixed cube of side 4 at the
origin, not the recentred ball `{ρ(· − z) ≤ 2r}` that QAUDIT-9 §H2.1 describes ("local, field in
`ball(z, 2·64^{j+1})`"). Hence at the site `z = 0` and a small radius `r`, a shell crossing of
`D h` between `{ρ = 1}` and `{ρ = 2}` (which exists a.s. and has length at least the lower
crossing quantile `aH · s_1(0)`) is a geodesic of the region whose recentred length is
`e^{ξ(h_1(0) − h_r(0))} · aH c(1)`; `T18ArmEnv` caps it by `|H| (3√d)^{|β|}`
(`t18_armEnv_crossing_bound`), while `h_r(0) − h_1(0)` is a centred Gaussian of variance
`log(1/r) + O(1)`. So the failure probability at `(0, 64^{J+1})` is at least the standard Gaussian
mass of `(−∞, −1)` minus the crossing quantile, for every `H` and `J` small enough: no `H` gives the
uniform marginal (`t18_armEnv_marginal_false`). The inputs are exactly those the consumer chain
already carries (`PreStrong`, a.s. bounded balls, `S18MiddleCrossingQuantileInput`, `0 < c 1`). -/

/-- **The target (2) as typed**: the arm marginal that D1-R4's `t18d1r4_goodLevels_RW_of_restoreOn`
takes as its hypothesis `h₃` (with `W₃ h z J := T18ArmEnv p D H α β z (64^{J+1}) h`): for every
failure level `q₃ > 0` some modulus constant `H` makes the arm environment fail with probability
at most `q₃` at every level `J` and every site `z`. -/
def T18ArmEnvMarginal (p : Parameters) (D : Rule p) (α β : ℝ) : Prop :=
  ∀ q₃ : ℝ, 0 < q₃ → ∃ H : ℝ, ∀ J : ℤ,
    J ∈ t18pdbGoodLevels p q₃ (fun h z J => T18ArmEnv p D H α β z ((64 : ℝ) ^ (J + 1)) h)

/-- `x ^ β ≤ M ^ |β|` on `[1, M]`. -/
theorem t18ae_rpow_le {x M β : ℝ} (hx : 1 ≤ x) (hxM : x ≤ M) : x ^ β ≤ M ^ |β| := by
  rcases le_total 0 β with hβ | hβ
  · rw [abs_of_nonneg hβ]
    exact Real.rpow_le_rpow (by linarith) hxM hβ
  · calc x ^ β ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx hβ
      _ ≤ M ^ |β| := Real.one_le_rpow (hx.trans hxM) (abs_nonneg β)

/-- **What `T18ArmEnv` forces on a shell crossing** (deterministic). If the arm environment holds
at `(z, r)`, the recentred metric is `c₀ · D h`, `D h` has the lower crossing `m` of the shell
`{1 ≤ ρ ≤ 2}` at the origin, and an isometric (unit-speed geodesic) path of `D h` runs from
`{ρ ≤ 1}` to `{ρ ≥ 2}`, then `c₀ m ≤ |H| (3√d)^{|β|}` — whatever `(z, r)` is: the region of
`T18ArmEnv` is the fixed cube `{ρ ≤ 2}`. -/
theorem t18_armEnv_crossing_bound {p : Parameters} (D : Rule p) {H α β : ℝ} {z : Space p.d}
    {r : ℝ} {h : Distribution p.d} (henv : T18ArmEnv p D H α β z r h) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsc : (D (t18wlRec r z h)).toExtMetric = (D h).toExtMetric.scale c₀ hc₀)
    {m : ℝ} (hcr : MiddleShellLowerCrossing (D h).toExtMetric 0 1 m)
    (γ : ℝ → Space p.d) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hγc : ContinuousOn γ (Icc 0 ℓ))
    (hγi : ∀ s ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 ℓ, (D h).toExtMetric (γ s, γ t) = ENNReal.ofReal |s - t|)
    (h0 : cubicalRadius (γ 0) ≤ 1) (h1 : 2 ≤ cubicalRadius (γ ℓ)) :
    c₀ * m ≤ |H| * (3 * Real.sqrt p.d) ^ |β| := by
  obtain ⟨t₁, t₂, ht₁, ht₁₂, ht₂, hf₁, hf₂, hmid⟩ := s19_exists_crossing_subinterval hℓ
    (continuous_cubicalRadius.comp_continuousOn hγc) one_lt_two h0 h1
  simp only [Function.comp_apply] at hf₁ hf₂ hmid
  have hlt : t₁ < t₂ := by
    rcases eq_or_lt_of_le ht₁₂ with he | hl
    · exfalso
      rw [he] at hf₁
      linarith
    · exact hl
  have hsub : Icc t₁ t₂ ⊆ Icc 0 ℓ := Icc_subset_Icc ht₁ ht₂
  have hgeo : ∀ x ∈ Icc t₁ t₂, ∀ y ∈ Icc t₁ t₂, x ≤ y →
      (D h).toExtMetric (γ x, γ y) = ENNReal.ofReal (y - x) := by
    intro x hx y hy hxy
    rw [hγi x (hsub hx) y (hsub hy), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
  have hpc : T18ArmPiece (D (t18wlRec r z h)).toExtMetric univ c₀ γ t₁ t₂ :=
    ⟨hlt, hγc.mono hsub, t18ae_isom_scale D r z hc₀ hsc hgeo, mapsTo_univ _ _,
      fun x hx => (hmid x hx).2⟩
  have hmod := (t18ae_modulus_of_armEnv henv hc₀ hpc 0 1).2
  simp only [t18aeCode_zero, t18aeCode_one, Set.Icc.coe_one, Set.Icc.coe_zero, sub_zero,
    abs_one, mul_one] at hmod
  -- the Euclidean displacement lies in `[1, 3√d]`
  have hΔlo : 1 ≤ ‖γ t₂ - γ t₁‖ := by
    have h1' := cubicalRadius_sub_le (γ t₂) (γ t₁) 0
    simp only [sub_zero] at h1'
    linarith [cubicalRadius_le_norm (γ t₂ - γ t₁)]
  have hΔhi : ‖γ t₂ - γ t₁‖ ≤ 3 * Real.sqrt p.d := by
    have h1' := cubicalRadius_sub_le (γ t₂) 0 (γ t₁)
    rw [cubicalRadius_sub_comm 0 (γ t₁)] at h1'
    simp only [sub_zero] at h1'
    have h2' := norm_le_sqrt_mul_cubicalRadius (γ t₂ - γ t₁)
    have hs : 0 ≤ Real.sqrt p.d := Real.sqrt_nonneg _
    nlinarith
  -- the crossing bound gives `m ≤ t₂ − t₁`
  have hm : m ≤ t₂ - t₁ := by
    have hc := hcr (γ t₁) (γ t₂) (by rw [sub_zero]; exact hf₁) (by rw [sub_zero]; linarith)
    rw [hgeo t₁ (left_mem_Icc.2 ht₁₂) t₂ (right_mem_Icc.2 ht₁₂) ht₁₂] at hc
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 ht₁₂)).1 hc
  have hpow := t18ae_rpow_le (β := β) hΔlo hΔhi
  have hnn : 0 ≤ ‖γ t₂ - γ t₁‖ ^ β := Real.rpow_nonneg (norm_nonneg _) _
  calc c₀ * m ≤ c₀ * (t₂ - t₁) := mul_le_mul_of_nonneg_left hm hc₀.le
    _ ≤ H * ‖γ t₂ - γ t₁‖ ^ β := hmod
    _ ≤ |H| * ‖γ t₂ - γ t₁‖ ^ β := mul_le_mul_of_nonneg_right (le_abs_self H) hnn
    _ ≤ |H| * (3 * Real.sqrt p.d) ^ |β| := mul_le_mul_of_nonneg_left hpow (abs_nonneg H)

/-- **A shell crossing geodesic exists almost surely** (`PreStrong`: length space and finite set
distances; a.s. bounded balls; S13's geodesic existence `S13.exists_unit_geodesic`): a unit-speed
isometric `D h`-path from `{ρ ≤ 1}` to `{ρ ≥ 2}`. -/
theorem t18_ae_crossingGeodesic (p : Parameters) {D : Rule p} (hDpre : PreStrong p D)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric) :
    ∀ᵐ h ∂i11Law p, ∃ (γ : ℝ → Space p.d) (ℓ : ℝ), 0 ≤ ℓ ∧ ContinuousOn γ (Icc 0 ℓ) ∧
      (∀ s ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 ℓ, (D h).toExtMetric (γ s, γ t) = ENNReal.ofReal |s - t|) ∧
      cubicalRadius (γ 0) ≤ 1 ∧ 2 ≤ cubicalRadius (γ ℓ) := by
  have hd0 : 0 < p.d := by have := p.dimension; omega
  have hid := (i11_isNormalizedLGF_id p).1
  set v : Space p.d := HigherDimLFPP.e₁ p.d
  have hv : ‖v‖ = 1 := HigherDimLFPP.norm_e₁ hd0
  have hv0 : v ≠ 0 := HigherDimLFPP.e₁_ne_zero hd0
  let K₁ : Set (Space p.d) := Metric.closedBall 0 1
  let K₂ : Set (Space p.d) := Metric.closedBall ((4 : ℝ) • v) 1
  have hK₁c : IsCompact K₁ := isCompact_closedBall _ _
  have hK₂c : IsCompact K₂ := isCompact_closedBall _ _
  have hK₁n : IsConnected K₁ :=
    (convex_closedBall _ _).isConnected (Metric.nonempty_closedBall.mpr zero_le_one)
  have hK₂n : IsConnected K₂ :=
    (convex_closedBall _ _).isConnected (Metric.nonempty_closedBall.mpr zero_le_one)
  have hK₁t : K₁.Nontrivial := by
    refine ⟨0, Metric.mem_closedBall_self zero_le_one, v, ?_, fun h => hv0 h.symm⟩
    simp [K₁, Metric.mem_closedBall, hv]
  have hK₂t : K₂.Nontrivial := by
    refine ⟨(4 : ℝ) • v, Metric.mem_closedBall_self zero_le_one, (4 : ℝ) • v + v, ?_, ?_⟩
    · simp [K₂, Metric.mem_closedBall, hv]
    · intro h
      apply hv0
      have := congrArg (fun z => z - (4 : ℝ) • v) h
      simpa using this.symm
  have hdisj : Disjoint K₁ K₂ := by
    apply Metric.closedBall_disjoint_closedBall
    rw [dist_eq_norm, zero_sub, norm_neg, norm_smul, hv]
    norm_num
  have hK₁r : ∀ x ∈ K₁, cubicalRadius x ≤ 1 := by
    intro x hx
    refine (cubicalRadius_le_norm x).trans ?_
    have : dist x 0 ≤ 1 := hx
    rwa [dist_zero_right] at this
  have hv4 : 4 ≤ cubicalRadius ((4 : ℝ) • v) := by
    have hle := norm_le_pi_norm (fun i : Fin p.d => ((4 : ℝ) • v) i) ⟨0, hd0⟩
    have he : ((4 : ℝ) • v) ⟨0, hd0⟩ = 4 := by
      simp [v, HigherDimLFPP.e₁]
    unfold cubicalRadius
    rw [he] at hle
    simpa using hle
  have hK₂r : ∀ y ∈ K₂, 2 ≤ cubicalRadius y := by
    intro y hy
    have h1 := cubicalRadius_sub_le ((4 : ℝ) • v) y 0
    have h2 : cubicalRadius ((4 : ℝ) • v - y) ≤ 1 := by
      refine (cubicalRadius_le_norm _).trans ?_
      have : dist y ((4 : ℝ) • v) ≤ 1 := hy
      rwa [dist_comm, dist_eq_norm] at this
    simp only [sub_zero] at h1
    linarith
  filter_upwards [hDpre.length (i11Law p) id hid.isLGFPlusCont, hBD,
    hDpre.set_finite (i11Law p) id hid.isLGFPlusCont ⊤ isConnected_univ K₁ K₂ hK₁c hK₂c hK₁n hK₂n
      hK₁t hK₂t (subset_univ _) (subset_univ _) hdisj] with h hL hB hω
  unfold internalSetDist at hω
  obtain ⟨x, hω⟩ := iInf_lt_iff.mp hω
  obtain ⟨hx, hω⟩ := iInf_lt_iff.mp hω
  obtain ⟨y, hω⟩ := iInf_lt_iff.mp hω
  obtain ⟨hy, hω⟩ := iInf_lt_iff.mp hω
  have hfin : (D h) (x, y) < ⊤ := by
    refine lt_of_le_of_lt ?_ hω
    exact LQGMetric.MetricGeometry.edist_le_internalEDist
      ((D h).toExtMetric.pt '' ((⊤ : TopologicalSpace.Opens (Space p.d)) : Set (Space p.d)))
      ((D h).toExtMetric.pt x) ((D h).toExtMetric.pt y)
  obtain ⟨γ, hγ0, hγ1, hγc, hγi⟩ := S13.exists_unit_geodesic (D h) hL hB hfin
  refine ⟨γ, ((D h) (x, y)).toReal, ENNReal.toReal_nonneg, hγc, hγi, ?_, ?_⟩
  · rw [hγ0]
    exact hK₁r x hx
  · rw [hγ1]
    exact hK₂r y hy

/-- The standard Gaussian mass of `(−∞, −1)` is positive. -/
theorem t18ae_gauss_pos : 0 < (gaussianReal 0 1 (Iio (-1 : ℝ))).toReal := by
  have hne : gaussianReal 0 1 (Iio (-1 : ℝ)) ≠ 0 := by
    intro h0
    have hv := gaussianReal_absolutelyContinuous' (0 : ℝ) (one_ne_zero) h0
    rw [Real.volume_Iio] at hv
    exact ENNReal.top_ne_zero hv
  exact ENNReal.toReal_pos hne (measure_ne_top _ _)

/-- The lower tail of a centred Gaussian of variance `v ≥ T²` dominates the standard mass of
`(−∞, −1)`. -/
theorem t18ae_gauss_tail {v T : ℝ} (hv : 0 < v) (hT : T ^ 2 ≤ v) :
    gaussianReal 0 1 (Iio (-1 : ℝ)) ≤ gaussianReal 0 v.toNNReal (Iio (-T)) := by
  have hmap : (gaussianReal 0 1).map (fun x => Real.sqrt v * x) = gaussianReal 0 v.toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [Real.sq_sqrt hv.le, Real.coe_toNNReal _ hv.le]
  rw [← hmap, Measure.map_apply (measurable_const_mul _) measurableSet_Iio]
  refine measure_mono fun x hx => ?_
  simp only [mem_preimage, mem_Iio] at hx ⊢
  have hs : |T| ≤ Real.sqrt v := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hT
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have : Real.sqrt v * x < -Real.sqrt v := by nlinarith
  linarith [le_abs_self T]

/-- **The sphere average at small radius is not tight relative to the unit sphere** (normalized
LGF, `Var(h_r(0) − h_1(0)) = log(1/r) + O(1)`, centred Gaussian): for every `T` some level `J`
has `P(h_{64^{J+1}}(0) − h_1(0) < −T)` at least the standard Gaussian mass of `(−∞, −1)`. -/
theorem t18ae_sphereAvg_tail (p : Parameters) (T : ℝ) :
    ∃ J : ℤ, gaussianReal 0 1 (Iio (-1 : ℝ)) ≤
      i11Law p {h | sphereAvg h ((64 : ℝ) ^ (J + 1)) 0 - sphereAvg h 1 0 < -T} := by
  have hd := i11_two_le_dim p
  obtain ⟨K, hK⟩ := exists_abs_variance_sphereAvg_sub_sub_log_le hd (1 : ℝ)
  have hid := (i11_isNormalizedLGF_id p).1
  have hlog64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt ((T ^ 2 + |K| + 1) / Real.log 64)
  refine ⟨-(n : ℤ) - 1, ?_⟩
  set r : ℝ := (64 : ℝ) ^ (-(n : ℤ) - 1 + 1) with hr
  have hr' : r = ((64 : ℝ) ^ n)⁻¹ := by
    rw [hr, show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring, zpow_neg, zpow_natCast]
  have hr0 : 0 < r := by rw [hr']; positivity
  have hr1 : r ≤ 1 := by
    rw [hr']
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hlogr : Real.log (1 / r) = n * Real.log 64 := by
    rw [hr', one_div, inv_inv, Real.log_pow]
  have hvar := hK hid hr0 hr1 (0 : Space p.d) (0 : Space p.d) (by simp)
  rw [hlogr] at hvar
  set X : Distribution p.d → ℝ := fun ω => sphereAvg (id ω) r 0 - sphereAvg (id ω) 1 0 with hX
  have hvX : T ^ 2 + 1 ≤ Var[X; i11Law p] := by
    have h1 : T ^ 2 + |K| + 1 < n * Real.log 64 := by
      rwa [div_lt_iff₀ hlog64] at hn
    have h2 := (abs_le.1 hvar).1
    have h3 := le_abs_self K
    change T ^ 2 + 1 ≤ Var[fun ω => sphereAvg (id ω) r 0 - sphereAvg (id ω) 1 0; i11Law p]
    linarith
  obtain ⟨hG, hmean⟩ := hid.hasGaussianLaw_sphereAvg_sub hd hr0 one_pos (0 : Space p.d)
    (0 : Space p.d)
  have hmap := hG.map_eq_gaussianReal
  rw [hmean] at hmap
  have hset : {h : Distribution p.d | sphereAvg h r 0 - sphereAvg h 1 0 < -T} =
      X ⁻¹' Iio (-T) := rfl
  rw [hset, ← Measure.map_apply_of_aemeasurable hG.aemeasurable measurableSet_Iio, hmap]
  exact t18ae_gauss_tail (by nlinarith) (by nlinarith)

/-- **The arm environment fails with probability bounded below, for every modulus constant.**
Under the inputs the consumer chain already carries (D1-R4's `t18d1r4_goodLevels_RW_of_restoreOn`
takes `PreStrong`, a.s. bounded balls and the crossing quantile `S18MiddleCrossingQuantileInput`;
`0 < c 1` for the profile), with `q₃ = q/2`, `q` the standard Gaussian mass of `(−∞, −1)`: for
every `H` (and every `α β`) the arm environment at the site `0` fails with probability `> q₃` at
some level `J`. -/
theorem t18_armEnv_failure_lower (p : Parameters) {D : Rule p} (hDpre : PreStrong p D)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric) (c : ℝ → ℝ)
    (hc1 : 0 < c 1)
    (hcross : S18MiddleCrossingQuantileInput (i11Law p) (i11Metric D) (i11RawUnit p c))
    (α β : ℝ) : ∃ q₃ : ℝ, 0 < q₃ ∧ ∀ H : ℝ, ∃ J : ℤ,
      ENNReal.ofReal q₃ < i11Law p {h | ¬ T18ArmEnv p D H α β 0 ((64 : ℝ) ^ (J + 1)) h} := by
  set q : ℝ := (gaussianReal 0 1 (Iio (-1 : ℝ))).toReal with hq
  have hq0 : 0 < q := t18ae_gauss_pos
  have hgq : gaussianReal 0 1 (Iio (-1 : ℝ)) = ENNReal.ofReal q :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  refine ⟨q / 2, by positivity, fun H => ?_⟩
  obtain ⟨aH, haH, hcr⟩ := hcross q hq0
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hpos : 0 < aH * c 1 := mul_pos haH hc1
  set B : ℝ := |H| * (3 * Real.sqrt p.d) ^ |β| with hB
  have hB0 : 0 ≤ B := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
  set T : ℝ := Real.log ((B + 1) / (aH * c 1)) / p.ξ.1 with hT
  obtain ⟨J, hJ⟩ := t18ae_sphereAvg_tail p T
  refine ⟨J, ?_⟩
  set r : ℝ := (64 : ℝ) ^ (J + 1) with hr
  by_contra hlev'
  have hlev : i11Law p {h | ¬ T18ArmEnv p D H α β 0 r h} ≤ ENNReal.ofReal (q / 2) :=
    not_lt.1 hlev'
  let G : Distribution p.d → Prop := fun h =>
    (∀ (r : ℝ) (z : Space p.d), (D (t18wlRec r z h)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * -sphereAvg h r z)) (Real.exp_pos _)) ∧
    ∃ (γ : ℝ → Space p.d) (ℓ : ℝ), 0 ≤ ℓ ∧ ContinuousOn γ (Icc 0 ℓ) ∧
      (∀ s ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 ℓ, (D h).toExtMetric (γ s, γ t) = ENNReal.ofReal |s - t|) ∧
      cubicalRadius (γ 0) ≤ 1 ∧ 2 ≤ cubicalRadius (γ ℓ)
  have hgood : ∀ᵐ h ∂i11Law p, G h :=
    (t18wl_rec_eq_scale_ae p D hDpre).and (t18_ae_crossingGeodesic p hDpre hBD)
  have hnull : i11Law p {h | ¬ G h} = 0 := ae_iff.1 hgood
  have hincl : {h : Distribution p.d | sphereAvg h r 0 - sphereAvg h 1 0 < -T} ⊆
      {h | ¬ T18ArmEnv p D H α β 0 r h} ∪
        {h | ¬ MiddleShellLowerCrossing (i11Metric D h) 0 1 (aH * i11RawUnit p c 1 0 h)} ∪
        {h | ¬ G h} := by
    intro h hX
    simp only [mem_ofPred_eq] at hX
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
    obtain ⟨⟨henv, hcrh⟩, hsc, γ, ℓ, hℓ, hγc, hγi, h0, h1⟩ := hnot
    have hb := t18_armEnv_crossing_bound D henv (Real.exp_pos _) (hsc r 0) hcrh γ hℓ hγc hγi
      h0 h1
    have hkey : (B + 1) / (aH * c 1) <
        Real.exp (p.ξ.1 * (sphereAvg h 1 0 - sphereAvg h r 0)) := by
      rw [← Real.exp_log (div_pos (by linarith) hpos)]
      apply Real.exp_lt_exp.2
      have h1' : T < sphereAvg h 1 0 - sphereAvg h r 0 := by linarith
      calc Real.log ((B + 1) / (aH * c 1)) = p.ξ.1 * T := by
            rw [hT]
            field_simp
        _ < p.ξ.1 * (sphereAvg h 1 0 - sphereAvg h r 0) := mul_lt_mul_of_pos_left h1' hξ
    have he : Real.exp (p.ξ.1 * -sphereAvg h r 0) * (aH * i11RawUnit p c 1 0 h) =
        aH * c 1 * Real.exp (p.ξ.1 * (sphereAvg h 1 0 - sphereAvg h r 0)) := by
      simp only [i11RawUnit]
      rw [show p.ξ.1 * (sphereAvg h 1 0 - sphereAvg h r 0) =
        p.ξ.1 * sphereAvg h 1 0 + p.ξ.1 * -sphereAvg h r 0 by ring, Real.exp_add]
      ring
    rw [he] at hb
    have hk2 := (div_lt_iff₀ hpos).1 hkey
    nlinarith
  have hm := measure_mono (μ := i11Law p) hincl
  have hu : ∀ A B C : Set (Distribution p.d),
      i11Law p (A ∪ B ∪ C) ≤ i11Law p A + i11Law p B + i11Law p C := by
    intro A B C
    calc i11Law p (A ∪ B ∪ C) ≤ i11Law p (A ∪ B) + i11Law p C := measure_union_le _ _
      _ ≤ i11Law p A + i11Law p B + i11Law p C := by
          gcongr
          exact measure_union_le _ _
  have htot : ENNReal.ofReal q ≤ ENNReal.ofReal (q / 2) + ENNReal.ofReal (q / 8) + 0 := by
    rw [← hgq]
    calc gaussianReal 0 1 (Iio (-1 : ℝ))
        ≤ i11Law p {h | sphereAvg h r 0 - sphereAvg h 1 0 < -T} := hJ
      _ ≤ _ := hm.trans (hu _ _ _)
      _ ≤ _ := by
          gcongr
          · exact hcr 1 one_pos
          · exact hnull.le
  rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at htot
  linarith

/-- **Target (2) as typed is FALSE**: under the same inputs, no `H` gives the uniform arm marginal
`T18ArmEnvMarginal p D α β` (the hypothesis `h₃` of `t18d1r4_goodLevels_RW_of_restoreOn` fails for
every `H` at every failure level `q₃ ≤ q/2`). -/
theorem t18_armEnv_marginal_false (p : Parameters) {D : Rule p} (hDpre : PreStrong p D)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric) (c : ℝ → ℝ)
    (hc1 : 0 < c 1)
    (hcross : S18MiddleCrossingQuantileInput (i11Law p) (i11Metric D) (i11RawUnit p c))
    (α β : ℝ) : ¬ T18ArmEnvMarginal p D α β := by
  intro hM
  obtain ⟨q₃, hq₃, hfail⟩ := t18_armEnv_failure_lower p hDpre hBD c hc1 hcross α β
  obtain ⟨H, hH⟩ := hM q₃ hq₃
  obtain ⟨J, hJ⟩ := hfail H
  exact absurd (hJ.trans_le (hH J 0)) (lt_irrefl _)

/-- **The consumer's hypothesis `h₃` fails at every small level** (D1-R4's exact shape, with
`W₃ h z J := T18ArmEnv p D H α β z (64^{J+1}) h`). -/
theorem t18_armEnv_h3_false (p : Parameters) {D : Rule p} (hDpre : PreStrong p D)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric) (c : ℝ → ℝ)
    (hc1 : 0 < c 1)
    (hcross : S18MiddleCrossingQuantileInput (i11Law p) (i11Metric D) (i11RawUnit p c))
    (α β : ℝ) : ∃ q₃ : ℝ, 0 < q₃ ∧ ∀ q' : ℝ, q' ≤ q₃ → ∀ H : ℝ,
      ¬ ∀ J : ℤ, J ∈ t18pdbGoodLevels p q'
        (fun h z J => T18ArmEnv p D H α β z ((64 : ℝ) ^ (J + 1)) h) := by
  obtain ⟨q₃, hq₃, hfail⟩ := t18_armEnv_failure_lower p hDpre hBD c hc1 hcross α β
  refine ⟨q₃, hq₃, fun q' hq' H hall => ?_⟩
  obtain ⟨J, hJ⟩ := hfail H
  have h1 := hall J 0
  have h2 : ENNReal.ofReal q' ≤ ENNReal.ofReal q₃ := ENNReal.ofReal_le_ofReal hq'
  exact absurd (hJ.trans_le (h1.trans h2)) (lt_irrefl _)

end PositiveQMetric

end

#print axioms PositiveQMetric.t18ae_lip
#print axioms PositiveQMetric.t18ae_curveLength
#print axioms PositiveQMetric.t18ae_unitSpeed
#print axioms PositiveQMetric.t18ae_unitSpeedGeodesic
#print axioms PositiveQMetric.t18ae_modulus_of_armEnv
#print axioms PositiveQMetric.t18ae_modulus_rev
#print axioms PositiveQMetric.t18ae_armMetric_le
#print axioms PositiveQMetric.t18ae_speed
#print axioms PositiveQMetric.t18_eligible_of_pieces
#print axioms PositiveQMetric.t18_harms_of_armEnv
#print axioms PositiveQMetric.t18_designated_of_armEnv
#print axioms PositiveQMetric.t18ae_isom_scale
#print axioms PositiveQMetric.T18ArmEnvMarginal
#print axioms PositiveQMetric.t18ae_rpow_le
#print axioms PositiveQMetric.t18_armEnv_crossing_bound
#print axioms PositiveQMetric.t18_ae_crossingGeodesic
#print axioms PositiveQMetric.t18ae_gauss_pos
#print axioms PositiveQMetric.t18ae_gauss_tail
#print axioms PositiveQMetric.t18ae_sphereAvg_tail
#print axioms PositiveQMetric.t18_armEnv_failure_lower
#print axioms PositiveQMetric.t18_armEnv_marginal_false
#print axioms PositiveQMetric.t18_armEnv_h3_false
