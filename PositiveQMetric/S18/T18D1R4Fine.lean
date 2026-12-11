import PositiveQMetric.S18.T18D1R4
import PositiveQMetric.S13.FineLabels
import PositiveQMetric.S13.WeylShell
import PositiveQMetric.S13.WeightedGeometry
import PositiveQMetric.S14.Locality
import PositiveQMetric.S18.CappedDensity
import HigherDimLQGMetric.Field.SphereBump
import HigherDimLQGMetric.Sphere.Conv
import LQGMetric.Meas.UM

/-!
# D1-R4 (part 2): T18-TA's fine transfer, proved for the capped event

`T18TAFineTransferOn` (simultaneous Weyl scaling with locality, the middle step of Lemma 13.28's
proof) is proved here for every pair of strong rules with a.s. bounded balls, with
* the strict event `SW` = the reverse capped event `s18CappedEvent` (Lemma 13.29's output), and
* the relaxed event `RW` = the distance form of the reverse witness with reserve `ρ ∈ (0,1)`
  (`T18D1R4DistRW`: threshold `ρ b₂`, cap `ARev / ρ`, raw unit `s_{64^j}(x)`).

Route.
1. Weyl scaling on internal metrics (`t18d1r4_weyl_internal`) and an exact arithmetic transfer of
   the witness (`t18d1r4_distWitness_transfer`); the raw unit moves by the sphere average of the
   coarse field (`t18d1r4_unit_rel`). Oscillation `≤ δ` on the footprint costs `e^{2ξδ}` per step;
   `δ = −log ρ / (4ξ)` is independent of `η`.
2. The fine event: the distance witness of the fine field with intermediate constants
   (`t18d1r4FineEv`). It is universally measurable (a projection over point pairs of a Borel set
   built from A.2's constrained speed infimum; `t18d1r4_uMeasurable_fineEv`) and it is constant on
   the fibres of the restriction to the footprint, on the locality event of both rules
   (`t18d1r4_fineEv_congr`).
3. Lemma A.8 (`S13.local_version_factor`) on the law of the pair (fine field, coarse field), the
   rule axioms applied to that pair as in `S13.shifted_cross_local_version`, gives a version of the
   fine event measurable for `fieldSigmaOn F (ball)` (`t18d1r4_fineTransfer`).

Assembly (CONDITIONAL on restoration only). T18-TA's trial-witness input is then built from the
capped event (Lemma 13.30's clause), the proved fine transfer and the one named hypothesis
`T18D1R4RestoreOn` (Proposition 13.19's restoration from the relaxed distance witness to the
shifted R4-a event): `t18d1r4_goodLevels_of_restoreOn`, `t18d1r4_trialRadiusMarks_of_restore`,
`t18d1r4_target_of_restore`, `t18d1r4_marginalBound_of_restore`. The relaxed event contains the
capped event (`t18d1r4_capped_subset_distRW`); trivial label data satisfy the hypothesis and are
excluded by the contract (`t18d1r4_restoreOn_triv`).

QAUDIT-9 §H / ruling Q44 (R-W): the conjunct interface gives the good levels of
`t18WorkR4 p D E c aH H α β Θ` (`S18/T18WorkR4.lean`) from the restoration, the middle crossing
quantile input (`t18d1r4_crossing_goodLevels`) and the arm conjunct's marginal
(`t18d1r4_goodLevels_RW_of_restoreOn`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## 1. The distance witness and the relaxed event -/

/-- **The distance form of the reverse witness** at `(x, R)`: points `a, b` of the capped
constraint on the middle boundaries `{cr = R}`, `{cr = 2R}` whose `A`-internal distance is at most
`AH s` and, scaled by `c`, strictly below their `B`-internal distance. -/
def T18D1R4DistWitness {d : ℕ} (A B : ExtMetric (Space d)) (x : Space d) (R c s AH : ℝ) : Prop :=
  ∃ a b : cappedConstraint x R,
    cubicalRadius ((a : Space d) - x) = R ∧ cubicalRadius ((b : Space d) - x) = 2 * R ∧
    A.internal (cappedConstraint x R) (a, b) ≤ ENNReal.ofReal (AH * s) ∧
    ENNReal.ofReal c * A.internal (cappedConstraint x R) (a, b) <
      B.internal (cappedConstraint x R) (a, b)

/-- **The relaxed event** (reserve `ρ`): the distance witness of the reverse pair `(E, D)` at the
trial centre `x`, radius `64^j`, threshold `ρ b₂`, cap `ARev / ρ`, raw unit `s_{64^j}(x)`. -/
def T18D1R4DistRW (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev ρ : ℝ) :
    ℝ → Space p.d → ℤ → Set (Distribution p.d) :=
  fun b₂ x j => {h | T18D1R4DistWitness (i11Metric E h) (i11Metric D h) x ((64 : ℝ) ^ j)
    (ρ * b₂) (i11RawUnit p c ((64 : ℝ) ^ j) x h) (ARev / ρ)}

/-- A unit-speed curve is continuous on its interval. -/
theorem t18d1r4_continuousOn_of_unitSpeed {E : Type*} [PseudoEMetricSpace E] {f : ℝ → E}
    {a b : ℝ} (h : HasUnitSpeedOn f (Icc a b)) : ContinuousOn f (Icc a b) := by
  have hlip : LipschitzOnWith 1 f (Icc a b) := by
    have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        edist (f s) (f t) ≤ ENNReal.ofReal (t - s) := by
      intro s hs t ht hst
      have h1 : edist (f s) (f t) ≤ eVariationOn f (Icc a b ∩ Icc s t) :=
        eVariationOn.edist_le f ⟨hs, le_rfl, hst⟩ ⟨ht, hst, le_rfl⟩
      rw [h hs ht] at h1
      simpa using h1
    intro s hs t ht
    rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
    rcases le_total s t with hst | hts
    · rw [abs_of_nonpos (by linarith), neg_sub]; exact key s hs t ht hst
    · rw [abs_of_nonneg (by linarith), edist_comm]; exact key t ht s hs hts
  exact hlip.continuousOn

/-- **A capped witness is a distance witness** with the same constants (its middle-shell
crossing is a curve in the constraint, so the internal distance is at most its length). -/
theorem t18d1r4_capped_distWitness {d : ℕ} {A B : ExtMetric (Space d)} {x : Space d}
    {R c s AH : ℝ} (h : CappedWitness A B x R c s AH) :
    T18D1R4DistWitness A B x R c s AH := by
  obtain ⟨a, b, P, u, v, hab, -, hunit, -, hlen, -, -, hau, huv, hvb, hu, hv, -, hlt⟩ := h
  have hlenuv : A.len (fun t => (P t : Space d)) u v = ENNReal.ofReal (v - u) :=
    e24_unitSpeed_len A hunit hau huv.le hvb
  have hcont : ContinuousOn (A.pt ∘ fun t => (P t : Space d)) (Icc u v) :=
    (t18d1r4_continuousOn_of_unitSpeed hunit).mono (Icc_subset_Icc hau hvb)
  have hint : A.internal (cappedConstraint x R) (P u, P v) ≤
      A.len (fun t => (P t : Space d)) u v :=
    A.internal_le_len (cappedConstraint x R) ⟨huv.le, hcont⟩ (fun t _ => (P t).2)
  refine ⟨P u, P v, hu, hv, ?_, ?_⟩
  · refine hint.trans ?_
    rw [hlenuv]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · exact lt_of_le_of_lt (by gcongr) hlt

/-- Monotonicity of the distance witness in its two constants. -/
theorem t18d1r4_distWitness_mono {d : ℕ} {A B : ExtMetric (Space d)} {x : Space d}
    {R c s AH c' AH' : ℝ} (h : T18D1R4DistWitness A B x R c s AH)
    (hc : ENNReal.ofReal c' ≤ ENNReal.ofReal c)
    (hAH : ENNReal.ofReal (AH * s) ≤ ENNReal.ofReal (AH' * s)) :
    T18D1R4DistWitness A B x R c' s AH' := by
  obtain ⟨a, b, ha, hb, hlen, hlt⟩ := h
  exact ⟨a, b, ha, hb, hlen.trans hAH, lt_of_le_of_lt (by gcongr) hlt⟩

/-! ## 2. Weyl scaling of the witness -/

theorem t18d1r4_ofReal_mul_mono (y : ℝ) {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk : k₁ ≤ k₂) :
    ENNReal.ofReal (y * k₁) ≤ ENNReal.ofReal (y * k₂) := by
  rcases le_total 0 y with hy | hy
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hk hy)
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hy hk₁)]
    exact zero_le'

/-- **Exact transfer of the distance witness** under two-sided comparison of the internal
metrics on the constraint (`A' ≤ e^β A`, `B' ≥ e^α B`) and a unit moved by `e^γ`. -/
theorem t18d1r4_distWitness_transfer {d : ℕ} {A B A' B' : ExtMetric (Space d)} {x : Space d}
    {R c s AH s' kc kA α β γ : ℝ}
    (hW : T18D1R4DistWitness A B x R c s AH)
    (hA : ∀ u v : cappedConstraint x R, A'.internal (cappedConstraint x R) (u, v) ≤
      ENNReal.ofReal (Real.exp β) * A.internal (cappedConstraint x R) (u, v))
    (hB : ∀ u v : cappedConstraint x R, ENNReal.ofReal (Real.exp α) *
      B.internal (cappedConstraint x R) (u, v) ≤ B'.internal (cappedConstraint x R) (u, v))
    (hs : s' = s * Real.exp γ) (hkc0 : 0 ≤ kc) (hkc : kc ≤ Real.exp (α - β))
    (hkA : Real.exp (β - γ) ≤ kA) :
    T18D1R4DistWitness A' B' x R (c * kc) s' (AH * kA) := by
  obtain ⟨a, b, ha, hb, hlen, hlt⟩ := hW
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · calc A'.internal _ (a, b) ≤ ENNReal.ofReal (Real.exp β) * A.internal _ (a, b) := hA a b
      _ ≤ ENNReal.ofReal (Real.exp β) * ENNReal.ofReal (AH * s) := by gcongr
      _ = ENNReal.ofReal (AH * s' * Real.exp (β - γ)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos β).le, hs]
          congr 1
          rw [Real.exp_sub]
          field_simp
      _ ≤ ENNReal.ofReal (AH * s' * kA) := t18d1r4_ofReal_mul_mono _ (Real.exp_pos _).le hkA
      _ = ENNReal.ofReal (AH * kA * s') := by ring_nf
  · have hpos : ENNReal.ofReal (Real.exp α) ≠ 0 := by
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos α
    have htop : ENNReal.ofReal (Real.exp α) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc ENNReal.ofReal (c * kc) * A'.internal _ (a, b)
        ≤ ENNReal.ofReal (c * Real.exp (α - β)) *
            (ENNReal.ofReal (Real.exp β) * A.internal _ (a, b)) :=
          mul_le_mul' (t18d1r4_ofReal_mul_mono c hkc0 hkc) (hA a b)
      _ = ENNReal.ofReal (Real.exp α) * (ENNReal.ofReal c * A.internal _ (a, b)) := by
          rcases le_total 0 c with hc | hc
          · rw [ENNReal.ofReal_mul hc, ← mul_assoc, mul_assoc (ENNReal.ofReal c),
              ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_add_cancel]
            ring
          · rw [ENNReal.ofReal_of_nonpos hc, ENNReal.ofReal_of_nonpos
              (mul_nonpos_of_nonpos_of_nonneg hc (Real.exp_pos _).le)]
            simp
      _ < ENNReal.ofReal (Real.exp α) * B.internal _ (a, b) := by
          rw [mul_comm (ENNReal.ofReal (Real.exp α)), mul_comm (ENNReal.ofReal (Real.exp α))]
          exact ENNReal.mul_lt_mul_left hpos htop hlt
      _ ≤ B'.internal _ (a, b) := hB a b

/-- **Weyl scaling on internal metrics of an arbitrary constraint** (`N = e^{ξ f}·M`, `M` with
continuous identity map). -/
theorem t18d1r4_weyl_internal {d : ℕ} (M N : LSCMetric (Space d))
    (hval : Continuous M.toExtMetric.val) (ξ : ℝ) (f : C(Space d, ℝ))
    (heq : ∀ x y, N (x, y) =
      M.toExtMetric.weightedDistOn (fun z => Real.exp (ξ * f z)) univ (x, y))
    (K : Set (Space d)) {lo hi : ℝ} (hlo : ∀ z ∈ K, lo ≤ ξ * f z) (hhi : ∀ z ∈ K, ξ * f z ≤ hi)
    (u v : K) :
    ENNReal.ofReal (Real.exp lo) * M.toExtMetric.internal K (u, v) ≤
        N.toExtMetric.internal K (u, v) ∧
      N.toExtMetric.internal K (u, v) ≤
        ENNReal.ofReal (Real.exp hi) * M.toExtMetric.internal K (u, v) := by
  rw [S13.weighted_internal_eq M N hval (fun z => Real.exp (ξ * f z))
    (Real.continuous_exp.comp (continuous_const.mul f.continuous)) (fun _ => Real.exp_pos _)
    heq K u v]
  exact M.toExtMetric.weightedDistOn_exp_bounds ξ f K hlo hhi u v


theorem t18d1r4_le_exp_neg_mul {y z : ℝ≥0∞} {a : ℝ} (h : ENNReal.ofReal (Real.exp a) * y ≤ z) :
    y ≤ ENNReal.ofReal (Real.exp (-a)) * z := by
  calc y = ENNReal.ofReal (Real.exp (-a)) * (ENNReal.ofReal (Real.exp a) * y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by gcongr

theorem t18d1r4_exp_neg_mul_le {y z : ℝ≥0∞} {a : ℝ} (h : y ≤ ENNReal.ofReal (Real.exp a) * z) :
    ENNReal.ofReal (Real.exp (-a)) * y ≤ z := by
  calc _ ≤ ENNReal.ofReal (Real.exp (-a)) * (ENNReal.ofReal (Real.exp a) * z) := by gcongr
    _ = z := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-- **The raw unit under an added continuous function** (where the sphere averages converge). -/
theorem t18d1r4_unit_rel (p : Parameters) (c : ℝ → ℝ) (R : ℝ) (x : Space p.d)
    {h : Distribution p.d} (hconv : ∃ a, Tendsto (sphereAvgSeq h R x) atTop (𝓝 a))
    (f : C(Space p.d, ℝ)) :
    i11RawUnit p c R x (addFun h f) =
      i11RawUnit p c R x h * Real.exp (p.ξ.1 * ∫ u, f (x + R • u) ∂(unitSphereProb p.d)) := by
  obtain ⟨a, ha⟩ := hconv
  unfold i11RawUnit
  rw [sphereAvg_addFun_of_tendsto ha f, mul_add, Real.exp_add, mul_assoc]

/-- Bounds of a sphere average of a continuous function by its bounds on the sphere. -/
theorem t18d1r4_sphere_integral_bounds {d : ℕ} (hd : 1 ≤ d) (f : C(Space d, ℝ)) (x : Space d)
    (R : ℝ) {lo hi : ℝ} (hlo : ∀ y ∈ Metric.sphere x |R|, lo ≤ f y)
    (hhi : ∀ y ∈ Metric.sphere x |R|, f y ≤ hi) :
    lo ≤ ∫ u, f (x + R • u) ∂(unitSphereProb d) ∧
      ∫ u, f (x + R • u) ∂(unitSphereProb d) ≤ hi := by
  have hint : Integrable (fun u => f (x + R • u)) (unitSphereProb d) :=
    integrable_unitSphereProb_of_continuous
      (f.continuous.comp (continuous_const.add (continuous_const_smul R)))
  have hmem : ∀ᵐ u ∂(unitSphereProb d), x + R • u ∈ Metric.sphere x |R| := by
    filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_eq_abs]
  have := isProbabilityMeasure_unitSphereProb hd
  constructor
  · calc lo = ∫ _u, lo ∂(unitSphereProb d) := (integral_unitSphereProb_const hd lo).symm
      _ ≤ _ := integral_mono_ae (integrable_const lo) hint
          (hmem.mono fun u hu => hlo _ hu)
  · calc _ ≤ ∫ _u, hi ∂(unitSphereProb d) := integral_mono_ae hint (integrable_const hi)
          (hmem.mono fun u hu => hhi _ hu)
      _ = hi := integral_unitSphereProb_const hd hi

/-! ## 3. The fine event and the deterministic sandwich -/

/-- **The fine event**: the distance witness of the field `φ` itself (no normalization), with
constants `(c₁, AH₁)`. -/
def t18d1r4FineEv (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (x : Space p.d) (R c₁ AH₁ : ℝ) :
    Set (Distribution p.d) :=
  {φ | T18D1R4DistWitness (i11Metric E φ) (i11Metric D φ) x R c₁ (i11RawUnit p c R x φ) AH₁}

/-- The pathwise facts used at a normalized full field `X`: Weyl scaling for both rules,
continuity of both identity maps, convergence of the sphere averages at `(R, x)`. -/
structure T18D1R4PairGood (p : Parameters) (D E : Rule p) (R : ℝ) (x : Space p.d)
    (X : Distribution p.d) : Prop where
  weylD : ∀ (f : C(Space p.d, ℝ)) (u v : Space p.d), D (addFun X f) (u, v) =
    (D X).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (u, v)
  weylE : ∀ (f : C(Space p.d, ℝ)) (u v : Space p.d), E (addFun X f) (u, v) =
    (E X).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (u, v)
  valD : Continuous (D X).toExtMetric.val
  valE : Continuous (E X).toExtMetric.val
  conv : ∃ a, Tendsto (sphereAvgSeq X R x) atTop (𝓝 a)

/-- The fine field is the normalized full field plus `C − g`. -/
theorem t18d1r4_fine_eq {d : ℕ} (φ : Distribution d) (g₀ : C(Space d, ℝ)) :
    addFun (t18taNorm (φ + ofCont g₀))
      (ContinuousMap.const (Space d) (sphereAvg (φ + ofCont g₀) 1 0) - g₀) = φ := by
  have hc : ContinuousMap.const (Space d) (-sphereAvg (φ + ofCont g₀) 1 0) =
      -ContinuousMap.const (Space d) (sphereAvg (φ + ofCont g₀) 1 0) := by
    ext; simp
  rw [t18taNorm, addConst, addFun_def, addFun_def, hc, ofCont_neg, ofCont_sub]
  abel

/-- **The deterministic sandwich.** At a pair `(φ, g₀)` whose normalized sum `X` is good and
whose coarse part oscillates by at most `δ` on a ball containing the constraint and the unit's
sphere: the reverse capped event at `X` gives the fine event at `φ` with constants
`(b₂ e^{-2ξδ}, ARev e^{2ξδ})`, and the fine event gives the distance witness at `X` with one more
factor `e^{∓2ξδ}`. -/
theorem t18d1r4_sandwich (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) {x : Space p.d}
    {R ρ' δ : ℝ} (hρ' : 0 < ρ') (hcap : cappedConstraint x R ⊆ Metric.ball x ρ')
    (hsph : Metric.sphere x |R| ⊆ Metric.ball x ρ') (φ : Distribution p.d)
    (g₀ : C(Space p.d, ℝ)) (hG : T18D1R4PairGood p D E R x (t18taNorm (φ + ofCont g₀)))
    (hosc : ∀ y ∈ Metric.ball x ρ', ∀ z ∈ Metric.ball x ρ', |g₀ y - g₀ z| ≤ δ) (b₂ ARev : ℝ) :
    (t18taNorm (φ + ofCont g₀) ∈ s18CappedEvent p E D c x R b₂ ARev →
      φ ∈ t18d1r4FineEv p D E c x R (b₂ * Real.exp (-(2 * (p.ξ.1 * δ))))
        (ARev * Real.exp (2 * (p.ξ.1 * δ)))) ∧
    (φ ∈ t18d1r4FineEv p D E c x R (b₂ * Real.exp (-(2 * (p.ξ.1 * δ))))
        (ARev * Real.exp (2 * (p.ξ.1 * δ))) →
      T18D1R4DistWitness (i11Metric E (t18taNorm (φ + ofCont g₀)))
        (i11Metric D (t18taNorm (φ + ofCont g₀))) x R
        (b₂ * Real.exp (-(2 * (p.ξ.1 * δ))) * Real.exp (-(2 * (p.ξ.1 * δ))))
        (i11RawUnit p c R x (t18taNorm (φ + ofCont g₀)))
        (ARev * Real.exp (2 * (p.ξ.1 * δ)) * Real.exp (2 * (p.ξ.1 * δ)))) := by
  have hd : 1 ≤ p.d := by have := p.dimension; omega
  have hξ : 0 ≤ p.ξ.1 := p.ξ.2.le
  set X := t18taNorm (φ + ofCont g₀) with hX
  set C := sphereAvg (φ + ofCont g₀) 1 0 with hC
  set f : C(Space p.d, ℝ) := ContinuousMap.const (Space p.d) C - g₀ with hf
  have hφ : addFun X f = φ := t18d1r4_fine_eq φ g₀
  have hfz : ∀ z, f z = C - g₀ z := fun z => rfl
  set m := g₀ x with hm
  have hxb : x ∈ Metric.ball x ρ' := Metric.mem_ball_self hρ'
  have hgb : ∀ z ∈ Metric.ball x ρ', m - δ ≤ g₀ z ∧ g₀ z ≤ m + δ := by
    intro z hz
    have := hosc z hz x hxb
    rw [abs_le] at this
    constructor <;> linarith [this.1, this.2]
  set lo := p.ξ.1 * (C - m - δ) with hlo
  set hi := p.ξ.1 * (C - m + δ) with hhi
  have hlo' : ∀ z ∈ cappedConstraint x R, lo ≤ p.ξ.1 * f z := by
    intro z hz
    rw [hfz]
    exact mul_le_mul_of_nonneg_left (by linarith [(hgb z (hcap hz)).2]) hξ
  have hhi' : ∀ z ∈ cappedConstraint x R, p.ξ.1 * f z ≤ hi := by
    intro z hz
    rw [hfz]
    exact mul_le_mul_of_nonneg_left (by linarith [(hgb z (hcap hz)).1]) hξ
  have heqD : ∀ u v, D φ (u, v) =
      (D X).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (u, v) := by
    intro u v
    have := hG.weylD f u v
    rwa [hφ] at this
  have heqE : ∀ u v, E φ (u, v) =
      (E X).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (u, v) := by
    intro u v
    have := hG.weylE f u v
    rwa [hφ] at this
  have hWD := fun u v => t18d1r4_weyl_internal (D X) (D φ) hG.valD p.ξ.1 f heqD
    (cappedConstraint x R) hlo' hhi' u v
  have hWE := fun u v => t18d1r4_weyl_internal (E X) (E φ) hG.valE p.ξ.1 f heqE
    (cappedConstraint x R) hlo' hhi' u v
  -- the unit
  set ι := ∫ u, f (x + R • u) ∂(unitSphereProb p.d) with hι
  have hιb := t18d1r4_sphere_integral_bounds hd f x R (lo := C - m - δ) (hi := C - m + δ)
    (fun y hy => by rw [hfz]; linarith [(hgb y (hsph hy)).2])
    (fun y hy => by rw [hfz]; linarith [(hgb y (hsph hy)).1])
  have hunit : i11RawUnit p c R x φ = i11RawUnit p c R x X * Real.exp (p.ξ.1 * ι) := by
    rw [← t18d1r4_unit_rel p c R x hG.conv f, hφ]
  have hunit' : i11RawUnit p c R x X = i11RawUnit p c R x φ * Real.exp (-(p.ξ.1 * ι)) := by
    rw [hunit, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hlohi : lo - hi = -(2 * (p.ξ.1 * δ)) := by rw [hlo, hhi]; ring
  constructor
  · intro hcapX
    have hW0 := t18d1r4_capped_distWitness hcapX
    exact t18d1r4_distWitness_transfer (α := lo) (β := hi) (γ := p.ξ.1 * ι) hW0
      (fun u v => (hWE u v).2) (fun u v => (hWD u v).1) hunit (Real.exp_pos _).le
      (by rw [hlohi])
      (Real.exp_le_exp.2 (by
        have : p.ξ.1 * (C - m - δ) ≤ p.ξ.1 * ι := mul_le_mul_of_nonneg_left hιb.1 hξ
        rw [hhi]; nlinarith))
  · intro hFine
    exact t18d1r4_distWitness_transfer (α := -hi) (β := -lo) (γ := -(p.ξ.1 * ι)) hFine
      (fun u v => t18d1r4_le_exp_neg_mul (hWE u v).1)
      (fun u v => t18d1r4_exp_neg_mul_le (hWD u v).2) hunit' (Real.exp_pos _).le
      (by rw [show -hi - -lo = lo - hi by ring, hlohi])
      (Real.exp_le_exp.2 (by
        have : p.ξ.1 * ι ≤ p.ξ.1 * (C - m + δ) := mul_le_mul_of_nonneg_left hιb.2 hξ
        rw [hlo]; nlinarith))


/-! ## 4. Measurability and locality of the fine event -/

/-- **The fine event is universally measurable**: the projection over point pairs of a Borel set
built from A.2's constrained speed infimum on the compact constraint. -/
theorem t18d1r4_uMeasurable_fineEv (p : Parameters) {D E : Rule p} (hD : BorelRule D)
    (hE : BorelRule E) (c : ℝ → ℝ) (x : Space p.d) (R c₁ AH₁ : ℝ) :
    LQGMetric.UMeasurableSet (t18d1r4FineEv p D E c x R c₁ AH₁) := by
  set K := cappedConstraint x R with hKdef
  have hKc : IsCompact K := isCompact_cappedConstraint x R
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  let csi : Rule p → Distribution p.d × (Space p.d × Space p.d) → ℝ≥0∞ := fun M q =>
    Appendix.constrainedSpeedInf (fun u v => (M q.1).toExtMetric (u, v)) K q.2.1 q.2.2
  have hcsi : ∀ M : Rule p, BorelRule M → Measurable (csi M) := fun M hM => by
    have hc : Measurable (fun q : Distribution p.d × (Space p.d × Space p.d) =>
        ((M q.1, q.2) : LSCMetric (Space p.d) × (Space p.d × Space p.d))) :=
      ((s18_measurable_rule hM).comp measurable_fst).prodMk measurable_snd
    have h2 := (t18d1r4_measurable_csi (d := p.d) hKc).comp hc
    exact h2
  have hunit : Measurable fun q : Distribution p.d × (Space p.d × Space p.d) =>
      ENNReal.ofReal (AH₁ * i11RawUnit p c R x q.1) := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
    exact measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul ((measurable_sphereAvg_left R x).comp measurable_fst)))
  have hcr : ∀ (t : ℝ) (f : Distribution p.d × (Space p.d × Space p.d) → Space p.d),
      Measurable f → MeasurableSet {q | cubicalRadius (f q - x) = t} := fun t f hf =>
    measurableSet_eq_fun ((s18_continuous_cubicalRadius_sub x).measurable.comp hf)
      measurable_const
  let S : Set (Distribution p.d × (Space p.d × Space p.d)) :=
    {q | q.2.1 ∈ K} ∩ {q | q.2.2 ∈ K} ∩ {q | cubicalRadius (q.2.1 - x) = R} ∩
      {q | cubicalRadius (q.2.2 - x) = 2 * R} ∩
      {q | csi E q ≤ ENNReal.ofReal (AH₁ * i11RawUnit p c R x q.1)} ∩
      {q | ENNReal.ofReal c₁ * csi E q < csi D q}
  have hS : MeasurableSet S := by
    refine ((((((measurable_fst.comp measurable_snd) hKm).inter
      ((measurable_snd.comp measurable_snd) hKm)).inter
      (hcr R _ (measurable_fst.comp measurable_snd))).inter
      (hcr (2 * R) _ (measurable_snd.comp measurable_snd))).inter
      (measurableSet_le (hcsi E hE) hunit)).inter
      (measurableSet_lt (measurable_const.mul (hcsi E hE)) (hcsi D hD))
  have heq : t18d1r4FineEv p D E c x R c₁ AH₁ = {φ | ∃ ab, (φ, ab) ∈ S} := by
    ext φ
    simp only [t18d1r4FineEv, T18D1R4DistWitness, mem_setOf_eq, S, mem_inter_iff, csi]
    constructor
    · rintro ⟨a, b, ha, hb, hlen, hlt⟩
      refine ⟨((a : Space p.d), (b : Space p.d)), ?_⟩
      rw [e24_csi_eq_internal, e24_csi_eq_internal]
      exact ⟨⟨⟨⟨⟨a.2, b.2⟩, ha⟩, hb⟩, hlen⟩, hlt⟩
    · rintro ⟨⟨a, b⟩, ⟨⟨⟨⟨⟨ha, hb⟩, hra⟩, hrb⟩, hlen⟩, hlt⟩⟩
      refine ⟨⟨a, ha⟩, ⟨b, hb⟩, hra, hrb, ?_, ?_⟩
      · rw [← e24_csi_eq_internal]; exact hlen
      · rw [← e24_csi_eq_internal, ← e24_csi_eq_internal]; exact hlt
  rw [heq]
  exact LQGMetric.UMeasurableSet.setOf_exists hS

/-- **The fine event is constant on the fibres of the restriction to an open `U`** containing the
constraint and the unit's sphere, wherever both rules' internal metrics on `U` agree. -/
theorem t18d1r4_fineEv_congr (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) {x : Space p.d}
    {R : ℝ} (U : TopologicalSpace.Opens (Space p.d))
    (hKU : cappedConstraint x R ⊆ (U : Set (Space p.d)))
    (hSU : Metric.sphere x |R| ⊆ (U : Set (Space p.d))) {φ φ' : Distribution p.d}
    (hD : ∀ e : U × U, (D φ).toExtMetric.internal U e = (D φ').toExtMetric.internal U e)
    (hE : ∀ e : U × U, (E φ).toExtMetric.internal U e = (E φ').toExtMetric.internal U e)
    (hr : restrictTo U φ = restrictTo U φ') (c₁ AH₁ : ℝ) :
    φ ∈ t18d1r4FineEv p D E c x R c₁ AH₁ ↔ φ' ∈ t18d1r4FineEv p D E c x R c₁ AH₁ := by
  have hKD := S14.constrained_eq_of_internal_eq (D φ).toExtMetric (D φ').toExtMetric hKU hD
  have hKE := S14.constrained_eq_of_internal_eq (E φ).toExtMetric (E φ').toExtMetric hKU hE
  obtain ⟨Fs, -, hFs⟩ := exists_measurable_sphereAvg_eq_restrictTo (U := U) (r := R) (z := x) hSU
  have hu : i11RawUnit p c R x φ = i11RawUnit p c R x φ' := by
    unfold i11RawUnit
    rw [hFs φ, hFs φ', hr]
  simp only [t18d1r4FineEv, T18D1R4DistWitness, mem_setOf_eq, i11Metric, hKD, hKE, hu]

/-- Restrictions of a field to an open set are measurable for its local σ-algebra. -/
theorem t18d1r4_measurable_restrictTo {d : ℕ} {Ω : Type*} (F : Ω → Distribution d)
    (U : TopologicalSpace.Opens (Space d)) :
    Measurable[fieldSigmaOn F (U : Set (Space d))] (fun ω => restrictTo U (F ω)) := by
  let : MeasurableSpace Ω := fieldSigmaOn F (U : Set (Space d))
  refine measurable_distOn_iff.2 fun φ => ?_
  have hsupp : tsupport (⇑(testIncl U φ)) ⊆ (U : Set (Space d)) := by
    rw [coe_testIncl]; exact φ.tsupport_subset
  have hm : Measurable fun ω => (fun ψ : {ψ : TestRd d // tsupport (ψ : Space d → ℝ) ⊆
      (U : Set (Space d))} => F ω ψ.1) := comap_measurable _
  exact (measurable_pi_apply (⟨testIncl U φ, hsupp⟩ : {ψ : TestRd d //
    tsupport (ψ : Space d → ℝ) ⊆ (U : Set (Space d))})).comp hm


/-! ## 5. The fine transfer -/

/-- **T18-TA's simultaneous Weyl scaling with locality, proved** (`T18TAFineTransferOn`) for
strong rules `D, E` with a.s. bounded balls, footprint factor `κ = √d`, strict event the reverse
capped event, relaxed event `T18D1R4DistRW` with any reserve `ρ ∈ (0, 1)`. The oscillation
tolerance is `δ = −log ρ / (4ξ)` and the bad event is null. -/
theorem t18d1r4_fineTransfer (p : Parameters) {D E : Rule p}
    (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric)
    (c : ℝ → ℝ) (ARev pRev : ℝ) (T : Set ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    T18TAFineTransferOn p D E c ARev pRev T (Real.sqrt p.d)
      (fun b₂ x j => s18CappedEvent p E D c x ((64 : ℝ) ^ j) b₂ ARev)
      (T18D1R4DistRW p D E c ARev ρ) := by
  have hd2 : 2 ≤ p.d := by have := p.dimension; omega
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hlogρ : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  set t : ℝ := -Real.log ρ / 4 with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  set δ : ℝ := t / p.ξ.1 with hδdef
  have hδ0 : 0 < δ := div_pos ht0 hξ
  have hξδ : p.ξ.1 * δ = t := by rw [hδdef]; field_simp
  have hρexp : ρ = Real.exp (-(2 * t)) * Real.exp (-(2 * t)) := by
    rw [← Real.exp_add, show -(2 * t) + -(2 * t) = Real.log ρ by rw [ht]; ring,
      Real.exp_log hρ0]
  have hcρ : ∀ b₂ : ℝ, b₂ * Real.exp (-(2 * (p.ξ.1 * δ))) * Real.exp (-(2 * (p.ξ.1 * δ))) =
      ρ * b₂ := fun b₂ => by rw [hξδ, hρexp]; ring
  have hAρ : ARev * Real.exp (2 * (p.ξ.1 * δ)) * Real.exp (2 * (p.ξ.1 * δ)) = ARev / ρ := by
    rw [hξδ, hρexp, Real.exp_neg]
    field_simp
  intro η hη
  refine ⟨δ, hδ0, ?_⟩
  intro Ω _ P _ F g hF hg hlgf b₂ _ j _ x
  -- geometry of the footprint
  set R : ℝ := (64 : ℝ) ^ j with hRdef
  have hR : 0 < R := zpow_pos (by norm_num) j
  have hsd : 1 ≤ Real.sqrt p.d := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ p.d))
  set ρ' : ℝ := 5 * (Real.sqrt p.d * R) with hρ'def
  have hρ' : 0 < ρ' := by positivity
  let U : TopologicalSpace.Opens (Space p.d) := ⟨Metric.ball x ρ', Metric.isOpen_ball⟩
  have hcap : cappedConstraint x R ⊆ Metric.ball x ρ' := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖y - x‖ ≤ Real.sqrt p.d * cubicalRadius (y - x) := norm_le_sqrt_mul_cubicalRadius _
      _ ≤ Real.sqrt p.d * (4 * R) := mul_le_mul_of_nonneg_left hy.2 (Real.sqrt_nonneg _)
      _ < ρ' := by rw [hρ'def]; nlinarith
  have hsph : Metric.sphere x |R| ⊆ Metric.ball x ρ' := by
    intro y hy
    rw [Metric.mem_sphere, abs_of_pos hR] at hy
    rw [Metric.mem_ball, hy, hρ'def]
    nlinarith
  -- the law of the pair (fine field, coarse field)
  let Ψ : Ω → Distribution p.d × C(Space p.d, ℝ) := fun ω => (F ω, g ω)
  have hΨ : Measurable Ψ := hF.prodMk hg
  let ν : Measure (Distribution p.d × C(Space p.d, ℝ)) := P.map Ψ
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).mpr inferInstance
  have : Nonempty (Distribution p.d × C(Space p.d, ℝ)) := ⟨(0, 0)⟩
  let H : Distribution p.d × C(Space p.d, ℝ) → Distribution p.d := fun q => q.1 + ofCont q.2
  have hHm : Measurable H := measurable_addFun
  have hνH : ν.map H = P.map (fun ω => F ω + ofCont (g ω)) := Measure.map_map hHm hΨ
  have hHlgf : IsWholeSpaceLGF H ν :=
    S13.isWholeSpaceLGF_of_map hHm (by rw [hνH]; exact hlgf.map_id)
  have hfst : IsLGFPlusCont (fun q : Distribution p.d × C(Space p.d, ℝ) => q.1) ν := by
    refine ⟨measurable_fst, fun q => -(q.2), measurable_snd.neg, ?_⟩
    have he : (fun q : Distribution p.d × C(Space p.d, ℝ) => q.1 - ofCont (-(q.2))) = H := by
      funext q
      simp only [H, ofCont_neg, sub_neg_eq_add]
    rw [he]
    exact hHlgf
  let X : Distribution p.d × C(Space p.d, ℝ) → Distribution p.d := fun q => t18taNorm (H q)
  have hXlgf : IsWholeSpaceLGF X ν :=
    hHlgf.addConst (c := fun q => -sphereAvg (H q) 1 0)
      ((measurable_sphereAvg_left 1 0).comp hHm).neg
  have hXlaw : ν.map X = i11Law p := t18ta_wn_law p ν H hHlgf
  -- pathwise facts at the normalized full field
  have hval : ∀ M : LSCMetric (Space p.d), MetricBallsBoundedInput M.toExtMetric →
      Continuous M.toExtMetric.val := by
    intro M hM
    apply M.continuous_val_of_bounded_balls
    intro y
    refine (hM y 1 ENNReal.one_lt_top).subset fun z hz => ?_
    change M (y, z) ≤ 1
    exact (le_of_eq (M.toExtMetric.comm y z)).trans hz
  have hgood : ∀ᵐ q ∂ν, T18D1R4PairGood p D E R x (X q) := by
    have hwD := hDpre.weyl ν X hXlgf.isLGFPlusCont
    have hwE := hEpre.weyl ν X hXlgf.isLGFPlusCont
    have hbD := S13.ae_comp_of_map_eq hXlgf.measurable.aemeasurable hXlaw hBD
    have hbE := S13.ae_comp_of_map_eq hXlgf.measurable.aemeasurable hXlaw hBE
    have hcv := hXlgf.ae_exists_tendsto_sphereAvgSeq hd2 hR x
    filter_upwards [hwD, hwE, hbD, hbE, hcv] with q h1 h2 h3 h4 h5
    exact ⟨h1, h2, hval _ h3, hval _ h4, h5⟩
  -- locality of both rules for the fine field on the footprint
  obtain ⟨FnD, -, hFnD⟩ := hDpre.locality ν (fun q => q.1) hfst U
  obtain ⟨FnE, -, hFnE⟩ := hEpre.locality ν (fun q => q.1) hfst U
  -- the fine event and a Borel version of it
  have hEvU := t18d1r4_uMeasurable_fineEv p hDpre.borel hEpre.borel c x R
    (b₂ * Real.exp (-(2 * (p.ξ.1 * δ)))) (ARev * Real.exp (2 * (p.ξ.1 * δ)))
  set Ev := t18d1r4FineEv p D E c x R (b₂ * Real.exp (-(2 * (p.ξ.1 * δ))))
    (ARev * Real.exp (2 * (p.ξ.1 * δ))) with hEv
  let Ev' : Set (Distribution p.d × C(Space p.d, ℝ)) := (fun q => q.1) ⁻¹' Ev
  have hEv'n : NullMeasurableSet Ev' ν :=
    (hEvU.preimage measurable_fst).nullMeasurableSet ν
  let M' := toMeasurable ν Ev'
  have hM'm : MeasurableSet M' := measurableSet_toMeasurable _ _
  have hM'ae : M' =ᵐ[ν] Ev' := hEv'n.toMeasurable_ae_eq
  -- fibre constancy on a conull Borel set
  let G0 : Set (Distribution p.d × C(Space p.d, ℝ)) := {q |
    (∀ e : U × U, Assembly.internal (D q.1) U e.1 e.2 = FnD (restrictTo U q.1) e) ∧
    (∀ e : U × U, Assembly.internal (E q.1) U e.1 e.2 = FnE (restrictTo U q.1) e) ∧
    (q ∈ M' ↔ q ∈ Ev')}
  have hG0 : ∀ᵐ q ∂ν, q ∈ G0 := by
    filter_upwards [hFnD, hFnE, hM'ae] with q h1 h2 h3
    exact ⟨h1, h2, Iff.of_eq h3⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hG0)
  have hSae : ∀ᵐ q ∂ν, q ∈ Nᶜ := by
    change ∀ᵐ q ∂ν, q ∉ N
    exact ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hN0)
  have hSG : ∀ q ∈ Nᶜ, q ∈ G0 := by
    intro q hq
    by_contra hn
    exact hq (hN hn)
  have hconst : ∀ q ∈ Nᶜ, ∀ q' ∈ Nᶜ, restrictTo U q.1 = restrictTo U q'.1 →
      M'.indicator (fun _ => (1 : ℝ)) q = M'.indicator (fun _ => (1 : ℝ)) q' := by
    intro q hq q' hq' hr
    obtain ⟨hqD, hqE, hqM⟩ := hSG q hq
    obtain ⟨hq'D, hq'E, hq'M⟩ := hSG q' hq'
    have hiff : q ∈ M' ↔ q' ∈ M' := by
      rw [hqM, hq'M]
      exact t18d1r4_fineEv_congr p D E c U hcap hsph
        (fun e => (hqD e).trans ((congrArg (fun t => FnD t e) hr).trans (hq'D e).symm))
        (fun e => (hqE e).trans ((congrArg (fun t => FnE t e) hr).trans (hq'E e).symm)) hr _ _
    by_cases hm : q ∈ M'
    · rw [indicator_of_mem hm, indicator_of_mem (hiff.1 hm)]
    · rw [indicator_of_notMem hm, indicator_of_notMem (fun h => hm (hiff.2 h))]
  have hrm : Measurable (fun q : Distribution p.d × C(Space p.d, ℝ) => restrictTo U q.1) :=
    (measurable_restrictTo U).comp measurable_fst
  have hfm : Measurable (M'.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hM'm
  obtain ⟨Y, hY, hYeq⟩ := S13.local_version_factor ν _ hrm _ hfm hNm.compl hSae hconst
  -- the good event on `Ω`
  let Good : Distribution p.d × C(Space p.d, ℝ) → Prop := fun q =>
    T18D1R4PairGood p D E R x (X q) ∧
      Y (restrictTo U q.1) = M'.indicator (fun _ => (1 : ℝ)) q ∧ (q ∈ M' ↔ q ∈ Ev')
  have hGoodν : ∀ᵐ q ∂ν, Good q := by
    filter_upwards [hgood, hYeq, hM'ae] with q h1 h2 h3
    exact ⟨h1, h2, Iff.of_eq h3⟩
  have hGoodP : ∀ᵐ ω ∂P, Good (Ψ ω) := ae_of_ae_map hΨ.aemeasurable hGoodν
  refine ⟨{ω | Y (restrictTo U (F ω)) = 1}, {ω | ¬ Good (Ψ ω)}, ?_, ?_, ?_, ?_⟩
  · exact (t18d1r4_measurable_restrictTo F U) (hY (measurableSet_singleton (1 : ℝ)))
  · rw [ae_iff.1 hGoodP]
    exact zero_le'
  · rintro ω ⟨hSW, hosc⟩
    by_cases hgω : Good (Ψ ω)
    · left
      obtain ⟨hG1, hG2, hG3⟩ := hgω
      have hEvω : F ω ∈ Ev :=
        (t18d1r4_sandwich p D E c hρ' hcap hsph (F ω) (g ω) hG1 hosc b₂ ARev).1 hSW
      have hM : Ψ ω ∈ M' := hG3.2 hEvω
      change Y (restrictTo U (F ω)) = 1
      rw [hG2, indicator_of_mem hM]
    · right
      exact hgω
  · rintro ω ⟨hW, hosc⟩
    by_cases hgω : Good (Ψ ω)
    · left
      obtain ⟨hG1, hG2, hG3⟩ := hgω
      have hY1 : Y (restrictTo U (F ω)) = 1 := hW
      have hM : Ψ ω ∈ M' := by
        by_contra hm
        rw [hG2, indicator_of_notMem hm] at hY1
        exact zero_ne_one hY1
      have hEvω : F ω ∈ Ev := hG3.1 hM
      have hres := (t18d1r4_sandwich p D E c hρ' hcap hsph (F ω) (g ω) hG1 hosc b₂ ARev).2 hEvω
      rw [hcρ, hAρ] at hres
      exact hres
    · right
      exact hgω


/-! ## 6. Assembly: restoration is the one named hypothesis -/

/-- **The capped event lies in the relaxed event** for every reserve `ρ ∈ (0, 1]`, so the relaxed
event is not trivial: it contains Lemma 13.29's output. -/
theorem t18d1r4_capped_subset_distRW (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    {ARev ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (b₂ : ℝ) (x : Space p.d) (j : ℤ) :
    t18d1r4CappedSW p D E c ARev b₂ x j ⊆ T18D1R4DistRW p D E c ARev ρ b₂ x j := by
  intro h hh
  refine t18d1r4_distWitness_mono (t18d1r4_capped_distWitness hh) ?_ ?_
  · have := t18d1r4_ofReal_mul_mono b₂ hρ.le hρ1
    rwa [mul_one, mul_comm] at this
  · have := t18d1r4_ofReal_mul_mono (ARev * i11RawUnit p c ((64 : ℝ) ^ j) x h) zero_le_one
      ((one_le_inv₀ hρ).2 hρ1)
    rwa [mul_one, show ARev * i11RawUnit p c ((64 : ℝ) ^ j) x h * ρ⁻¹ =
      ARev / ρ * i11RawUnit p c ((64 : ℝ) ^ j) x h by ring] at this

/-- R4-a's working event at the shifted labels `z ↦ z + v J`, for a countable label index that may
depend on the shift `σ` (`Fin (N σ)` in `T18D1R4Target`, `ℕ` in QAUDIT-9's R-W). -/
def t18d1r4ShiftWorkG (p : Parameters) (D E : Rule p) {ι : ℤ → Type}
    (Θ : (σ : ℤ) → Space p.d → ℤ → ι σ → T18PDc3bArmData p.d) (v : ℤ → Space p.d) :
    ℤ → Distribution p.d → Space p.d → ℤ → Prop :=
  fun σ h z J => t18pdc3bWork p D E (Θ σ) h (z + v J) J

/-- **The one named hypothesis of D1-R4** (after the fine transfer is proved): Proposition 13.19's
restoration with strict reserves, from the relaxed distance witness at a trial centre to the
shifted R4-a working event — for an admission factor `θ > 0`, every `η > 0` and every large
shift, `P(RW ∩ ¬Work) ≤ η` (`T18TARestorationOn`). -/
def T18D1R4RestoreOn (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev ρ : ℝ)
    (T : Set ℝ) {ι : ℤ → Type} (Θ : (σ : ℤ) → Space p.d → ℤ → ι σ → T18PDc3bArmData p.d)
    (v : ℤ → Space p.d) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧
    T18TARestorationOn p D E c ARev pRev T θ (T18D1R4DistRW p D E c ARev ρ)
      (t18d1r4ShiftWorkG p D E Θ v)

/-- The named hypothesis over the record's whole range of reverse thresholds. -/
def T18D1R4Restore (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev ρ : ℝ)
    {ι : ℤ → Type} (Θ : (σ : ℤ) → Space p.d → ℤ → ι σ → T18PDc3bArmData p.d)
    (v : ℤ → Space p.d) : Prop :=
  T18D1R4RestoreOn p D E c ARev pRev ρ {b₂ | T18PDaRange p D E b₂} Θ v

/-- §C probe (trivial data): for the degenerate datum (no regions, no eligible pairs) the working
event is everything and restoration holds; the paper's contract `T18D1R4Ctr` excludes this
datum (`t18d1r4_ctr_not_triv`). -/
theorem t18d1r4_restoreOn_triv (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev ρ : ℝ)
    (T : Set ℝ) (v : ℤ → Space p.d) :
    T18D1R4RestoreOn p D E c ARev pRev ρ T (ι := fun _ => Unit)
      (fun _ _ _ _ => t18d1r4TrivData p.d) v := by
  refine ⟨1, one_pos, fun η hη => ⟨0, fun σ _ b₂ _ j _ z x _ => ?_⟩⟩
  have : T18D1R4DistRW p D E c ARev ρ b₂ x j ∩
      {h | ¬ t18d1r4ShiftWorkG p D E (ι := fun _ => Unit) (fun _ _ _ _ => t18d1r4TrivData p.d) v
        σ h z (j + σ)} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun h hh => hh.2 ⟨(), ?_⟩
    rw [t18d1r4_event_triv]
    exact Set.mem_univ _
  rw [this, measure_empty]
  exact zero_le'

/-- **D1-R4 on any set `T` of reverse thresholds, CONDITIONAL on `T18D1R4RestoreOn` only.** The
trial-witness input of T18-TA is assembled from the capped event (Lemma 13.30's clause,
`t18d1r4_lemma1330On_capped`), the proved fine transfer (`t18d1r4_fineTransfer`, footprint
`√d`, reserve `ρ ∈ (0,1)`) and the named restoration. -/
theorem t18d1r4_goodLevels_of_restoreOn (p : Parameters) {D E : Rule p}
    (hD : Canonical p D) (hE : Canonical p E) (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ)
    {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (T : Set ℝ) {ι : ℤ → Type} [∀ σ, Countable (ι σ)]
    (Θ : (σ : ℤ) → Space p.d → ℤ → ι σ → T18PDc3bArmData p.d) (v : ℤ → Space p.d)
    (hΘ : ∀ σ z j k, (Θ σ z j k).base.Admissible) (hΘa : ∀ σ z j k, T18D1R4ArmAdm (Θ σ z j k))
    (H : T18D1R4RestoreOn p D E c ARev pRev ρ T Θ v) :
    ∀ q₀ : ℝ, 0 < q₀ → ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ → ∀ b₂ ∈ T,
      ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
        j + σ ∈ t18pdbGoodLevels p q₀ (t18pdc3bWork p D E (Θ σ)) := by
  intro q₀ hq₀
  obtain ⟨GD, hGD, hvD, -⟩ := t18wl_rule_good p D hDpre hBD
  obtain ⟨GE, hGE, hvE, -⟩ := t18wl_rule_good p E hEpre hBE
  have hWork : ∀ σ z J, NullMeasurableSet {h | t18d1r4ShiftWorkG p D E Θ v σ h z J}
      (i11Law p) := fun σ z J =>
    t18d1r4_nullMeasurable_work p D E hDpre.borel hEpre.borel (fun h => GD h ∧ GE h)
      (hGD.and hGE) (fun h hh => hvD h hh.1) (fun h hh => hvE h hh.2) (Θ σ) (hΘ σ) (hΘa σ)
      (z + v J) J
  obtain ⟨θ, hθ, hRest⟩ := H
  have hκ : 0 < Real.sqrt p.d := Real.sqrt_pos.2 (by
    have := p.dimension
    exact_mod_cast (by omega : 0 < p.d))
  have hIn : T18TATrialWitnessInputOn p D E c ARev pRev T (t18d1r4ShiftWorkG p D E Θ v) :=
    ⟨Real.sqrt p.d, θ, t18d1r4CappedSW p D E c ARev, fun _ _ _ => ∅, fun _ _ _ => ∅,
      T18D1R4DistRW p D E c ARev ρ, hκ, hθ,
      t18d1r4_lemma1330On_capped p hDpre.borel hEpre.borel c ARev pRev _,
      t18d1r4_fineTransfer p hDpre hEpre hBD hBE c ARev pRev T hρ0 hρ1, hRest⟩
  obtain ⟨σ₀, hσ₀⟩ := t18ta_goodLevels p hD hE c hp hp1 hq₀ T _ hWork hIn
  refine ⟨σ₀, fun σ hσ b₂ hb j hj => ?_⟩
  exact (t18d1r4_goodLevels_shift p q₀ (t18pdc3bWork p D E (Θ σ)) v (j + σ)).1
    (hσ₀ σ hσ b₂ hb j hj)

/-- **D1-R4's target statement, CONDITIONAL on `T18D1R4Restore`**: for every `q₀ > 0` and every
large `σ`, Lemma 13.28 at the trial radius for R4-a's working event of `Θ σ`. -/
theorem t18d1r4_trialRadiusMarks_of_restore (p : Parameters) {D E : Rule p}
    (hD : Canonical p D) (hE : Canonical p E) (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ)
    {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ι : ℤ → Type}
    [∀ σ, Countable (ι σ)] (Θ : (σ : ℤ) → Space p.d → ℤ → ι σ → T18PDc3bArmData p.d) (v : ℤ → Space p.d)
    (hΘ : ∀ σ z j k, (Θ σ z j k).base.Admissible) (hΘa : ∀ σ z j k, T18D1R4ArmAdm (Θ σ z j k))
    (H : T18D1R4Restore p D E c ARev pRev ρ Θ v) :
    ∀ q₀ : ℝ, 0 < q₀ → ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ →
      T18PDaTrialRadiusMarks p D E c ARev pRev q₀ (t18pdc3bWork p D E (Θ σ)) σ := by
  intro q₀ hq₀
  obtain ⟨σ₀, h⟩ := t18d1r4_goodLevels_of_restoreOn p hD hE hDpre hEpre hBD hBE c hp hp1 hρ0
    hρ1 _ Θ v hΘ hΘa H q₀ hq₀
  exact ⟨σ₀, fun σ hσ b₂ hb j hj => h σ hσ b₂ hb j hj⟩

/-- **The target `T18D1R4Target`, CONDITIONAL on `T18D1R4Restore`**, for any contract met by the
family that gives T18-WL's admissibility and R4-a's measurability data (e.g. `T18D1R4Ctr`, via
`t18d1r4_ctr_adm`). -/
theorem t18d1r4_target_of_restore (p : Parameters) {D E : Rule p}
    (hD : Canonical p D) (hE : Canonical p E) (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ)
    {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (Ctr : T18PDc3bArmData p.d → Space p.d → ℤ → Prop)
    (hCtr : ∀ θ z J, Ctr θ z J → θ.base.Admissible ∧ T18D1R4ArmAdm θ) {N : ℤ → ℕ}
    (Θ : (σ : ℤ) → Space p.d → ℤ → Fin (N σ) → T18PDc3bArmData p.d) (v : ℤ → Space p.d)
    (hΘ : ∀ σ z J k, Ctr (Θ σ z J k) z J)
    (H : T18D1R4Restore p D E c ARev pRev ρ Θ v) :
    T18D1R4Target p D E c ARev pRev Ctr := by
  intro q₀ hq₀
  obtain ⟨σ₀, h⟩ := t18d1r4_trialRadiusMarks_of_restore p hD hE hDpre hEpre hBD hBE c hp hp1
    hρ0 hρ1 Θ v (fun σ z J k => (hCtr _ _ _ (hΘ σ z J k)).1)
    (fun σ z J k => (hCtr _ _ _ (hΘ σ z J k)).2) H q₀ hq₀
  exact ⟨σ₀, fun σ hσ => ⟨N σ, Θ σ, hΘ σ, h σ hσ⟩⟩

/-- **The predecessor record's marginal clause** (`T18PDbMarginalBound` at the minimal profile
levels), CONDITIONAL on `T18D1R4Restore`. -/
theorem t18d1r4_marginalBound_of_restore (p : Parameters) {D E : Rule p}
    (hD : Canonical p D) (hE : Canonical p E) (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ)
    {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ι : ℤ → Type}
    [∀ σ, Countable (ι σ)] (Θ : (σ : ℤ) → Space p.d → ℤ → ι σ → T18PDc3bArmData p.d) (v : ℤ → Space p.d)
    (hΘ : ∀ σ z j k, (Θ σ z j k).base.Admissible) (hΘa : ∀ σ z j k, T18D1R4ArmAdm (Θ σ z j k))
    (H : T18D1R4Restore p D E c ARev pRev ρ Θ v) :
    ∀ q₀ : ℝ, 0 < q₀ → ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ →
      T18PDbMarginalBound p q₀ (t18pdc3bWork p D E (Θ σ))
        (t18pdaProfLevels p D E c ARev pRev σ) := by
  intro q₀ hq₀
  obtain ⟨σ₀, h⟩ := t18d1r4_trialRadiusMarks_of_restore p hD hE hDpre hEpre hBD hBE c hp hp1
    hρ0 hρ1 Θ v hΘ hΘa H q₀ hq₀
  exact ⟨σ₀, fun σ hσ => (t18pda_marginalBound_iff p D E c ARev pRev q₀ _ σ).2 (h σ hσ)⟩


/-- **The conjunct interface for QAUDIT-9's R-W** (`t18WorkR4` of `S18/T18WorkR4.lean` has this
shape: R4-a's event one level up, then the label's lower crossing and the arm environment): the
profile conjunct's marginal bound from the restoration, plus any two further conjuncts with their
own marginal bounds `q₂, q₃` at every level, give the marginal bound `q₀ + q₂ + q₃` of the
conjunction at the shifted capped good levels. -/
theorem t18d1r4_goodLevels_conj_of_restoreOn (p : Parameters) {D E : Rule p}
    (hD : Canonical p D) (hE : Canonical p E) (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ)
    {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (T : Set ℝ) {ι : ℤ → Type} [∀ σ, Countable (ι σ)]
    (Θ : (σ : ℤ) → Space p.d → ℤ → ι σ → T18PDc3bArmData p.d) (v : ℤ → Space p.d)
    (hΘ : ∀ σ z j k, (Θ σ z j k).base.Admissible) (hΘa : ∀ σ z j k, T18D1R4ArmAdm (Θ σ z j k))
    (H : T18D1R4RestoreOn p D E c ARev pRev ρ T Θ v)
    (W₂ W₃ : Distribution p.d → Space p.d → ℤ → Prop) {q₂ q₃ : ℝ} (hq₂ : 0 ≤ q₂) (hq₃ : 0 ≤ q₃)
    (h₂ : ∀ J, J ∈ t18pdbGoodLevels p q₂ W₂) (h₃ : ∀ J, J ∈ t18pdbGoodLevels p q₃ W₃) :
    ∀ q₀ : ℝ, 0 < q₀ → ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ → ∀ b₂ ∈ T,
      ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
        j + σ ∈ t18pdbGoodLevels p (q₀ + q₂ + q₃) (fun h z J =>
          t18pdc3bWork p D E (Θ (σ + 1)) h z (J + 1) ∧ W₂ h z J ∧ W₃ h z J) := by
  intro q₀ hq₀
  obtain ⟨σ₀, hσ₀⟩ := t18d1r4_goodLevels_of_restoreOn p hD hE hDpre hEpre hBD hBE c hp hp1 hρ0
    hρ1 T Θ v hΘ hΘa H q₀ hq₀
  refine ⟨σ₀, fun σ hσ b₂ hb j hj => ?_⟩
  have h1 : j + σ ∈ t18pdbGoodLevels p q₀
      (fun h z J => t18pdc3bWork p D E (Θ (σ + 1)) h z (J + 1)) := by
    have := hσ₀ (σ + 1) (by omega) b₂ hb j hj
    intro z
    have e : j + σ + 1 = j + (σ + 1) := by ring
    simpa only [e] using this z
  have h23 := t18d1r4_goodLevels_and p hq₂ hq₃ (h₂ (j + σ)) (h₃ (j + σ))
  have := t18d1r4_goodLevels_and p hq₀.le (add_nonneg hq₂ hq₃) h1 h23
  rw [show q₀ + q₂ + q₃ = q₀ + (q₂ + q₃) by ring]
  exact this


/-- **The crossing conjunct of R-W at every level** (`t18WorkR4`'s second clause: the lower
crossing of the label's middle shell at `(z, 64^{J+1})` in the label's unit): from the middle
crossing quantile input and the translation law of crossing events (canonical rule), for every
`q > 0` there is a charge `aH > 0` whose failure probability is `≤ q/8` at every site and level. -/
theorem t18d1r4_crossing_goodLevels (p : Parameters) {D : Rule p} (hD : Canonical p D)
    (c : ℝ → ℝ) (hcross : S18MiddleCrossingQuantileInput (i11Law p) (i11Metric D) (i11RawUnit p c))
    {q : ℝ} (hq : 0 < q) :
    ∃ aH : ℝ, 0 < aH ∧ ∀ J : ℤ, J ∈ t18pdbGoodLevels p (q / 8) (fun h z J =>
      MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (J + 1))
        (aH * i11RawUnit p c ((64 : ℝ) ^ (J + 1)) z h)) := by
  obtain ⟨aH, haH, hb⟩ := hcross q hq
  refine ⟨aH, haH, fun J z => ?_⟩
  have hR : (0 : ℝ) < (64 : ℝ) ^ (J + 1) := zpow_pos (by norm_num) _
  have e := e24_crossingEvent_translate_eq p hD c z hR aH
  change i11Law p (e24CrossingEvent p D c z ((64 : ℝ) ^ (J + 1)) aH) ≤ ENNReal.ofReal (q / 8)
  rw [e]
  exact hb _ hR

/-- **D1-R4 for QAUDIT-9's R-W working event (ruling Q44), CONDITIONAL on `T18D1R4RestoreOn`
and the arm conjunct's marginal.** With `Θ` fixed (index `ℕ`), the crossing input and any third
conjunct `W₃` with marginal `q₃` at every level (R-W: `W₃ h z J := T18ArmEnv p D H α β z
(64^{J+1}) h`, whose marginal is QAUDIT-9 §H4's "new named input"), for every `q > 0` there is a
crossing charge `aH` such that for every `q₀ > 0` and every large `σ` the conjunction — which is
`t18WorkR4 p D E c aH H α β Θ` verbatim (`t18WorkR4_iff`) — fails with probability
`≤ q₀ + q/8 + q₃` at the shifted capped good levels. -/
theorem t18d1r4_goodLevels_RW_of_restoreOn (p : Parameters) {D E : Rule p}
    (hD : Canonical p D) (hE : Canonical p E) (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ)
    (hcross : S18MiddleCrossingQuantileInput (i11Law p) (i11Metric D) (i11RawUnit p c))
    {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (T : Set ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (v : ℤ → Space p.d)
    (hΘ : ∀ z j k, (Θ z j k).base.Admissible) (hΘa : ∀ z j k, T18D1R4ArmAdm (Θ z j k))
    (H : T18D1R4RestoreOn p D E c ARev pRev ρ T (ι := fun _ => ℕ) (fun _ => Θ) v)
    (W₃ : Distribution p.d → Space p.d → ℤ → Prop) {q₃ : ℝ} (hq₃ : 0 ≤ q₃)
    (h₃ : ∀ J, J ∈ t18pdbGoodLevels p q₃ W₃) {q : ℝ} (hq : 0 < q) :
    ∃ aH : ℝ, 0 < aH ∧ ∀ q₀ : ℝ, 0 < q₀ → ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ → ∀ b₂ ∈ T,
      ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
        j + σ ∈ t18pdbGoodLevels p (q₀ + q / 8 + q₃) (fun h z J =>
          t18pdc3bWork p D E Θ h z (J + 1) ∧
          MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (J + 1))
            (aH * i11RawUnit p c ((64 : ℝ) ^ (J + 1)) z h) ∧ W₃ h z J) := by
  obtain ⟨aH, haH, h₂⟩ := t18d1r4_crossing_goodLevels p hD c hcross hq
  refine ⟨aH, haH, fun q₀ hq₀ => ?_⟩
  exact t18d1r4_goodLevels_conj_of_restoreOn p hD hE hDpre hEpre hBD hBE c hp hp1 hρ0 hρ1 T
    (fun _ => Θ) v (fun _ => hΘ) (fun _ => hΘa) H _ W₃ (by positivity) hq₃ h₂ h₃ q₀ hq₀

end PositiveQMetric

#print axioms PositiveQMetric.t18d1r4_capped_distWitness
#print axioms PositiveQMetric.t18d1r4_distWitness_transfer
#print axioms PositiveQMetric.t18d1r4_weyl_internal
#print axioms PositiveQMetric.t18d1r4_unit_rel
#print axioms PositiveQMetric.t18d1r4_sandwich
#print axioms PositiveQMetric.t18d1r4_uMeasurable_fineEv
#print axioms PositiveQMetric.t18d1r4_fineEv_congr
#print axioms PositiveQMetric.t18d1r4_measurable_restrictTo
#print axioms PositiveQMetric.t18d1r4_fineTransfer
#print axioms PositiveQMetric.t18d1r4_capped_subset_distRW
#print axioms PositiveQMetric.t18d1r4_restoreOn_triv
#print axioms PositiveQMetric.t18d1r4_goodLevels_of_restoreOn
#print axioms PositiveQMetric.t18d1r4_trialRadiusMarks_of_restore
#print axioms PositiveQMetric.t18d1r4_target_of_restore
#print axioms PositiveQMetric.t18d1r4_marginalBound_of_restore
#print axioms PositiveQMetric.t18d1r4_goodLevels_conj_of_restoreOn
#print axioms PositiveQMetric.t18d1r4_crossing_goodLevels
#print axioms PositiveQMetric.t18d1r4_goodLevels_RW_of_restoreOn
