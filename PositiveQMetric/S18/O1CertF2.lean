import PositiveQMetric.S18.O1Box

/-!
# O1-Cert, part 1: what a Definition 13.24 certificate forces at a placed label

Packet O1-Cert (target `O1BoxCertInput`, `S18/O1Box.lean:68`). This file proves the deterministic
facts behind the verdict of `planning/reports/O1-Cert.md`. It has no named hypothesis.

**F2 at the certificate level** (`o1cert_cut_lowRatio`, `o1cert_C7_cut_macroscopic`). Let the
profile of a certificate vanish at one point (at a placed C7 label it vanishes at the centre: the
signed support lies in the annulus `{r < ρ < ρc r}`). Then `λ₋ ≤ 1`, and the threshold reserve
(13.20), `b < λ₋ a'_R`, gives `b < a'_R` for every cut `R`. So every cut of the certificate is a
**strict low-ratio pair at D-scale above the threshold**:
* its two contact sets lie at constrained `D`-internal distance `> b`;
* its anchors are joined by an `E`-route in the upper tube of length `< c'·a'_R`, with `c' < c₁`
  ((13.20) and `λ₋ ≤ λ₊`).

At a C7 label of radius `r` the threshold is `b = b'·c(r)` with `b'` one of the label constants
`K.b'`. In `O1BoxCertInputC7r` the constants `K` are chosen before `σR`, so `b'` cannot depend on the
shift `σ`; the label radius is `64^(j+σ)` while the marks of the event `o1pMarks` sit at radius
`64^j`. The report explains why the paper's construction cannot meet this for large `σ`.

**No cut, no wall crossing** (`o1cert_noLeaf_insertion`). With no leaf gate (`m = 0`), so in
particular with no cut (`nr = 0` forces `m = 0`, since `leafMark` is injective), the outer wall has
no hole. Then every insertion route from a contact outside the body `L` either
* crosses the wall (it enters the inner body `Lin`), which costs weighted `E`-length
  `> 2 c∗ A` and forces `a > 8A` through (13.19); or
* avoids `Lin`, so it runs at weight `≥ 1` and the contacts are `E`-close: `E(x, y) < c∗·a/2`.

At a placed C7 label the eligible contacts lie outside the body (`o1cert_C7_noCut`), so a
certificate without a cut needs `a' > 8A'` or `E`-close contacts for every eligible pair.

**Repaired convention: thin, heavy walls** (`o1cert_conv_thinWall`, from the general crossing bound
`o1cert_cross_wall`). If the profile is `≤ 0` on every buffer (so the holes carry no discount),
`B₋ ≥ 1` and the upper tube is discounted (`λ₊ < 1`), then any eligible pair with a contact outside
`L` forces `a_wall < a/4` and `8A/a < B₋`.

**Generic form** (`o1cert_certAt_cut_macroscopic`): the cut statement holds at any placed datum
whose profile vanishes somewhere, with the datum's own threshold (C5's placement included).

**Suggested restatement** (§4, `O1CertInputC7rS`): the same generic `O1BoxCertInput` at a contract
whose templates carry their own label record, agreeing with `K₀` off `b'` and `rG`. It is implied
by the fixed-record form (`o1cert_C7rS_of_C7r`), is consistent (`o1cert_C7rS_of_one_le`), and still
gives the marginal restoration bound (`o1cert_C7rS_marginal`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. The threshold reserve forces macroscopic cuts -/

/-- **`λ₋ ≤ 1` as soon as the profile vanishes somewhere** (weight `e^0 = 1` there). -/
theorem o1cert_lamMinus_le_one {X : Type*} [MetricSpace X] (cert : S17.WallCertificate X)
    {x₀ : X} (h0 : cert.profile x₀ = 0) : cert.lamMinus ≤ 1 := by
  have h := cert.weight_lower x₀
  rwa [h0, mul_zero, Real.exp_zero] at h

/-- **The threshold lies below every cut's lower bound** ((13.20)'s `b < λ₋ a'_R` with `λ₋ ≤ 1`). -/
theorem o1cert_b_lt_cutLow {X : Type*} [MetricSpace X] (cert : S17.WallCertificate X)
    {x₀ : X} (h0 : cert.profile x₀ = 0) (R : Fin cert.nr) : cert.b < cert.cutLow R := by
  have h1 := cert.reserve_threshold R
  have h2 := o1cert_lamMinus_le_one cert h0
  have h3 := cert.cutLow_pos R
  nlinarith

/-- `λ₋ ≤ λ₊` once the upper tube is nonempty. -/
theorem o1cert_lamMinus_le_lamPlus {X : Type*} [MetricSpace X] (cert : S17.WallCertificate X)
    {x : X} (hx : x ∈ cert.upperTube) : cert.lamMinus ≤ cert.lamPlus :=
  (cert.weight_lower x).trans (cert.weight_tube x hx)

/-- **The protected middle is short against the cut's lower bound**: with a nonempty upper tube,
(13.20) gives `ℓ_R + 2 η_cut < c'·a'_R`. -/
theorem o1cert_markUpper_lt {X : Type*} [MetricSpace X] (cert : S17.WallCertificate X)
    {x : X} (hx : x ∈ cert.upperTube) (R : Fin cert.nr) :
    cert.markUpper R + 2 * cert.ηcut < cert.cprime * cert.cutLow R := by
  have h1 := cert.reserve_shortcut R
  have hle := o1cert_lamMinus_le_lamPlus cert hx
  have hB := cert.Bplus_nonneg
  have hδ := cert.δ_nonneg
  have hlp := cert.lamPlus_pos
  have hc := cert.cprime_pos
  have hcl := cert.cutLow_pos R
  have h0 : 0 ≤ 2 * cert.Bplus * cert.δ := by positivity
  have h3 : cert.cprime * cert.lamMinus * cert.cutLow R ≤
      cert.cprime * cert.lamPlus * cert.cutLow R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hc.le) hcl.le
  have h4 : cert.lamPlus * (cert.markUpper R + 2 * cert.ηcut) <
      cert.lamPlus * (cert.cprime * cert.cutLow R) := by nlinarith
  exact lt_of_mul_lt_mul_left h4 hlp.le

/-- **F2 at the certificate level: every cut is a strict low-ratio pair at `D`-scale above the
threshold.** For a valid certificate whose profile vanishes somewhere and every cut `R`:
`b < a'_R`; the contact sets of the two cut gates lie at constrained `D`-internal distance `> b`;
and the anchors of the two cut gates are joined by an `E`-route in the upper tube of length
`< c'·a'_R`, where `c' < c₁`. -/
theorem o1cert_cut_lowRatio {X : Type*} [MetricSpace X] (cert : S17.WallCertificate X)
    {D E : LSCMetric X} {eligible : Set (X × X)} (hv : cert.Valid D E eligible)
    {x₀ : X} (h0 : cert.profile x₀ = 0) (R : Fin cert.nr) :
    cert.b < cert.cutLow R ∧ cert.cprime < cert.c1 ∧
    (∀ x y (hx : x ∈ cert.cutK R) (hy : y ∈ cert.cutK R),
      x ∈ cert.cutJ R false → y ∈ cert.cutJ R true →
      ENNReal.ofReal cert.b < D.toExtMetric.internal (cert.cutK R) (⟨x, hx⟩, ⟨y, hy⟩)) ∧
    (∀ p q, p ∈ cert.cutH R false → q ∈ cert.cutH R true →
      ∃ γ : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q),
        (∀ t, E.toExtMetric.val (γ t) ∈ cert.upperTube ∩ cert.U) ∧
        pathLength γ < ENNReal.ofReal (cert.cprime * cert.cutLow R)) := by
  have hbR := o1cert_b_lt_cutLow cert h0 R
  have hcl := cert.cutLow_pos R
  refine ⟨hbR, cert.cprime_lt, fun x y hx hy hxJ hyJ => ?_, fun p q hp hq => ?_⟩
  · exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hcl).mpr hbR)
      (hv.cutLower R x y hx hy hxJ hyJ)
  · obtain ⟨γ, hγ, hlen⟩ := hv.cutMiddleRoute R p q hp hq
    have hmid := o1cert_markUpper_lt cert (hγ 0).1 R
    refine ⟨γ, hγ, lt_of_le_of_lt hlen ?_⟩
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos cert.cprime_pos hcl)).mpr hmid

/-- **F2 at any placed label datum** (any placement, any convention; e.g. C5's `t18o1Place` or C7's
`o1boxPlaceC7`): if the datum's profile vanishes at one point, every certificate `O1RealCertAt` has
every cut at constrained `D`-internal scale `> θ.base.b` (the datum's threshold) for the recentred
metrics, and joins the cut's anchors by an `E`-route of length `< c'·a'_R`, `c' < θ.base.c1`. -/
theorem o1cert_certAt_cut_macroscopic {p : Parameters} (D E : Rule p) {r : ℝ} {z : Space p.d}
    {θ : T18PDc3bArmData p.d} {h : Distribution p.d} (hc : O1RealCertAt D E r z θ h)
    {x₀ : Space p.d} (h0 : θ.base.f x₀ = 0) :
    ∃ (cert : S17.WallCertificate (Space p.d)) (eX : Set (Space p.d × Space p.d)),
      cert.Valid (D (t18wlRec r z h)) (E (t18wlRec r z h)) eX ∧ cert.b = θ.base.b ∧
      ∀ R : Fin cert.nr, θ.base.b < cert.cutLow R ∧ cert.cprime < θ.base.c1 ∧
        (∀ x y (hx : x ∈ cert.cutK R) (hy : y ∈ cert.cutK R),
          x ∈ cert.cutJ R false → y ∈ cert.cutJ R true →
          ENNReal.ofReal θ.base.b <
            (D (t18wlRec r z h)).toExtMetric.internal (cert.cutK R) (⟨x, hx⟩, ⟨y, hy⟩)) ∧
        (∀ p q, p ∈ cert.cutH R false → q ∈ cert.cutH R true →
          ∃ γ : Path ((E (t18wlRec r z h)).toExtMetric.pt p)
              ((E (t18wlRec r z h)).toExtMetric.pt q),
            (∀ t, (E (t18wlRec r z h)).toExtMetric.val (γ t) ∈ cert.upperTube ∩ cert.U) ∧
            pathLength γ < ENNReal.ofReal (cert.cprime * cert.cutLow R)) := by
  obtain ⟨cert, eX, -, hf, -, -, -, -, hb, hc1, -, -, -, -, -, -, -, -, -, -, -, -, hv, -, -⟩ := hc
  have h0' : cert.profile x₀ = 0 := by rw [hf]; exact h0
  refine ⟨cert, eX, hv, hb, fun R => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := o1cert_cut_lowRatio cert hv h0' R
  rw [hb] at h1 h3
  rw [hc1] at h2
  exact ⟨h1, h2, h3, h4⟩

/-! ## §2. At a placed C7 label -/

/-- The cubical radius of `0` is `0`. -/
theorem o1cert_cubicalRadius_zero (d : ℕ) : cubicalRadius (0 : Space d) = 0 := by
  unfold cubicalRadius
  have : (fun i : Fin d => (0 : Space d) i) = 0 := by funext i; simp
  rw [this, norm_zero]

/-- **The placed C7 profile vanishes at the label centre** (its support lies in the annulus
`{r < ρ < ρc r}`). -/
theorem o1cert_C7_profile_center {d : ℕ} {ξ : ℝ} {c : ℝ → ℝ} {c₁ : ℝ} {K : T18C7Consts}
    {τ : T18O1Template d} (hτ : O1BoxGeomC7 K τ) (z : Space d) (r : ℝ) :
    (o1boxPlaceC7 ξ c c₁ K τ z r).base.f z = 0 := by
  have h0 : (0 : Space d) ∉ tsupport τ.f := fun h => by
    have := (hτ.hann h).1
    rw [o1cert_cubicalRadius_zero] at this
    linarith
  show τ.f (r⁻¹ • (z - z)) = 0
  rw [sub_self, smul_zero]
  exact image_eq_zero_of_notMem_tsupport h0

/-- **F2 at a placed C7 label** (strict or repaired convention: only the geometric part
`O1BoxGeomC7` is used). Every certificate `O1RealCertAt` for a placed C7 template at radius `r` has
threshold `b = b'·c(r)`, and every one of its cuts is a strict low-ratio pair at `D`-scale
`> b'·c(r)` for the recentred metrics: the two cut contact sets lie at constrained `D`-internal
distance `> b'·c(r)`, and their anchors are joined by an `E`-route in the upper tube of length
`< c'·a'_R` with `c' < c₁`. -/
theorem o1cert_C7_cut_macroscopic {p : Parameters} (D E : Rule p) {ξ : ℝ} {c : ℝ → ℝ} {c₁ : ℝ}
    {K : T18C7Consts} {τ : T18O1Template p.d} (hτ : O1BoxGeomC7 K τ) {z : Space p.d} {r : ℝ}
    {h : Distribution p.d} (hc : O1RealCertAt D E r z (o1boxPlaceC7 ξ c c₁ K τ z r) h) :
    ∃ (cert : S17.WallCertificate (Space p.d)) (eX : Set (Space p.d × Space p.d)),
      cert.Valid (D (t18wlRec r z h)) (E (t18wlRec r z h)) eX ∧ cert.b = K.b' * c r ∧
      cert.c1 = c₁ ∧ cert.profile = (o1boxPlaceC7 ξ c c₁ K τ z r).base.f ∧
      ∀ R : Fin cert.nr, K.b' * c r < cert.cutLow R ∧ cert.cprime < c₁ ∧
        (∀ x y (hx : x ∈ cert.cutK R) (hy : y ∈ cert.cutK R),
          x ∈ cert.cutJ R false → y ∈ cert.cutJ R true →
          ENNReal.ofReal (K.b' * c r) <
            (D (t18wlRec r z h)).toExtMetric.internal (cert.cutK R) (⟨x, hx⟩, ⟨y, hy⟩)) ∧
        (∀ p q, p ∈ cert.cutH R false → q ∈ cert.cutH R true →
          ∃ γ : Path ((E (t18wlRec r z h)).toExtMetric.pt p)
              ((E (t18wlRec r z h)).toExtMetric.pt q),
            (∀ t, (E (t18wlRec r z h)).toExtMetric.val (γ t) ∈ cert.upperTube ∩ cert.U) ∧
            pathLength γ < ENNReal.ofReal (cert.cprime * cert.cutLow R)) := by
  obtain ⟨cert, eX, -, hf, -, -, -, -, hb, hc1, -, -, -, -, -, -, -, -, -, -, -, -, hv, -, -⟩ := hc
  have h0 : cert.profile z = 0 := by rw [hf]; exact o1cert_C7_profile_center hτ z r
  have hb' : cert.b = K.b' * c r := hb
  have hc1' : cert.c1 = c₁ := hc1
  refine ⟨cert, eX, hv, hb', hc1', hf, fun R => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := o1cert_cut_lowRatio cert hv h0 R
  rw [hb'] at h1 h3
  rw [hc1'] at h2
  exact ⟨h1, h2, h3, h4⟩

/-- **F2 on the named hypothesis at C7 with the repaired convention.** Every certificate that
`O1BoxCertInputC7r` can supply at a label of level `j + σ` (a placed template paired with its
discount set, satisfying `O1BoxOKC7r K`) has every cut at constrained `D`-internal scale
`> K.b'·c(64^(j+σ))` for the recentred metrics; `K` is the one constant record of the hypothesis,
fixed before the shift `σ`. -/
theorem o1cert_C7r_cut_macroscopic {p : Parameters} (D E : Rule p) {c : ℝ → ℝ} {c₁ : ℝ}
    {K : T18C7Consts} {τD : T18O1Template p.d × Set (Space p.d)} (hτ : O1BoxOKC7r K τD)
    {z : Space p.d} {J : ℤ} {h : Distribution p.d}
    (hc : O1RealCertAt D E ((64 : ℝ) ^ J) z (o1boxPlaceC7 p.ξ.1 c c₁ K τD.1 z ((64 : ℝ) ^ J)) h) :
    ∃ (cert : S17.WallCertificate (Space p.d)) (eX : Set (Space p.d × Space p.d)),
      cert.Valid (D (t18wlRec ((64 : ℝ) ^ J) z h)) (E (t18wlRec ((64 : ℝ) ^ J) z h)) eX ∧
      ∀ R : Fin cert.nr, K.b' * c ((64 : ℝ) ^ J) < cert.cutLow R ∧
        ∀ x y (hx : x ∈ cert.cutK R) (hy : y ∈ cert.cutK R),
          x ∈ cert.cutJ R false → y ∈ cert.cutJ R true →
          ENNReal.ofReal (K.b' * c ((64 : ℝ) ^ J)) <
            (D (t18wlRec ((64 : ℝ) ^ J) z h)).toExtMetric.internal (cert.cutK R)
              (⟨x, hx⟩, ⟨y, hy⟩) := by
  obtain ⟨cert, eX, hv, -, -, -, hR⟩ := o1cert_C7_cut_macroscopic D E hτ.1.1 hc
  exact ⟨cert, eX, hv, fun R => ⟨(hR R).1, (hR R).2.2.1⟩⟩

/-! ## §3. With no leaf gate the insertion cannot use the discount cheaply -/

/-- **With no leaf gate the outer wall has no hole, so an `E`-path from outside `L` into `Lin` pays
the whole wall**: its weighted `E`-length is at least `c∗·B₋·a_wall` (the slab between the last
upper-level and the first lower-level hit lies in the wall constraint, where the weight is `≥ B₋`;
its `D`-length is `≥ a_wall` by the outer lower test). -/
theorem o1cert_noLeaf_cross {X : Type*} [MetricSpace X] (cert : S17.WallCertificate X)
    {D E : LSCMetric X} {eligible : Set (X × X)} (hv : cert.Valid D E eligible)
    (hm : cert.m = 0) (hval : Continuous E.toExtMetric.val)
    {x p : X} (γ : Path (E.toExtMetric.pt x) (E.toExtMetric.pt p)) (hx : x ∉ cert.L)
    {t₀ : unitInterval} (ht₀ : E.toExtMetric.val (γ t₀) ∈ cert.Lin) :
    ENNReal.ofReal (cert.cstar * (cert.Bminus * cert.aWall)) ≤
      pathWeightedLength (cert.weight ∘ E.toExtMetric.val) γ := by
  set Q : ℝ → X := E.toExtMetric.val ∘ γ.extend with hQ
  have hQc : Continuous Q := hval.comp γ.continuous_extend
  have hQ0 : Q 0 = x := by simp [Q]
  have hQt : Q t₀ = E.toExtMetric.val (γ t₀) := by
    simp only [Q, Function.comp_apply, Path.extend_apply γ t₀.2, Subtype.coe_eta]
  set g : ℝ → ℝ := fun u => -(cert.outerWall.coordinate (Q u)) with hgdef
  have hg : ContinuousOn g (Icc 0 (t₀ : ℝ)) :=
    ((cert.outerWall.coordinate.continuous.comp hQc).neg).continuousOn
  have hlh : -cert.outerWall.high < -cert.outerWall.low := neg_lt_neg cert.outerWall.low_lt_high
  have hs : g 0 ≤ -cert.outerWall.high := by
    simp only [g]; rw [hQ0]; exact neg_le_neg (cert.outer_exterior x hx)
  have ht : -cert.outerWall.low ≤ g t₀ := by
    simp only [g]; rw [hQt]; exact neg_le_neg (cert.outer_inner _ ht₀)
  obtain ⟨a, b, h0a, hab, hbt, hga, hgb, hslab⟩ :=
    S17.exists_slab_subinterval t₀.2.1 hg hlh hs ht
  have hga' : cert.outerWall.coordinate (Q a) = cert.outerWall.high := by
    simp only [g] at hga; linarith
  have hgb' : cert.outerWall.coordinate (Q b) = cert.outerWall.low := by
    simp only [g] at hgb; linarith
  have hsl : ∀ u ∈ Icc a b, cert.outerWall.low ≤ cert.outerWall.coordinate (Q u) ∧
      cert.outerWall.coordinate (Q u) ≤ cert.outerWall.high := fun u hu => by
    have := hslab hu
    simp only [g, mem_Icc] at this
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have hK : MapsTo Q (Icc a b) cert.outerWall.constraint := fun u hu => by
    refine cert.outerWall.slab_confinement ⟨?_, (hsl u hu).1, (hsl u hu).2⟩
    rcases eq_or_lt_of_le (hsl u hu).2 with he | hlt
    · exact cert.outer_region _ (Or.inr he)
    · refine cert.outer_region _ (Or.inl ?_)
      by_contra hn
      exact absurd (cert.outer_exterior _ hn) (not_le.mpr hlt)
  have hnohole : ∀ u, Q u ∉ cert.outerWall.holes := fun u hu => by
    obtain ⟨i, -⟩ := mem_iUnion.mp (cert.outer_holes hu)
    exact absurd i.2 (by omega)
  have hcurveE : E.toExtMetric.IsCurve Q a b := ⟨hab, γ.continuous_extend.continuousOn⟩
  have hcurveD : D.toExtMetric.IsCurve Q a b := (hv.comparable.isCurve_iff Q a b).mpr hcurveE
  have hint : ENNReal.ofReal cert.aWall ≤
      D.toExtMetric.internal cert.outerWall.constraint
        (⟨Q a, hK (left_mem_Icc.mpr hab)⟩, ⟨Q b, hK (right_mem_Icc.mpr hab)⟩) := by
    rw [ExtMetric.internal_comm]
    exact hv.outerLower ⟨Q b, hK (right_mem_Icc.mpr hab)⟩ ⟨Q a, hK (left_mem_Icc.mpr hab)⟩ hgb' hga'
  have hlen : ENNReal.ofReal cert.aWall ≤ D.toExtMetric.len Q a b :=
    hint.trans (D.toExtMetric.internal_le_len cert.outerWall.constraint hcurveD hK)
  have hw : ENNReal.ofReal cert.Bminus * D.toExtMetric.len Q a b ≤
      D.toExtMetric.weightedLen cert.weight Q a b :=
    HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength hab
      (fun u hu => cert.wall_weight (Q u) (hK hu) (hnohole u) (hsl u hu).1 (hsl u hu).2)
  have hmono : D.toExtMetric.weightedLen cert.weight Q a b ≤
      D.toExtMetric.weightedLen cert.weight Q 0 1 :=
    HigherDimLQGMetric.weightedLength_mono_interval h0a hab (hbt.trans t₀.2.2)
  have hcomp := (hv.comparable.weightedLength_compare cert.weight Q 0 1).1
  have hE : E.toExtMetric.weightedLen cert.weight Q 0 1 =
      pathWeightedLength (cert.weight ∘ E.toExtMetric.val) γ := rfl
  rw [← hE, ENNReal.ofReal_mul cert.cstar_pos.le, ENNReal.ofReal_mul cert.Bminus_pos.le]
  calc ENNReal.ofReal cert.cstar * (ENNReal.ofReal cert.Bminus * ENNReal.ofReal cert.aWall)
      ≤ ENNReal.ofReal cert.cstar * (ENNReal.ofReal cert.Bminus * D.toExtMetric.len Q a b) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hlen)
    _ ≤ ENNReal.ofReal cert.cstar * D.toExtMetric.weightedLen cert.weight Q 0 1 :=
        mul_le_mul' le_rfl (hw.trans hmono)
    _ ≤ _ := hcomp

/-- **No leaf gate: insertion either crosses the wall (`a > 8A`) or the contacts are `E`-close.**
For a valid certificate with no leaf gate, whose weight is `≥ 1` where the profile is `≤ 0`, and an
eligible pair of contacts outside the body `L`: either `8A < a`, or `E(x, y) < c∗·a/2`. (An access
path entering the inner body pays `> 2 c∗ A` by `o1cert_noLeaf_cross` and (13.18), which (13.19)
turns into `a > 8A`; otherwise both access paths and, since the tube then cannot carry a discount,
the tree route run at weight `≥ 1`, and (13.19) bounds their total `E`-length.) -/
theorem o1cert_noLeaf_insertion {X : Type*} [MetricSpace X] (cert : S17.WallCertificate X)
    {D E : LSCMetric X} {eligible : Set (X × X)} (hv : cert.Valid D E eligible)
    (hm : cert.m = 0) (hval : Continuous E.toExtMetric.val)
    (hw1 : ∀ x, cert.profile x ≤ 0 → 1 ≤ cert.weight x)
    {x y : X} (hxy : (x, y) ∈ eligible) (hx : x ∉ cert.L) (hy : y ∉ cert.L) :
    8 * cert.A < cert.a ∨
      E.toExtMetric (x, y) < ENNReal.ofReal (cert.cstar * cert.a / 2) := by
  obtain ⟨p, q, left, right, tree, -, -, htree, hlc, hrc, htube, -, -, -⟩ :=
    hv.insertionRoute x y hxy
  have hcs := cert.cstar_pos
  have hη₀ := cert.η₀_nonneg
  have hLT := cert.LT_nonneg
  have hlp := cert.lamPlus_pos
  have hkey : 2 * cert.η₀ + cert.lamPlus * cert.LT < cert.cstar * cert.a / 2 := by
    have hres := cert.reserve_insertion
    rw [div_lt_iff₀ hcs] at hres
    linarith
  have hpos : ∀ u, 0 < cert.profile u → u ∈ cert.Lin := fun u hu => by
    rcases cert.carrier_sub (cert.carrier_pos u hu) with h | h
    · exact h
    · obtain ⟨i, -⟩ := mem_iUnion.mp h
      exact absurd i.2 (by omega)
  have hcross : ∀ {x' p' : X} (γ : Path (E.toExtMetric.pt x') (E.toExtMetric.pt p')),
      x' ∉ cert.L →
      pathWeightedLength (cert.weight ∘ E.toExtMetric.val) γ ≤ ENNReal.ofReal cert.η₀ →
      (∃ t, E.toExtMetric.val (γ t) ∈ cert.Lin) → 8 * cert.A < cert.a := by
    intro x' p' γ hx' hc ht
    obtain ⟨t, ht⟩ := ht
    have h1 := (o1cert_noLeaf_cross cert hv hm hval γ hx' ht).trans hc
    rw [ENNReal.ofReal_le_ofReal_iff hη₀] at h1
    have h2 := cert.reserve_wall
    have h3 : cert.cstar * (2 * cert.A) < cert.cstar * (cert.Bminus * cert.aWall) :=
      mul_lt_mul_of_pos_left h2 hcs
    have h4 : 0 ≤ cert.lamPlus * cert.LT := mul_nonneg hlp.le hLT
    nlinarith
  by_cases hL : ∃ t, E.toExtMetric.val (left t) ∈ cert.Lin
  · exact Or.inl (hcross left hx hlc hL)
  by_cases hR : ∃ t, E.toExtMetric.val (right t) ∈ cert.Lin
  · exact Or.inl (hcross right hy hrc hR)
  right
  simp only [not_exists] at hL hR
  have hwL : ∀ t, 1 ≤ cert.weight (E.toExtMetric.val (left t)) := fun t =>
    hw1 _ (not_lt.mp fun h => hL t (hpos _ h))
  have hwR : ∀ t, 1 ≤ cert.weight (E.toExtMetric.val (right t)) := fun t =>
    hw1 _ (not_lt.mp fun h => hR t (hpos _ h))
  have hlenOf : ∀ {x' p' : X} (γ : Path (E.toExtMetric.pt x') (E.toExtMetric.pt p')),
      (∀ t, 1 ≤ cert.weight (E.toExtMetric.val (γ t))) →
      pathWeightedLength (cert.weight ∘ E.toExtMetric.val) γ ≤ ENNReal.ofReal cert.η₀ →
      pathLength γ ≤ ENNReal.ofReal cert.η₀ := by
    intro x' p' γ hw hc
    have h := HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength
      (w := cert.weight ∘ E.toExtMetric.val) (P := γ.extend) (m := 1)
      (zero_le_one : (0 : ℝ) ≤ 1) (fun u hu => by
        simp only [Function.comp_apply, Path.extend_apply γ hu]
        exact hw ⟨u, hu⟩)
    rw [ENNReal.ofReal_one, one_mul] at h
    exact h.trans hc
  have hlenL := hlenOf left hwL hlc
  have hlenR := hlenOf right hwR hrc
  -- the tube carries no discount: otherwise the port `p` lies in `Lin`
  have hlam1 : 1 ≤ cert.lamPlus := by
    by_contra hlt
    rw [not_le] at hlt
    have hp : E.toExtMetric.val (tree 0) ∈ cert.upperTube := htube 0
    rw [Path.source, ExtMetric.val_pt] at hp
    have hwp : cert.weight p < 1 := lt_of_le_of_lt (cert.weight_tube p hp) hlt
    have hfp : 0 < cert.profile p := by
      by_contra hn
      exact absurd (hw1 p (not_lt.mp hn)) (not_le.mpr hwp)
    have h1 := hL 1
    rw [Path.target, ExtMetric.val_pt] at h1
    exact h1 (hpos p hfp)
  have htree' : pathLength tree ≤ ENNReal.ofReal (cert.lamPlus * cert.LT) :=
    htree.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hLT hlam1))
  set ζ := (left.trans tree).trans right.symm with hζ
  have hdist : E.toExtMetric (x, y) ≤ pathLength ζ := by
    have h := edist_le_curveLength ζ.extend (zero_le_one : (0 : ℝ) ≤ 1)
    rw [Path.extend_zero, Path.extend_one, ExtMetric.edist_pt] at h
    exact h
  have hsum : pathLength ζ ≤ ENNReal.ofReal (2 * cert.η₀ + cert.lamPlus * cert.LT) := by
    rw [hζ, pathLength_trans, pathLength_trans, pathLength_symm]
    calc pathLength left + pathLength tree + pathLength right
        ≤ ENNReal.ofReal cert.η₀ + ENNReal.ofReal (cert.lamPlus * cert.LT) +
          ENNReal.ofReal cert.η₀ := add_le_add (add_le_add hlenL htree') hlenR
      _ = ENNReal.ofReal (2 * cert.η₀ + cert.lamPlus * cert.LT) := by
        rw [← ENNReal.ofReal_add hη₀ (mul_nonneg hlp.le hLT),
          ← ENNReal.ofReal_add (add_nonneg hη₀ (mul_nonneg hlp.le hLT)) hη₀]
        congr 1; ring
  exact (hdist.trans hsum).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by
    have := cert.a_pos; positivity)).mpr hkey)

/-- With no cut there is no leaf gate (`leafMark : Fin m → Fin nr` is injective). -/
theorem o1cert_m_eq_zero_of_nr {X : Type*} [MetricSpace X] (cert : S17.WallCertificate X)
    (hnr : cert.nr = 0) : cert.m = 0 := by
  rcases Nat.eq_zero_or_pos cert.m with h | h
  · exact h
  · exact absurd (cert.leafMark ⟨0, h⟩).2 (by omega)

/-- **No cut at a placed C7 label: insertion forces `a' > 8A'` or `E`-close contacts.** For every
certificate `O1RealCertAt` at a placed C7 template (any convention; `ξ ≥ 0`), if the certificate
has no cut (or no leaf gate), then every eligible arm pair of the field has contacts outside the
body (the C7 arms stay in `{ρ ≥ ρc r}`, the working region in `{ρ < ρc r}`), so either
`8·A'·c(r) < a'·c(r)` or the two contacts are at recentred `E`-distance `< c∗·a'·c(r)/2`. -/
theorem o1cert_C7_noCut {p : Parameters} (D E : Rule p) {ξ : ℝ} {c : ℝ → ℝ} {c₁ : ℝ}
    {K : T18C7Consts} {τ : T18O1Template p.d} (hτ : O1BoxGeomC7 K τ) (hξ : 0 ≤ ξ)
    {z : Space p.d} {r : ℝ} (hr : 0 < r) {h : Distribution p.d}
    (hval : Continuous (E (t18wlRec r z h)).toExtMetric.val)
    (hc : O1RealCertAt D E r z (o1boxPlaceC7 ξ c c₁ K τ z r) h) :
    ∃ (cert : S17.WallCertificate (Space p.d)) (eX : Set (Space p.d × Space p.d)),
      cert.Valid (D (t18wlRec r z h)) (E (t18wlRec r z h)) eX ∧ (cert.nr = 0 → cert.m = 0) ∧
      (cert.m = 0 → ∀ PQ, (h, PQ) ∈ t18pdc3bEligible D r z (o1boxPlaceC7 ξ c c₁ K τ z r) →
        8 * (K.A' * c r) < K.a' * c r ∨
          (E (t18wlRec r z h)).toExtMetric (PQ.1.1 0, PQ.2.1 1) <
            ENNReal.ofReal (cert.cstar * (K.a' * c r) / 2)) := by
  obtain ⟨cert, eX, hw, hf, hW, -, -, hA, -, -, ha, -, -, -, -, -, -, -, -, -, -, -, hv, -,
    helig⟩ := hc
  refine ⟨cert, eX, hv, o1cert_m_eq_zero_of_nr cert, fun hm PQ hPQ => ?_⟩
  have hw1 : ∀ x, cert.profile x ≤ 0 → 1 ≤ cert.weight x := fun x hx => by
    have hwx : cert.weight x = Real.exp (-ξ * cert.profile x) := by
      rw [congrFun hw x, hf]; rfl
    rw [hwx]
    exact Real.one_le_exp (by nlinarith)
  have hout : ∀ w, K.ρc * r ≤ cubicalRadius (w - z) → w ∉ cert.L := fun w hw hwL => by
    have hwW : w ∈ cert.W := cert.L_sub_W hwL
    rw [hW] at hwW
    obtain ⟨u, hu, rfl⟩ := hwW
    have h1 := hτ.hWin hu
    rw [t18o1_cr_pt z hr] at hw
    have : r * cubicalRadius u < r * K.ρc := mul_lt_mul_of_pos_left h1 hr
    linarith
  have hEl := hPQ.1
  have hx : PQ.1.1 0 ∉ cert.L := hout _ (hEl.2.2.2.2.1 (mem_range_self _))
  have hy : PQ.2.1 1 ∉ cert.L := hout _ (hEl.2.2.2.2.2 (mem_range_self _))
  have hres := o1cert_noLeaf_insertion cert hv hm hval hw1 (helig PQ hPQ) hx hy
  rw [hA, ha] at hres
  exact hres

/-! ## §3b. Under the repaired convention, cheap insertion forces thin heavy walls -/

/-- **Crossing the outer wall, general weight bound**: if the weight is `≥ B_w > 0` on the whole
outer slab (holes included), an `E`-path from outside `L` into `Lin` has weighted `E`-length
`≥ c∗·B_w·a_wall`. -/
theorem o1cert_cross_wall {X : Type*} [MetricSpace X] (cert : S17.WallCertificate X)
    {D E : LSCMetric X} {eligible : Set (X × X)} (hv : cert.Valid D E eligible)
    (hval : Continuous E.toExtMetric.val) {Bw : ℝ} (hBw : 0 ≤ Bw)
    (hwB : ∀ u ∈ cert.outerWall.constraint, cert.outerWall.low ≤ cert.outerWall.coordinate u →
      cert.outerWall.coordinate u ≤ cert.outerWall.high → Bw ≤ cert.weight u)
    {x p : X} (γ : Path (E.toExtMetric.pt x) (E.toExtMetric.pt p)) (hx : x ∉ cert.L)
    {t₀ : unitInterval} (ht₀ : E.toExtMetric.val (γ t₀) ∈ cert.Lin) :
    ENNReal.ofReal (cert.cstar * (Bw * cert.aWall)) ≤
      pathWeightedLength (cert.weight ∘ E.toExtMetric.val) γ := by
  set Q : ℝ → X := E.toExtMetric.val ∘ γ.extend with hQ
  have hQc : Continuous Q := hval.comp γ.continuous_extend
  have hQ0 : Q 0 = x := by simp [Q]
  have hQt : Q t₀ = E.toExtMetric.val (γ t₀) := by
    simp only [Q, Function.comp_apply, Path.extend_apply γ t₀.2, Subtype.coe_eta]
  set g : ℝ → ℝ := fun u => -(cert.outerWall.coordinate (Q u)) with hgdef
  have hg : ContinuousOn g (Icc 0 (t₀ : ℝ)) :=
    ((cert.outerWall.coordinate.continuous.comp hQc).neg).continuousOn
  have hlh : -cert.outerWall.high < -cert.outerWall.low := neg_lt_neg cert.outerWall.low_lt_high
  have hs : g 0 ≤ -cert.outerWall.high := by
    simp only [g]; rw [hQ0]; exact neg_le_neg (cert.outer_exterior x hx)
  have ht : -cert.outerWall.low ≤ g t₀ := by
    simp only [g]; rw [hQt]; exact neg_le_neg (cert.outer_inner _ ht₀)
  obtain ⟨a, b, h0a, hab, hbt, hga, hgb, hslab⟩ :=
    S17.exists_slab_subinterval t₀.2.1 hg hlh hs ht
  have hga' : cert.outerWall.coordinate (Q a) = cert.outerWall.high := by
    simp only [g] at hga; linarith
  have hgb' : cert.outerWall.coordinate (Q b) = cert.outerWall.low := by
    simp only [g] at hgb; linarith
  have hsl : ∀ u ∈ Icc a b, cert.outerWall.low ≤ cert.outerWall.coordinate (Q u) ∧
      cert.outerWall.coordinate (Q u) ≤ cert.outerWall.high := fun u hu => by
    have := hslab hu
    simp only [g, mem_Icc] at this
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have hK : MapsTo Q (Icc a b) cert.outerWall.constraint := fun u hu => by
    refine cert.outerWall.slab_confinement ⟨?_, (hsl u hu).1, (hsl u hu).2⟩
    rcases eq_or_lt_of_le (hsl u hu).2 with he | hlt
    · exact cert.outer_region _ (Or.inr he)
    · refine cert.outer_region _ (Or.inl ?_)
      by_contra hn
      exact absurd (cert.outer_exterior _ hn) (not_le.mpr hlt)
  have hcurveE : E.toExtMetric.IsCurve Q a b := ⟨hab, γ.continuous_extend.continuousOn⟩
  have hcurveD : D.toExtMetric.IsCurve Q a b := (hv.comparable.isCurve_iff Q a b).mpr hcurveE
  have hint : ENNReal.ofReal cert.aWall ≤
      D.toExtMetric.internal cert.outerWall.constraint
        (⟨Q a, hK (left_mem_Icc.mpr hab)⟩, ⟨Q b, hK (right_mem_Icc.mpr hab)⟩) := by
    rw [ExtMetric.internal_comm]
    exact hv.outerLower ⟨Q b, hK (right_mem_Icc.mpr hab)⟩ ⟨Q a, hK (left_mem_Icc.mpr hab)⟩ hgb' hga'
  have hlen : ENNReal.ofReal cert.aWall ≤ D.toExtMetric.len Q a b :=
    hint.trans (D.toExtMetric.internal_le_len cert.outerWall.constraint hcurveD hK)
  have hw : ENNReal.ofReal Bw * D.toExtMetric.len Q a b ≤
      D.toExtMetric.weightedLen cert.weight Q a b :=
    HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength hab
      (fun u hu => hwB (Q u) (hK hu) (hsl u hu).1 (hsl u hu).2)
  have hmono : D.toExtMetric.weightedLen cert.weight Q a b ≤
      D.toExtMetric.weightedLen cert.weight Q 0 1 :=
    HigherDimLQGMetric.weightedLength_mono_interval h0a hab (hbt.trans t₀.2.2)
  have hcomp := (hv.comparable.weightedLength_compare cert.weight Q 0 1).1
  have hE : E.toExtMetric.weightedLen cert.weight Q 0 1 =
      pathWeightedLength (cert.weight ∘ E.toExtMetric.val) γ := rfl
  rw [← hE, ENNReal.ofReal_mul cert.cstar_pos.le, ENNReal.ofReal_mul hBw]
  calc ENNReal.ofReal cert.cstar * (ENNReal.ofReal Bw * ENNReal.ofReal cert.aWall)
      ≤ ENNReal.ofReal cert.cstar * (ENNReal.ofReal Bw * D.toExtMetric.len Q a b) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hlen)
    _ ≤ ENNReal.ofReal cert.cstar * D.toExtMetric.weightedLen cert.weight Q 0 1 :=
        mul_le_mul' le_rfl (hw.trans hmono)
    _ ≤ _ := hcomp

/-- **Under the repaired convention, a discounted insertion forces thin, heavy walls.** Let the
profile be `≤ 0` on every buffer (`O1BoxConv.nonpos`; so on the leaf gates, their holes and the
outer wall's holes), let the weight be `≥ 1` where the profile is `≤ 0`, let `1 ≤ B₋`, and let the
upper tube carry a discount (`λ₊ < 1`). Then any eligible pair with a contact outside `L` gives
`a_wall < a/4`, hence (13.18) `8A/a < B₋`: the outer wall must be thinner than a quarter of the
insertion charge and heavier than `8A/a`. (The tube lies in `{f > 0} ⊆ Lin` — the holes carry no
discount — so the access path ends in `Lin` and crosses the slab at weight `≥ 1`.) -/
theorem o1cert_conv_thinWall {X : Type*} [MetricSpace X] (cert : S17.WallCertificate X)
    {D E : LSCMetric X} {eligible : Set (X × X)} (hv : cert.Valid D E eligible)
    (hval : Continuous E.toExtMetric.val)
    (hbuf : ∀ k, ∀ x ∈ cert.buffers k, cert.profile x ≤ 0)
    (hw1 : ∀ x, cert.profile x ≤ 0 → 1 ≤ cert.weight x) (hB1 : 1 ≤ cert.Bminus)
    (hlam : cert.lamPlus < 1) {x y : X} (hxy : (x, y) ∈ eligible) (hx : x ∉ cert.L) :
    cert.aWall < cert.a / 4 ∧ 8 * cert.A < cert.Bminus * cert.a := by
  obtain ⟨p, q, left, right, tree, -, -, -, hlc, -, htube, -, -, -⟩ := hv.insertionRoute x y hxy
  have hcs := cert.cstar_pos
  have hη₀ := cert.η₀_nonneg
  have hLT := cert.LT_nonneg
  have hlp := cert.lamPlus_pos
  have hkey : 2 * cert.η₀ + cert.lamPlus * cert.LT < cert.cstar * cert.a / 2 := by
    have hres := cert.reserve_insertion
    rw [div_lt_iff₀ hcs] at hres
    linarith
  -- the holes carry no discount
  have hhole : ∀ i, ∀ u ∈ cert.leafHole i, cert.profile u ≤ 0 := fun i u hu =>
    hbuf _ u (cert.leafOuter_buffer i (cert.leafHole_sub i hu))
  have hpos : ∀ u, 0 < cert.profile u → u ∈ cert.Lin := fun u hu => by
    rcases cert.carrier_sub (cert.carrier_pos u hu) with h | h
    · exact h
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact absurd (hhole i u hi) (not_le.mpr hu)
  -- the port `p` lies in `Lin`
  have hp : E.toExtMetric.val (tree 0) ∈ cert.upperTube := htube 0
  rw [Path.source, ExtMetric.val_pt] at hp
  have hwp : cert.weight p < 1 := lt_of_le_of_lt (cert.weight_tube p hp) hlam
  have hfp : 0 < cert.profile p := by
    by_contra hn
    exact absurd (hw1 p (not_lt.mp hn)) (not_le.mpr hwp)
  have hpL : E.toExtMetric.val (left 1) ∈ cert.Lin := by
    rw [Path.target, ExtMetric.val_pt]; exact hpos p hfp
  -- the slab has weight `≥ 1`
  have hwB : ∀ u ∈ cert.outerWall.constraint, cert.outerWall.low ≤ cert.outerWall.coordinate u →
      cert.outerWall.coordinate u ≤ cert.outerWall.high → (1 : ℝ) ≤ cert.weight u := by
    intro u hu hl hh
    by_cases hho : u ∈ cert.outerWall.holes
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (cert.outer_holes hho)
      exact hw1 u (hhole i u hi)
    · exact hB1.trans (cert.wall_weight u hu hho hl hh)
  have h1 := (o1cert_cross_wall cert hv hval zero_le_one hwB left hx hpL).trans hlc
  rw [ENNReal.ofReal_le_ofReal_iff hη₀, one_mul] at h1
  have h4 : 0 ≤ cert.lamPlus * cert.LT := mul_nonneg hlp.le hLT
  have haW : cert.aWall < cert.a / 4 := by
    have : cert.cstar * cert.aWall < cert.cstar * (cert.a / 4) := by nlinarith
    exact lt_of_mul_lt_mul_left this hcs.le
  refine ⟨haW, ?_⟩
  have h2 := cert.reserve_wall
  have hB0 := cert.Bminus_pos
  have : cert.Bminus * cert.aWall ≤ cert.Bminus * (cert.a / 4) :=
    mul_le_mul_of_nonneg_left haW.le hB0.le
  nlinarith

/-! ## §4. The restatement this file suggests: label constants carried by the template

The generic named hypothesis `O1BoxCertInput` allows any template type and placement. Its C7
instance `O1BoxCertInputC7r` fixes ONE constant record `K` (with Prop. 13.19's outputs `b'`, `rG`)
before the shift `σ`. The contract below lets each template carry its own record, agreeing with
`K₀` off `b'` and `rG`, so the threshold may depend on the template, hence on `σ` (Lemma 13.28's
order: microscopic ratio first, then the threshold, text 4137–4139 and 4164–4166). No signature
changes; the generic box statement and its marginal apply verbatim. -/

/-- **The C7 contract with label constants carried by the template** (repaired convention): the
template's record agrees with `K₀` except possibly in `b'` and `rG`, and the template paired with
its discount set satisfies `O1BoxOKC7r` for that record. -/
def O1CertOKC7rS {d : ℕ} (K₀ : T18C7Consts)
    (t : T18C7Consts × (T18O1Template d × Set (Space d))) : Prop :=
  O1BoxAgreeC7 t.1 K₀ ∧ O1BoxOKC7r t.1 t.2

/-- The placement reading the template's own record. -/
def o1certPlaceC7S {d : ℕ} (ξ : ℝ) (c : ℝ → ℝ) (c₁ : ℝ)
    (t : T18C7Consts × (T18O1Template d × Set (Space d))) (z : Space d) (r : ℝ) :
    T18PDc3bArmData d :=
  o1boxPlaceC7 ξ c c₁ t.1 t.2.1 z r

/-- **The named hypothesis at C7 with shift-dependent thresholds** (suggested restatement of
`O1BoxCertInputC7r`): as `O1BoxCertInputC7r`, with the record `K` moved into the templates. -/
def O1CertInputC7rS (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ η : ℝ)
    (K₀ : T18C7Consts) : Prop :=
  ∃ (θa r₀ : ℝ) (v : ℤ → Space p.d), 0 < θa ∧ K₀.a_f + θa < r₀ ∧ r₀ + θa < K₀.b_f ∧
    (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧
    O1BoxCertInput p D E c ARev pRev b₂ η (O1CertOKC7rS K₀) (o1certPlaceC7S p.ξ.1 c c₁) v

/-- **The fixed-record hypothesis implies the restated one** (every template carries the same
record `K`). -/
theorem o1cert_C7rS_of_C7r {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ η : ℝ}
    {K₀ : T18C7Consts} (H : O1BoxCertInputC7r p D E c c₁ ARev pRev b₂ η K₀) :
    O1CertInputC7rS p D E c c₁ ARev pRev b₂ η K₀ := by
  obtain ⟨K, θa, r₀, v, hK, hθ, hlo, hhi, hv, ρ', T, σR, m, u, θb, h0, h1, hfin, hT, hθb, hR⟩ := H
  refine ⟨θa, r₀, v, hθ, hlo, hhi, hv, ρ', fun σ k => (K, T σ k), σR, m, u, θb, h0, h1,
    fun σ => ?_, fun σ k => ⟨hK, hT σ k⟩, hθb, hR⟩
  have : range (fun k => (K, T σ k)) = (fun τD => (K, τD)) '' range (T σ) :=
    range_comp (fun τD => (K, τD)) (T σ)
  rw [this]
  exact (hfin σ).image _

/-- **The restated hypothesis still has content**: it gives the marginal restoration bound
`P(no placed template's working event) ≤ 2η` at all large shifts, every capped level and every
centre, with every placed record agreeing with `K₀` off `b'`, `rG` (O1-Box's `o1box_marginal`). -/
theorem o1cert_C7rS_marginal (p : Parameters) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (c₁ ARev pRev : ℝ) (hp0 : 0 < pRev) (hp1 : pRev ≤ 1) (b₂ : ℝ) {η : ℝ}
    (hη : 0 < η) (K₀ : T18C7Consts) (H : O1CertInputC7rS p D E c c₁ ARev pRev b₂ η K₀) :
    ∃ (v : ℤ → Space p.d) (T : ℤ → ℕ → T18C7Consts × (T18O1Template p.d × Set (Space p.d)))
      (σ₀ : ℤ), (∀ σ k, O1CertOKC7rS K₀ (T σ k)) ∧
      ∀ σ : ℤ, σ₀ ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
        i11Law p {h | ¬ ∃ k, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
          (o1boxPlaceC7 p.ξ.1 c c₁ (T σ k).1 (T σ k).2.1 (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)))} ≤
          ENNReal.ofReal (2 * η) := by
  obtain ⟨θa, r₀, v, -, -, -, -, HC⟩ := H
  obtain ⟨T, σ₀, hT, hB⟩ := o1box_marginal p hQ hD hDpre hE hEpre c ARev pRev hp0 hp1 b₂ hη
    (fun t ht z r hr => ⟨(o1box_C7r_ctr p.ξ.1 c c₁ t.1 ht.2 z hr).1.adm,
      (o1box_C7r_ctr p.ξ.1 c c₁ t.1 ht.2 z hr).1.armAdm⟩)
    (o1box_inputG_of_cert p D E c ARev pRev b₂ η _ _ v HC)
  exact ⟨v, T, σ₀, hT, hB⟩

/-- **The restated hypothesis is consistent**: it holds at every `η ≥ 1` (one zero template
carrying `K₀`, no box). -/
theorem o1cert_C7rS_of_one_le (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ : ℝ)
    {η : ℝ} (hη : 1 ≤ η) (K₀ : T18C7Consts) : O1CertInputC7rS p D E c c₁ ARev pRev b₂ η K₀ := by
  obtain ⟨e, he⟩ := S15.exists_cubicalRadius_eq_one p
  have haf := K₀.h_af
  have hband := K₀.h_band
  set θa : ℝ := 1 / 8 with hθa
  set r₀ : ℝ := K₀.a_f + 1 / 4 with hr₀
  have hag : O1BoxAgreeC7 K₀ K₀ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨θa, r₀, fun J => (r₀ * (64 : ℝ) ^ J) • e, by norm_num, by rw [hr₀, hθa]; linarith,
    by rw [hr₀, hθa]; linarith [hband.1, hband.2.2.1],
    fun J => ?_, o1box_certInput_of_one_le p D E c ARev pRev b₂ hη _ _ _
      (τ₀ := (K₀, (o1boxZeroC7 p.d K₀, ∅))) ⟨hag, (o1box_C7_inhabited p.d K₀).2⟩⟩
  rw [t18o1_cr_smul, he, mul_one, abs_of_pos (by positivity)]

end PositiveQMetric

#print axioms PositiveQMetric.o1cert_lamMinus_le_one
#print axioms PositiveQMetric.o1cert_b_lt_cutLow
#print axioms PositiveQMetric.o1cert_lamMinus_le_lamPlus
#print axioms PositiveQMetric.o1cert_markUpper_lt
#print axioms PositiveQMetric.o1cert_cut_lowRatio
#print axioms PositiveQMetric.o1cert_certAt_cut_macroscopic
#print axioms PositiveQMetric.o1cert_cubicalRadius_zero
#print axioms PositiveQMetric.o1cert_C7_profile_center
#print axioms PositiveQMetric.o1cert_C7_cut_macroscopic
#print axioms PositiveQMetric.o1cert_C7r_cut_macroscopic
#print axioms PositiveQMetric.o1cert_noLeaf_cross
#print axioms PositiveQMetric.o1cert_noLeaf_insertion
#print axioms PositiveQMetric.o1cert_m_eq_zero_of_nr
#print axioms PositiveQMetric.o1cert_C7_noCut
#print axioms PositiveQMetric.o1cert_cross_wall
#print axioms PositiveQMetric.o1cert_conv_thinWall
#print axioms PositiveQMetric.o1cert_C7rS_of_C7r
#print axioms PositiveQMetric.o1cert_C7rS_marginal
#print axioms PositiveQMetric.o1cert_C7rS_of_one_le
