import PositiveQMetric.S19.Inputs
import PositiveQMetric.Interfaces.I12Inputs
import PositiveQMetric.Interfaces.I12ExactCovariance
import PositiveQMetric.S18.ScalarWeyl
import HigherDimLQGMetric.Thm13.Decomp
import HigherDimLQGMetric.Sphere.Scaling
import HigherDimLQGMetric.Sec4.Lemma41Uniform
import HigherDimLFPP.Paths.DistOn
import MinkowskiContent.Field.Coupling

/-!
# SV-19.4: the rescaled assignment and its deterministic character

Proposition 13.33 (first half), paper p. 86, text lines 4535–4547:
"The transformed assignment `E^[r]_g(x,y)=E_{g(·/r)}(rx,ry)` is in the canonical
weak class by the LFPP coordinate change, uniform normalizer ratios and
Proposition 13.11. Proposition 13.31 gives `E^[r]=k(r)E` for a deterministic
positive `k(r)`. Composition gives `k(rs)=k(r)k(s)`. With `T_rh=h(r·)−h_r(0)`,
`E_h(rx,ry)=k(r)e^{ξh_r(0)}E_{T_rh}(x,y)`. The normalized field `T_rh` has the
original law. Therefore the median of `e^{−ξh_r(0)}` times a fixed-shape radius-r
crossing is exactly `k(r)` times its radius-one median. Uniform crossing
quantiles make `k(r)` comparable to `c_r`, with constants independent of `r`."

Blueprint `SV-19.4`. Proved here, in the assembly vocabulary:

* `s19_scalar_extend`: a base-field scalar identity between two `PreStrong`
  rules extends to the whole source input class (normalized LGF decomposition
  plus the simultaneous Weyl rule; no uncountable intersection);
* `s19_ae_pos_finite_pair`: a.s. some pair has positive finite distance
  (separation plus continuum finiteness), used to cancel scalars;
* the deterministic proportionality `E^[r]=k(r)E` from 13.31 (I11), with the
  equality on the whole source input class;
* multiplicativity `k(rs)=k(r)k(s)` and `k(1)=1` by literal composition of the
  transformations and cancellation at a positive finite pair;
* `s19_pinned_dilation_identity`: the displayed identity for the pinned field;
* `s19_lowerQuantile_normalizedCrossing`: the quantile of the normalized
  radius-r crossing is exactly `k(r)` times the radius-one quantile, using the
  exact law of `T_rh` (Lemma 2.1, `IsNormalizedLGF.map_affineComp_sub_sphereAvg`);
* `s19_rescaling_character`: `m c_r/c_1 ≤ k(r) ≤ M c_r/c_1`, with `c_1` retained,
  i.e. the conclusion `I12RescalingCharacterInput` consumed by IF-12.

Inputs (from other parts; `S19/Inputs.lean`): `S19RescaledWeakClassInput`
(13.11 with the LFPP coordinate change and bounded normalizer ratios) and
`S19UniformCrossingQuantileInput` (U4, uniform crossing quantiles). Proposition
13.31 enters as the architecture's `CanonicalRigidityStatement` argument.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal Pointwise

namespace PositiveQMetric

open Assembly

theorem s19_two_le_dim (p : Parameters) : 2 ≤ p.d := by
  have := p.dimension; omega

theorem s19_normLGFLaw_prob (p : Parameters) :
    IsProbabilityMeasure (HigherDimLQGMetric.normLGFLaw p.d) :=
  (HigherDimLQGMetric.normLGFLaw_spec_holds p.d (s19_two_le_dim p)).1

theorem s19_isNormalizedLGF_id (p : Parameters) :
    HigherDimLQGMetric.IsNormalizedLGF (id : Distribution p.d → Distribution p.d)
      (HigherDimLQGMetric.normLGFLaw p.d) :=
  (HigherDimLQGMetric.normLGFLaw_spec_holds p.d (s19_two_le_dim p)).2.1

theorem s19_isLGFPlusCont_id (p : Parameters) :
    HigherDimLQGMetric.IsLGFPlusCont (id : Distribution p.d → Distribution p.d)
      (HigherDimLQGMetric.normLGFLaw p.d) :=
  (s19_isNormalizedLGF_id p).1.isLGFPlusCont

/-- A base-field scalar identity between two `PreStrong` rules holds on the
whole source input class: decompose the input as a normalized LGF plus a
random continuous function and use both simultaneous Weyl rules on one event. -/
theorem s19_scalar_extend (p : Parameters) (D E : Rule p)
    (hD : PreStrong p D) (hE : PreStrong p E) {c : ℝ} (hc : 0 < c)
    (hbase : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      ∀ x y, E h (x, y) = ENNReal.ofReal c * D h (x, y))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution p.d) (hg : HigherDimLQGMetric.IsLGFPlusCont g P) :
    ∀ᵐ ω ∂P, ∀ x y, E (g ω) (x, y) = ENNReal.ofReal c * D (g ω) (x, y) := by
  obtain ⟨h₀, f, hh₀, _hf, hdec⟩ :=
    HigherDimLQGMetric.l8_lgfPlusCont_decomp (s19_two_le_dim p) P g hg
  have hmap : P.map h₀ = HigherDimLQGMetric.normLGFLaw p.d :=
    HigherDimLQGMetric.l9b_map_eq_normLGFLaw (s19_two_le_dim p) hh₀
  have hbase' : ∀ᵐ ω ∂P, ∀ x y,
      (E (h₀ ω)).toExtMetric (x, y) = ENNReal.ofReal c * (D (h₀ ω)).toExtMetric (x, y) :=
    ae_of_ae_map hh₀.1.measurable.aemeasurable (by rw [hmap]; exact hbase)
  have hh₀' : HigherDimLQGMetric.IsLGFPlusCont h₀ P := hh₀.1.isLGFPlusCont
  have hall := scalar_identity_under_simultaneous_weyl P h₀
    (fun h => (D h).toExtMetric) (fun h => (E h).toExtMetric)
    HigherDimLQGMetric.addFun p.ξ.1 hc hbase' (hD.weyl P h₀ hh₀') (hE.weyl P h₀ hh₀')
  filter_upwards [hall] with ω hω x y
  rw [hdec ω]
  exact hω (f ω) x y

/-- Separation and continuum finiteness give, almost surely, a pair at
positive finite distance. -/
theorem s19_ae_pos_finite_pair (p : Parameters) (D : Rule p) (hD : PreStrong p D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution p.d) (hg : HigherDimLQGMetric.IsLGFPlusCont g P) :
    ∀ᵐ ω ∂P, ∃ x y : Space p.d, 0 < D (g ω) (x, y) ∧ D (g ω) (x, y) < ∞ := by
  have hd0 : 0 < p.d := by have := p.dimension; omega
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
  filter_upwards [hD.set_finite P g hg ⊤ isConnected_univ K₁ K₂ hK₁c hK₂c hK₁n hK₂n
    hK₁t hK₂t (subset_univ _) (subset_univ _) hdisj] with ω hω
  unfold internalSetDist at hω
  obtain ⟨x, hω⟩ := iInf_lt_iff.mp hω
  obtain ⟨hx, hω⟩ := iInf_lt_iff.mp hω
  obtain ⟨y, hω⟩ := iInf_lt_iff.mp hω
  obtain ⟨hy, hω⟩ := iInf_lt_iff.mp hω
  refine ⟨x, y, ?_, lt_of_le_of_lt ?_ hω⟩
  · have hne : x ≠ y := fun hxy => hdisj.ne_of_mem hx hy hxy
    exact pos_iff_ne_zero.mpr fun h0 =>
      hne (((D (g ω)).toExtMetric.eq_zero_iff x y).mp h0)
  · exact LQGMetric.MetricGeometry.edist_le_internalEDist
      ((D (g ω)).toExtMetric.pt '' ((⊤ : TopologicalSpace.Opens (Space p.d)) : Set (Space p.d)))
      ((D (g ω)).toExtMetric.pt x) ((D (g ω)).toExtMetric.pt y)

/-- Cancellation of deterministic scalars at an almost sure positive finite pair. -/
theorem s19_scalar_cancel (p : Parameters) (D : Rule p) (hD : PreStrong p D)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      ∀ x y, ENNReal.ofReal a * D h (x, y) = ENNReal.ofReal b * D h (x, y)) :
    a = b := by
  have := s19_normLGFLaw_prob p
  have hpair := s19_ae_pos_finite_pair p D hD (HigherDimLQGMetric.normLGFLaw p.d) id
    (s19_isLGFPlusCont_id p)
  obtain ⟨g, hg1, hg2⟩ := (h.and hpair).exists
  obtain ⟨x, y, hpos, hfin⟩ := hg2
  have hc := hg1 x y
  have h0 : D g (x, y) ≠ 0 := hpos.ne'
  have htop : D g (x, y) ≠ ∞ := hfin.ne
  have := (ENNReal.mul_left_inj h0 htop).mp hc
  exact (ENNReal.ofReal_eq_ofReal_iff ha.le hb.le).mp this

/-- The literal transformed-rule identity with a deterministic scalar `k`,
on the whole source input class. -/
def S19TransformIdentity (p : Parameters) (D : Rule p) (r k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution p.d), HigherDimLQGMetric.IsLGFPlusCont g P →
      ∀ᵐ ω ∂P, ∀ x y : Space p.d,
        D (HigherDimLQGMetric.affineComp r⁻¹ 0 (g ω)) (r • x, r • y) =
          ENNReal.ofReal k * D (g ω) (x, y)

/-- SV-19.4, first step: 13.11 and 13.31 give a deterministic positive `k(r)`
with `E^[r]=k(r)E` on the whole source input class. -/
theorem s19_exists_transform_scalar (p : Parameters)
    (hClass : S19RescaledWeakClassInput p) (est : UniformEstimates p)
    (rig : CanonicalRigidityStatement p) (D : Rule p) (hD : Canonical p D)
    (hPre : PreStrong p D) (r : Scale) :
    ∃ k : ℝ, 0 < k ∧ S19TransformIdentity p D r.1 k := by
  obtain ⟨b, E, hb, hEc, hEp, hEq⟩ := hClass est D hD hPre r
  obtain ⟨c, hc, hcE⟩ := rig D E hD hPre hEc hEp
  refine ⟨b * c, mul_pos hb hc, ?_⟩
  intro Ω _ P _ g hg
  filter_upwards [hEq P g hg, s19_scalar_extend p D E hPre hEp hc hcE P g hg]
    with ω h1 h2 x y
  rw [h1, h2, ← mul_assoc, ENNReal.ofReal_mul hb.le]

/-- Multiplicativity of the transformation scalars, by composition of the
literal transformations and cancellation at a positive finite pair. -/
theorem s19_transform_scalar_mul (p : Parameters) (D : Rule p) (hPre : PreStrong p D)
    {r s kr ks krs : ℝ} (hr : 0 < r) (hs : 0 < s) (hkr : 0 < kr) (hks : 0 < ks)
    (hkrs : 0 < krs)
    (Hr : S19TransformIdentity p D r kr) (Hs : S19TransformIdentity p D s ks)
    (Hrs : S19TransformIdentity p D (r * s) krs) :
    krs = kr * ks := by
  have := s19_normLGFLaw_prob p
  have hid := s19_isLGFPlusCont_id p
  have hs' : HigherDimLQGMetric.IsLGFPlusCont
      (fun h : Distribution p.d => HigherDimLQGMetric.affineComp s⁻¹ 0 h)
      (HigherDimLQGMetric.normLGFLaw p.d) :=
    MinkowskiContent.Field.isLGFPlusCont_affineComp hid (inv_pos.mpr hs) 0
  apply s19_scalar_cancel p D hPre hkrs (mul_pos hkr hks)
  filter_upwards [Hr _ _ hs', Hs _ id hid, Hrs _ id hid] with h h1 h2 h3 x y
  have hcomp : HigherDimLQGMetric.affineComp r⁻¹ 0
      (HigherDimLQGMetric.affineComp s⁻¹ 0 h) =
        HigherDimLQGMetric.affineComp (r * s)⁻¹ 0 h := by
    rw [HigherDimLQGMetric.affineComp_affineComp, smul_zero, zero_add, mul_inv, mul_comm]
  have e1 := h1 (s • x) (s • y)
  rw [hcomp, smul_smul, smul_smul] at e1
  have e3 := h3 x y
  simp only [id] at e3 h2
  rw [← e3, e1, h2 x y, ← mul_assoc, ENNReal.ofReal_mul hkr.le]

/-- `k(1)=1` for a positive multiplicative character. -/
theorem s19_character_one {k : ℝ} (hk : 0 < k) (h : k = k * k) : k = 1 := by
  have : k * (k - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h0 | h1
  · exact absurd h0 hk.ne'
  · linarith

/-- The normalized dilated field `T_r h = h(r·) − h_r(0)`. -/
def s19NormalizedDilation (p : Parameters) (r : ℝ) (h : Distribution p.d) :
    Distribution p.d :=
  HigherDimLQGMetric.addConst (HigherDimLQGMetric.affineComp r 0 h)
    (-HigherDimLQGMetric.sphereAvg h r 0)

theorem s19_measurable_normalizedDilation (p : Parameters) (r : ℝ) :
    Measurable (s19NormalizedDilation p r) :=
  HigherDimLQGMetric.Measurable.addConst
    (HigherDimLQGMetric.Measurable.affineComp measurable_id r 0)
    ((HigherDimLQGMetric.measurable_sphereAvg_left r 0).neg)

/-- Lemma 2.1: `T_r h` has the original pinned law. -/
theorem s19_map_normalizedDilation (p : Parameters) {r : ℝ} (hr : 0 < r) :
    (HigherDimLQGMetric.normLGFLaw p.d).map (s19NormalizedDilation p r) =
      HigherDimLQGMetric.normLGFLaw p.d := by
  have := (s19_isNormalizedLGF_id p).map_affineComp_sub_sphereAvg (s19_two_le_dim p) hr 0
  rw [Measure.map_id] at this
  exact this

/-- SV-19.4, the displayed pinned identity
`E_h(rx,ry)=k(r)e^{ξh_r(0)}E_{T_rh}(x,y)`, a.s. on all pairs. -/
theorem s19_pinned_dilation_identity (p : Parameters) (D : Rule p) (hPre : PreStrong p D)
    {r k : ℝ} (hr : 0 < r) (H : S19TransformIdentity p D r k) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y : Space p.d,
      D h (r • x, r • y) = ENNReal.ofReal k *
        (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r 0)) *
          D (s19NormalizedDilation p r h) (x, y)) := by
  have := s19_normLGFLaw_prob p
  have hid := s19_isLGFPlusCont_id p
  have hdil : HigherDimLQGMetric.IsLGFPlusCont
      (fun h : Distribution p.d => HigherDimLQGMetric.affineComp r 0 h)
      (HigherDimLQGMetric.normLGFLaw p.d) :=
    MinkowskiContent.Field.isLGFPlusCont_affineComp hid hr 0
  have hT : HigherDimLQGMetric.IsLGFPlusCont (s19NormalizedDilation p r)
      (HigherDimLQGMetric.normLGFLaw p.d) :=
    hdil.addConst (HigherDimLQGMetric.measurable_sphereAvg_left r 0).neg
  filter_upwards [H _ _ hdil, Interfaces.i12_constant_weyl p D hPre _ _ hT] with h h1 h2 x y
  have hinv : HigherDimLQGMetric.affineComp r⁻¹ 0 (HigherDimLQGMetric.affineComp r 0 h) = h := by
    rw [HigherDimLQGMetric.affineComp_affineComp, smul_zero, zero_add,
      mul_inv_cancel₀ hr.ne', HigherDimLQGMetric.affineComp_one_zero]
  have e1 := h1 x y
  rw [hinv] at e1
  have hback : HigherDimLQGMetric.addConst (s19NormalizedDilation p r h)
      (HigherDimLQGMetric.sphereAvg h r 0) = HigherDimLQGMetric.affineComp r 0 h := by
    rw [s19NormalizedDilation, HigherDimLQGMetric.addConst_addConst, neg_add_cancel,
      HigherDimLQGMetric.addConst_zero]
  have e2 := h2 (HigherDimLQGMetric.sphereAvg h r 0) x y
  rw [hback] at e2
  rw [e1, e2]

/-- Crossings of a dilated distance function are crossings of dilated sets. -/
theorem s19Crossing_smul {d : ℕ} (D : Space d × Space d → ℝ≥0∞) (K₁ K₂ : Set (Space d))
    (r : ℝ) :
    s19Crossing D K₁ K₂ r =
      ⨅ x ∈ K₁, ⨅ y ∈ K₂, D (r • x, r • y) := by
  unfold s19Crossing
  rw [← Set.image_smul, iInf_image]
  refine iInf_congr fun x => iInf_congr fun _ => ?_
  rw [← Set.image_smul, iInf_image]

theorem s19Crossing_one {d : ℕ} (D : Space d × Space d → ℝ≥0∞) (K₁ K₂ : Set (Space d)) :
    s19Crossing D K₁ K₂ 1 = ⨅ x ∈ K₁, ⨅ y ∈ K₂, D (x, y) := by
  rw [s19Crossing_smul]
  simp only [one_smul]

/-- The normalized radius-r crossing is `k(r)` times the radius-one crossing of
the normalized dilated field, almost surely. -/
theorem s19_normalizedCrossing_ae_eq (p : Parameters) (D : Rule p) (hPre : PreStrong p D)
    {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (H : S19TransformIdentity p D r k)
    (K₁ K₂ : Set (Space p.d)) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      s19NormalizedCrossing p D K₁ K₂ r h =
        ENNReal.ofReal k * s19Crossing (D (s19NormalizedDilation p r h)) K₁ K₂ 1 := by
  filter_upwards [s19_pinned_dilation_identity p D hPre hr H] with h hh
  set b := HigherDimLQGMetric.sphereAvg h r 0
  have hk0 : ENNReal.ofReal k ≠ 0 := (ENNReal.ofReal_pos.mpr hk).ne'
  have he0 : ENNReal.ofReal (Real.exp (p.ξ.1 * b)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  unfold s19NormalizedCrossing
  rw [s19Crossing_smul, s19Crossing_one]
  simp_rw [hh]
  simp_rw [← ENNReal.mul_iInf_of_ne hk0 ENNReal.ofReal_ne_top,
    ← ENNReal.mul_iInf_of_ne he0 ENNReal.ofReal_ne_top]
  have hprod : ENNReal.ofReal (Real.exp (-(p.ξ.1 * b))) *
      ENNReal.ofReal (Real.exp (p.ξ.1 * b)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  calc ENNReal.ofReal (Real.exp (-(p.ξ.1 * b))) * (ENNReal.ofReal k *
        (ENNReal.ofReal (Real.exp (p.ξ.1 * b)) *
          ⨅ x ∈ K₁, ⨅ y ∈ K₂, D (s19NormalizedDilation p r h) (x, y)))
      = ENNReal.ofReal k * ((ENNReal.ofReal (Real.exp (-(p.ξ.1 * b))) *
          ENNReal.ofReal (Real.exp (p.ξ.1 * b))) *
          ⨅ x ∈ K₁, ⨅ y ∈ K₂, D (s19NormalizedDilation p r h) (x, y)) := by ring
    _ = _ := by rw [hprod, one_mul]

/-- Lower quantiles commute with positive finite deterministic multipliers. -/
theorem s19_lowerQuantile_const_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (X : α → ℝ≥0∞) (q : ℝ≥0∞) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ∞) :
    s19LowerQuantile μ (fun a => c * X a) q = c * s19LowerQuantile μ X q := by
  unfold s19LowerQuantile
  have hset : ∀ m : ℝ≥0∞, {a | c * X a ≤ m} = {a | X a ≤ m / c} := by
    intro m
    ext a
    simp only [mem_setOf_eq]
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hctop), mul_comm]
  simp_rw [hset]
  have himage : {m : ℝ≥0∞ | q ≤ μ {a | X a ≤ m / c}} =
      (fun m' => c * m') '' {m' : ℝ≥0∞ | q ≤ μ {a | X a ≤ m'}} := by
    ext m
    simp only [mem_setOf_eq, mem_image]
    constructor
    · intro hm
      exact ⟨m / c, hm, ENNReal.mul_div_cancel hc0 hctop⟩
    · rintro ⟨m', hm', rfl⟩
      rwa [mul_comm, ENNReal.mul_div_cancel_right hc0 hctop]
  rw [himage, sInf_image, sInf_eq_iInf, ENNReal.mul_iInf_of_ne hc0 hctop]
  refine iInf_congr fun m => ?_
  rw [ENNReal.mul_iInf_of_ne hc0 hctop]

/-- Quantile identity: the quantile of the normalized radius-r crossing is
exactly `k(r)` times the radius-one crossing quantile, because `T_rh` has the
original law. -/
theorem s19_lowerQuantile_normalizedCrossing (p : Parameters) (D : Rule p)
    (hPre : PreStrong p D) {r k : ℝ} (hr : 0 < r) (hk : 0 < k)
    (H : S19TransformIdentity p D r k) (K₁ K₂ : Set (Space p.d))
    (hY : Measurable (fun h : Distribution p.d => s19Crossing (D h) K₁ K₂ 1))
    (q : ℝ≥0∞) :
    s19LowerQuantile (HigherDimLQGMetric.normLGFLaw p.d)
        (s19NormalizedCrossing p D K₁ K₂ r) q =
      ENNReal.ofReal k * s19LowerQuantile (HigherDimLQGMetric.normLGFLaw p.d)
        (fun h => s19Crossing (D h) K₁ K₂ 1) q := by
  rw [← s19_lowerQuantile_const_mul _ _ _ (ENNReal.ofReal_pos.mpr hk).ne'
    ENNReal.ofReal_ne_top]
  unfold s19LowerQuantile
  congr 1
  ext m
  simp only [mem_setOf_eq]
  have hae := s19_normalizedCrossing_ae_eq p D hPre hr hk H K₁ K₂
  have hcongr : HigherDimLQGMetric.normLGFLaw p.d
      {h | s19NormalizedCrossing p D K₁ K₂ r h ≤ m} =
        HigherDimLQGMetric.normLGFLaw p.d
          (s19NormalizedDilation p r ⁻¹'
            {u | ENNReal.ofReal k * s19Crossing (D u) K₁ K₂ 1 ≤ m}) := by
    apply measure_congr
    filter_upwards [hae] with h hh
    simp only [eq_iff_iff, mem_setOf_eq, mem_preimage]
    rw [hh]
  have hmeas : MeasurableSet {u : Distribution p.d |
      ENNReal.ofReal k * s19Crossing (D u) K₁ K₂ 1 ≤ m} :=
    measurableSet_le (hY.const_mul _) measurable_const
  rw [hcongr, ← Measure.map_apply (s19_measurable_normalizedDilation p r) hmeas,
    s19_map_normalizedDilation p hr]

/-- **SV-19.4** (Proposition 13.33, first half), in the form consumed by IF-12:
from 13.11 (with the LFPP coordinate change and bounded normalizer ratios) and
uniform crossing quantiles, with 13.31 supplied by the architecture, there is a
deterministic positive multiplicative character `k` with `E^[r]=k(r)E` a.s. on
all pairs for every source input, and `m c_r/c_1 ≤ k(r) ≤ M c_r/c_1`. -/
theorem s19_rescaling_character (p : Parameters) (raw : Rule p → ℝ → ℝ)
    (hClass : S19RescaledWeakClassInput p)
    (hCross : S19UniformCrossingQuantileInput p raw) :
    Interfaces.I12RescalingCharacterInput p raw := by
  intro est rig D hD hPre
  have key := s19_exists_transform_scalar p hClass est rig D hD hPre
  choose kS hkSpos hkS using key
  classical
  let k : ℝ → ℝ := fun r => if h : 0 < r then kS ⟨r, h⟩ else 1
  have hk_eq : ∀ r (hr : 0 < r), k r = kS ⟨r, hr⟩ := by
    intro r hr; simp only [k, hr, dite_true]
  have hkpos : ∀ r, 0 < r → 0 < k r := by
    intro r hr; rw [hk_eq r hr]; exact hkSpos _
  have hkid : ∀ r (hr : 0 < r), S19TransformIdentity p D r (k r) := by
    intro r hr; rw [hk_eq r hr]; exact hkS ⟨r, hr⟩
  have hkmul : ∀ r s, 0 < r → 0 < s → k (r * s) = k r * k s := by
    intro r s hr hs
    exact s19_transform_scalar_mul p D hPre hr hs (hkpos r hr) (hkpos s hs)
      (hkpos _ (mul_pos hr hs)) (hkid r hr) (hkid s hs) (hkid _ (mul_pos hr hs))
  have hk1 : k 1 = 1 := by
    have := hkmul 1 1 one_pos one_pos
    rw [mul_one] at this
    exact s19_character_one (hkpos 1 one_pos) this
  refine ⟨k, hkpos, hkmul, ?_, ?_⟩
  · -- the comparison with `c_r / c_1`
    obtain ⟨hraw, htempl⟩ := hCross est D hD hPre
    obtain ⟨hY, hq⟩ := htempl 1 2 one_pos one_lt_two
    obtain ⟨m, M, hm, hmM, hbd⟩ := hq 2⁻¹ (by norm_num) ENNReal.one_half_lt_one
    have hM : 0 < M := lt_of_lt_of_le hm hmM
    set K₁ := frontier (Assembly.box (1 : ℝ) (0 : Space p.d))
    set K₂ := frontier (Assembly.box (2 : ℝ) (0 : Space p.d))
    set y := s19LowerQuantile (HigherDimLQGMetric.normLGFLaw p.d)
      (fun h => s19Crossing (D h) K₁ K₂ 1) 2⁻¹
    have hquant : ∀ r, 0 < r →
        s19LowerQuantile (HigherDimLQGMetric.normLGFLaw p.d)
          (s19NormalizedCrossing p D K₁ K₂ r) 2⁻¹ = ENNReal.ofReal (k r) * y :=
      fun r hr => s19_lowerQuantile_normalizedCrossing p D hPre hr (hkpos r hr)
        (hkid r hr) K₁ K₂ hY 2⁻¹
    have h1 := hbd 1 one_pos
    rw [hquant 1 one_pos, hk1, ENNReal.ofReal_one, one_mul] at h1
    have hraw1 := hraw 1 one_pos
    have hy0 : 0 < y := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hm hraw1)) h1.1
    have hytop : y < ∞ := lt_of_le_of_lt h1.2 ENNReal.ofReal_lt_top
    set Y := y.toReal
    have hYpos : 0 < Y := ENNReal.toReal_pos hy0.ne' hytop.ne
    have hyY : y = ENNReal.ofReal Y := (ENNReal.ofReal_toReal hytop.ne).symm
    have hlow1 : m * raw D 1 ≤ Y := by
      have := h1.1; rw [hyY] at this
      exact (ENNReal.ofReal_le_ofReal_iff hYpos.le).mp this
    have hup1 : Y ≤ M * raw D 1 := by
      have := h1.2; rw [hyY] at this
      exact (ENNReal.ofReal_le_ofReal_iff (mul_pos hM hraw1).le).mp this
    refine ⟨m / M, M / m, div_pos hm hM, div_pos hM hm, fun r hr => ?_⟩
    have hr' := hbd r hr
    rw [hquant r hr, hyY, ← ENNReal.ofReal_mul (hkpos r hr).le] at hr'
    have hkY : 0 < k r * Y := mul_pos (hkpos r hr) hYpos
    have hlow : m * raw D r ≤ k r * Y := by
      rcases (ENNReal.ofReal_le_ofReal_iff' (p := m * raw D r) (q := k r * Y)).mp hr'.1 with
        h | h
      · exact h
      · exact le_trans h hkY.le
    have hup : k r * Y ≤ M * raw D r := by
      rcases (ENNReal.ofReal_le_ofReal_iff' (p := k r * Y) (q := M * raw D r)).mp hr'.2 with
        h | h
      · exact h
      · exact absurd h (not_le.mpr hkY)
    have hrawr := hraw r hr
    constructor
    · -- `m/M · c_r/c_1 ≤ k r`
      rw [div_mul_div_comm, div_le_iff₀ (mul_pos hM hraw1)]
      calc m * raw D r ≤ k r * Y := hlow
        _ ≤ k r * (M * raw D 1) := mul_le_mul_of_nonneg_left hup1 (hkpos r hr).le
        _ = k r * (M * raw D 1) := rfl
    · rw [div_mul_div_comm, le_div_iff₀ (mul_pos hm hraw1)]
      calc k r * (m * raw D 1) ≤ k r * Y := mul_le_mul_of_nonneg_left hlow1 (hkpos r hr).le
        _ ≤ M * raw D r := hup
  · intro Ω _ P _ g hg r
    exact hkid r.1 r.2 P g hg

end PositiveQMetric

#print axioms PositiveQMetric.s19_scalar_extend
#print axioms PositiveQMetric.s19_ae_pos_finite_pair
#print axioms PositiveQMetric.s19_exists_transform_scalar
#print axioms PositiveQMetric.s19_transform_scalar_mul
#print axioms PositiveQMetric.s19_pinned_dilation_identity
#print axioms PositiveQMetric.s19_lowerQuantile_normalizedCrossing
#print axioms PositiveQMetric.s19_rescaling_character
