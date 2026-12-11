import PositiveQMetric.Interfaces.I11Close
import PositiveQMetric.Interfaces.TranslationLaw
import PositiveQMetric.Interfaces.I12CloseTransport
import PositiveQMetric.S11.BoundaryDistances
import PositiveQMetric.S11.LFPPModel

/-!
# I11, round 3: the translation law and the radius-uniform crossing quantile

`i11_holds_close` (`I11Close.lean`) takes XFER-1's bundle and `I11CloseInputs`. This
file removes two more inputs per canonical pair.

* **Joint translation law** (`I11BufferedTranslationInput`, both orders). TRANS-1's
  `tl_i11BufferedTranslationInput_both` (`Interfaces/TranslationLaw.lean`) proves it
  with no hypotheses, for every profile.
* **SV-13.3's middle-shell crossing quantile, uniform over every radius**
  (`I11MiddleCrossingQuantileInput`). This holds when the common raw profile `c` is a
  *rescaling profile* of `E` (`I11RescalingProfile`), i.e. the normalizing scalar of
  Proposition 13.11's rescaled canonical rule:
  `E_h(Rx, Ry) = c_R e^{ξ h_R(0)} E^{(R)}_{T_R h}(x, y)`, with `E^{(R)}` canonical and
  `T_R h = h(R·) − h_R(0)`.

  The proof has two parts:
  1. *Reduction to radius one.* The radius-`R` event of `E` is the radius-one event of
     `E^{(R)}` at `T_R h`, and `T_R h` has the pinned law (Lemma 2.1,
     `s19_map_normalizedDilation`). No measurability of the event is needed
     (`Measure.le_map_apply`).
  2. *A radius-one lower tail uniform over all canonical rules.* This uses Theorem
     11.1(2) (`S11InverseCrossingLFPP`, field `I2c` of XFER-1's bundle) on the cube pair
     of radii `5/4`, `7/4`. A near-crossing pair of the limit has recovery pairs
     (clause (1.2) of `IsCoupledLimit`). Every prelimit path between them crosses the
     two cube boundaries (`contMetric_boundary_le`). The liminf of the prelimit events
     is then bounded by Markov.

  A rescaling profile exists for every canonical `PreStrong` rule once `UniformEstimates
  p` holds: `i11_exists_rescalingProfile`, from IF-12's `S19RescaledWeakClassInput_holds`
  (Proposition 13.11 for rescalings). Assembly obtains `UniformEstimates p` from I06
  before I11 (`S01/OpenInputs3.lean`).

`i11_holds_close2` restates the interface with the remaining inputs `I11Close2Inputs`.
The bundle has one extra clause: the common profile `c` is a rescaling profile of `E`.
That clause is satisfiable by `i11_exists_rescalingProfile`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

attribute [local instance] epigraphBorel

variable {p : Parameters}

/-! ## Rescaling profiles (Proposition 13.11 for rescalings, in pinned form) -/

/-- `c` is a **rescaling profile** of the rule `E`. For every radius `R > 0`,
`c_R > 0` and there is a canonical `PreStrong` rule `E'` with
`E_h(Rx, Ry) = c_R e^{ξ h_R(0)} E'_{T_R h}(x, y)` on all pairs, for `normLGFLaw`-a.e. `h`.
Here `T_R h = h(R·) − h_R(0)` (`s19NormalizedDilation`). -/
def I11RescalingProfile (p : Parameters) (E : Rule p) (c : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → 0 < c R ∧ ∃ E' : Rule p, Canonical p E' ∧ PreStrong p E' ∧
    ∀ᵐ h ∂i11Law p, ∀ x y : Space p.d,
      E h (R • x, R • y) = ENNReal.ofReal (c R) *
        (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R 0)) *
          E' (s19NormalizedDilation p R h) (x, y))

/-- **The pinned rescaling identity for a canonical rule.** IF-12's rescaling class
gives `E_{g(·/R)}(Rx,Ry) = b E'_g(x,y)` on the whole input class. Apply it at
`g = h(R·)` and use the constant Weyl rule for `E'` at `T_R h`. This is the two-rule
version of `s19_pinned_dilation_identity`, so no rigidity is used. -/
theorem i11_rescaled_pinned_identity (p : Parameters) (est : UniformEstimates p) {E : Rule p}
    (hE : Canonical p E) (hEpre : PreStrong p E) {R : ℝ} (hR : 0 < R) :
    ∃ b : ℝ, 0 < b ∧ ∃ E' : Rule p, Canonical p E' ∧ PreStrong p E' ∧
      ∀ᵐ h ∂i11Law p, ∀ x y : Space p.d,
        E h (R • x, R • y) = ENNReal.ofReal b *
          (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R 0)) *
            E' (s19NormalizedDilation p R h) (x, y)) := by
  obtain ⟨b, E', hb, hE'c, hE'p, hEq⟩ :=
    S19RescaledWeakClassInput_holds p est E hE hEpre ⟨R, hR⟩
  refine ⟨b, hb, E', hE'c, hE'p, ?_⟩
  have := s19_normLGFLaw_prob p
  have hid := s19_isLGFPlusCont_id p
  have hdil : HigherDimLQGMetric.IsLGFPlusCont
      (fun h : Distribution p.d => HigherDimLQGMetric.affineComp R 0 h)
      (HigherDimLQGMetric.normLGFLaw p.d) :=
    MinkowskiContent.Field.isLGFPlusCont_affineComp hid hR 0
  have hT : HigherDimLQGMetric.IsLGFPlusCont (s19NormalizedDilation p R)
      (HigherDimLQGMetric.normLGFLaw p.d) :=
    hdil.addConst (HigherDimLQGMetric.measurable_sphereAvg_left R 0).neg
  filter_upwards [hEq _ _ hdil, i12_constant_weyl p E' hE'p _ _ hT] with h h1 h2 x y
  have hinv : HigherDimLQGMetric.affineComp R⁻¹ 0 (HigherDimLQGMetric.affineComp R 0 h) = h := by
    rw [HigherDimLQGMetric.affineComp_affineComp, smul_zero, zero_add,
      mul_inv_cancel₀ hR.ne', HigherDimLQGMetric.affineComp_one_zero]
  have e1 : E (HigherDimLQGMetric.affineComp R⁻¹ 0 (HigherDimLQGMetric.affineComp R 0 h))
      (R • x, R • y) = ENNReal.ofReal b * E' (HigherDimLQGMetric.affineComp R 0 h) (x, y) :=
    h1 x y
  rw [hinv] at e1
  have hback : HigherDimLQGMetric.addConst (s19NormalizedDilation p R h)
      (HigherDimLQGMetric.sphereAvg h R 0) = HigherDimLQGMetric.affineComp R 0 h := by
    rw [s19NormalizedDilation, HigherDimLQGMetric.addConst_addConst, neg_add_cancel,
      HigherDimLQGMetric.addConst_zero]
  have e2 := h2 (HigherDimLQGMetric.sphereAvg h R 0) x y
  rw [hback] at e2
  rw [e1, e2]

/-- **Existence of a rescaling profile** for every canonical `PreStrong` rule, given
Theorem 11.1's normalizer ratios (`UniformEstimates`, I06). It is nonnegative
everywhere (value `1` at `R ≤ 0`). -/
theorem i11_exists_rescalingProfile (p : Parameters) (est : UniformEstimates p) {E : Rule p}
    (hE : Canonical p E) (hEpre : PreStrong p E) :
    ∃ c : ℝ → ℝ, (∀ r, 0 ≤ c r) ∧ I11RescalingProfile p E c := by
  classical
  choose b hb E' hE'c hE'p hid using
    fun R : {R : ℝ // 0 < R} => i11_rescaled_pinned_identity p est hE hEpre R.2
  refine ⟨fun R => if hR : 0 < R then b ⟨R, hR⟩ else 1, fun R => ?_, fun R hR => ?_⟩
  · by_cases hR : 0 < R
    · simp only [hR, ↓reduceDIte]; exact (hb _).le
    · simp only [hR, ↓reduceDIte]; exact zero_le_one
  · simp only [hR, ↓reduceDIte]
    exact ⟨hb _, E' ⟨R, hR⟩, hE'c _, hE'p _, hid ⟨R, hR⟩⟩

/-! ## A radius-one crossing lower tail, uniform over every canonical rule -/

/-- The inner cube `(-5/4, 5/4)^d` of the radius-one template. -/
def i11InnerCube (d : ℕ) : RationalCube d := (0, ⟨5 / 4, by norm_num⟩)

/-- The outer cube `(-7/4, 7/4)^d` of the radius-one template. -/
def i11OuterCube (d : ℕ) : RationalCube d := (0, ⟨7 / 4, by norm_num⟩)

theorem i11_ratPt_zero {d : ℕ} : HigherDimLFPP.ratPt (0 : Fin d → ℚ) = 0 := by
  ext i
  simp [HigherDimLFPP.ratPt]

theorem i11_cubicalRadius_smul {d : ℕ} (c : ℝ) (x : Space d) :
    cubicalRadius (c • x) = |c| * cubicalRadius x := by
  unfold cubicalRadius
  have : (fun i : Fin d => (c • x) i) = c • (fun i : Fin d => x i) := by
    funext i; simp
  rw [this, norm_smul, Real.norm_eq_abs]

theorem i11_cubicalRadius_continuous {d : ℕ} : Continuous (cubicalRadius : Space d → ℝ) := by
  unfold cubicalRadius
  fun_prop

theorem i11_mem_inner {d : ℕ} {x : Space d} (hx : cubicalRadius x < 5 / 4) :
    x ∈ (i11InnerCube d).openSet := by
  intro i
  have h := (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 5 / 4)).mp hx i
  simp only [i11InnerCube, i11_ratPt_zero, WithLp.ofLp_zero, Pi.zero_apply, sub_zero,
    Real.norm_eq_abs] at h ⊢
  push_cast
  exact h

theorem i11_not_mem_outer_closure {d : ℕ} {y : Space d} (hy : 7 / 4 < cubicalRadius y) :
    y ∉ closure (i11OuterCube d).openSet := by
  intro hmem
  have hc := (i11OuterCube d).closure_subset_closedSet hmem
  have hle : cubicalRadius y ≤ 7 / 4 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
    have := hc i
    simp only [i11OuterCube, i11_ratPt_zero, WithLp.ofLp_zero, Pi.zero_apply, sub_zero] at this
    rw [Real.norm_eq_abs]
    have h74 : (((7 / 4 : ℚ)) : ℝ) = 7 / 4 := by norm_num
    rw [h74] at this
    exact this
  linarith

theorem i11_inner_outer {d : ℕ} :
    closure (i11InnerCube d).openSet ⊆ (i11OuterCube d).openSet := by
  intro z hz i
  have := (i11InnerCube d).closure_subset_closedSet hz i
  simp only [i11InnerCube, i11OuterCube, i11_ratPt_zero, WithLp.ofLp_zero, Pi.zero_apply,
    sub_zero] at this ⊢
  have h54 : (((5 / 4 : ℚ)) : ℝ) = 5 / 4 := by norm_num
  rw [h54] at this
  have h1 : |z i| ≤ (5 / 4 : ℝ) := this
  push_cast
  linarith

/-- **Every prelimit path between the two template shells crosses both cube boundaries.**
For `ρ(x) < 5/4` and `ρ(y) > 7/4`, the normalized LFPP distance is at least the
boundary-to-boundary value of the cube pair (`5/4`, `7/4`). -/
theorem i11_boundaryVal_le (ε : Scale) (h : Distribution p.d) {x y : Space p.d}
    (hx : cubicalRadius x < 5 / 4) (hy : 7 / 4 < cubicalRadius y) :
    S11.boundaryVal p ε (i11InnerCube p.d) (i11OuterCube p.d) h ≤
      normalizedLFPP p ε h (x, y) := by
  set V := (i11InnerCube p.d).openSet
  set W := (i11OuterCube p.d).openSet
  have hW' : IsOpen (closure W)ᶜ := isClosed_closure.isOpen_compl
  have hdisj : Disjoint V (closure W)ᶜ :=
    Set.disjoint_compl_right_iff_subset.mpr
      (subset_closure.trans (i11_inner_outer.trans subset_closure))
  have key := contMetric_boundary_le (S11.prelimitMetric p ε h)
    (S11.prelimitMetric_isLength p ε h) (RationalCube.isOpen _) hW' hdisj
    (i11_mem_inner hx) (i11_not_mem_outer_closure hy)
  have hfr : frontier (closure W)ᶜ ⊆ frontier W := by
    rw [frontier_compl]; exact frontier_closure_subset
  calc S11.boundaryVal p ε (i11InnerCube p.d) (i11OuterCube p.d) h
      = ⨅ u ∈ frontier V, ⨅ v ∈ frontier W,
          ENNReal.ofReal ((S11.prelimitMetric p ε h).1 (u, v)) := rfl
    _ ≤ ⨅ u ∈ frontier V, ⨅ v ∈ frontier (closure W)ᶜ,
          ENNReal.ofReal ((S11.prelimitMetric p ε h).1 (u, v)) :=
        iInf₂_mono fun u _ => le_iInf₂ fun v hv => iInf₂_le v (hfr hv)
    _ ≤ ENNReal.ofReal ((S11.prelimitMetric p ε h).1 (x, y)) := key
    _ = normalizedLFPP p ε h (x, y) := S11.ofReal_prelimitMetric p ε h (x, y)

/-- The compact radius-one template `{ρ(x) = 1, ρ(y) = 2}`. -/
def i11Template (d : ℕ) : Set (Space d × Space d) :=
  {z | cubicalRadius z.1 = 1 ∧ cubicalRadius z.2 = 2}

theorem i11_isCompact_template (d : ℕ) : IsCompact (i11Template d) := by
  have hcl : IsClosed (i11Template d) :=
    (isClosed_eq (i11_cubicalRadius_continuous.comp continuous_fst) continuous_const).inter
      (isClosed_eq (i11_cubicalRadius_continuous.comp continuous_snd) continuous_const)
  refine (isCompact_closedBall (0 : Space d) (Real.sqrt d * 1) |>.prod
    (isCompact_closedBall (0 : Space d) (Real.sqrt d * 2))).of_isClosed_subset hcl ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, ← hx]; exact norm_le_sqrt_mul_cubicalRadius x
  · rw [Metric.mem_closedBall, dist_zero_right, ← hy]; exact norm_le_sqrt_mul_cubicalRadius y

/-- **SV-13.3 at radius one, uniformly over every canonical rule.** For every failure
level `q` there is `a > 0` such that each canonical rule has middle-shell crossing
`≥ a` at radius one outside probability `q/8`. Source: Theorem 11.1(2) in S11's form
(`XferS11Inputs.I2c`, owner §10), with one Markov constant for the fixed cube pair. -/
theorem i11_canonical_middleCrossing_uniform (H : XferS11Inputs p) :
    ∀ q : ℝ, 0 < q → ∃ a : ℝ, 0 < a ∧ ∀ E' : Rule p, Canonical p E' →
      i11Law p {h | ¬ MiddleShellLowerCrossing (i11Metric E' h) 0 1 a} ≤
        ENNReal.ofReal (q / 8) := by
  intro q hq
  obtain ⟨K, hK, hev⟩ := H.I2c (i11InnerCube p.d) (i11OuterCube p.d) i11_inner_outer 1 one_pos
  set a : ℝ := q / (16 * (K.toReal + 1)) with ha_def
  have hK0 : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  have ha : 0 < a := by positivity
  refine ⟨a, ha, fun E' hE' => ?_⟩
  obtain ⟨hB, ε, C, hC, hEC⟩ := hE'
  obtain ⟨hε, hP, hfields, hfield, hlaw, _hmetric, hconv⟩ := hC
  -- the measurable superset defined by an open miss test of A.4
  set T : Set (Distribution p.d) := (fun h => epi (E' h)) ⁻¹'
    (Appendix.EpigraphFun.miss (i11Template p.d) (ENNReal.ofReal a))ᶜ with hT_def
  have hTm : MeasurableSet T :=
    hB ((Appendix.EpigraphFun.isOpen_miss (i11_isCompact_template p.d) _).measurableSet.compl)
  have hsub : {h | ¬ MiddleShellLowerCrossing (i11Metric E' h) 0 1 a} ⊆ T := by
    intro h hh hmiss
    apply hh
    intro x y hx hy
    simp only [sub_zero, mul_one] at hx hy
    exact (hmiss (x, y) ⟨hx, hy⟩).le
  -- the prelimit events
  set A : ℕ → Set C.Ω := fun n => {ω | S11.boundaryVal p (ε n) (i11InnerCube p.d)
    (i11OuterCube p.d) (C.fields n ω) < ENNReal.ofReal (2 * a)} with hA_def
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_lt (((S11.measurable_boundaryVal p (ε n) _ _).comp (hfields n).1))
      measurable_const
  have hev' := hε.eventually hev
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev'
  have hbound : ∀ n, n₀ ≤ n → C.P (A n) ≤ ENNReal.ofReal (q / 8) := by
    intro n hn
    have hmom := hn₀ n hn
    have ht : ENNReal.ofReal (2 * a) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hsubA : A n ⊆ C.fields n ⁻¹' {h | (ENNReal.ofReal (2 * a))⁻¹ ≤
        S11.boundaryVal p (ε n) (i11InnerCube p.d) (i11OuterCube p.d) h ^ (-(1 : ℝ))} := by
      intro ω hω
      simp only [mem_preimage, mem_ofPred_eq, ENNReal.rpow_neg_one]
      exact (ENNReal.inv_lt_inv.mpr hω).le
    calc C.P (A n) ≤ C.P (C.fields n ⁻¹' {h | (ENNReal.ofReal (2 * a))⁻¹ ≤
          S11.boundaryVal p (ε n) (i11InnerCube p.d) (i11OuterCube p.d) h ^ (-(1 : ℝ))}) :=
          measure_mono hsubA
      _ ≤ (C.P.map (C.fields n)) {h | (ENNReal.ofReal (2 * a))⁻¹ ≤
          S11.boundaryVal p (ε n) (i11InnerCube p.d) (i11OuterCube p.d) h ^ (-(1 : ℝ))} :=
          Measure.le_map_apply (hfields n).1.aemeasurable _
      _ = HigherDimLQGMetric.normLGFLaw p.d {h | (ENNReal.ofReal (2 * a))⁻¹ ≤
          S11.boundaryVal p (ε n) (i11InnerCube p.d) (i11OuterCube p.d) h ^ (-(1 : ℝ))} := by
          rw [(hfields n).2]
      _ ≤ (∫⁻ h, S11.boundaryVal p (ε n) (i11InnerCube p.d) (i11OuterCube p.d) h ^ (-(1 : ℝ))
            ∂HigherDimLQGMetric.normLGFLaw p.d) / (ENNReal.ofReal (2 * a))⁻¹ :=
          meas_ge_le_lintegral_div
            ((S11.measurable_boundaryVal p (ε n) _ _).pow_const _).aemeasurable
            (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.mpr ht)
      _ ≤ K / (ENNReal.ofReal (2 * a))⁻¹ := by gcongr; exact hmom
      _ = K * ENNReal.ofReal (2 * a) := by rw [div_eq_mul_inv, inv_inv]
      _ ≤ ENNReal.ofReal (q / 8) := by
          rw [← ENNReal.ofReal_toReal hK, ← ENNReal.ofReal_mul hK0]
          apply ENNReal.ofReal_le_ofReal
          have h16 : (0 : ℝ) < 16 * (K.toReal + 1) := by positivity
          have : K.toReal * (2 * a) ≤ (K.toReal + 1) * (2 * a) := by nlinarith
          calc K.toReal * (2 * a) ≤ (K.toReal + 1) * (2 * a) := this
            _ = q / 8 := by rw [ha_def]; field_simp; ring
  -- almost surely, a bad limit forces the prelimit events eventually
  have hincl : ∀ᵐ ω ∂C.P, C.field ω ∈ T → ∃ N, ∀ n, N ≤ n → ω ∈ A n := by
    filter_upwards [hconv, hEC] with ω hω hEω hTω
    simp only [hT_def, mem_preimage, mem_compl_iff, Appendix.EpigraphFun.miss, mem_ofPred_eq,
      not_forall, not_lt, exists_prop, hEω] at hTω
    obtain ⟨z, ⟨hz1, hz2⟩, hzle⟩ := hTω
    obtain ⟨zs, hzs, hFz⟩ := hω.2.2 z
    have hlt : C.metric ω z < ENNReal.ofReal (2 * a) :=
      lt_of_le_of_lt hzle ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    have e1 := hFz.eventually (gt_mem_nhds hlt)
    have e2 : ∀ᶠ n in atTop, cubicalRadius (zs n).1 < 5 / 4 :=
      ((i11_cubicalRadius_continuous.comp continuous_fst).continuousAt.tendsto.comp hzs).eventually
        (gt_mem_nhds (by simp only [Function.comp_apply, hz1]; norm_num))
    have e3 : ∀ᶠ n in atTop, 7 / 4 < cubicalRadius (zs n).2 :=
      ((i11_cubicalRadius_continuous.comp continuous_snd).continuousAt.tendsto.comp hzs).eventually
        (lt_mem_nhds (by simp only [Function.comp_apply, hz2]; norm_num))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (e1.and (e2.and e3))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN n hn
    exact lt_of_le_of_lt (i11_boundaryVal_le (ε n) (C.fields n ω) h2 h3) h1
  have hmono : Monotone fun N : ℕ => ⋂ n, ⋂ (_ : N ≤ n), A n := by
    intro N N' hNN' ω hω
    simp only [mem_iInter] at hω ⊢
    exact fun n hn => hω n (hNN'.trans hn)
  calc i11Law p {h | ¬ MiddleShellLowerCrossing (i11Metric E' h) 0 1 a}
      ≤ i11Law p T := measure_mono hsub
    _ = C.P (C.field ⁻¹' T) := by
        rw [show i11Law p = C.P.map C.field from hlaw.symm, Measure.map_apply hfield hTm]
    _ ≤ C.P (⋃ N, ⋂ n, ⋂ (_ : N ≤ n), A n) := by
        refine measure_mono_ae (hincl.mono fun ω hω h1 => ?_)
        obtain ⟨N, hN⟩ := hω h1
        exact mem_iUnion.mpr ⟨N, mem_iInter₂.mpr hN⟩
    _ = ⨆ N, C.P (⋂ n, ⋂ (_ : N ≤ n), A n) := hmono.measure_iUnion
    _ ≤ ENNReal.ofReal (q / 8) := by
        refine iSup_le fun N => ?_
        calc C.P (⋂ n, ⋂ (_ : N ≤ n), A n) ≤ C.P (A (max N n₀)) :=
              measure_mono (iInter₂_subset (max N n₀) (le_max_left _ _))
          _ ≤ ENNReal.ofReal (q / 8) := hbound _ (le_max_right _ _)

/-! ## SV-13.3's quantile at every radius -/

/-- **`I11MiddleCrossingQuantileInput`, discharged for a rescaling profile.** The radius-`R`
middle-shell crossing of `E`, in the unit `c_R e^{ξ h_R(0)}`, is the radius-one crossing of
the canonical rule `E^{(R)}` at `T_R h`, which has the pinned law. The radius-one bound is
uniform over canonical rules. -/
theorem i11_middleCrossing_of_profile (H : XferS11Inputs p) {E : Rule p} {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) : I11MiddleCrossingQuantileInput p E c := by
  intro q hq
  obtain ⟨a, ha, hunif⟩ := i11_canonical_middleCrossing_uniform H q hq
  refine ⟨a, ha, fun R hR => ?_⟩
  obtain ⟨hcR, E', hE'c, -, hid⟩ := hc R hR
  have hTm := s19_measurable_normalizedDilation p R
  calc i11Law p {h | ¬ MiddleShellLowerCrossing (i11Metric E h) 0 R (a * i11RawUnit p c R 0 h)}
      ≤ i11Law p (s19NormalizedDilation p R ⁻¹'
          {g | ¬ MiddleShellLowerCrossing (i11Metric E' g) 0 1 a}) := by
        refine measure_mono_ae (hid.mono fun h hh hbad => ?_)
        intro hgood
        apply hbad
        intro x y hx hy
        simp only [sub_zero] at hx hy
        have hx' : cubicalRadius (R⁻¹ • x - 0) = 1 := by
          rw [sub_zero, i11_cubicalRadius_smul, hx, abs_of_pos (inv_pos.mpr hR),
            inv_mul_cancel₀ hR.ne']
        have hy' : cubicalRadius (R⁻¹ • y - 0) = 2 * 1 := by
          rw [sub_zero, i11_cubicalRadius_smul, hy, abs_of_pos (inv_pos.mpr hR), mul_one,
            mul_left_comm, inv_mul_cancel₀ hR.ne', mul_one]
        have hg := hgood (R⁻¹ • x) (R⁻¹ • y) hx' hy'
        have hxy := hh (R⁻¹ • x) (R⁻¹ • y)
        rw [smul_inv_smul₀ hR.ne', smul_inv_smul₀ hR.ne'] at hxy
        change ENNReal.ofReal (a * i11RawUnit p c R 0 h) ≤ E h (x, y)
        rw [hxy, i11RawUnit,
          show a * (c R * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R 0)) =
            c R * (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R 0) * a) by ring,
          ENNReal.ofReal_mul hcR.le, ENNReal.ofReal_mul (Real.exp_pos _).le]
        gcongr
        exact hg
    _ ≤ (i11Law p).map (s19NormalizedDilation p R)
          {g | ¬ MiddleShellLowerCrossing (i11Metric E' g) 0 1 a} :=
        Measure.le_map_apply hTm.aemeasurable _
    _ = i11Law p {g | ¬ MiddleShellLowerCrossing (i11Metric E' g) 0 1 a} := by
        rw [s19_map_normalizedDilation p hR]
    _ ≤ ENNReal.ofReal (q / 8) := hunif E' hE'c

/-! ## The remaining inputs and the restated interface -/

/-- The inputs still open for a canonical pair after this round. They are `I11ClosePairInputs`
without the translation law and the crossing quantile, and with one added clause: the common
profile `c` is a rescaling profile of `E` (satisfiable by `i11_exists_rescalingProfile`).
* SV-14.18 dense-profile comparison, both orders (PR-SV-14).
* SV-18.5's inputs, both orders: Lemma 2.9 labels (E-24 with PR-SV-13) and Lemma 13.14
  spans (PR-SV-15).
* SV-18.6's occupation input for `E`, Lemma 13.13 (PR-SV-15).
* SV-18.23's SV-18.3–SV-18.22 predecessors (PR-SV-18). -/
def I11Close2PairInputs (p : Parameters) (D E : Rule p) : Prop :=
  ∃ (c cD cE : ℝ → ℝ) (aUp AUp pUp aRev ARev pRev : ℝ),
    (∀ r, 0 ≤ c r) ∧ I11RescalingProfile p E c ∧
    (∀ r, 0 < r → 0 < cD r) ∧ (∀ r, 0 < r → 0 < cE r) ∧
    0 < aUp ∧ aUp ≤ AUp ∧ 0 < pUp ∧ 0 < aRev ∧ aRev ≤ ARev ∧ 0 < pRev ∧
    -- SV-14.19 (Corollary 13.9): SV-14.18 in both orders
    I11ProfileDenseInput p D E cD cE ∧ I11ProfileDenseInput p E D cE cD ∧
    -- SV-18.5, both orders: Lemma 2.9 labels and Lemma 13.14 spans
    I11LabelConcentrationInput p D E c (i11Upper p D E) aUp AUp pUp ∧
    I11SpanEnvelopeInput p D c AUp ∧
    I11LabelConcentrationInput p E D c (i11Upper p E D) aRev ARev pRev ∧
    I11SpanEnvelopeInput p E c ARev ∧
    -- SV-18.6, reverse order: occupation
    I11ParentOccupationInput p E c ∧
    -- SV-18.23: its SV-18.3–SV-18.22 predecessors
    I11SuppressionPredecessorsInput p D E c AUp pUp ARev pRev

/-- The remaining inputs, for every pair of canonical `PreStrong` rules. -/
def I11Close2Inputs (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    I11Close2PairInputs p D E

/-- `I11ClosePairInputs` from XFER-1's bundle and the round-3 remaining inputs. -/
theorem i11_closePairInputs_of_close2 (H : XferS11Inputs p) {D E : Rule p}
    (hD : Canonical p D) (hE : Canonical p E) (hin : I11Close2PairInputs p D E) :
    I11ClosePairInputs p D E := by
  obtain ⟨c, cD, cE, aUp, AUp, pUp, aRev, ARev, pRev, hc0, hprof, hcD, hcE,
    haUp, haAUp, hpUp, haRev, haARev, hpRev, hdenseDE, hdenseED,
    hlabelUp, hspanUp, hlabelRev, hspanRev, hoccRev, hpred⟩ := hin
  obtain ⟨htransDE, htransED⟩ := tl_i11BufferedTranslationInput_both p hD hE c
  exact ⟨c, cD, cE, aUp, AUp, pUp, aRev, ARev, pRev, hc0, fun r hr => (hprof r hr).1,
    hcD, hcE, haUp, haAUp, hpUp, haRev, haARev, hpRev, hdenseDE, hdenseED,
    htransDE, htransED, hlabelUp, hspanUp, hlabelRev, hspanRev,
    i11_middleCrossing_of_profile H hprof, hoccRev, hpred⟩

/-- `I11CloseInputs` from XFER-1's bundle and the round-3 remaining inputs. -/
theorem i11_closeInputs_of_close2 (H : XferS11Inputs p) (hrest : I11Close2Inputs p) :
    I11CloseInputs p :=
  fun _ _ hD hDpre hE hEpre =>
    i11_closePairInputs_of_close2 H hD hE (hrest _ _ hD hDpre hE hEpre)

/-- **Assembly row I11, round 3.** Compared with `i11_holds_close`, the joint translation
law (TRANS-1) and SV-13.3's radius-uniform crossing quantile are no longer inputs. The
common profile must be a rescaling profile of `E`, which `i11_exists_rescalingProfile`
provides under `UniformEstimates p`. The interface statement is unchanged. -/
theorem i11_holds_close2 (p : Parameters) (H : XferS11Inputs p) (hrest : I11Close2Inputs p) :
    CanonicalRigidityStatement p :=
  i11_holds_close p H (i11_closeInputs_of_close2 H hrest)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i11_rescaled_pinned_identity
#print axioms PositiveQMetric.Interfaces.i11_exists_rescalingProfile
#print axioms PositiveQMetric.Interfaces.i11_boundaryVal_le
#print axioms PositiveQMetric.Interfaces.i11_canonical_middleCrossing_uniform
#print axioms PositiveQMetric.Interfaces.i11_middleCrossing_of_profile
#print axioms PositiveQMetric.Interfaces.i11_holds_close2
