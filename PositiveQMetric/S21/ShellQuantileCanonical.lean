import PositiveQMetric.A112.Interfaces.I11Close2
import PositiveQMetric.S21.ShellQuantile
import PositiveQMetric.S18.OptimalConstants

/-!
# X-ShellQ, field 4: the shell-crossing quantile of a canonical rule in its rescaling-profile unit

Field 4 (`ASM5PairPredecessorField`) works with canonical `PreStrong` rules `D, E` (no exact
covariance) and the raw unit `s_R(0) = c_R e^{ξ h_R(0)}` (`i11RawUnit p c R 0`) of a rescaling
profile `c` of `E` (`I11RescalingProfile p E c`). D3a's record event `Ex` contains the macroscopic
crossing `11R/8 → 13R/8` at least `ℓ s_R(0)` (`hmac` of `t18pdc3a_labelGeometry`).

* `s21sq_canonical_annulus_uniformA`: Theorem 11.1(2) for LFPP (`XferS11InputsA.I2c`, inverse
  moments of the boundary-to-boundary crossing between two rational cubes) gives, for every
  annulus `0 < a < b` at radius one, a lower quantile **uniform over every canonical rule** (the
  proof of `i11_canonical_middleCrossing_uniformA` with the cube pair `(a', b')`, `a < a' < b' < b`
  rational).
* `s21sq_canonical_annulus_of_profileA`: at every radius `R`, in the unit `c_R e^{ξ h_R(0)}`, by the
  rescaling identity of the profile and the invariance of the pinned law under
  `s19NormalizedDilation` (as `i11_middleCrossing_of_profileA`).
* `s21_macroShell_canonicalA`: D3a's `hmac` for `E`; `s21_macroShell_canonicalA_of_upper`: for `D`
  through the record's upper comparison `UpperConst (i11Law p) (i11Metric D) (i11Metric E) C`.
  Both take `H : XferS11InputsA p`; the forms from `0 < Q p` alone are in the leaf file
  `S21/ShellQuantileCanonicalQ.lean` (kept separate so that S18/S21 consumers need not import the
  §9 chain).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces S11

attribute [local instance] epigraphBorel

variable {p : Parameters}

/-! ### Concentric rational cubes -/

/-- The cube `(-r, r)^d` with rational radius `r > 0`. -/
def s21sqCube (d : ℕ) (r : ℚ) (hr : 0 < r) : RationalCube d := (0, ⟨r, hr⟩)

theorem s21sq_mem_cube {d : ℕ} {r : ℚ} (hr : 0 < r) {x : Space d}
    (hx : cubicalRadius x < (r : ℝ)) : x ∈ (s21sqCube d r hr).openSet := by
  intro i
  have h := (pi_norm_lt_iff (by exact_mod_cast hr : (0 : ℝ) < r)).mp hx i
  simp only [s21sqCube, i11_ratPt_zero, WithLp.ofLp_zero, Pi.zero_apply, sub_zero,
    Real.norm_eq_abs] at h ⊢
  exact h

theorem s21sq_not_mem_cube_closure {d : ℕ} {r : ℚ} (hr : 0 < r) {y : Space d}
    (hy : (r : ℝ) < cubicalRadius y) : y ∉ closure (s21sqCube d r hr).openSet := by
  intro hmem
  have hc := (s21sqCube d r hr).closure_subset_closedSet hmem
  have hle : cubicalRadius y ≤ (r : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg (by exact_mod_cast hr.le)).mpr fun i => ?_
    have := hc i
    simp only [s21sqCube, i11_ratPt_zero, WithLp.ofLp_zero, Pi.zero_apply, sub_zero] at this
    rw [Real.norm_eq_abs]
    exact this
  linarith

theorem s21sq_cube_closure_subset {d : ℕ} {r r' : ℚ} (hr : 0 < r) (hr' : 0 < r') (hlt : r < r') :
    closure (s21sqCube d r hr).openSet ⊆ (s21sqCube d r' hr').openSet := by
  intro z hz i
  have := (s21sqCube d r hr).closure_subset_closedSet hz i
  simp only [s21sqCube, i11_ratPt_zero, WithLp.ofLp_zero, Pi.zero_apply, sub_zero] at this ⊢
  have h1 : |z i| ≤ (r : ℝ) := this
  have h2 : (r : ℝ) < r' := by exact_mod_cast hlt
  linarith

/-- Every prelimit path from `ρ < r` to `ρ > r'` crosses both cube boundaries. -/
theorem s21sq_boundaryVal_le (ε : Scale) (h : Distribution p.d) {r r' : ℚ} (hr : 0 < r)
    (hr' : 0 < r') (hlt : r < r') {x y : Space p.d}
    (hx : cubicalRadius x < (r : ℝ)) (hy : (r' : ℝ) < cubicalRadius y) :
    S11.boundaryVal p ε (s21sqCube p.d r hr) (s21sqCube p.d r' hr') h ≤
      normalizedLFPP p ε h (x, y) := by
  set V := (s21sqCube p.d r hr).openSet
  set W := (s21sqCube p.d r' hr').openSet
  have hW' : IsOpen (closure W)ᶜ := isClosed_closure.isOpen_compl
  have hdisj : Disjoint V (closure W)ᶜ :=
    Set.disjoint_compl_right_iff_subset.mpr
      (subset_closure.trans ((s21sq_cube_closure_subset hr hr' hlt).trans subset_closure))
  have key := contMetric_boundary_le (S11.prelimitMetric p ε h)
    (S11.prelimitMetric_isLength p ε h) (RationalCube.isOpen _) hW' hdisj
    (s21sq_mem_cube hr hx) (s21sq_not_mem_cube_closure hr' hy)
  have hfr : frontier (closure W)ᶜ ⊆ frontier W := by
    rw [frontier_compl]; exact frontier_closure_subset
  calc S11.boundaryVal p ε (s21sqCube p.d r hr) (s21sqCube p.d r' hr') h
      = ⨅ u ∈ frontier V, ⨅ v ∈ frontier W,
          ENNReal.ofReal ((S11.prelimitMetric p ε h).1 (u, v)) := rfl
    _ ≤ ⨅ u ∈ frontier V, ⨅ v ∈ frontier (closure W)ᶜ,
          ENNReal.ofReal ((S11.prelimitMetric p ε h).1 (u, v)) :=
        iInf₂_mono fun u _ => le_iInf₂ fun v hv => iInf₂_le v (hfr hv)
    _ ≤ ENNReal.ofReal ((S11.prelimitMetric p ε h).1 (x, y)) := key
    _ = normalizedLFPP p ε h (x, y) := S11.ofReal_prelimitMetric p ε h (x, y)

/-- The compact template `{ρ(x) = a, ρ(y) = b}`. -/
def s21sqTemplate (d : ℕ) (a b : ℝ) : Set (Space d × Space d) :=
  {z | cubicalRadius z.1 = a ∧ cubicalRadius z.2 = b}

theorem s21sq_isCompact_template (d : ℕ) (a b : ℝ) : IsCompact (s21sqTemplate d a b) := by
  have hcl : IsClosed (s21sqTemplate d a b) :=
    (isClosed_eq (i11_cubicalRadius_continuous.comp continuous_fst) continuous_const).inter
      (isClosed_eq (i11_cubicalRadius_continuous.comp continuous_snd) continuous_const)
  refine (isCompact_closedBall (0 : Space d) (Real.sqrt d * a) |>.prod
    (isCompact_closedBall (0 : Space d) (Real.sqrt d * b))).of_isClosed_subset hcl ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, ← hx]; exact norm_le_sqrt_mul_cubicalRadius x
  · rw [Metric.mem_closedBall, dist_zero_right, ← hy]; exact norm_le_sqrt_mul_cubicalRadius y

/-! ### Radius one, uniformly over canonical rules -/

/-- **Lemma 13.2's lower quantile at radius one, uniform over every canonical rule**, for any
annulus `0 < a < b` (Theorem 11.1(2) for LFPP, `XferS11InputsA.I2c`, with one Markov constant for
the rational cube pair `(a', b')`, `a < a' < b' < b`; the proof of
`i11_canonical_middleCrossing_uniformA`, which is the case `(a, b) = (1, 2)`). -/
theorem s21sq_canonical_annulus_uniformA (H : XferS11InputsA p) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    ∀ q : ℝ, 0 < q → ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ E' : Rule p, Canonical p E' →
      i11Law p {h | ¬ ∀ x y : Space p.d, cubicalRadius x = a → cubicalRadius y = b →
        ENNReal.ofReal ℓ ≤ i11Metric E' h (x, y)} ≤ ENNReal.ofReal q := by
  intro q hq
  obtain ⟨a', ha'1, ha'2⟩ := exists_rat_btwn hab
  obtain ⟨b', hb'1, hb'2⟩ := exists_rat_btwn ha'2
  have ha'0 : (0 : ℚ) < a' := by exact_mod_cast ha.trans ha'1
  have hb'0 : (0 : ℚ) < b' := by exact_mod_cast (ha.trans ha'1).trans hb'1
  have hab' : a' < b' := by exact_mod_cast hb'1
  set V := s21sqCube p.d a' ha'0 with hV
  set W := s21sqCube p.d b' hb'0 with hW
  obtain ⟨K, hK, hev⟩ := H.I2c V W (s21sq_cube_closure_subset ha'0 hb'0 hab') 1 one_pos
  set ℓ : ℝ := q / (4 * (K.toReal + 1)) with hℓ_def
  have hK0 : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  have hℓ : 0 < ℓ := by positivity
  refine ⟨ℓ, hℓ, fun E' hE' => ?_⟩
  obtain ⟨hB, ε, C, hC, hEC⟩ := hE'
  obtain ⟨hε, hP, hfields, hfield, hlaw, _hmetric, hconv⟩ := hC
  -- the measurable superset defined by an open miss test of A.4
  set T : Set (Distribution p.d) := (fun h => epi (E' h)) ⁻¹'
    (Appendix.EpigraphFun.miss (s21sqTemplate p.d a b) (ENNReal.ofReal ℓ))ᶜ with hT_def
  have hTm : MeasurableSet T :=
    hB ((Appendix.EpigraphFun.isOpen_miss (s21sq_isCompact_template p.d a b) _).measurableSet.compl)
  have hsub : {h | ¬ ∀ x y : Space p.d, cubicalRadius x = a → cubicalRadius y = b →
      ENNReal.ofReal ℓ ≤ i11Metric E' h (x, y)} ⊆ T := by
    intro h hh hmiss
    apply hh
    intro x y hx hy
    exact (hmiss (x, y) ⟨hx, hy⟩).le
  -- the prelimit events
  set A : ℕ → Set C.Ω := fun n => {ω | S11.boundaryVal p (ε n) V W (C.fields n ω) <
    ENNReal.ofReal (2 * ℓ)} with hA_def
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_lt (((S11.measurable_boundaryVal p (ε n) _ _).comp (hfields n).1))
      measurable_const
  have hev' := hε.eventually hev
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev'
  have hbound : ∀ n, n₀ ≤ n → C.P (A n) ≤ ENNReal.ofReal q := by
    intro n hn
    have hmom := hn₀ n hn
    have ht : ENNReal.ofReal (2 * ℓ) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hsubA : A n ⊆ C.fields n ⁻¹' {h | (ENNReal.ofReal (2 * ℓ))⁻¹ ≤
        S11.boundaryVal p (ε n) V W h ^ (-(1 : ℝ))} := by
      intro ω hω
      simp only [mem_preimage, mem_ofPred_eq, ENNReal.rpow_neg_one]
      exact (ENNReal.inv_lt_inv.mpr hω).le
    calc C.P (A n) ≤ C.P (C.fields n ⁻¹' {h | (ENNReal.ofReal (2 * ℓ))⁻¹ ≤
          S11.boundaryVal p (ε n) V W h ^ (-(1 : ℝ))}) :=
          measure_mono hsubA
      _ ≤ (C.P.map (C.fields n)) {h | (ENNReal.ofReal (2 * ℓ))⁻¹ ≤
          S11.boundaryVal p (ε n) V W h ^ (-(1 : ℝ))} :=
          Measure.le_map_apply (hfields n).1.aemeasurable _
      _ = HigherDimLQGMetric.normLGFLaw p.d {h | (ENNReal.ofReal (2 * ℓ))⁻¹ ≤
          S11.boundaryVal p (ε n) V W h ^ (-(1 : ℝ))} := by
          rw [(hfields n).2]
      _ ≤ (∫⁻ h, S11.boundaryVal p (ε n) V W h ^ (-(1 : ℝ))
            ∂HigherDimLQGMetric.normLGFLaw p.d) / (ENNReal.ofReal (2 * ℓ))⁻¹ :=
          meas_ge_le_lintegral_div
            ((S11.measurable_boundaryVal p (ε n) _ _).pow_const _).aemeasurable
            (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.mpr ht)
      _ ≤ K / (ENNReal.ofReal (2 * ℓ))⁻¹ := by gcongr; exact hmom
      _ = K * ENNReal.ofReal (2 * ℓ) := by rw [div_eq_mul_inv, inv_inv]
      _ ≤ ENNReal.ofReal q := by
          rw [← ENNReal.ofReal_toReal hK, ← ENNReal.ofReal_mul hK0]
          apply ENNReal.ofReal_le_ofReal
          have h4 : (0 : ℝ) < 4 * (K.toReal + 1) := by positivity
          have : K.toReal * (2 * ℓ) ≤ (K.toReal + 1) * (2 * ℓ) := by nlinarith
          calc K.toReal * (2 * ℓ) ≤ (K.toReal + 1) * (2 * ℓ) := this
            _ = q / 2 := by rw [hℓ_def]; field_simp; ring
            _ ≤ q := by linarith
  -- almost surely, a bad limit forces the prelimit events eventually
  have hincl : ∀ᵐ ω ∂C.P, C.field ω ∈ T → ∃ N, ∀ n, N ≤ n → ω ∈ A n := by
    filter_upwards [hconv, hEC] with ω hω hEω hTω
    simp only [hT_def, mem_preimage, mem_compl_iff, Appendix.EpigraphFun.miss, mem_ofPred_eq,
      not_forall, not_lt, exists_prop, hEω] at hTω
    obtain ⟨z, ⟨hz1, hz2⟩, hzle⟩ := hTω
    obtain ⟨zs, hzs, hFz⟩ := hω.2.2 z
    have hlt : C.metric ω z < ENNReal.ofReal (2 * ℓ) :=
      lt_of_le_of_lt hzle ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    have e1 := hFz.eventually (gt_mem_nhds hlt)
    have e2 : ∀ᶠ n in atTop, cubicalRadius (zs n).1 < (a' : ℝ) :=
      ((i11_cubicalRadius_continuous.comp continuous_fst).continuousAt.tendsto.comp hzs).eventually
        (gt_mem_nhds (by simp only [Function.comp_apply, hz1]; exact ha'1))
    have e3 : ∀ᶠ n in atTop, (b' : ℝ) < cubicalRadius (zs n).2 :=
      ((i11_cubicalRadius_continuous.comp continuous_snd).continuousAt.tendsto.comp hzs).eventually
        (lt_mem_nhds (by simp only [Function.comp_apply, hz2]; exact hb'2))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (e1.and (e2.and e3))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN n hn
    exact lt_of_le_of_lt (s21sq_boundaryVal_le (ε n) (C.fields n ω) ha'0 hb'0 hab' h2 h3) h1
  have hmono : Monotone fun N : ℕ => ⋂ n, ⋂ (_ : N ≤ n), A n := by
    intro N N' hNN' ω hω
    simp only [mem_iInter] at hω ⊢
    exact fun n hn => hω n (hNN'.trans hn)
  calc i11Law p {h | ¬ ∀ x y : Space p.d, cubicalRadius x = a → cubicalRadius y = b →
        ENNReal.ofReal ℓ ≤ i11Metric E' h (x, y)}
      ≤ i11Law p T := measure_mono hsub
    _ = C.P (C.field ⁻¹' T) := by
        rw [show i11Law p = C.P.map C.field from hlaw.symm, Measure.map_apply hfield hTm]
    _ ≤ C.P (⋃ N, ⋂ n, ⋂ (_ : N ≤ n), A n) := by
        refine measure_mono_ae (hincl.mono fun ω hω h1 => ?_)
        obtain ⟨N, hN⟩ := hω h1
        exact mem_iUnion.mpr ⟨N, mem_iInter₂.mpr hN⟩
    _ = ⨆ N, C.P (⋂ n, ⋂ (_ : N ≤ n), A n) := hmono.measure_iUnion
    _ ≤ ENNReal.ofReal q := by
        refine iSup_le fun N => ?_
        calc C.P (⋂ n, ⋂ (_ : N ≤ n), A n) ≤ C.P (A (max N n₀)) :=
              measure_mono (iInter₂_subset (max N n₀) (le_max_left _ _))
          _ ≤ ENNReal.ofReal q := hbound _ (le_max_right _ _)

/-! ### Every radius, in the rescaling-profile unit -/

/-- **Lemma 13.2's lower quantile of a canonical rule at every radius, in its rescaling-profile unit**
`c_R e^{ξ h_R(0)}`: the radius-`R` crossing of `{aR ≤ ρ ≤ bR}` of `E` is the radius-one crossing of
the canonical rule `E^{(R)}` at `T_R h`, which has the pinned law (`I11RescalingProfile`). -/
theorem s21sq_canonical_annulus_of_profileA (H : XferS11InputsA p) {E : Rule p} {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ q : ℝ, 0 < q → ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ R : ℝ, 0 < R →
      i11Law p {h | ¬ ∀ x y : Space p.d, cubicalRadius x = a * R → cubicalRadius y = b * R →
        ENNReal.ofReal (ℓ * i11RawUnit p c R 0 h) ≤ i11Metric E h (x, y)} ≤ ENNReal.ofReal q := by
  intro q hq
  obtain ⟨ℓ, hℓ, hunif⟩ := s21sq_canonical_annulus_uniformA H ha hab q hq
  refine ⟨ℓ, hℓ, fun R hR => ?_⟩
  obtain ⟨hcR, E', hE'c, -, hid⟩ := hc R hR
  have hTm := s19_measurable_normalizedDilation p R
  calc i11Law p {h | ¬ ∀ x y : Space p.d, cubicalRadius x = a * R → cubicalRadius y = b * R →
        ENNReal.ofReal (ℓ * i11RawUnit p c R 0 h) ≤ i11Metric E h (x, y)}
      ≤ i11Law p (s19NormalizedDilation p R ⁻¹'
          {g | ¬ ∀ x y : Space p.d, cubicalRadius x = a → cubicalRadius y = b →
            ENNReal.ofReal ℓ ≤ i11Metric E' g (x, y)}) := by
        refine measure_mono_ae (hid.mono fun h hh hbad => ?_)
        intro hgood
        apply hbad
        intro x y hx hy
        have hx' : cubicalRadius (R⁻¹ • x) = a := by
          rw [i11_cubicalRadius_smul, hx, abs_of_pos (inv_pos.mpr hR)]
          field_simp
        have hy' : cubicalRadius (R⁻¹ • y) = b := by
          rw [i11_cubicalRadius_smul, hy, abs_of_pos (inv_pos.mpr hR)]
          field_simp
        have hg := hgood (R⁻¹ • x) (R⁻¹ • y) hx' hy'
        have hxy := hh (R⁻¹ • x) (R⁻¹ • y)
        rw [smul_inv_smul₀ hR.ne', smul_inv_smul₀ hR.ne'] at hxy
        change ENNReal.ofReal (ℓ * i11RawUnit p c R 0 h) ≤ E h (x, y)
        rw [hxy, i11RawUnit,
          show ℓ * (c R * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R 0)) =
            c R * (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R 0) * ℓ) by ring,
          ENNReal.ofReal_mul hcR.le, ENNReal.ofReal_mul (Real.exp_pos _).le]
        gcongr
        exact hg
    _ ≤ (i11Law p).map (s19NormalizedDilation p R)
          {g | ¬ ∀ x y : Space p.d, cubicalRadius x = a → cubicalRadius y = b →
            ENNReal.ofReal ℓ ≤ i11Metric E' g (x, y)} :=
        Measure.le_map_apply hTm.aemeasurable _
    _ = i11Law p {g | ¬ ∀ x y : Space p.d, cubicalRadius x = a → cubicalRadius y = b →
            ENNReal.ofReal ℓ ≤ i11Metric E' g (x, y)} := by
        rw [s19_map_normalizedDilation p hR]
    _ ≤ ENNReal.ofReal q := hunif E' hE'c

/-! ### Field 4's consumer form (D3a's `hmac`), given `XferS11InputsA p` -/

/-- **D3a's `hmac` for a canonical rule in field 4's unit** (`i11RawUnit p c R 0`, `c` a rescaling
profile of `E`), from `XferS11InputsA p` (proved under `0 < Q p`: `S21/ShellQuantileCanonicalQ.lean`):
for every failure `q > 0` there is `ℓ > 0` such that at every radius `R > 0`, outside probability
`q`, every pair `a, c'` with `ρ(a) = 11R/8`, `ρ(c') = 13R/8` has `E(a, c') ≥ ℓ s_R(0)`. -/
theorem s21_macroShell_canonicalA (H : XferS11InputsA p) {E : Rule p} {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) :
    ∀ q : ℝ, 0 < q → ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ R : ℝ, 0 < R →
      i11Law p {h | ¬ ∀ a c' : Space p.d, cubicalRadius a = 11 * R / 8 →
        cubicalRadius c' = 13 * R / 8 →
        ENNReal.ofReal (ℓ * i11RawUnit p c R 0 h) ≤ i11Metric E h (a, c')} ≤
        ENNReal.ofReal q := by
  intro q hq
  obtain ⟨ℓ, hℓ, h⟩ := s21sq_canonical_annulus_of_profileA H hc
    (a := 11 / 8) (b := 13 / 8) (by norm_num) (by norm_num) q hq
  refine ⟨ℓ, hℓ, fun R hR => (measure_mono ?_).trans (h R hR)⟩
  intro g hg hgood
  apply hg
  intro a c' ha hc'
  exact hgood a c' (by rw [ha]; ring) (by rw [hc']; ring)

/-- D3a's `hmac` for the competitor `D` of field 4's record, through its upper comparison
`UpperConst (i11Law p) (i11Metric D) (i11Metric E) C` (`E ≤ C D`, `C > 0`). -/
theorem s21_macroShell_canonicalA_of_upper (H : XferS11InputsA p) {D E : Rule p}
    {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) {C : ℝ} (hC : 0 < C)
    (hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C) :
    ∀ q : ℝ, 0 < q → ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ R : ℝ, 0 < R →
      i11Law p {h | ¬ ∀ a c' : Space p.d, cubicalRadius a = 11 * R / 8 →
        cubicalRadius c' = 13 * R / 8 →
        ENNReal.ofReal (ℓ * i11RawUnit p c R 0 h) ≤ i11Metric D h (a, c')} ≤
        ENNReal.ofReal q :=
  s21_macroShell_of_comp (s := fun R h => i11RawUnit p c R 0 h) hC hup.2
    (s21_macroShell_canonicalA H hc)

end PositiveQMetric

#print axioms PositiveQMetric.s21sq_canonical_annulus_uniformA
#print axioms PositiveQMetric.s21sq_canonical_annulus_of_profileA
#print axioms PositiveQMetric.s21_macroShell_canonicalA
#print axioms PositiveQMetric.s21_macroShell_canonicalA_of_upper
