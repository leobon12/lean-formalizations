import AlmostSureLFPP.EvfDet
import AlmostSureLFPP.MnhAe
import NonposCharge.Proofs.S10NorA

/-!
# Step B1 (field model), part 3: the local event

`core`: let `A` be a Borel set of distributions on which a property `Q(D_g, T_{v-j}(g))` holds, `Q` depending only on the internal metrics of the shell `{3/16 < |x| < 79}`. Then for every pinned field `h`, on any probability space, there is an event `E` of `h` modulo constants on `{2^{-j}/8 < |x-z| < 80·2^{-j}}` with `P(E) ≥ law(A)` on which `Q` holds at `(z,2^{-j})` in units, for some unit factor `c`.

Proof. Let `s(g) = ⟨g,χ⟩`, `χ` a test function of integral one supported in the open shell `U`, and `π(g)` the restriction of `g - s(g)` to `U`. The zoom `g ↦ g'` keeps the law, so `A' = {g' ∈ A}` has the probability of `A`. Let `E = {π(h) ∈ π(A')}`: `π(A')` is analytic (the spaces are standard Borel), so `E` is up to a null set an event of `π(h)`.
For `ω ∈ E` there is `g ∈ A'` with `π(g) = π(h)`; the metrics of `h` and `g` on `U` differ by the factor `e^{ψ(s(h)-s(g))}`, so the test holds for `h` with `c = c(g) + s(h) - s(g)`. (The mean over the sphere of radius `2^{-j}` is not a function of `h` on `U` for large `d`; this is why `c` is taken from `g`.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF addConst restrictTo normLGFLaw sphereAvg fieldSigma0 AEEventIn TestRd0)
open scoped ENNReal

namespace AlmostSureLFPP.Evf
open Skel
variable {d : ℕ}

/-! ### A test function in the shell -/

theorem exists_test [NeZero d] {U : Opens (Space d)} {x₀ : Space d} (hx : x₀ ∈ U) : ∃ χ : Test d, tsupport (χ : Space d → ℝ) ⊆ U ∧ ∫ x, χ x = 1 := by
  obtain ⟨κ⟩ := ST.nonempty_mollifier (d := d) (Nat.one_le_iff_ne_zero.2 (NeZero.ne d))
  obtain ⟨R, hR⟩ := (κ.1.hasCompactSupport.isCompact.isBounded).subset_closedBall (0 : Space d)
  have hc : Continuous fun y : Fin d → ℝ => (WithLp.toLp 2 y : Space d) := PiLp.continuous_toLp 2 _
  obtain ⟨ρ, hρ, h⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds (x := WithLp.ofLp x₀) (U.isOpen.mem_nhds hx))
  have hR' : 0 < |R| + 1 := by positivity
  refine ⟨mollifierTest κ ⟨ρ / 2 / (|R| + 1), by positivity⟩ x₀, (mollifierTest_tsupport_subset_cbox κ (hR.trans (Metric.closedBall_subset_closedBall (by linarith [le_abs_self R] : R ≤ |R| + 1))) _ x₀).trans fun y hy => ?_, integral_mollifierTest κ _ x₀⟩
  have e : (|R| + 1) * (ρ / 2 / (|R| + 1)) = ρ / 2 := by field_simp
  exact h (a := WithLp.ofLp y) (Metric.mem_ball.2 ((dist_pi_lt_iff hρ).2 fun i => (hy i).trans_lt (by change (|R| + 1) * (ρ / 2 / (|R| + 1)) < ρ; rw [e]; linarith)))

/-! ### The restriction modulo constants -/

/-- `g` on `U` modulo constants -/
def rst (U : Opens (Space d)) (χ : Test d) (g : Distribution d) : HigherDimLQGMetric.DistOn U := restrictTo U (addConst g (-(g χ)))

theorem measurable_rst (U : Opens (Space d)) (χ : Test d) : Measurable (rst U χ) :=
  (HigherDimLQGMetric.measurable_restrictTo U).comp (HigherDimLQGMetric.Measurable.addConst measurable_id (HigherDimLQGMetric.measurable_distOn_apply χ).neg)

/-- it is a function of the pairings with test functions of mean zero supported in `U` -/
theorem rst_local {Ω : Type} [MeasurableSpace Ω] {U : Opens (Space d)} {χ : Test d} (hχ : tsupport (χ : Space d → ℝ) ⊆ U) (h1 : ∫ x, χ x = 1) (h : Ω → Distribution d) :
    Measurable[fieldSigma0 h U] fun ω => rst U χ (h ω) := by
  refine (@HigherDimLQGMetric.measurable_distOn_iff _ _ _ (fieldSigma0 h U) _).2 fun φ => ?_
  have h0 : tsupport (HigherDimLQGMetric.testIncl U φ : Space d → ℝ) ⊆ U := by rw [HigherDimLQGMetric.coe_testIncl]; exact φ.tsupport_subset
  have hi : ∫ x, (HigherDimLQGMetric.testIncl U φ) x = ∫ x, φ x := by simp only [HigherDimLQGMetric.testIncl_apply]
  let θ : Test d := HigherDimLQGMetric.testIncl U φ - (∫ x, φ x) • χ
  have hθ : ∫ x, θ x = 0 := by
    have e : ∀ x, θ x = HigherDimLQGMetric.testIncl U φ x - (∫ x, φ x) * χ x := fun x => rfl
    simp only [e]
    rw [integral_sub, integral_const_mul, h1, hi, mul_one, sub_self]
    · exact (HigherDimLQGMetric.testIncl U φ).continuous.integrable_of_hasCompactSupport (HigherDimLQGMetric.testIncl U φ).hasCompactSupport
    · exact (χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport).const_mul _
  have hs : tsupport (θ : Space d → ℝ) ⊆ U := by
    refine (tsupport_sub (HigherDimLQGMetric.testIncl U φ : Space d → ℝ) ((∫ x, φ x) • (χ : Space d → ℝ))).trans (union_subset h0 ((closure_mono (Function.support_const_smul_subset _ _)).trans hχ))
  have h2 : Measurable[fieldSigma0 h U] fun ω (ψ : {φ : TestRd0 d // tsupport (φ.1 : Space d → ℝ) ⊆ U}) => h ω ψ.1.1 := Measurable.of_comap_le le_rfl
  have h3 := (measurable_pi_apply (⟨⟨θ, hθ⟩, hs⟩ : {φ : TestRd0 d // tsupport (φ.1 : Space d → ℝ) ⊆ U})).comp h2
  convert h3 using 1
  funext ω
  change restrictTo U (addConst (h ω) (-(h ω χ))) φ = h ω θ
  rw [HigherDimLQGMetric.restrictTo_addConst_apply, HigherDimLQGMetric.restrictTo_apply]
  have e : h ω θ = h ω (HigherDimLQGMetric.testIncl U φ) - (∫ x, φ x) * h ω χ := by rw [map_sub, map_smul, smul_eq_mul]
  rw [e]; ring

/-! ### Two distributions with the same restriction -/

section
variable {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)}

/-- the metric of `g` in terms of that of `g'` -/
theorem ag_metric {U : Set (Space d)} {g g' : Distribution d} {s s' : ℝ} (h : ∀ (c : ℝ) (x y : Space d), D (addConst g c) (x, y) = ENNReal.ofReal (Real.exp (ψ * c)) * D g (x, y))
    (h' : ∀ (c : ℝ) (x y : Space d), D (addConst g' c) (x, y) = ENNReal.ofReal (Real.exp (ψ * c)) * D g' (x, y)) (hA : Ag U (D (addConst g (-s))).toExtMetric (D (addConst g' (-s'))).toExtMetric) :
    Ag U (D g).toExtMetric (smulMet ⟨Real.exp (ψ * (s - s')), Real.exp_pos _⟩ (D g').toExtMetric) := by
  have e1 : (D (addConst g (-s))).toExtMetric = smulMet ⟨Real.exp (ψ * -s), Real.exp_pos _⟩ (D g).toExtMetric := ExtMetric.ext fun ⟨x, y⟩ => by rw [smulMet_apply]; exact h _ x y
  have e2 : (D (addConst g' (-s'))).toExtMetric = smulMet ⟨Real.exp (ψ * -s'), Real.exp_pos _⟩ (D g').toExtMetric := ExtMetric.ext fun ⟨x, y⟩ => by rw [smulMet_apply]; exact h' _ x y
  rw [e1, e2] at hA
  have h2 := ag_smul hA ⟨Real.exp (ψ * s), Real.exp_pos _⟩
  rw [Nor.smulMet_smulMet, Nor.smulMet_smulMet] at h2
  have e3 : (⟨Real.exp (ψ * s), Real.exp_pos _⟩ * ⟨Real.exp (ψ * -s), Real.exp_pos _⟩ : PosReal) = 1 := Subtype.ext (by change Real.exp _ * Real.exp _ = 1; rw [← Real.exp_add]; simp)
  have e4 : (⟨Real.exp (ψ * s), Real.exp_pos _⟩ * ⟨Real.exp (ψ * -s'), Real.exp_pos _⟩ : PosReal) = ⟨Real.exp (ψ * (s - s')), Real.exp_pos _⟩ := Subtype.ext (by change Real.exp _ * Real.exp _ = Real.exp _; rw [← Real.exp_add]; congr 1; ring)
  rwa [e3, e4, Nor.smulMet_one] at h2

/-- the normalized cutoff field of `g` at depth `v` -/
def fld (ψ : ℝ) (a : Scale → ℝ) (κ : Mollifier d) (v : ℝ) (g : Distribution d) : C(Space d, ℝ) := nfld ψ (a (dep v)) (mollifiedField κ (dep v) g)

theorem ag_cut {a : Scale → ℝ} {κ : Mollifier d} {ρ₀ v : ℝ} (hκ : tsupport κ.1 ⊆ Metric.closedBall 0 ρ₀) {U : Opens (Space d)} {V : Set (Space d)} (hV : ∀ x ∈ V, cbox x (ρ₀ * (dep v).1) ⊆ U) {g g' : Distribution d} {s s' : ℝ}
    (h : restrictTo U (addConst g (-s)) = restrictTo U (addConst g' (-s'))) :
    Ag V (pathMet ψ (fld ψ a κ v g)) (smulMet ⟨Real.exp (ψ * (s - s')), Real.exp_pos _⟩ (pathMet ψ (fld ψ a κ v g'))) := by
  have e : smulMet ⟨Real.exp (ψ * (s - s')), Real.exp_pos _⟩ (pathMet ψ (fld ψ a κ v g')) = pathMet ψ (fld ψ a κ v g' + ContinuousMap.const _ (s - s')) := ExtMetric.ext fun ⟨x, y⟩ => by
    rw [smulMet_apply, Slf.pathMet_add_const]
  rw [e]
  refine ag_pathMet ψ fun x hx => ?_
  have h1 := cut_eq hκ (dep v) h (hV x hx)
  have h2 : ∀ (g : Distribution d) (s : ℝ), mollifiedField κ (dep v) (addConst g (-s)) x = mollifiedField κ (dep v) g x + -s := fun g s => mollify_addConst κ (dep v) g (-s) x
  rw [h2, h2] at h1
  change mollifiedField κ (dep v) g x - _ = mollifiedField κ (dep v) g' x - _ + (s - s')
  linarith

end

/-- change of the unit: `F_g/s(c' + t) = F_{g'}/s(c')` if `F_g = e^{ψt} F_{g'}` -/
theorem ag_unit {V : Set (Space d)} {F F' : ExtMetric (Space d)} {u u' k r : PosReal} {z : Space d} (h : Ag (affE r z '' V) F (smulMet k F')) (hu : u = u' * k) : Ag V (affMet u'⁻¹ r z F') (affMet u⁻¹ r z F) := by
  have h1 := ag_aff u⁻¹ r z h
  rw [Nor.affMet_smulMet, hu] at h1
  rw [hu]
  have e : (u' * k)⁻¹ * k = u'⁻¹ := by rw [mul_inv, inv_mul_cancel_right]
  rw [e] at h1
  exact h1.symm

theorem uD_add (ψ q : ℝ) (j : ℕ) (c t : ℝ) : uD ψ q j (c + t) = uD ψ q j c * ⟨Real.exp (ψ * t), Real.exp_pos _⟩ := Subtype.ext (by
  change _ * Real.exp _ = _ * Real.exp _ * Real.exp _
  rw [mul_add, Real.exp_add, mul_assoc])

theorem uT_add (ψ : ℝ) {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (v : ℝ) (j : ℕ) (c t : ℝ) : uT ψ a v j (c + t) = uT ψ a v j c * ⟨Real.exp (ψ * t), Real.exp_pos _⟩ := Subtype.ext (by
  have h1 := ha (dep (v - j))
  have h2 := ha (dep v)
  have h3 : (0 : ℝ) < rad j := (rad j).2
  change (uT ψ a v j (c + t) : ℝ) = (uT ψ a v j c : ℝ) * Real.exp _
  rw [uT, uT, coe_toPos (by positivity), coe_toPos (by positivity), mul_add, Real.exp_add]; ring)

/-! ### The event -/

theorem isOpen_lshl (z : Space d) (s t : ℝ) : IsOpen (Mnh.lshl z s t) := (HigherDimLFPP.DGZ.isOpen_obox _ _).sdiff (isCompact_cbox _ _).isClosed

/-- the open shell of the event, as an open set -/
def shU (z : Space d) (j : ℕ) : Opens (Space d) := ⟨Mnh.lshl z (1 / 8 * rad j) (80 * rad j), isOpen_lshl _ _ _⟩

/-- points of the shell of the tests at the level `j` have their `r/16`-neighbourhood in the shell of the event -/
theorem shell_room {z : Space d} {j : ℕ} {t : ℝ} (ht : t ≤ rad j / 16) : ∀ x ∈ affE (rad j) z '' shell d, cbox x t ⊆ shU z j := by
  rintro _ ⟨x, hx, rfl⟩ y hy
  have hr : (0 : ℝ) < rad j := (rad j).2
  have h1 : ∀ i, affE (rad j) z x i - z i = rad j * x i := fun i => by rw [affE_coord]; ring
  refine ⟨fun i => ?_, fun h => hx.2 fun i => ?_⟩
  · have h2 := abs_add_le (y i - affE (rad j) z x i) (affE (rad j) z x i - z i)
    rw [sub_add_sub_cancel, h1, abs_mul, abs_of_pos hr] at h2
    have h3 := hx.1 i
    rw [PiLp.zero_apply, sub_zero] at h3
    have h4 := mul_lt_mul_of_pos_left h3 hr
    linarith [hy i]
  · have h2 := abs_add_le (affE (rad j) z x i - y i) (y i - z i)
    rw [sub_add_sub_cancel, h1, abs_mul, abs_of_pos hr, abs_sub_comm (affE (rad j) z x i)] at h2
    have h3 := h i
    rw [PiLp.zero_apply, sub_zero]
    refine le_of_mul_le_mul_left ?_ hr
    linarith [hy i]

/-- **The local event.** -/
theorem core [NeZero d] (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P)
    {κ : Mollifier d} {ρ₀ : ℝ} (hκ : tsupport κ.1 ⊆ Metric.closedBall 0 ρ₀) {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) {v : ℝ} {j : ℕ} (z : Space d) (hv : ρ₀ * (dep v).1 ≤ rad j / 16)
    {Q : ExtMetric (Space d) → ExtMetric (Space d) → Prop} (hQ : ∀ {F F' G G'}, Ag (shell d) F F' → Ag (shell d) G G' → Q F G → Q F' G')
    {A : Set (Distribution d)} (hA : MeasurableSet A) (hAQ : ∀ g ∈ A, Q (D g).toExtMetric (pathMet ψ (fld ψ a κ (v - j) g))) :
    ∃ E : Set Ω, Mnh.IsLoc P h (Mnh.lshl z (1 / 8 * rad j) (80 * rad j)) E ∧ normLGFLaw d A ≤ P E ∧
      ∀ ω ∈ E, ∃ c : ℝ, Q (lvl ψ q a v (D (h ω)).toExtMetric (pathMet ψ (fld ψ a κ v (h ω))) z j c).1 (lvl ψ q a v (D (h ω)).toExtMetric (pathMet ψ (fld ψ a κ v (h ω))) z j c).2 := by
  obtain ⟨hμ, hid, -⟩ := HigherDimLQGMetric.normLGFLaw_spec d hd
  set μ := normLGFLaw d with hμd
  have hr : (0 : ℝ) < rad j := (rad j).2
  -- the test function
  have hx₀ : affE (rad j) z (WithLp.toLp 2 fun _ => 1) ∈ shU z j := by
    have h1 : ∀ i, affE (rad j) z (WithLp.toLp 2 fun _ => 1) i - z i = rad j := fun i => by rw [affE_coord]; simp
    refine ⟨fun i => ?_, fun h => ?_⟩
    · rw [h1, abs_of_pos hr]; linarith
    · have h2 := h ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
      rw [h1, abs_of_pos hr] at h2; linarith
  obtain ⟨χ, hχ, hχ1⟩ := exists_test hx₀
  have hs : Measurable fun g : Distribution d => -(g χ) := (HigherDimLQGMetric.measurable_distOn_apply χ).neg
  -- the zoom
  obtain ⟨W', hW', hlev⟩ := Slf.exists_level hd μ (World.field id hid) z j
  match W', hW' with
  | .noise _ _ _ _, h => exact absurd h (by simp [World.ker])
  | .field h' hh', _ =>
  have hlev := hlev ψ q D hD (some κ) ρ₀ hκ a ha v (Or.inl rfl)
  obtain ⟨X, hX, hXdet⟩ := det μ hD hid hs (shU z j)
  have hcst := ae_const μ hD hid
  obtain ⟨X₀, hX₀, hX₀m, hX₀μ⟩ : ∃ X₀ : Set (Distribution d), (∀ g ∈ X₀, addConst g (-(g χ)) ∈ X ∧ (∀ (c : ℝ) (x y : Space d), D (addConst g c) (x, y) = ENNReal.ofReal (Real.exp (ψ * c)) * D g (x, y)) ∧
      lvl ψ q a v (D g).toExtMetric (pathMet ψ (fld ψ a κ v g)) z j (sphereAvg g (rad j) z) = ((D (h' g)).toExtMetric, pathMet ψ (fld ψ a κ (v - j) (h' g)))) ∧ MeasurableSet X₀ ∧ μ X₀ᶜ = 0 := by
    have H := hX.and (hcst.and hlev)
    obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 H)
    refine ⟨Nᶜ, fun g hg => ?_, hNm.compl, by rwa [compl_compl]⟩
    by_contra h0
    exact hg (hN h0)
  -- the projection
  have hπ := measurable_rst (shU z j) χ
  have hA' : MeasurableSet (X₀ ∩ h' ⁻¹' A) := hX₀m.inter (hh'.1.measurable hA)
  have hB' := LQGMetric.UMeasurableSet.image hπ hA'
  obtain ⟨B, hBB', hBm, hBe⟩ := (hB'.nullMeasurableSet (μ.map (rst (shU z j) χ))).exists_measurable_subset_ae_eq
  have hmap := ST.map_eq_normLGFLaw hd hh
  have hP0 : P (h ⁻¹' X₀)ᶜ = 0 := by rw [← preimage_compl, ← Measure.map_apply hh.1.measurable hX₀m.compl, hmap]; exact hX₀μ
  refine ⟨h ⁻¹' (rst (shU z j) χ ⁻¹' B) ∩ h ⁻¹' X₀, ⟨_, rst_local hχ hχ1 h hBm, ?_⟩, ?_, ?_⟩
  · exact inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 hP0)
  · have h1 : P (h ⁻¹' (rst (shU z j) χ ⁻¹' B) ∩ h ⁻¹' X₀) = P (h ⁻¹' (rst (shU z j) χ ⁻¹' B)) := measure_congr (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 hP0))
    rw [h1, ← Measure.map_apply hh.1.measurable (hπ hBm), hmap, ← hμd, ← Measure.map_apply hπ hBm, measure_congr hBe]
    calc μ A = μ (h' ⁻¹' A) := by rw [← Measure.map_apply hh'.1.measurable hA, ST.map_eq_normLGFLaw hd hh']
      _ = μ (X₀ ∩ h' ⁻¹' A) := (measure_congr (by rw [inter_comm]; exact inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 hX₀μ))).symm
      _ ≤ μ (rst (shU z j) χ ⁻¹' (rst (shU z j) χ '' (X₀ ∩ h' ⁻¹' A))) := measure_mono (subset_preimage_image _ _)
      _ ≤ _ := Measure.le_map_apply hπ.aemeasurable _
  · rintro ω ⟨hωB, hω0⟩
    obtain ⟨g', ⟨hg'0, hg'A⟩, he⟩ := hBB' hωB
    obtain ⟨h1, h2, -⟩ := hX₀ _ hω0
    obtain ⟨h1', h2', h3'⟩ := hX₀ _ hg'0
    have hsub : affE (rad j) z '' shell d ⊆ shU z j := fun x hx => shell_room (t := 0) (by positivity) x hx fun i => by simp
    refine ⟨sphereAvg g' (rad j) z + (h ω χ - g' χ), ?_⟩
    have hq := hAQ _ hg'A
    have e1 := congrArg Prod.fst h3'
    have e2 := congrArg Prod.snd h3'
    change _ = (D (h' g')).toExtMetric at e1
    change _ = pathMet ψ (fld ψ a κ (v - j) (h' g')) at e2
    rw [← e1, ← e2] at hq
    refine hQ ?_ ?_ hq
    · exact ag_unit ((ag_metric h2 h2' (hXdet _ h1 _ h1' he.symm)).mono hsub) (uD_add _ _ _ _ _)
    · exact ag_unit (ag_cut hκ (shell_room hv) he.symm) (uT_add _ ha _ _ _ _)

end AlmostSureLFPP.Evf
