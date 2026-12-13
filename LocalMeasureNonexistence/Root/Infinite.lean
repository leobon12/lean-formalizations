import LocalMeasureNonexistence.Root.PuncMassPlug
import LocalMeasureNonexistence.Cone.Centre
import LocalMeasureNonexistence.Shell.ScaleSystemPlug

/-!
# Packet XINF: the positive case gives infinite mass on every nonempty open set (LM §5.2, Route R′)

LM: `source/higher-dimensional-local-measure-nonexistence.txt` §5.2, l. 489–516: the rooted field has infinite mass on
every open `V` for a.e. root `z ∈ V` (`LM:thm1.2#rooted-infinite`, l. 490–496), the Palm identity applied to
`F(h, z) = 1{m^{ℝ^d}_h(V) < ∞}` (`LM:eq23`, (23), l. 498–508), full support and a countable basis
(`LM:thm1.2#X-infinite`, l. 509–516). Route R′ of `blueprint/LM-B.md` (B5.9–B5.13) under the contract GCR C6 of
`planning/PACKETS-LM.md` §5.2: `X ↦ ĥ` on `hatP d`, `G_z = X + QK(· − z) ↦ rootField Q z`, `µ_Q ↦ canonGMC Q h̄`, Lebesgue
intensity `dz ↦ w_Q(z) dz` (`gmcWeight`).

Headline `hat_inf_of_not_zero` copied byte-for-byte from the normative probe `planning/drafts/PLAN-LM/Probe.lean`
(l. 443–448). All predecessors are used through their landed theorems: SH-COC `Shell.exists_scaleSystem`
(`Shell/ScaleSystemPlug.lean`), CENTRE `Cone.ae_psi_punc_infinite`, ROOTLAW `map_rootField_punc_ac`, ROOTMASS
`ae_rooted_mass_eq` (`Root/PuncMassPlug.lean`), LOCEV `ae_ae_rooted_mem_locEvent`, PALM `palm_hat_setLIntegral`,
`ae_canonGMC_pos`, ADM `ae_assignment_mem_of_map_ac`, `exists_ratBall_cover`, `isAdmissible_hat`.

Proof.
* (17′) (B5.9): the scale system and CENTRE give `m^{B*(z,r)}(Ψ_z|) (B*(z,r)) = ∞` a.s. for the translated field `Ψ_z`;
  ROOTLAW's `map_rootField_punc_ac` (`Law(rooted|) ≪ Law(Ψ_z|)`) and ADM's law transfer move it to the rooted field.
* rooted-infinite (B5.11): for a.e. `z` the rooted field lies in `E` a.s. (LOCEV (21)); for `z ∈ V` pick `B(z,r) ⊆ V`; on
  `E`, ROOTMASS (22) identifies the global mass of `B(z,r)∖{z}` with the punctured-ball total mass, which is `∞`.
* (23) (B5.12): PALM's `palm_hat_setLIntegral` with `F(p, z) = 1{m^{ℝ^d}_{ĥ(p)}(V) < ∞}` (fixed domain `ℝ^d`).
* X-infinite (B5.12–B5.13): the right side of (23) is `0`, so `µ(V) 1{…} = 0` a.s.; `µ(V) > 0` a.s. (PALM
  `ae_canonGMC_pos`); then every nonempty open set contains a rational ball (ADM `exists_ratBall_cover`), countably many.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace LocalMeasureNonexistence.Root

variable {d : ℕ}

/-! ### (17′): infinite mass of the rooted field on every punctured ball at its root (B5.9) -/

/-- The translated field `Ψ_z(ω, c)` restricted to `W` is measurable in `(ω, c)` (for an LGF `H`). -/
theorem xinf_measurable_restrict_psiField (Q : ℝ) (z : Rd d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → DistRd d} (hH : IsWholeSpaceLGF H P) (W : TopologicalSpace.Opens (Rd d)) :
    Measurable fun p : Ω × ℝ => restrictTo W (psiField Q z H p) := by
  have hmeasH : Measurable fun p : Ω × ℝ => addConst (affineComp 1 (-z) (H p.1)) p.2 :=
    ((hH.affineComp one_pos (-z)).measurable.comp measurable_fst).addConst measurable_snd
  exact (measurable_restrictTo W).comp ((rootLaw_measurable_add_right _).comp hmeasH)

/-- (17′) from the translated field: if `Ψ_z` (built on any LGF `H`) has infinite mass on `B(z,r)∖{z}` a.s., so has the
rooted reference field (ROOTLAW `map_rootField_punc_ac`, ADM `ae_assignment_mem_of_map_ac`). -/
theorem xinf_ae_rooted_punc_infinite_of_psi (hd : 2 ≤ d) (Q : ℝ) (m : Assignment d) (hm : ∀ U, Measurable (m U))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (H : Ω → DistRd d)
    (hH : IsWholeSpaceLGF H P) (z : Rd d) (r : ℝ) (hr : 0 < r)
    (hpsi : ∀ᵐ p ∂(P.prod (gaussianReal 0 1)),
      m (puncBall hd z r hr) (restrictTo (puncBall hd z r hr).1 (psiField Q z H p)) univ = ∞) :
    ∀ᵐ p ∂(hatP d), m (puncBall hd z r hr) (restrictTo (puncBall hd z r hr).1 (rootField Q z p)) univ = ∞ := by
  have hrootm : Measurable fun p : DistRd d × ℝ => restrictTo (puncBall hd z r hr).1 (rootField Q z p) :=
    (measurable_restrictTo _).comp (measurable_rootField hd Q z)
  exact Adm.ae_assignment_mem_of_map_ac (S := {ν | ν univ = ∞}) m (puncBall hd z r hr) (hm _)
    hrootm.aemeasurable (xinf_measurable_restrict_psiField Q z hH _).aemeasurable
    (map_rootField_punc_ac hd Q P H hH z r hr)
    (measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const) hpsi

/-- **(17′) for the rooted field** (B5.9; LM l. 493–496 "(17) on a punctured ball"): in the positive case, for every root
`z` and radius `r > 0`, the rooted reference field has infinite total mass on `B(z,r)∖{z}` a.s. (SH-COC's scale system,
CENTRE on it, ROOTLAW's law comparison). -/
theorem ae_rooted_punc_infinite
    (hd : 2 ≤ d) (Q : ℝ) (m : Assignment d) (hm : ∀ U, Measurable (m U)) (hloc : IsLocal hd m)
    (hcov : IsCovariant hd Q m)
    (hpos : ¬ ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) = 0)
    (z : Rd d) (r : ℝ) (hr : 0 < r) :
    ∀ᵐ p ∂(hatP d), m (puncBall hd z r hr) (restrictTo (puncBall hd z r hr).1 (rootField Q z p)) univ = ∞ := by
  obtain ⟨E, _, μ, _, Z, H, hZ, hZlaw, hH, hcoc⟩ := Shell.exists_scaleSystem hd
  exact xinf_ae_rooted_punc_infinite_of_psi hd Q m hm _ H hH z r hr
    (Cone.ae_psi_punc_infinite hd Q m hm hloc hcov μ Z hZ hZlaw H hH hcoc hpos z r hr)

/-! ### `LM:thm1.2#rooted-infinite` (B5.11) -/

/-- From (17′): for Lebesgue-a.e. root `z ∈ V` (`V` open), the rooted field gives `V` infinite mass a.s. (LOCEV (21),
ROOTMASS (22), monotonicity). -/
theorem xinf_ae_rooted_open_infinite (hd : 2 ≤ d) {Q : ℝ} (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d))
    (m : Assignment d) (hm : ∀ U, Measurable (m U)) (hloc : IsLocal hd m)
    (h17 : ∀ (z : Rd d) (r : ℝ) (hr : 0 < r), ∀ᵐ p ∂(hatP d),
      m (puncBall hd z r hr) (restrictTo (puncBall hd z r hr).1 (rootField Q z p)) univ = ∞)
    {V : Set (Rd d)} (hV : IsOpen V) :
    ∀ᵐ z ∂(volume : Measure (Rd d)), z ∈ V → ∀ᵐ p ∂(hatP d),
      m (univD d) (restrictTo (univD d).1 (rootField Q z p)) (Subtype.val ⁻¹' V) = ∞ := by
  filter_upwards [ae_ae_rooted_mem_locEvent hd hQ hQd m hm hloc] with z hzE hzV
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV z hzV
  filter_upwards [hzE, h17 z r hr, ae_rooted_mass_eq hd Q m hm hloc z r hr] with p hpE hp17 hpeq
  refine top_unique ?_
  calc ∞ = m (puncBall hd z r hr) (restrictTo (puncBall hd z r hr).1 (rootField Q z p)) univ := hp17.symm
    _ = m (univD d) (restrictTo (univD d).1 (rootField Q z p)) (Subtype.val ⁻¹' (Metric.ball z r \ {z})) :=
        (hpeq hpE).symm
    _ ≤ _ := measure_mono (preimage_mono (sdiff_subset.trans hball))

/-! ### (23) and `LM:thm1.2#X-infinite` for one open set (B5.12) -/

/-- The event `{m^{ℝ^d}_g(V) < ∞}` of distributions is measurable (fixed domain `ℝ^d`, fixed `V`). -/
theorem xinf_measurableSet_finite (m : Assignment d) (hm : ∀ U, Measurable (m U)) {V : Set (Rd d)}
    (hV : MeasurableSet V) :
    MeasurableSet {g : DistRd d | m (univD d) (restrictTo (univD d).1 g) (Subtype.val ⁻¹' V) < ∞} :=
  measurableSet_lt (measurable_assignment_restrictTo_apply m (univD d) (hm _) (measurable_subtype_coe hV))
    measurable_const

/-- (23) in Route R′ form, from the a.e.-root statement `hroot`. -/
theorem xinf_eq23 (hd : 2 ≤ d) {Q : ℝ} (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d))
    (m : Assignment d) (hm : ∀ U, Measurable (m U)) {V : Set (Rd d)} (hV : IsOpen V)
    (hroot : ∀ᵐ z ∂(volume : Measure (Rd d)), z ∈ V → ∀ᵐ p ∂(hatP d),
      m (univD d) (restrictTo (univD d).1 (rootField Q z p)) (Subtype.val ⁻¹' V) = ∞) :
    ∫⁻ p, LBMHigherDim.canonGMC Q p.1 V *
        {p : DistRd d × ℝ | m (univD d) (restrictTo (univD d).1 (hatField p)) (Subtype.val ⁻¹' V) < ∞}.indicator 1 p
          ∂(hatP d) =
      ∫⁻ z in V, ENNReal.ofReal (LBMHigherDim.gmcWeight d Q z) *
        (hatP d) {p | m (univD d) (restrictTo (univD d).1 (rootField Q z p)) (Subtype.val ⁻¹' V) < ∞} ∧
    ∫⁻ z in V, ENNReal.ofReal (LBMHigherDim.gmcWeight d Q z) *
        (hatP d) {p | m (univD d) (restrictTo (univD d).1 (rootField Q z p)) (Subtype.val ⁻¹' V) < ∞} = 0 := by
  have := isProbabilityMeasure_hatP hd
  set S : Set (DistRd d) := {g | m (univD d) (restrictTo (univD d).1 g) (Subtype.val ⁻¹' V) < ∞} with hS
  have hSm : MeasurableSet S := xinf_measurableSet_finite m hm hV.measurableSet
  set F : (DistRd d × ℝ) × Rd d → ℝ≥0∞ := fun q => S.indicator 1 (hatField q.1) with hF
  have hFm : Measurable F := (measurable_one.indicator hSm).comp (Adm.measurable_hatField.comp measurable_fst)
  have palm := palm_hat_setLIntegral hd hQ hQd hFm hV.measurableSet
  -- the left side
  have hL : ∀ p : DistRd d × ℝ, ∫⁻ z in V, F (p, z) ∂(LBMHigherDim.canonGMC Q p.1) =
      LBMHigherDim.canonGMC Q p.1 V * {p : DistRd d × ℝ | hatField p ∈ S}.indicator 1 p := by
    intro p
    show ∫⁻ _ in V, S.indicator 1 (hatField p) ∂(LBMHigherDim.canonGMC Q p.1) = _
    rw [setLIntegral_const, mul_comm]
    by_cases hp : hatField p ∈ S
    · simp [hp]
    · simp [hp]
  -- the right side
  have hR : ∀ z : Rd d, ∫⁻ p, F ((p.1 + GMCTilings.Normalizer.insF Q z, p.2), z) ∂(hatP d) =
      (hatP d) {p | rootField Q z p ∈ S} := by
    intro z
    have e : (fun p : DistRd d × ℝ => F ((p.1 + GMCTilings.Normalizer.insF Q z, p.2), z)) =
        (rootField Q z ⁻¹' S).indicator 1 := by
      funext p
      simp only [hF, hatField_shift_eq_rootField]
      rfl
    rw [e, lintegral_indicator_one ((measurable_rootField hd Q z) hSm)]
    rfl
  simp_rw [hL, hR] at palm
  refine ⟨palm, ?_⟩
  refine (setLIntegral_congr_fun_ae (g := fun _ => 0) hV.measurableSet ?_).trans lintegral_zero
  filter_upwards [hroot] with z hz hzV
  have h0 : (hatP d) {p | rootField Q z p ∈ S} = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hz hzV] with p hp
    simp [hS, hp]
  show _ * (hatP d) {p | rootField Q z p ∈ S} = 0
  rw [h0, mul_zero]

/-- `LM:thm1.2#X-infinite` for one nonempty open `V`, from the a.e.-root statement: `P[m^{ℝ^d}_ĥ(V) = ∞] = 1` ((23) and
full support of `canonGMC Q h̄`). -/
theorem xinf_ae_hat_open_infinite (hd : 2 ≤ d) {Q : ℝ} (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d))
    (m : Assignment d) (hm : ∀ U, Measurable (m U)) {V : Set (Rd d)} (hV : IsOpen V) (hne : V.Nonempty)
    (hroot : ∀ᵐ z ∂(volume : Measure (Rd d)), z ∈ V → ∀ᵐ p ∂(hatP d),
      m (univD d) (restrictTo (univD d).1 (rootField Q z p)) (Subtype.val ⁻¹' V) = ∞) :
    ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) (Subtype.val ⁻¹' V) = ∞ := by
  obtain ⟨h23a, h23b⟩ := xinf_eq23 hd hQ hQd m hm hV hroot
  rw [h23b] at h23a
  set T : Set (DistRd d × ℝ) :=
    {p | m (univD d) (restrictTo (univD d).1 (hatField p)) (Subtype.val ⁻¹' V) < ∞} with hT
  have hTm : MeasurableSet T := (xinf_measurableSet_finite m hm hV.measurableSet).preimage Adm.measurable_hatField
  have hmeas : Measurable fun p : DistRd d × ℝ => LBMHigherDim.canonGMC Q p.1 V * T.indicator 1 p :=
    ((Measure.measurable_coe hV.measurableSet).comp ((LBMHigherDim.measurable_canonGMC' Q).comp measurable_fst)).mul
      (measurable_one.indicator hTm)
  have hz := (lintegral_eq_zero_iff hmeas).1 h23a
  filter_upwards [hz, ae_canonGMC_pos hd hQ hQd] with p hp hpos
  have hpos' := hpos V hV hne
  have hind : T.indicator (1 : DistRd d × ℝ → ℝ≥0∞) p = 0 := by
    have h := hp
    simp only [Pi.zero_apply] at h
    rcases mul_eq_zero.1 h with h1 | h1
    · exact absurd h1 hpos'.ne'
    · exact h1
  have hpT : p ∉ T := by
    intro hpT
    simp [hpT] at hind
  simpa [hT, not_lt, top_le_iff] using hpT

/-! ### The countable basis (B5.13) and the headline -/

/-- From the a.e.-root statement for every open set: `ĥ` a.s. gives infinite mass to every nonempty open subset of `ℝ^d`
(rational balls, one null set). -/
theorem xinf_hat_inf_of_rooted (hd : 2 ≤ d) {Q : ℝ} (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d))
    (m : Assignment d) (hm : ∀ U, Measurable (m U))
    (hroot : ∀ V : Set (Rd d), IsOpen V → ∀ᵐ z ∂(volume : Measure (Rd d)), z ∈ V → ∀ᵐ p ∂(hatP d),
      m (univD d) (restrictTo (univD d).1 (rootField Q z p)) (Subtype.val ⁻¹' V) = ∞) :
    ∀ᵐ p ∂(hatP d), ∀ O : Set (univD d).1, IsOpen O → O.Nonempty →
      m (univD d) (restrictTo (univD d).1 (hatField p)) O = ∞ := by
  have hall : ∀ᵐ p ∂(hatP d), ∀ k : ℕ × ℕ, m (univD d) (restrictTo (univD d).1 (hatField p))
      (Subtype.val ⁻¹' ((ratBallD d k.1 k.2).1 : Set (Rd d))) = ∞ := by
    refine ae_all_iff.2 fun k => ?_
    have hne : ((ratBallD d k.1 k.2).1 : Set (Rd d)).Nonempty := Metric.nonempty_ball.2 (by positivity)
    exact xinf_ae_hat_open_infinite hd hQ hQd m hm (ratBallD d k.1 k.2).1.isOpen hne
      (hroot _ (ratBallD d k.1 k.2).1.isOpen)
  filter_upwards [hall] with p hp O hO hne
  obtain ⟨O', hO', hpre⟩ := isOpen_induced_iff.1 hO
  obtain ⟨x, hx⟩ := hne
  have hxO' : (x : Rd d) ∈ O' := by
    rw [← hpre] at hx
    exact hx
  obtain ⟨i, j, -, -, hBO, -⟩ :=
    Adm.exists_ratBall_cover hd (Adm.isAdmissible_hat hd (univD d)) x.2 hO' hxO'
  refine top_unique ((hp (i, j)).symm.le.trans (measure_mono ?_))
  rw [← hpre]
  exact preimage_mono hBO

/-- XINF (`LM:thm1.2#rooted-infinite`, `LM:eq23`, `LM:thm1.2#X-infinite`): in the positive case, `ĥ` a.s. gives
infinite mass to every nonempty open set. -/
theorem hat_inf_of_not_zero (hd : 2 ≤ d) (Q : ℝ) (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d)) (m : Assignment d)
    (hm : ∀ U, Measurable (m U)) (hloc : IsLocal hd m) (hcov : IsCovariant hd Q m)
    (hpos : ¬ ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) = 0) :
    ∀ᵐ p ∂(hatP d), ∀ O : Set (univD d).1, IsOpen O → O.Nonempty →
      m (univD d) (restrictTo (univD d).1 (hatField p)) O = ∞ := by
  exact xinf_hat_inf_of_rooted hd hQ hQd m hm fun _ hV =>
    xinf_ae_rooted_open_infinite hd hQ hQd m hm hloc (ae_rooted_punc_infinite hd Q m hm hloc hcov hpos) hV

/-! ### The graph nodes closed by XINF (Route R′ under contract GCR C6) -/

/-- Graph node `LM:thm1.2#rooted-infinite` (contract `lm.thm1.2#rooted-infinite` v1; LM l. 490–496), route R′ (GCR B3, C6:
`G_z = X + QK(·−z) ↦ rootField Q z` on `hatP d`): in the positive case, for every open `V` (the source takes `V` bounded and
nonempty; neither is needed), for Lebesgue-a.e. `z ∈ V`, `m^{ℝ^d}_{G_z}(V) = ∞` almost surely. -/
theorem lm_thm12_rootedInfinite
    (hd : 2 ≤ d) (Q : ℝ) (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d)) (m : Assignment d)
    (hm : ∀ U, Measurable (m U)) (hloc : IsLocal hd m) (hcov : IsCovariant hd Q m)
    (hpos : ¬ ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) = 0)
    {V : Set (Rd d)} (hV : IsOpen V) :
    ∀ᵐ z ∂((volume : Measure (Rd d)).restrict V), ∀ᵐ p ∂(hatP d),
      m (univD d) (restrictTo (univD d).1 (rootField Q z p)) (Subtype.val ⁻¹' V) = ∞ :=
  (ae_restrict_iff' hV.measurableSet).2 <| xinf_ae_rooted_open_infinite hd hQ hQd m hm hloc
    (ae_rooted_punc_infinite hd Q m hm hloc hcov hpos) hV

/-- Graph node `LM:eq23` (contract `lm.eq23` v1; LM (23), l. 498–508), route R′ (GCR C6: `µ_Q ↦ canonGMC Q h̄`, `dz ↦ w_Q(z) dz`,
`X ↦ ĥ`, `X + QK(·−z) ↦ rootField Q z`): for every open `V`,
`E[µ(V) 1{m^{ℝ^d}_ĥ(V) < ∞}] = ∫_V w_Q(z) P[m^{ℝ^d}_{G_z}(V) < ∞] dz = 0` (the source takes `V` bounded and nonempty;
neither is needed). -/
theorem lm_eq23
    (hd : 2 ≤ d) (Q : ℝ) (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d)) (m : Assignment d)
    (hm : ∀ U, Measurable (m U)) (hloc : IsLocal hd m) (hcov : IsCovariant hd Q m)
    (hpos : ¬ ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) = 0)
    {V : Set (Rd d)} (hV : IsOpen V) :
    ∫⁻ p, LBMHigherDim.canonGMC Q p.1 V *
        {p : DistRd d × ℝ | m (univD d) (restrictTo (univD d).1 (hatField p)) (Subtype.val ⁻¹' V) < ∞}.indicator 1 p
          ∂(hatP d) =
      ∫⁻ z in V, ENNReal.ofReal (LBMHigherDim.gmcWeight d Q z) *
        (hatP d) {p | m (univD d) (restrictTo (univD d).1 (rootField Q z p)) (Subtype.val ⁻¹' V) < ∞} ∧
    ∫⁻ z in V, ENNReal.ofReal (LBMHigherDim.gmcWeight d Q z) *
        (hatP d) {p | m (univD d) (restrictTo (univD d).1 (rootField Q z p)) (Subtype.val ⁻¹' V) < ∞} = 0 :=
  xinf_eq23 hd hQ hQd m hm hV <| xinf_ae_rooted_open_infinite hd hQ hQd m hm hloc
    (ae_rooted_punc_infinite hd Q m hm hloc hcov hpos) hV

/-- Graph node `LM:thm1.2#X-infinite` (contract `lm.thm1.2#X-infinite` v1; LM l. 509–516), route R′ (GCR B1, C6: `X ↦ ĥ`):
in the positive case `P[m^{ℝ^d}_ĥ(V) = ∞] = 1` for every nonempty open `V` (bounded not needed), and almost surely
`m^{ℝ^d}_ĥ(O) = ∞` for every nonempty open `O ⊆ ℝ^d` at once (the second conjunct is the XINF headline). -/
theorem lm_thm12_XInfinite
    (hd : 2 ≤ d) (Q : ℝ) (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d)) (m : Assignment d)
    (hm : ∀ U, Measurable (m U)) (hloc : IsLocal hd m) (hcov : IsCovariant hd Q m)
    (hpos : ¬ ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) = 0)
 :
    (∀ V : Set (Rd d), IsOpen V → V.Nonempty →
      ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) (Subtype.val ⁻¹' V) = ∞) ∧
    ∀ᵐ p ∂(hatP d), ∀ O : Set (univD d).1, IsOpen O → O.Nonempty →
      m (univD d) (restrictTo (univD d).1 (hatField p)) O = ∞ :=
  ⟨fun _ hV hne => xinf_ae_hat_open_infinite hd hQ hQd m hm hV hne <| xinf_ae_rooted_open_infinite hd hQ hQd m hm hloc
      (ae_rooted_punc_infinite hd Q m hm hloc hcov hpos) hV,
    hat_inf_of_not_zero hd Q hQ hQd m hm hloc hcov hpos⟩

end LocalMeasureNonexistence.Root
