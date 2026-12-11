import PositiveQMetric.S18.AssemblyActivity
import PositiveQMetric.S14.Geometry

/-!
# The activity event of an output: null-measurability and constant invariance

`s18ActEvent`: at least `n` labels `j ∈ Z` are (rationally) active — S17's rational
active-interval test for the **unweighted** rules at the base field `g − F_Z`, along the
base path `Sel(pin(g − F_Z))`, in the label's activity region `U j`, with threshold
`b · u(g − F_Z)` (unit at the base field) and ratio `c₁`. At the shifted field `h + F_Z`
the base field is `h` and the base path is the common path: activity is a property of the
labels along the common path, independent of the output (SV-18.21's active labels).

* `s18_actEvent_nullMeasurable`: null-measurable for every finite law (S17's Borel
  rational activity, A.2 for Borel rules, the A.8 selector);
* `i11_actEvent_hinv`: almost surely, adding a constant to the shifted field does not change
  membership (common Weyl factor of both rules and the unit, `rationalActive_scale_iff`;
  pinning of the base path).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

open Classical in
/-- The activity event of an output. -/
def s18ActEvent (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {α : Type*} (U : α → Set (Space p.d))
    (Z : Finset α) (F : C(Space p.d, ℝ)) (u : Distribution p.d → ℝ) (b c1 : ℝ) (n : ℕ) :
    Set (Distribution p.d) :=
  {g | n ≤ (Z.filter fun j => S17.RationalActiveInterval (D (addFun g (-F))).toExtMetric
      (E (addFun g (-F))).toExtMetric (fun _ => 1) (U j) (b * u (addFun g (-F))) c1
      (Set.IccExtend zero_le_one (s18BasePath Sel F g))).card}

open Classical in
/-- **The activity event is null-measurable** for every finite law. -/
theorem s18_actEvent_nullMeasurable (p : Parameters) {D E : Rule p} (hD : BorelRule D)
    (hE : BorelRule E) (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (hSel : letI : MeasurableSpace C(unitInterval, Space p.d) := borel _
      ∀ μ : Measure (Distribution p.d), IsFiniteMeasure μ → NullMeasurable Sel μ)
    {α : Type*} (U : α → Set (Space p.d)) (hU : ∀ j, IsOpen (U j))
    (hUb : ∀ j, Bornology.IsBounded (U j)) (Z : Finset α) (F : C(Space p.d, ℝ))
    {u : Distribution p.d → ℝ} (hu : Measurable u) (b c1 : ℝ) (n : ℕ)
    (μ : Measure (Distribution p.d)) [IsFiniteMeasure μ] :
    NullMeasurableSet (s18ActEvent p D E Sel U Z F u b c1 n) μ := by
  letI : MeasurableSpace C(unitInterval, Space p.d) := borel _
  haveI : BorelSpace C(unitInterval, Space p.d) := ⟨rfl⟩
  haveI : PolishSpace C(unitInterval, Space p.d) :=
    LQGMetric.polishSpace_continuousMap unitInterval (Space p.d)
  set φ : Distribution p.d → Distribution p.d := fun g => s18Pin (addFun g (-F)) with hφ
  have hφm : Measurable φ := s18_measurable_pin.comp (measurable_addFun_left (-F))
  have hbase : AEMeasurable (fun g => s18BasePath Sel F g) μ :=
    (hSel (μ.map φ) inferInstance).aemeasurable.comp_measurable hφm
  have hψ : AEMeasurable (fun g => (addFun g (-F), s18BasePath Sel F g)) μ :=
    (measurable_addFun_left (-F)).aemeasurable.prodMk hbase
  -- the per-label activity sets
  let Sj : α → Set (Distribution p.d) := fun j =>
    (fun g => (addFun g (-F), s18BasePath Sel F g)) ⁻¹'
      {z : Distribution p.d × C(unitInterval, Space p.d) |
        S17.RationalActiveInterval (D z.1).toExtMetric (E z.1).toExtMetric (fun _ => 1) (U j)
          (b * u z.1) c1 (Set.IccExtend zero_le_one z.2)}
  have hSj : ∀ j, NullMeasurableSet (Sj j) μ := fun j =>
    hψ.nullMeasurable (s18_measurableSet_rationalActive_unit hD hE (hU j) (hUb j) b c1 hu)
  have hset : s18ActEvent p D E Sel U Z F u b c1 n =
      ⋃ T ∈ (Z.powerset.filter fun T => n ≤ T.card : Set (Finset α)), ⋂ j ∈ (T : Set α), Sj j := by
    ext g
    simp only [s18ActEvent, mem_ofPred_eq, mem_iUnion, mem_iInter, Finset.coe_filter,
      Finset.mem_powerset, exists_prop]
    constructor
    · intro hg
      refine ⟨Z.filter fun j => S17.RationalActiveInterval (D (addFun g (-F))).toExtMetric
        (E (addFun g (-F))).toExtMetric (fun _ => 1) (U j) (b * u (addFun g (-F))) c1
        (Set.IccExtend zero_le_one (s18BasePath Sel F g)), ⟨Finset.filter_subset _ _, hg⟩, ?_⟩
      intro j hj
      exact (Finset.mem_filter.mp hj).2
    · rintro ⟨T, ⟨hTZ, hTn⟩, hT⟩
      refine hTn.trans (Finset.card_le_card ?_)
      intro j hj
      exact Finset.mem_filter.mpr ⟨hTZ hj, hT j hj⟩
  rw [hset]
  refine NullMeasurableSet.biUnion (Finset.countable_toSet _) fun T _ => ?_
  exact NullMeasurableSet.biInter (Finset.countable_toSet _) fun j _ => hSj j

open Classical in
/-- **Constant invariance of the activity event** at the shifted fields, almost surely. -/
theorem i11_actEvent_hinv (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (Sel : Distribution p.d → C(unitInterval, Space p.d)) {α : Type*}
    (U : α → Set (Space p.d)) (Z : Finset α) (F : C(Space p.d, ℝ)) (c : ℝ → ℝ) {R : ℝ}
    (hR : 0 < R) (b c1 : ℝ) (n : ℕ) :
    ∀ᵐ h ∂i11Law p, ∀ c' : ℝ,
      addConst (addFun (id h) F) c' ∈
          s18ActEvent p D E Sel U Z F (fun g => i11RawUnit p c R 0 g) b c1 n ↔
        addFun (id h) F ∈ s18ActEvent p D E Sel U Z F (fun g => i11RawUnit p c R 0 g) b c1 n := by
  have hd1 : 1 ≤ p.d := by have := i11_two_le_dim p; omega
  have hh := i11_isNormalizedLGF_id p
  have hsph : ∀ᵐ h ∂i11Law p, ∃ a, Tendsto (sphereAvgSeq h 1 0) atTop (𝓝 a) :=
    hh.1.ae_exists_tendsto_sphereAvgSeq (i11_two_le_dim p) one_pos 0
  have hD0 := s18b2_preStrong_addConst_scale hDpre hh (0 : C(Space p.d, ℝ))
  have hE0 := s18b2_preStrong_addConst_scale hEpre hh (0 : C(Space p.d, ℝ))
  have hunit := s18b2_ae_unit_addConst (i11_two_le_dim p) hh (0 : C(Space p.d, ℝ)) (J := Unit)
    p.ξ.1 (fun _ => c R) (fun _ => R) (fun _ => 0) (fun _ => hR)
  filter_upwards [hsph, hD0, hE0, hunit] with h hs hDc hEc hu c'
  obtain ⟨a, ha⟩ := hs
  simp only [id]
  have hbasefield : addFun (addConst (addFun h F) c') (-F) = addConst h c' := by
    unfold addConst
    rw [addFun_addFun, addFun_addFun]
    congr 1
    abel
  have hbase0 : addFun (addFun h F) (-F) = h := addFun_neg h F
  have hpath : s18BasePath Sel F (addConst (addFun h F) c') = s18BasePath Sel F (addFun h F) := by
    refine s18_basePath_addConst hd1 Sel F (addFun h F) (a := a) ?_ c'
    rw [hbase0]; exact ha
  have hDs : (D (addConst h c')).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * c')) (Real.exp_pos _) := by
    have := hDc c'; rwa [addFun_zero] at this
  have hEs : (E (addConst h c')).toExtMetric =
      (E h).toExtMetric.scale (Real.exp (p.ξ.1 * c')) (Real.exp_pos _) := by
    have := hEc c'; rwa [addFun_zero] at this
  have hus : i11RawUnit p c R 0 (addConst h c') = Real.exp (p.ξ.1 * c') * i11RawUnit p c R 0 h := by
    have := hu c' ()
    simp only [addFun_zero, i11RawUnit] at this ⊢
    exact this
  simp only [s18ActEvent, mem_ofPred_eq]
  rw [hbasefield, hbase0, hpath, hDs, hEs, hus]
  have hfilt : ∀ j, S17.RationalActiveInterval
      ((D h).toExtMetric.scale (Real.exp (p.ξ.1 * c')) (Real.exp_pos _))
      ((E h).toExtMetric.scale (Real.exp (p.ξ.1 * c')) (Real.exp_pos _)) (fun _ => 1) (U j)
      (b * (Real.exp (p.ξ.1 * c') * i11RawUnit p c R 0 h)) c1
      (Set.IccExtend zero_le_one (s18BasePath Sel F (addFun h F))) ↔
    S17.RationalActiveInterval (D h).toExtMetric (E h).toExtMetric (fun _ => 1) (U j)
      (b * i11RawUnit p c R 0 h) c1 (Set.IccExtend zero_le_one (s18BasePath Sel F (addFun h F))) := by
    intro j
    rw [show b * (Real.exp (p.ξ.1 * c') * i11RawUnit p c R 0 h) =
      Real.exp (p.ξ.1 * c') * (b * i11RawUnit p c R 0 h) by ring]
    exact rationalActive_scale_iff _ _ (Real.exp_pos _) _ _ _ _
  rw [Finset.filter_congr fun j _ => hfilt j]

/-- **The full output event of canonical pairs** (SV-18.19): the base path visits every
positive support of `Z`, the constrained distance drops by `θ·u`, and at least `n` labels of
`Z` are active along the base path at the base field. -/
def i11FullOutputEvent (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {α : Type*} (f : α → Space p.d → ℝ)
    (U : α → Set (Space p.d)) (Z : Finset α) (F : C(Space p.d, ℝ)) (K : Set (Space p.d))
    (x y : K) (c : ℝ → ℝ) (R θ b c1 : ℝ) (n : ℕ) : Set (Distribution p.d) :=
  i11OutputEvent p D Sel f Z F K x y c R θ ∩
    s18ActEvent p D E Sel U Z F (fun g => i11RawUnit p c R 0 g) b c1 n

/-- **`hA` for the full output events.** -/
theorem i11_fullOutputEvent_hA (p : Parameters) {D E : Rule p} (hD : BorelRule D)
    (hE : BorelRule E) (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (hSel : letI : MeasurableSpace C(unitInterval, Space p.d) := borel _
      ∀ μ : Measure (Distribution p.d), IsFiniteMeasure μ → NullMeasurable Sel μ)
    {α : Type*} (f : α → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : α → Set (Space p.d))
    (hU : ∀ j, IsOpen (U j)) (hUb : ∀ j, Bornology.IsBounded (U j)) (Z : Finset α)
    (F : C(Space p.d, ℝ)) {K : Set (Space p.d)} (hK : IsCompact K) (x y : K) (c : ℝ → ℝ)
    (R θ b c1 : ℝ) (n : ℕ) :
    NullMeasurableSet (i11FullOutputEvent p D E Sel f U Z F K x y c R θ b c1 n)
      ((i11Law p).map id) := by
  have hu : Measurable fun g : Distribution p.d => i11RawUnit p c R 0 g :=
    measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (measurable_sphereAvg_left R 0)))
  refine (i11_outputEvent_hA p hD Sel hSel f hf Z F hK x y c R θ).inter ?_
  rw [Measure.map_id]
  exact s18_actEvent_nullMeasurable p hD hE Sel hSel U hU hUb Z F hu b c1 n (i11Law p)

/-- **`hinv` for the full output events.** -/
theorem i11_fullOutputEvent_hinv (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (Sel : Distribution p.d → C(unitInterval, Space p.d)) {α : Type*}
    (f : α → Space p.d → ℝ) (U : α → Set (Space p.d)) (Z : Finset α) (F : C(Space p.d, ℝ))
    (K : Set (Space p.d)) (x y : K) (c : ℝ → ℝ) {R θ : ℝ} (hR : 0 < R) (hθ : 0 ≤ θ)
    (b c1 : ℝ) (n : ℕ) :
    ∀ᵐ h ∂i11Law p, ∀ c' : ℝ,
      addConst (addFun (id h) F) c' ∈ i11FullOutputEvent p D E Sel f U Z F K x y c R θ b c1 n ↔
        addFun (id h) F ∈ i11FullOutputEvent p D E Sel f U Z F K x y c R θ b c1 n := by
  filter_upwards [i11_outputEvent_hinv p hDpre Sel f Z F K x y c hR hθ,
    i11_actEvent_hinv p hDpre hEpre Sel U Z F c hR b c1 n] with h h1 h2 c'
  simp only [i11FullOutputEvent, mem_inter_iff]
  exact and_congr (h1 c') (h2 c')

/-- **A ledger shortcut from rational activity along a constant-speed path.** If `γ` has
`D`-speed `≤ L` on `[0,1]` and is rationally active in `U ⊆ K` (threshold `thr`, ratio `c₁`),
there is an interval `[s,t]` with `thr < L(t−s)` whose target cost, for every target weight
`≤ 1` on `U`, is `≤ c₁·L(t−s)`. -/
theorem ledgerShortcut_of_rationalActive {X : Type*} (D E : ExtMetric X) {K U : Set X}
    (hUK : U ⊆ K) (γ : ℝ → X) {L thr c1 : ℝ} (hc1 : 0 ≤ c1) {L' : NNReal} (hL' : (L' : ℝ) = L)
    (hspeed : Appendix.MetricSpeedBound (fun a b => D (a, b)) γ L' 0 1)
    (hact : S17.RationalActiveInterval D E (fun _ => 1) U thr c1 γ) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ MapsTo γ (Icc s t) U ∧ thr < L * (t - s) ∧
      ∀ wZ : X → ℝ, (∀ x ∈ U, wZ x ≤ 1) →
        E.weightedDistOn wZ K (γ s, γ t) ≤ ENNReal.ofReal (c1 * (L * (t - s))) := by
  obtain ⟨q, r, hq0, hqr, hr1, hmaps, hlow, hratio⟩ := hact
  have hsub : ∀ τ ∈ Icc (q : ℝ) r, τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => ⟨hq0.trans hτ.1, hτ.2.trans hr1⟩
  have hspeed' : Appendix.MetricSpeedBound (fun a b => D (a, b)) γ L' q r :=
    fun s hs t ht => hspeed s (hsub s hs) t (hsub t ht)
  have hlen : D.weightedLen (fun _ => 1) γ q r ≤ ENNReal.ofReal (L * (r - q)) := by
    calc D.weightedLen (fun _ => 1) γ q r ≤ ENNReal.ofReal 1 * curveLength (D.pt ∘ γ) q r :=
          HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength fun _ _ => le_rfl
      _ = D.len γ q r := by rw [ENNReal.ofReal_one, one_mul]; rfl
      _ ≤ ENNReal.ofReal (L' * (r - q)) := by
          rw [S14.len_eq_curveLengthWith]; exact hspeed'.curveLength_le
      _ = ENNReal.ofReal (L * (r - q)) := by rw [hL']
  refine ⟨q, r, hq0, (by exact_mod_cast hqr), hr1, hmaps, ?_, ?_⟩
  · exact (ENNReal.ofReal_lt_ofReal_iff'.mp (hlow.trans_le hlen)).1
  · intro wZ hwZ
    calc E.weightedDistOn wZ K (γ q, γ r) ≤ E.weightedDistOn wZ U (γ q, γ r) :=
          E.weightedDistOn_anti _ hUK _
      _ ≤ E.weightedDistOn (fun _ => 1) U (γ q, γ r) := E.weightedDistOn_mono_weight U hwZ _
      _ ≤ ENNReal.ofReal c1 * D.weightedLen (fun _ => 1) γ q r := hratio.le
      _ ≤ ENNReal.ofReal c1 * ENNReal.ofReal (L * (r - q)) := mul_le_mul' le_rfl hlen
      _ = ENNReal.ofReal (c1 * (L * (r - q))) := (ENNReal.ofReal_mul hc1).symm

/-- **Ledger shortcuts for all active labels** along the common path: active labels with
pairwise disjoint activity regions get pairwise disjoint shortcut intervals. -/
theorem ledgerShortcuts_of_rationalActive {X α : Type*} (D E : ExtMetric X) {K : Set X}
    (Act : Finset α) (U : α → Set X) (hUK : ∀ j ∈ Act, U j ⊆ K)
    (hUdisj : ∀ j ∈ Act, ∀ j' ∈ Act, j ≠ j' → Disjoint (U j) (U j')) (γ : ℝ → X)
    {L c1 : ℝ} (hc1 : 0 ≤ c1) {L' : NNReal} (hL' : (L' : ℝ) = L)
    (hspeed : Appendix.MetricSpeedBound (fun a b => D (a, b)) γ L' 0 1) (thr : α → ℝ)
    (hact : ∀ j ∈ Act, S17.RationalActiveInterval D E (fun _ => 1) (U j) (thr j) c1 γ) :
    ∃ sa sb : α → ℝ, (∀ j ∈ Act, 0 ≤ sa j ∧ sa j < sb j ∧ sb j ≤ 1 ∧ thr j < L * (sb j - sa j)) ∧
      (∀ j ∈ Act, ∀ j' ∈ Act, j ≠ j' → Disjoint (Icc (sa j) (sb j)) (Icc (sa j') (sb j'))) ∧
      ∀ j ∈ Act, ∀ wZ : X → ℝ, (∀ x ∈ U j, wZ x ≤ 1) →
        E.weightedDistOn wZ K (γ (sa j), γ (sb j)) ≤ ENNReal.ofReal (c1 * (L * (sb j - sa j))) := by
  have h : ∀ j ∈ Act, ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ MapsTo γ (Icc s t) (U j) ∧
      thr j < L * (t - s) ∧ ∀ wZ : X → ℝ, (∀ x ∈ U j, wZ x ≤ 1) →
        E.weightedDistOn wZ K (γ s, γ t) ≤ ENNReal.ofReal (c1 * (L * (t - s))) :=
    fun j hj => ledgerShortcut_of_rationalActive D E (hUK j hj) γ hc1 hL' hspeed (hact j hj)
  choose! sa sb hs0 hst ht1 hmaps hthr hcost using h
  refine ⟨sa, sb, fun j hj => ⟨hs0 j hj, hst j hj, ht1 j hj, hthr j hj⟩, ?_, hcost⟩
  intro j hj j' hj' hjj'
  refine Set.disjoint_left.mpr fun τ hτ hτ' => ?_
  exact Set.disjoint_left.mp (hUdisj j hj j' hj' hjj') (hmaps j hj hτ) (hmaps j' hj' hτ')

open Classical in
/-- **`activeOf` of the ledger scene from the output events**: for every output `Z` of the
shifted family (`h + F_Z` in its activity event), at least `n` labels of `Z` are active at the
base field `h` along the **common path** `Sel (pin h)` — a predicate of the label alone. -/
theorem i11_activeOf_of_outputEvents (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {α : Type*} (U : α → Set (Space p.d))
    (Fof : Finset α → C(Space p.d, ℝ)) (u : Distribution p.d → ℝ) (b c1 : ℝ) (n : ℕ)
    (h : Distribution p.d) (fam : Finset (Finset α))
    (hfam : ∀ Z ∈ fam, addFun h (Fof Z) ∈ s18ActEvent p D E Sel U Z (Fof Z) u b c1 n) :
    ∀ Z ∈ fam, n ≤ (Z.filter fun j => S17.RationalActiveInterval (D h).toExtMetric
      (E h).toExtMetric (fun _ => 1) (U j) (b * u h) c1
      (Set.IccExtend zero_le_one (Sel (s18Pin h)))).card := by
  intro Z hZ
  have := hfam Z hZ
  simp only [s18ActEvent, mem_ofPred_eq, addFun_neg, s18_basePath_shift] at this
  exact this

end PositiveQMetric

#print axioms PositiveQMetric.s18_actEvent_nullMeasurable
#print axioms PositiveQMetric.i11_actEvent_hinv
#print axioms PositiveQMetric.i11_fullOutputEvent_hA
#print axioms PositiveQMetric.i11_fullOutputEvent_hinv
#print axioms PositiveQMetric.ledgerShortcut_of_rationalActive
#print axioms PositiveQMetric.ledgerShortcuts_of_rationalActive
#print axioms PositiveQMetric.i11_activeOf_of_outputEvents
