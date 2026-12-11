import PositiveQMetric.S18.AssemblyOutputEvents
import PositiveQMetric.S18.AssemblyI11
import PositiveQMetric.S18.AssemblySurvivors

/-!
# The output events of canonical pairs: `hA` and `hinv` of the scene data

In IF-11's setting (pinned law, identity field, `PreStrong` Borel rules) the output event
of a label set `Z` with profile sum `F_Z` is

`A_Z = s18VisitEvent Sel f Z F_Z ∩ s18DropEvent D K x y F_Z u θ`

— the selected base path (one universally measurable selector `Sel`, at the pinned base
field) visits every positive support of `Z`, and the constrained distance drops by
`θ·u`. For these events:

* `i11_outputEvent_hA`: the `hA` field of `S18AssemblyData` /
  `S18SceneData(Sw)` (null-measurability for `P.map id = i11Law`);
* `i11_outputEvent_hinv`: the `hinv` field (almost surely, adding any constant to the
  shifted field `h + F_Z` does not change membership), from `PreStrong` (constant Weyl
  scaling at `h + F_Z` and at `h`), the unit's scaling (`u = c_R e^{ξ h_R(0)}`) and the
  pinning of the selector (the unit-sphere average of `h` exists a.s.).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- The output event of canonical pairs. -/
def i11OutputEvent (p : Parameters) (D : Rule p) (Sel : Distribution p.d → C(unitInterval, Space p.d))
    {α : Type*} (f : α → Space p.d → ℝ) (Z : Finset α) (F : C(Space p.d, ℝ))
    (K : Set (Space p.d)) (x y : K) (c : ℝ → ℝ) (R θ : ℝ) : Set (Distribution p.d) :=
  s18VisitEvent Sel f Z F ∩ s18DropEvent D K x y F (fun g => i11RawUnit p c R 0 g) θ

/-- **`hA` for the output events**: null-measurable for the pinned law. -/
theorem i11_outputEvent_hA (p : Parameters) {D : Rule p} (hD : BorelRule D)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (hSel : letI : MeasurableSpace C(unitInterval, Space p.d) := borel _
      ∀ μ : Measure (Distribution p.d), IsFiniteMeasure μ → NullMeasurable Sel μ)
    {α : Type*} (f : α → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (Z : Finset α)
    (F : C(Space p.d, ℝ)) {K : Set (Space p.d)} (hK : IsCompact K) (x y : K) (c : ℝ → ℝ)
    (R θ : ℝ) :
    NullMeasurableSet (i11OutputEvent p D Sel f Z F K x y c R θ) ((i11Law p).map id) := by
  rw [Measure.map_id]
  have hu : Measurable fun g : Distribution p.d => i11RawUnit p c R 0 g :=
    measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (measurable_sphereAvg_left R 0)))
  exact (s18_visitEvent_nullMeasurable Sel hSel f hf Z F (i11Law p)).inter
    (s18_measurableSet_dropEvent hD hK x y F hu θ).nullMeasurableSet

/-- **`hinv` for the output events**: almost surely, adding a constant to the shifted
field `h + F` does not change membership. -/
theorem i11_outputEvent_hinv (p : Parameters) {D : Rule p} (hDpre : PreStrong p D)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    {α : Type*} (f : α → Space p.d → ℝ) (Z : Finset α) (F : C(Space p.d, ℝ))
    (K : Set (Space p.d)) (x y : K) (c : ℝ → ℝ) {R θ : ℝ} (hR : 0 < R) (hθ : 0 ≤ θ) :
    ∀ᵐ h ∂i11Law p, ∀ c' : ℝ,
      addConst (addFun (id h) F) c' ∈ i11OutputEvent p D Sel f Z F K x y c R θ ↔
        addFun (id h) F ∈ i11OutputEvent p D Sel f Z F K x y c R θ := by
  have hd1 : 1 ≤ p.d := by have := i11_two_le_dim p; omega
  have hh := i11_isNormalizedLGF_id p
  have hsph : ∀ᵐ h ∂i11Law p, ∃ a, Tendsto (sphereAvgSeq h 1 0) atTop (𝓝 a) :=
    hh.1.ae_exists_tendsto_sphereAvgSeq (i11_two_le_dim p) one_pos 0
  have hscaleF := s18b2_preStrong_addConst_scale hDpre hh F
  have hscale0 := s18b2_preStrong_addConst_scale hDpre hh (0 : C(Space p.d, ℝ))
  have hunit := s18b2_ae_unit_addConst (i11_two_le_dim p) hh F (J := Unit) p.ξ.1
    (fun _ => c R) (fun _ => R) (fun _ => 0) (fun _ => hR)
  filter_upwards [hsph, hscaleF, hscale0, hunit] with h hs hF h0 hu c'
  obtain ⟨a, ha⟩ := hs
  -- visit part: the base path does not change
  have hbase : s18BasePath Sel F (addConst (addFun h F) c') = s18BasePath Sel F (addFun h F) := by
    refine s18_basePath_addConst hd1 Sel F (addFun h F) (a := a) ?_ c'
    rw [addFun_neg]; exact ha
  have hvis : addConst (addFun h F) c' ∈ s18VisitEvent Sel f Z F ↔
      addFun h F ∈ s18VisitEvent Sel f Z F := by
    simp only [s18VisitEvent, mem_ofPred_eq, hbase]
  -- drop part: common Weyl factor
  have hdrop : addConst (addFun h F) c' ∈ s18DropEvent D K x y F (fun g => i11RawUnit p c R 0 g) θ ↔
      addFun h F ∈ s18DropEvent D K x y F (fun g => i11RawUnit p c R 0 g) θ := by
    refine s18_dropEvent_addConst_iff D K x y F _ hθ (addFun h F) c' (Real.exp_pos _)
      (hF c') ?_ ?_
    · have h0' := h0 c'
      rw [addFun_zero] at h0'
      rw [addFun_neg]
      exact h0'
    · have := hu c' ()
      simp only [i11RawUnit] at this ⊢
      exact this
  simp only [i11OutputEvent, mem_inter_iff, id]
  exact and_congr hvis hdrop

/-- **`hout` from the base-path selector**: if the survivor scene's selector is the base
path (`sel Z = (IccExtendCM (s18BasePath Sel F_Z h), 0, 1)`), every certified survivor `Z`
lies in the output event at the actual field `h`. The certificate's visits are the visit
event; its distance drop is the drop event, through the Weyl identity
`D(h − F_Z)[K](x,y) = D_h^{e^{−ξF_Z}}[K](x,y)` (Definition 1.1(iii) with the internal metric
of a weighted metric), `F_Z = Σ_{i∈Z} f_i`, `D_h[K](x,y) = L` and `θ·u(h) ≤ L`. -/
theorem i11_hout_of_basePath (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {α : Type*} [DecidableEq α]
    (f : α → Space p.d → ℝ) (Z : Finset α) (F : C(Space p.d, ℝ)) (hF : ∀ z, F z = ∑ i ∈ Z, f i z)
    (K : Set (Space p.d)) (x y : K) (c : ℝ → ℝ) {R θ ξ : ℝ} (h : Distribution p.d)
    (P : ℝ → Space p.d) {L : ℝ} (hP0 : P 0 = x) (hPL : P L = y)
    (hWeyl : (D (addFun h (-F))).toExtMetric.internal K (x, y) =
      (D h).toExtMetric.weightedDistOn (fun z => Real.exp (-ξ * F z)) K (x, y))
    (hLint : (D h).toExtMetric.internal K (x, y) = ENNReal.ofReal L)
    (hθL : θ * i11RawUnit p c R 0 h ≤ L) (hθu0 : 0 ≤ θ * i11RawUnit p c R 0 h)
    (act : Finset α → ℕ) {C a H q S : ℝ} {k : ℕ}
    (hθ : θ = a / 2 * k * q) (hS : S = i11RawUnit p c R 0 h)
    (hcert : S18SurvivorCert (D h).toExtMetric K f ξ P L
      (fun _ => (⇑(ContinuousMap.IccExtendCM (s18BasePath Sel F h)), 0, 1)) act C a H q S k Z) :
    h ∈ i11OutputEvent p D Sel f Z F K x y c R θ := by
  obtain ⟨-, -, hdrop, hvis⟩ := hcert
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain ⟨t, ht, hpos⟩ := hvis i hi
    refine ⟨⟨t, ht⟩, ?_⟩
    have := ContinuousMap.IccExtendCM_of_mem (f := s18BasePath Sel F h) ht
    simp only at hpos
    rwa [this] at hpos
  · have hdisc : discountWeight f ξ Z = fun z => Real.exp (-ξ * F z) := by
      funext z; unfold discountWeight; rw [hF z]
    rw [hdisc, hP0, hPL] at hdrop
    show (D (addFun h (-F))).toExtMetric.internal K (x, y) +
        ENNReal.ofReal (θ * i11RawUnit p c R 0 h) ≤ (D h).toExtMetric.internal K (x, y)
    rw [hWeyl, hLint]
    have hθS : a / 2 * k * q * S = θ * i11RawUnit p c R 0 h := by rw [hθ, hS]
    have hdrop' : (D h).toExtMetric.weightedDistOn (fun z => Real.exp (-ξ * F z)) K (x, y) ≤
        ENNReal.ofReal (L - θ * i11RawUnit p c R 0 h) := by
      have : L - a / 2 * ↑k * q * S = L - θ * i11RawUnit p c R 0 h := by rw [hθS]
      rw [← this]
      simpa [mul_assoc] using hdrop
    calc (D h).toExtMetric.weightedDistOn (fun z => Real.exp (-ξ * F z)) K (x, y) +
          ENNReal.ofReal (θ * i11RawUnit p c R 0 h)
        ≤ ENNReal.ofReal (L - θ * i11RawUnit p c R 0 h) +
            ENNReal.ofReal (θ * i11RawUnit p c R 0 h) := add_le_add hdrop' le_rfl
      _ = ENNReal.ofReal L := by
          rw [← ENNReal.ofReal_add (by linarith) hθu0]
          congr 1; ring

open Classical in
/-- **`hvis` of the ledger scene from the output events**: for the shifted family
`fam = {Z ⊆ cand : h + F_Z ∈ A_Z}`, every output is contained in the set of candidate
labels whose positive support the **one** common path `Sel (pin h)` visits. -/
theorem i11_hvis_of_outputEvents (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {α : Type*}
    (f : α → Space p.d → ℝ) (Fof : Finset α → C(Space p.d, ℝ)) (K : Set (Space p.d)) (x y : K)
    (c : ℝ → ℝ) (R θ : ℝ) (h : Distribution p.d) (cand : Finset α) (fam : Finset (Finset α))
    (hsub : ∀ Z ∈ fam, Z ⊆ cand)
    (hfam : ∀ Z ∈ fam, addFun h (Fof Z) ∈ i11OutputEvent p D Sel f Z (Fof Z) K x y c R θ) :
    ∀ Z ∈ fam, Z ⊆ cand.filter (fun i => ∃ t : unitInterval, 0 < f i (Sel (s18Pin h) t)) := by
  intro Z hZ i hi
  refine Finset.mem_filter.mpr ⟨hsub Z hZ hi, ?_⟩
  exact s18_common_visits Sel f Fof h fam (fun Z' hZ' => (hfam Z' hZ').1) Z hZ i hi

/-- **`hsel` of the survivor scene for the base-path selector.** If `Sel` is the A.8
selector of `s18_exists_constrained_selector` (for the menu points `x ≠ y` of `K`), the
rule at the pinned base field is `λ · D_h^{w}` with `w = e^{−ξ F_Z} =` the discount weight
(`hM`: Definition 1.1(iii), then pinning; a.s.), `w ≥ m > 0`, `D_h` is a length metric, and
`D(pin(h − F_Z))[K](x,y) < ∞`, then the base path `IccExtendCM (s18BasePath Sel F_Z h)` on
`[0,1]` satisfies the survivor scene's selector clause for `Z`. -/
theorem i11_hsel_of_basePath (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {K : Set (Space p.d)} (hK : IsCompact K)
    (x y : K) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y K
        (s18ConstrainedSpeed D K x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y K (s18ConstrainedSpeed D K x y))
    {α : Type*} (f : α → Space p.d → ℝ) {ξ : ℝ} (Z : Finset α) (F : C(Space p.d, ℝ))
    (h : Distribution p.d) (hlen : (D h).toExtMetric.IsLength)
    (hw : Continuous (discountWeight f ξ Z ∘ (D h).toExtMetric.val))
    (hpos : ∀ z, 0 < discountWeight f ξ Z z) {m : ℝ} (hm : 0 < m)
    (hwm : ∀ z, m ≤ discountWeight f ξ Z z) {lam : ℝ} (hlam : 0 < lam)
    (hM : (D (s18Pin (addFun h (-F)))).toExtMetric =
      ((D h).toExtMetric.weighted (discountWeight f ξ Z) hw hpos).scale lam hlam)
    (hfin : (D (s18Pin (addFun h (-F)))).toExtMetric.internal K (x, y) < ⊤)
    (P : ℝ → Space p.d) {L : ℝ} (hP0 : P 0 = x) (hPL : P L = y) :
    (D h).toExtMetric.IsCurve (ContinuousMap.IccExtendCM (s18BasePath Sel F h)) 0 1 ∧
      MapsTo (ContinuousMap.IccExtendCM (s18BasePath Sel F h)) (Icc 0 1) K ∧
      ContinuousMap.IccExtendCM (s18BasePath Sel F h) 0 = P 0 ∧
      ContinuousMap.IccExtendCM (s18BasePath Sel F h) 1 = P L ∧
      (D h).toExtMetric.weightedLen (discountWeight f ξ Z)
          (ContinuousMap.IccExtendCM (s18BasePath Sel F h)) 0 1 =
        (D h).toExtMetric.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) := by
  set g₀ := s18Pin (addFun h (-F)) with hg₀
  obtain ⟨code, hcpos, hc0, hc1, hcK, hcspeed⟩ :=
    exists_constrained_code (D g₀) hK x y hxy hfin
  have hrel := hSelRel g₀ ⟨code, hcpos, hc0, hc1, hcK, hcspeed⟩
  obtain ⟨-, hs0, hs1, hsK, hsspeed⟩ := hrel
  have hbase : s18BasePath Sel F h = Sel g₀ := rfl
  rw [hbase]
  set γ : ℝ → Space p.d := ⇑(ContinuousMap.IccExtendCM (Sel g₀)) with hγ
  have hγK : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K := by
    intro t ht
    rw [hγ, ContinuousMap.IccExtendCM_of_mem ht]
    exact hsK _
  have hγ0 : γ 0 = x := by
    rw [hγ, ContinuousMap.IccExtendCM_of_mem (left_mem_Icc.mpr zero_le_one)]; exact hs0
  have hγ1 : γ 1 = y := by
    rw [hγ, ContinuousMap.IccExtendCM_of_mem (right_mem_Icc.mpr zero_le_one)]; exact hs1
  have hL' : ((s18ConstrainedSpeed D K x y g₀ : NNReal) : ℝ≥0∞) =
      (D g₀).toExtMetric.internal K (x, y) := by
    unfold s18ConstrainedSpeed
    exact ENNReal.coe_toNNReal hfin.ne
  obtain ⟨hcurve, hlenEq⟩ := hsel_of_constantSpeed (D h).toExtMetric hlen
    (discountWeight f ξ Z) hw hpos hm hwm hlam (D g₀).toExtMetric hM x y γ hγK hγ0 hγ1
    hsspeed hL'
  refine ⟨hcurve, fun t ht => hγK t ht, by rw [hγ0, hP0], by rw [hγ1, hPL], ?_⟩
  rw [hlenEq, hP0, hPL]

/-- **The metric at the pinned base field** (the `hM` hypothesis of
`i11_hsel_of_basePath`), almost surely, for a `PreStrong` rule with metrically continuous
identity: `D(pin(h − F)) = e^{ξ c_h} · D_h^{e^{−ξF}}`, `c_h = −(h − F)_1(0)`.
Definition 1.1(iii) at `h` (with `f = −F`) and the constant Weyl scaling at the shifted field
`h − F` (`s18b2_preStrong_addConst_scale`). -/
theorem i11_pinnedBase_metric_ae (p : Parameters) {D : Rule p} (hDpre : PreStrong p D)
    (F : C(Space p.d, ℝ)) :
    ∀ᵐ h ∂i11Law p, ∀ (hval : Continuous (D h).toExtMetric.val),
      (D (s18Pin (addFun h (-F)))).toExtMetric =
        ((D h).toExtMetric.weighted (fun z => Real.exp (-p.ξ.1 * F z))
            ((Real.continuous_exp.comp (continuous_const.mul F.continuous)).comp hval)
            (fun _ => Real.exp_pos _)).scale
          (Real.exp (p.ξ.1 * -(sphereAvg (addFun h (-F)) 1 0))) (Real.exp_pos _) := by
  have hh := i11_isNormalizedLGF_id p
  filter_upwards [hDpre.weyl (i11Law p) id hh.1.isLGFPlusCont,
    s18b2_preStrong_addConst_scale hDpre hh (-F)] with h hW hP hval
  have hpin : (D (s18Pin (addFun h (-F)))).toExtMetric =
      (D (addFun h (-F))).toExtMetric.scale
        (Real.exp (p.ξ.1 * -(sphereAvg (addFun h (-F)) 1 0))) (Real.exp_pos _) :=
    hP (-(sphereAvg (addFun h (-F)) 1 0))
  rw [hpin]
  congr 1
  ext ⟨x, y⟩
  rw [ExtMetric.weighted_apply]
  have := hW (-F) x y
  simp only [id] at this
  change (D (addFun h (-F))).toExtMetric (x, y) = _
  rw [show (D (addFun h (-F))).toExtMetric (x, y) = D (addFun h (-F)) (x, y) from rfl, this]
  congr 1
  funext z
  simp only [ContinuousMap.neg_apply, mul_neg, neg_mul]

end PositiveQMetric

#print axioms PositiveQMetric.i11_outputEvent_hA
#print axioms PositiveQMetric.i11_outputEvent_hinv
#print axioms PositiveQMetric.i11_hout_of_basePath
#print axioms PositiveQMetric.i11_hvis_of_outputEvents
#print axioms PositiveQMetric.i11_hsel_of_basePath
#print axioms PositiveQMetric.i11_pinnedBase_metric_ae
