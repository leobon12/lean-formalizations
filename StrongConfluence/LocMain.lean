import StrongConfluence.LocLaw
import StrongConfluence.LemMain
import StrongConfluence.RecMetric
import StrongConfluence.MnyChain
import StrongConfluence.TktShell

/-!
# The normalised metric on a compact set is a function of the field near it

Let `U` be open, `F ⊆ U` compact, `ρ_U` a pin density supported in `U`.

* `map_local`: a map `Z` of the field which does not see constants, and which almost surely does not see any fixed shift vanishing near a compact `K ⊆ U`, is almost surely equal to a map which is measurable for `restrictionSigma h U`. `event_local_field`: the same for events.
* `cmet`: the metric `e^{-ξ(h,ρ_U)} D(h)`; it is `D(h - (h,ρ_U))` for the normal form of `D`.
* `code_local` (with a weight), `code_local_all` (countably many `(F,w)`), `code_local_pinned` (for the values of the metric).
* `isLocal_nrm`: an event of the internal metric on `S ⊆ K ⊆ U` which does not change under multiplication of the metric by constants is an event of the field on `U`, up to a null set; `isLocal_cmet`: without the invariance, for the normalised metric.

`U` need not be bounded or connected, and `F` may be empty.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric hiding Test
open NonposCharge
open AllChargeCovariance hiding intDist
open StrongConfluence.Nrm StrongConfluence.Lfp StrongConfluence.Lem
open scoped ENNReal Distributions

namespace StrongConfluence.Loc

variable {d : ℕ}

/-! ### From events to maps -/

/-- A map into a standard Borel space whose events are almost surely events of `m` is almost surely equal to an `m`-measurable map. -/
theorem exists_version {Ω Y : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {Z : Ω → Y}
    (hZ : ∀ A : Set Y, MeasurableSet A → ∃ B, MeasurableSet[m] B ∧ Z ⁻¹' A =ᵐ[P] B) : ∃ G : Ω → Y, Measurable[m] G ∧ ∀ᵐ ω ∂P, Z ω = G ω := by
  classical
  have he : MeasurableEmbedding (MeasurableSpace.mapNatBool Y) := (MeasurableSpace.measurable_mapNatBool Y).measurableEmbedding (MeasurableSpace.injective_mapNatBool Y)
  obtain ⟨r, hr, hre⟩ := he.exists_measurable_extend measurable_id fun _ => ‹Nonempty Y›
  choose B hB hBe using fun n : ℕ => hZ ((fun y => MeasurableSpace.mapNatBool Y y n) ⁻¹' {true}) (((measurable_pi_apply n).comp (MeasurableSpace.measurable_mapNatBool Y)) (measurableSet_singleton true))
  let G₀ : Ω → ℕ → Bool := fun ω n => decide (ω ∈ B n)
  have hG₀ : Measurable[m] G₀ := (@measurable_pi_iff _ _ _ m _ _).2 fun n => by
    refine @measurable_to_bool _ m _ ?_
    have e : (fun ω => G₀ ω n) ⁻¹' {true} = B n := by ext ω; simp [G₀]
    rw [e]; exact hB n
  refine ⟨r ∘ G₀, hr.comp hG₀, ?_⟩
  filter_upwards [ae_all_iff.2 fun n => (hBe n).mem_iff] with ω h
  have e : G₀ ω = MeasurableSpace.mapNatBool Y (Z ω) := funext fun n => by
    have h1 := h n
    rw [mem_preimage, mem_preimage, mem_singleton_iff] at h1
    by_cases h2 : ω ∈ B n
    · rw [h1.2 h2]; exact decide_eq_true h2
    · rw [Bool.eq_false_iff.2 fun h3 => h2 (h1.1 h3)]; exact decide_eq_false h2
  rw [Function.comp_apply, e]
  exact (congrFun hre (Z ω)).symm

/-! ### Functions of the field -/

section
variable {ρ : PinDensity (Space d)} {K U : Set (Space d)}

theorem map_local_law (hd : 2 ≤ d) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] {Z : Dist (Space d) → Y} (hZ : AEMeasurable Z (law ρ))
    (hinv : ∀ f : Test d, (∀ᶠ x in 𝓝ˢ K, f x = 0) → AS ρ fun g => Z (shf ρ f g) = Z g) :
    ∃ G : Dist (Space d) → Y, Measurable[restrictionSigma (id : Dist (Space d) → Dist (Space d)) U] G ∧ ∀ᵐ g ∂law ρ, Z g = G g := by
  have hd1 : 1 ≤ d := by omega
  have := isProb_law hd1 ρ
  obtain ⟨Z', hZ', hZe⟩ := hZ
  have : Nonempty Y := ⟨Z 0⟩
  obtain ⟨G, h1, h2⟩ := exists_version (restrictionSigma (id : Dist (Space d) → Dist (Space d)) U) (P := law ρ) (Z := Z') fun A hA =>
    event_local hd1 hK hU hKU (hZ' hA) fun f hf => by
      filter_upwards [(as_iff hd1).1 (hinv f hf), hZe, (quasi_shf hd1 f).ae hZe] with g a1 a2 a3
      rw [mem_preimage, mem_preimage, ← a2, ← a3, a1]
  exact ⟨G, h1, by filter_upwards [hZe, h2] with g a1 a2 using a1.trans a2⟩

/-- the field on `U` modulo constants does not see the pin -/
theorem measurable_comp_repin {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {G : Dist (Space d) → Y} (hG : Measurable[restrictionSigma (id : Dist (Space d) → Dist (Space d)) U] G) (h : Ω → Dist (Space d)) :
    Measurable[restrictionSigma h U] fun ω => G (repin ρ (h ω)) := by
  have h1 : @Measurable _ _ (restrictionSigma h U) (restrictionSigma (id : Dist (Space d) → Dist (Space d)) U) fun ω => repin ρ (h ω) := by
    refine @Measurable.of_comap_le _ _ (restrictionSigma h U) _ _ ?_
    refine (MeasurableSpace.comap_comp).le.trans (le_of_eq ?_)
    refine congrArg (fun F => MeasurableSpace.comap F _) (funext fun ω => funext fun φ => ?_)
    exact repin_test0 (h ω) φ.1
  exact hG.comp h1

/-- **Locality for the field, general form.** `Z` does not see constants; almost surely it does not see any fixed shift which vanishes near the compact set `K ⊆ U`. Then `Z(h)` is almost surely a function of `h` on `U` modulo constants. -/
theorem map_local (hd : 2 ≤ d) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] {Z : Dist (Space d) → Y} (hZ : AEMeasurable Z (law ρ))
    (hc : ∀ (g : Dist (Space d)) (c : ℝ), Z (addF g fun _ => c) = Z g) (hinv : ∀ f : Test d, (∀ᶠ x in 𝓝ˢ K, f x = 0) → AS ρ fun g => Z (addF g f) = Z g)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Dist (Space d)} (hh : IsWholeSpaceField h P) :
    ∃ G : Ω → Y, Measurable[restrictionSigma h U] G ∧ ∀ᵐ ω ∂P, Z (h ω) = G ω := by
  obtain ⟨G, h1, h2⟩ := map_local_law hd hK hU hKU hZ fun f hf => (hinv f hf).mono fun g hg => (hc _ _).trans hg
  refine ⟨_, measurable_comp_repin (ρ := ρ) h1 h, ?_⟩
  filter_upwards [((as_iff (by omega)).2 h2).ae P _ (Pin.isPinnedField_repin ρ hh)] with ω h3
  exact (hc _ _).symm.trans h3

/-- the general form for events -/
theorem event_local_field (hd : 2 ≤ d) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {p : Dist (Space d) → Prop} (hp : NullMeasurableSet {g | p g} (law ρ))
    (hc : Inv p) (hinv : ∀ f : Test d, (∀ᶠ x in 𝓝ˢ K, f x = 0) → AS ρ fun g => (p (addF g f) ↔ p g))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Dist (Space d)} (hh : IsWholeSpaceField h P) : Mny.IsLocal P h U {ω | p (h ω)} := by
  obtain ⟨L, hL, hLe⟩ := hp
  obtain ⟨G, h1, h2⟩ := map_local (Z := p) hd hK hU hKU ⟨fun g => g ∈ L, measurableSet_setOfPred.1 hL, hLe⟩ (fun g c => propext (hc.iff g c)) (fun f hf => (hinv f hf).mono fun g hg => propext hg) hh
  refine ⟨{ω | G ω}, @measurableSet_setOfPred _ (restrictionSigma h U) G |>.2 h1, eventuallyEqSet_iff.2 (h2.mono fun ω hω => ?_)⟩
  exact iff_of_eq hω

end

/-! ### The normalised metric -/

variable {ξ q : ℝ} {ρ ρU : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-- **`e^{-ξ(g,ρ_U)} D̃(g)`**, the metric normalised in `U` -/
def cmet (ξ : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (ρU : PinDensity (Space d)) (g : Dist (Space d)) : LSCMetric (Space d) := nrm ξ ρ D (repin ρU g)

theorem cmet_apply (g : Dist (Space d)) (x : Space d × Space d) : cmet ξ ρ D ρU g x = ENNReal.ofReal (Real.exp (-ξ * g ρU.toFun)) * nrm ξ ρ D g x := by
  rw [cmet, repin, nrm_addC, mul_neg, neg_mul]

theorem cmet_addC (g : Dist (Space d)) (c : ℝ) : cmet ξ ρ D ρU (addF g fun _ => c) = cmet ξ ρ D ρU g := by rw [cmet, repin_add_const, cmet]

theorem as_good_cmet (hD : IsExponentialMetric ξ q ρ D) (ρU : PinDensity (Space d)) : AS ρ fun g => Good (cmet ξ ρ D ρU g) := (as_good hD).mono fun _ h => (inv_good.repin _ _).2 h

/-- a shift which vanishes on `S` and on the support of `ρ_U` does not change the normalised internal metric of `S` -/
theorem as_inMet_shift (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {K : Set (Space d)} (hρ : tsupport ρU.toFun ⊆ K) {f : Test d} (hf : ∀ᶠ x in 𝓝ˢ K, f x = 0) :
    AS ρ fun g => Good (cmet ξ ρ D ρU g) ∧ Good (cmet ξ ρ D ρU (addF g f)) ∧ ∀ S ⊆ K, Tkt.inMet (cmet ξ ρ D ρU (addF g f)).toExtMetric S = Tkt.inMet (cmet ξ ρ D ρU g).toExtMetric S := by
  have hf' : ∀ x ∈ K, f x = 0 := fun x hx => (eventually_nhdsSet_iff_forall.1 hf x hx).self_of_nhds
  have e : ∀ g : Dist (Space d), repin ρU (addF g f) = addF (repin ρU g) f := fun g => by
    have h1 : (addF g f) ρU.toFun = g ρU.toFun := by
      refine (Rec.addF_apply g ⟨f, f.continuous⟩ ρU.toFun).trans ?_
      rw [integral_eq_zero_of_ae (ae_of_all _ fun x => ?_), add_zero]
      by_cases hx : x ∈ tsupport ρU.toFun
      · exact mul_eq_zero_of_left (hf' x (hρ hx)) _
      · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hx)
    unfold repin; rw [h1, addF_right_comm]
  have hg := as_good_cmet hD ρU
  have hI : Inv fun g => Good (cmet ξ ρ D ρU g) := fun g c h => by change Good _; rwa [cmet_addC]
  refine ((hg.and (hg.shift' hd hI f)).and (as_weylAt hd hD f)).mono fun g h => ⟨h.1.1, h.1.2, fun S hS => ?_⟩
  rw [cmet, e]
  exact Rec.inMet_shift h.1.1 (((inv_weylAt f).repin ρU g).2 h.2) fun x hx => hf' x (hS hx)

theorem aemeasurable_cmet (hd : 1 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (ρU ρ' : PinDensity (Space d)) : AEMeasurable (cmet ξ ρ D ρU) (law ρ') := by
  have := isProb_law hd ρ'
  exact aemeasurable_nrm_field hD (law ρ') _ (Pin.isPinnedField_repin ρU (pinned_law hd ρ').field).field

/-! ### Locality of the normalised metric -/

theorem standardBorel_code (F : Closeds (Space d)) : StandardBorelSpace (LSCOn F) := by
  have := (lscOn_compact_metrizable F).1
  have := (lscOn_compact_metrizable F).2
  have := secondCountable_code F
  let _ := metrizableSpaceMetric (LSCOn F)
  have : PolishSpace (LSCOn F) := inferInstance
  infer_instance

/-- **Locality with a weight `w`**: the code of `e^{-ξ(h,ρ_U)}(w D)^{[F]}` is almost surely equal to a map which is measurable for the field on `U` modulo constants. -/
theorem code_local (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {U : Set (Space d)} (hU : IsOpen U) {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d))) (hFU : (F : Set (Space d)) ⊆ U)
    (hρ : tsupport ρU.toFun ⊆ U) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Dist (Space d)} (hh : IsWholeSpaceField h P) :
    ∃ G : Ω → LSCOn F, Measurable[restrictionSigma h U] G ∧ ∀ᵐ ω ∂P, code F (weylMet (cmet ξ ρ D ρU (h ω)).toExtMetric w) = G ω := by
  have hd1 : 1 ≤ d := by omega
  have := isProb_law hd1 ρ
  have := standardBorel_code F
  have hK : IsCompact ((F : Set (Space d)) ∪ tsupport ρU.toFun) := hF.union ρU.toFun.hasCompactSupport.isCompact
  refine map_local (ρ := ρ) (Z := fun g => code F (weylMet (cmet ξ ρ D ρU g).toExtMetric w)) hd hK hU (union_subset hFU hρ) ?_ (fun g c => by simp only [cmet_addC]) (fun f hf => ?_) hh
  · refine ((measurable_wcode hF).comp_aemeasurable ((aemeasurable_cmet hd1 hD ρU ρ).prodMk (aemeasurable_const (b := lg hw hpos)))).congr ?_
    filter_upwards [(as_iff hd1).1 (as_good_cmet hD ρU)] with g hg
    refine (code_exp hg.regular _).symm.trans ?_
    exact congrArg (fun v => code F (weylMet (cmet ξ ρ D ρU g).toExtMetric v)) (funext fun x => Real.exp_log (hpos x))
  · refine (as_inMet_shift hd hD subset_union_right hf).mono fun g hg => code_congr ?_
    rw [Tkt.inMet_weylMet hg.1.regular hw hpos, Tkt.inMet_weylMet hg.2.1.regular hw hpos, hg.2.2 _ subset_union_left]

/-- **The same for countably many `(F_i, w_i)` at once.** -/
theorem code_local_all (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {U : Set (Space d)} (hU : IsOpen U) {ι : Type*} [Countable ι] {F : ι → Closeds (Space d)} (hF : ∀ i, IsCompact (F i : Set (Space d)))
    (hFU : ∀ i, (F i : Set (Space d)) ⊆ U) (hρ : tsupport ρU.toFun ⊆ U) {w : ι → Space d → ℝ} (hw : ∀ i, Continuous (w i)) (hpos : ∀ i x, 0 < w i x)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Dist (Space d)} (hh : IsWholeSpaceField h P) :
    ∃ G : Ω → (i : ι) → LSCOn (F i), Measurable[restrictionSigma h U] G ∧ ∀ᵐ ω ∂P, ∀ i, code (F i) (weylMet (cmet ξ ρ D ρU (h ω)).toExtMetric (w i)) = G ω i := by
  choose G h1 h2 using fun i => code_local hd hD hU (hF i) (hFU i) hρ (hw i) (hpos i) hh
  exact ⟨fun ω i => G i ω, (@measurable_pi_iff _ _ _ (restrictionSigma h U) _ _).2 h1, ae_all_iff.2 h2⟩

/-- the values: `(w cmet)^{[F]} = e^{-ξ(g,ρ_U)} (w D̃)^{[F]}` -/
theorem intDist_cmet {g : Dist (Space d)} (hg : Good (nrm ξ ρ D g)) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) (S : Set (Space d)) (x y : Space d) :
    intDist (weylMet (cmet ξ ρ D ρU g).toExtMetric w) S x y = ENNReal.ofReal (Real.exp (-ξ * g ρU.toFun)) * intDist (weylMet (nrm ξ ρ D g).toExtMetric w) S x y := by
  let c : PosReal := ⟨Real.exp (-ξ * g ρU.toFun), Real.exp_pos _⟩
  have hg' : Good (cmet ξ ρ D ρU g) := (inv_good.repin _ _).2 hg
  have e : weylMet (cmet ξ ρ D ρU g).toExtMetric w = smulMet c (weylMet (nrm ξ ρ D g).toExtMetric w) := ExtMetric.ext fun p => by
    rw [Tkt.weylMet_val hg'.regular hw hpos, Proofs.weyl_scale (D := (nrm ξ ρ D g).toExtMetric) c.2 (cmet_apply g) w p, ← Tkt.weylMet_val hg.regular hw hpos]
    exact (smulMet_apply c _ p.1 p.2).symm
  have h1 := Tkt.intSetDist_smulMet (c := c) (D := weylMet (nrm ξ ρ D g).toExtMetric w) S {x} {y}
  rw [e]
  simpa only [intSetDist, mem_singleton_iff, iInf_iInf_eq_left] using h1

/-- **The same for the values**: `h` pinned by `ρ`, the metric `D = D(h)`, all values `e^{-ξ(h,ρ_U)}(w_i D)^{[F_i]}(x,y)`, `x, y ∈ F_i`. -/
theorem code_local_pinned (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {U : Set (Space d)} (hU : IsOpen U) {ι : Type*} [Countable ι] {F : ι → Closeds (Space d)} (hF : ∀ i, IsCompact (F i : Set (Space d)))
    (hFU : ∀ i, (F i : Set (Space d)) ⊆ U) (hρ : tsupport ρU.toFun ⊆ U) {w : ι → Space d → ℝ} (hw : ∀ i, Continuous (w i)) (hpos : ∀ i x, 0 < w i x)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Dist (Space d)} (hh : IsPinnedField ρ h P) :
    ∃ G : Ω → (i : ι) → LSCOn (F i), Measurable[restrictionSigma h U] G ∧
      ∀ᵐ ω ∂P, ∀ i, ∀ x : F i × F i, G ω i x = ENNReal.ofReal (Real.exp (-ξ * h ω ρU.toFun)) * intDist (weylMet (D (h ω)).toExtMetric (w i)) (F i) x.1 x.2 := by
  obtain ⟨G, h1, h2⟩ := code_local_all hd hD hU hF hFU hρ hw hpos hh.field
  refine ⟨G, h1, ?_⟩
  filter_upwards [h2, (as_good hD).ae P h hh, (as_nrm_eq ξ ρ D).ae P h hh] with ω a1 a2 a3 i x
  have a4 : Good (cmet ξ ρ D ρU (h ω)) := (inv_good.repin _ _).2 a2
  have a5 := code_apply_exp (hF i) a4.regular (lg (hw i) (hpos i)) x
  have e : (fun x => Real.exp (lg (hw i) (hpos i) x)) = w i := funext fun x => Real.exp_log (hpos i x)
  rw [e] at a5
  rw [← a1 i, a5, intDist_cmet a2 (hw i) (hpos i), a3]

/-! ### Events of the internal metric -/

/-- **Events of the normalised internal metric.** -/
theorem isLocal_cmet (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {K U S : Set (Space d)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hS : S ⊆ K) (hρ : tsupport ρU.toFun ⊆ U)
    {Q : LSCMetric (Space d) → Prop} (hQ : Rec.DependsOn Q S) (hm : NullMeasurableSet {g | Q (cmet ξ ρ D ρU g)} (law ρ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Dist (Space d)} (hh : IsWholeSpaceField h P) : Mny.IsLocal P h U {ω | Q (cmet ξ ρ D ρU (h ω))} := by
  refine event_local_field (ρ := ρ) hd (hK.union ρU.toFun.hasCompactSupport.isCompact) hU (union_subset hKU hρ) hm (fun g c h => by change Q _; rwa [cmet_addC]) (fun f hf => ?_) hh
  refine (as_inMet_shift hd hD subset_union_right hf).mono fun g hg => ?_
  have e := hg.2.2 S (hS.trans subset_union_left)
  exact ⟨hQ _ _ hg.2.1 hg.1 e, hQ _ _ hg.1 hg.2.1 e.symm⟩

/-- **Events of the internal metric which do not see constant factors** (success of a shell): no normalisation is needed. -/
theorem isLocal_nrm (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {K U S : Set (Space d)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hS : S ⊆ K)
    {Q : LSCMetric (Space d) → Prop} (hQ : Rec.DependsOn Q S) (hfac : ∀ (M M' : LSCMetric (Space d)) (c : ℝ), 0 < c → (∀ x, M' x = ENNReal.ofReal c * M x) → Q M → Q M')
    (hm : NullMeasurableSet {g | Q (nrm ξ ρ D g)} (law ρ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Dist (Space d)} (hh : IsWholeSpaceField h P) : Mny.IsLocal P h U {ω | Q (nrm ξ ρ D (h ω))} := by
  refine event_local_field (ρ := ρ) hd hK hU hKU hm (inv_nrm hfac) (fun f hf => ?_) hh
  refine ((as_good hD).and (((as_good hD).shift' hd inv_good f).and (as_weylAt hd hD f))).mono fun g hg => ?_
  have e := Rec.inMet_shift hg.1 hg.2.2 fun x hx => (eventually_nhdsSet_iff_forall.1 hf x (hS hx)).self_of_nhds
  exact ⟨hQ _ _ hg.2.1 hg.1 e, hQ _ _ hg.1 hg.2.1 e.symm⟩

end StrongConfluence.Loc
