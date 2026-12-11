import PositiveQMetric.S21.T21R5a
import PositiveQMetric.S18.AssemblyPairPredecessorFieldM
import PositiveQMetric.Interfaces.I10Inputs
import PositiveQMetric.A112.Interfaces.TransferInputs

/-!
# Ruling Q28: `S18UniformCoreAttachmentInput` at the collar contact class is false

`S18UniformCoreAttachmentInput` (S18/Inputs.lean) has local vertex sets `Vloc z m` which do not
depend on the accuracy `δ`. The argument of T21-R5a (`s18_localCoreAttachment_region_false`)
applies to it verbatim, for any contact class:

* `s18_uniformCoreAttachment_contact_null`: for every family member `i`, every point `x` which is
  not a menu point (`pt i v ≠ x` for all `v`) and measurable point evaluations, the contact event
  `{ω | Contact i ω x}` is `P`-null. Proof: put `z := nrm i x` (so the proximity condition
  `ρ(nrm i x - z) ≤ c δ^a` holds for every `δ`), fix a depth `m` with small tail; on the good
  events the point `x` is within `δ s` of one of the finitely many vertices of depth `≤ m`, for
  every `δ`; letting `δ → 0` this would force `x` to equal a menu point.
* `s18_exists_sphere_avoid`: every cubical sphere `{ρ = r}`, `r > 0`, `d ≥ 2`, contains a point
  outside the countable range of any menu map `pt`.
* `s18_nonsingular_ae`: for a canonical rule, each fixed point is a.s. nonsingular (from
  `I10DeterministicPointFinitenessInput`, which the transfer bundles prove).
* `s18_collarAttachment_false`: hence the input is **false** for every canonical rule, every
  nonnegative profile, every access region, normalization and menu map, at every collar class
  `{ρ = ρ(R)} ∩ {nonsingular}` with some `ρ(R) > 0`;
* `s18_collarMenuInput_false`: `S18CollarMenuInput` is false for every canonical rule;
* `s18_menuHyp_vacuous`: the hypothesis `hmenu` of `s18_asm5PairPredecessorField_of_menus` holds
  only when no canonical pre-strong pair with a nonnegative rescaling profile exists;
* `_xferA` forms from the corrected transfer bundle `XferS11InputsA`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **The contact event at a non-menu point has probability `≤ 3η`**, for every `η > 0`, under
`S18UniformCoreAttachmentInput` (its vertex sets do not depend on `δ`). -/
theorem s18_uniformCoreAttachment_contact_le {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : ι → Ω → ExtMetric (Space d))
    (U : ι → Set (Space d)) (s : ι → Ω → ℝ) (Contact : ι → Ω → Space d → Prop)
    (nrm : ι → Space d → Space d) (pt : ι → (Fin d → ℚ) → Space d)
    (hin : S18UniformCoreAttachmentInput P A U s Contact nrm pt) (i : ι)
    (hs0 : ∀ ω, 0 ≤ s i ω) (hs : Measurable (s i)) {x : Space d} (hxQ : ∀ v, pt i v ≠ x)
    (hA : ∀ v, Measurable fun ω => A i ω (x, pt i v)) {η : ℝ} (hη : 0 < η) :
    P {ω | Contact i ω x} ≤ ENNReal.ofReal (3 * η) := by
  obtain ⟨c, a, C₁, C₂, C, c', Occ, Vloc, Att, hc, ha, -, -, hC, hc', hOcc, -, hatt, htail⟩ :=
    hin η hη
  set z : Space d := nrm i x with hz
  -- exponential form of the superexponential tail
  let f : {δ : ℝ // δ ∈ Ioo (0 : ℝ) 1} → ℕ → ℝ := fun δ m =>
    (P {ω | ¬ ∃ m' ≤ m, ω ∈ Att i δ.1 z m'}).toReal
  obtain ⟨CA, hCA, hCAb⟩ := superexponential_tail_to_exponential f hC hc'
    (fun δ m => htail i δ.1 δ.2 z m) 1 one_pos
  obtain ⟨m, hm⟩ : ∃ m : ℕ, CA * Real.exp (-1 * (m : ℝ)) ≤ η := by
    refine ⟨⌈CA / η⌉₊, ?_⟩
    have h1 := Real.add_one_le_exp (⌈CA / η⌉₊ : ℝ)
    have h2 := Nat.le_ceil (CA / η)
    have hexp := Real.exp_pos (⌈CA / η⌉₊ : ℝ)
    rw [neg_one_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp]
    rw [div_le_iff₀ hη] at h2
    nlinarith
  -- the finite set of vertices up to depth `m`
  set F : Finset (Fin d → ℚ) := (Finset.range (m + 1)).biUnion (fun m' => Vloc z m') with hF
  set δn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with hδn
  have hδpos : ∀ n, 0 < δn n := fun n => by simp only [hδn]; positivity
  have hδanti : Antitone δn := by
    intro n n' hnn'
    simp only [hδn]
    apply one_div_le_one_div_of_le (by positivity)
    have : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
    linarith
  set Ev : (Fin d → ℚ) → ℕ → Set Ω := fun v n =>
    {ω | A i ω (x, pt i v) ≤ ENNReal.ofReal (δn n * s i ω)} with hEv
  have hEmeas : ∀ v n, MeasurableSet (Ev v n) := fun v n =>
    measurableSet_le (hA v) (ENNReal.measurable_ofReal.comp (measurable_const.mul hs))
  have hEanti : ∀ v, Antitone (Ev v) := by
    intro v n n' hnn' ω hω
    have h' : A i ω (x, pt i v) ≤ ENNReal.ofReal (δn n' * s i ω) := hω
    exact h'.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hδanti hnn') (hs0 ω)))
  have hEinter : ∀ v, ⋂ n, Ev v n = ∅ := by
    intro v
    ext ω
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hall'
    have hall : ∀ n, A i ω (x, pt i v) ≤ ENNReal.ofReal (δn n * s i ω) := hall'
    have hne : A i ω (x, pt i v) ≠ 0 := by
      intro h0
      exact hxQ v ((A i ω).eq_zero_iff _ _ |>.mp h0).symm
    have htop : A i ω (x, pt i v) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hall 0)
    have hpos : 0 < (A i ω (x, pt i v)).toReal :=
      ENNReal.toReal_pos hne htop
    obtain ⟨n, hn⟩ := exists_nat_gt (s i ω / (A i ω (x, pt i v)).toReal)
    have hle := (ENNReal.le_ofReal_iff_toReal_le htop
      (mul_nonneg (hδpos n).le (hs0 ω))).mp (hall n)
    have : δn n * s i ω < (A i ω (x, pt i v)).toReal := by
      simp only [hδn]
      rw [div_lt_iff₀ hpos] at hn
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
      nlinarith [hs0 ω]
    linarith
  have hlim : ∀ v, Tendsto (fun n => P (Ev v n)) atTop (𝓝 0) := by
    intro v
    have := tendsto_measure_iInter_atTop (μ := P) (fun n => (hEmeas v n).nullMeasurableSet)
      (hEanti v) ⟨0, measure_ne_top P _⟩
    rwa [hEinter v, measure_empty] at this
  have hsum : Tendsto (fun n => ∑ v ∈ F, P (Ev v n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum F (fun v _ => hlim v)
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hsum).2 (ENNReal.ofReal η)
    (ENNReal.ofReal_pos.mpr hη)).exists
  have hδ : δn n ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hδpos n, ?_⟩
    simp only [hδn]
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hB : P {ω | ¬ ∃ m' ≤ m, ω ∈ Att i (δn n) z m'} ≤ ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal ((hCAb ⟨δn n, hδ⟩ m).trans hm)
  -- every contact realization is in the failure sets or in one of the events `Ev v n`, `v ∈ F`
  have hcover : {ω | Contact i ω x} ⊆ ((Occ i)ᶜ ∪ {ω | ¬ ∃ m' ≤ m, ω ∈ Att i (δn n) z m'}) ∪
      ⋃ v ∈ F, Ev v n := by
    intro ω hcon
    by_cases hO : ω ∈ Occ i
    · by_cases hA' : ∃ m' ≤ m, ω ∈ Att i (δn n) z m'
      · obtain ⟨m', hm', hAtt⟩ := hA'
        have hρ : cubicalRadius (nrm i x - z) ≤ c * δn n ^ a := by
          rw [hz, sub_self]
          simp only [cubicalRadius]
          have : (fun j : Fin d => (0 : Space d) j) = 0 := by ext j; simp
          rw [this, norm_zero]
          exact mul_nonneg hc.le (Real.rpow_nonneg (hδpos n).le _)
        obtain ⟨v, hv, hx, hvU, hle⟩ := hatt i (δn n) z m' ω hO hAtt x hcon hρ
        refine Or.inr (mem_iUnion₂.mpr ⟨v, ?_, ?_⟩)
        · rw [hF, Finset.mem_biUnion]
          exact ⟨m', Finset.mem_range.mpr (Nat.lt_succ_of_le hm'), hv⟩
        · exact ((A i ω).le_internal (U i) (⟨x, hx⟩, ⟨pt i v, hvU⟩)).trans hle
      · exact Or.inl (Or.inr hA')
    · exact Or.inl (Or.inl hO)
  have hOcc' : P (Occ i)ᶜ ≤ ENNReal.ofReal (η / 2) := hOcc i
  have hU : P (⋃ v ∈ F, Ev v n) ≤ ENNReal.ofReal η :=
    (measure_biUnion_finset_le F _).trans hn.le
  calc P {ω | Contact i ω x}
      ≤ P (((Occ i)ᶜ ∪ {ω | ¬ ∃ m' ≤ m, ω ∈ Att i (δn n) z m'}) ∪ ⋃ v ∈ F, Ev v n) :=
        measure_mono hcover
    _ ≤ P ((Occ i)ᶜ ∪ {ω | ¬ ∃ m' ≤ m, ω ∈ Att i (δn n) z m'}) + P (⋃ v ∈ F, Ev v n) :=
        measure_union_le _ _
    _ ≤ (P (Occ i)ᶜ + P {ω | ¬ ∃ m' ≤ m, ω ∈ Att i (δn n) z m'}) + P (⋃ v ∈ F, Ev v n) := by
        gcongr; exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal η + ENNReal.ofReal η := by gcongr
    _ = ENNReal.ofReal (η / 2 + η + η) := by
        rw [← ENNReal.ofReal_add (by positivity) hη.le,
          ← ENNReal.ofReal_add (by positivity) hη.le]
    _ ≤ ENNReal.ofReal (3 * η) := ENNReal.ofReal_le_ofReal (by linarith)

/-- **`S18UniformCoreAttachmentInput` makes every non-menu contact null**: for every family member
`i` and every point `x` outside the range of `pt i` (with measurable point evaluations), the
contact event `{ω | Contact i ω x}` has probability `0`. -/
theorem s18_uniformCoreAttachment_contact_null {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : ι → Ω → ExtMetric (Space d))
    (U : ι → Set (Space d)) (s : ι → Ω → ℝ) (Contact : ι → Ω → Space d → Prop)
    (nrm : ι → Space d → Space d) (pt : ι → (Fin d → ℚ) → Space d)
    (hin : S18UniformCoreAttachmentInput P A U s Contact nrm pt) (i : ι)
    (hs0 : ∀ ω, 0 ≤ s i ω) (hs : Measurable (s i)) {x : Space d} (hxQ : ∀ v, pt i v ≠ x)
    (hA : ∀ v, Measurable fun ω => A i ω (x, pt i v)) :
    P {ω | Contact i ω x} = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  have hε' : (0 : ℝ) < (ε : ℝ) / 3 := div_pos (NNReal.coe_pos.mpr hε) (by norm_num)
  refine (s18_uniformCoreAttachment_contact_le P A U s Contact nrm pt hin i hs0 hs hxQ hA
    hε').trans (le_of_eq ?_)
  rw [show 3 * ((ε : ℝ) / 3) = ε by ring, ENNReal.ofReal_coe_nnreal]

/-- **Every cubical sphere avoids any countable menu**: for `d ≥ 2`, `r > 0` and every map
`pt : ℚ^d → ℝ^d` there is `x` with `ρ(x) = r` outside the range of `pt`. -/
theorem s18_exists_sphere_avoid {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r)
    (pt : (Fin d → ℚ) → Space d) :
    ∃ x : Space d, cubicalRadius (x - 0) = r ∧ ∀ v, pt v ≠ x := by
  set i0 : Fin d := ⟨0, by omega⟩ with hi0
  set i1 : Fin d := ⟨1, by omega⟩ with hi1
  have hi : i1 ≠ i0 := by simp [hi0, hi1, Fin.ext_iff]
  let g : ℝ → Fin d → ℝ := fun t j => if j = i0 then r else if j = i1 then t else 0
  let X : ℝ → Space d := fun t => WithLp.toLp 2 (g t)
  have hX1 : ∀ t, X t i1 = t := by
    intro t
    show g t i1 = t
    simp [g, hi]
  have hrad : ∀ t ∈ Icc (0 : ℝ) r, cubicalRadius (X t - 0) = r := by
    intro t ht
    have hX : cubicalRadius (X t - 0) = ‖g t‖ := by rw [sub_zero]; rfl
    rw [hX]
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg hr.le).2 fun j => ?_
      simp only [g]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_pos hr]
      · rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
      · rw [norm_zero]; exact hr.le
    · have h := norm_le_pi_norm (g t) i0
      have hg0 : g t i0 = r := by simp [g]
      rw [hg0, Real.norm_eq_abs, abs_of_pos hr] at h
      exact h
  have hcount : (range fun v : Fin d → ℚ => pt v i1).Countable := countable_range _
  have hvol : volume (range fun v : Fin d → ℚ => pt v i1) = 0 := hcount.measure_zero volume
  obtain ⟨t, ht, htn⟩ : ∃ t ∈ Icc (0 : ℝ) r, t ∉ range fun v : Fin d → ℚ => pt v i1 := by
    by_contra hcon
    push Not at hcon
    have h := measure_mono (μ := volume) (show Icc (0 : ℝ) r ⊆ _ from hcon)
    rw [hvol, Real.volume_Icc, sub_zero] at h
    exact (ENNReal.ofReal_pos.mpr hr).ne' (le_antisymm h zero_le)
  refine ⟨X t, hrad t ht, fun v hv => htn ⟨v, ?_⟩⟩
  show pt v i1 = t
  rw [hv, hX1]

/-- **Each fixed point is a.s. nonsingular for a canonical rule**, from deterministic point
finiteness (`I10DeterministicPointFinitenessInput`): the point `x + e₁` is at a.s. finite internal
distance from `x` in the ball `B(x, 2)`. -/
theorem s18_nonsingular_ae (p : Parameters) (hfin : I10DeterministicPointFinitenessInput p)
    {D : Rule p} (hD : Canonical p D) (x : Space p.d) :
    ∀ᵐ h ∂(i11Law p), (i11Metric D h).Nonsingular x := by
  have hd : 0 < p.d := by have := p.dimension; omega
  set v : Space p.d := EuclideanSpace.single (⟨0, hd⟩ : Fin p.d) (1 : ℝ) with hv
  have hvn : ‖v‖ = 1 := by simp [hv]
  set y : Space p.d := x + v with hy
  have hyx' : ‖y - x‖ = 1 := by simp [hy, hvn]
  have hyx : y ≠ x := by
    intro h
    rw [h, sub_self, norm_zero] at hyx'
    norm_num at hyx'
  let U : TopologicalSpace.Opens (Space p.d) := ⟨Metric.ball x 2, Metric.isOpen_ball⟩
  have hUc : IsConnected (U : Set (Space p.d)) :=
    (convex_ball x 2).isConnected ⟨x, Metric.mem_ball_self two_pos⟩
  have hxU : x ∈ U := Metric.mem_ball_self two_pos
  have hyU : y ∈ U := by
    show y ∈ Metric.ball x 2
    rw [Metric.mem_ball, dist_eq_norm, hyx']
    norm_num
  filter_upwards [hfin D hD U hUc x y hxU hyU] with h hh
  refine ⟨y, hyx, ?_⟩
  have hle : (D h).toExtMetric (x, y) ≤ internal (D h) (U : Set (Space p.d)) x y :=
    LQGMetric.MetricGeometry.edist_le_internalEDist
      ((D h).toExtMetric.pt '' (U : Set (Space p.d))) ((D h).toExtMetric.pt x)
      ((D h).toExtMetric.pt y)
  exact lt_of_le_of_lt hle hh

/-- The raw unit `s_R(0) = c_R e^{ξ h_R(0)}` is Borel in the field. -/
theorem s18_measurable_i11RawUnit (p : Parameters) (c : ℝ → ℝ) (R : ℝ) :
    Measurable (fun ω => i11RawUnit p c R 0 ω) := by
  unfold i11RawUnit
  exact measurable_const.mul
    (Real.measurable_exp.comp (measurable_const.mul (measurable_sphereAvg_left R 0)))

/-- **Ruling Q28: `S18UniformCoreAttachmentInput` is false at every collar class** for every
canonical rule `D`, every nonnegative profile `c`, every access region `U`, normalization `nrm`
and menu map `pt`: with contacts the nonsingular points of the sphere `{ρ = ρ(R)}`, as soon as
`ρ(R₀) > 0` for some `R₀`. (Point finiteness `hfin` is proved by the transfer bundles.) -/
theorem s18_collarAttachment_false (p : Parameters) (hfin : I10DeterministicPointFinitenessInput p)
    {D : Rule p} (hD : Canonical p D) (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r)
    (U : ℝ → Set (Space p.d)) (ρ : ℝ → ℝ) {R₀ : ℝ} (hR₀ : 0 < ρ R₀)
    (nrm : ℝ → Space p.d → Space p.d) (pt : ℝ → (Fin p.d → ℚ) → Space p.d) :
    ¬ S18UniformCoreAttachmentInput (i11Law p) (fun _ ω => i11Metric D ω) U
      (fun R ω => i11RawUnit p c R 0 ω)
      (fun R ω x => cubicalRadius (x - 0) = ρ R ∧ (i11Metric D ω).Nonsingular x) nrm pt := by
  intro hin
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  obtain ⟨x, hxr, hxQ⟩ := s18_exists_sphere_avoid hd hR₀ (pt R₀)
  have hnull : (i11Law p) {ω | cubicalRadius (x - 0) = ρ R₀ ∧ (i11Metric D ω).Nonsingular x} =
      0 :=
    s18_uniformCoreAttachment_contact_null (i11Law p) _ U _ _ nrm pt hin R₀
      (fun ω => mul_nonneg (hc R₀) (Real.exp_pos _).le) (s18_measurable_i11RawUnit p c R₀) hxQ
      (fun v => (measurable_eval_of_measurable_epi D hD.1).comp
        (measurable_id.prodMk measurable_const))
  have hsing : (i11Law p) {ω | ¬ (i11Metric D ω).Nonsingular x} = 0 :=
    ae_iff.mp (s18_nonsingular_ae p hfin hD x)
  have hun : (univ : Set (Distribution p.d)) ⊆
      {ω | cubicalRadius (x - 0) = ρ R₀ ∧ (i11Metric D ω).Nonsingular x} ∪
        {ω | ¬ (i11Metric D ω).Nonsingular x} := by
    intro ω _
    by_cases h : (i11Metric D ω).Nonsingular x
    · exact Or.inl ⟨hxr, h⟩
    · exact Or.inr h
  have h1 := (measure_mono (μ := i11Law p) hun).trans (measure_union_le _ _)
  rw [measure_univ, hnull, hsing, add_zero] at h1
  exact one_ne_zero (le_antisymm h1 zero_le)

/-- **`S18CollarMenuInput` is false** for every canonical rule and nonnegative profile, whatever
the menu points and access regions (its first collar `{ρ = R}` already fails at `R = 1`). -/
theorem s18_collarMenuInput_false (p : Parameters) (hfin : I10DeterministicPointFinitenessInput p)
    {D : Rule p} (hD : Canonical p D) (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d)) :
    ¬ S18CollarMenuInput p D c pt₁ pt₂ U₁ U₂ := by
  rintro ⟨nrm₁, -, -, -, -, -, hin₁, -⟩
  exact s18_collarAttachment_false p hfin hD c hc U₁ (fun R => R) (R₀ := 1) one_pos nrm₁ pt₁ hin₁

/-- The second collar `{ρ = 2R}` fails on its own as well. -/
theorem s18_collarAttachment2_false (p : Parameters)
    (hfin : I10DeterministicPointFinitenessInput p) {D : Rule p} (hD : Canonical p D)
    (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r) (U : ℝ → Set (Space p.d))
    (nrm : ℝ → Space p.d → Space p.d) (pt : ℝ → (Fin p.d → ℚ) → Space p.d) :
    ¬ S18UniformCoreAttachmentInput (i11Law p) (fun _ ω => i11Metric D ω) U
      (fun R ω => i11RawUnit p c R 0 ω)
      (fun R ω x => cubicalRadius (x - 0) = 2 * R ∧ (i11Metric D ω).Nonsingular x) nrm pt :=
  s18_collarAttachment_false p hfin hD c hc U (fun R => 2 * R) (R₀ := 1) (by norm_num) nrm pt

/-- **The hypothesis `hmenu` of `s18_asm5PairPredecessorField_of_menus` is vacuous-only**: if it
holds, there is no canonical pre-strong pair `(D, E)` with a nonnegative rescaling profile of `E`.
-/
theorem s18_menuHyp_vacuous (p : Parameters) (hfin : I10DeterministicPointFinitenessInput p)
    (pt₁ pt₂ : Rule p → (ℝ → ℝ) → ℝ → (Fin p.d → ℚ) → Space p.d)
    (U₁ U₂ : Rule p → (ℝ → ℝ) → ℝ → Set (Space p.d))
    (hmenu : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      S18CollarMenuInput p D c (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c)) :
    ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c → False :=
  fun D E hD hDpre hE hEpre c hc hprof =>
    s18_collarMenuInput_false p hfin hD c hc _ _ _ _ (hmenu D E hD hDpre hE hEpre c hc hprof)

/-- `s18_collarAttachment_false` from the corrected transfer bundle. -/
theorem s18_collarAttachment_false_xferA (p : Parameters) (H : XferS11InputsA p)
    {D : Rule p} (hD : Canonical p D) (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r)
    (U : ℝ → Set (Space p.d)) (ρ : ℝ → ℝ) {R₀ : ℝ} (hR₀ : 0 < ρ R₀)
    (nrm : ℝ → Space p.d → Space p.d) (pt : ℝ → (Fin p.d → ℚ) → Space p.d) :
    ¬ S18UniformCoreAttachmentInput (i11Law p) (fun _ ω => i11Metric D ω) U
      (fun R ω => i11RawUnit p c R 0 ω)
      (fun R ω x => cubicalRadius (x - 0) = ρ R ∧ (i11Metric D ω).Nonsingular x) nrm pt :=
  s18_collarAttachment_false p (I10DeterministicPointFinitenessInput_holdsA H) hD c hc U ρ hR₀
    nrm pt

/-- `s18_collarMenuInput_false` from the corrected transfer bundle. -/
theorem s18_collarMenuInput_false_xferA (p : Parameters) (H : XferS11InputsA p)
    {D : Rule p} (hD : Canonical p D) (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d)) :
    ¬ S18CollarMenuInput p D c pt₁ pt₂ U₁ U₂ :=
  s18_collarMenuInput_false p (I10DeterministicPointFinitenessInput_holdsA H) hD c hc pt₁ pt₂ U₁ U₂

end PositiveQMetric

#print axioms PositiveQMetric.s18_uniformCoreAttachment_contact_le
#print axioms PositiveQMetric.s18_uniformCoreAttachment_contact_null
#print axioms PositiveQMetric.s18_exists_sphere_avoid
#print axioms PositiveQMetric.s18_nonsingular_ae
#print axioms PositiveQMetric.s18_measurable_i11RawUnit
#print axioms PositiveQMetric.s18_collarAttachment_false
#print axioms PositiveQMetric.s18_collarMenuInput_false
#print axioms PositiveQMetric.s18_collarAttachment2_false
#print axioms PositiveQMetric.s18_menuHyp_vacuous
#print axioms PositiveQMetric.s18_collarAttachment_false_xferA
#print axioms PositiveQMetric.s18_collarMenuInput_false_xferA
