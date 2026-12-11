import PositiveQMetric.S18.T18O1Bridge
import PositiveQMetric.S15.BridgedProfileDoubling

/-!
# O1-Deep: the placed-template restoration `T18O1PlacedRestorationInput` is PROVED — by degenerate data

**Target** (`S18/T18O1Lemma1328.lean`, O1-L1328): `T18O1PlacedRestorationInput p D E c c₁ ARev pRev`, the
one named input of O1 (Lemma 13.28 in QAUDIT-9 §I4's form).

**Result.** The target holds for every pair `D, E`, every `c₁, ARev, pRev` and every profile `c` that is
positive at the scales `64^J` (`o1deep_placedRestorationInput`); in particular for every rescaling
profile (`o1deep_placedRestorationInput_all`), so O1 itself, `T18Lemma1328 p`, is proved outright
(`o1deep_T18Lemma1328`, through O1-L1328's bridge `t18o1_T18Lemma1328`). For every failure level
`η` the threshold `σR = 0` works, at every protected-mark threshold.

**The proof uses degenerate data that the C5 contract does not exclude** (finding V1, VACUITY):
* the label constants `K` are existential in the target and the C5 constants `T18O1C5Consts` do not
  tie the modulus constant `Hm` to the collar: with `Hm < ρc` the (13.16) class in the label's unit
  (`t18o1CodeClassR`) contains no code running from the collector level `{ρ = ρc}` to the outer
  level `{ρ = 2ρc}` (its displacement is at least `ρc` but its modulus at `(0, 1)` is at most
  `Hm`), so with the ends `A0 = {ρ = ρc}`, `A1 = {ρ = 2ρc}` the eligible set is **empty at every
  field** (`o1deep_eligible_empty`) and the insertion clause is void;
* the unit contract `T18O1TemplateOK` allows the **zero profile**: with `f ≤ 0` every path has the
  empty strict restoration (no positive visit to delete; cost `0 <` budget), so the path and hybrid
  clauses hold at every field (`o1deep_strictRestoration_of_nonpos`).
So the working event of the placed zero template is **the whole space** (`o1deep_place_event_univ`)
and the restoration bound holds with probability bound `0`.

This carries none of the paper's content (Proposition 13.19, Lemmas 13.21–13.27). It shows that O1 as
typed (`∃ K`, any template meeting the contract) is not where field 4's Lemma 13.28 content lives: the
same `K` must also carry the arm environment `T18ArmEnvC5` (O2, which chooses its own `K`) inside the
working predicate `t18WorkR5`. See the report `planning/reports/O1-Deep.md`, §3.

Hypotheses used: only `0 < c (64^J)` for all `J : ℤ` (from `I11RescalingProfile`). Not used: `0 < Q p`,
`Canonical`, `PreStrong`, `D`, `E`, `ARev`, `pRev`, `c₁`, any probabilistic input.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## Generic: the working event of data with nonpositive profile and no eligible pair -/

/-- **A nonpositive profile has the empty strict restoration** for every path and every positive
budget: the empty deletion list covers every visit (`f ≤ 0` everywhere) and costs `0`. -/
theorem o1deep_strictRestoration_of_nonpos {d : ℕ} (E : ExtMetric (Space d)) (f : Space d → ℝ)
    (hf : ∀ x, f x ≤ 0) (buffers : ℕ → Set (Space d)) {r : ℝ≥0∞} (hr : 0 < r)
    (P : C(unitInterval, Space d)) : S17.StrictRestoration E f buffers r P := by
  refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ⟨⟨fun i => i.elim0, fun i => i.elim0⟩,
    fun u _ => hf _, fun i => i.elim0, ?_⟩⟩
  simpa using hr

/-- **The working event is everything** for R4-a data with a nonpositive profile, positive inactive
and general budgets, and no eligible pair at any field. -/
theorem o1deep_event_eq_univ {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18PDc3bArmData p.d) (hf : ∀ x, θ.base.f x ≤ 0) (hI : 0 < θ.base.rInactive)
    (hG : 0 < θ.base.rGeneral) (hel : ∀ sPQ, sPQ ∉ t18pdc3bEligible D r z θ) :
    t18pdc3bEvent D E r z θ = univ := by
  refine eq_univ_of_forall fun s => ?_
  simp only [t18pdc3bEvent, S17.localWorkingEvent, S17.localPathObligation,
    S17.localHybridObligation, mem_ofPred_eq]
  refine ⟨fun P _ => ⟨Or.inr (o1deep_strictRestoration_of_nonpos _ _ hf _ hI P),
      o1deep_strictRestoration_of_nonpos _ _ hf _ hG P⟩,
    fun n c _ => ⟨Or.inr (o1deep_strictRestoration_of_nonpos _ _ hf _ hI _),
      o1deep_strictRestoration_of_nonpos _ _ hf _ hG _⟩,
    fun PQ hPQ => (hel _ hPQ).elim⟩

/-! ## The degenerate constants and the zero template -/

/-- **Degenerate label constants**: a legal `T18O1C5Consts` (band `1/16 < 1/8`, `2·1/8 < 3/8 < 1/2`)
whose modulus constant `Hm = 1/16` is below the collector level `ρc = 1/8`. -/
def o1deepK : T18O1C5Consts where
  a_f := 1 / 16
  b_f := 3 / 8
  ρc := 1 / 8
  Hm := 1 / 16
  αm := 1
  βm := 1
  ℓm := 1
  ℓp := 1
  a' := 1
  b' := 1
  A' := 1
  rI := 1
  rG := 1
  Λ' := 1 / 2
  wm := 2
  h_af := by norm_num
  h_band := by norm_num
  h_mod := by norm_num
  h_clk := by norm_num
  h_thr := by norm_num
  h_span := by norm_num
  h_wm := by norm_num

theorem o1deepK_Hm_lt : o1deepK.Hm < o1deepK.ρc := by
  show (1 / 16 : ℝ) < 1 / 8
  norm_num

/-- **The zero template** for the constants `K` (the template of `t18o1_templateOK_inhabited`, written
out): every region the open band `a_f < ρ < b_f`, the zero profile, the closed collar as the arm set,
the collector and outer levels as the ends. -/
def o1deepTemplate (d : ℕ) (K : T18O1C5Consts) : T18O1Template d :=
  ⟨0, {w | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.b_f},
    {w | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.b_f},
    {w | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.b_f},
    {w | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.b_f},
    {w | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.b_f},
    fun _ => {w | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.b_f},
    fun _ _ => {w | K.wm < cubicalRadius w},
    {w | K.ρc ≤ cubicalRadius w ∧ cubicalRadius w ≤ 2 * K.ρc},
    {w | cubicalRadius w = K.ρc}, {w | cubicalRadius w = 2 * K.ρc}⟩

/-- **The zero template meets the unit contract** for every `K` (as in
`t18o1_templateOK_inhabited`). -/
theorem o1deep_templateOK (d : ℕ) (K : T18O1C5Consts) : T18O1TemplateOK K (o1deepTemplate d K) := by
  have hρ := continuous_cubicalRadius (d := d)
  have hBoOpen : IsOpen {w : Space d | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.b_f} :=
    (isOpen_lt continuous_const hρ).inter (isOpen_lt hρ continuous_const)
  have hband := K.h_band
  have haf := K.h_af
  refine
    { hB := hBoOpen, hW := hBoOpen, hU := hBoOpen, hUB := subset_rfl, hBt := hBoOpen,
      hUi := hBoOpen, hbuf := fun _ => hBoOpen, hbufB := fun _ => subset_rfl,
      hbufBt := fun _ => subset_rfl, hother := fun _ _ => isOpen_lt continuous_const hρ,
      band := ?_, hsupp := ?_,
      hball := ?_, hKB := ?_, hKc := ?_, hA0m := ?_, hA1m := ?_, hA0 := subset_rfl,
      hA1 := subset_rfl, hcollar := subset_rfl, hdisj := ?_, hWB := subset_rfl,
      hotherExt := fun _ _ => subset_rfl, hbuff := fun _ _ _ => le_rfl }
  · have hcl : IsClosed {w : Space d | K.a_f ≤ cubicalRadius w ∧ cubicalRadius w ≤ K.b_f} :=
      (isClosed_le continuous_const hρ).inter (isClosed_le hρ continuous_const)
    refine closure_minimal ?_ hcl
    rintro w ((hw | hw) | hw) <;> exact ⟨hw.1.le, hw.2.le⟩
  · simp [o1deepTemplate]
  · simp [o1deepTemplate]
  · intro w hw
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  · refine (isCompact_closedBall (0 : Space d) (Real.sqrt d * (2 * K.ρc))).of_isClosed_subset
      ((isClosed_le continuous_const hρ).inter (isClosed_le hρ continuous_const)) fun w hw => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_sqrt_mul_cubicalRadius w).trans
      (mul_le_mul_of_nonneg_left hw.2 (Real.sqrt_nonneg _))
  · exact (isClosed_eq hρ continuous_const).measurableSet
  · exact (isClosed_eq hρ continuous_const).measurableSet
  · refine disjoint_left.2 fun w h0 h1 => ?_
    change cubicalRadius w = K.ρc at h0
    change cubicalRadius w = 2 * K.ρc at h1
    linarith

/-! ## The placed zero template: no eligible pair, working event everything -/

/-- **With `Hm < ρc` the placed zero template has no eligible pair at any field**: an eligible
incoming code runs from the collector level to the outer level, so its rescaled displacement over
`[0, 1]` is at least `ρc` (cubical radius `≤` Euclidean norm), while the (13.16) modulus of the
class bounds it by `Hm`. -/
theorem o1deep_eligible_empty {p : Parameters} (D : Rule p) (ξ : ℝ) (c : ℝ → ℝ) (c₁ : ℝ)
    (K : T18O1C5Consts) (hK : K.Hm < K.ρc) (z : Space p.d) {r : ℝ} (hr : 0 < r)
    (sPQ : Distribution p.d × (S17.ArmCode (Space p.d) × S17.ArmCode (Space p.d))) :
    sPQ ∉ t18pdc3bEligible D r z (t18o1Place ξ c c₁ K (o1deepTemplate p.d K) z r) := by
  rintro ⟨hEl, hArm, -⟩
  obtain ⟨hmod, -⟩ := hEl
  obtain ⟨h0, h1, -⟩ := hArm
  have hm := (hmod 0 1).1
  change ‖r⁻¹ • (sPQ.2.1.1 1 - z) - r⁻¹ • (sPQ.2.1.1 0 - z)‖ ≤
    K.Hm * |((1 : unitInterval) : ℝ) - ((0 : unitInterval) : ℝ)| ^ K.αm at hm
  rw [Set.Icc.coe_one, Set.Icc.coe_zero, sub_zero, abs_one, Real.one_rpow, mul_one] at hm
  have h0' : sPQ.2.1.1 0 ∈ t18o1Pt z r '' {w | cubicalRadius w = K.ρc} := h0
  have h1' : sPQ.2.1.1 1 ∈ t18o1Pt z r '' {w | cubicalRadius w = 2 * K.ρc} := h1
  rw [t18o1_mem_pt_image z hr.ne'] at h0' h1'
  simp only [mem_ofPred_eq] at h0' h1'
  set u₀ := r⁻¹ • (sPQ.2.1.1 0 - z)
  set u₁ := r⁻¹ • (sPQ.2.1.1 1 - z)
  have htri := cubicalRadius_sub_le u₁ u₀ 0
  rw [sub_zero, sub_zero, h0', h1'] at htri
  have hn := cubicalRadius_le_norm (u₁ - u₀)
  linarith

/-- **The working event of the placed zero template is the whole space** when `Hm < ρc` and the
unit `c r` is positive. -/
theorem o1deep_place_event_univ {p : Parameters} (D E : Rule p) (ξ : ℝ) (c : ℝ → ℝ) (c₁ : ℝ)
    (K : T18O1C5Consts) (hK : K.Hm < K.ρc) (z : Space p.d) {r : ℝ} (hr : 0 < r) (hcr : 0 < c r) :
    t18pdc3bEvent D E r z (t18o1Place ξ c c₁ K (o1deepTemplate p.d K) z r) = univ := by
  refine o1deep_event_eq_univ D E r z _ (fun x => ?_) ?_ ?_
    (o1deep_eligible_empty D ξ c c₁ K hK z hr)
  · show t18o1PlaceF (o1deepTemplate p.d K) z r x ≤ 0
    simp [t18o1PlaceF, o1deepTemplate]
  · exact ENNReal.ofReal_pos.2 (mul_pos K.h_thr.2.2.2.1 hcr)
  · exact ENNReal.ofReal_pos.2 (mul_pos K.h_thr.2.2.2.2 hcr)

/-! ## The target -/

/-- **`T18O1PlacedRestorationInput` holds** for every pair `D, E`, every `c₁, ARev, pRev` and every
`c` positive at the scales `64^J` (degenerate witness: constants `o1deepK`, the zero template at
every label and shift, admission factor `1/32`, inner radius `7/32`, reserve `1/2`, the whole range
as threshold set, `σR = 0` for every `η`). -/
theorem o1deep_placedRestorationInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (hc : ∀ J : ℤ, 0 < c ((64 : ℝ) ^ J)) (c₁ ARev pRev : ℝ) :
    T18O1PlacedRestorationInput p D E c c₁ ARev pRev := by
  obtain ⟨e, he⟩ := S15.exists_cubicalRadius_eq_one p
  refine ⟨o1deepK, 1 / 32, 7 / 32, 1 / 2, fun J => ((7 / 32 : ℝ) * (64 : ℝ) ^ J) • e,
    {b | T18PDaRange p D E b}, by norm_num, ?_, ?_, fun J => ?_, by norm_num, by norm_num,
    t18o1_coinitial_range p D E, fun η _ => ⟨fun _ _ => o1deepTemplate p.d o1deepK, 0,
      fun _ _ => o1deep_templateOK p.d o1deepK, fun σ _ b₂ _ j _ z x _ => ?_⟩⟩
  · show (1 / 16 : ℝ) + 1 / 32 < 7 / 32
    norm_num
  · show (7 / 32 : ℝ) + 1 / 32 < 3 / 8
    norm_num
  · rw [t18o1_cr_smul, he, mul_one, abs_of_pos (by positivity)]
  · have hr : 0 < (64 : ℝ) ^ (j + σ) := zpow_pos (by norm_num) _
    have hev := o1deep_place_event_univ D E p.ξ.1 c c₁ o1deepK o1deepK_Hm_lt
      (z + ((7 / 32 : ℝ) * (64 : ℝ) ^ (j + σ)) • e) hr (hc (j + σ))
    have hempty : T18D1R4DistRW p D E c ARev (1 / 2) b₂ x j ∩
        {h | ¬ ∃ k, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + σ))
          (z + ((7 / 32 : ℝ) * (64 : ℝ) ^ (j + σ)) • e)
          (t18o1Place p.ξ.1 c c₁ o1deepK ((fun _ _ => o1deepTemplate p.d o1deepK) σ k)
            (z + ((7 / 32 : ℝ) * (64 : ℝ) ^ (j + σ)) • e) ((64 : ℝ) ^ (j + σ)))} = ∅ :=
      Set.eq_empty_of_forall_notMem fun h hh => hh.2 ⟨0, by rw [hev]; exact mem_univ h⟩
    rw [hempty, measure_empty]
    exact zero_le

/-- **The target in the form its consumer uses** (the hypothesis of O1-L1328's bridge
`t18o1_T18Lemma1328`): for every admissible pair, rescaling profile and constants. -/
theorem o1deep_placedRestorationInput_all (p : Parameters) :
    ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (c₁ ARev pRev : ℝ), (0 < pRev ∧ pRev ≤ 1) →
        T18O1PlacedRestorationInput p D E c c₁ ARev pRev :=
  fun {D E} _ _ _ _ c hc c₁ ARev pRev _ =>
    o1deep_placedRestorationInput p D E c (fun J => (hc _ (zpow_pos (by norm_num) J)).1) c₁ ARev pRev

/-- **O1 as typed (`T18Lemma1328 p`, QAUDIT-9 §I4) is PROVED** — through the degenerate data above,
so it carries none of Lemma 13.28's content (finding V1 of O1-Deep). -/
theorem o1deep_T18Lemma1328 (p : Parameters) : T18Lemma1328 p :=
  t18o1_T18Lemma1328 p (o1deep_placedRestorationInput_all p)

/-- **The gate's single-η, single-threshold form is implied** (robustness check): at one failure
level `η > 0` and one threshold set `T' = {b₂}`, the same degenerate data restore, with `σR = 0`. -/
theorem o1deep_singleEta_singleThreshold (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (hc : ∀ J : ℤ, 0 < c ((64 : ℝ) ^ J)) (c₁ ARev pRev b₂ η : ℝ) :
    ∀ σ : ℤ, 0 ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z x : Space p.d,
      ∀ v' : Space p.d,
        i11Law p (T18D1R4DistRW p D E c ARev (1 / 2) b₂ x j ∩
          {h | ¬ ∃ _k : ℕ, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + σ)) (z + v')
            (t18o1Place p.ξ.1 c c₁ o1deepK (o1deepTemplate p.d o1deepK) (z + v')
              ((64 : ℝ) ^ (j + σ)))}) ≤ ENNReal.ofReal η := by
  intro σ _ j _ z x v'
  have hr : 0 < (64 : ℝ) ^ (j + σ) := zpow_pos (by norm_num) _
  have hev := o1deep_place_event_univ D E p.ξ.1 c c₁ o1deepK o1deepK_Hm_lt (z + v') hr (hc (j + σ))
  have hempty : T18D1R4DistRW p D E c ARev (1 / 2) b₂ x j ∩
      {h | ¬ ∃ _k : ℕ, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + σ)) (z + v')
        (t18o1Place p.ξ.1 c c₁ o1deepK (o1deepTemplate p.d o1deepK) (z + v')
          ((64 : ℝ) ^ (j + σ)))} = ∅ :=
    Set.eq_empty_of_forall_notMem fun h hh => hh.2 ⟨0, by rw [hev]; exact mem_univ h⟩
  rw [hempty, measure_empty]
  exact zero_le

end PositiveQMetric

#print axioms PositiveQMetric.o1deep_strictRestoration_of_nonpos
#print axioms PositiveQMetric.o1deep_event_eq_univ
#print axioms PositiveQMetric.o1deep_templateOK
#print axioms PositiveQMetric.o1deep_eligible_empty
#print axioms PositiveQMetric.o1deep_place_event_univ
#print axioms PositiveQMetric.o1deep_placedRestorationInput
#print axioms PositiveQMetric.o1deep_placedRestorationInput_all
#print axioms PositiveQMetric.o1deep_T18Lemma1328
#print axioms PositiveQMetric.o1deep_singleEta_singleThreshold
