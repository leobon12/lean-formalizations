import PositiveQMetric.S01.T15ConvA15
import PositiveQMetric.S01.OpenInputs6
import PositiveQMetric.S21.T21R2

/-!
# T15-CONV: Theorem 1.2's fields `cappedSpan` and `cappedOccupation` from the S15 providers

Fields 3–4 of `Theorem12OpenInputs6` (`S01/OpenInputs6.lean`), on the corrected transfer bundle
`XferS11InputsA p` (built from fields 1–2 by `asm6_xferS11InputsA`).

* **`cappedOccupation`** (`ASM5CappedOccupationField p`): PROVED from `XferS11InputsA p` and
  PR-SV-15's named input `S15.I11LocalShellInput p` (Lemma 12.9, local form; owner T12-LS):
  `t15conv_cappedOccupationField`. The provider is `S15.i11_cappedParentOccupation_of_local`
  (`S15/BridgedShellDensity.lean`) in its A-copy `S15.i11_cappedParentOccupation_of_localA15`
  (`S01/T15ConvA15.lean`); `S15.I11CappedParentOccupationInput` and S01's
  `ASM5I11CappedOccupationInput` have the same body (`t15conv_cappedOccupation_iff`, `Iff.rfl`).
* **`cappedSpan`** (`ASM5CappedSpanField p`): S01's envelope `ASM5CappedSpanEnvelopeInput` is
  **not** the one S15 proves. Besides `0 < Lcap`, S15's event `CappedSpanEvent` assumes that the
  whole geodesic keeps **clearance `ρR` from the complement of `K_{0,R}`**; S01's event has no
  clearance clause, so it also asks for the span bound along geodesics that come within `ρR` of
  `∂K_{0,R}`. Neither the paper (Lemma 13.14 is applied to buffered witnesses, which carry the
  clearance, text lines 4217 and 4227–4229) nor S15 (`ChainGoodLevelG` carries the clearance
  too) covers those.
  The conversion is therefore proved with that remainder as one named hypothesis:
  - `T15BoundarySpanEvent`, `T15BoundarySpanInput`, `T15ConvBoundarySpanField` — S01's event
    restricted to the geodesics without clearance (the exact complement of S15's case);
  - `t15conv_asm5CappedSpan_of_parts`: S15's clearance form + the boundary form give S01's form
    (case split on clearance, union bound);
  - `t15conv_cappedSpanField`: `ASM5CappedSpanField p` from `XferS11InputsA p`,
    `T15ConvCoreMomentsField p` (PR-SV-15's `AnnulusCoreMomentsInput` in the field's quantifiers)
    and `T15ConvBoundarySpanField p`; S21's sublevel locality is `t21r2_localSublevel_of_preStrong`
    and the dense comparison is T13-CDF's (every `d`).
  - What the paper proves and SV-18.5 consumes is the clearance form: `T15ConvCappedSpanFieldC p`
    is PROVED from `XferS11InputsA p` and `T15ConvCoreMomentsField p` alone
    (`t15conv_cappedSpanFieldC`); S01's field implies it (`t15conv_cappedSpanFieldC_of_asm5`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S01

open Assembly Interfaces

/-! ## 1. Field 4: the capped occupation -/

/-- PR-SV-15's capped occupation input and S01's `ASM5I11CappedOccupationInput` are the same
statement (`S15.CappedParentOccupation` and `ASM5CappedParentOccupation` have the same body). -/
theorem t15conv_cappedOccupation_iff {p : Parameters} {E : Rule p} {c : ℝ → ℝ} {AH : ℝ} :
    S15.I11CappedParentOccupationInput p E c AH ↔ ASM5I11CappedOccupationInput p E c AH :=
  Iff.rfl

/-- **Field 4 of `Theorem12OpenInputs6` (`cappedOccupation`)**: Lemma 13.13 for capped parents
at every radius, every canonical `PreStrong` rule, every rescaling profile and every cap, from the
corrected transfer bundle and the local Lemma 12.9 (`S15.I11LocalShellInput`, owner T12-LS). -/
theorem t15conv_cappedOccupationField (p : Parameters) (xfer : XferS11InputsA p)
    (hL : S15.I11LocalShellInput p) : ASM5CappedOccupationField p := by
  intro E _ _ c hc AH hAH
  exact t15conv_cappedOccupation_iff.mp
    (S15.i11_cappedParentOccupation_of_localA15 xfer hL hc hAH.le)

/-! ## 2. Field 3: the capped span envelope -/

/-- **The remainder of S01's capped span event**: `ASM5CappedSpanEnvelopeInput`'s event restricted
to the geodesics that S15's `CappedSpanEvent` does not treat — those passing within `ρR` of the
complement of `K_{0,R}` at some time. -/
def T15BoundarySpanEvent {d : ℕ} (A : ExtMetric (Space d)) (s : ℝ → Space d → ℝ)
    (AH Lcap ρ R ε sR : ℝ) : Prop :=
  ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
    ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q 0 L →
    HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
    L ≤ Lcap * sR →
    (∃ t ∈ Icc 0 L, ∃ y ∉ cappedConstraint (0 : Space d) R, dist (Q t : Space d) y < ρ * R) →
    ∀ t ∈ Icc (L / 4) (3 * L / 4), ρ * R ≤ dist (Q t : Space d) (Q 0 : Space d) →
      ρ * R ≤ dist (Q t : Space d) (Q L : Space d) →
      16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
        ¬ SpanGood s AH (fun τ => (Q τ : Space d)) L (Q t) ((64 : ℝ) ^ j)}.ncard ≤
          (HigherDimLQGMetric.scaleWin ε R).ncard

/-- **Lemma 13.14's span envelope near the boundary of the constraint** (the named remainder):
for every cap `Lcap > 0` and margin `ρ > 0`, outside probability `≤ Cs e^{-as |Win(ε,R)|}`, the
event `T15BoundarySpanEvent` holds. Same shape as `ASM5CappedSpanEnvelopeInput`. -/
def T15BoundarySpanInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (AH : ℝ) : Prop :=
  ∀ Lcap ρ : ℝ, 0 < Lcap → 0 < ρ → ∃ Cs as : ℝ, 0 < as ∧ ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
    ε < 1 / 64 →
    P {ω | ¬ T15BoundarySpanEvent (A ω) (fun r z => s r z ω) AH Lcap ρ R ε (s R 0 ω)} ≤
      ENNReal.ofReal (Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard))

/-- The boundary input is monotone in the span constant (nonnegative units). -/
theorem t15conv_boundarySpan_mono {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Ω → ExtMetric (Space d)} {s : ℝ → Space d → Ω → ℝ}
    (hs : ∀ r z ω, 0 ≤ s r z ω) {AH AH' : ℝ} (hle : AH ≤ AH')
    (h : T15BoundarySpanInput P A s AH) : T15BoundarySpanInput P A s AH' := by
  intro Lcap ρ hL hρ
  obtain ⟨Cs, as, has, hS⟩ := h Lcap ρ hL hρ
  refine ⟨Cs, as, has, fun R hR ε hε hε64 => le_trans (measure_mono ?_) (hS R hR ε hε hε64)⟩
  intro ω hω hall
  apply hω
  intro L Q hgeo hunit hcap hnear t ht h0 hLd
  refine le_trans (Nat.mul_le_mul_left 16 (Set.ncard_le_ncard ?_ ?_))
    (hall L Q hgeo hunit hcap hnear t ht h0 hLd)
  · intro j hj
    exact ⟨hj.1, fun hgood => hj.2 (asm5_spanGood_mono (fun r z => hs r z ω) hle hgood)⟩
  · exact (HigherDimLQGMetric.s4c_scaleWin_finite hε hR).subset (fun j hj => hj.1)

/-- Two exponential bounds add up to one (with the smaller rate). -/
theorem t15conv_two_exp_le {C₁ C₂ a₁ a₂ n : ℝ} (hn : 0 ≤ n) :
    ENNReal.ofReal (C₁ * Real.exp (-a₁ * n)) + ENNReal.ofReal (C₂ * Real.exp (-a₂ * n)) ≤
      ENNReal.ofReal ((max C₁ 0 + max C₂ 0) * Real.exp (-min a₁ a₂ * n)) := by
  have he₁ : Real.exp (-a₁ * n) ≤ Real.exp (-min a₁ a₂ * n) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left a₁ a₂])
  have he₂ : Real.exp (-a₂ * n) ≤ Real.exp (-min a₁ a₂ * n) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right a₁ a₂])
  have hb₁ : C₁ * Real.exp (-a₁ * n) ≤ max C₁ 0 * Real.exp (-min a₁ a₂ * n) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left he₁ (le_max_right _ _))
  have hb₂ : C₂ * Real.exp (-a₂ * n) ≤ max C₂ 0 * Real.exp (-min a₁ a₂ * n) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left he₂ (le_max_right _ _))
  rw [add_mul, ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
    (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
  exact add_le_add (ENNReal.ofReal_le_ofReal hb₁) (ENNReal.ofReal_le_ofReal hb₂)

/-- **S01's capped span envelope from S15's (clearance) form and the boundary form**: split each
geodesic according to whether it keeps clearance `ρR` from the complement of `K_{0,R}`. -/
theorem t15conv_asm5CappedSpan_of_parts {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Ω → ExtMetric (Space d)} {s : ℝ → Space d → Ω → ℝ} {AH : ℝ}
    (hC : S18CappedSpanEnvelopeInput P A s AH) (hB : T15BoundarySpanInput P A s AH) :
    ASM5CappedSpanEnvelopeInput P A s AH := by
  intro Lcap ρ hL hρ
  obtain ⟨C₁, a₁, ha₁, h₁⟩ := hC Lcap ρ hρ
  obtain ⟨C₂, a₂, ha₂, h₂⟩ := hB Lcap ρ hL hρ
  refine ⟨max C₁ 0 + max C₂ 0, min a₁ a₂, lt_min ha₁ ha₂, fun R hR ε hε hε64 => ?_⟩
  refine le_trans (measure_mono (t := {ω | ¬ CappedSpanEvent (A ω) (fun r z => s r z ω) AH Lcap ρ
      R ε (s R 0 ω)} ∪ {ω | ¬ T15BoundarySpanEvent (A ω) (fun r z => s r z ω) AH Lcap ρ R ε
      (s R 0 ω)}) ?_) ?_
  · intro ω hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
    apply hω
    intro L Q hgeo hunit hcap t ht h0 hLd
    by_cases hclear : ∀ τ ∈ Icc 0 L, ∀ y ∉ cappedConstraint (0 : Space d) R,
        ρ * R ≤ dist (Q τ : Space d) y
    · exact hcon.1 L Q hgeo hunit hcap hclear t ht h0 hLd
    · push Not at hclear
      exact hcon.2 L Q hgeo hunit hcap hclear t ht h0 hLd
  · refine (measure_union_le _ _).trans ((add_le_add (h₁ R hR ε hε hε64) (h₂ R hR ε hε hε64)).trans
      (t15conv_two_exp_le (Nat.cast_nonneg _)))

/-- **PR-SV-15's annulus-box core moments ((13.1), §10/SV-13.2) in the quantifiers of
`ASM5CappedSpanField`**: for canonical `PreStrong` rules `D`, `E` and a nonnegative rescaling
profile `c` of `E`, the annulus-box core excess of `D` normalized by `c` has the moments of
`S15.AnnulusCoreMomentsInput` (the exact input of `t13cdf_cappedSpanEnvelope_pair_of_xfer`, whose
`hmD`/`hmE` are its instances at `(D, E)` and `(E, E)`). -/
def T15ConvCoreMomentsField (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
    ∃ κ : ℝ, 0 < κ ∧ S15.AnnulusCoreMomentsInput p.ξ.1 c κ (i11Law p) id (i11Metric D)

/-- **The named remainder of field 3**: Lemma 13.14 near the boundary of the constraint
(`T15BoundarySpanInput`) for a canonical `PreStrong` rule `D` in the raw unit of a nonnegative
rescaling profile of a canonical `PreStrong` rule `E`, at some span constant. Not in the paper and
not in S15: both treat only geodesics with clearance (see the module docstring). -/
def T15ConvBoundarySpanField (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
    ∃ AB : ℝ, T15BoundarySpanInput (i11Law p) (i11Metric D) (i11RawUnit p c) AB

/-- **S15's capped span envelope for one pair on the corrected bundle**, at every span constant
above a threshold: T13-CDF's `t13cdf_cappedSpanEnvelope_pair_of_xfer` (A-copy), with S21's
sublevel locality from `t21r2_localSublevel_of_preStrong` and the core moments from
`T15ConvCoreMomentsField`. -/
theorem t15conv_s18CappedSpan (p : Parameters) (xfer : XferS11InputsA p)
    (hcore : T15ConvCoreMomentsField p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc0 : ∀ r, 0 ≤ c r) (hprof : I11RescalingProfile p E c) :
    ∃ AH₀ : ℝ, ∀ AH : ℝ, AH₀ ≤ AH →
      S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AH := by
  obtain ⟨κD, hκD, hmD⟩ := hcore D E hD hDpre hE hEpre c hc0 hprof
  obtain ⟨κE, hκE, hmE⟩ := hcore E E hE hEpre hE hEpre c hc0 hprof
  obtain ⟨AH₀, hAH⟩ := S15.t13cdf_cappedSpanEnvelope_pair_of_xferA15 xfer hD hDpre hE hEpre hprof
    (t21r2_localSublevel_of_preStrong p D hDpre) (t21r2_localSublevel_of_preStrong p E hEpre)
    hκD hκE hmD hmE
  exact ⟨AH₀, fun AH h => (hAH AH AH h h).1⟩

/-- **Field 3 of `Theorem12OpenInputs6` (`cappedSpan`)** on the corrected transfer bundle, from
the annulus-box core moments (`T15ConvCoreMomentsField`) and the named boundary remainder
(`T15ConvBoundarySpanField`). -/
theorem t15conv_cappedSpanField (p : Parameters) (xfer : XferS11InputsA p)
    (hcore : T15ConvCoreMomentsField p) (hbdry : T15ConvBoundarySpanField p) :
    ASM5CappedSpanField p := by
  intro D E hD hDpre hE hEpre c hc0 hprof
  obtain ⟨AH₀, hAH⟩ := t15conv_s18CappedSpan p xfer hcore hD hDpre hE hEpre hc0 hprof
  obtain ⟨AB, hB⟩ := hbdry D E hD hDpre hE hEpre c hc0 hprof
  have hs : ∀ r z h, 0 ≤ i11RawUnit p c r z h := fun r z h =>
    mul_nonneg (hc0 r) (Real.exp_pos _).le
  set A₀ : ℝ := max (max AH₀ AB) 1 with hA₀
  refine ⟨A₀, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  exact t15conv_asm5CappedSpan_of_parts
    (hAH A₀ ((le_max_left _ _).trans (le_max_left _ _)))
    (t15conv_boundarySpan_mono hs ((le_max_right _ _).trans (le_max_left _ _)) hB)

/-! ## 3. The clearance form (what the paper proves and SV-18.5 uses) -/

/-- **Field 3 in the clearance form**: as `ASM5CappedSpanField`, with S15's
`S18CappedSpanEnvelopeInput` (geodesics keeping clearance `ρR` from the complement of
`K_{0,R}`; the form `S15.capped_density_of_buffered_capped` consumes) in place of
`ASM5CappedSpanEnvelopeInput`. -/
def T15ConvCappedSpanFieldC (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
    ∃ A₀ : ℝ, 0 < A₀ ∧ S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) A₀

/-- **The clearance form of field 3, proved** from the corrected transfer bundle and the core
moments only (every `d`). -/
theorem t15conv_cappedSpanFieldC (p : Parameters) (xfer : XferS11InputsA p)
    (hcore : T15ConvCoreMomentsField p) : T15ConvCappedSpanFieldC p := by
  intro D E hD hDpre hE hEpre c hc0 hprof
  obtain ⟨AH₀, hAH⟩ := t15conv_s18CappedSpan p xfer hcore hD hDpre hE hEpre hc0 hprof
  exact ⟨max AH₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _), hAH _ (le_max_left _ _)⟩

/-- S01's capped envelope implies S15's (clearance) envelope, for nonnegative units (the cap
`Lcap ≤ 0` only admits the trivial geodesic). -/
theorem t15conv_s18CappedSpan_of_asm5 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Ω → ExtMetric (Space d)} {s : ℝ → Space d → Ω → ℝ} {AH : ℝ}
    (hs : ∀ r z ω, 0 ≤ s r z ω) (h : ASM5CappedSpanEnvelopeInput P A s AH) :
    S18CappedSpanEnvelopeInput P A s AH := by
  intro Lcap ρ hρ
  rcases le_or_gt Lcap 0 with hL | hL
  · refine ⟨0, 1, one_pos, fun R hR ε _ _ => ?_⟩
    have hempty : {ω | ¬ CappedSpanEvent (A ω) (fun r z => s r z ω) AH Lcap ρ R ε (s R 0 ω)} =
        ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun ω hω => hω ?_
      intro L Q hgeo _ hcap _ t ht h0 _
      have hL0 : 0 ≤ L := hgeo.1.1
      have hLle : L ≤ 0 := hcap.trans (mul_nonpos_of_nonpos_of_nonneg hL (hs R 0 ω))
      have hLz : L = 0 := le_antisymm hLle hL0
      have ht0 : t = 0 := by
        rw [hLz] at ht
        exact le_antisymm (by linarith [ht.2]) (by linarith [ht.1])
      subst ht0
      rw [dist_self] at h0
      exact absurd h0 (not_le.mpr (mul_pos hρ hR))
    rw [hempty, measure_empty]
    positivity
  · obtain ⟨Cs, as, has, hS⟩ := h Lcap ρ hL hρ
    refine ⟨Cs, as, has, fun R hR ε hε hε64 => le_trans (measure_mono ?_) (hS R hR ε hε hε64)⟩
    intro ω hω hall
    apply hω
    intro L Q hgeo hunit hcap _ t ht h0 hLd
    exact hall L Q hgeo hunit hcap t ht h0 hLd

/-- S01's field 3 implies its clearance form (so `T15ConvCappedSpanFieldC` is weaker). -/
theorem t15conv_cappedSpanFieldC_of_asm5 {p : Parameters} (h : ASM5CappedSpanField p) :
    T15ConvCappedSpanFieldC p := by
  intro D E hD hDpre hE hEpre c hc0 hprof
  obtain ⟨A₀, hA₀, hS⟩ := h D E hD hDpre hE hEpre c hc0 hprof
  exact ⟨A₀, hA₀, t15conv_s18CappedSpan_of_asm5
    (fun r z h => mul_nonneg (hc0 r) (Real.exp_pos _).le) hS⟩

/-! ## 4. Both fields from fields 1–2 of `Theorem12OpenInputs6` -/

/-- **Fields 3–4 of `Theorem12OpenInputs6`** from its fields 1–2 (through
`asm6_xferS11InputsA`), the local Lemma 12.9, the annulus-box core moments and the named
boundary remainder of Lemma 13.14. -/
theorem t15conv_fields34 (p : Parameters) (hQ : 0 < Q p) (hb : S10yConvBernsteinInputs p)
    (hs : S11.S11StdCappedInput p) (hL : S15.I11LocalShellInput p)
    (hcore : T15ConvCoreMomentsField p) (hbdry : T15ConvBoundarySpanField p) :
    ASM5CappedSpanField p ∧ ASM5CappedOccupationField p :=
  ⟨t15conv_cappedSpanField p (asm6_xferS11InputsA p hQ hb hs) hcore hbdry,
    t15conv_cappedOccupationField p (asm6_xferS11InputsA p hQ hb hs) hL⟩

end PositiveQMetric.S01

#print axioms PositiveQMetric.S01.t15conv_cappedOccupation_iff
#print axioms PositiveQMetric.S01.t15conv_cappedOccupationField
#print axioms PositiveQMetric.S01.t15conv_boundarySpan_mono
#print axioms PositiveQMetric.S01.t15conv_two_exp_le
#print axioms PositiveQMetric.S01.t15conv_asm5CappedSpan_of_parts
#print axioms PositiveQMetric.S01.t15conv_s18CappedSpan
#print axioms PositiveQMetric.S01.t15conv_cappedSpanField
#print axioms PositiveQMetric.S01.t15conv_cappedSpanFieldC
#print axioms PositiveQMetric.S01.t15conv_s18CappedSpan_of_asm5
#print axioms PositiveQMetric.S01.t15conv_cappedSpanFieldC_of_asm5
#print axioms PositiveQMetric.S01.t15conv_fields34
