import PositiveQMetric.S18.O1MeasUpper

/-!
# O1-Meas, part 5: the gate charts of a fixed certificate are universally measurable

A gate chart (`StrictGateAccess`, `GateAccessProperty`) quantifies over all curves `P : ℝ → X` of `E`-length
`≤ T` that enter a hole from outside the gate (or leave it), and asks for a contact point in the closed contact
set `Γ_E`. This file

* refines O17-Loc's arclength codes (`o1meas_code_of_arm`): the code of a curve of positive length visits
  `P((a, b])` at positive times and `P([a, b))` at times `< 1`, so the half-open entry/exit conditions and the
  half-open contact intervals transfer exactly;
* proves the **code forms** of both charts (`o1meas_strict_iff_code`, `o1meas_gate_iff_code`): quantification over
  speed-bounded codes `(P, c) ∈ C(I, X) × ℝ≥0` with `c ≤ T` (holes inside their gates; continuous coordinate map);
* proves that the code relations are **Borel** jointly in (data, code): the speed bound by Lemma A.9's rational
  tests, the half-open entry conditions as countable intersections of compact-open conditions, and the contact
  conclusions as countable unions of projections along the compact time interval of closed sets (the closed
  contact relation `o1meas_isClosed_gammaRel`, by A.2's lower semicontinuity and projection along the compact
  anchor set);
* hence the charts of a regular certificate are universally measurable (`o1meas_charts_umeas`) for any Borel
  family of metrics with continuous coordinate maps.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

local instance o1measChartLSCSC (d : ℕ) : SecondCountableTopology (LSCMetric (Space d)) :=
  TopologicalSpace.secondCountableTopology_induced _ _ _
local instance o1measChartCMS (d : ℕ) : MeasurableSpace C(unitInterval, Space d) := borel _
local instance o1measChartCBS (d : ℕ) : BorelSpace C(unitInterval, Space d) := ⟨rfl⟩
local instance o1measChartCPS (d : ℕ) : PolishSpace C(unitInterval, Space d) :=
  LQGMetric.polishSpace_continuousMap _ _

/-! ## §1. Refined arclength codes -/

section Code

variable {X : Type*} [TopologicalSpace X]

/-- **Refined codes of arms.** An `A`-curve of finite length with `A.val` continuous has a code with the same ends,
`A`-speed equal to its length, whose points at positive times come from `P((a, b])` and whose points at times
`< 1` come from `P([a, b))` (when the length is positive). -/
theorem o1meas_code_of_arm {A : ExtMetric X} (hval : Continuous A.val) {P : ℝ → X} {a b : ℝ}
    (hP : A.IsCurve P a b) (hfin : A.len P a b < ∞) :
    ∃ P' : C(unitInterval, X), P' 0 = P a ∧ P' 1 = P b ∧
      (∀ t : unitInterval, ∃ τ ∈ Icc a b, P' t = P τ ∧
        (0 < (t : ℝ) → 0 < (A.len P a b).toReal → a < τ) ∧
        ((t : ℝ) < 1 → 0 < (A.len P a b).toReal → τ < b)) ∧
      Appendix.MetricSpeedBound (fun x y => A (x, y)) (IccExtend zero_le_one P')
        (A.len P a b).toNNReal 0 1 := by
  have hab := hP.1
  have hfin' : curveLength (A.pt ∘ P) a b ≠ ∞ := hfin.ne
  set L : ℝ := (curveLength (A.pt ∘ P) a b).toReal with hLdef
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have himg := variationOnFromTo_image_Icc hab hP.2 hfin'
  have hlip := lipschitzOnWith_lengthParam hab hP.2 hfin'
  set G : ℝ → A.Space := lengthParam (A.pt ∘ P) a b with hGdef
  have hmapsL : ∀ t : unitInterval, L * (t : ℝ) ∈ Icc 0 L := fun t =>
    ⟨mul_nonneg hL0 t.2.1, mul_le_of_le_one_right hL0 t.2.2⟩
  have hGc : ContinuousOn G (Icc 0 L) := hlip.continuousOn
  have hcont : Continuous fun t : unitInterval => A.val (G (L * (t : ℝ))) := by
    refine hval.comp ?_
    refine hGc.comp_continuous (by fun_prop) hmapsL
  let P' : C(unitInterval, X) := ⟨fun t => A.val (G (L * (t : ℝ))), hcont⟩
  have hσa : variationOnFromTo (A.pt ∘ P) (Icc a b) a a = 0 := variationOnFromTo.self _ _ _
  have hσb : variationOnFromTo (A.pt ∘ P) (Icc a b) a b = L := by
    rw [variationOnFromTo.eq_of_le _ _ hab, inter_self]
    rfl
  have hGP : ∀ u ∈ Icc 0 L, ∃ τ ∈ Icc a b, A.val (G u) = P τ ∧
      variationOnFromTo (A.pt ∘ P) (Icc a b) a τ = u := by
    intro u hu
    rw [← himg] at hu
    obtain ⟨τ, hτ, rfl⟩ := hu
    exact ⟨τ, hτ, lengthParam_variationOnFromTo hfin' hτ, rfl⟩
  have hP'0 : P' 0 = P a := by
    show A.val (G (L * ((0 : unitInterval) : ℝ))) = P a
    rw [Set.Icc.coe_zero, mul_zero, ← hσa]
    exact lengthParam_variationOnFromTo hfin' ⟨le_rfl, hab⟩
  have hP'1 : P' 1 = P b := by
    show A.val (G (L * ((1 : unitInterval) : ℝ))) = P b
    rw [Set.Icc.coe_one, mul_one, ← hσb]
    exact lengthParam_variationOnFromTo hfin' ⟨hab, le_rfl⟩
  refine ⟨P', hP'0, hP'1, fun t => ?_, ?_⟩
  · obtain ⟨τ, hτ, hτP, hτσ⟩ := hGP _ (hmapsL t)
    refine ⟨τ, hτ, hτP, fun ht hLp => ?_, fun ht hLp => ?_⟩
    · rcases eq_or_lt_of_le hτ.1 with h | h
      · exfalso
        rw [← h, hσa] at hτσ
        have : 0 < L * (t : ℝ) := mul_pos hLp ht
        linarith
      · exact h
    · rcases eq_or_lt_of_le hτ.2 with h | h
      · exfalso
        rw [h, hσb] at hτσ
        have : L * (t : ℝ) < L * 1 := mul_lt_mul_of_pos_left ht hLp
        linarith
      · exact h
  · intro s hs t ht
    rw [IccExtend_of_mem _ _ hs, IccExtend_of_mem _ _ ht]
    have h1 := hlip (hmapsL ⟨s, hs⟩) (hmapsL ⟨t, ht⟩)
    show edist (G (L * s)) (G (L * t)) ≤ _
    refine h1.trans ?_
    rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq, Real.dist_eq,
      ← mul_sub, abs_mul, abs_of_nonneg hL0]
    apply le_of_eq
    congr 1

/-- A speed-bounded code is an `E`-curve on `[0, 1]` of length at most its speed. -/
theorem o1meas_curve_of_code (E : ExtMetric X) (P : C(unitInterval, X)) (c : ℝ≥0)
    (hs : Appendix.MetricSpeedBound (fun x y => E (x, y)) (IccExtend zero_le_one P) c 0 1) :
    E.IsCurve (IccExtend zero_le_one P) 0 1 ∧ E.len (IccExtend zero_le_one P) 0 1 ≤ c := by
  have hP : ∀ s t : unitInterval,
      E ((((fun u => (⟨P u, mem_univ _⟩ : (univ : Set X))) s : (univ : Set X)) : X),
        (((fun u => (⟨P u, mem_univ _⟩ : (univ : Set X))) t : (univ : Set X)) : X)) ≤ c * edist s t := by
    intro s t
    have h := hs s s.2 t t.2
    rw [IccExtend_val, IccExtend_val] at h
    refine h.trans (le_of_eq ?_)
    rw [Subtype.edist_eq, edist_dist, ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal]
  obtain ⟨h1, -, h3⟩ := o17loc_curve_of_speed (A := E) (K := univ)
    (fun u => (⟨P u, mem_univ _⟩ : (univ : Set X))) hP
  exact ⟨h1, h3⟩

end Code

/-! ## §2. Code forms of the charts -/

section CodeForm

variable {X : Type*} [TopologicalSpace X]

/-- **Code form of a strict gate chart.** -/
def O1MeasStrictCode (E : ExtMetric X) (outer hole Γ : Set X) (T : ℝ) : Prop :=
  ∀ (P : C(unitInterval, X)) (c : ℝ≥0),
    Appendix.MetricSpeedBound (fun x y => E (x, y)) (IccExtend zero_le_one P) c 0 1 → (c : ℝ) ≤ T →
    ((P 0 ∉ outer ∧ P 1 ∈ hole ∧ ∀ t : unitInterval, 0 < (t : ℝ) → P t ∈ outer) →
      ∃ s : unitInterval, (s : ℝ) < 1 ∧ P s ∈ Γ) ∧
    ((P 0 ∈ hole ∧ P 1 ∉ outer ∧ ∀ t : unitInterval, (t : ℝ) < 1 → P t ∈ outer) →
      ∃ s : unitInterval, 0 < (s : ℝ) ∧ P s ∈ Γ)

/-- **Code form of a (non-strict) gate chart.** -/
def O1MeasGateCode (E : ExtMetric X) (outer hole Γ : Set X) (T : ℝ) : Prop :=
  ∀ (P : C(unitInterval, X)) (c : ℝ≥0),
    Appendix.MetricSpeedBound (fun x y => E (x, y)) (IccExtend zero_le_one P) c 0 1 → (c : ℝ) ≤ T →
    ((P 0 ∉ outer ∧ P 1 ∈ hole ∧ ∀ t : unitInterval, 0 < (t : ℝ) → P t ∈ outer) ∨
      (P 0 ∈ hole ∧ P 1 ∉ outer ∧ ∀ t : unitInterval, (t : ℝ) < 1 → P t ∈ outer)) →
    ∃ s : unitInterval, P s ∈ Γ

omit [TopologicalSpace X] in
/-- The length of a curve bounded by `T` is finite and, if positive, bounded by `T` as a real. -/
theorem o1meas_len_facts {E : ExtMetric X} {P : ℝ → X} {a b T : ℝ}
    (hlen : E.len P a b ≤ ENNReal.ofReal T) :
    E.len P a b < ∞ ∧ (0 < (E.len P a b).toReal → (((E.len P a b).toNNReal : ℝ≥0) : ℝ) ≤ T) := by
  have hfin : E.len P a b < ∞ := hlen.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hfin, fun hpos => ?_⟩
  have hT : 0 ≤ T := by
    by_contra hT
    have h0 : ENNReal.ofReal T = 0 := ENNReal.ofReal_of_nonpos (le_of_not_ge hT)
    rw [h0, nonpos_iff_eq_zero] at hlen
    rw [hlen, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [ENNReal.coe_toNNReal_eq_toReal]
  exact ENNReal.toReal_le_of_le_ofReal hT hlen

omit [TopologicalSpace X] in
/-- A curve of length zero is constant at its ends. -/
theorem o1meas_ends_eq_of_len_zero {E : ExtMetric X} {P : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hfin : E.len P a b < ∞) (h0 : (E.len P a b).toReal = 0) : P a = P b := by
  have hz : E.len P a b = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).1 h0 with h | h
    · exact h
    · exact absurd h hfin.ne
  have := edist_le_curveLength (E.pt ∘ P) hab
  rw [show curveLength (E.pt ∘ P) a b = E.len P a b from rfl, hz, nonpos_iff_eq_zero] at this
  exact (E.eq_zero_iff _ _).1 this

/-- **The strict chart is its code form** (holes inside their gates, continuous coordinate map). -/
theorem o1meas_strict_iff_code {E : ExtMetric X} (hval : Continuous E.val) {outer hole Γ : Set X}
    (hho : hole ⊆ outer) (T : ℝ) :
    StrictGateAccess E outer hole Γ T ↔ O1MeasStrictCode E outer hole Γ T := by
  constructor
  · intro H P c hs hcT
    obtain ⟨hcurve, hlen⟩ := o1meas_curve_of_code E P c hs
    have hlenT : E.len (IccExtend zero_le_one P) 0 1 ≤ ENNReal.ofReal T := by
      refine hlen.trans ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hcT
    have hPc : ContinuousOn (IccExtend (zero_le_one' ℝ) P) (Icc 0 1) :=
      P.continuous.Icc_extend'.continuousOn
    obtain ⟨H1, H2⟩ := H (IccExtend zero_le_one P) 0 1 zero_le_one hPc hcurve hlenT
    have e0 : IccExtend (zero_le_one' ℝ) P 0 = P 0 := IccExtend_left _ _
    have e1 : IccExtend (zero_le_one' ℝ) P 1 = P 1 := IccExtend_right _ _
    refine ⟨fun ⟨h0, h1, hm⟩ => ?_, fun ⟨h0, h1, hm⟩ => ?_⟩
    · have hm' : MapsTo (IccExtend (zero_le_one' ℝ) P) (Ioc 0 1) outer := by
        intro τ hτ
        rw [IccExtend_of_mem _ _ ⟨hτ.1.le, hτ.2⟩]
        exact hm ⟨τ, hτ.1.le, hτ.2⟩ hτ.1
      obtain ⟨s, hs', hsΓ⟩ := H1 ⟨by rw [e0]; exact h0, by rw [e1]; exact h1, hm'⟩
      refine ⟨⟨s, hs'.1, hs'.2.le⟩, hs'.2, ?_⟩
      rw [IccExtend_of_mem _ _ ⟨hs'.1, hs'.2.le⟩] at hsΓ
      exact hsΓ
    · have hm' : MapsTo (IccExtend (zero_le_one' ℝ) P) (Ico 0 1) outer := by
        intro τ hτ
        rw [IccExtend_of_mem _ _ ⟨hτ.1, hτ.2.le⟩]
        exact hm ⟨τ, hτ.1, hτ.2.le⟩ hτ.2
      obtain ⟨s, hs', hsΓ⟩ := H2 ⟨by rw [e0]; exact h0, by rw [e1]; exact h1, hm'⟩
      refine ⟨⟨s, hs'.1.le, hs'.2⟩, hs'.1, ?_⟩
      rw [IccExtend_of_mem _ _ ⟨hs'.1.le, hs'.2⟩] at hsΓ
      exact hsΓ
  · intro H P a b hab hPc hP hlen
    obtain ⟨hfin, hT⟩ := o1meas_len_facts hlen
    by_cases hL : (E.len P a b).toReal = 0
    · have heq := o1meas_ends_eq_of_len_zero hab hfin hL
      refine ⟨fun ⟨h0, h1, _⟩ => absurd (heq ▸ hho h1) h0, fun ⟨h0, h1, _⟩ => absurd (heq ▸ hho h0) h1⟩
    have hLp : 0 < (E.len P a b).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hL)
    obtain ⟨P', hP'0, hP'1, hP't, hspeed⟩ := o1meas_code_of_arm hval hP hfin
    obtain ⟨H1, H2⟩ := H P' _ hspeed (hT hLp)
    refine ⟨fun ⟨h0, h1, hm⟩ => ?_, fun ⟨h0, h1, hm⟩ => ?_⟩
    · have hm' : ∀ t : unitInterval, 0 < (t : ℝ) → P' t ∈ outer := by
        intro t ht
        obtain ⟨τ, hτ, hτP, hτa, -⟩ := hP't t
        rw [hτP]
        exact hm ⟨hτa ht hLp, hτ.2⟩
      obtain ⟨s, hs1, hsΓ⟩ := H1 ⟨by rw [hP'0]; exact h0, by rw [hP'1]; exact h1, hm'⟩
      obtain ⟨τ, hτ, hτP, -, hτb⟩ := hP't s
      exact ⟨τ, ⟨hτ.1, hτb hs1 hLp⟩, hτP ▸ hsΓ⟩
    · have hm' : ∀ t : unitInterval, (t : ℝ) < 1 → P' t ∈ outer := by
        intro t ht
        obtain ⟨τ, hτ, hτP, -, hτb⟩ := hP't t
        rw [hτP]
        exact hm ⟨hτ.1, hτb ht hLp⟩
      obtain ⟨s, hs1, hsΓ⟩ := H2 ⟨by rw [hP'0]; exact h0, by rw [hP'1]; exact h1, hm'⟩
      obtain ⟨τ, hτ, hτP, hτa, -⟩ := hP't s
      exact ⟨τ, ⟨hτa hs1 hLp, hτ.2⟩, hτP ▸ hsΓ⟩

/-- **The non-strict chart is its code form** (holes inside their gates, continuous coordinate map). -/
theorem o1meas_gate_iff_code {E : ExtMetric X} (hval : Continuous E.val) {outer hole Γ : Set X}
    (hho : hole ⊆ outer) (T : ℝ) :
    GateAccessProperty E outer hole Γ T ↔ O1MeasGateCode E outer hole Γ T := by
  constructor
  · intro H P c hs hcT hcase
    obtain ⟨hcurve, hlen⟩ := o1meas_curve_of_code E P c hs
    have hlenT : E.len (IccExtend zero_le_one P) 0 1 ≤ ENNReal.ofReal T := by
      refine hlen.trans ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hcT
    have hPc : ContinuousOn (IccExtend (zero_le_one' ℝ) P) (Icc 0 1) :=
      P.continuous.Icc_extend'.continuousOn
    have e0 : IccExtend (zero_le_one' ℝ) P 0 = P 0 := IccExtend_left _ _
    have e1 : IccExtend (zero_le_one' ℝ) P 1 = P 1 := IccExtend_right _ _
    have hcase' : (IccExtend (zero_le_one' ℝ) P 0 ∉ outer ∧ IccExtend (zero_le_one' ℝ) P 1 ∈ hole ∧
        MapsTo (IccExtend (zero_le_one' ℝ) P) (Ioc 0 1) outer) ∨
        (IccExtend (zero_le_one' ℝ) P 0 ∈ hole ∧ IccExtend (zero_le_one' ℝ) P 1 ∉ outer ∧
        MapsTo (IccExtend (zero_le_one' ℝ) P) (Ico 0 1) outer) := by
      rw [e0, e1]
      rcases hcase with ⟨h0, h1, hm⟩ | ⟨h0, h1, hm⟩
      · refine Or.inl ⟨h0, h1, fun τ hτ => ?_⟩
        rw [IccExtend_of_mem _ _ ⟨hτ.1.le, hτ.2⟩]
        exact hm ⟨τ, hτ.1.le, hτ.2⟩ hτ.1
      · refine Or.inr ⟨h0, h1, fun τ hτ => ?_⟩
        rw [IccExtend_of_mem _ _ ⟨hτ.1, hτ.2.le⟩]
        exact hm ⟨τ, hτ.1, hτ.2.le⟩ hτ.2
    obtain ⟨s, hs', hsΓ⟩ := H (IccExtend zero_le_one P) 0 1 zero_le_one hPc hcurve hlenT hcase'
    refine ⟨⟨s, hs'⟩, ?_⟩
    rw [IccExtend_of_mem _ _ hs'] at hsΓ
    exact hsΓ
  · intro H P a b hab hPc hP hlen hcase
    obtain ⟨hfin, hT⟩ := o1meas_len_facts hlen
    by_cases hL : (E.len P a b).toReal = 0
    · have heq := o1meas_ends_eq_of_len_zero hab hfin hL
      rcases hcase with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩
      · exact absurd (heq ▸ hho h1) h0
      · exact absurd (heq ▸ hho h0) h1
    have hLp : 0 < (E.len P a b).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hL)
    obtain ⟨P', hP'0, hP'1, hP't, hspeed⟩ := o1meas_code_of_arm hval hP hfin
    have hcase' : (P' 0 ∉ outer ∧ P' 1 ∈ hole ∧ ∀ t : unitInterval, 0 < (t : ℝ) → P' t ∈ outer) ∨
        (P' 0 ∈ hole ∧ P' 1 ∉ outer ∧ ∀ t : unitInterval, (t : ℝ) < 1 → P' t ∈ outer) := by
      rw [hP'0, hP'1]
      rcases hcase with ⟨h0, h1, hm⟩ | ⟨h0, h1, hm⟩
      · refine Or.inl ⟨h0, h1, fun t ht => ?_⟩
        obtain ⟨τ, hτ, hτP, hτa, -⟩ := hP't t
        rw [hτP]
        exact hm ⟨hτa ht hLp, hτ.2⟩
      · refine Or.inr ⟨h0, h1, fun t ht => ?_⟩
        obtain ⟨τ, hτ, hτP, -, hτb⟩ := hP't t
        rw [hτP]
        exact hm ⟨hτ.1, hτb ht hLp⟩
    obtain ⟨s, hsΓ⟩ := H P' _ hspeed (hT hLp) hcase'
    obtain ⟨τ, hτ, hτP, -, -⟩ := hP't s
    exact ⟨τ, hτ, hτP ▸ hsΓ⟩

end CodeForm

/-! ## §3. The code relations are Borel -/

section Borel

variable {d : ℕ}

/-- The code parameters: a code and a speed. -/
abbrev O1MeasCW (d : ℕ) : Type := C(unitInterval, Space d) × ℝ≥0

/-- A metric together with code parameters. -/
abbrev O1MeasCZ (d : ℕ) : Type := LSCMetric (Space d) × O1MeasCW d

/-- **The closed contact relation**: `{(M, x) | x ∈ Γ_M}` is closed (A.2's lower semicontinuity of the constrained
speed infimum, jointly in the metric, and projection along the compact anchor set). -/
theorem o1meas_isClosed_gammaRel {K J H : Set (Space d)} (hK : IsCompact K) (hJ : IsClosed J)
    (hH : IsCompact H) (δ₀ : ℝ) :
    IsClosed {q : LSCMetric (Space d) × Space d |
      q.2 ∈ closedGateAccessSet q.1.toExtMetric K J H δ₀} := by
  have hD : LowerSemicontinuous (fun p : LSCMetric (Space d) × (Space d × Space d) =>
      p.1.toExtMetric (p.2.1, p.2.2)) := S17.lowerSemicontinuous_lscMetric_eval
  have hcsi := Appendix.lowerSemicontinuous_constrainedSpeedInf
    (fun (M : LSCMetric (Space d)) (x y : Space d) => M.toExtMetric (x, y)) hD hK
  have hC : IsClosed {p : LSCMetric (Space d) × (Space d × Space d) |
      Appendix.constrainedSpeedInf (fun x y => p.1.toExtMetric (x, y)) K p.2.1 p.2.2 ≤
        ENNReal.ofReal δ₀} :=
    hcsi.isClosed_preimage _
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH
  have hφ : Continuous (fun w : (LSCMetric (Space d) × Space d) × H =>
      ((w.1.1, (w.1.2, (w.2 : Space d))) : LSCMetric (Space d) × (Space d × Space d))) := by
    fun_prop
  have hC' := hC.preimage hφ
  have hP := isClosedMap_fst_of_compactSpace _ hC'
  have e : {q : LSCMetric (Space d) × Space d |
      q.2 ∈ closedGateAccessSet q.1.toExtMetric K J H δ₀} =
      {q : LSCMetric (Space d) × Space d | q.2 ∈ J} ∩
        Prod.fst '' ((fun w : (LSCMetric (Space d) × Space d) × H =>
          ((w.1.1, (w.1.2, (w.2 : Space d))) : LSCMetric (Space d) × (Space d × Space d))) ⁻¹'
          {p : LSCMetric (Space d) × (Space d × Space d) |
            Appendix.constrainedSpeedInf (fun x y => p.1.toExtMetric (x, y)) K p.2.1 p.2.2 ≤
              ENNReal.ofReal δ₀}) := by
    ext q
    constructor
    · rintro ⟨hqJ, y, hy, hle⟩
      exact ⟨hqJ, ⟨q, ⟨y, hy⟩⟩, hle, rfl⟩
    · rintro ⟨hqJ, ⟨q', y⟩, hle, rfl⟩
      exact ⟨hqJ, y.1, y.2, hle⟩
  rw [e]
  exact (hJ.preimage continuous_snd).inter hP

/-- **Contact along a code at times in a closed set** is a closed relation (projection along the compact time
interval). -/
theorem o1meas_isClosed_contactAt {Z : Type*} [TopologicalSpace Z] {Γ : Set (Z × Space d)}
    (hΓ : IsClosed Γ) {A : Set ℝ} (hA : IsClosed A) :
    IsClosed {q : Z × C(unitInterval, Space d) |
      ∃ t : unitInterval, (t : ℝ) ∈ A ∧ (q.1, q.2 t) ∈ Γ} := by
  have hφ : Continuous (fun w : (Z × C(unitInterval, Space d)) × unitInterval =>
      ((w.1.1, w.1.2 w.2) : Z × Space d)) :=
    continuous_fst.fst.prodMk (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd))
  have hT : IsClosed {w : (Z × C(unitInterval, Space d)) × unitInterval |
      (w.2 : ℝ) ∈ A ∧ ((w.1.1, w.1.2 w.2) : Z × Space d) ∈ Γ} :=
    (hA.preimage (continuous_subtype_val.comp continuous_snd)).inter (hΓ.preimage hφ)
  have e : {q : Z × C(unitInterval, Space d) |
      ∃ t : unitInterval, (t : ℝ) ∈ A ∧ (q.1, q.2 t) ∈ Γ} =
      Prod.fst '' {w : (Z × C(unitInterval, Space d)) × unitInterval |
        (w.2 : ℝ) ∈ A ∧ ((w.1.1, w.1.2 w.2) : Z × Space d) ∈ Γ} := by
    ext q
    constructor
    · rintro ⟨t, ht, htΓ⟩
      exact ⟨(q, t), ⟨ht, htΓ⟩, rfl⟩
    · rintro ⟨⟨q', t⟩, ⟨ht, htΓ⟩, rfl⟩
      exact ⟨t, ht, htΓ⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ hT

theorem o1meas_meas_pair : Measurable (fun q : O1MeasCZ d =>
    ((q.1, q.2.1) : LSCMetric (Space d) × C(unitInterval, Space d))) :=
  measurable_fst.prodMk measurable_snd.fst

/-- Contact at some time. -/
theorem o1meas_meas_contactAny {Γ : Set (LSCMetric (Space d) × Space d)} (hΓ : IsClosed Γ) :
    Measurable (fun q : O1MeasCZ d => ∃ s : unitInterval, (q.1, q.2.1 s) ∈ Γ) := by
  have hm : MeasurableSet ((fun q : O1MeasCZ d =>
      ((q.1, q.2.1) : LSCMetric (Space d) × C(unitInterval, Space d))) ⁻¹'
      {q' : LSCMetric (Space d) × C(unitInterval, Space d) |
        ∃ t : unitInterval, (t : ℝ) ∈ (univ : Set ℝ) ∧ (q'.1, q'.2 t) ∈ Γ}) :=
    (o1meas_isClosed_contactAt hΓ isClosed_univ).measurableSet.preimage o1meas_meas_pair
  have e : (fun q : O1MeasCZ d => ∃ s : unitInterval, (q.1, q.2.1 s) ∈ Γ) =
      (· ∈ (fun q : O1MeasCZ d =>
        ((q.1, q.2.1) : LSCMetric (Space d) × C(unitInterval, Space d))) ⁻¹'
        {q' : LSCMetric (Space d) × C(unitInterval, Space d) |
          ∃ t : unitInterval, (t : ℝ) ∈ (univ : Set ℝ) ∧ (q'.1, q'.2 t) ∈ Γ}) := by
    funext q
    apply propext
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨s, mem_univ _, hs⟩
    · rintro ⟨s, -, hs⟩
      exact ⟨s, hs⟩
  rw [e]
  exact hm.mem

/-- Contact strictly before the end. -/
theorem o1meas_meas_contactBefore {Γ : Set (LSCMetric (Space d) × Space d)} (hΓ : IsClosed Γ) :
    Measurable (fun q : O1MeasCZ d => ∃ s : unitInterval, (s : ℝ) < 1 ∧ (q.1, q.2.1 s) ∈ Γ) := by
  have hm : ∀ n : ℕ, MeasurableSet ((fun q : O1MeasCZ d =>
      ((q.1, q.2.1) : LSCMetric (Space d) × C(unitInterval, Space d))) ⁻¹'
      {q' : LSCMetric (Space d) × C(unitInterval, Space d) |
        ∃ t : unitInterval, (t : ℝ) ∈ Iic (1 - 1 / ((n : ℝ) + 1)) ∧ (q'.1, q'.2 t) ∈ Γ}) := fun n =>
    (o1meas_isClosed_contactAt hΓ isClosed_Iic).measurableSet.preimage o1meas_meas_pair
  have e : (fun q : O1MeasCZ d => ∃ s : unitInterval, (s : ℝ) < 1 ∧ (q.1, q.2.1 s) ∈ Γ) =
      fun q => ∃ n : ℕ, q ∈ (fun q : O1MeasCZ d =>
        ((q.1, q.2.1) : LSCMetric (Space d) × C(unitInterval, Space d))) ⁻¹'
        {q' : LSCMetric (Space d) × C(unitInterval, Space d) |
          ∃ t : unitInterval, (t : ℝ) ∈ Iic (1 - 1 / ((n : ℝ) + 1)) ∧ (q'.1, q'.2 t) ∈ Γ} := by
    funext q
    apply propext
    constructor
    · rintro ⟨s, hs, hsΓ⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hs)
      refine ⟨n, s, ?_, hsΓ⟩
      simp only [mem_Iic]
      linarith
    · rintro ⟨n, t, ht, htΓ⟩
      refine ⟨t, ?_, htΓ⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      simp only [mem_Iic] at ht
      linarith
  rw [e]
  exact Measurable.exists fun n => (hm n).mem

/-- Contact strictly after the start. -/
theorem o1meas_meas_contactAfter {Γ : Set (LSCMetric (Space d) × Space d)} (hΓ : IsClosed Γ) :
    Measurable (fun q : O1MeasCZ d => ∃ s : unitInterval, 0 < (s : ℝ) ∧ (q.1, q.2.1 s) ∈ Γ) := by
  have hm : ∀ n : ℕ, MeasurableSet ((fun q : O1MeasCZ d =>
      ((q.1, q.2.1) : LSCMetric (Space d) × C(unitInterval, Space d))) ⁻¹'
      {q' : LSCMetric (Space d) × C(unitInterval, Space d) |
        ∃ t : unitInterval, (t : ℝ) ∈ Ici (1 / ((n : ℝ) + 1)) ∧ (q'.1, q'.2 t) ∈ Γ}) := fun n =>
    (o1meas_isClosed_contactAt hΓ isClosed_Ici).measurableSet.preimage o1meas_meas_pair
  have e : (fun q : O1MeasCZ d => ∃ s : unitInterval, 0 < (s : ℝ) ∧ (q.1, q.2.1 s) ∈ Γ) =
      fun q => ∃ n : ℕ, q ∈ (fun q : O1MeasCZ d =>
        ((q.1, q.2.1) : LSCMetric (Space d) × C(unitInterval, Space d))) ⁻¹'
        {q' : LSCMetric (Space d) × C(unitInterval, Space d) |
          ∃ t : unitInterval, (t : ℝ) ∈ Ici (1 / ((n : ℝ) + 1)) ∧ (q'.1, q'.2 t) ∈ Γ} := by
    funext q
    apply propext
    constructor
    · rintro ⟨s, hs, hsΓ⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hs
      exact ⟨n, s, le_of_lt hn, hsΓ⟩
    · rintro ⟨n, t, ht, htΓ⟩
      refine ⟨t, ?_, htΓ⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      exact lt_of_lt_of_le this ht
  rw [e]
  exact Measurable.exists fun n => (hm n).mem

/-- The speed bound of a code is Borel (Lemma A.9's rational tests). -/
theorem o1meas_meas_speed : Measurable (fun q : O1MeasCZ d =>
    Appendix.MetricSpeedBound (fun x y => q.1.toExtMetric (x, y)) (IccExtend zero_le_one q.2.1) q.2.2 0 1) := by
  have hDt : ∀ q : O1MeasCZ d, LowerSemicontinuous (fun xy : Space d × Space d =>
      (fun (q : O1MeasCZ d) (x y : Space d) => q.1.toExtMetric (x, y)) q xy.1 xy.2) := by
    intro q
    have e : (fun xy : Space d × Space d =>
        (fun (q : O1MeasCZ d) (x y : Space d) => q.1.toExtMetric (x, y)) q xy.1 xy.2) =
        fun xy => q.1 xy := rfl
    rw [e]
    exact q.1.lowerSemicontinuous
  have hDm : Measurable (fun zxy : O1MeasCZ d × (Space d × Space d) =>
      (fun (q : O1MeasCZ d) (x y : Space d) => q.1.toExtMetric (x, y)) zxy.1 zxy.2.1 zxy.2.2) := by
    have hm : Measurable (fun zxy : O1MeasCZ d × (Space d × Space d) => (zxy.1.1, zxy.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    have h := o17loc_eval_measurable.comp hm
    exact h
  have h := Appendix.measurableSet_metricSpeedBound
    (fun (q : O1MeasCZ d) (x y : Space d) => q.1.toExtMetric (x, y))
    (fun q => IccExtend zero_le_one q.2.1) (fun q => q.2.2) zero_le_one hDt hDm
    (fun q => q.2.1.continuous.Icc_extend')
    (fun t => (continuous_eval_const _).measurable.comp measurable_snd.fst) measurable_snd.snd
  exact measurableSet_setOfPred.1 h

/-- The code relation of a strict chart (contact set read through the closed test). -/
def o1measStrictRel (outer hole K J H : Set (Space d)) (δ₀ T : ℝ) (q : O1MeasCZ d) : Prop :=
  Appendix.MetricSpeedBound (fun x y => q.1.toExtMetric (x, y)) (IccExtend zero_le_one q.2.1) q.2.2 0 1 →
    (q.2.2 : ℝ) ≤ T →
    ((q.2.1 0 ∉ outer ∧ q.2.1 1 ∈ hole ∧ ∀ t : unitInterval, 0 < (t : ℝ) → q.2.1 t ∈ outer) →
      ∃ s : unitInterval, (s : ℝ) < 1 ∧
        (q.1, q.2.1 s) ∈ {r : LSCMetric (Space d) × Space d |
          r.2 ∈ closedGateAccessSet r.1.toExtMetric K J H δ₀}) ∧
    ((q.2.1 0 ∈ hole ∧ q.2.1 1 ∉ outer ∧ ∀ t : unitInterval, (t : ℝ) < 1 → q.2.1 t ∈ outer) →
      ∃ s : unitInterval, 0 < (s : ℝ) ∧
        (q.1, q.2.1 s) ∈ {r : LSCMetric (Space d) × Space d |
          r.2 ∈ closedGateAccessSet r.1.toExtMetric K J H δ₀})

/-- The code relation of a (non-strict) chart. -/
def o1measGateRel (outer hole K J H : Set (Space d)) (δ₀ T : ℝ) (q : O1MeasCZ d) : Prop :=
  Appendix.MetricSpeedBound (fun x y => q.1.toExtMetric (x, y)) (IccExtend zero_le_one q.2.1) q.2.2 0 1 →
    (q.2.2 : ℝ) ≤ T →
    ((q.2.1 0 ∉ outer ∧ q.2.1 1 ∈ hole ∧ ∀ t : unitInterval, 0 < (t : ℝ) → q.2.1 t ∈ outer) ∨
      (q.2.1 0 ∈ hole ∧ q.2.1 1 ∉ outer ∧ ∀ t : unitInterval, (t : ℝ) < 1 → q.2.1 t ∈ outer)) →
    ∃ s : unitInterval,
      (q.1, q.2.1 s) ∈ {r : LSCMetric (Space d) × Space d |
        r.2 ∈ closedGateAccessSet r.1.toExtMetric K J H δ₀}

/-- The entry/exit atoms are Borel. -/
theorem o1meas_meas_atoms {outer hole : Set (Space d)} (hO : IsOpen outer) (hh : MeasurableSet hole) :
    Measurable (fun q : O1MeasCZ d => q.2.1 0 ∉ outer) ∧
    Measurable (fun q : O1MeasCZ d => q.2.1 1 ∉ outer) ∧
    Measurable (fun q : O1MeasCZ d => q.2.1 0 ∈ hole) ∧
    Measurable (fun q : O1MeasCZ d => q.2.1 1 ∈ hole) ∧
    Measurable (fun q : O1MeasCZ d => ∀ t : unitInterval, 0 < (t : ℝ) → q.2.1 t ∈ outer) ∧
    Measurable (fun q : O1MeasCZ d => ∀ t : unitInterval, (t : ℝ) < 1 → q.2.1 t ∈ outer) := by
  have ev : ∀ t : unitInterval, Measurable (fun q : O1MeasCZ d => q.2.1 t) := fun t =>
    (continuous_eval_const t).measurable.comp measurable_snd.fst
  have hOc : IsClosed {r : LSCMetric (Space d) × Space d | r.2 ∈ outerᶜ} :=
    hO.isClosed_compl.preimage continuous_snd
  refine ⟨((hO.measurableSet.preimage (ev 0)).mem).not, ((hO.measurableSet.preimage (ev 1)).mem).not,
    (hh.preimage (ev 0)).mem, (hh.preimage (ev 1)).mem, ?_, ?_⟩
  · have e : (fun q : O1MeasCZ d => ∀ t : unitInterval, 0 < (t : ℝ) → q.2.1 t ∈ outer) =
        fun q => ¬ ∃ s : unitInterval, 0 < (s : ℝ) ∧
          (q.1, q.2.1 s) ∈ {r : LSCMetric (Space d) × Space d | r.2 ∈ outerᶜ} := by
      funext q
      apply propext
      constructor
      · rintro H ⟨s, hs, hsO⟩
        exact hsO (H s hs)
      · intro H t ht
        by_contra hn
        exact H ⟨t, ht, hn⟩
    rw [e]
    exact (o1meas_meas_contactAfter hOc).not
  · have e : (fun q : O1MeasCZ d => ∀ t : unitInterval, (t : ℝ) < 1 → q.2.1 t ∈ outer) =
        fun q => ¬ ∃ s : unitInterval, (s : ℝ) < 1 ∧
          (q.1, q.2.1 s) ∈ {r : LSCMetric (Space d) × Space d | r.2 ∈ outerᶜ} := by
      funext q
      apply propext
      constructor
      · rintro H ⟨s, hs, hsO⟩
        exact hsO (H s hs)
      · intro H t ht
        by_contra hn
        exact H ⟨t, ht, hn⟩
    rw [e]
    exact (o1meas_meas_contactBefore hOc).not

/-- **The strict chart relation is Borel.** -/
theorem o1meas_strictRel_meas {outer hole K J H : Set (Space d)} (hO : IsOpen outer)
    (hh : MeasurableSet hole) (hK : IsCompact K) (hJ : IsClosed J) (hH : IsCompact H) (δ₀ T : ℝ) :
    Measurable (o1measStrictRel outer hole K J H δ₀ T) := by
  have hΓ := o1meas_isClosed_gammaRel hK hJ hH δ₀
  obtain ⟨a0, a1, b0, b1, m1, m2⟩ := o1meas_meas_atoms (d := d) hO hh
  have hcT : Measurable (fun q : O1MeasCZ d => (q.2.2 : ℝ) ≤ T) :=
    measurableSet_setOfPred.1 (measurableSet_le (measurable_coe_nnreal_real.comp measurable_snd.snd)
      measurable_const)
  exact o1meas_meas_speed.imp (hcT.imp (((a0.and (b1.and m1)).imp (o1meas_meas_contactBefore hΓ)).and
    ((b0.and (a1.and m2)).imp (o1meas_meas_contactAfter hΓ))))

/-- **The chart relation is Borel.** -/
theorem o1meas_gateRel_meas {outer hole K J H : Set (Space d)} (hO : IsOpen outer)
    (hh : MeasurableSet hole) (hK : IsCompact K) (hJ : IsClosed J) (hH : IsCompact H) (δ₀ T : ℝ) :
    Measurable (o1measGateRel outer hole K J H δ₀ T) := by
  have hΓ := o1meas_isClosed_gammaRel hK hJ hH δ₀
  obtain ⟨a0, a1, b0, b1, m1, m2⟩ := o1meas_meas_atoms (d := d) hO hh
  have hcT : Measurable (fun q : O1MeasCZ d => (q.2.2 : ℝ) ≤ T) :=
    measurableSet_setOfPred.1 (measurableSet_le (measurable_coe_nnreal_real.comp measurable_snd.snd)
      measurable_const)
  exact o1meas_meas_speed.imp (hcT.imp (((a0.and (b1.and m1)).or (b0.and (a1.and m2))).imp
    (o1meas_meas_contactAny hΓ)))

end Borel

/-! ## §4. The charts of a regular certificate are universally measurable -/

/-- Regularity of the chart data: Borel holes and compact (closed) cut neighbourhoods. -/
structure O1MeasChartReg {d : ℕ} (cert : WallCertificate (Space d)) : Prop where
  leafHole_meas : ∀ i, MeasurableSet (cert.leafHole i)
  cutHole_meas : ∀ R s, MeasurableSet (cert.cutHole R s)
  cutKc_compact : ∀ R s, IsCompact (cert.cutKc R s)
  cutJ_closed : ∀ R s, IsClosed (cert.cutJ R s)
  cutH_compact : ∀ R s, IsCompact (cert.cutH R s)

/-- The two gate-chart clauses of validity. -/
def O1MeasCharts {X : Type*} [MetricSpace X] (cert : WallCertificate X) (E : LSCMetric X) : Prop :=
  (∀ i, StrictGateAccess E.toExtMetric (cert.leafOuter i) (cert.leafHole i)
    (cert.leafΓ E.toExtMetric i) cert.T) ∧
  (∀ R s, GateAccessProperty E.toExtMetric (cert.cutOuter R s) (cert.cutHole R s)
    (cert.cutΓ E.toExtMetric R s) cert.T)

section Charts

variable {d : ℕ} {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]

/-- **The gate charts of a regular certificate are universally measurable** for any Borel family of metrics with
continuous coordinate maps. -/
theorem o1meas_charts_umeas (cert : WallCertificate (Space d)) (hreg : O1MeasChartReg cert)
    (Em : S → LSCMetric (Space d)) (hE : Measurable Em) (hval : ∀ s, Continuous (Em s).toExtMetric.val) :
    LQGMetric.UMeasurableSet {s | O1MeasCharts cert (Em s)} := by
  have hF : Measurable (fun x : S × O1MeasCW d => ((Em x.1, x.2) : O1MeasCZ d)) :=
    (hE.comp measurable_fst).prodMk measurable_snd
  have h1 : ∀ i, LQGMetric.UMeasurableSet {s | StrictGateAccess (Em s).toExtMetric (cert.leafOuter i)
      (cert.leafHole i) (cert.leafΓ (Em s).toExtMetric i) cert.T} := by
    intro i
    have hm : MeasurableSet {x : S × O1MeasCW d | o1measStrictRel (cert.leafOuter i) (cert.leafHole i)
        (cert.leafK i) (cert.leafJ i) (cert.leafH i) cert.δ₀ cert.T (Em x.1, x.2)} :=
      (o1meas_strictRel_meas (cert.leafOuter_open i) (hreg.leafHole_meas i) (cert.leafK_compact i)
        (cert.leafJ_compact i).isClosed (cert.leafH_compact i) cert.δ₀ cert.T).setOf.preimage hF
    have e : {s | StrictGateAccess (Em s).toExtMetric (cert.leafOuter i)
        (cert.leafHole i) (cert.leafΓ (Em s).toExtMetric i) cert.T} =
        {s | ∀ w : O1MeasCW d, (s, w) ∈ {x : S × O1MeasCW d | o1measStrictRel (cert.leafOuter i)
          (cert.leafHole i) (cert.leafK i) (cert.leafJ i) (cert.leafH i) cert.δ₀ cert.T (Em x.1, x.2)}} := by
      ext s
      rw [mem_ofPred_eq, mem_ofPred_eq, o1meas_strict_iff_code (hval s) (cert.leafHole_sub i)]
      exact ⟨fun H w => H w.1 w.2, fun H P c => H (P, c)⟩
    rw [e]
    exact LQGMetric.UMeasurableSet.setOf_forall hm
  have h2 : ∀ R b, LQGMetric.UMeasurableSet {s | GateAccessProperty (Em s).toExtMetric (cert.cutOuter R b)
      (cert.cutHole R b) (cert.cutΓ (Em s).toExtMetric R b) cert.T} := by
    intro R b
    have hm : MeasurableSet {x : S × O1MeasCW d | o1measGateRel (cert.cutOuter R b) (cert.cutHole R b)
        (cert.cutKc R b) (cert.cutJ R b) (cert.cutH R b) cert.δ₀ cert.T (Em x.1, x.2)} :=
      (o1meas_gateRel_meas (cert.cutOuter_open R b) (hreg.cutHole_meas R b) (hreg.cutKc_compact R b)
        (hreg.cutJ_closed R b) (hreg.cutH_compact R b) cert.δ₀ cert.T).setOf.preimage hF
    have e : {s | GateAccessProperty (Em s).toExtMetric (cert.cutOuter R b)
        (cert.cutHole R b) (cert.cutΓ (Em s).toExtMetric R b) cert.T} =
        {s | ∀ w : O1MeasCW d, (s, w) ∈ {x : S × O1MeasCW d | o1measGateRel (cert.cutOuter R b)
          (cert.cutHole R b) (cert.cutKc R b) (cert.cutJ R b) (cert.cutH R b) cert.δ₀ cert.T
            (Em x.1, x.2)}} := by
      ext s
      rw [mem_ofPred_eq, mem_ofPred_eq, o1meas_gate_iff_code (hval s) (cert.cutHole_sub R b)]
      exact ⟨fun H w => H w.1 w.2, fun H P c => H (P, c)⟩
    rw [e]
    exact LQGMetric.UMeasurableSet.setOf_forall hm
  have e : {s | O1MeasCharts cert (Em s)} =
      (⋂ i, {s | StrictGateAccess (Em s).toExtMetric (cert.leafOuter i)
        (cert.leafHole i) (cert.leafΓ (Em s).toExtMetric i) cert.T}) ∩
      ⋂ R, ⋂ b, {s | GateAccessProperty (Em s).toExtMetric (cert.cutOuter R b)
        (cert.cutHole R b) (cert.cutΓ (Em s).toExtMetric R b) cert.T} := by
    ext s
    simp only [O1MeasCharts, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  exact (LQGMetric.UMeasurableSet.iInter h1).inter
    (LQGMetric.UMeasurableSet.iInter fun R => LQGMetric.UMeasurableSet.iInter fun b => h2 R b)

end Charts

/-! ## §5. The rest event splits into the charts (null-measurable) and the insertion event -/

/-- The insertion clause of validity. -/
def O1MeasIns {X : Type*} [MetricSpace X] (cert : WallCertificate X) (E : LSCMetric X)
    (eligible : Set (X × X)) : Prop :=
  ∀ x y, (x, y) ∈ eligible → ∃ (p q : X)
      (left : Path (E.toExtMetric.pt x) (E.toExtMetric.pt p))
      (right : Path (E.toExtMetric.pt y) (E.toExtMetric.pt q))
      (tree : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q)),
      pathLength left ≠ ∞ ∧ pathLength right ≠ ∞ ∧ pathLength tree ≤ ENNReal.ofReal cert.LT ∧
      HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ E.toExtMetric.val) left ≤
        ENNReal.ofReal cert.η₀ ∧
      HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ E.toExtMetric.val) right ≤
        ENNReal.ofReal cert.η₀ ∧
      (∀ t, E.toExtMetric.val (tree t) ∈ cert.upperTube) ∧
      (∀ t, E.toExtMetric.val (left t) ∈ cert.Ui) ∧ (∀ t, E.toExtMetric.val (right t) ∈ cert.Ui) ∧
      (∀ t, E.toExtMetric.val (tree t) ∈ cert.Ui)

theorem o1meas_rest_iff {X : Type*} [MetricSpace X] (cert : WallCertificate X) (E : LSCMetric X)
    (eligible : Set (X × X)) :
    O1MeasRest cert E eligible ↔ O1MeasCharts cert E ∧ O1MeasIns cert E eligible :=
  ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

/-- **The chart event** of a fixed certificate at the placed label. -/
def o1measChartsEv (p : Parameters) (E : Rule p) (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d)
    (cert : S17.WallCertificate (Space p.d)) : Set (Distribution p.d) :=
  {h | O1MeasCharts cert (E (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h))}

/-- **The insertion event**: insertion for some contact set containing the eligible contacts, and a continuous
coordinate map for the recentred `D`. -/
def o1measIns (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (v : ℤ → Space p.d)
    (σ j : ℤ) (z : Space p.d) (τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d)))
    (cert : S17.WallCertificate (Space p.d)) : Set (Distribution p.d) :=
  {h | (∃ eX : Set (Space p.d × Space p.d),
      O1MeasIns cert (E (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h)) eX ∧
      ∀ PQ, (h, PQ) ∈ t18pdc3bEligible D ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
        (o1certPlaceC7S p.ξ.1 c c₁ τ (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))) →
        (PQ.1.1 0, PQ.2.1 1) ∈ eX) ∧
    Continuous (D (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h)).toExtMetric.val}

/-- **The rest event is charts ∩ insertion.** -/
theorem o1meas_rest_eq (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (v : ℤ → Space p.d)
    (σ j : ℤ) (z : Space p.d) (τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d)))
    (cert : S17.WallCertificate (Space p.d)) :
    o1measRest p D E c c₁ v σ j z τ cert =
      o1measChartsEv p E v σ j z cert ∩ o1measIns p D E c c₁ v σ j z τ cert := by
  ext h
  constructor
  · rintro ⟨⟨eX, hrest, hel⟩, hd⟩
    obtain ⟨hc, hi⟩ := (o1meas_rest_iff cert _ eX).1 hrest
    exact ⟨hc, ⟨eX, hi, hel⟩, hd⟩
  · rintro ⟨hc, ⟨eX, hi, hel⟩, hd⟩
    exact ⟨⟨eX, (o1meas_rest_iff cert _ eX).2 ⟨hc, hi⟩, hel⟩, hd⟩

/-- **The chart event of a `PreStrong` rule with almost surely bounded balls is null-measurable** (regular chart
data). Same modification as `o1meas_routesEv_nullMeasurable`. -/
theorem o1meas_chartsEv_nullMeasurable (p : Parameters) (E : Rule p) (hEpre : PreStrong p E)
    (hEB : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (v : ℤ → Space p.d) (σ j : ℤ)
    (z : Space p.d) (cert : S17.WallCertificate (Space p.d)) (hreg : O1MeasChartReg cert) :
    NullMeasurableSet (o1measChartsEv p E v σ j z cert) (i11Law p) := by
  obtain ⟨Good, hGood, hGv, -⟩ := t18wl_rule_good p E hEpre hEB
  set r : ℝ := (64 : ℝ) ^ (j + σ) with hr
  set w : Space p.d := z + v (j + σ) with hw
  set G₀ : Set (Distribution p.d) := (toMeasurable (i11Law p) {h | ¬ Good h})ᶜ with hG₀def
  have hG₀m : MeasurableSet G₀ := (measurableSet_toMeasurable _ _).compl
  have hG₀G : ∀ h ∈ G₀, Good h := fun h hh => by
    by_contra hn
    exact hh (subset_toMeasurable _ _ hn)
  have hG₀ae : ∀ᵐ h ∂i11Law p, h ∈ G₀ := by
    have h0 : i11Law p (toMeasurable (i11Law p) {h | ¬ Good h}) = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.1 hGood
    rw [ae_iff]
    simpa [hG₀def] using h0
  obtain ⟨h₀, hh₀⟩ := hG₀ae.exists
  have hrec : Measurable (t18wlRec r w : Distribution p.d → Distribution p.d) :=
    ((i11_isNormalizedLGF_id p).1.addConst (measurable_sphereAvg_left r w).neg).measurable
  classical
  let E' : Distribution p.d → LSCMetric (Space p.d) :=
    fun h => if h ∈ G₀ then E (t18wlRec r w h) else E (t18wlRec r w h₀)
  have hE'm : Measurable E' :=
    Measurable.ite hG₀m ((s18_measurable_rule hEpre.borel).comp hrec) measurable_const
  have hvE' : ∀ h, Continuous (E' h).toExtMetric.val := by
    intro h
    by_cases hh : h ∈ G₀
    · have e : E' h = E (t18wlRec r w h) := by simp [E', hh]
      rw [e]; exact hGv h (hG₀G h hh) r w
    · have e : E' h = E (t18wlRec r w h₀) := by simp [E', hh]
      rw [e]; exact hGv h₀ (hG₀G h₀ hh₀) r w
  have hU := o1meas_charts_umeas cert hreg E' hE'm hvE'
  refine (hU.nullMeasurableSet (i11Law p)).congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hG₀ae] with h hh
  have e : E' h = E (t18wlRec r w h) := by simp [E', hh]
  show O1MeasCharts cert (E' h) ↔ O1MeasCharts cert (E (t18wlRec r w h))
  rw [e]

end PositiveQMetric

#print axioms PositiveQMetric.o1meas_code_of_arm
#print axioms PositiveQMetric.o1meas_strict_iff_code
#print axioms PositiveQMetric.o1meas_gate_iff_code
#print axioms PositiveQMetric.o1meas_isClosed_gammaRel
#print axioms PositiveQMetric.o1meas_strictRel_meas
#print axioms PositiveQMetric.o1meas_gateRel_meas
#print axioms PositiveQMetric.o1meas_charts_umeas
#print axioms PositiveQMetric.o1meas_rest_eq
#print axioms PositiveQMetric.o1meas_chartsEv_nullMeasurable
