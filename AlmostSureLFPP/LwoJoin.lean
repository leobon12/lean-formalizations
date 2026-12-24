import AlmostSureLFPP.LwoCurve

/-!
# Step C10b, part 3: joining of arms, lengths of arms

`cod_join`, `cod_start`, `cod_len` (all arms).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal unitInterval

namespace AlmostSureLFPP.Lwo
variable {d : ℕ}

local instance lwoSecondMet' : SecondCountableTopology (LSCMetric (Space d)) := by
  have : MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : SecondCountableTopology (LSC d) := by
    let _ : MetricSpace (LSC d) := metrizableSpaceMetric _
    infer_instance
  exact LSCMetric.isEmbedding_toEpigraph.secondCountableTopology

/-- a curve and its speed -/
abbrev Cu (d : ℕ) : Type := C(I, Space d) × ℝ

theorem isOpen_bufS : IsOpen (bufS d) := (HigherDimLFPP.DGZ.isOpen_obox _ _).sdiff (isCompact_cbox _ _).isClosed

/-! ### Joining two arms -/

/-- from every `G`-arm to the `ρ`-neighbourhood of every `F`-arm, in `U`, at cost `≤ h + α len A + β len P` -/
def Join (z : Space d) (r : ℝ) (U : Set (Space d)) (h α β : ℝ≥0∞) (ρ : ℝ) (F G : ExtMetric (Space d)) : Prop :=
  ∀ (P : ℝ → Space d) (a b : ℝ) (A : ℝ → Space d) (a' b' : ℝ), IsArm F z r P a b → IsArm G z r A a' b' → intSetDist G U (tr A a' b') (nb ρ (tr P a b)) ≤ h + α * G.len A a' b' + β * F.len P a b

/-- the distance in `K` from the first curve to the `ρ`-neighbourhood of the second -/
def gapJ (K : Set (Space d)) (ρ : ℝ) (q : Sp d × (Cu d × Cu d)) : ℝ≥0∞ :=
  ⨅ t : I × I × cbox (0 : Space d) ρ, NonposCharge.intDist q.1.toExtMetric K (q.2.1.1 t.1) (q.2.2.1 t.2.1 + t.2.2)

theorem measurable_gapJ {K : Set (Space d)} (hK : IsCompact K) (ρ : ℝ) : Measurable (gapJ (d := d) K ρ) := by
  have : CompactSpace (cbox (0 : Space d) ρ) := isCompact_iff_compactSpace.1 (isCompact_cbox _ _)
  refine measurable_inf hK (X := Sp d × (Cu d × Cu d)) (Y := I × I × cbox (0 : Space d) ρ) (e := fun q => (q.1.1, (q.1.2.1.1 q.2.1, q.1.2.2.1 q.2.2.1 + (q.2.2.2 : Space d)))) ?_
  have e1 : Continuous fun q : (Sp d × (Cu d × Cu d)) × (I × I × cbox (0 : Space d) ρ) => q.1.2.1.1 q.2.1 :=
    ContinuousEval.continuous_eval.comp (f := fun q : (Sp d × (Cu d × Cu d)) × (I × I × cbox (0 : Space d) ρ) => (q.1.2.1.1, q.2.1)) (by fun_prop)
  have e2 : Continuous fun q : (Sp d × (Cu d × Cu d)) × (I × I × cbox (0 : Space d) ρ) => q.1.2.2.1 q.2.2.1 :=
    ContinuousEval.continuous_eval.comp (f := fun q : (Sp d × (Cu d × Cu d)) × (I × I × cbox (0 : Space d) ρ) => (q.1.2.2.1, q.2.2.1)) (by fun_prop)
  exact (by fun_prop : Continuous fun q : (Sp d × (Cu d × Cu d)) × (I × I × cbox (0 : Space d) ρ) => q.1.1).prodMk (e1.prodMk (e2.add (by fun_prop)))

theorem gapJ_eq (K : Set (Space d)) (ρ : ℝ) (M : Sp d) (p : Cu d × Cu d) : gapJ K ρ (M, p) = intSetDist M.toExtMetric K (range p.1.1) (nb ρ (range p.2.1)) := by
  refine le_antisymm (le_iInf₂ ?_) (le_iInf ?_)
  · rintro _ ⟨s, rfl⟩
    refine le_iInf₂ ?_
    rintro y ⟨_, ⟨t, rfl⟩, hy⟩
    refine iInf_le_of_le (s, t, ⟨y - p.2.1 t, fun i => by simpa using hy i⟩) (le_of_eq ?_)
    simp
  · rintro ⟨s, t, u, hu⟩
    exact iInf₂_le_of_le _ ⟨s, rfl⟩ (iInf₂_le _ ⟨_, ⟨t, rfl⟩, fun i => by simpa using hu i⟩)

theorem cod_join (z : Space d) (r : ℝ) {U : Set (Space d)} (hU : IsOpen U) (h α β : ℝ≥0∞) (ρ : ℝ) : Cod (Join z r U h α β ρ) := by
  obtain ⟨F, hF, h1, h2⟩ := exists_exhaustion hU
  let S : Set ((Sp d × Sp d) × (Cu d × Cu d)) := {q | Ar z r q.1.2.toExtMetric q.2.1 ∧ Ar z r q.1.1.toExtMetric q.2.2 ∧
    h + α * ENNReal.ofReal q.2.1.2 + β * ENNReal.ofReal q.2.2.2 < ⨅ n, gapJ (F n) ρ (q.1.2, q.2)}
  have hS : MeasurableSet S := by
    have m1 := ((isClosed_Ar z r).preimage (f := fun q : (Sp d × Sp d) × (Cu d × Cu d) => (q.1.2, q.2.1)) (by fun_prop)).measurableSet
    have m2 := ((isClosed_Ar z r).preimage (f := fun q : (Sp d × Sp d) × (Cu d × Cu d) => (q.1.1, q.2.2)) (by fun_prop)).measurableSet
    exact m1.inter (m2.inter (measurableSet_lt (by fun_prop) (Measurable.iInf fun n => (measurable_gapJ (hF n) ρ).comp (by fun_prop))))
  refine ⟨_, (An.of_meas hS).proj, fun M N hM hN => ?_⟩
  have e : ∀ p : Cu d × Cu d, ⨅ n, gapJ (F n) ρ (N, p) = intSetDist N.toExtMetric U (range p.1.1) (nb ρ (range p.2.1)) := fun p => by
    simp only [gapJ_eq]; exact intSetDist_open h1 h2 hN _ _
  constructor
  · rintro ⟨⟨p₁, p₂⟩, g₁, g₂, hlt⟩ H
    simp only at g₁ g₂ hlt
    rw [e] at hlt
    obtain ⟨a₁, l₁⟩ := g₁.isArm
    obtain ⟨a₂, l₂⟩ := g₂.isArm
    have h3 := H _ _ _ _ _ _ a₂ a₁
    rw [tr_ext, tr_ext] at h3
    exact absurd (h3.trans (by gcongr)) (not_le.2 hlt)
  · intro H
    simp only [Join, not_forall, not_le] at H
    obtain ⟨P, a, b, A, a', b', hP, hA, hlt⟩ := H
    obtain ⟨f₂, g₂, r₂, -⟩ := exists_Ar hM hP
    obtain ⟨f₁, g₁, r₁, -⟩ := exists_Ar hN hA
    refine ⟨((f₁, _), (f₂, _)), g₁, g₂, ?_⟩
    change _ < ⨅ n, gapJ (F n) ρ (N, _)
    rw [e]
    simp only [ENNReal.ofReal_toReal hA.finite, ENNReal.ofReal_toReal hP.finite]
    exact hlt.trans_le ((intSetDist_mono_left _ _ _ r₁).trans (intSetDist_mono_right _ _ _ (nb_mono le_rfl r₂)))

/-! ### A fixed compact set and an arm -/

theorem cod_start {U A₀ : Set (Space d)} (hU : IsOpen U) (hA₀ : IsCompact A₀) (h β : ℝ≥0∞) (ρ : ℝ) :
    Cod fun F G => ∀ (P : ℝ → Space d) (a b : ℝ), IsArm F 0 1 P a b → intSetDist G U A₀ (nb ρ (tr P a b)) ≤ h + β * F.len P a b := by
  obtain ⟨F, hF, h1, h2⟩ := exists_exhaustion hU
  have : CompactSpace (cbox (0 : Space d) ρ) := isCompact_iff_compactSpace.1 (isCompact_cbox _ _)
  have : CompactSpace A₀ := isCompact_iff_compactSpace.1 hA₀
  let g : ℕ → Sp d × Cu d → ℝ≥0∞ := fun n q => ⨅ t : A₀ × I × cbox (0 : Space d) ρ, NonposCharge.intDist q.1.toExtMetric (F n) t.1 (q.2.1 t.2.1 + t.2.2)
  have hg : ∀ n, Measurable (g n) := fun n => by
    refine measurable_inf (hF n) (X := Sp d × Cu d) (Y := A₀ × I × cbox (0 : Space d) ρ) (e := fun q => (q.1.1, ((q.2.1 : Space d), q.1.2.1 q.2.2.1 + (q.2.2.2 : Space d)))) ?_
    have e2 : Continuous fun q : (Sp d × Cu d) × (A₀ × I × cbox (0 : Space d) ρ) => q.1.2.1 q.2.2.1 :=
      ContinuousEval.continuous_eval.comp (f := fun q : (Sp d × Cu d) × (A₀ × I × cbox (0 : Space d) ρ) => (q.1.2.1, q.2.2.1)) (by fun_prop)
    exact (by fun_prop : Continuous fun q : (Sp d × Cu d) × (A₀ × I × cbox (0 : Space d) ρ) => q.1.1).prodMk ((by fun_prop : Continuous fun q : (Sp d × Cu d) × (A₀ × I × cbox (0 : Space d) ρ) => (q.2.1 : Space d)).prodMk (e2.add (by fun_prop)))
  have ge : ∀ n M p, g n (M, p) = intSetDist M.toExtMetric (F n) A₀ (nb ρ (range p.1)) := fun n M p => by
    refine le_antisymm (le_iInf₂ fun x hx => le_iInf₂ ?_) (le_iInf ?_)
    · rintro y ⟨_, ⟨t, rfl⟩, hy⟩
      refine iInf_le_of_le (⟨x, hx⟩, t, ⟨y - p.1 t, fun i => by simpa using hy i⟩) (le_of_eq ?_)
      simp
    · rintro ⟨⟨x, hx⟩, t, u, hu⟩
      exact iInf₂_le_of_le _ hx (iInf₂_le _ ⟨_, ⟨t, rfl⟩, fun i => by simpa using hu i⟩)
  let S : Set ((Sp d × Sp d) × Cu d) := {q | Ar 0 1 q.1.1.toExtMetric q.2 ∧ h + β * ENNReal.ofReal q.2.2 < ⨅ n, g n (q.1.2, q.2)}
  have hS : MeasurableSet S := by
    have m1 := ((isClosed_Ar (0 : Space d) 1).preimage (f := fun q : (Sp d × Sp d) × Cu d => (q.1.1, q.2)) (by fun_prop)).measurableSet
    exact m1.inter (measurableSet_lt (by fun_prop) (Measurable.iInf fun n => (hg n).comp (by fun_prop)))
  refine ⟨_, (An.of_meas hS).proj, fun M N hM hN => ?_⟩
  have e : ∀ p : Cu d, ⨅ n, g n (N, p) = intSetDist N.toExtMetric U A₀ (nb ρ (range p.1)) := fun p => by
    simp only [ge]; exact intSetDist_open h1 h2 hN _ _
  constructor
  · rintro ⟨p, g₁, hlt⟩ H
    simp only at g₁ hlt
    rw [e] at hlt
    obtain ⟨a₁, l₁⟩ := g₁.isArm
    have h3 := H _ _ _ a₁
    rw [tr_ext] at h3
    exact absurd (h3.trans (by gcongr)) (not_le.2 hlt)
  · intro H
    simp only [not_forall, not_le] at H
    obtain ⟨P, a, b, hP, hlt⟩ := H
    obtain ⟨f, g₁, r₁, -⟩ := exists_Ar hM hP
    refine ⟨(f, _), g₁, ?_⟩
    change _ < ⨅ n, g n (N, _)
    rw [e]
    simp only [ENNReal.ofReal_toReal hP.finite]
    exact hlt.trans_le (intSetDist_mono_right _ _ _ (nb_mono le_rfl r₁))

/-! ### Lengths of arms -/

theorem cod_len (z : Space d) (r : ℝ) (c : ℝ≥0∞) : Cod fun F _ => ∀ (P : ℝ → Space d) (a b : ℝ), IsArm F z r P a b → c ≤ F.len P a b := by
  let S : Set ((Sp d × Sp d) × Cu d) := {q | Ar z r q.1.1.toExtMetric q.2 ∧ ENNReal.ofReal q.2.2 < c}
  have hS : MeasurableSet S := ((isClosed_Ar z r).preimage (f := fun q : (Sp d × Sp d) × Cu d => (q.1.1, q.2)) (by fun_prop)).measurableSet.inter (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd)) measurable_const)
  refine ⟨_, (An.of_meas hS).proj, fun M N hM _ => ?_⟩
  constructor
  · rintro ⟨p, g₁, hlt⟩ H
    obtain ⟨a₁, l₁⟩ := g₁.isArm
    exact absurd ((H _ _ _ a₁).trans l₁) (not_le.2 hlt)
  · intro H
    simp only [not_forall, not_le] at H
    obtain ⟨P, a, b, hP, hlt⟩ := H
    obtain ⟨f, g₁, -⟩ := exists_Ar hM hP
    exact ⟨(f, _), g₁, by simpa only [ENNReal.ofReal_toReal hP.finite] using hlt⟩

end AlmostSureLFPP.Lwo
