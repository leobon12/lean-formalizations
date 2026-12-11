import PositiveQMetric.S21.UnitDecouple

/-!
# SV-21.3, input (a1): a Polish code space for lower semicontinuous functions

`S21LocalCodeInput` asks for a Polish code space `S` with a jointly lower semicontinuous
evaluation. One choice works for every lower semicontinuous function on a second-countable
space `X`. Take the Polish space `S21LscCode = (ℚ × ℕ → ℝ)` and a fixed enumeration
`B : ℕ → Set X` of a countable basis (padded with `∅`). The code of `f` puts `1` at those
`(q, n)` with `B n ⊆ {f > q}` and `0` elsewhere. The evaluation is
`ev s x = sup {q : 0 < s (q,n), x ∈ B n}`:

* `s21_lscEval_lsc`: `(s, x) ↦ ev s x` is jointly lower semicontinuous;
* `s21_lscEval_encode`: `ev (code f) = f` for every lower semicontinuous `f`;
* `s21_localCodeInput_of_lsc`: `S21LocalCodeInput` with this code space follows from an
  a.s. lower semicontinuous version of the normalized internal metric. That version must
  have measurable sublevel-containment events `{g | B n ⊆ {f_g > q}}` for the field modulo
  constants on `U` (countably many events per `U`).

* `s21_chainAnnularMetricLocality_of_sublevel`: for the compact annular chain regions the
  lower semicontinuity is S15's `lowerSemicontinuous_internalEDist_compact`
  (`s21_normLocalRho_lsc`), so input (a) follows from the retained core moments and
  `S21LocalSublevelInput` alone. That input asks that, for open `U` and compact `A ⊆ U`,
  the countably many events `{g | B_n ⊆ {e^{-ξh_r(z)} ρ_A > q}}` be measurable for the field
  modulo constants on `U`.

So the only remaining part of (a1) is that measurability (locality of the internal metric
at the level of events). The code space and the lower semicontinuity are proved.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- The code space for lower semicontinuous functions. -/
abbrev S21LscCode : Type := ℚ × ℕ → ℝ

/-- An enumeration of a countable basis of `X`, padded with `∅`. -/
def s21BasisEnum (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] : ℕ → Set X :=
  Classical.choose (((countable_countableBasis X).insert ∅).exists_eq_range
    (Set.insert_nonempty _ _))

theorem s21BasisEnum_spec (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] :
    insert ∅ (countableBasis X) = range (s21BasisEnum X) :=
  Classical.choose_spec (((countable_countableBasis X).insert ∅).exists_eq_range
    (Set.insert_nonempty _ _))

theorem s21BasisEnum_isOpen (X : Type*) [TopologicalSpace X] [SecondCountableTopology X]
    (n : ℕ) : IsOpen (s21BasisEnum X n) := by
  have hmem : s21BasisEnum X n ∈ insert ∅ (countableBasis X) := by
    rw [s21BasisEnum_spec X]; exact mem_range_self n
  rcases hmem with h | h
  · rw [h]; exact isOpen_empty
  · exact (isBasis_countableBasis X).isOpen h

theorem s21BasisEnum_exists {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {W : Set X} (hW : IsOpen W) {x : X} (hx : x ∈ W) :
    ∃ n, x ∈ s21BasisEnum X n ∧ s21BasisEnum X n ⊆ W := by
  obtain ⟨v, hv, hxv, hvW⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx hW
  have hmem : v ∈ range (s21BasisEnum X) := by
    rw [← s21BasisEnum_spec X]; exact mem_insert_of_mem _ hv
  obtain ⟨n, rfl⟩ := hmem
  exact ⟨n, hxv, hvW⟩

/-- The evaluation of a code. -/
def s21LscEval {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (s : S21LscCode) (x : X) : ℝ≥0∞ :=
  ⨆ (i : ℚ × ℕ) (_ : 0 < s i) (_ : x ∈ s21BasisEnum X i.2), ENNReal.ofReal i.1

/-- The code of a function. -/
def s21LscEncode {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (f : X → ℝ≥0∞) : S21LscCode := fun i =>
  @ite ℝ (s21BasisEnum X i.2 ⊆ {x | ENNReal.ofReal i.1 < f x}) (Classical.dec _) 1 0

/-- **The evaluation is jointly lower semicontinuous.** -/
theorem s21_lscEval_lsc {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] :
    LowerSemicontinuous (fun q : S21LscCode × X => s21LscEval q.1 q.2) := by
  unfold s21LscEval
  refine lowerSemicontinuous_iSup fun i => ?_
  have hO : IsOpen {q : S21LscCode × X | 0 < q.1 i ∧ q.2 ∈ s21BasisEnum X i.2} := by
    refine IsOpen.inter ?_ ((s21BasisEnum_isOpen X i.2).preimage continuous_snd)
    have hc : Continuous fun q : S21LscCode × X => q.1 i :=
      (continuous_apply i).comp continuous_fst
    exact isOpen_lt continuous_const hc
  have heq : (fun q : S21LscCode × X =>
      ⨆ (_ : 0 < q.1 i) (_ : q.2 ∈ s21BasisEnum X i.2), ENNReal.ofReal i.1) =
      Set.indicator {q : S21LscCode × X | 0 < q.1 i ∧ q.2 ∈ s21BasisEnum X i.2}
        (fun _ => ENNReal.ofReal i.1) := by
    funext q
    by_cases h1 : 0 < q.1 i <;> by_cases h2 : q.2 ∈ s21BasisEnum X i.2 <;>
      simp [h1, h2, Set.indicator]
  rw [heq]
  exact hO.lowerSemicontinuous_indicator (by simp)

/-- **Every lower semicontinuous function is the evaluation of its code.** -/
theorem s21_lscEval_encode {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {f : X → ℝ≥0∞} (hf : LowerSemicontinuous f) (x : X) :
    s21LscEval (s21LscEncode f) x = f x := by
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => iSup_le fun hx => ?_
    have hsub : s21BasisEnum X i.2 ⊆ {y | ENNReal.ofReal i.1 < f y} := by
      by_contra hn
      simp [s21LscEncode, hn] at hi
    exact (hsub hx).le
  · refine le_of_forall_lt fun c hc => ?_
    obtain ⟨q, -, hcq, hqf⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hc
    have hW : IsOpen {y | ENNReal.ofReal q < f y} := hf.isOpen_preimage _
    obtain ⟨n, hxn, hnW⟩ := s21BasisEnum_exists hW (show x ∈ {y | ENNReal.ofReal q < f y} from hqf)
    have hle : ENNReal.ofReal q ≤ s21LscEval (s21LscEncode f) x := by
      refine le_iSup_of_le ((q, n) : ℚ × ℕ) (le_iSup_of_le ?_ (le_iSup_of_le hxn le_rfl))
      simp [s21LscEncode, hnW]
    exact lt_of_lt_of_le hcq hle


instance : PolishSpace S21LscCode := inferInstance
instance : BorelSpace S21LscCode := inferInstance

/-- **An a.s. lower semicontinuous version of the normalized internal metric with local
sublevel events**: for every open `U`, `A ⊆ U` and sphere `∂B(z,r) ⊆ U`, functions `f_g`,
lower semicontinuous on `Space × Space`, equal a.s. on `A × A` to `e^{-ξh_r(z)} ρ_A`, such that
each of the countably many events `{g | B n ⊆ {f_g > q}}` is measurable for the field modulo
constants on `U`. -/
def S21LscVersionInput (p : Parameters) (E : Rule p) : Prop :=
  ∀ U : Set (Space p.d), IsOpen U → ∀ A : Set (Space p.d), A ⊆ U →
    ∀ (z : Space p.d) (r : ℝ), 0 < r → Metric.sphere z r ⊆ U →
    ∃ f : Distribution p.d → (Space p.d × Space p.d → ℝ≥0∞),
      (∀ g, LowerSemicontinuous (f g)) ∧
      (∀ i : ℚ × ℕ, MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d) U]
        {g | s21BasisEnum (Space p.d × Space p.d) i.2 ⊆
          {q | ENNReal.ofReal (i.1 : ℝ) < f g q}}) ∧
      ∀ᵐ g ∂normLGFLaw p.d, ∀ x ∈ A, ∀ y ∈ A,
        f g (x, y) = ENNReal.ofReal (Real.exp (-p.ξ.1 * sphereAvg g r z)) *
          S15.localRho (E g).toExtMetric A x y

/-- **(a1) with the Cantor code space**, from `S21LscVersionInput`. -/
theorem s21_localCodeInput_of_lsc (p : Parameters) (E : Rule p) (h : S21LscVersionInput p E) :
    S21LocalCodeInput p E S21LscCode (fun s x y => s21LscEval s (x, y)) := by
  intro U hU A hA z r hr hS
  obtain ⟨f, hlsc, hmeas, heq⟩ := h U hU A hA z r hr hS
  refine ⟨fun g => s21LscEncode (f g), ?_, ?_⟩
  · have hcoord : ∀ i : ℚ × ℕ, Measurable[restrictionSigma (id : Distribution p.d →
        Distribution p.d) U] (fun g => s21LscEncode (f g) i) := by
      intro i
      have hfun : (fun g => s21LscEncode (f g) i) = fun g =>
          @ite ℝ (g ∈ {g | s21BasisEnum (Space p.d × Space p.d) i.2 ⊆
            {q | ENNReal.ofReal (i.1 : ℝ) < f g q}}) (Classical.dec _) 1 0 := by
        funext g
        by_cases hg : s21BasisEnum (Space p.d × Space p.d) i.2 ⊆
            {q | ENNReal.ofReal (i.1 : ℝ) < f g q}
        · simp [s21LscEncode, hg]
        · simp [s21LscEncode, hg]
      rw [hfun]
      exact Measurable.ite (hmeas i) measurable_const measurable_const
    letI : MeasurableSpace (Distribution p.d) :=
      restrictionSigma (id : Distribution p.d → Distribution p.d) U
    exact measurable_pi_iff.mpr hcoord
  · filter_upwards [heq] with g hg x hx y hy
    rw [s21_lscEval_encode (hlsc g)]
    exact hg x hx y hy


/-- The evaluation clause of the Theorem 1.2 forms for the code space `S21LscCode`. -/
theorem s21_lscCode_ev_lsc (d : ℕ) :
    LowerSemicontinuous (fun q : S21LscCode × (Space d × Space d) =>
      (fun (s : S21LscCode) (x y : Space d) => s21LscEval s (x, y)) q.1 q.2.1 q.2.2) :=
  s21_lscEval_lsc

/-- **Input (a) from an lsc version of the normalized internal metric and the retained core
moments**, with the concrete code space `S21LscCode`. -/
theorem s21_chainAnnularMetricLocality_of_lsc (p : Parameters) (E : Rule p)
    {C ε δ₀ ρ pH : ℝ} {ℓ : ℕ} {M' : ℝ≥0∞} (hρ : 0 < ρ) (hlsc : S21LscVersionInput p E)
    (hmom : S21ChainCoreMoments p E C ε δ₀ ρ ℓ pH M') :
    S21ChainAnnularMetricLocality p E C ε δ₀ ρ ℓ pH M' S21LscCode
      (fun s x y => s21LscEval s (x, y)) :=
  s21_chainAnnularMetricLocality_of_code p E hρ _ (s21_localCodeInput_of_lsc p E hlsc) hmom


/-- The normalized internal metric of a compact set is jointly lower semicontinuous
(S15's `lowerSemicontinuous_internalEDist_compact`, A.2). -/
theorem s21_normLocalRho_lsc (p : Parameters) (E : Rule p) (g : Distribution p.d)
    {A : Set (Space p.d)} (hA : IsCompact A) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    LowerSemicontinuous (fun q : Space p.d × Space p.d =>
      c * S15.localRho (E g).toExtMetric A q.1 q.2) := by
  have hL := S15.lowerSemicontinuous_internalEDist_compact (E g) hA
  intro q
  exact ((ENNReal.continuous_const_mul hc).continuousAt).comp_lowerSemicontinuousAt (hL q)
    (fun a b h => by show c * a ≤ c * b; gcongr)

/-- **Input (a1) reduced to measurability of sublevel events**: for every open `U`, compact
`A ⊆ U`, sphere `∂B(z,r) ⊆ U` and `(q, n)`, the event `{g | B_n ⊆ {e^{-ξh_r(z)} ρ_A > q}}` is
a.s. equal to an event measurable for the field modulo constants on `U`. -/
def S21LocalSublevelInput (p : Parameters) (E : Rule p) : Prop :=
  ∀ U : Set (Space p.d), IsOpen U → ∀ A : Set (Space p.d), IsCompact A → A ⊆ U →
    ∀ (z : Space p.d) (r : ℝ), 0 < r → Metric.sphere z r ⊆ U → ∀ i : ℚ × ℕ,
      ∃ T : Set (Distribution p.d),
        MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d) U] T ∧
        T =ᵐ[normLGFLaw p.d]
          {g | s21BasisEnum (Space p.d × Space p.d) i.2 ⊆ {q | ENNReal.ofReal (i.1 : ℝ) <
            ENNReal.ofReal (Real.exp (-p.ξ.1 * sphereAvg g r z)) *
              S15.localRho (E g).toExtMetric A q.1 q.2}}

/-- **Input (a) from the sublevel measurability and the retained core moments** (code space
`S21LscCode`; the lower semicontinuity is proved for every field). -/
theorem s21_chainAnnularMetricLocality_of_sublevel (p : Parameters) (E : Rule p)
    {C ε δ₀ ρ pH : ℝ} {ℓ : ℕ} {M' : ℝ≥0∞} (hρ : 0 < ρ) (hsub : S21LocalSublevelInput p E)
    (hmom : S21ChainCoreMoments p E C ε δ₀ ρ ℓ pH M') :
    S21ChainAnnularMetricLocality p E C ε δ₀ ρ ℓ pH M' S21LscCode
      (fun s x y => s21LscEval s (x, y)) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  intro R hR c
  obtain ⟨Yret, hdom, hm⟩ := hmom R hR c
  have hr₀ : 0 < ρ * R / 128 := by positivity
  have hd : (2 : ℝ) ≤ p.d := by exact_mod_cast hd2
  have hAc : ∀ k : ℕ, IsCompact ((HigherDimLFPP.DGZ.cbox c (64 * (ρ * R / 128 * 64⁻¹ ^ k)) \
      HigherDimLFPP.DGZ.obox c (ρ * R / 128 * 64⁻¹ ^ k)) ∩ cappedConstraint (0 : Space p.d) R) :=
    fun k => (s21_cappedConstraint_isCompact R).inter_left
      ((HigherDimLFPP.DGZ.isClosed_cbox _ _).sdiff (HigherDimLFPP.DGZ.isOpen_obox _ _))
  have hsph : ∀ k : ℕ, Metric.sphere c (ρ * R / 128 * 64⁻¹ ^ k) ⊆
      s21ChainNbhd c (ρ * R / 128) k := fun k => by
    have hrk : 0 < ρ * R / 128 * 64⁻¹ ^ k := by positivity
    unfold s21ChainNbhd
    exact s21_sphere_subset_ann c (by linarith) (by nlinarith)
  have hopen : ∀ k : ℕ, IsOpen (s21ChainNbhd c (ρ * R / 128) k) := fun k => by
    unfold s21ChainNbhd; exact HigherDimLQGMetric.isOpen_ann _ _ _
  set f : ℕ → Distribution p.d → Space p.d × Space p.d → ℝ≥0∞ := fun k g q =>
    ENNReal.ofReal (Real.exp (-p.ξ.1 * sphereAvg g (ρ * R / 128 * 64⁻¹ ^ k) c)) *
      S15.localRho (E g).toExtMetric ((HigherDimLFPP.DGZ.cbox c (64 * (ρ * R / 128 * 64⁻¹ ^ k)) \
        HigherDimLFPP.DGZ.obox c (ρ * R / 128 * 64⁻¹ ^ k)) ∩
          cappedConstraint (0 : Space p.d) R) q.1 q.2 with hf
  have key : ∀ (k : ℕ) (i : ℚ × ℕ), ∃ T : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (s21ChainNbhd c (ρ * R / 128) k)] T ∧
      T =ᵐ[normLGFLaw p.d] {g | s21BasisEnum (Space p.d × Space p.d) i.2 ⊆
        {q | ENNReal.ofReal (i.1 : ℝ) < f k g q}} := fun k i =>
    hsub (s21ChainNbhd c (ρ * R / 128) k) (hopen k) _ (hAc k)
      (s21_annRegion_subset_nbhd hd2 c hr₀ k (cappedConstraint (0 : Space p.d) R)) c
      (ρ * R / 128 * 64⁻¹ ^ k) (by positivity) (hsph k) i
  choose T hTm hTeq using key
  refine ⟨fun k g => fun i => @ite ℝ (g ∈ T k i) (Classical.dec _) 1 0, Yret, fun k => ?_,
    fun k => ?_, hdom, hm⟩
  · have hcoord : ∀ i : ℚ × ℕ, Measurable[restrictionSigma (id : Distribution p.d →
        Distribution p.d) (s21ChainNbhd c (ρ * R / 128) k)]
          (fun g => @ite ℝ (g ∈ T k i) (Classical.dec _) 1 0) := fun i =>
      Measurable.ite (hTm k i) measurable_const measurable_const
    letI : MeasurableSpace (Distribution p.d) :=
      restrictionSigma (id : Distribution p.d → Distribution p.d) (s21ChainNbhd c (ρ * R / 128) k)
    exact measurable_pi_iff.mpr hcoord
  · have hall : ∀ᵐ g ∂normLGFLaw p.d, ∀ i : ℚ × ℕ, (g ∈ T k i ↔ g ∈
        {g | s21BasisEnum (Space p.d × Space p.d) i.2 ⊆
          {q | ENNReal.ofReal (i.1 : ℝ) < f k g q}}) :=
      ae_all_iff.mpr fun i => (hTeq k i).mem_iff
    filter_upwards [hall] with g hg x _ y _
    have hcode : (fun i => @ite ℝ (g ∈ T k i) (Classical.dec _) 1 0) =
        s21LscEncode (f k g) := by
      funext i
      unfold s21LscEncode
      by_cases h : g ∈ T k i
      · rw [if_pos h, if_pos ((hg i).mp h)]
      · rw [if_neg h, if_neg (fun h' => h ((hg i).mpr h'))]
    have h1 : s21LscEval (s21LscEncode (f k g)) (x, y) = f k g (x, y) :=
      s21_lscEval_encode (s21_normLocalRho_lsc p E g (hAc k) _ ENNReal.ofReal_ne_top) (x, y)
    rw [← hcode] at h1
    exact h1

/-- **Theorem 1.2 for `d ≤ 3` with SV-21.3's inputs in their sharpest form**: the sublevel
measurability `S21LocalSublevelInput` of the canonical metric and the retained core moments
`S21ChainCoreMoments`; the code space `S21LscCode`, its lower semicontinuity, the block
inequality, the unit-ratio locality and the unit-window decoupling are proved. -/
theorem s21_theorem12_actual_sublevel_d3 (p : Parameters) (hQ : 0 < Q p) (hd3 : p.d ≤ 3)
    (exponent : ExponentStatement p)
    (annularExponent : AnnularExponentStatement p)
    (pointMoments : PointMomentsStatement p)
    (boundedComparison : BoundedComparisonStatement p)
    (quantitativeOutput : QuantitativeOutputStatement p)
    (connectors : ConnectorsStatement p)
    (construction : MetricConstructionStatement p)
    (determination : FieldDeterminationStatement p)
    (reconstruction : ReconstructionStatement p)
    (canonicalRigidity : CanonicalRigidityStatement p)
    (covariance : ExactCovarianceStatement p)
    (referenceLaw : ReferenceLawStatement p)
    (normalization : NormalizationStatement p)
    (geometry : GeometryStatement p)
    (hcomparison : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp →
      S21UpperComparisonInput (normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric))
    (hdens : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan →
      ∀ᵐ g ∂normLGFLaw p.d, LocalIntrinsicRationalDensityInput (Ecan g).toExtMetric)
    (hsub : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → S21LocalSublevelInput p Ecan)
    (hparts : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp → ∀ C : ℝ, 0 < C →
      (∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
        (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) →
      (∀ c : ℝ, 0 < c → c < C → 0 < normLGFLaw p.d
        {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) <
          (Ecan g).toExtMetric (x, y)}) →
      ∀ τ, 0 < normLGFLaw p.d
          (s21LocalTemplateEvent (le_trans (by norm_num) p.dimension)
            (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C τ) →
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M' : ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          -- locality of the annular cores, retained cores (block inequality: Lemma 2.3; unit ratios: proved)
          0 < δ₀ ∧ 0 < ℓ ∧ 1 < pH ∧ s21AnnularL p.d pH ≤ ℓ ∧ M' < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
              Real.exp (pH * (ℓ : ℝ)) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M') ∧
          -- the drift and terminal rates (small connector coefficient `κc`)
          1 + 2 * p.d * Real.log 64 ≤
            Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
          1 + 2 * p.d * Real.log 64 + 1 ≤
            2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
          -- `AH` dominates the unit ratio times the drift cap
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH ∧
          -- unit-ratio window: colour separation `s21UnitL` (decoupling proved for `d ≤ 3`)
          0 < ℓu ∧ 1 < pu ∧ s21UnitL p.d pu ≤ ℓu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧
          S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)) :
    Theorem12Statement p :=
  s21_theorem12_actual_annularMetric_d3 p hQ hd3 exponent annularExponent pointMoments
    boundedComparison quantitativeOutput connectors construction determination reconstruction
    canonicalRigidity covariance referenceLaw normalization geometry hcomparison hdens
    (fun Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ => by
      obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
        hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hLu, hΛ, htc⟩ :=
        hparts Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ
      exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', S21LscCode, inferInstance,
        inferInstance, inferInstance, inferInstance, fun s x y => s21LscEval s (x, y), haH, hAH2,
        hpStar, hκc, hlabel, hδ₀, hℓ, hpH, hLℓ, hM', hb, hcapb, s21_lscCode_ev_lsc p.d,
        fun ρ hρ => s21_chainAnnularMetricLocality_of_sublevel p Ecan hρ (hsub Ecan hcan hEs)
          (hmom ρ hρ),
        hrate, hβ, hAH, hℓu, hpu, hLu, hΛ, htc⟩)


/-- **Theorem 1.2 (all `d`) with SV-21.3's chain input in its sharpest form**
(`S21LocalSublevelInput` and `S21ChainCoreMoments`); the unit-window decoupling
`S21UnitWindowDecoupling` stays a hypothesis (it is proved for `d ≤ 3`:
`s21_theorem12_actual_sublevel_d3`). -/
theorem s21_theorem12_actual_sublevel (p : Parameters) (hQ : 0 < Q p)
    (exponent : ExponentStatement p)
    (annularExponent : AnnularExponentStatement p)
    (pointMoments : PointMomentsStatement p)
    (boundedComparison : BoundedComparisonStatement p)
    (quantitativeOutput : QuantitativeOutputStatement p)
    (connectors : ConnectorsStatement p)
    (construction : MetricConstructionStatement p)
    (determination : FieldDeterminationStatement p)
    (reconstruction : ReconstructionStatement p)
    (canonicalRigidity : CanonicalRigidityStatement p)
    (covariance : ExactCovarianceStatement p)
    (referenceLaw : ReferenceLawStatement p)
    (normalization : NormalizationStatement p)
    (geometry : GeometryStatement p)
    (hcomparison : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp →
      S21UpperComparisonInput (normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric))
    (hdens : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan →
      ∀ᵐ g ∂normLGFLaw p.d, LocalIntrinsicRationalDensityInput (Ecan g).toExtMetric)
    (hsub : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → S21LocalSublevelInput p Ecan)
    (hparts : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp → ∀ C : ℝ, 0 < C →
      (∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
        (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) →
      (∀ c : ℝ, 0 < c → c < C → 0 < normLGFLaw p.d
        {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) <
          (Ecan g).toExtMetric (x, y)}) →
      ∀ τ, 0 < normLGFLaw p.d
          (s21LocalTemplateEvent (le_trans (by norm_num) p.dimension)
            (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C τ) →
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M' : ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          -- locality of the annular cores, retained cores (block inequality: Lemma 2.3; unit ratios: proved)
          0 < δ₀ ∧ 0 < ℓ ∧ 1 < pH ∧ s21AnnularL p.d pH ≤ ℓ ∧ M' < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
              Real.exp (pH * (ℓ : ℝ)) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M') ∧
          -- the drift and terminal rates (small connector coefficient `κc`)
          1 + 2 * p.d * Real.log 64 ≤
            Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
          1 + 2 * p.d * Real.log 64 + 1 ≤
            2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
          -- `AH` dominates the unit ratio times the drift cap
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH ∧
          -- decoupling of the unit-ratio failures across levels, `Λ` beyond the threshold
          0 < ℓu ∧ 0 < pu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧ S21UnitWindowDecoupling p Λ ℓu pu ∧
          S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)) :
    Theorem12Statement p :=
  s21_theorem12_actual_annularMetric p hQ exponent annularExponent pointMoments
    boundedComparison quantitativeOutput connectors construction determination reconstruction
    canonicalRigidity covariance referenceLaw normalization geometry hcomparison hdens
    (fun Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ => by
      obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
        hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hΛ, hdec, htc⟩ :=
        hparts Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ
      exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', S21LscCode, inferInstance,
        inferInstance, inferInstance, inferInstance, fun s x y => s21LscEval s (x, y), haH, hAH2,
        hpStar, hκc, hlabel, hδ₀, hℓ, hpH, hLℓ, hM', hb, hcapb, s21_lscCode_ev_lsc p.d,
        fun ρ hρ => s21_chainAnnularMetricLocality_of_sublevel p Ecan hρ (hsub Ecan hcan hEs)
          (hmom ρ hρ),
        hrate, hβ, hAH, hℓu, hpu, hΛ, hdec, htc⟩)

end PositiveQMetric

#print axioms PositiveQMetric.s21BasisEnum_isOpen
#print axioms PositiveQMetric.s21BasisEnum_exists
#print axioms PositiveQMetric.s21_lscEval_lsc
#print axioms PositiveQMetric.s21_lscEval_encode
#print axioms PositiveQMetric.s21_localCodeInput_of_lsc
#print axioms PositiveQMetric.s21_lscCode_ev_lsc
#print axioms PositiveQMetric.s21_chainAnnularMetricLocality_of_lsc
#print axioms PositiveQMetric.s21_normLocalRho_lsc
#print axioms PositiveQMetric.s21_chainAnnularMetricLocality_of_sublevel
#print axioms PositiveQMetric.s21_theorem12_actual_sublevel_d3
#print axioms PositiveQMetric.s21_theorem12_actual_sublevel
