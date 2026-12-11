import PositiveQMetric.Interfaces.I14Inputs
import PositiveQMetric.Interfaces.I14RegularVariation
import PositiveQMetric.Interfaces.I10LinkRecovery
import PositiveQMetric.Interfaces.I10Inputs
import PositiveQMetric.S19.NormalizationScalar
import PositiveQMetric.S12.OriginalSpaceReconstruction
import PositiveQMetric.S11.BoundaryLimit
import LQGMetric.Prob.Median

/-!
# I14: Theorem 13.35 (normalization and full convergence) from the section results

Theorem 13.35, paper p. 87, text lines 4575–4620; Lemma 13.32, lines 4515–4533.

`i14_holds_of_interfaces` proves `Assembly.NormalizationStatement p` from the
predecessor interfaces I07 (connectors), I08 (subsequential compactness),
I09 (field determination, Proposition 13.10), I10 (reconstruction, 12.18) and
the single named input `I14OriginalSpaceGoodInput` (SV-12.18 on the projected
class). The proof follows the source:

1. **Lemma 13.32 at `R = 2`.** Exact covariance (1.4) plus constant Weyl scaling
   is the dilation identity of SV-19.4 with `k(r)=r^{ξQ}`
   (`i14_transformIdentity_of_covariance`), so PR-SV-19's fixed-radius theorem
   (`s19_fixed_radius_open_eq_closed`) applies; the intrinsic rational access
   (Proposition 12.7) is part of the good event.
2. **The normalizing internal variable converges** (13.35: "Buffered recovery
   gives the upper limit … Compact extraction … gives the lower limit, identified
   with the open-ball distance by (13.32)"): on every good field, deterministic,
   with Lemma 12.8's recovery `rationalLinkRecoveryInput_holds` (IF-10) and
   `s19_internal_tendsto_of_epigraph_recovery` (PR-SV-19)
   (`i14_reference_tendsto_of_good`).
3. **Median one** ("Its prelimit median is one; Portmanteau makes one a limiting
   median"): `i14_normalized_of_tendsto`.
4. **The canonical scalar is fixed** ("Lemma 13.34 then fixes the deterministic
   multiple in Proposition 13.31"): every subsequential coupled limit is a
   canonical `PreStrong` rule `E'` (I09, I10), `E' = cD` by I11, and both are
   median-one, so `c = 1` (`s19_normalized_canonical_unique`, PR-SV-19).
5. **Convergence of the whole family** ("All subsequences have one joint graph
   limit, and Proposition 13.10 gives convergence in probability"): the good
   event of SV-12.18 is already on the original field space, so for every cutoff
   sequence a further subsequence converges almost surely for the pinned field,
   and the law of the field transports this to every probability space.
6. **(1.8)** from the joint convergence: `i14_regular_variation`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open HigherDimLFPP.DGZ (obox cbox)

namespace PositiveQMetric.Interfaces

open Assembly

/-! ## Deterministic adapters -/

/-- The actual internal distance of the normalized prelimit metric in an open set
is the normalized constrained LFPP infimum. -/
theorem i14_normalizedApproximation_internal (p : Parameters) (ε c : Scale)
    (h : Distribution p.d) {V : Set (Space p.d)} (hV : IsOpen V) (x y : V) :
    (normalizedApproximation p.ξ.1 p.ρ ε c h).internal V (x, y) =
      ENNReal.ofReal c.1⁻¹ * lfppDistanceIn p.ξ.1 p.ρ ε h V x y := by
  set N := normalizedApproximation p.ξ.1 p.ρ ε c h
  have hzero : ∀ z, perturbationMollified p.ρ ε 0 z = 0 := by
    intro z
    have := mollify_addFun p.ρ ε h 0 z
    rw [HigherDimLQGMetric.addFun_zero] at this
    change mollify p.ρ ε (HigherDimLQGMetric.ofCont 0) z = 0
    linarith
  have hw : (fun z => Real.exp (p.ξ.1 * perturbationMollified p.ρ ε 0 z)) = fun _ => (1 : ℝ) := by
    funext z; rw [hzero, mul_zero, Real.exp_zero]
  have key := normalizedApproximation_weighted_internal p.ξ.1 p.ρ ε c h 0 hV x y
  rw [N.weighted_congr hw _ continuous_const _ (fun _ => one_pos),
    ExtMetric.internal_weighted_const N one_pos, ENNReal.ofReal_one, one_mul,
    HigherDimLQGMetric.addFun_zero] at key
  exact key

/-- Rational coordinates of the origin. -/
theorem i14_ratPt_zero (d : ℕ) : HigherDimLFPP.ratPt (0 : Fin d → ℚ) = 0 := by
  ext i; simp [HigherDimLFPP.ratPt]

/-- Rational coordinates of `e₁`. -/
def i14E1 (d : ℕ) : Fin d → ℚ := fun i => if (i : ℕ) = 0 then 1 else 0

theorem i14_ratPt_e1 (d : ℕ) : HigherDimLFPP.ratPt (i14E1 d) = HigherDimLFPP.e₁ d := by
  ext i
  simp only [HigherDimLFPP.ratPt, HigherDimLFPP.e₁, i14E1]
  split_ifs <;> simp

/-- **The normalizing internal variable converges on a good field** (Theorem
13.35, lines 4586–4590). Deterministic: on the original-space good event of
SV-12.18 with the normalizer `a_ε`, and given (13.32) for the limit at `R = 2`,
the normalized prelimit reference distance converges to the actual open-cube
internal distance of the limit. -/
theorem i14_reference_tendsto_of_good (p : Parameters) {ε : ℕ → Scale}
    {h : Distribution p.d} {M : MetricValue p}
    (hgood : OriginalSpaceGoodField p.ξ.1 p.ρ ε (fun n => i14Normalizer p (ε n)) h M)
    (hcube : s19_cubeEqualityEvent M.toExtMetric 2) :
    Tendsto (fun n => normalizedReference p (ε n) h) atTop
      (𝓝 (internal M (HigherDimLFPP.cube p.d) 0 (HigherDimLFPP.e₁ p.d))) := by
  obtain ⟨hlen, hballs, hdens, _hgerm, hepi, hrat⟩ := hgood
  set Dn : ℕ → ExtMetric (Space p.d) := fun n =>
    normalizedApproximation p.ξ.1 p.ρ (ε n) (i14Normalizer p (ε n)) h
  have hval : ∀ n, Continuous (Dn n).val := fun n =>
    continuous_normalizedApproximation_val p.ξ.1 p.ρ _ _ h
  have hrec := rationalLinkRecoveryInput_holds p.d Dn M hval
    (fun n => continuous_normalizedApproximation_pt p.ξ.1 p.ρ _ _ h)
    (fun n => normalizedApproximation_isLength p.ξ.1 p.ρ _ _ h) hepi hrat hlen hballs hdens
  have h0 : HigherDimLFPP.ratPt (0 : Fin p.d → ℚ) ∈ obox (0 : Space p.d) 2 := by
    rw [i14_ratPt_zero, ← s19_cube_eq_obox]; exact HigherDimLFPP.zero_mem_cube p.d
  have h1 : HigherDimLFPP.ratPt (i14E1 p.d) ∈ obox (0 : Space p.d) 2 := by
    rw [i14_ratPt_e1, ← s19_cube_eq_obox]; exact HigherDimLFPP.e₁_mem_cube p.d
  have hconv := s19_internal_tendsto_of_epigraph_recovery Dn M hval hepi hrec hcube
    (0 : Fin p.d → ℚ) (i14E1 p.d) h0 h1
  have hpre : ∀ n, (Dn n).internal (obox (0 : Space p.d) 2) (⟨_, h0⟩, ⟨_, h1⟩) =
      normalizedReference p (ε n) h := by
    intro n
    rw [i14_normalizedApproximation_internal p _ _ h (HigherDimLFPP.DGZ.isOpen_obox 0 2)]
    simp only [i14_ratPt_zero, i14_ratPt_e1, i14Normalizer_val]
    rw [← s19_cube_eq_obox, lfppDistanceIn_cube_eq]
    rfl
  have hlim : M.toExtMetric.internal (obox (0 : Space p.d) 2) (⟨_, h0⟩, ⟨_, h1⟩) =
      internal M (HigherDimLFPP.cube p.d) 0 (HigherDimLFPP.e₁ p.d) := by
    unfold ExtMetric.internal internal
    simp only [i14_ratPt_zero, i14_ratPt_e1]
    rw [s19_cube_eq_obox]
  simp only [hpre, hlim] at hconv
  exact hconv

/-! ## Median one -/

/-- (2.8): the normalized prelimit reference variable has median one under the
pinned law (definition of `a_ε` as the lower median). -/
theorem i14_prelimit_median_one (p : Parameters) (ε : Scale) :
    SupercriticalLQGUniqueness.IsMedian (HigherDimLQGMetric.normLGFLaw p.d)
      (normalizedReference p ε) 1 := by
  have hprob := s19_normLGFLaw_prob p
  set μ := HigherDimLQGMetric.normLGFLaw p.d
  set X : Distribution p.d → ℝ := internalPointDistance p.ξ.1 p.ρ ε
  have hXm : Measurable X := measurable_internalPointDistance p.ξ.1 p.ρ ε
  have ha : 0 < a p ε := (i01_holds p).1 ε
  have hmed : LQGMetric.IsMedian (μ.map X) (a p ε) := by
    have := LQGMetric.lowerMedian_eq_lowerMedianLaw (P := μ) hXm.aemeasurable
    have heq : a p ε = LQGMetric.lowerMedianLaw (μ.map X) := by
      rw [← this]; rfl
    have : IsProbabilityMeasure (μ.map X) :=
      (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 hprob
    rw [heq]; exact LQGMetric.isMedian_lowerMedianLaw
  obtain ⟨h1, h2⟩ := (LQGMetric.isMedian_map_iff hXm.aemeasurable).mp hmed
  have hY : ∀ h, normalizedReference p ε h = ENNReal.ofReal (X h / a p ε) := by
    intro h
    unfold normalizedReference
    rw [← ENNReal.ofReal_mul (inv_pos.mpr ha).le, div_eq_inv_mul]
  refine ⟨?_, ?_, ?_⟩
  · unfold normalizedReference
    exact (measurable_const.mul (ENNReal.measurable_ofReal.comp hXm)).aemeasurable
  · have hs : {h | normalizedReference p ε h ≤ 1} = {h | X h ≤ a p ε} := by
      ext h
      simp only [Set.mem_ofPred_eq, hY]
      rw [ENNReal.ofReal_le_one, div_le_one ha]
    rw [hs]; exact h1
  · have hs : {h | 1 ≤ normalizedReference p ε h} = {h | a p ε ≤ X h} := by
      ext h
      simp only [Set.mem_ofPred_eq, hY]
      rw [ENNReal.one_le_ofReal, one_le_div ha]
    rw [hs]; exact h2

/-- Portmanteau for medians: if the normalized prelimit reference variables of
the pinned field converge a.s. along some cutoff sequence to the reference
variable of a Borel rule, that rule is median-one normalized. -/
theorem i14_normalized_of_tendsto (p : Parameters) (D : Rule p) (hD : BorelRule D)
    {ε : ℕ → Scale}
    (hconv : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      Tendsto (fun n => normalizedReference p (ε n) h) atTop (𝓝 (reference D h))) :
    Normalized D := by
  have hprob := s19_normLGFLaw_prob p
  exact SupercriticalLQGUniqueness.B2.Median.isMedian_of_ae_tendsto _
    (fun n => normalizedReference p (ε n)) (reference D)
    (fun n => (i14_prelimit_median_one p (ε n)).1)
    (s19_measurable_reference p D hD).aemeasurable hconv 1
    (fun n => i14_prelimit_median_one p (ε n))

/-! ## Lemma 13.32 at `R = 2` for the canonical rule and its multiples -/

/-- (13.32) at `R = 2` for an exactly covariant `PreStrong` rule with intrinsic
rational access. -/
theorem i14_cube_equality (p : Parameters) (D : Rule p) (hPre : PreStrong p D)
    (hCov : ExactCovariance p D)
    (haccess : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      LocalIntrinsicRationalDensityInput (D h).toExtMetric) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, s19_cubeEqualityEvent (D h).toExtMetric 2 :=
  s19_fixed_radius_open_eq_closed p D hPre
    (fun s hs => ⟨s ^ (p.ξ.1 * Q p), Real.rpow_pos_of_pos hs _,
      i14_transformIdentity_of_covariance p D hPre hCov s hs⟩) haccess two_pos

/-- (13.32) passes to positive multiples. -/
theorem i14_cube_equality_smul {d : ℕ} (m m' : ExtMetric (Space d)) {c : ℝ} (hc : 0 < c)
    (h : ∀ x y, m (x, y) = ENNReal.ofReal c * m' (x, y)) (hm' : s19_cubeEqualityEvent m' 2) :
    s19_cubeEqualityEvent m 2 := by
  have := s19_cubeEqualityEvent_dilate m m' one_pos hc (fun x y => by simpa using h x y) hm'
  simpa using this

/-! ## Normalization of the given rule -/

/-- **Median one for the canonical rule** (Theorem 13.35, lines 4586–4591): along
the canonical extraction of `D` itself, SV-12.18's good event and (13.32) make
the prelimit normalizing variable converge to the reference variable of `D`. -/
theorem i14_normalized (p : Parameters) (hGood : I14OriginalSpaceGoodInput p) (D : Rule p)
    (hD : Canonical p D) (hPre : PreStrong p D) (hCov : ExactCovariance p D) :
    Normalized D ∧
      ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, s19_cubeEqualityEvent (D h).toExtMetric 2 := by
  obtain ⟨hB, ε, C, hC, hEq⟩ := hD
  obtain ⟨φ, -, hg⟩ := hGood ε C hC D hB hEq
  have hcube := i14_cube_equality p D hPre hCov (hg.mono fun _ hh => hh.2.2.1)
  refine ⟨i14_normalized_of_tendsto p D hB (ε := ε ∘ φ) ?_, hcube⟩
  filter_upwards [hg, hcube] with h hh hc
  exact i14_reference_tendsto_of_good p hh hc

/-! ## Every subsequential limit is `D` -/

/-- **Theorem 13.35, the scalar and the subsequences.** For every cutoff sequence
there is a deterministic subsequence along which almost every pinned field is
good (SV-12.18) for the metric `D h` of the given normalized canonical rule. -/
theorem i14_good_subsequence (p : Parameters)
    (hCompact : SubsequenceCompactness p) (hFD : FieldDeterminationStatement p)
    (hRec : ReconstructionStatement p) (rig : CanonicalRigidityStatement p)
    (hGood : I14OriginalSpaceGoodInput p) (D : Rule p) (hD : Canonical p D)
    (hPre : PreStrong p D) (hDn : Normalized D) (hreg : ReferenceLawRegular D)
    (hcubeD : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      s19_cubeEqualityEvent (D h).toExtMetric 2)
    (ε : ℕ → Scale) (hε : Tendsto ε atTop smallScales) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      OriginalSpaceGoodField p.ξ.1 p.ρ (ε ∘ φ) (fun n => i14Normalizer p (ε (φ n))) h (D h) := by
  have hprob := s19_normLGFLaw_prob p
  obtain ⟨φ₁, C, hφ₁, hC⟩ := hCompact ε hε
  obtain ⟨E, hEB, hEq⟩ := hFD (ε ∘ φ₁) C hC
  have hEcan : Canonical p E := ⟨hEB, _, C, hC, hEq⟩
  obtain ⟨E', hE'can, hE'pre, hE'eq⟩ := hRec E hEcan
  have hC' := hC
  obtain ⟨_, hCprob, _, hfieldm, hlaw, _, _⟩ := hC'
  have hE'C : ∀ᵐ ω ∂C.P, E' (C.field ω) = C.metric ω := by
    have h1 : ∀ᵐ ω ∂C.P, E' (C.field ω) = E (C.field ω) :=
      ae_of_ae_map hfieldm.aemeasurable (by rw [hlaw]; exact hE'eq)
    filter_upwards [h1, hEq] with ω e1 e2
    rw [e1, e2]
  obtain ⟨φ₂, hφ₂, hg⟩ := hGood (ε ∘ φ₁) C hC E' hE'pre.borel hE'C
  obtain ⟨c, hc, hcE⟩ := rig D E' hD hPre hE'can hE'pre
  have hcubeE' : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      s19_cubeEqualityEvent (E' h).toExtMetric 2 := by
    filter_upwards [hcubeD, hcE] with h hh he
    exact i14_cube_equality_smul (E' h).toExtMetric (D h).toExtMetric hc (fun x y => he x y) hh
  have hE'n : Normalized E' := by
    refine i14_normalized_of_tendsto p E' hE'pre.borel (ε := (ε ∘ φ₁) ∘ φ₂) ?_
    filter_upwards [hg, hcubeE'] with h hh hc
    exact i14_reference_tendsto_of_good p hh hc
  have hsame := s19_normalized_canonical_unique p rig D E' hD hPre hE'can hE'pre hDn hE'n hreg
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, ?_⟩
  filter_upwards [hg, hsame] with h hh he
  have hEh : E' h = D h := Subtype.ext (funext fun z => he z.1 z.2)
  rw [hEh] at hh
  exact hh

/-! ## The two convergence clauses -/

/-- On a good field, the literal (1.1)–(1.2) convergence of the normalized LFPP
distances (1.7). -/
theorem i14_epiConverges_of_good (p : Parameters) {ε : ℕ → Scale} {h : Distribution p.d}
    {M : MetricValue p}
    (hgood : OriginalSpaceGoodField p.ξ.1 p.ρ ε (fun n => i14Normalizer p (ε n)) h M) :
    EpiConverges (fun n => normalizedLFPP p (ε n) h) M := by
  have hepi := hgood.2.2.2.2.1
  have hlsc : ∀ n, LowerSemicontinuous (normalizedLFPP p (ε n) h) := fun n =>
    ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
      (continuous_lfppDistance p.ξ.1 p.ρ (ε n) h)).lowerSemicontinuous
  have hfun : ∀ n (z : Space p.d × Space p.d),
      normalizedApproximation p.ξ.1 p.ρ (ε n) (i14Normalizer p (ε n)) h z =
        normalizedLFPP p (ε n) h z := by
    intro n z
    rw [normalizedApproximation_apply]
    rfl
  have key := (epiConverges_iff_lscTendsto
    (fun n => (⟨normalizedLFPP p (ε n) h, hlsc n⟩ : Appendix.EpigraphFun (Space p.d × Space p.d)))
    ⟨M, M.2.2⟩).mpr (by
      unfold EpigraphConvergenceInput at hepi
      simp only [hfun] at hepi
      exact hepi)
  exact key

/-- **(1.7), and convergence of the normalizing variable.** -/
theorem i14_convergence (p : Parameters)
    (hCompact : SubsequenceCompactness p) (hFD : FieldDeterminationStatement p)
    (hRec : ReconstructionStatement p) (rig : CanonicalRigidityStatement p)
    (hGood : I14OriginalSpaceGoodInput p) (D : Rule p) (hD : Canonical p D)
    (hPre : PreStrong p D) (hDn : Normalized D) (hreg : ReferenceLawRegular D)
    (hcubeD : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      s19_cubeEqualityEvent (D h).toExtMetric 2) :
    JointConvergence p D ∧ ReferenceConvergence p D := by
  have hsub := i14_good_subsequence p hCompact hFD hRec rig hGood D hD hPre hDn hreg hcubeD
  constructor
  · intro Ω _ P _ h hh ε hε
    obtain ⟨φ, hφ, hg⟩ := hsub ε hε
    have hμ : ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d,
        EpiConverges (fun n => normalizedLFPP p (ε (φ n)) g) (D g) :=
      hg.mono fun g hgg => i14_epiConverges_of_good p hgg
    have hmap : P.map h = HigherDimLQGMetric.normLGFLaw p.d :=
      HigherDimLQGMetric.l9b_map_eq_normLGFLaw (s19_two_le_dim p) hh
    refine ⟨φ, hφ, ?_⟩
    filter_upwards [ae_of_ae_map hh.1.measurable.aemeasurable (by rw [hmap]; exact hμ)]
      with ω hω
    exact ⟨hω, fun ψ => tendsto_const_nhds⟩
  · intro Ω _ P _ h hh ε hε
    obtain ⟨φ, hφ, hg⟩ := hsub ε hε
    have hμ : ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d,
        Tendsto (fun n => normalizedReference p (ε (φ n)) g) atTop (𝓝 (reference D g)) := by
      filter_upwards [hg, hcubeD] with g hgg hc
      exact i14_reference_tendsto_of_good p hgg hc
    have hmap : P.map h = HigherDimLQGMetric.normLGFLaw p.d :=
      HigherDimLQGMetric.l9b_map_eq_normLGFLaw (s19_two_le_dim p) hh
    exact ⟨φ, hφ, ae_of_ae_map hh.1.measurable.aemeasurable (by rw [hmap]; exact hμ)⟩

/-! ## The interface -/

/-- **I14 from its predecessor interfaces and the SV-12.18 input.** Besides the
architecture's I01/I06/I11–I13 premises (inside `NormalizationStatement`),
Theorem 13.35's proof consumes tightness (I08 with I07's connectors), the Borel
version of Proposition 13.10 (I09) and the `PreStrong` reconstruction (I10). -/
theorem i14_holds_of_interfaces (p : Parameters)
    (connectors : ConnectorsStatement p) (construction : MetricConstructionStatement p)
    (determination : FieldDeterminationStatement p)
    (reconstruction : ReconstructionStatement p)
    (hGood : I14OriginalSpaceGoodInput p) : NormalizationStatement p := by
  intro normalizer estimates rigidity D hD hPre hCov hreg
  have hCompact : SubsequenceCompactness p :=
    construction normalizer estimates (connectors estimates)
  obtain ⟨hDn, hcubeD⟩ := i14_normalized p hGood D hD hPre hCov
  obtain ⟨hJ, hR⟩ := i14_convergence p hCompact determination reconstruction rigidity hGood
    D hD hPre hDn hreg hcubeD
  exact ⟨hDn, hJ, hR, i14_regular_variation p estimates D hPre hCov hJ⟩

/-- The SV-12.18 input of I14 implies IF-10's original-space input (the I10
version keeps an arbitrary normalizer and forgets the subsequence relation). -/
theorem i14_originalSpaceGood_to_i10 (p : Parameters) (hGood : I14OriginalSpaceGoodInput p) :
    I10OriginalSpaceGoodInput p := by
  intro _ D hD
  obtain ⟨hB, ε, C, hC, hEq⟩ := hD
  obtain ⟨φ, hφ, hg⟩ := hGood ε C hC D hB hEq
  exact ⟨ε ∘ φ, fun n => i14Normalizer p (ε (φ n)), hC.1.comp hφ.tendsto_atTop, hg⟩

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i14_normalizedApproximation_internal
#print axioms PositiveQMetric.Interfaces.i14_reference_tendsto_of_good
#print axioms PositiveQMetric.Interfaces.i14_prelimit_median_one
#print axioms PositiveQMetric.Interfaces.i14_normalized
#print axioms PositiveQMetric.Interfaces.i14_good_subsequence
#print axioms PositiveQMetric.Interfaces.i14_convergence
#print axioms PositiveQMetric.Interfaces.i14_holds_of_interfaces
#print axioms PositiveQMetric.Interfaces.i14_originalSpaceGood_to_i10
