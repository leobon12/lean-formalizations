import PositiveQMetric.Interfaces.TranslationLawCore
import PositiveQMetric.Interfaces.TransferLaw
import PositiveQMetric.S11.LFPPModel

/-!
# TRANS-1: translation covariance of canonical rules, from the LFPP construction

For a canonical rule `D` (`Assembly.Canonical`: Borel, and almost surely equal to the metric of
some joint coupled LFPP subsequential limit) and every deterministic shift `v`,

`D_h(x+v, y+v) = e^{ξ h_1(v)} D_{T_v h}(x, y)` for all `x, y`, `normLGFLaw`-almost surely,

where `T_v h = h(·+v) − h_1(v)` (`tl_canonical_shift`). No interface (I11, I12, I15) and no
section input is used. The proof:

1. `T_v` preserves the pinned law (F-0, Lemma 2.1 at `r = 1`).
2. Along a subsequence the spherical averages `(h_n)_1(v)` of the coupled fields converge a.s.
   (`tl_sphereAvg_subseq`).
3. The exact LFPP identity `a_ε⁻¹D^ε_{T_v h}(x,y) = e^{-ξ h_1(v)} a_ε⁻¹D^ε_h(x+v, y+v)`
   (same normalizer) turns the coupled limit into a second coupling with fields `T_v h_n` and
   limit `e^{-ξ h_1(v)} D(·+v, ·+v)`. Its prelimit pairs `(T_v h_n, D^n_{T_v h_n})` have the same
   law as `(h_n, D^n_{h_n})` because `T_v` preserves the law.
4. XFER-1's uniqueness of the joint limit law (`xfer_map_prod_eq_of_stable`, field-stable first
   coordinates and a.s. convergent epigraph coordinates) identifies the two limit laws on
   `Distribution × EpigraphFun`.
5. The graph `{(g, m) | epi (D g) = m}` of the Borel rule is a Borel set of full measure for the
   first law, hence for the second: `D_{T_v h} = e^{-ξ h_1(v)} D_h(·+v, ·+v)` a.s.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal symmDiff

namespace PositiveQMetric.Interfaces

open Assembly

local instance tlcEpiMeasurableSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : MeasurableSpace (Appendix.EpigraphFun α) := borel _

local instance tlcEpiBorelSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : BorelSpace (Appendix.EpigraphFun α) := ⟨rfl⟩

/-- The normalized prelimit metric `a_ε⁻¹ D^ε_h` as a point of Lemma A.4's epigraph space. -/
def tlEpiL (p : Parameters) (ε : Scale) (h : Distribution p.d) :
    Appendix.EpigraphFun (Space p.d × Space p.d) :=
  ⟨normalizedLFPP p ε h,
    ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
      (continuous_lfppDistance p.ξ.1 p.ρ ε h)).lowerSemicontinuous⟩

theorem tlEpiL_eq_epiVal (p : Parameters) (ε : Scale) : tlEpiL p ε = S11.epiVal p ε :=
  funext fun h => Appendix.EpigraphFun.ext fun q => (S11.ofReal_prelimitMetric p ε h q).symm

theorem tl_measurable_epiL (p : Parameters) (ε : Scale) : Measurable (tlEpiL p ε) := by
  rw [tlEpiL_eq_epiVal]
  exact S11.measurable_epiVal p ε

/-- The prelimit translation identity on the epigraph space. -/
theorem tlEpiL_shift (p : Parameters) (ε : Scale) (v : Space p.d) (h : Distribution p.d) :
    tlEpiL p ε (tlShift v h) =
      tlEpiShift v (-(p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 v)) (tlEpiL p ε h) :=
  Appendix.EpigraphFun.ext fun q => tl_normalizedLFPP_shift p ε v h q

/-- **Translation covariance of canonical rules (from the LFPP construction).** For a canonical
rule `D` and a deterministic shift `v`, almost surely for the pinned field,
`D_h(x+v, y+v) = e^{ξ h_1(v)} D_{T_v h}(x, y)` at every pair. -/
theorem tl_canonical_shift (p : Parameters) {D : Rule p} (hD : Canonical p D) (v : Space p.d) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y : Space p.d,
      D h (x + v, y + v) =
        ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 v)) *
          D (tlShift v h) (x, y) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hBorel, ε, C, hC, hae⟩ := hD
  obtain ⟨-, hP, hfields, hfield, hlaw, hmetric, hconv⟩ := hC
  have := hP
  set μ := HigherDimLQGMetric.normLGFLaw p.d with hμdef
  set X : Distribution p.d → ℝ := fun h => HigherDimLQGMetric.sphereAvg h 1 v with hXdef
  have hXm : Measurable X := HigherDimLQGMetric.measurable_sphereAvg_left 1 v
  set T : Distribution p.d → Distribution p.d := tlShift v with hTdef
  have hTm : Measurable T := tl_measurable_shift v
  have hTlaw : μ.map T = μ := tl_map_shift p v
  have hDB : Measurable fun h => epi (D h) := hBorel
  -- step 2: spherical averages along a subsequence
  obtain ⟨φ, hφ, hXconv⟩ := tl_sphereAvg_subseq hd2 C.P C.fields C.field hfields
    ⟨hfield, hlaw⟩ (hconv.mono fun ω h => h.1) 1 one_pos v
  -- the two couplings
  set E := Appendix.EpigraphFun (Space p.d × Space p.d)
  let G : ℕ → Distribution p.d → E := fun n => tlEpiL p (ε (φ n))
  have hGm : ∀ n, Measurable (G n) := fun n => tl_measurable_epiL p (ε (φ n))
  let X₁ : ℕ → C.Ω → Distribution p.d := fun n => C.fields (φ n)
  let Y₁ : ℕ → C.Ω → E := fun n ω => G n (C.fields (φ n) ω)
  let Y₁₀ : C.Ω → E := fun ω => epi (C.metric ω)
  let X₂ : ℕ → C.Ω → Distribution p.d := fun n ω => T (C.fields (φ n) ω)
  let X₂₀ : C.Ω → Distribution p.d := fun ω => T (C.field ω)
  let Y₂ : ℕ → C.Ω → E := fun n ω => G n (T (C.fields (φ n) ω))
  let Y₂₀ : C.Ω → E := fun ω => tlEpiShift v (-(p.ξ.1 * X (C.field ω))) (epi (C.metric ω))
  have hX₁ : ∀ n, Measurable (X₁ n) := fun n => (hfields (φ n)).1
  have hY₁ : ∀ n, Measurable (Y₁ n) := fun n => (hGm n).comp (hfields (φ n)).1
  have hY₁₀ : Measurable Y₁₀ := by exact hmetric
  have hX₂ : ∀ n, Measurable (X₂ n) := fun n => hTm.comp (hfields (φ n)).1
  have hX₂₀ : Measurable X₂₀ := hTm.comp hfield
  have hY₂ : ∀ n, Measurable (Y₂ n) := fun n => (hGm n).comp (hX₂ n)
  have hY₂₀ : Measurable Y₂₀ :=
    tl_measurable_epiShift v ((hXm.comp hfield).const_mul _).neg hY₁₀
  -- field stability
  have hstab₁ : ∀ A : Set (Distribution p.d), MeasurableSet A →
      Tendsto (fun n => C.P ((X₁ n ⁻¹' A) ∆ (C.field ⁻¹' A))) atTop (𝓝 0) := by
    intro A hA
    refine xfer_tendsto_symmDiff_of_pairings C.P X₁ C.field hX₁ hfield
      (fun n => by rw [(hfields (φ n)).2, hlaw]) ?_ hA
    filter_upwards [hconv] with ω hω ψ
    exact (hω.1 ψ).comp hφ.tendsto_atTop
  have hstab₂ : ∀ A : Set (Distribution p.d), MeasurableSet A →
      Tendsto (fun n => C.P ((X₂ n ⁻¹' A) ∆ (X₂₀ ⁻¹' A))) atTop (𝓝 0) := fun A hA =>
    hstab₁ (T ⁻¹' A) (hTm hA)
  -- a.s. convergence of the epigraph coordinates
  have hconv₁ : ∀ᵐ ω ∂C.P, Tendsto (fun n => Y₁ n ω) atTop (𝓝 (Y₁₀ ω)) := by
    filter_upwards [hconv] with ω hω
    have hfull : Tendsto (fun n => tlEpiL p (ε n) (C.fields n ω)) atTop
        (𝓝 (epi (C.metric ω))) :=
      Appendix.EpigraphFun.tendsto_of_epiConverges
        (F := fun n => tlEpiL p (ε n) (C.fields n ω)) (f := epi (C.metric ω)) hω.2
    exact hfull.comp hφ.tendsto_atTop
  have hconv₂ : ∀ᵐ ω ∂C.P, Tendsto (fun n => Y₂ n ω) atTop (𝓝 (Y₂₀ ω)) := by
    filter_upwards [hconv₁, hXconv] with ω h1 h2
    have hrw : (fun n => Y₂ n ω) = fun n =>
        tlEpiShift v (-(p.ξ.1 * X (C.fields (φ n) ω))) (Y₁ n ω) := by
      funext n
      exact tlEpiL_shift p (ε (φ n)) v (C.fields (φ n) ω)
    rw [hrw]
    have hpair : Tendsto (fun n => (-(p.ξ.1 * X (C.fields (φ n) ω)), Y₁ n ω)) atTop
        (𝓝 (-(p.ξ.1 * X (C.field ω)), Y₁₀ ω)) :=
      ((h2.const_mul p.ξ.1).neg).prodMk_nhds h1
    exact ((tl_continuous_epiShift v).tendsto _).comp hpair
  -- equal prelimit laws
  have hlawn : ∀ n, C.P.map (fun ω => (X₁ n ω, Y₁ n ω)) =
      C.P.map (fun ω => (X₂ n ω, Y₂ n ω)) := by
    intro n
    have hΨ : Measurable fun h : Distribution p.d => (h, G n h) := measurable_id.prodMk (hGm n)
    have e1 : (fun ω => (X₁ n ω, Y₁ n ω)) = (fun h => (h, G n h)) ∘ C.fields (φ n) := rfl
    have e2 : (fun ω => (X₂ n ω, Y₂ n ω)) = (fun h => (h, G n h)) ∘ T ∘ C.fields (φ n) := rfl
    rw [e1, e2, ← Measure.map_map hΨ (hfields (φ n)).1,
      ← Measure.map_map hΨ (hTm.comp (hfields (φ n)).1),
      ← Measure.map_map hTm (hfields (φ n)).1, (hfields (φ n)).2, hTlaw]
  -- step 4: equal limit laws
  have hJ := xfer_map_prod_eq_of_stable C.P C.P X₁ C.field Y₁ Y₁₀ X₂ X₂₀ Y₂ Y₂₀
    hX₁ hfield hY₁ hY₁₀ hX₂ hX₂₀ hY₂ hY₂₀ hstab₁ hstab₂ hconv₁ hconv₂ hlawn
  -- step 5: the graph of `D`
  have hΓ : MeasurableSet {z : Distribution p.d × E | epi (D z.1) = z.2} :=
    measurableSet_eq_fun (hDB.comp measurable_fst) measurable_snd
  have hfull₁ : ∀ᵐ z ∂C.P.map (fun ω => (C.field ω, Y₁₀ ω)), epi (D z.1) = z.2 := by
    rw [ae_map_iff (hfield.prodMk hY₁₀).aemeasurable hΓ]
    filter_upwards [hae] with ω hω
    change epi (D (C.field ω)) = epi (C.metric ω)
    rw [hω]
  rw [hJ, ae_map_iff (hX₂₀.prodMk hY₂₀).aemeasurable hΓ] at hfull₁
  -- a property of the limiting field alone
  have hBm : MeasurableSet
      {h : Distribution p.d | epi (D (T h)) = tlEpiShift v (-(p.ξ.1 * X h)) (epi (D h))} :=
    measurableSet_eq_fun (hDB.comp hTm)
      (tl_measurable_epiShift v (hXm.const_mul _).neg hDB)
  have hBae : ∀ᵐ h ∂μ, epi (D (T h)) = tlEpiShift v (-(p.ξ.1 * X h)) (epi (D h)) := by
    rw [← hlaw, ae_map_iff hfield.aemeasurable hBm]
    filter_upwards [hfull₁, hae] with ω h1 h2
    rw [h2]
    exact h1
  filter_upwards [hBae] with h hh x y
  have hq := congrArg (fun f : E => f (x, y)) hh
  simp only [tlEpiShift_apply] at hq
  change D (T h) (x, y) =
    ENNReal.ofReal (Real.exp (-(p.ξ.1 * X h))) * D h (x + v, y + v) at hq
  change D h (x + v, y + v) = ENNReal.ofReal (Real.exp (p.ξ.1 * X h)) * D (T h) (x, y)
  rw [hq, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.tl_canonical_shift
