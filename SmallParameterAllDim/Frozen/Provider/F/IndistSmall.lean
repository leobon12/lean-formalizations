import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Frozen.IsNormalizedLGF
import HigherDimLQGMetric.Frozen.DistExp
import HigherDimLQGMetric.Frozen.NormLGFLaw
import HigherDimLQGMetric.Frozen.NormLGFLawSpec
import HigherDimLQGMetric.Frozen.BumpTest
import HigherDimLQGMetric.Frozen.UnitSphereProb
import HigherDimLQGContinuity.Frozen.SupDistLU
import HigherDimLQGContinuity.Frozen.IsMedianOne
import HigherDimLQGContinuity.Frozen.EuclidDistC
import HigherDimLFPP.Frozen.E1
import HigherDimLFPP.Upper.PolygonMeasure
import LQGMetric.Statement.LFPP
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Distributions.Gaussian.Real
import LQGMetric.Statement.Dimension
import SmallParameterAllDim.Frozen.F.Defs.IsCommonFieldFamilyS
import SmallParameterAllDim.Frozen.F.Defs.NV

/-!
# Provider of `SmallParameterAllDim.indist_small` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.F.IndistSmall` (`SmallParameterAllDim/Frozen/F/IndistSmall.lean`).
Reserved export: `SmallParameterAllDim.Provider.F.indist_small`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Filled by SEAL-PREP-1 (2026-12-12): the declaration below is the anchor's prefix text (docstring and declaration up to `:=`) byte for byte, except that the declared name is replaced by the reserved export `SmallParameterAllDim.Provider.F.indist_small` (written `_root_.…` inside the anchor's own namespace, so the statement elaborates in the anchor's exact `namespace`/`open` context); the only other change is to binder brackets before the type colon (the explicit data binder(s) `P`, `h` made implicit `{…}`; the explicit hypothesis binder(s) `hd`, `hnv`, `hD`, `hD'`, `hh` given the default `:= by assumption`; the explicit hypothesis binder(s) `h1`, `h1'` given the default `:= by exact <same name>` (an implicit binder of its type is fixed only by a later hypothesis, so `assumption` would pick the wrong one of two hypotheses `0 < _`)), so that the guard's trivial seal body `by exact <export>` elaborates inside the anchor, where these binders are local hypotheses (PositiveQMetric precedent: its providers `upperExponent_finite`, `theorem12`). Types, binder names and order are unchanged; the simulated seal checks that the anchor's exact statement follows. Proof: the one kept by FREEZE-FG in `planning/drafts/FREEZE-FG/proofs/F-AUD-F3-Probe.lean.txt`; private copies of the helper(s) it uses: `commonField_indist`, `IsCommonFieldFamilyS.mono`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set Asymptotics
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

private theorem commonField_indist {d : ℕ} (hd : 1 ≤ d) {N : (DistRd d → ContMetric d) → Prop} {γ₁ γ₁' : ℝ}
    {D D' : ℝ → DistRd d → C(Rd d × Rd d, ℝ)}
    (hD : IsCommonFieldFamilyS d N γ₁ D) (hD' : IsCommonFieldFamilyS d N γ₁' D')
    (hne : ∀ γ ∈ Ioo (0 : ℝ) (min γ₁ γ₁'), ∃ ξ : ℝ, IsParam d γ ξ ∧
      ∃ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E ∧ N E)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ γ ∈ Ioo (0 : ℝ) (min γ₁ γ₁'), D γ (h ω) = D' γ (h ω) := by
  obtain ⟨-, hver, c, hc, hcont⟩ := hD
  obtain ⟨-, hver', c', hc', hcont'⟩ := hD'
  set m := min γ₁ γ₁'
  have he₁ : e₁ d ≠ 0 := by
    intro h0
    have := congrArg (fun v : Rd d => v ⟨0, hd⟩) h0
    simp [e₁] at this
  -- at each `γ`: the two versions agree a.s., and the unit distance is a.s. nonzero
  have hverγ : ∀ γ ∈ Ioo (0 : ℝ) m,
      ∀ᵐ ω ∂P, D γ (h ω) = D' γ (h ω) ∧ D' γ (h ω) (0, e₁ d) ≠ 0 := by
    intro γ hγ
    obtain ⟨ξ, hξ, E, hE, hN⟩ := hne γ hγ
    have h1 := hver γ ⟨hγ.1, hγ.2.trans_le (min_le_left _ _)⟩ ξ hξ E hE hN P h hh
    have h2 := hver' γ ⟨hγ.1, hγ.2.trans_le (min_le_right _ _)⟩ ξ hξ E hE hN P h hh
    filter_upwards [h1, h2] with ω e1 e2
    refine ⟨e1.trans e2.symm, ?_⟩
    rw [e2]
    intro h0
    exact he₁ ((E (h ω)).2.eq_of_eq_zero 0 (e₁ d) h0).symm
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) m → D q (h ω) = D' q (h ω) := by
    rw [ae_all_iff]
    intro q
    by_cases hq : (q : ℝ) ∈ Ioo (0 : ℝ) m
    · filter_upwards [hverγ q hq] with ω hω _ using hω.1
    · exact Filter.Eventually.of_forall fun ω hq' => absurd hq' hq
  have hA := (hrat.and (hcont P h hh)).and (hcont' P h hh)
  filter_upwards [hA] with ω hω γ hγ
  obtain ⟨⟨hq, hc1⟩, hc2⟩ := hω
  have hγ1 : γ ∈ Ioo (0 : ℝ) γ₁ := ⟨hγ.1, hγ.2.trans_le (min_le_left _ _)⟩
  have hγ2 : γ ∈ Ioo (0 : ℝ) γ₁' := ⟨hγ.1, hγ.2.trans_le (min_le_right _ _)⟩
  set S : Set ℝ := Ioo (0 : ℝ) m ∩ range ((↑) : ℚ → ℝ) with hSdef
  have hcl : γ ∈ closure S := Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo hγ
  have : (𝓝[S] γ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hS1 : S ⊆ Ioo (0 : ℝ) γ₁ := fun x hx => ⟨hx.1.1, hx.1.2.trans_le (min_le_left _ _)⟩
  have hS2 : S ⊆ Ioo (0 : ℝ) γ₁' := fun x hx => ⟨hx.1.1, hx.1.2.trans_le (min_le_right _ _)⟩
  -- pointwise convergence along `S` from locally uniform convergence
  have key : ∀ (F : ℝ → C(Rd d × Rd d, ℝ)) (γ₂ : ℝ), S ⊆ Ioo (0 : ℝ) γ₂ →
      (∀ R : ℝ, 0 < R → Tendsto (fun γ' => HigherDimLQGContinuity.supDistLU d R (F γ') (F γ))
        (𝓝[Ioo (0 : ℝ) γ₂] γ) (𝓝 0)) →
      ∀ p : Rd d × Rd d, Tendsto (fun γ' => F γ' p) (𝓝[S] γ) (𝓝 (F γ p)) := by
    intro F γ₂ hS hT p
    set R : ℝ := max ‖p.1‖ ‖p.2‖ + 1
    have hR : 0 < R := by positivity
    have hp : p ∈ Metric.closedBall (0 : Rd d) R ×ˢ Metric.closedBall (0 : Rd d) R := by
      refine ⟨?_, ?_⟩ <;> simp only [Metric.mem_closedBall, dist_zero_right] <;>
        [exact (le_max_left _ _).trans (by linarith); exact (le_max_right _ _).trans (by linarith)]
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hT R hR).mono_left (nhdsWithin_mono _ hS)) (fun _ => bot_le) (fun γ' => ?_)
    exact le_iSup₂ (f := fun p _ => edist (F γ' p) (F γ p)) p hp
  -- the deterministic ratio `c/c'` converges to `c γ / c' γ` along `S` (read off at one good `ω₀`)
  obtain ⟨ω₀, ⟨⟨hq0, hc10⟩, hc20⟩, he0, hn0⟩ := (hA.and (hverγ γ hγ)).exists
  have F0 := key (fun γ' => c γ' • D γ' (h ω₀)) γ₁ hS1 (hc10 γ hγ1) (0, e₁ d)
  have G0 := key (fun γ' => c' γ' • D' γ' (h ω₀)) γ₁' hS2 (hc20 γ hγ2) (0, e₁ d)
  simp only [ContinuousMap.smul_apply, smul_eq_mul] at F0 G0
  have hG0ne : c' γ * D' γ (h ω₀) (0, e₁ d) ≠ 0 := mul_ne_zero (hc' γ).ne' hn0
  have hratio : Tendsto (fun γ' => c γ' / c' γ') (𝓝[S] γ) (𝓝 (c γ / c' γ)) := by
    have hdiv := F0.div G0 hG0ne
    have hval : c γ * D γ (h ω₀) (0, e₁ d) / (c' γ * D' γ (h ω₀) (0, e₁ d)) = c γ / c' γ := by
      rw [he0, mul_div_mul_right _ _ hn0]
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin, G0.eventually_ne hG0ne] with γ' hγ' hne'
    obtain ⟨hI, q, rfl⟩ := hγ'
    have hD0 : D' (q : ℝ) (h ω₀) (0, e₁ d) ≠ 0 := fun h0 => hne' (by rw [h0, mul_zero])
    simp only [Pi.div_apply]
    rw [hq0 q hI, mul_div_mul_right _ _ hD0]
  -- at the given `ω`: `c γ • D γ = (c γ / c' γ) • (c' γ • D' γ)`, then cancel `c γ > 0`
  ext p
  have T1 := key (fun γ' => c γ' • D γ' (h ω)) γ₁ hS1 (hc1 γ hγ1) p
  have T2 := key (fun γ' => c' γ' • D' γ' (h ω)) γ₁' hS2 (hc2 γ hγ2) p
  simp only [ContinuousMap.smul_apply, smul_eq_mul] at T1 T2
  have heq : (fun γ' => c γ' * D γ' (h ω) p) =ᶠ[𝓝[S] γ]
      fun γ' => c γ' / c' γ' * (c' γ' * D' γ' (h ω) p) := by
    filter_upwards [self_mem_nhdsWithin] with γ' hγ'
    obtain ⟨hI, q, rfl⟩ := hγ'
    rw [hq q hI]
    have := (hc' q).ne'
    field_simp
  have hlim := tendsto_nhds_unique (T1.congr' heq) (hratio.mul T2)
  have hcγ := (hc γ).ne'
  have hc'γ := (hc' γ).ne'
  have hfin : c γ * D γ (h ω) p = c γ * D' γ (h ω) p := by
    rw [hlim]
    field_simp
  exact mul_left_cancel₀ hcγ hfin

private theorem IsCommonFieldFamilyS.mono {d : ℕ} {N : (DistRd d → ContMetric d) → Prop} {γ₁ γ₂ : ℝ}
    {D : ℝ → DistRd d → C(Rd d × Rd d, ℝ)} (hD : IsCommonFieldFamilyS d N γ₁ D) (h21 : γ₂ ≤ γ₁) :
    IsCommonFieldFamilyS d N γ₂ D := by
  obtain ⟨hm, hv, c, hc, hcont⟩ := hD
  refine ⟨hm, fun γ hγ => hv γ ⟨hγ.1, hγ.2.trans_le h21⟩, c, hc, ?_⟩
  intro Ω _ P _ h hh
  filter_upwards [hcont P h hh] with ω hω γ₀ hγ₀ R hR
  exact (hω γ₀ ⟨hγ₀.1, hγ₀.2.trans_le h21⟩ R hR).mono_left
    (nhdsWithin_mono _ (Ioo_subset_Ioo_right h21))

/-- Probe B: given non-vacuity, any two relaxed families agree on one a.s. event on a right
neighbourhood of `0` (no extra hypotheses beyond `1 ≤ d`). -/
theorem _root_.SmallParameterAllDim.Provider.F.indist_small {d : ℕ} (hd : 1 ≤ d := by assumption) {N : (DistRd d → ContMetric d) → Prop} (hnv : NV d N := by assumption)
    {γ₁ γ₁' : ℝ} (h1 : 0 < γ₁ := by exact h1) (h1' : 0 < γ₁' := by exact h1')
    {D D' : ℝ → DistRd d → C(Rd d × Rd d, ℝ)}
    (hD : IsCommonFieldFamilyS d N γ₁ D := by assumption) (hD' : IsCommonFieldFamilyS d N γ₁' D' := by assumption)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P := by assumption) :
    ∃ m : ℝ, 0 < m ∧ ∀ᵐ ω ∂P, ∀ γ ∈ Ioo (0 : ℝ) m, D γ (h ω) = D' γ (h ω) := by
  obtain ⟨γn, hγn, hne⟩ := hnv
  set m := min (min γ₁ γn) (min γ₁' γn)
  refine ⟨m, lt_min (lt_min h1 hγn) (lt_min h1' hγn), ?_⟩
  have hA := hD.mono (min_le_left γ₁ γn)
  have hB := hD'.mono (min_le_left γ₁' γn)
  refine commonField_indist hd hA hB (fun γ hγ => hne γ ⟨hγ.1, hγ.2.trans_le
    ((min_le_left _ _).trans (min_le_right _ _))⟩) P h hh

end SmallParameterAllDim
