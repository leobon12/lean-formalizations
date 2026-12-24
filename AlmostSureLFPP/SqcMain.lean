import AlmostSureLFPP.SqcDet
import AlmostSureLFPP.SqcHeat
import AlmostSureLFPP.SkelD3

/-!
# Step D4: the crossing cost of the unit square converges in probability

`main_a : Skel.StD4` (compact convolution), `main_b : Skel.StD4h` (heat kernel), without hypotheses.
Along a subsequence all weights `e^{ψ f_i}` converge almost surely (J20, `heat_weights`); then one realization is `tendsto_square`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLQGMetric (IsNormalizedLGF addFun)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Sqc

/-- the setting of J19 holds for almost every realization of `D_h`, once the weighted metrics converge -/
theorem ae_lim {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} (hD : IsLQGMetric ψ q D) {f : ℕ → C(Space 2, ℝ)} (hf : IsDir f) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsNormalizedLGF h P)
    {φ : ℕ → Ω → C(Space 2, ℝ)} (H : ∀ᵐ ω ∂P, ∀ i, Assembly.EpiConverges (fun n p => lfppDist ψ (φ n ω + f i : C(Space 2, ℝ)) p) (expWeight ψ (f i) (D (h ω)))) :
    ∀ᵐ ω ∂P, Lim ψ 1 f (D (h ω)) fun n => φ n ω := by
  filter_upwards [H, ST.ae_isLength hD P h hh, Nzr.ae_continuous_val P h hD hh, Dir.ae_weyl hD hh] with ω h1 h2 h3 h4
  refine ⟨Dir.pos_of_isLQGMetric hD, le_rfl, hf, h2, fun P a b hP _ => h3.comp_continuousOn hP.2, fun i => (D (addFun (h ω) (f i))).toEpigraph, fun i => ?_, fun i p => ?_⟩
  · refine (lsc_tendsto_iff _ _).2 ?_
    have e : ∀ p, (D (addFun (h ω) (f i))).toEpigraph p = expWeight ψ (f i) (D (h ω)) p := fun p => h4 (f i) p
    simp only [pLSC_apply, e]
    exact h1 i
  · have e : (D (addFun (h ω) (f i))).toEpigraph p = expWeight ψ (f i) (D (h ω)) p := h4 (f i) p
    rw [e, inv_one, ENNReal.ofReal_one, one_mul]
    exact ⟨le_rfl, le_rfl⟩

/-- **weights along a subsequence give the convergence of the crossing cost** -/
theorem nconv_of_weights {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} (hD : IsLQGMetric ψ q D) {f : ℕ → C(Space 2, ℝ)} (hf : IsDir f) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsNormalizedLGF h P)
    {X : Scale → Ω → C(Space 2, ℝ)} {m : Scale → ℝ} (hm : ∀ ε, 0 < m ε)
    (H : ∀ ε : ℕ → Scale, Tendsto ε atTop Assembly.smallScales → ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ᵐ ω ∂P, ∀ i, Assembly.EpiConverges (fun n p => lfppDist ψ (nfld ψ (m (ε (s n))) (X (ε (s n)) ω) + f i : C(Space 2, ℝ)) p) (expWeight ψ (f i) (D (h ω)))) :
    NConv P ψ m X (fun ω => D (h ω)) squareCrossing := by
  intro ε hε
  obtain ⟨s, hs, H⟩ := H ε hε
  refine ⟨s, hs, ?_⟩
  filter_upwards [ae_lim hD hf P h hh (φ := fun n ω => nfld ψ (m (ε (s n))) (X (ε (s n)) ω)) H, ae_strip hD P h hh] with ω h1 h2
  have h3 := tendsto_square h1 h2
  simp only [square_nfld h1.pos (hm _)] at h3
  exact h3

/-- **D4, compact convolution** -/
theorem main_a : Skel.StD4 := by
  intro ψ q D _ hD Ω _ P _ h hh ϱ m hm H
  obtain ⟨f, hf⟩ := Dir.main_g 2 le_rfl none
  obtain ⟨ρ₀, hρ₀⟩ := exists_support ϱ
  exact nconv_of_weights hD hf.dir P h hh hm ((Dir.main 2 le_rfl none f hf ψ q D hD P (.field h hh) rfl (some ϱ) ρ₀ hρ₀ m hm).1 H)

/-- **D4, heat kernel** -/
theorem main_b : Skel.StD4h := by
  intro ψ q D _ hD Ω _ P _ h hh X hX m hm H
  obtain ⟨f, hf, hdir⟩ := Dir.dns_csm.exists_seq (d := 2)
  exact nconv_of_weights hD hdir P h hh hm (heat_weights hD hf P h hh hX hm H)

end AlmostSureLFPP.Sqc
