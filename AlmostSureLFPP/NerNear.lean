import AlmostSureLFPP.SkelB5
import NonposCharge.Proofs.S15Pin

/-!
# Step NEAR: almost sure subsequences give `Near` with `C = 1`

Along the subsequence the pairs `(e^{ψ f_i}·D, e^{ψ f_i}T_n)` converge almost surely to the diagonal, which lies in `KComp d 1`. The random elements `e^{ψ f_i}·D` need not be assumed measurable: they are almost sure limits of measurable ones.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge
open scoped ENNReal

namespace AlmostSureLFPP.Ner

/-- sets which almost every point leaves for good have measure `→ 0` -/
theorem tendsto_measure_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {B : ℕ → Set Ω} (hB : ∀ n, NullMeasurableSet (B n) P) (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ B n) :
    Tendsto (fun n => P (B n)) atTop (𝓝 0) := by
  have h1 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop (μ := P) (A := (∅ : Set Ω)) MeasurableSet.empty (As := fun n => toMeasurable P (B n)) (fun n => measurableSet_toMeasurable P _) (by
    filter_upwards [h, ae_all_iff.2 fun n => (hB n).toMeasurable_ae_eq] with ω h1 h2
    filter_upwards [h1] with n hn
    exact iff_of_false (fun h3 => hn ((h2 n).mp h3)) (notMem_empty _))
  simpa only [measure_toMeasurable, measure_empty] using h1

variable {d : ℕ}

local instance nerMeasurableSpaceLSC : MeasurableSpace (LSC d) := borel _
local instance nerBorelSpaceLSC : BorelSpace (LSC d) := ⟨rfl⟩

theorem measurable_pLSC (ψ : ℝ) : Measurable (Skel.pLSC (d := d) ψ) := by
  have h : Skel.pLSC (d := d) ψ = NonposCharge.Proofs.plE ψ := funext fun φ => Subtype.ext (funext fun p =>
    (Skel.pLSC_apply ψ φ p).trans (ST.lfppDist_eq_polygonal ψ φ.continuous p.1 p.2))
  rw [h]; exact NonposCharge.Proofs.measurable_plE ψ

/-- lsc convergence to `e^{ψf}·M` is convergence to `ewLSC` -/
theorem tendsto_ewLSC {ψ : ℝ} {φ : ℕ → C(Space d, ℝ)} {f : C(Space d, ℝ)} {M : LSCMetric (Space d)} (h : Assembly.EpiConverges (fun n p => lfppDist ψ (φ n) p) (expWeight ψ f M)) :
    Tendsto (fun n => Skel.pLSC ψ (φ n)) atTop (𝓝 (Skel.ewLSC ψ f M)) := by
  have hl := Skel.lsc_of_epi h
  have he : Skel.ewLSC ψ f M = ⟨expWeight ψ f M, hl⟩ := dite_eq_left hl
  rw [he]
  refine (lsc_tendsto_iff _ _).2 ?_
  simp only [Skel.pLSC_apply]
  exact h

/-- **NEAR for a known limit.** -/
theorem main_a (d : ℕ) : Skel.StNear d := by
  intro ψ f _ Ω _ P _ D φ hφ H
  refine ⟨hφ, fun U hU hK => tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  have : MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : SecondCountableTopology (LSC d) := inferInstance
  obtain ⟨s, -, hs⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨t, ht, h⟩ := H _ hs
  obtain ⟨N, hN⟩ := eventually_atTop.1 hφ
  set m : ℕ → ℕ := fun k => (ns ∘ s) (t (k + N)) with hm
  have hmk : ∀ k, AEMeasurable (φ (m k)) P := fun k => hN _ ((Nat.le_add_left N k).trans ((hs.comp ht).le_apply))
  have hT : ∀ i k, AEMeasurable (fun ω => Skel.pLSC ψ (φ (m k) ω + f i)) P := fun i k => (measurable_pLSC ψ).comp_aemeasurable ((hmk k).add_const _)
  have hlim : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun k => Skel.pLSC ψ (φ (m k) ω + f i)) atTop (𝓝 (Skel.ewLSC ψ (f i) (D ω))) := by
    filter_upwards [h] with ω h i
    exact (tendsto_ewLSC (h i)).comp (tendsto_add_atTop_nat N)
  have hA : ∀ i, AEMeasurable (fun ω => Skel.ewLSC ψ (f i) (D ω)) P := fun i => aemeasurable_of_tendsto_metrizable_ae atTop (hT i) (hlim.mono fun ω h => h i)
  refine ⟨fun k => s (t (k + N)), tendsto_measure_zero (fun k => ?_) ?_⟩
  · have h1 : AEMeasurable (fun ω i => (Skel.ewLSC ψ (f i) (D ω), Skel.pLSC ψ (φ (m k) ω + f i))) P := AEMeasurable.of_eval fun i => (hA i).prodMk (hT i k)
    exact h1.nullMeasurableSet_preimage hU.measurableSet.compl
  · filter_upwards [hlim] with ω h
    have h1 : Tendsto (fun k i => (Skel.ewLSC ψ (f i) (D ω), Skel.pLSC ψ (φ (m k) ω + f i))) atTop (𝓝 fun i => (Skel.ewLSC ψ (f i) (D ω), Skel.ewLSC ψ (f i) (D ω))) :=
      tendsto_pi_nhds.2 fun i => tendsto_const_nhds.prodMk_nhds (h i)
    filter_upwards [h1.eventually (hU.mem_nhds (hK fun i x => by simp))] with k hk hk'
    exact hk' hk

end AlmostSureLFPP.Ner
