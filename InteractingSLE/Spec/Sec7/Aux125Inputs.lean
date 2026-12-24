/-
Copyright (c) 2026 InteractingSLE contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InteractingSLE.Spec.Exist.Param12BorelTest
import InteractingSLE.Spec.Sec2.Assembly2Entr
import InteractingSLE.Spec.Sec4.HistBorel
import InteractingSLE.Spec.Coupling.Assembly11
import InteractingSLE.Spec.Sec7.Aux125KernelGauss

/-!
# Aux. lemma 125, input 1: the canonical driving law as a Markov kernel in the word (from Theorem 2.2 alone)

Packet PROVE-STRIPSYS12. Specification §7.4, Aux. lemma 125 (pp. 396–398): "The common conditional driving law is the
full integrated SLE law specified by `Θ`" and "If `Θ` is random, use the single mixed driving law of `(Θ, W)`". The
layered kernel theorem `Aux125Kernel.condIndepEv_of_layers` needs the driving input `hdrv` in kernel form
(`Aux125Kernel.condIndepEv_of_condExpKernel_map_eq`): a **Markov kernel `L` from word data to driving histories** whose
value at every ordered word is the law of the killed driving history of the integrated evolutions of that word.

PROVE-PARAM12C's `couplingLawKernelStatement_of_thm12_thm13` is a kernel for the *joint* law of field and driver code,
and it uses the frozen Theorems 1.2–1.3 (for uniqueness of the joint law). Aux. lemma 125 is an input of Theorem 1.3,
so that kernel cannot be used here. The driving marginal alone needs only Theorem 2.2's uniqueness in law (sealed):

* `codeHistory`: the killed driving history of the canonical processes on the code space `XCode` (PARAM12C);
* `IsDrivingHistoryKernel κ μ`: `μ` is Markov and, at every ordered word `w`, `μ w` is the killed-history law of an
  evolution law of `w` on the code space (`Param12.IsEvoLaw`);
* **`exists_isDrivingHistoryKernel`** (`0 < κ`): such a kernel exists. Evolution laws of `w` form a Borel set
  (`Param12.measurableSet_isEvoLaw`), every ordered word has one (Theorem 2.2 existence and
  `Param12.isEvoLaw_map_codeOf`), and all of them have the same killed-history law (Theorem 2.2 uniqueness,
  `LawUnique.map_killedHistory_eq`); Souslin's separation (`Param12.exists_kernel_of_unique`) makes the common value a
  kernel;
* **`IsDrivingHistoryKernel.map_killedHistory_eq`**: every integrated evolution of an ordered word, on any probability
  space, has killed-history law `μ w`;
* **`IsDrivingHistoryKernel.ae_condExpKernel_map_eq`**: if under the regular conditional law given `ℰ` the processes
  form an evolution of the `ℰ`-measurable word `Θ` (Aux. lemma 122's disintegration, `PocketDriverKernel`'s form), then
  the conditional killed-history law is `μ (Θ ω)`;
* **`IsDrivingHistoryKernel.condIndepEv_killedHistory`**: hence `σ(killed history) ⟂ ℰ | σ(Θ)` — the input `hdrv` of
  `Aux125Kernel.condIndepEv_of_layers`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

namespace Sec7

namespace Aux125Inputs

open Exist Exist.Param12 Sec2.Assembly LawUnique Staged LQGMetric

variable {nL nR : ℕ}

/-! ### The canonical killed history on the code space -/

/-- The killed driving history of the canonical processes `(cw, cvL, cvR)` with lifetime `cζ` on the code space. -/
def codeHistory (x : XCode nL nR) : HistorySpace nL nR :=
  killedHistory (fun t x => cw x t) (fun i t x => cvL x i t) (fun j t x => cvR x j t) cζ x

theorem isMeasurableKilledDriving_code :
    IsMeasurableKilledDriving (fun t (x : XCode nL nR) => cw x t) (fun i t x => cvL x i t)
      (fun j t x => cvR x j t) cζ :=
  Coupling.isMeasurableKilledDriving_of_adaptedBefore adaptedBefore_cw adaptedBefore_cvL adaptedBefore_cvR

theorem measurable_codeHistory : Measurable (codeHistory (nL := nL) (nR := nR)) :=
  measurable_killedHistory isMeasurableKilledDriving_code

/-- **The killed-history law of an evolution law equals that of any evolution of the word** (Theorem 2.2's
uniqueness in law, through `LawUnique.map_killedHistory_eq`). -/
theorem map_killedHistory_eq_map_codeHistory {κ : ℝ} (hκ : 0 < κ) {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} (hF : IsOrderedForceWord xL xR) {ν : Measure (XCode nL nR)}
    [IsProbabilityMeasure ν] (hν : IsEvoLaw κ ((xL, xR), (ρL, ρR)) ν)
    {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    P.map (killedHistory W VL VR ζ) = ν.map codeHistory :=
  map_killedHistory_eq (Sec4.killedStateLawUnique_of_isOrderedForceWord.{u, 0} hκ ρL ρR hF) hE
    (Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hE) (isIntegratedSLEEvolution_canon hν)
    isMeasurableKilledDriving_code

/-- Every ordered word has an evolution law on the code space (Theorem 2.2's existence and S3 necessity). -/
theorem exists_isEvoLaw {κ : ℝ} (hκ : 0 < κ) {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ) (hF : IsOrderedForceWord xL xR) :
    ∃ π : ProbabilityMeasure (XCode nL nR), IsEvoLaw κ ((xL, xR), (ρL, ρR)) (π : Measure (XCode nL nR)) := by
  obtain ⟨Ω, mΩ, P, hP, 𝓕, W, VL, VR, B, ζ, hE⟩ :=
    exists_isIntegratedSLEEvolution_assembled (a := κ) (ρL := ρL) (ρR := ρR) hκ hF
  obtain ⟨B', hB'm, hB'c, hB'br, hae⟩ := Sec2.Restart.exists_continuous_version hE.1
  exact ⟨⟨P.map (codeOf xL xR B' W VL VR ζ), inferInstance⟩,
    isEvoLaw_map_codeOf hκ hE hB'm hB'c hB'br hae⟩

/-! ### The kernel -/

/-- **The canonical driving-law kernel.** `μ` is a Markov kernel from word data to killed driving histories and, at
every ordered word `w`, `μ w` is the killed-history law of an evolution law of `w` on the code space. By
`IsDrivingHistoryKernel.map_killedHistory_eq` it is then the killed-history law of *every* integrated evolution of
`w`. -/
def IsDrivingHistoryKernel (κ : ℝ) (μ : Kernel (WordData nL nR) (HistorySpace nL nR)) : Prop :=
  IsMarkovKernel μ ∧ ∀ w : WordData nL nR, IsOrderedForceWord w.1.1 w.1.2 →
    ∃ ν : ProbabilityMeasure (XCode nL nR), IsEvoLaw κ w (ν : Measure (XCode nL nR)) ∧
      (ν : Measure (XCode nL nR)).map codeHistory = μ w

/-- **Every integrated evolution of an ordered word has killed-history law `μ w`** (any probability space). -/
theorem IsDrivingHistoryKernel.map_killedHistory_eq {κ : ℝ} {μ : Kernel (WordData nL nR) (HistorySpace nL nR)}
    (hμ : IsDrivingHistoryKernel κ μ) (hκ : 0 < κ) {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
    {ρR : Fin nR → ℝ} (hF : IsOrderedForceWord xL xR)
    {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    P.map (killedHistory W VL VR ζ) = μ ((xL, xR), (ρL, ρR)) := by
  obtain ⟨ν, hν, hνμ⟩ := hμ.2 ((xL, xR), (ρL, ρR)) hF
  rw [← hνμ]
  exact map_killedHistory_eq_map_codeHistory hκ hF hν hE

/-- **The canonical driving-law kernel exists** for every `κ > 0`. -/
theorem exists_isDrivingHistoryKernel {κ : ℝ} (hκ : 0 < κ) (nL nR : ℕ) :
    ∃ μ : Kernel (WordData nL nR) (HistorySpace nL nR), IsDrivingHistoryKernel κ μ := by
  classical
  set Z := ProbabilityMeasure (XCode nL nR)
  set C : Set (WordData nL nR × Z) := {p | IsEvoLaw κ p.1 (p.2 : Measure (XCode nL nR))} with hCdef
  have hC : MeasurableSet C := by
    have h := measurableSet_isEvoLaw (nL := nL) (nR := nR) κ (g := id) measurable_id
    simpa only [Measure.map_id] using h
  set Θ₀ : Set (WordData nL nR) := {w | IsOrderedForceWord w.1.1 w.1.2} with hΘ₀def
  have hΘ₀ : MeasurableSet Θ₀ := measurableSet_isOrderedForceWord nL nR
  have hne : ∀ w ∈ Θ₀, ∃ π : Z, (w, π) ∈ C := fun w hw => exists_isEvoLaw hκ w.2.1 w.2.2 hw
  set L : Kernel (WordData nL nR × Z) (HistorySpace nL nR) := lawMapKernel measurable_codeHistory
  let m : WordData nL nR → Measure (HistorySpace nL nR) := fun w =>
    if hw : w ∈ Θ₀ then L (w, (hne w hw).choose) else 0
  have hval : ∀ w ∈ Θ₀, ∀ π : Z, (w, π) ∈ C → L (w, π) = m w := by
    intro w hw π hπ
    have hπ' : IsEvoLaw κ ((w.1.1, w.1.2), (w.2.1, w.2.2)) (π : Measure (XCode nL nR)) := hπ
    have hc : IsEvoLaw κ ((w.1.1, w.1.2), (w.2.1, w.2.2)) ((hne w hw).choose : Measure (XCode nL nR)) :=
      (hne w hw).choose_spec
    simp only [m, hw, ↓reduceDIte, L]
    exact (map_killedHistory_eq_map_codeHistory.{0} hκ hw hπ' (isIntegratedSLEEvolution_canon hc)).symm
  obtain ⟨μ₀, hμ₀, -⟩ := exists_kernel_of_unique hC hΘ₀ L m hne hval
  set μ : Kernel (WordData nL nR) (HistorySpace nL nR) :=
    Kernel.piecewise hΘ₀ μ₀ (Kernel.const _ (Measure.dirac 0))
  have hμw : ∀ w (hw : w ∈ Θ₀), μ w = L (w, (hne w hw).choose) := by
    intro w hw
    simp only [μ, Kernel.piecewise_apply, hw, ↓reduceIte, hμ₀ w hw, m, ↓reduceDIte]
  refine ⟨μ, ⟨fun w => ?_⟩, fun w hw => ⟨(hne w hw).choose, (hne w hw).choose_spec, ?_⟩⟩
  · by_cases hw : w ∈ Θ₀
    · rw [hμw w hw]
      rw [lawMapKernel_apply]
      infer_instance
    · simp only [μ, Kernel.piecewise_apply, hw, ↓reduceIte, Kernel.const_apply]
      infer_instance
  · rw [hμw w hw]
    rfl

/-! ### The conditional driving law -/

section Conditional

variable {Ω : Type*} {𝓔 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **The conditional killed-history law is `μ (Θ ω)`.** If, for almost every `ω₀ ∈ F`, the processes form under the
regular conditional law given `ℰ` an integrated evolution of the ordered word `(ΘL ω₀, ΘR ω₀)` with the weights
`ρL, ρR` (for some filtration and Brownian motion; Aux. lemma 122's disintegration), then for almost every `ω₀ ∈ F`
their conditional killed-history law is `μ` at that word. -/
theorem IsDrivingHistoryKernel.ae_condExpKernel_map_eq {κ : ℝ} {μ : Kernel (WordData nL nR) (HistorySpace nL nR)}
    (hμ : IsDrivingHistoryKernel κ μ) (hκ : 0 < κ) {F : Set Ω}
    {ΘL : Ω → Fin nL → ℝ} {ΘR : Ω → Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    (hord : ∀ ω ∈ F, IsOrderedForceWord (ΘL ω) (ΘR ω))
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hev : ∀ᵐ ω₀ ∂P, ω₀ ∈ F → ∃ (𝓕 : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ),
      IsIntegratedSLEEvolution κ (ΘL ω₀) (ΘR ω₀) ρL ρR (condExpKernel P 𝓔 ω₀) 𝓕 W VL VR B ζ) :
    ∀ᵐ ω₀ ∂P, ω₀ ∈ F →
      (condExpKernel P 𝓔 ω₀).map (killedHistory W VL VR ζ) = μ ((ΘL ω₀, ΘR ω₀), (ρL, ρR)) := by
  filter_upwards [hev] with ω₀ h hω₀
  obtain ⟨𝓕, B, hE⟩ := h hω₀
  exact hμ.map_killedHistory_eq hκ (hord ω₀ hω₀) hE

/-- **Aux. lemma 125's driving input `hdrv`.** If the processes form, under the regular conditional law given `ℰ`,
an integrated evolution of the `ℰ`-measurable ordered word `Θ = ((ΘL, ΘR), (ρL, ρR))` almost surely, then the killed
driving history is conditionally independent of `ℰ` given `Θ`: "the common conditional driving law is the full
integrated SLE law specified by `Θ`" (p. 397). -/
theorem IsDrivingHistoryKernel.condIndepEv_killedHistory {κ : ℝ}
    {μ : Kernel (WordData nL nR) (HistorySpace nL nR)} (hμ : IsDrivingHistoryKernel κ μ) (hκ : 0 < κ)
    (h𝓔 : 𝓔 ≤ mΩ) {ΘL : Ω → Fin nL → ℝ} {ΘR : Ω → Fin nR → ℝ}
    (hΘL : Measurable[𝓔] ΘL) (hΘR : Measurable[𝓔] ΘR) {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    (hord : ∀ ω, IsOrderedForceWord (ΘL ω) (ΘR ω))
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hX : IsMeasurableKilledDriving W VL VR ζ)
    (hev : ∀ᵐ ω₀ ∂P, ∃ (𝓕 : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ),
      IsIntegratedSLEEvolution κ (ΘL ω₀) (ΘR ω₀) ρL ρR (condExpKernel P 𝓔 ω₀) 𝓕 W VL VR B ζ) :
    CondIndepEv ((inferInstance : MeasurableSpace (WordData nL nR)).comap
        fun ω => (((ΘL ω, ΘR ω), (ρL, ρR)) : WordData nL nR))
      ((inferInstance : MeasurableSpace (HistorySpace nL nR)).comap (killedHistory W VL VR ζ)) 𝓔 P := by
  have hΘ : Measurable[𝓔] fun ω => (((ΘL ω, ΘR ω), (ρL, ρR)) : WordData nL nR) :=
    (hΘL.prodMk hΘR).prodMk measurable_const
  have : IsMarkovKernel μ := hμ.1
  refine Aux125Kernel.condIndepEv_of_condExpKernel_map_eq h𝓔 (measurable_killedHistory hX) hΘ μ ?_
  have h := hμ.ae_condExpKernel_map_eq hκ (𝓔 := 𝓔) (F := univ) (fun ω _ => hord ω)
    (hev.mono fun ω₀ h _ => h)
  filter_upwards [h] with ω₀ hω₀ using hω₀ (mem_univ ω₀)

/-- **`Q_Θ` in kernel form, for a pair** (Aux. lemma 125: "conditionally on `ℰ`, their full joint law is one kernel
`Q_Θ` depending only on `Θ`"): if the regular conditional law of `(Y, Z)` given `ℰ` is almost surely `Q (Θ ω)` for a
Markov kernel `Q` and an `ℰ`-measurable `Θ`, then `σ(Y) ∨ σ(Z) ⟂ ℰ | σ(Θ)` — the hypothesis `hlaw` of (ER3)
(`Aux125Kernel.isAEDeterminedBy_of_condIndepEv`). -/
theorem condIndepEv_pair_of_condExpKernel_map_eq {β γ τ : Type*} [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ]
    [mτ : MeasurableSpace τ] {Y : Ω → β} {Z : Ω → γ} {Θ : Ω → τ} (h𝓔 : 𝓔 ≤ mΩ) (hY : Measurable Y)
    (hZ : Measurable Z) (hΘ : Measurable[𝓔] Θ) (Q : Kernel τ (β × γ)) [IsMarkovKernel Q]
    (hlaw : ∀ᵐ ω ∂P, (condExpKernel P 𝓔 ω).map (fun ω' => (Y ω', Z ω')) = Q (Θ ω)) :
    CondIndepEv (mτ.comap Θ) (mβ.comap Y ⊔ mγ.comap Z) 𝓔 P := by
  have h := Aux125Kernel.condIndepEv_of_condExpKernel_map_eq h𝓔 (hY.prodMk hZ) hΘ Q hlaw
  exact fun a b ha hb => h a b ((MeasurableSpace.comap_prodMk Y Z).ge a ha) hb

end Conditional

end Aux125Inputs

end Sec7

end InteractingSLE
