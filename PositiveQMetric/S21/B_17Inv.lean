import PositiveQMetric.S21.B_EventField

/-!
# SV-21.17: pinning invariance of the output events, almost surely

Theorem 13.46, paper p. 97, text lines 5124–5130 (SV-21.17 of the blueprint, second paragraph):
"Pinning inserts a constant Weyl factor, but every event has normalized distances/units and
SV-21.7's scalar-invariant selector, so it is unchanged."

* `s21B_outputEvent_congr`: the literal output event depends on a field only through its metric
  data; two fields with the same data (e.g. the **normalized** data `D/S`, `E/S`, `D_{·-f_Z}/S`,
  endpoint sets, units `s_i/S`, unit `1`, which are unchanged by adding a constant to the field)
  lie in the same events. No selector is involved (selector-free events).
* `s21B_gaussian_output_moment_unpinned_ae`: the SV-21.17 moment bound needs the agreement of the
  pinned and unpinned shifted events only almost surely (the Weyl identities hold on one
  almost-sure event, simultaneously for all continuous perturbations).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric

variable {d : ℕ}

/-- The output event depends on the field only through its metric data. -/
theorem s21B_outputEvent_congr {ι : Type*}
    (Dm Em : DistRd d → ExtMetric (Space d)) (Dz : Finset ι → DistRd d → ExtMetric (Space d))
    (K : Set (Space d)) (K₁f K₂f : DistRd d → Set (Space d)) (Sf : DistRd d → ℝ)
    (sf : ι → DistRd d → ℝ) {ξ C c₁ b₀ g q δ κ c qR Hr : ℝ} (f : ι → Space d → ℝ)
    (R : ι → Set (Space d)) (Z : Finset ι) {G G' : DistRd d}
    (hDm : Dm G' = Dm G) (hEm : Em G' = Em G) (hDz : Dz Z G' = Dz Z G)
    (hK₁ : K₁f G' = K₁f G) (hK₂ : K₂f G' = K₂f G) (hS : Sf G' = Sf G)
    (hs : ∀ i, sf i G' = sf i G) :
    G' ∈ s21BOutputEvent Dm Em Dz K K₁f K₂f Sf sf ξ C c₁ b₀ g q δ κ c qR Hr f R Z ↔
      G ∈ s21BOutputEvent Dm Em Dz K K₁f K₂f Sf sf ξ C c₁ b₀ g q δ κ c qR Hr f R Z := by
  have hsfun : (fun i => sf i G') = fun i => sf i G := funext hs
  simp only [s21BOutputEvent, Set.mem_setOf_eq, hDm, hEm, hDz, hK₁, hK₂, hS, hsfun]

open Classical in
/-- **SV-21.17, unpinned form with almost-sure pinning invariance.** -/
theorem s21B_gaussian_output_moment_unpinned_ae (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsNormalizedLGF h P)
    {ι : Type*} (S : Finset ι) (A : ι → Set (DistRd d))
    (hA : ∀ i, NullMeasurableSet (A i) (P.map h)) (F : ι → C(Space d, ℝ))
    (hinv : ∀ᵐ ω ∂P, ∀ i ∈ S, (shiftNorm (h ω) (F i) ∈ A i ↔ addFun (h ω) (F i) ∈ A i))
    {M α H K q ε κ₂ θ₀ : ℝ} {m k : ℕ}
    (hF : ∀ i, IsCMBounded (F i) M)
    (hα0 : 0 < α) (hα1 : α < 1) (hH : 1 ≤ H) (hK : 0 ≤ K)
    (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 < ε)
    (hκ : 0 ≤ κ₂) (hθ : 0 ≤ θ₀) (hmk : m ≤ k) (hunit : q ≤ ε ^ θ₀)
    (hcard : (S.card : ℝ) ≤ (H * ε ^ (-2 * (d : ℝ))) ^ m)
    (hshift : ∀ᵐ ω ∂P,
      ((S.filter (fun i => addFun (h ω) (F i) ∈ A i)).card : ℝ) ≤
        K * q ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊))) :
    Integrable (fun ω => ((S.filter (fun i => h ω ∈ A i)).card : ℝ)) P ∧
      q ^ m * (∫ ω, ((S.filter (fun i => h ω ∈ A i)).card : ℝ) ∂P) ≤
        (Real.exp (α / (2 * (1 - α)) * M ^ 2) *
          H ^ ((k : ℝ) * (1 - α)) * K ^ α) *
          ε ^ ((α * κ₂ * θ₀ - 2 * (d : ℝ) * (1 - α)) * (m : ℝ)) := by
  refine s21B_gaussian_output_moment_nullMeasurable hd P h hh S A hA F hF hα0 hα1 hH hK hq
    hq1 hε hκ hθ hmk hunit hcard ?_
  filter_upwards [hshift, hinv] with ω hω hiω
  have hfilt : S.filter (fun i => shiftNorm (h ω) (F i) ∈ A i) =
      S.filter (fun i => addFun (h ω) (F i) ∈ A i) :=
    Finset.filter_congr fun i hi => hiω i hi
  rw [hfilt]
  exact hω

open Classical in
/-- `S21OutputMoment` for the literal counts with almost-sure pinning invariance. -/
theorem s21B_outputMoment_of_shifted_counts_ae (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsNormalizedLGF h P)
    {ι β Lab : Type*} (menu : Finset ι) (bins : Finset β) (U : ι → β → Finset Lab)
    (Ev : ι → β → Finset Lab → Set (DistRd d))
    (hEv : ∀ e b Z, NullMeasurableSet (Ev e b Z) (P.map h))
    (F : ι → β → Finset Lab → C(Space d, ℝ)) (q : β → ℝ) (r k : ℕ)
    (hinv : ∀ e ∈ menu, ∀ b ∈ bins, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂P,
      ∀ Z ∈ (U e b).powersetCard m,
        (shiftNorm (h ω) (F e b Z) ∈ Ev e b Z ↔ addFun (h ω) (F e b Z) ∈ Ev e b Z))
    {M : ℝ} (hF : ∀ e b Z, IsCMBounded (F e b Z) M)
    {α H K ε κ₂ θ₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hH : 1 ≤ H) (hK : 0 ≤ K) (hε : 0 < ε)
    (hκ : 0 ≤ κ₂) (hθ : 0 ≤ θ₀)
    (hq : ∀ b ∈ bins, 0 < q b ∧ q b ≤ 1 ∧ q b ≤ ε ^ θ₀)
    (hU : ∀ e ∈ menu, ∀ b ∈ bins, ((U e b).card : ℝ) ≤ H * ε ^ (-2 * (d : ℝ)))
    (hshift : ∀ e ∈ menu, ∀ b ∈ bins, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂P,
      ((((U e b).powersetCard m).filter
          (fun Z => addFun (h ω) (F e b Z) ∈ Ev e b Z)).card : ℝ) ≤
        K * q b ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊))) :
    S21OutputMoment P menu bins (fun e b m ω => s21BOutputCount (U e b) (Ev e b) m (h ω)) q r k
      (Real.exp (α / (2 * (1 - α)) * M ^ 2) * H ^ ((k : ℝ) * (1 - α)) * K ^ α) ε
      (α * κ₂ * θ₀ - 2 * (d : ℝ) * (1 - α)) := by
  intro e he b hb m hm
  obtain ⟨hq0, hq1, hqε⟩ := hq b hb
  have hcard := s21B_powersetCard_card_le (U e b) m (hU e he b hb)
  exact s21B_gaussian_output_moment_unpinned_ae hd P h hh ((U e b).powersetCard m) (Ev e b)
    (hEv e b) (F e b) (hinv e he b hb m hm) (fun Z => hF e b Z) hα0 hα1 hH hK hq0 hq1 hε hκ hθ
    (Finset.mem_Icc.mp hm).2 hqε hcard (hshift e he b hb m hm)

open Classical in
/-- **SV-21.18 data from the step conclusions, with almost-sure pinning invariance** (otherwise as
`s21B_suppressionData_of_steps`). -/
theorem s21B_suppressionData_of_steps_ae (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsNormalizedLGF h P) (D E : Ω → ExtMetric (Space d)) (C : ℝ)
    (z : Space d) (R AH pStar : ℝ) (s : Ω → ℝ) (hpStar : 0 < pStar)
    (huniform : ∀ c : ℝ, C / 2 ≤ c → c < C → ENNReal.ofReal pStar ≤
      P {ω | CappedWitness (D ω) (E ω) z R c (s ω) AH})
    {ι β : Type} {Lab : Type*} (menu : ℝ → Finset ι) (bins : ℝ → Finset β)
    (U : ℝ → ι → β → Finset Lab) (Ev : ℝ → ι → β → Finset Lab → Set (DistRd d))
    (F : ℝ → ι → β → Finset Lab → C(Space d, ℝ)) (q : ℝ → β → ℝ)
    (event bad : ℝ → Set Ω) (r k a : ℕ) (hk : 1 ≤ k)
    {εMax v₀ CM CB M α H K κ₂ θ₀ Ecost : ℝ}
    (hεMax : 0 < εMax) (hεMax1 : εMax ≤ 1) (hv₀ : 0 < v₀) (hCM : 0 ≤ CM) (hCB : 0 ≤ CB)
    (hα0 : 0 < α) (hα1 : α < 1) (hH : 1 ≤ H) (hK : 0 ≤ K) (hκ : 0 ≤ κ₂) (hθ : 0 ≤ θ₀)
    (hγ : 0 ≤ α * κ₂ * θ₀ - 2 * (d : ℝ) * (1 - α))
    (hdecay : Ecost < (α * κ₂ * θ₀ - 2 * (d : ℝ) * (1 - α)) * (r : ℝ))
    (hmenu : ∀ ε ∈ Ioo 0 εMax, ((menu ε).card : ℝ) ≤ CM * ε ^ (-Ecost))
    (hbins : ∀ ε ∈ Ioo 0 εMax, ((bins ε).card : ℝ) ≤ CB * (Real.log ε⁻¹) ^ a)
    (hv1 : ∀ ε ∈ Ioo 0 εMax, v₀ / (Real.log ε⁻¹) ^ 2 ≤ 1)
    (hq : ∀ ε ∈ Ioo 0 εMax, ∀ b ∈ bins ε, 0 < q ε b ∧ q ε b ≤ 1 ∧ q ε b ≤ ε ^ θ₀)
    (htransfer : ∀ ε ∈ Ioo 0 εMax, ∃ u : ℝ, C / 2 ≤ u ∧ u < C ∧
      {ω | CappedWitness (D ω) (E ω) z R u (s ω) AH} ⊆ bad ε ∪ event ε)
    (hbad : ∀ ε ∈ Ioo 0 εMax, P.real (bad ε) ≤ pStar / 4)
    (hout : ∀ ε ∈ Ioo 0 εMax, ∀ ω ∈ event ε, ∃ e ∈ menu ε, ∃ b ∈ bins ε, ∃ V ⊆ U ε e b,
      v₀ / (Real.log ε⁻¹) ^ 2 ≤ (V.card : ℝ) * q ε b ∧ 2 * k ≤ V.card ∧
      ∃ out : Finset Lab → Finset Lab, ∀ I ∈ V.powersetCard k,
        out I ⊆ I ∧ r ≤ (out I).card ∧ h ω ∈ Ev ε e b (out I))
    (hEv : ∀ ε e b Z, NullMeasurableSet (Ev ε e b Z) (P.map h))
    (hinv : ∀ ε ∈ Ioo 0 εMax, ∀ e ∈ menu ε, ∀ b ∈ bins ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂P,
      ∀ Z ∈ (U ε e b).powersetCard m,
        (shiftNorm (h ω) (F ε e b Z) ∈ Ev ε e b Z ↔ addFun (h ω) (F ε e b Z) ∈ Ev ε e b Z))
    (hF : ∀ ε e b Z, IsCMBounded (F ε e b Z) M)
    (hU : ∀ ε ∈ Ioo 0 εMax, ∀ e ∈ menu ε, ∀ b ∈ bins ε,
      ((U ε e b).card : ℝ) ≤ H * ε ^ (-2 * (d : ℝ)))
    (hshift : ∀ ε ∈ Ioo 0 εMax, ∀ e ∈ menu ε, ∀ b ∈ bins ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂P,
      ((((U ε e b).powersetCard m).filter
          (fun Z => addFun (h ω) (F ε e b Z) ∈ Ev ε e b Z)).card : ℝ) ≤
        K * q ε b ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊))) :
    S21SuppressionData P D E C := by
  refine ⟨z, R, AH, pStar, s, ι, β, menu, bins, event, bad,
    fun ε e b m ω => s21BOutputCount (U ε e b) (Ev ε e b) m (h ω), q, r, k, a, εMax,
    α * κ₂ * θ₀ - 2 * (d : ℝ) * (1 - α), v₀, ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ))⁻¹, CM, CB,
    Real.exp (α / (2 * (1 - α)) * M ^ 2) * H ^ ((k : ℝ) * (1 - α)) * K ^ α, Ecost,
    hpStar, huniform, hεMax, hγ, hv₀, by positivity, hCM, hCB, by positivity, hdecay, hmenu,
    hbins, fun ε hε b hb => (hq ε hε b hb).1.le,
    fun ε _ e _ b _ m _ ω => s21BOutputCount_nonneg _ _ _ _, htransfer, hbad, ?_, ?_⟩
  · intro ε hε
    have hε1 : ε < 1 := hε.2.trans_le hεMax1
    have hlog : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε.1).mpr hε1)
    have hv : 0 < v₀ / (Real.log ε⁻¹) ^ 2 := div_pos hv₀ (pow_pos hlog 2)
    exact s21B_weightedOutputCount_of_outputs (event ε) (menu ε) (bins ε) (U ε) (Ev ε) h (q ε)
      k r hk hv (hv1 ε hε) (fun b hb => (hq ε hε b hb).1.le) (hout ε hε)
  · intro ε hε
    exact s21B_outputMoment_of_shifted_counts_ae hd P h hh (menu ε) (bins ε) (U ε) (Ev ε)
      (hEv ε) (F ε) (q ε) r k (hinv ε hε) (hF ε) hα0 hα1 hH hK hε.1 hκ hθ (hq ε hε) (hU ε hε)
      (hshift ε hε)

end PositiveQMetric

#print axioms PositiveQMetric.s21B_outputEvent_congr
#print axioms PositiveQMetric.s21B_gaussian_output_moment_unpinned_ae
#print axioms PositiveQMetric.s21B_outputMoment_of_shifted_counts_ae
#print axioms PositiveQMetric.s21B_suppressionData_of_steps_ae
