import PositiveQMetric.S21.B_17Inv
import PositiveQMetric.S21.SuppressionActual

/-!
# SV-21.18: the transfer/count part from the step conclusions

Theorem 13.46, paper p. 97, text lines 5126–5138. The forward prover splits SV-21.18's data into
Lemma 13.44 (SV-21.5, proved there for the actual unit) and `S21TransferCountData` (SV-21.6/9/13/17),
consumed per positive-probability local template by its Theorem 1.2 assembly
(`s21_theorem12_actual`). `s21B_transferCountData_of_steps_ae` produces the latter for the literal
output counts `A_m = #{Z : h ∈ A_Z}` from the step conclusions, exactly as
`s21B_suppressionData_of_steps_ae` (B_17Inv) does for the full data.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric

variable {d : ℕ}

open Classical in
/-- **The transfer/count part of SV-21.18's data** (`S21TransferCountData`, forward prover's
`SuppressionActual.lean`) from the step conclusions of SV-21.6/9 (transfer, failure, cardinalities),
SV-21.13 (`hout`), SV-21.16 (`hshift`) and SV-21.17 (`hEv`, a.s. `hinv`, CM bounds), for the
literal output counts. -/
theorem s21B_transferCountData_of_steps_ae (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsNormalizedLGF h P) (D E : Ω → ExtMetric (Space d)) (C : ℝ)
    (z : Space d) (R AH pStar : ℝ) (s : Ω → ℝ)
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
    S21TransferCountData P D E C z R AH pStar s := by
  refine ⟨ι, β, menu, bins, event, bad,
    fun ε e b m ω => s21BOutputCount (U ε e b) (Ev ε e b) m (h ω), q, r, k, a, εMax,
    α * κ₂ * θ₀ - 2 * (d : ℝ) * (1 - α), v₀, ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ))⁻¹, CM, CB,
    Real.exp (α / (2 * (1 - α)) * M ^ 2) * H ^ ((k : ℝ) * (1 - α)) * K ^ α, Ecost,
    hεMax, hγ, hv₀, by positivity, hCM, hCB, by positivity, hdecay, hmenu,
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

#print axioms PositiveQMetric.s21B_transferCountData_of_steps_ae
