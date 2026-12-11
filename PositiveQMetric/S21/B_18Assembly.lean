import PositiveQMetric.S21.Uniqueness
import PositiveQMetric.S21.B_17Null

/-!
# SV-21.18 from the literal output counts (assembly of SV-21.13, SV-21.16, SV-21.17)

Theorem 13.46, paper p. 97, text lines 5106–5138 (SV-21.13, SV-21.16–SV-21.18 of the blueprint).
The forward prover's packaged contradiction `s21_suppressionData_false` consumes abstract counts
`A ε e b m ω` with a pointwise weighted lower bound (SV-21.13) and Gaussian moments (SV-21.17).
Here the counts are the **literal** size-stratified output counts of the blueprint,

  `A_m(h) = #{Z ⊆ U : |Z| = m, h ∈ A_Z}`   (`s21BOutputCount`),

for the deterministic label universe `U` of each endpoint-menu pair and bin, and the two count
properties are **derived**:

* `s21B_weightedOutputCount_of_outputs` (SV-21.13): on the near-maximal event, some menu pair and
  bin carry a visited set `V ⊆ U` with `N q ≥ v_ε`, `N ≥ 2k`, and an output map on all `k`-subsets
  of `V` (SV-21.10/12: `out I ⊆ I`, `|out I| ≥ r`, `h ∈ A_{out I}`); then the weighted count is at
  least `c_k v_ε^k`, `c_k = (2^{k+1} k!)⁻¹` (forward prover's `s21_weighted_output_lower_count`);
* `s21B_outputMoment_of_shifted_counts` (SV-21.17): from the a.s. unpinned shifted count bound
  `#{Z : |Z| = m, h + f_Z ∈ A_Z} ≤ K q^{-(m - ⌈κ₂ m⌉)}` (SV-21.16), completed-measurable and
  constant-invariant events, CM bounds `‖f_Z‖ ≤ M`, and `|U| ≤ H ε^{-2d}`;
* `s21B_suppressionData_of_steps`: `S21SuppressionData` from these and the remaining step
  conclusions (SV-21.5's uniform witness probability, SV-21.6/9's transfer of the near-maximal
  witness event, menu and bin cardinalities, the exponent order); the forward prover's
  `s21_suppressionData_false` then gives the contradiction of SV-21.18.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric

open Classical in
/-- The literal output count `A_m(g) = #{Z ⊆ U : |Z| = m, g ∈ A_Z}`. -/
def s21BOutputCount {G Lab : Type*} (U : Finset Lab) (Ev : Finset Lab → Set G) (m : ℕ) (g : G) :
    ℝ :=
  (((U.powersetCard m).filter (fun Z => g ∈ Ev Z)).card : ℝ)

theorem s21BOutputCount_nonneg {G Lab : Type*} (U : Finset Lab) (Ev : Finset Lab → Set G)
    (m : ℕ) (g : G) : 0 ≤ s21BOutputCount U Ev m g := Nat.cast_nonneg _

open Classical in
/-- **SV-21.13 at one outcome.** A visited set `V ⊆ U` with `N q ≥ v`, `N ≥ 2k`, `0 < v ≤ 1`
and an output map on all `k`-subsets of `V` with `out I ⊆ I`, `r ≤ |out I|` and
`g ∈ A_{out I}` give `c_k v^k ≤ Σ_{m=r}^k q^m A_m(g)`. -/
theorem s21B_weightedCount_of_outputs {G Lab : Type*} (U V : Finset Lab) (hVU : V ⊆ U)
    (Ev : Finset Lab → Set G) (g : G) (k r : ℕ) (hk : 1 ≤ k) (out : Finset Lab → Finset Lab)
    (hout : ∀ I ∈ V.powersetCard k, out I ⊆ I ∧ r ≤ (out I).card ∧ g ∈ Ev (out I))
    {q v : ℝ} (hq : 0 ≤ q) (hv : 0 < v) (hv1 : v ≤ 1) (hunit : v ≤ (V.card : ℝ) * q)
    (hN : 2 * k ≤ V.card) :
    ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ))⁻¹ * v ^ k ≤
      ∑ m ∈ Finset.Icc r k, q ^ m * s21BOutputCount U Ev m g := by
  exact s21_weighted_output_lower_count U V hVU k r (fun Z => g ∈ Ev Z) out hout hq hv hv1
    hunit hN hk

/-- **SV-21.13 → `S21WeightedOutputCount`** for the literal counts. -/
theorem s21B_weightedOutputCount_of_outputs {Ω G ι β Lab : Type*} (event : Set Ω)
    (menu : Finset ι) (bins : Finset β) (U : ι → β → Finset Lab)
    (Ev : ι → β → Finset Lab → Set G) (h : Ω → G) (q : β → ℝ) (k r : ℕ) (hk : 1 ≤ k)
    {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hq : ∀ b ∈ bins, 0 ≤ q b)
    (hout : ∀ ω ∈ event, ∃ e ∈ menu, ∃ b ∈ bins, ∃ V ⊆ U e b,
      v ≤ (V.card : ℝ) * q b ∧ 2 * k ≤ V.card ∧
      ∃ out : Finset Lab → Finset Lab, ∀ I ∈ V.powersetCard k,
        out I ⊆ I ∧ r ≤ (out I).card ∧ h ω ∈ Ev e b (out I)) :
    S21WeightedOutputCount event menu bins
      (fun e b m ω => s21BOutputCount (U e b) (Ev e b) m (h ω)) q r k
      ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ))⁻¹ v := by
  intro ω hω
  obtain ⟨e, he, b, hb, V, hVU, hunit, hN, out, hout'⟩ := hout ω hω
  exact ⟨e, he, b, hb, s21B_weightedCount_of_outputs (U e b) V hVU (Ev e b) (h ω) k r hk out
    hout' (hq b hb) hv hv1 hunit hN⟩

/-- The size-`m` subsets of a universe of at most `H ε^{-2d}` labels number at most
`(H ε^{-2d})^m`. -/
theorem s21B_powersetCard_card_le {Lab : Type*} (U : Finset Lab) (m : ℕ) {B : ℝ}
    (hU : (U.card : ℝ) ≤ B) : ((U.powersetCard m).card : ℝ) ≤ B ^ m := by
  rw [Finset.card_powersetCard]
  calc ((U.card.choose m : ℕ) : ℝ) ≤ ((U.card ^ m : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_le_pow U.card m
    _ = (U.card : ℝ) ^ m := by push_cast; ring
    _ ≤ B ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) hU m

open Classical in
/-- **SV-21.17 → `S21OutputMoment`** for the literal counts, from SV-21.16's a.s. unpinned
shifted count bound. -/
theorem s21B_outputMoment_of_shifted_counts {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsNormalizedLGF h P)
    {ι β Lab : Type*} (menu : Finset ι) (bins : Finset β) (U : ι → β → Finset Lab)
    (Ev : ι → β → Finset Lab → Set (DistRd d))
    (hEv : ∀ e b Z, NullMeasurableSet (Ev e b Z) (P.map h))
    (hinv : ∀ e b Z (g : DistRd d) (c : ℝ), addConst g c ∈ Ev e b Z ↔ g ∈ Ev e b Z)
    (F : ι → β → Finset Lab → C(Space d, ℝ)) {M : ℝ} (hF : ∀ e b Z, IsCMBounded (F e b Z) M)
    (q : β → ℝ) (r k : ℕ) {α H K ε κ₂ θ₀ : ℝ}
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
  exact s21B_gaussian_output_moment_unpinned hd P h hh ((U e b).powersetCard m) (Ev e b)
    (hEv e b) (hinv e b) (F e b) (fun Z => hF e b Z) hα0 hα1 hH hK hq0 hq1 hε hκ hθ
    (Finset.mem_Icc.mp hm).2 hqε hcard (hshift e he b hb m hm)

open Classical in
/-- **SV-21.18 data from the step conclusions.** `S21SuppressionData` for the literal output
counts, from: SV-21.5 (`huniform`, uniform capped-witness probability `≥ p_*` for every threshold
in `[C/2, C)`); SV-21.6/9 (`htransfer`, `hbad`: the near-maximal witness event lies in the common
failure `bad ε` — probability `≤ p_*/4`, paid once — union the event where some menu pair and bin
carry the SV-21.13 output data `hout`); menu/bin cardinalities; SV-21.16 (`hshift`); the
measurability, constant invariance and CM bounds of SV-21.17; and the exponent order
`Ecost < γ r`, `γ = ακ₂θ₀ - 2d(1-α) ≥ 0`. -/
theorem s21B_suppressionData_of_steps {d : ℕ} (hd : 2 ≤ d)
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
    (hinv : ∀ ε e b Z (g : DistRd d) (c : ℝ), addConst g c ∈ Ev ε e b Z ↔ g ∈ Ev ε e b Z)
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
    exact s21B_outputMoment_of_shifted_counts hd P h hh (menu ε) (bins ε) (U ε) (Ev ε)
      (hEv ε) (hinv ε) (F ε) (hF ε) (q ε) r k hα0 hα1 hH hK hε.1 hκ hθ (hq ε hε) (hU ε hε)
      (hshift ε hε)

end PositiveQMetric

#print axioms PositiveQMetric.s21B_weightedCount_of_outputs
#print axioms PositiveQMetric.s21B_weightedOutputCount_of_outputs
#print axioms PositiveQMetric.s21B_powersetCard_card_le
#print axioms PositiveQMetric.s21B_outputMoment_of_shifted_counts
#print axioms PositiveQMetric.s21B_suppressionData_of_steps
