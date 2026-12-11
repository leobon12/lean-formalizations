import LQGMetric.Prob.EfronStein
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory MeasurableSpace Filter
open scoped ENNReal Topology

namespace PositiveQMetric.Lit

private theorem es_projection_bound
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (G : ℕ → MeasurableSpace Ω) (hle : ∀ i, G i ≤ m₀) (hind : iIndep G P)
    {F : Ω → ℝ} (hF : MemLp F 2 P) (s : Finset ℕ) :
    Var[P[F | ⨆ i ∈ s, G i]; P] ≤
      ∑ i ∈ s, ∫ ω, (F ω - P[F | ⨆ j : {j // j ≠ i}, G j.val] ω) ^ 2 ∂P := by
  let B := ⨆ j ∈ s, G j
  have hB : B ≤ m₀ := iSup₂_le fun j _ => hle j
  refine (LQGMetric.efronStein_sigma G hle hind s
    (stronglyMeasurable_condExp (m := B)) (hF.condExp one_le_two)).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  let A := ⨆ j ∈ s.erase i, G j
  let H := ⨆ j : {j // j ≠ i}, G j.val
  have hH : H ≤ m₀ := iSup_le fun j => hle j
  have hAH : A ≤ H := iSup₂_le fun j hj =>
    le_iSup (fun j : {j // j ≠ i} => G j) ⟨j, (Finset.mem_erase.mp hj).1⟩
  have hAB : A ≤ B := iSup₂_mono' fun j hj =>
    ⟨j, Finset.erase_subset i s hj, le_rfl⟩
  have hBeq : B = G i ⊔ A := by
    dsimp [B, A]
    rw [← Finset.iSup_insert, Finset.insert_erase hi]
  have hindH : Indep (G i) H P := by
    have hh := indep_iSup_of_disjoint hle hind (S := {i}) (T := {j | j ≠ i})
      (by simp)
    simpa only [H, Set.mem_singleton_iff, Set.mem_ofPred_eq, iSup_iSup_eq_left, iSup_subtype] using hh
  have hkey : P[P[F | H] | B] =ᵐ[P] P[F | A] := by
    have hh := LQGMetric.condExp_sup_indep_eq hAH hH (hle i) hindH
      (stronglyMeasurable_condExp (m := H) (f := F)) integrable_condExp
    rw [← hBeq] at hh
    exact hh.trans (condExp_condExp_of_le hAH hH)
  have htower : P[P[F | B] | A] =ᵐ[P] P[F | A] :=
    condExp_condExp_of_le hAB hB
  have heq : (fun ω => (P[F | B] ω - P[P[F | B] | A] ω) ^ 2) =ᵐ[P]
      fun ω => (P[F - P[F | H] | B] ω) ^ 2 := by
    filter_upwards [condExp_sub (hF.integrable one_le_two) integrable_condExp B,
      hkey, htower] with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  exact (integral_congr_ae heq).le.trans
    (LQGMetric.es_integral_condExp_sq_le hB (hF.sub (hF.condExp one_le_two)))

/-- Countable Efron–Stein in sigma-algebra form. Extended nonnegative
expectations make the inequality meaningful even if the sum diverges. -/
theorem efronStein_countable_sigma
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (G : ℕ → MeasurableSpace Ω) (hle : ∀ i, G i ≤ m₀) (hind : iIndep G P)
    {F : Ω → ℝ} (hFm : StronglyMeasurable[⨆ i, G i] F) (hF : MemLp F 2 P) :
    evariance F P ≤ ∑' i, ∫⁻ ω,
      ENNReal.ofReal ((F ω - P[F | ⨆ j : {j // j ≠ i}, G j.val] ω) ^ 2) ∂P := by
  let ℱ : Filtration ℕ m₀ := {
    seq := fun n => ⨆ i ∈ Finset.range n, G i
    mono' := fun n k hnk => iSup₂_mono' fun i hi =>
      ⟨i, Finset.range_mono hnk hi, le_rfl⟩
    le' := fun n => iSup₂_le fun i _ => hle i }
  have hsup : (⨆ n, ℱ n) = ⨆ i, G i := by
    apply le_antisymm
    · exact iSup_le fun n => iSup₂_le fun i _ => le_iSup G i
    · refine iSup_le fun i => ?_
      exact (le_iSup₂ (f := fun j _ => G j) i (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans
        (le_iSup (fun n => ℱ n) (i + 1))
  have hconv := (hF.integrable one_le_two).tendsto_ae_condExp
    (ℱ := ℱ) (hsup.symm ▸ hFm)
  let C : ℝ≥0∞ := ∑' i, ∫⁻ ω,
    ENNReal.ofReal ((F ω - P[F | ⨆ j : {j // j ≠ i}, G j.val] ω) ^ 2) ∂P
  have hbound : ∀ n, (∫⁻ ω, ENNReal.ofReal ((P[F | ℱ n] ω - P[F]) ^ 2) ∂P) ≤ C := by
    intro n
    have hv := es_projection_bound G hle hind hF (Finset.range n)
    have hL : ENNReal.ofReal (Var[P[F | ℱ n]; P]) =
        ∫⁻ ω, ENNReal.ofReal ((P[F | ℱ n] ω - P[F]) ^ 2) ∂P := by
      rw [(hF.condExp one_le_two).ofReal_variance_eq, evariance_eq_lintegral_ofReal,
        integral_condExp (ℱ.le n)]
    rw [← hL]
    calc
      _ ≤ ENNReal.ofReal (∑ i ∈ Finset.range n,
          ∫ ω, (F ω - P[F | ⨆ j : {j // j ≠ i}, G j.val] ω) ^ 2 ∂P) :=
        ENNReal.ofReal_le_ofReal hv
      _ = ∑ i ∈ Finset.range n, ∫⁻ ω,
          ENNReal.ofReal ((F ω - P[F | ⨆ j : {j // j ≠ i}, G j.val] ω) ^ 2) ∂P := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg fun ω => sq_nonneg _)]
        apply Finset.sum_congr rfl
        intro i hi
        exact ofReal_integral_eq_lintegral_ofReal
          (hF.sub (hF.condExp one_le_two)).integrable_sq (ae_of_all _ fun ω => sq_nonneg _)
      _ ≤ C := ENNReal.sum_le_tsum (Finset.range n)
  rw [evariance_eq_lintegral_ofReal]
  calc
    _ = ∫⁻ ω, atTop.liminf (fun n => ENNReal.ofReal ((P[F | ℱ n] ω - P[F]) ^ 2)) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hconv] with ω hω
      exact ((ENNReal.continuous_ofReal.tendsto _).comp
        ((hω.sub_const P[F]).pow 2)).liminf_eq.symm
    _ ≤ atTop.liminf (fun n => ∫⁻ ω,
        ENNReal.ofReal ((P[F | ℱ n] ω - P[F]) ^ 2) ∂P) := by
      exact lintegral_liminf_le fun n =>
        (stronglyMeasurable_condExp.mono (ℱ.le n)).measurable.sub measurable_const
          |>.pow_const 2 |>.ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le (Filter.Eventually.frequently (Eventually.of_forall hbound))

end PositiveQMetric.Lit
