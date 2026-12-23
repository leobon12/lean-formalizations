import NonposCharge.Proofs.S12LocA
import NonposCharge.Proofs.S12All
import NonposCharge.Proofs.S10Cmp

/-!
# Theorem 12.4 (`thm:localconv`), second part: conditionally independent limits

`cpl γ κ κ'` is the law of `(W,X,Y)` when `W` has the law `γ` and `X`, `Y` are conditionally independent given `W` with the conditional laws `κ`, `κ'`.
* `tendsto_cpl_left`, `tendsto_cpl_right`: it depends continuously on the laws of `(W,X)` and `(W,Y)` separately.
* `psi_eq_cpl`: for limits of `(W,d_{t_n})` and `(W,d_{s_n})` the conditionally independent coupling is a limit of `(W,d_{t_n},d_{s_{m(n)}})`, so by Proposition 12.3 the two limit metrics agree.
* `exists_function`: a random element which agrees with a conditionally independent copy is a function of `W`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal BoundedContinuousFunction

namespace NonposCharge.Proofs.Loc12
open S10Lim S10Loc S10Can S10Scl

variable {d : ℕ}

section Coupling

variable {X : Type*} [MeasurableSpace X]

/-- The conditionally independent coupling. -/
def cpl (γ : Measure (Noise d)) (κ κ' : Kernel (Noise d) X) : NoiseLaw d (X × X) := ⟨γ ⊗ₘ (κ ×ₖ κ')⟩

theorem cpl_mem (γ : Measure (Noise d)) [IsProbabilityMeasure γ] (κ κ' : Kernel (Noise d) X) [IsMarkovKernel κ] [IsMarkovKernel κ'] :
    cpl γ κ κ' ∈ lawSet γ (X × X) := Measure.fst_compProd γ (κ ×ₖ κ')

theorem one_mem (γ : Measure (Noise d)) [IsProbabilityMeasure γ] (κ : Kernel (Noise d) X) [IsMarkovKernel κ] :
    (⟨γ ⊗ₘ κ⟩ : NoiseLaw d X) ∈ lawSet γ X := Measure.fst_compProd γ κ

variable [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [BorelSpace X]

omit [CompactSpace X] [MetrizableSpace X] in
theorem measurable_mean (κ : Kernel (Noise d) X) [IsMarkovKernel κ] (Ψ : X →ᵇ ℝ) : Measurable fun w => ∫ x, Ψ x ∂κ w :=
  (Ψ.continuous.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable

omit [CompactSpace X] [MetrizableSpace X] [BorelSpace X] in
theorem mean_le (κ : Kernel (Noise d) X) [IsMarkovKernel κ] (Ψ : X →ᵇ ℝ) (w : Noise d) : |∫ x, Ψ x ∂κ w| ≤ ‖Ψ‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := κ w) (Eventually.of_forall fun x => Ψ.norm_coe_le_norm x)
  simpa using h

omit [CompactSpace X] [MetrizableSpace X] in
theorem integral_one {γ : Measure (Noise d)} [IsProbabilityMeasure γ] (κ : Kernel (Noise d) X) [IsMarkovKernel κ]
    {A : Noise d → ℝ} (hA : Measurable A) {B : ℝ} (hB : ∀ w, |A w| ≤ B) (Ψ : X →ᵇ ℝ) :
    ∫ p, A p.1 * Ψ p.2 ∂(γ ⊗ₘ κ) = ∫ w, A w * ∫ x, Ψ x ∂κ w ∂γ := by
  have hi : Integrable (fun p : Noise d × X => A p.1 * Ψ p.2) (γ ⊗ₘ κ) :=
    Integrable.of_bound ((hA.comp measurable_fst).mul (Ψ.continuous.measurable.comp measurable_snd)).aestronglyMeasurable (B * ‖Ψ‖)
      (Eventually.of_forall fun p => by
        rw [norm_mul]; exact mul_le_mul (hB _) (Ψ.norm_coe_le_norm _) (norm_nonneg _) ((abs_nonneg _).trans (hB p.1)))
  rw [Measure.integral_compProd hi]
  simp only [integral_const_mul]

theorem integral_cpl {γ : Measure (Noise d)} [IsProbabilityMeasure γ] (κ κ' : Kernel (Noise d) X) [IsMarkovKernel κ] [IsMarkovKernel κ']
    {A : Noise d → ℝ} (hA : Measurable A) {B : ℝ} (hB : ∀ w, |A w| ≤ B) (Ψ₁ Ψ₂ : X →ᵇ ℝ) :
    ∫ p, A p.1 * (Ψ₁ p.2.1 * Ψ₂ p.2.2) ∂(cpl γ κ κ').toMeasure = ∫ w, A w * ((∫ x, Ψ₁ x ∂κ w) * ∫ x, Ψ₂ x ∂κ' w) ∂γ := by
  have := secondCountable_of_compact X
  have h := integral_one (γ := γ) (κ ×ₖ κ') hA hB (Ψ₁.compContinuous ⟨Prod.fst, continuous_fst⟩ * Ψ₂.compContinuous ⟨Prod.snd, continuous_snd⟩)
  refine h.trans (integral_congr_ae (Eventually.of_forall fun w => ?_))
  simp only [Kernel.prod_apply]
  exact congrArg (A w * ·) (integral_prod_mul (μ := κ w) (ν := κ' w) (fun x => Ψ₁ x) fun x => Ψ₂ x)

theorem tendsto_cpl_left {γ : Measure (Noise d)} [IsProbabilityMeasure γ] {u : ℕ → WhiteNoiseIndex d} {N : WhiteNoiseIndex d → ℕ → ℕ}
    (hc : IsCoded γ u N) {κ : ℕ → Kernel (Noise d) X} {κ₀ κ' : Kernel (Noise d) X} [∀ n, IsMarkovKernel (κ n)] [IsMarkovKernel κ₀] [IsMarkovKernel κ']
    (h : Tendsto (fun n => (⟨γ ⊗ₘ κ n⟩ : NoiseLaw d X)) atTop (𝓝 ⟨γ ⊗ₘ κ₀⟩)) : Tendsto (fun n => cpl γ (κ n) κ') atTop (𝓝 (cpl γ κ₀ κ')) := by
  refine tendsto_of_products hc (fun n => cpl_mem _ _ _) (cpl_mem _ _ _) fun A hA hB Ψ₁ Ψ₂ => ?_
  obtain ⟨B, hB⟩ := hB
  have hA' : Measurable fun w => A w * ∫ x, Ψ₂ x ∂κ' w := hA.mul (measurable_mean κ' Ψ₂)
  have hB' : ∀ w, |A w * ∫ x, Ψ₂ x ∂κ' w| ≤ B * ‖Ψ₂‖ := fun w => by
    rw [abs_mul]; exact mul_le_mul (hB w) (mean_le κ' Ψ₂ w) (abs_nonneg _) ((abs_nonneg _).trans (hB w))
  have e : ∀ (ρ : Kernel (Noise d) X) [IsMarkovKernel ρ], ∫ p, A p.1 * (Ψ₁ p.2.1 * Ψ₂ p.2.2) ∂(cpl γ ρ κ').toMeasure =
      ∫ p, (A p.1 * ∫ x, Ψ₂ x ∂κ' p.1) * Ψ₁ p.2 ∂(γ ⊗ₘ ρ) := fun ρ _ => by
    rw [integral_cpl ρ κ' hA hB, integral_one ρ hA' hB']
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    ring
  simp only [e]
  exact tendsto_stable hc (fun n => one_mem γ (κ n)) h hA' hB' Ψ₁

theorem tendsto_cpl_right {γ : Measure (Noise d)} [IsProbabilityMeasure γ] {u : ℕ → WhiteNoiseIndex d} {N : WhiteNoiseIndex d → ℕ → ℕ}
    (hc : IsCoded γ u N) {κ : ℕ → Kernel (Noise d) X} {κ₀ κ' : Kernel (Noise d) X} [∀ n, IsMarkovKernel (κ n)] [IsMarkovKernel κ₀] [IsMarkovKernel κ']
    (h : Tendsto (fun n => (⟨γ ⊗ₘ κ n⟩ : NoiseLaw d X)) atTop (𝓝 ⟨γ ⊗ₘ κ₀⟩)) : Tendsto (fun n => cpl γ κ' (κ n)) atTop (𝓝 (cpl γ κ' κ₀)) := by
  refine tendsto_of_products hc (fun n => cpl_mem _ _ _) (cpl_mem _ _ _) fun A hA hB Ψ₁ Ψ₂ => ?_
  obtain ⟨B, hB⟩ := hB
  have hA' : Measurable fun w => A w * ∫ x, Ψ₁ x ∂κ' w := hA.mul (measurable_mean κ' Ψ₁)
  have hB' : ∀ w, |A w * ∫ x, Ψ₁ x ∂κ' w| ≤ B * ‖Ψ₁‖ := fun w => by
    rw [abs_mul]; exact mul_le_mul (hB w) (mean_le κ' Ψ₁ w) (abs_nonneg _) ((abs_nonneg _).trans (hB w))
  have e : ∀ (ρ : Kernel (Noise d) X) [IsMarkovKernel ρ], ∫ p, A p.1 * (Ψ₁ p.2.1 * Ψ₂ p.2.2) ∂(cpl γ κ' ρ).toMeasure =
      ∫ p, (A p.1 * ∫ x, Ψ₁ x ∂κ' p.1) * Ψ₂ p.2 ∂(γ ⊗ₘ ρ) := fun ρ _ => by
    rw [integral_cpl κ' ρ hA hB, integral_one ρ hA' hB']
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    ring
  simp only [e]
  exact tendsto_stable hc (fun n => one_mem γ (κ n)) h hA' hB' Ψ₂

end Coupling

/-- Iterated limits are limits along a sequence `(n, m(n))` with `m(n) ≥ n`. -/
theorem exists_diagonal {Y : Type*} [TopologicalSpace Y] [MetrizableSpace Y] {f : ℕ → ℕ → Y} {g : ℕ → Y} {l : Y}
    (h : ∀ n, Tendsto (f n) atTop (𝓝 (g n))) (hg : Tendsto g atTop (𝓝 l)) :
    ∃ m : ℕ → ℕ, (∀ n, n ≤ m n) ∧ Tendsto (fun n => f n (m n)) atTop (𝓝 l) := by
  let _ := metrizableSpaceMetric Y
  have key : ∀ n : ℕ, ∃ m, n ≤ m ∧ dist (f n m) (g n) < 1 / ((n : ℝ) + 1) := fun n =>
    ((eventually_ge_atTop n).and (Metric.tendsto_nhds.1 (h n) _ Nat.one_div_pos_of_nat)).exists
  choose m hm hd using key
  refine ⟨m, hm, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 := h1.add (tendsto_iff_dist_tendsto_zero.1 hg)
  rw [add_zero] at h2
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_triangle _ (g n) _).trans (add_le_add (hd n).le le_rfl)) h2

/-- If `ψ(X) = ψ(Y)` for the conditionally independent coupling of `(W,Y)` with itself, then `ψ(Y)` is a Borel function of `W`. -/
theorem exists_function {X G : Type*} [MeasurableSpace X] [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G] {γ : Measure (Noise d)}
    [IsProbabilityMeasure γ] {κ : Kernel (Noise d) X} [IsMarkovKernel κ] {ψ : X → G} (hψ : Measurable ψ)
    (h : ∀ᵐ p ∂(cpl γ κ κ).toMeasure, ψ p.2.1 = ψ p.2.2) : ∃ φ : Noise d → G, Measurable φ ∧ ∀ᵐ p ∂(γ ⊗ₘ κ), ψ p.2 = φ p.1 := by
  let e : G → ℝ := embeddingReal G
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal G
  have hm : Measurable fun x => e (ψ x) := he.measurable.comp hψ
  let c : Noise d → ℝ := fun w => ∫ x, e (ψ x) ∂κ w
  have hc : Measurable c := (hm.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  refine ⟨fun w => he.invFun (c w), he.measurable_invFun.comp hc, ?_⟩
  have h1 : ∀ᵐ p ∂(γ ⊗ₘ κ), e (ψ p.2) = c p.1 := by
    refine Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun (hm.comp measurable_snd) (hc.comp measurable_fst)) ?_
    filter_upwards [Measure.ae_ae_of_ae_compProd h] with w hw
    rw [Kernel.prod_apply] at hw
    obtain ⟨x₀, hx₀⟩ := (Measure.ae_ae_of_ae_prod hw).exists
    have h2 : c w = e (ψ x₀) := by
      have h3 : c w = ∫ _, e (ψ x₀) ∂κ w := integral_congr_ae (hx₀.mono fun x hx => by dsimp only at hx ⊢; rw [hx])
      rw [h3]; simp
    exact hx₀.mono fun x hx => by dsimp only at hx ⊢; rw [h2, hx]
  exact h1.mono fun p hp => by dsimp only; rw [← hp]; exact (he.leftInverse_invFun _).symm

end NonposCharge.Proofs.Loc12
