import AlmostSureLFPP.SkelC6

/-!
# Rows and their limits: exact statements of C6, C7, C8

`rowSet` = all limits of rows of members `o (m n)` at depths `t n ≤ v (m n)` with `m n → ∞`, `t n → ∞` and `vk (ρ (m n)) / t n → 0`: far above the first depth `vk (ρ (m n))` at which the member `m n` is local. (Below it `World.Seq` contains no information, and for growing radii the statements would be false.)
`rowSys` is the canonical scale data on this set.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Rws
variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- all limits of rows at depths `t n → ∞`, `t n ≤ v (m n)` with `vk (ρ (m n)) / t n → 0` -/
def rowSet (S : Setup K P) (θ : Bool) (ψ : ℝ) (D : Distribution d → LSCMetric (Space d)) (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (ρ v : ℕ → ℝ) : Set (Env d) :=
  {e | ∃ (m : ℕ → ℕ) (t : ℕ → ℝ≥0), Tendsto m atTop atTop ∧ Tendsto t atTop atTop ∧ Tendsto (fun n => vk (ρ (m n)) / t n) atTop (𝓝 0) ∧ (∀ n, (t n : ℝ) ≤ v (m n)) ∧
    Tendsto (fun n => row S θ ψ D (o (m n)) (a (m n)) (t n)) atTop (𝓝 e)}

/-- the depths are far above the first depth of locality -/
theorem far {ρ : ℕ → ℝ} {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop) (h : Tendsto (fun n => vk (ρ n) / t n) atTop (𝓝 0)) : Tendsto (fun n => (t n : ℝ) - vk (ρ n)) atTop atTop := by
  have ht' : Tendsto (fun n => (t n : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 ht
  refine tendsto_atTop_mono' _ ?_ (ht'.const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)), ht'.eventually_gt_atTop 0] with n h1 h2
  rw [div_lt_iff₀ h2] at h1
  linarith

theorem vk_mono {r s : ℝ} (h : r ≤ s) : vk r ≤ vk s := by
  have := le_max_right r 0
  exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith [max_le_max_right 0 h])

theorem mapsTo_rowSet (S : Setup K P) (θ : Bool) (ψ : ℝ) (D : Distribution d → LSCMetric (Space d)) (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (ρ v : ℕ → ℝ) : MapsTo envShift (rowSet S θ ψ D o a ρ v) (rowSet S θ ψ D o a ρ v) := by
  rintro e ⟨m, t, hm, ht, hr, hv, h⟩
  have h1 : Tendsto (fun x : ℝ≥0 => x - 1) atTop atTop := tendsto_atTop_atTop.2 fun b => ⟨b + 1, fun a ha => le_tsub_of_add_le_right ha⟩
  refine ⟨m, fun n => t n - 1, hm, h1.comp ht, ?_, fun n => (NNReal.coe_le_coe.2 tsub_le_self).trans (hv n), ?_⟩
  · have h2 := hr.const_mul 2
    rw [mul_zero] at h2
    refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (vk_nonneg _) (t n - 1).2) ?_ h2
    filter_upwards [ht.eventually_ge_atTop 2] with n hn
    have h3 : (2 : ℝ) ≤ t n := by exact_mod_cast hn
    have h4 : ((t n - 1 : ℝ≥0) : ℝ) = t n - 1 := by rw [NNReal.coe_sub (one_le_two.trans hn), NNReal.coe_one]
    rw [h4, div_le_iff₀ (by linarith)]
    have h5 := vk_nonneg (ρ (m n))
    calc vk (ρ (m n)) = 2 * (vk (ρ (m n)) / t n) * (t n / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · simp only [row_shift]
    exact (continuous_envShift.tendsto e).comp h

/-- the canonical scale data on the set of limits of rows -/
def rowSys (S : Setup K P) (θ : Bool) (ψ : ℝ) (D : Distribution d → LSCMetric (Space d)) (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (ρ v : ℕ → ℝ) : ScaleData d (rowSet S θ ψ D o a ρ v) where
  shift := (mapsTo_rowSet S θ ψ D o a ρ v).restrict
  kD j e := e.1.1 j
  kE j e := e.1.2.1 j
  law e := (e.1.2.2 0).toMeasure.map fun p => (p.1, famMet p.2.1, famMet p.2.2)

end

/-- `Skel.OnRows`, where the conclusion may also contain the radii `ρ` -/
def OnRows (d : ℕ) [NeZero d] (X : ∀ (_ : 3 ≤ d) (K : NoiseKernel d) (_ _ _ : ℝ) (_ : Distribution d → LSCMetric (Space d)) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Setup K P) (_ : HasJointSharpField S) (_ : Bool) (_ : ℕ → Option (Mollifier d)) (_ _ : ℕ → ℝ), Prop) : Prop :=
  ∀ (hd : 3 ≤ d) (K : NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (s : ℝ), 0 < ψ → IsCh d ψ q → q ≤ 0 → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √d) → IsNormalized s D → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Setup K P) (hS : HasJointSharpField S) (θ : Bool) (o : ℕ → Option (Mollifier d)) (ρ v : ℕ → ℝ),
      (wld S hd hS θ).Seq o ψ (fun n => (wld S hd hS θ).med (o n) ψ s) D Λ p₀ ρ v → X hd K ψ s C D P S hS θ o ρ v

/-- **C6 (local limits)**: rows of members `m n → ∞` at depths `t n → ∞`, `t n ≤ v (m n)`, `vk (ρ (m n)) / t n → 0`, have a convergent subsequence. For every limit `e` and every `j`, almost surely for the `j`-th law: the infima over polycubes of both families are locally regular extended metrics `D`, `E`, the families are their outer limits, and `C⁻¹D ≤ E ≤ CD`. -/
def StC6 (d : ℕ) [NeZero d] : Prop := OnRows d fun hd _ ψ s C D _ _ _ _ S hS θ o ρ v =>
  let a := fun n => (wld S hd hS θ).med (o n) ψ s
  (∀ (m : ℕ → ℕ) (t : ℕ → ℝ≥0), Tendsto m atTop atTop → Tendsto t atTop atTop → Tendsto (fun n => vk (ρ (m n)) / t n) atTop (𝓝 0) → (∀ n, (t n : ℝ) ≤ v (m n)) →
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ e ∈ rowSet S θ ψ D o a ρ v, Tendsto (fun n => row S θ ψ D (o (m (r n))) (a (m (r n))) (t (r n))) atTop (𝓝 e)) ∧
  ∀ e ∈ rowSet S θ ψ D o a ρ v, ∀ j : ℕ, ∀ᵐ p ∂(e.2.2 j).toMeasure, SupercriticalLQGUniqueness.IsExtMetric (famInf p.2.1) ∧ SupercriticalLQGUniqueness.IsExtMetric (famInf p.2.2) ∧ IsLocallyRegular (famMet p.2.1) ∧ IsLocallyRegular (famMet p.2.2) ∧
    IsOuterLimit (famMet p.2.1) p.2.1 ∧ IsOuterLimit (famMet p.2.2) p.2.2 ∧ ∀ x, famMet p.2.2 x ≤ ENNReal.ofReal C * famMet p.2.1 x ∧ famMet p.2.1 x ≤ ENNReal.ofReal C * famMet p.2.2 x

/-- **C7 (rows)**: the set of limits is compact, metrizable, with its Borel structure; the canonical data are continuous, and they are a scale family as soon as (S5) and (S6) hold. ((S1) from `E ≍ D` at the depths `0` and `j`; (S2) Cameron-Martin; (S3) exact self-similarity, the coarse part `H_j ∗ κ_{2^{-t}} → H_j`; (S4) the collar has width `ρ 2^{-t} → 0`.) -/
def StC7 (d : ℕ) [NeZero d] : Prop := OnRows d fun hd K ψ s _ D _ _ _ _ S hS θ o ρ v =>
  let a := fun n => (wld S hd hS θ).med (o n) ψ s
  let A := rowSys S θ ψ D o a ρ v
  CompactSpace (rowSet S θ ψ D o a ρ v) ∧ MetrizableSpace (rowSet S θ ψ D o a ρ v) ∧ BorelSpace (rowSet S θ ψ D o a ρ v) ∧ Continuous A.shift ∧ (∀ j, Continuous (A.kD j) ∧ Continuous (A.kE j)) ∧ Measurable A.law ∧ (S5 K ψ A → S6 K ψ A → IsScaleFamily K ψ A)

/-- **C8 (certificates)**: (S5) and (S6) for the canonical data. (`Sys14.cert_pair`, `Sys14.bounds_pair` for the pair `(D,D)`; transfer to `E` with `C⁻¹D ≤ E ≤ CD` on the lengths of all curves, C6.) -/
def StC8 (d : ℕ) [NeZero d] : Prop := OnRows d fun hd K ψ s _ D _ _ _ _ S hS θ o ρ v =>
  let A := rowSys S θ ψ D o (fun n => (wld S hd hS θ).med (o n) ψ s) ρ v
  S5 K ψ A ∧ S6 K ψ A

end AlmostSureLFPP.Rws
