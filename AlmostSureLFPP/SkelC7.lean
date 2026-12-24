import AlmostSureLFPP.SkelC6
import SupercriticalLQGUniqueness.B2.Strong.WeakOfStrong
import SupercriticalLQGUniqueness.Implementation.WeakLQGMetric_unique

/-!
# Part C, rigidity in the plane: exact statements of C11, C12, C13

`W.Seq` in the field world. Along a subsequence the metrics converge almost surely, with all bounded weights, to `E(h)`, `E` a Borel function of the field, `C⁻¹D ≤ E ≤ CD` (C11). There is a rule on `𝒟'(ℂ)` with the first five clauses of the planar definition `IsWeakLQGMetric` which gives `E(h)` for the pinned field (C12: the clauses are for ALL fields `h + f`, `f` random and unbounded).
The last clause, tightness over the scales with the numbers `r^{ψq}`, comes from the comparison with `D` (C13). So the uniqueness theorem of the planar library gives `E = cD`; `c = 1` by the medians (D1, D2). The assembly C14 is `c2_of_ch` in `SkelChSeamC.lean`.

**Remarks.**
* C12: the rule "limit along the subsequence if it exists" does not work for unbounded `f`. The rule is, `T^n_g` the metric of the cutoff `n` of `g`: `L_R(g)` = the lsc limit inferior of `T^n_g(·,·;Q_R)` on `Q_R × Q_R`, `∞` outside; `𝓔(g) = inf_R L_R(g)` if this is an lsc metric, else a fixed one. The statement does not mention the rule: only the five clauses are used.
* C11 is not a consequence of the locality of `T^n` alone (weak limits do not keep measurability); `Inputs.L5ObsLocality` needs the Markov decomposition.
* C13 has the constants `r^{ψq}`, no diagonal sequence and no `IsPfeWeakMetric`.
* No averages over levels and no B8 in the plane.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw ofCont)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Skel

/-- **The first five clauses of `SupercriticalLQGUniqueness.IsWeakLQGMetric`**: Borel; length metric; the internal metric on an open set is a function of the field there; Weyl scaling for all continuous functions at once; translations. All for the whole-plane GFF plus a random continuous function. -/
def WeakCore (ψ : ℝ) (E : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric) : Prop :=
  Measurable E ∧
  (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → LQGMetric.DistC), LQGMetric.IsGFFPlusCont h P → ∀ᵐ ω ∂P, (E (h ω)).IsLengthSpace) ∧
  (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → LQGMetric.DistC), LQGMetric.IsGFFPlusCont h P → ∀ U : TopologicalSpace.Opens ℂ,
    ∃ F : LQGMetric.DistOn U → (↥(U : Set ℂ) × ↥(U : Set ℂ) → ℝ≥0∞), Measurable F ∧ ∀ᵐ ω ∂P, (E (h ω)).internal (U : Set ℂ) = F (LQGMetric.restrictTo U (h ω))) ∧
  (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → LQGMetric.DistC), LQGMetric.IsGFFPlusCont h P →
    ∀ᵐ ω ∂P, ∀ f : C(ℂ, ℝ), SupercriticalLQGUniqueness.weylScale ψ f (E (h ω)) = (E (LQGMetric.addFun (h ω) f)).1) ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → LQGMetric.DistC), LQGMetric.IsGFFPlusCont h P → ∀ z : ℂ, ∀ᵐ ω ∂P, ∀ u v : ℂ,
    (E (SupercriticalLQGUniqueness.translateDist z (h ω))).1 (u, v) = (E (h ω)).1 (u + z, v + z)

/-- `C⁻¹ D ≤ E ≤ C D`, all pairs of points -/
def Comp2 (C : ℝ) (D E : LSCMetric (Space 2)) : Prop := ∀ x, E x ≤ ENNReal.ofReal C * D x ∧ D x ≤ ENNReal.ofReal C * E x

/-- the conclusion of C11 for the fields `φ_n`: `E` is a length metric comparable with `D`, and `e^{ψ g}T_n → e^{ψ g}·E` for every bounded continuous `g`, `T_n` the metric of `φ_n` -/
def LimAll (ψ C : ℝ) (D E : LSCMetric (Space 2)) (φ : ℕ → C(Space 2, ℝ)) : Prop :=
  Comp2 C D E ∧ E.toExtMetric.IsLength ∧ ∀ g : C(Space 2, ℝ), (∃ B : ℝ, ∀ x, |g x| ≤ B) → Assembly.EpiConverges (fun n p => lfppDist ψ (φ n + g) p) (expWeight ψ g E)

/-- **C11 (OBS)**: for `W.Seq` in the field world, any normalizers `a n`: every subsequence has a further one along which the metrics converge almost surely, with all bounded weights, to a Borel function `E` of the field, `C⁻¹D ≤ E ≤ CD`, `C = C(Λ, ψ)`.
Proof: joint limits in law `(h, E)` exist and `E ≍ D` (B6b, J20); `Inputs.L5ObsLocality` for them by the Markov decomposition `h = h̊ + 𝔥` in `V`, `Inputs.L5Geo` from `E ≍ D`; `l5_copy_eq_of_obsLocality`: `E` is a function of `h`, so the convergence is in probability. The weights: J19 with `C = 1`, `S_∞` for `E` from B11. -/
def StC11 : Prop := ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution 2 → LSCMetric (Space 2)), 0 < ψ → IsCh 2 ψ q → IsLQGMetric ψ q D → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C : ℝ, 1 ≤ C ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsNormalizedLGF h P) (κ : ℕ → Mollifier 2) (a : ℕ → Scale → ℝ) (ρ v : ℕ → ℝ), (World.field (d := 2) h hh).Seq (fun n => some (κ n)) ψ a D Λ p₀ ρ v →
    ∀ u : ℕ → ℕ, StrictMono u → ∃ (t : ℕ → ℕ) (E : Distribution 2 → LSCMetric (Space 2)), StrictMono t ∧ Measurable E ∧
      ∀ᵐ ω ∂P, LimAll ψ C (D (h ω)) (E (h ω)) fun n => nfld ψ (a (u (t n)) (dep (v (u (t n))))) (mollifiedField (κ (u (t n))) (dep (v (u (t n)))) (h ω))

/-- **C12 (RULE)**: cutoffs `κ n` at the depths `v n`, radii `ρ n 2^{-v n} → 0`, any units `b n`. If almost surely the metrics converge with all bounded weights to `E(h)`, `E` Borel, `E ≍ D`, then there is a rule on `𝒟'(ℂ)` with the five clauses which gives `E(h)` for every pinned field `h`. No package is used.
Proof: the rule in the header; `𝓔(h+f) = e^{ψf}·E(h)` for all continuous `f` at once: inside `Q_R` only `f|_{Q_R}` counts. `e^{ψf}·E` is lsc for unbounded `f`: contact shells of `D` at small scales (J6) around both points. Internal metrics: the same rule with finite unions of dyadic boxes in the place of `Q_R`. Translations: `T^n` commutes with them, and the rule does not depend on the exhaustion. -/
def StC12 : Prop := ∀ (ψ q C : ℝ) (D E : Distribution 2 → LSCMetric (Space 2)), 0 < ψ → IsLQGMetric ψ q D → Measurable E → 1 ≤ C → ∀ (κ : ℕ → Mollifier 2) (ρ v b : ℕ → ℝ), (∀ n, tsupport (κ n).1 ⊆ Metric.closedBall 0 (ρ n)) → Tendsto v atTop atTop → Tendsto (fun n => ρ n * (2 : ℝ) ^ (-v n)) atTop (𝓝 0) → (∀ n, 0 < b n) →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2), IsNormalizedLGF h P → (∀ᵐ ω ∂P, LimAll ψ C (D (h ω)) (E (h ω)) fun n => nfld ψ (b n) (mollifiedField (κ n) (dep (v n)) (h ω))) →
    ∃ 𝓔 : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric, WeakCore ψ 𝓔 ∧ ∀ᵐ ω ∂P, ofPlane 𝓔 (h ω) = E (h ω)

/-- **C13 (WEAK)**: the five clauses and `C⁻¹𝓓 ≤ 𝓔 ≤ C𝓓` for a pinned field, `𝓓` a strong metric with the exponent `q`, give the last clause: the crossing and the surrounding cost of `𝓔` at the radius `r`, divided by `r^{ψq}e^{ψ h_r(0)}`, and the inverses, are tight. (`tightness_of_strong` for `𝓓`; the costs are infima of lengths, so they are comparable.) -/
def StC13 : Prop := ∀ (ψ : ℝ) (hψ : ψ ∈ Ioi (0 : ℝ)) (q C : ℝ) (𝓓 𝓔 : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric), SupercriticalLQGUniqueness.IsStrongLQGMetric ⟨ψ, hψ⟩ q 𝓓 → WeakCore ψ 𝓔 → 1 ≤ C →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2), IsNormalizedLGF h P → (∀ᵐ ω ∂P, Comp2 C (ofPlane 𝓓 (h ω)) (ofPlane 𝓔 (h ω))) → SupercriticalLQGUniqueness.IsWeakLQGMetric ⟨ψ, hψ⟩ q 𝓔

theorem UniqMed.congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ≥0∞} (hu : UniqMed P X) (h : X =ᵐ[P] Y) : UniqMed P Y := fun m hm => by
  rw [← lowerMed_congr h]
  refine hu m ⟨hm.1.trans_eq (measure_congr ?_), hm.2.trans_eq (measure_congr ?_)⟩ <;>
  · filter_upwards [h] with ω hω
    exact propext (by rw [hω])

theorem epi_const_mul {α : Type*} [TopologicalSpace α] {F : ℕ → α → ℝ≥0∞} {E : α → ℝ≥0∞} (h : Assembly.EpiConverges F E) {k : ℝ≥0∞} (hk : k ≠ ∞) : Assembly.EpiConverges (fun n p => k * F n p) fun p => k * E p := by
  refine ⟨fun z x hz => ?_, fun x => ?_⟩
  · rw [ENNReal.liminf_const_mul_of_ne_top hk]
    exact mul_le_mul_right (h.1 z x hz) _
  · obtain ⟨z, hz, h1⟩ := h.2 x
    exact ⟨z, hz, ENNReal.Tendsto.const_mul h1 (.inr hk)⟩

/-- `vk ρ / v → 0` implies that the supports shrink -/
theorem rad_small {ρ v : ℕ → ℝ} (h0 : ∀ n, 0 ≤ ρ n) (hv : Tendsto v atTop atTop) (h : Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0)) : Tendsto (fun n => ρ n * (2 : ℝ) ^ (-v n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => (2 : ℝ) ^ (-((1 / 2) * v n))) atTop (𝓝 0) := (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp (hv.const_mul_atTop (by norm_num)))
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (h0 n) (Real.rpow_nonneg two_pos.le _)) ?_ h1
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hv.eventually (eventually_gt_atTop 0)] with n h2 h3
  have h4 : vk (ρ n) < 1 / 2 * v n := (div_lt_iff₀ h3).1 h2
  have h5 : ρ n ≤ (2 : ℝ) ^ vk (ρ n) := by
    rw [vk, Real.rpow_logb two_pos (by norm_num) (by positivity)]
    linarith [le_max_left (ρ n) 0, le_max_right (ρ n) 0]
  calc ρ n * (2 : ℝ) ^ (-v n) ≤ (2 : ℝ) ^ (1 / 2 * v n) * (2 : ℝ) ^ (-v n) := by
        gcongr
        exact h5.trans (Real.rpow_le_rpow_of_exponent_le one_le_two h4.le)
    _ = _ := by rw [← Real.rpow_add two_pos]; congr 1; ring

end AlmostSureLFPP.Skel
