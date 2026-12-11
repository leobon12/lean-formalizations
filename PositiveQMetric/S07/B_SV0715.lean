import PositiveQMetric.S07.ShortBridges

/-!
# SV-07.14–15 with integrability: Lemma 7.5 / (7.7) in the form used by §10

Paper §7, Lemma 7.5 and (7.7), text lines 1624–1646 (PDF pp. 30–31),
steps SV-07.14–15 of `blueprint/SV-07.md`.

The fixed context of the blueprint requires that "Finiteness is proved before
using real integrals in place of extended integrals". The forward prover's
`deterministic_short_bridges` (`S07/ShortBridges.lean`) bounds the Bochner
integral `∫ (Dₙ(x,y;B₂)/Bₙ)^p` only; a Bochner bound alone says nothing for a
non-integrable function (its integral is `0`). The §10 consumer
`S07ShortBridgeInput` (`S10/BoundedComparison.lean`) needs the integrability
as well. This file supplies it:

* `s07B_short_bridge_power_integrable`: for every cutoff `n` and all `x, y ∈ B₂`,
  `(Dₙ(x,y;B₂)/Bₙ)^p` is integrable. The straight segment lies in the convex
  cube `B₂` and in the closed cube of radius `4` about `x`, so
  `Dₙ(x,y;B₂) ≤ |x-y| exp(ξ sup_{box x 4} Xₙ)`; the terminal case of the
  fixed-enlargement estimate (Lemma 2.5, `S02FixedCutoffLocalMomentInput`, at
  enlargement `A = 4·2ⁿ`, so `A·2⁻ⁿ = 4`) makes `exp(pξ sup)` integrable.
  Only integrability is taken from it; the constant is irrelevant here.
* `s07B_deterministic_short_bridges_integrable`: (7.7) for every compact
  `V₀ ⊆ B₂`, with integrability, in literally the shape of
  `S07ShortBridgeInput P D B B₂ p` (with `dist x y = ‖x - y‖`).
* `s07B_bridge_moment_ge_cutoff_integrable`: SV-07.14 (`bridge_moment_ge_cutoff`)
  with the same integrability added.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace PositiveQMetric

/-- The straight segment between two points of `B₂ = (-2,2)^d` stays in the
closed cube of radius `4` about its starting point. -/
theorem s07B_segPath_mem_box_four {d : ℕ} {x y : Space d}
    (hx : x ∈ HigherDimLFPP.cube d) (hy : y ∈ HigherDimLFPP.cube d)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HigherDimLFPP.segPath x y t ∈ HigherDimLFPP.Osc.box x 4 := by
  intro i
  simp only [HigherDimLFPP.segPath, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
  have hxi : |x i| < 2 := hx i
  have hyi : |y i| < 2 := hy i
  have hdiff : |y i - x i| ≤ 4 := by
    have := abs_sub (y i) (x i)
    linarith
  nlinarith [abs_nonneg (y i - x i), ht.2]

/-- Every finite-cutoff normalized internal distance between two points of
`B₂` has an integrable `p`-th power. -/
theorem s07B_short_bridge_power_integrable
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → C(Space d, ℝ)) (hXm : ∀ n, Measurable (X n))
    (G : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hLocal : S02FixedCutoffLocalMomentInput P (fun n x ω => X n ω x) G)
    {ξ p : ℝ} (hξ : 0 < ξ) (hp : 0 < p) (B : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    (n : ℕ) {x y : Space d} (hx : x ∈ HigherDimLFPP.cube d)
    (hy : y ∈ HigherDimLFPP.cube d) :
    Integrable (fun ω => (HigherDimLFPP.lfppDistOn ξ (X n ω)
      (HigherDimLFPP.cube d) x y / B n)^p) P := by
  set A : ℝ := 4 * (2:ℝ)^n with hA
  have hA0 : 0 < A := by positivity
  have hAr : A * rscale n = 4 := by
    rw [hA, rscale, inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  obtain ⟨_, _, _, hTerm⟩ := hLocal (p*ξ) A (mul_pos hp hξ) hA0
  obtain ⟨hSi, _⟩ := hTerm n x
  set S : Ω → ℝ := fun ω => bridgeLocalSup x A n (X n ω) with hS
  have hSi' : Integrable (fun ω => Real.exp (p*ξ*S ω)) P := by
    simpa only [hS, bridgeLocalSup] using hSi
  have hseg : MapsTo (HigherDimLFPP.segPath x y) (Icc 0 1) (HigherDimLFPP.cube d) :=
    HigherDimLFPP.mapsTo_segPath (HigherDimLFPP.convex_cube d) hx hy
  have hsegbox : ∀ t ∈ Icc (0:ℝ) 1,
      HigherDimLFPP.segPath x y t ∈ HigherDimLFPP.Osc.box x (A * rscale n) := by
    intro t ht
    rw [hAr]
    exact s07B_segPath_mem_box_four hx hy ht
  have hpath : ∀ ω, HigherDimLFPP.lfppDistOn ξ (X n ω) (HigherDimLFPP.cube d) x y ≤
      Real.exp (ξ * S ω) * dist x y := fun ω =>
    internal_distance_le_segment_sup hξ.le (X n ω).continuous hseg
      (fun t ht => le_bridgeLocalSup n (X n ω) (hsegbox t ht))
  set D : Ω → ℝ := fun ω =>
    HigherDimLFPP.lfppDistOn ξ (X n ω) (HigherDimLFPP.cube d) x y / B n with hD
  have hD0 : ∀ ω, 0 ≤ D ω := fun ω =>
    div_nonneg (HigherDimLFPP.lfppDistOn_nonneg _ _ _ _ _) (hB n).le
  have hDm : Measurable D :=
    ((HigherDimLFPP.measurable_lfppDistOn_continuousMap (HigherDimLFPP.isOpen_cube d) ξ
      x y).comp (hXm n)).div_const _
  set c : ℝ := (dist x y / B n)^p with hc
  have hpow : ∀ ω, (D ω)^p ≤ c * Real.exp (p*ξ*S ω) := by
    intro ω
    have h1 : D ω ≤ dist x y / B n * Real.exp (ξ * S ω) := by
      calc D ω = HigherDimLFPP.lfppDistOn ξ (X n ω) (HigherDimLFPP.cube d) x y / B n := rfl
        _ ≤ Real.exp (ξ * S ω) * dist x y / B n :=
          div_le_div_of_nonneg_right (hpath ω) (hB n).le
        _ = dist x y / B n * Real.exp (ξ * S ω) := by ring
    calc (D ω)^p ≤ (dist x y / B n * Real.exp (ξ * S ω))^p :=
          Real.rpow_le_rpow (hD0 ω) h1 hp.le
      _ = c * Real.exp (p*ξ*S ω) := by
          rw [Real.mul_rpow (div_nonneg dist_nonneg (hB n).le) (Real.exp_pos _).le,
            ← Real.exp_mul, hc]
          congr 2; ring
  have hmaj : Integrable (fun ω => c * Real.exp (p*ξ*S ω)) P := hSi'.const_mul c
  exact hmaj.mono' (hDm.pow_const p).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hD0 ω) _)]
      exact hpow ω)

/-- **SV-07.15, Lemma 7.5 / (7.7), with integrability**, for every compact
`V₀ ⊆ B₂`: there are `M ≥ 0` and `β > 0` such that for every cutoff `n`
and all deterministic `x, y ∈ V₀` the power `(Dₙ(x,y;B₂)/Bₙ)^p` is integrable
and `E[(Dₙ(x,y;B₂)/Bₙ)^p] ≤ M ‖x-y‖^β`. Here `Bₙ` is the combined envelope
(7.1) built from the actual reference moment and any positive crossing
envelope `C` with the upper B ratio of SV-07.5 (`hratio`; discharged for the
actual envelopes by `sharp_reference_envelope_ratios` /
`convolution_reference_envelope_ratios`). The hypotheses are exactly those of
`deterministic_short_bridges`. The statement is literally
`S07ShortBridgeInput P (fun n ω x y => Dₙ(x,y;B₂)) B B₂ p`. -/
theorem s07B_deterministic_short_bridges_integrable
    {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (H X : ℕ → Ω → C(Space d, ℝ)) (hHm : ∀ r, Measurable (H r))
    (hXm : ∀ r, Measurable (X r))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hSplit : S02ExactIndependentSplitInput P (fun n x ω => X n ω x)
      (fun n ω => (X n ω).continuous) G F)
    (hLocal : S02FixedCutoffLocalMomentInput P (fun n x ω => X n ω x) G)
    {ξ Q p δ K : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hp : 0 < p) (hp8 : p < 1/8)
    (hδ : δ < ξ*Q - 2*p*ξ^2) (hK : 1 ≤ K)
    (hLocalSup : E21LocalSupMomentInput P (fun k x ω => H k ω x) (fun k x ω => X k ω x))
    (hSup : S02GlobalSupMomentInput P H X)
    (hRaw : S04RawCoreConstructionInput P H X ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => X n ω x) ξ p Q)
    (C : ℕ → ℝ) (hC : ∀ n, 0 < C n)
    (hratio : ∀ t k : ℕ,
      combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C t /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C (t+k) ≤
          K * pow2 ((1-ξ*Q+δ)*k)) :
    ∀ V0 : Set (Space d), IsCompact V0 → V0 ⊆ HigherDimLFPP.cube d →
      ∃ M β : ℝ, 0 ≤ M ∧ 0 < β ∧
        ∀ n : ℕ, ∀ x ∈ V0, ∀ y ∈ V0,
          Integrable (fun ω => (HigherDimLFPP.lfppDistOn ξ (X n ω)
            (HigherDimLFPP.cube d) x y /
            combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C n)^p) P ∧
          (∫ ω, (HigherDimLFPP.lfppDistOn ξ (X n ω) (HigherDimLFPP.cube d) x y /
            combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C n)^p ∂P)
              ≤ M * ‖x - y‖^β := by
  intro V0 hcompact hinside
  obtain ⟨β, M, hβ, hM, hbound⟩ := deterministic_short_bridges hd H X hHm hXm G F hSplit
    hLocal hξ hQ hp hp8 hδ hK hLocalSup hSup hRaw hMoment C hC hratio hcompact hinside
  refine ⟨M, β, hM.le, hβ, fun n x hx y hy => ⟨?_, ?_⟩⟩
  · exact s07B_short_bridge_power_integrable X hXm G hLocal hξ hp _ (combinedEnvelope_pos hC) n
      (hinside hx) (hinside hy)
  · simpa only [dist_eq_norm] using hbound n x hx y hy

/-- **SV-07.14 with integrability**: the at-or-above-cutoff bridge bound of
`bridge_moment_ge_cutoff`, `E[(Dₙ(x,y;B₂)/Bₙ)^p] ≤ C 2^{-κk}` with
`κ = p(ξQ-δ₀) - p²ξ²/2`, together with integrability of the power. -/
theorem s07B_bridge_moment_ge_cutoff_integrable
    {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (H X : ℕ → Ω → C(Space d, ℝ)) (hHm : ∀ r, Measurable (H r))
    (hXm : ∀ r, Measurable (X r))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hSplit : S02ExactIndependentSplitInput P (fun n x ω => X n ω x)
      (fun n ω => (X n ω).continuous) G F)
    (hLocal : S02FixedCutoffLocalMomentInput P (fun n x ω => X n ω x) G)
    {ξ Q p δ K L : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hp : 0 < p) (hp8 : p < 1/8)
    (hδ : δ < ξ*Q - 2*p*ξ^2) (hK : 1 ≤ K) (hL : 4 < L)
    (hLocalSup : E21LocalSupMomentInput P (fun k x ω => H k ω x) (fun k x ω => X k ω x))
    (hSup : S02GlobalSupMomentInput P H X)
    (hRaw : S04RawCoreConstructionInput P H X ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => X n ω x) ξ p Q)
    (C : ℕ → ℝ) (hC : ∀ n, 0 < C n)
    (hratio : ∀ t k : ℕ,
      combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C t /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C (t+k) ≤
          K * pow2 ((1-ξ*Q+δ)*k))
    {V0 : Set (Space d)} (hcompact : IsCompact V0)
    (hinside : V0 ⊆ HigherDimLFPP.cube d) :
    ∃ k0 : ℕ, ∃ Cb : ℝ, 0 < Cb ∧ ∀ n k : ℕ, k ≤ n → k0 ≤ k →
      ∀ x ∈ V0, ∀ y ∈ V0,
      pow2 (-(k:ℝ)) ≤ dist x y → dist x y < pow2 (-(k:ℝ)+1) →
      Integrable (fun ω => (HigherDimLFPP.lfppDistOn ξ (X n ω) (HigherDimLFPP.cube d) x y /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C n)^p) P ∧
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (X n ω) (HigherDimLFPP.cube d) x y /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C n)^p ∂P) ≤
          Cb*pow2 (-(p*(ξ*Q-δ)-p^2*ξ^2/2)*k) := by
  obtain ⟨k0, Cb, hCb, h⟩ := bridge_moment_ge_cutoff hd H X hHm hXm G F hSplit hLocal
    hξ hQ hp hp8 hδ hK hL hLocalSup hSup hRaw hMoment C hC hratio hcompact hinside
  exact ⟨k0, Cb, hCb, fun n k hkn hk0 x hx y hy hlo hhi =>
    ⟨s07B_short_bridge_power_integrable X hXm G hLocal hξ hp _ (combinedEnvelope_pos hC) n
      (hinside hx) (hinside hy), h n k hkn hk0 x hx y hy hlo hhi⟩⟩

end PositiveQMetric

#print axioms PositiveQMetric.s07B_short_bridge_power_integrable
#print axioms PositiveQMetric.s07B_deterministic_short_bridges_integrable
#print axioms PositiveQMetric.s07B_bridge_moment_ge_cutoff_integrable
