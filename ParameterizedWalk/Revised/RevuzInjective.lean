import ParameterizedWalk.Frozen.IsRevuzPCAF
import ParameterizedWalk.Brownian.BallGreenFunction
import ParameterizedWalk.Analysis.MeasureBallPotential
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The Revuz correspondence is one-to-one: a PCAF determines its Revuz measure (packet PW2-R14)

Revised paper of 7 Dec 2026, Remark 1.4 ("See Chapter 5 in [FOT11] for a discussion of the Revuz correspondence"). For a
measure `µ` carried by a bounded open `D` with the decay condition (1.15), the PCAF of `µ` exists
(`isRevuzPCAF_measurePCAF_of_decayCondition`) and is unique up to indistinguishability (`IsRevuzPCAF.ae_eq_measurePCAF`).
This module proves the converse direction of the correspondence: if one functional `A` is a PCAF with Revuz measure `µ` and
with Revuz measure `ν` (`IsRevuzPCAF D µ A` and `IsRevuzPCAF D ν A`), both with the decay condition on the open set `D`, then
`µ = ν` on `D`; if both vanish off `D`, then `µ = ν`.

The argument, on each ball `B = B_R(q) ⊆ D`:
1. the Revuz identity for `W = B` with the explicit Green function `G_B` (`isGreenFunction_ball`) gives
   `∫_B G_B(x, y) µ(dy) = E_x[A_{τ_B}] = ∫_B G_B(x, y) ν(dy)` for `x ∈ B`, so the Green potentials
   `u_µ = measureBallGreenPotential d q R µ` and `u_ν` agree on `B` (`lintegral_ofReal_ballGreen`, `u ≥ 0`);
2. `−Δu_µ = µ` in `𝒟'(B)` (Paper Prop 9.7(b), `integral_measureBallGreenPotential_mul_neg_laplacian`), hence
   `∫ φ dµ = ∫ φ dν` for every `φ ∈ C²_c` with support in `B`;
3. for an open `O ⊆ B`, the cutoffs `ψ_n = s(2(n+1) f − 1)` (`s` the smooth transition, `f` a smooth function with
   support `O` and values in `[0, 1]`) are `C²_c` with support in `O` and tend to `1_O`, so `µ(O) = ν(O)` (dominated
   convergence);
4. finite measures on `ℝ^d` are outer regular, so `µ|_B = ν|_B`;
5. a countable cover of `D` by balls inside `D` (Lindelöf) gives `µ|_D = ν|_D`.

* `measureBallGreenPotential_eq_of_isRevuzPCAF` (step 1), `integral_eq_of_isRevuzPCAF_ball` (step 2),
  `measure_isOpen_eq_of_integral_eq_ball` (step 3), `restrict_ball_eq_of_integral_eq` (step 4);
* `IsRevuzPCAF.restrict_eq_of_isRevuzPCAF`: `µ|_D = ν|_D` (step 5);
* `IsRevuzPCAF.measure_eq_of_isRevuzPCAF`: `µ = ν` when `µ Dᶜ = 0 = ν Dᶜ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set Metric Function
open scoped ENNReal NNReal Topology

open BouRabeeGwynne

namespace ParameterizedWalk

variable {d : ℕ}

section Ball

variable {μ ν : Measure (Euc d)} {q : Euc d} {R : ℝ}

/-- **Step 1.** If one functional `A` is a PCAF with Revuz measure `µ` and with Revuz measure `ν`, the Green potentials of
`µ` and `ν` on a ball `B_R(q) ⊆ D` agree on the ball: by the Revuz identity with the explicit Green function `G_B`, both
are `E_x[A_{τ_B}]`. -/
theorem measureBallGreenPotential_eq_of_isRevuzPCAF (hd : 2 ≤ d) {D : Set (Euc d)}
    {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hμA : IsRevuzPCAF D μ A) (hνA : IsRevuzPCAF D ν A) (hR : 0 < R)
    (hBD : ball q R ⊆ D) {δ₁ A₁ δ₂ A₂ : ℝ} (hδ₁ : δ₁ < 1) (hA₁ : 0 ≤ A₁)
    (hμ : HasDecayBound (μ.restrict (ball q R)) δ₁ A₁) (hδ₂ : δ₂ < 1) (hA₂ : 0 ≤ A₂)
    (hν : HasDecayBound (ν.restrict (ball q R)) δ₂ A₂) {x : Euc d} (hx : x ∈ ball q R) :
    measureBallGreenPotential d q R μ x = measureBallGreenPotential d q R ν x := by
  have hxc : x ∈ closedBall q R := ball_subset_closedBall hx
  have h1 := hμA.revuz (ball q R) isOpen_ball hBD _ (isGreenFunction_ball hd hR) x hx
  have h2 := hνA.revuz (ball q R) isOpen_ball hBD _ (isGreenFunction_ball hd hR) x hx
  rw [lintegral_ofReal_ballGreen hd hR hδ₁ hA₁ hμ hxc] at h1
  rw [lintegral_ofReal_ballGreen hd hR hδ₂ hA₂ hν hxc] at h2
  exact (ENNReal.ofReal_eq_ofReal_iff (measureBallGreenPotential_nonneg hd hR hδ₁ hμ hxc)
    (measureBallGreenPotential_nonneg hd hR hδ₂ hν hxc)).1 (h1.symm.trans h2)

/-- **Step 2.** In the setting of step 1 with `0 < δ₁, δ₂`, the measures `µ` and `ν` give the same integral to every
`φ ∈ C²_c` supported in the ball: `∫ φ dµ = ∫ u_µ (−Δφ) = ∫ u_ν (−Δφ) = ∫ φ dν` (Paper Prop 9.7(b)). -/
theorem integral_eq_of_isRevuzPCAF_ball (hd : 2 ≤ d) {D : Set (Euc d)}
    {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hμA : IsRevuzPCAF D μ A) (hνA : IsRevuzPCAF D ν A) (hR : 0 < R)
    (hBD : ball q R ⊆ D) {δ₁ A₁ δ₂ A₂ : ℝ} (hδ₁0 : 0 < δ₁) (hδ₁ : δ₁ < 1) (hA₁ : 0 ≤ A₁)
    (hμ : HasDecayBound (μ.restrict (ball q R)) δ₁ A₁) (hδ₂0 : 0 < δ₂) (hδ₂ : δ₂ < 1) (hA₂ : 0 ≤ A₂)
    (hν : HasDecayBound (ν.restrict (ball q R)) δ₂ A₂) {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ ball q R) :
    ∫ y, φ y ∂μ = ∫ y, φ y ∂ν := by
  rw [← integral_measureBallGreenPotential_mul_neg_laplacian hd hR hδ₁0 hδ₁ hA₁ hμ hφ hφc hφB,
    ← integral_measureBallGreenPotential_mul_neg_laplacian hd hR hδ₂0 hδ₂ hA₂ hν hφ hφc hφB]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : x ∈ ball q R
  · rw [measureBallGreenPotential_eq_of_isRevuzPCAF hd hμA hνA hR hBD hδ₁ hA₁ hμ hδ₂ hA₂ hν hx]
  · rw [laplacian_eq_zero_of_notMem_tsupport (fun h => hx (hφB h)), neg_zero, mul_zero, mul_zero]

/-- **Step 3.** Two measures, finite on the ball `B_R(q)`, that give the same integral to every `φ ∈ C²_c` supported in
the ball agree on every open subset `O` of the ball. The cutoffs `ψ_n = s(2(n+1) f − 1)` (`s` the smooth transition,
`f` smooth with support `O` and values in `[0, 1]`) are `C²_c` with support in `O`, take values in `[0, 1]` and tend to
`1_O` pointwise; dominated convergence gives `µ(O) = ν(O)`. -/
theorem measure_isOpen_eq_of_integral_eq_ball (hμB : μ (ball q R) ≠ ∞) (hνB : ν (ball q R) ≠ ∞)
    (h : ∀ φ : Euc d → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ ball q R →
      ∫ y, φ y ∂μ = ∫ y, φ y ∂ν)
    {O : Set (Euc d)} (hO : IsOpen O) (hOB : O ⊆ ball q R) : μ O = ν O := by
  obtain ⟨f, hfs, hf, hfr⟩ := hO.exists_contDiff_support_eq (n := ⊤)
  have hf0 : ∀ x, 0 ≤ f x := fun x => (hfr (mem_range_self x)).1
  have hfO : ∀ x, f x ≠ 0 ↔ x ∈ O := fun x => by rw [← hfs, mem_support]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → Euc d → ℝ,
      ∀ n x, ψ n x = Real.smoothTransition (2 * ((n : ℝ) + 1) * f x - 1) := ⟨_, fun _ _ => rfl⟩
  have hψ0 : ∀ n x, 0 ≤ ψ n x := fun n x => by rw [hψ]; exact Real.smoothTransition.nonneg _
  have hψ1 : ∀ n x, ψ n x ≤ 1 := fun n x => by rw [hψ]; exact Real.smoothTransition.le_one _
  have hsmooth : ∀ n, ContDiff ℝ 2 (ψ n) := fun n => by
    have hψn : ψ n = fun x => Real.smoothTransition (2 * ((n : ℝ) + 1) * f x - 1) := funext (hψ n)
    rw [hψn]
    exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul hf).sub contDiff_const)).of_le (by simp)
  -- the support of `ψ n` lies in the closed set `{1 ≤ 2(n+1) f} ⊆ O`
  have hsupp : ∀ n, support (ψ n) ⊆ {x | 1 ≤ 2 * ((n : ℝ) + 1) * f x} := by
    intro n x hx
    by_contra hlt
    rw [mem_ofPred_eq, not_le] at hlt
    exact hx (by rw [hψ]; exact Real.smoothTransition.zero_of_nonpos (by linarith))
  have hcl : ∀ n : ℕ, IsClosed {x | 1 ≤ 2 * ((n : ℝ) + 1) * f x} := fun n =>
    isClosed_le continuous_const (continuous_const.mul hf.continuous)
  have hsubO : ∀ n : ℕ, {x | 1 ≤ 2 * ((n : ℝ) + 1) * f x} ⊆ O := by
    intro n x hx
    refine (hfO x).1 fun hx0 => ?_
    rw [mem_ofPred_eq, hx0, mul_zero] at hx
    norm_num at hx
  have hts : ∀ n, tsupport (ψ n) ⊆ O := fun n => (closure_minimal (hsupp n) (hcl n)).trans (hsubO n)
  have hcpt : ∀ n, HasCompactSupport (ψ n) := fun n =>
    isCompact_of_isClosed_isBounded (isClosed_tsupport _) (isBounded_ball.subset ((hts n).trans hOB))
  -- pointwise convergence to `1_O`
  have hlim : ∀ x, Tendsto (fun n => ψ n x) atTop (𝓝 (O.indicator 1 x)) := by
    intro x
    by_cases hx : x ∈ O
    · rw [indicator_of_mem hx, Pi.one_apply]
      have hfx : 0 < f x := lt_of_le_of_ne (hf0 x) (Ne.symm ((hfO x).2 hx))
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / f x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : 1 < ((n : ℝ) + 1) * f x := by
        rw [← div_lt_iff₀ hfx]
        linarith
      rw [hψ, Real.smoothTransition.one_of_one_le (by linarith)]
    · have hfx : f x = 0 := by
        by_contra hne
        exact hx ((hfO x).1 hne)
      rw [indicator_of_notMem hx]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      show (0 : ℝ) = ψ n x
      rw [hψ, hfx, mul_zero, zero_sub, Real.smoothTransition.zero_of_nonpos (by norm_num)]
  -- dominated convergence, for any measure finite on the ball
  have key : ∀ σ : Measure (Euc d), σ (ball q R) ≠ ∞ →
      Tendsto (fun n => ∫ x, ψ n x ∂σ) atTop (𝓝 (σ.real O)) := by
    intro σ hσ
    rw [← integral_indicator_one hO.measurableSet]
    refine tendsto_integral_of_dominated_convergence ((ball q R).indicator 1)
      (fun n => (hsmooth n).continuous.aestronglyMeasurable)
      ((integrableOn_const hσ).integrable_indicator measurableSet_ball) (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ hlim)
    by_cases hx : x ∈ ball q R
    · rw [indicator_of_mem hx, Pi.one_apply, Real.norm_eq_abs, abs_of_nonneg (hψ0 n x)]
      exact hψ1 n x
    · have hxs : x ∉ tsupport (ψ n) := fun h' => hx (hOB (hts n h'))
      rw [image_eq_zero_of_notMem_tsupport hxs, norm_zero]
      exact indicator_nonneg (fun _ _ => zero_le_one) x
  have hreal : μ.real O = ν.real O :=
    tendsto_nhds_unique ((key μ hμB).congr fun n => h (ψ n) (hsmooth n) (hcpt n) ((hts n).trans hOB))
      (key ν hνB)
  rwa [measureReal_def, measureReal_def, ENNReal.toReal_eq_toReal_iff' (measure_ne_top_of_subset hOB hμB)
    (measure_ne_top_of_subset hOB hνB)] at hreal

/-- **Step 4.** Two measures, finite on the ball `B_R(q)`, that give the same integral to every `φ ∈ C²_c` supported in
the ball have the same restriction to the ball: both restrictions are finite, hence outer regular, and they agree on open
sets (step 3). -/
theorem restrict_ball_eq_of_integral_eq (hμB : μ (ball q R) ≠ ∞) (hνB : ν (ball q R) ≠ ∞)
    (h : ∀ φ : Euc d → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ ball q R →
      ∫ y, φ y ∂μ = ∫ y, φ y ∂ν) :
    μ.restrict (ball q R) = ν.restrict (ball q R) := by
  have : IsFiniteMeasure (μ.restrict (ball q R)) := isFiniteMeasure_restrict.2 hμB
  have : IsFiniteMeasure (ν.restrict (ball q R)) := isFiniteMeasure_restrict.2 hνB
  refine Measure.OuterRegular.ext_isOpen fun U hU => ?_
  rw [Measure.restrict_apply hU.measurableSet, Measure.restrict_apply hU.measurableSet]
  exact measure_isOpen_eq_of_integral_eq_ball hμB hνB h (hU.inter isOpen_ball) inter_subset_right

end Ball

/-- **The Revuz correspondence is injective on `D`.** If one functional `A` is a PCAF of Brownian motion killed on leaving
the open set `D` with Revuz measure `µ` and with Revuz measure `ν`, both with the decay condition (1.15) on `D`, then
`µ|_D = ν|_D`. Proof: steps 1–4 on every ball inside `D` (with the decay exponents raised to `max δ (1/2) > 0`,
`decayCondition_of_le`), and a countable cover of `D` by such balls. -/
theorem IsRevuzPCAF.restrict_eq_of_isRevuzPCAF (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D)
    {μ ν : Measure (Euc d)} {δ₁ C₁ δ₂ C₂ : ℝ} (hμ : DecayCondition D μ δ₁ C₁) (hν : DecayCondition D ν δ₂ C₂)
    {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hμA : IsRevuzPCAF D μ A) (hνA : IsRevuzPCAF D ν A) :
    μ.restrict D = ν.restrict D := by
  have hd1 : 1 ≤ d := by omega
  have hμ' := decayCondition_of_le hμ hd1 (le_max_left δ₁ (1 / 2)) (max_lt hμ.2.1 (by norm_num))
  have hν' := decayCondition_of_le hν hd1 (le_max_left δ₂ (1 / 2)) (max_lt hν.2.1 (by norm_num))
  have hδ0 : ∀ δ : ℝ, 0 < max δ (1 / 2) := fun δ => lt_max_of_lt_right (by norm_num)
  have hfin : ∀ (σ : Measure (Euc d)) (q : Euc d) (R δ B : ℝ), 0 < R →
      HasDecayBound (σ.restrict (ball q R)) δ B → σ (ball q R) ≠ ∞ := by
    intro σ q R δ B hR hσ
    have h := hσ q R hR
    rw [Measure.restrict_apply_self] at h
    exact (h.trans_lt ENNReal.ofReal_lt_top).ne
  have hball : ∀ (q : Euc d) (R : ℝ), 0 < R → ball q R ⊆ D →
      μ.restrict (ball q R) = ν.restrict (ball q R) := by
    intro q R hR hBD
    have hμB := HasDecayBound.of_decayCondition hμ' hd1 hBD isBounded_ball
    have hνB := HasDecayBound.of_decayCondition hν' hd1 hBD isBounded_ball
    have hA₁ : 0 ≤ 2 ^ ((d : ℝ) - max δ₁ (1 / 2)) * max C₁ (μ (ball q R)).toReal :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hμ.2.2.1.le.trans (le_max_left _ _))
    have hA₂ : 0 ≤ 2 ^ ((d : ℝ) - max δ₂ (1 / 2)) * max C₂ (ν (ball q R)).toReal :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hν.2.2.1.le.trans (le_max_left _ _))
    exact restrict_ball_eq_of_integral_eq (hfin μ q R _ _ hR hμB) (hfin ν q R _ _ hR hνB)
      fun φ hφ hφc hφB => integral_eq_of_isRevuzPCAF_ball hd hμA hνA hR hBD (hδ0 δ₁) hμ'.2.1 hA₁ hμB
        (hδ0 δ₂) hν'.2.1 hA₂ hνB hφ hφc hφB
  choose! ε hε hεD using Metric.isOpen_iff.1 hD
  obtain ⟨T, hTD, hTc, hTU⟩ :=
    TopologicalSpace.isOpen_biUnion_countable D (fun x => ball x (ε x)) fun _ _ => isOpen_ball
  have hcover : ⋃ x ∈ T, ball x (ε x) = D := by
    rw [hTU]
    refine Subset.antisymm (iUnion₂_subset fun x hx => hεD x hx) fun x hx => ?_
    exact mem_iUnion₂.2 ⟨x, hx, mem_ball_self (hε x hx)⟩
  rw [← hcover]
  exact (Measure.restrict_biUnion_congr hTc).2 fun x hx => hball x (ε x) (hε x (hTD hx)) (hεD x (hTD hx))

/-- **The Revuz correspondence is one-to-one: a PCAF determines its Revuz measure.** If one functional `A` is a PCAF of
Brownian motion killed on leaving the open set `D` with Revuz measure `µ` and with Revuz measure `ν`, both carried by `D`
(`µ Dᶜ = 0 = ν Dᶜ`) with the decay condition (1.15) on `D`, then `µ = ν`. -/
theorem IsRevuzPCAF.measure_eq_of_isRevuzPCAF (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D)
    {μ ν : Measure (Euc d)} (hμD : μ Dᶜ = 0) (hνD : ν Dᶜ = 0) {δ₁ C₁ δ₂ C₂ : ℝ}
    (hμ : DecayCondition D μ δ₁ C₁) (hν : DecayCondition D ν δ₂ C₂) {A : BrownianPath d → ℝ≥0 → ℝ≥0}
    (hμA : IsRevuzPCAF D μ A) (hνA : IsRevuzPCAF D ν A) : μ = ν :=
  calc μ = μ.restrict D := (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμD)).symm
    _ = ν.restrict D := hμA.restrict_eq_of_isRevuzPCAF hd hD hμ hν hνA
    _ = ν := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hνD)

end ParameterizedWalk
