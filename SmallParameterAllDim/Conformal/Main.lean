import SmallParameterAllDim.Conformal.Coupling
import SmallParameterAllDim.Conformal.Planar
import SmallParameterAllDim.Bridge.DistExpTwo
import SmallGammaGeodesics.CC.ReversalLength
import HigherDimLQGMetric.Metric.WeylMetric
import HigherDimLQGContinuity.Param.Interval

/-!
# The conformal identity (1.3) of G: one-sided ⇒ two-sided, and the dispatcher (packet C15)

Source: website note [C] = `source/inputs/refC-website-higher-dimensional-conformal-covariance.pdf`, §5 (proof of
Theorem 1.3, p. 15: "the reverse inequality follows by applying Proposition 4.6 to the inverse map", with (5.3)
`(h^ϕ)^{ϕ⁻¹} = h` and Weyl scaling (5.1)); blueprint `blueprint/C.md`, entry "Section 5, proof of Theorem 1.3";
packet C15 of `planning/reports/SV-C.md` §3. G uses the result as its (1.3) (G p. 3) in §9 (pp. 26–31).
Planar model: `SmallGammaGeodesics.CC.reversal_holds` (`SmallGammaGeodesics/CC/Reversal.lean:99`), the deterministic
core `SmallGammaGeodesics.CC.internal_le_of_reverse` (`CC/ReversalLength.lean`), and `CC/Master.lean`.

## Statements
* `MobCovOneSided d ξ Q D` — the **one-sided** coupled Möbius comparison `D^ϕ ≤ D_h(·,·;V)` ([C] Prop 4.6), in exactly
  the shape of the planar `SmallGammaGeodesics.CC.ConfCovLE` (`SGG/Core/Interfaces.lean:76`) with the vocabulary of
  `Conformal/Defs.lean`. **It is the named hypothesis of this file.** Its body is character-for-character the body of
  C14's `SmallParameterAllDim.Mob.MobCovLE` (`Conformal/Improve.lean`, the conclusion of `mobCovLE_of_biLip_improve`,
  in progress when this file was written, hence not imported), so C14's `mobCovLE_holds_of_three hd hξ hgap hD`
  (or `mobCovLE_holds`) is accepted as `hLE` by definitional unfolding (checked against a verbatim copy of C14's
  definition: `planning/drafts/PR-C15/Discharge.lean`). When C14 lands, `MobCovOneSided` may be replaced by
  `MobCovLE` (import `SmallParameterAllDim.Conformal.Improve`) without changing any proof.
* `ae_internal_le_mobMetric` — the reverse inequality `D_h(·,·;V) ≤ D^ϕ` from the one-sided comparison for the inverse
  map `ψ` and the reversed coupling `(h̄, h, F f)` (PR-C5's `exists_reverse_coupling_measurable`, `IsMobNbhd.inverse`).
* `mobCovRd_of_oneSided` — **every `d`, every `Q`**: a strong assignment with the one-sided comparison satisfies
  `MobCovRd d ξ Q D`.
* **`mobCov_holds`** (packet C15's target): `3 ≤ d`, `0 < ξ`, `√(2d) < distExp d ξ`, a strong assignment `D` at
  `(ξ, distExp d ξ)` and `MobCovOneSided d ξ (distExp d ξ) D` give `MobCovRd d ξ (distExp d ξ) D`.
* **`mobCov_all`** (dispatcher): every `d ≥ 2`; for `d = 2` it is PR-C17's `mobCovRd_two` (every subcritical `ξ` is a
  `ξ_γ`, `exists_xiGamma_eq`), with no one-sided hypothesis; for `d ≥ 3` it is `mobCov_holds`.

## Route (the note's §5 reversal; SGG's CC11)
Let `(h, h̄, f)` be a coupling for `(ϕ, σ, W, V)` and `ψ` a left inverse of `ϕ` on `W` (`IsMobNbhd.exists_leftInverse`).
1. `D^ϕ ≤ D_h(·,·;V)` is the one-sided comparison for `ϕ`.
2. `(h̄, h, F f)` is a coupling for `(ψ, (σ∘ψ)⁻¹, ϕ W, ϕ V)` with `F f = −f∘ϕ` on `V`, `F` measurable; the one-sided
   comparison for `ψ` gives a.s. `D_{h + F f}(ψ u, ψ v; V) ≤ D_{h̄}(u, v; ϕ V)` (`ψ(ϕ V) = V`).
3. Weyl scaling (Axiom III of `IsStrongExpMetric`): `D_h = e^{ξ(−F f)}·D_{h+F f}`, `D_{h̄+f} = e^{ξ f}·D_{h̄}`, and
   `−F f = f∘ϕ` on `V`.
4. Deterministic (`internal_le_of_reverse_rd`): Weyl scaling by matching weights preserves a length domination, so
   `D_h(z, w; V) ≤ D_{h̄+f}(ϕ z, ϕ w; ϕ V) = D^ϕ(z, w)`.
The deterministic part is a port of SGG's `CC/ReversalLength.lean` from `ℂ` to `Rd d`, using HigherDimLQGMetric's
`curveLength_weyl_le`, `le_curveLength_weyl` (`HigherDimLQGMetric/Metric/WeylMetric.lean:456,494`) and reusing SGG's
generic `curveLength_le_of_edist_le` and `exists_partition_lt` verbatim.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open LQGMetric.MetricGeometry

variable {d : ℕ}

/-! ## 1. The named hypothesis: C14's conclusion -/

/-- **The one-sided coupled Möbius comparison** ([C] Proposition 4.6, p. 13, coupled whole-space Möbius form): for every
map of the class and every coupling, a.s. `D^ϕ(z, w) = D_{h̄+f}(ϕ z, ϕ w; ϕ(V)) ≤ D_h(z, w; V)` for `z, w ∈ V`.
Exactly SGG's `CC.ConfCovLE` (`SmallGammaGeodesics/Core/Interfaces.lean:76`) in the vocabulary of `Conformal/Defs.lean`,
and, verbatim, the body of C14's `MobCovLE` (`Conformal/Improve.lean`), the conclusion of its iteration
`mobCovLE_of_biLip_improve` (`MobBiLipLE` + `MobImprove`); it is the only open input of `mobCov_holds`. -/
def MobCovOneSided (d : ℕ) (_ξ Q : ℝ) (D : DistRd d → ContMetric d) : Prop :=
  ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h hbar : Ω → DistRd d) (f : Ω → C(Rd d, ℝ)),
    IsWholeSpaceLGF h P → IsWholeSpaceLGF hbar P → Measurable f →
    (∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) →
    ∀ᵐ ω ∂P, ∀ z ∈ V, ∀ w ∈ V,
      mobMetric D ϕ V (hbar ω) (f ω) z w ≤ (D (h ω)).internal V z w

/-- the two-sided identity implies the one-sided comparison (consistency of the hypothesis) -/
theorem MobCovOneSided.of_mobCovRd {ξ Q : ℝ} {D : DistRd d → ContMetric d} (H : MobCovRd d ξ Q D) :
    MobCovOneSided d ξ Q D := by
  intro ϕ σ W V hϕ Ω _ P _ h hbar f hh hhb hf hc
  filter_upwards [H ϕ σ W V hϕ P h hbar f hh hhb hf hc] with ω hω z hz w hw
  exact (hω z hz w hw).ge

/-! ## 2. Weyl scaling preserves a length domination (deterministic; port of SGG `CC/ReversalLength.lean`) -/

/-- **Weyl scaling preserves a length domination along a pair of paths** (port of
`SmallGammaGeodesics.CC.curveLength_weyl_transport_le`). Let `A = e^{ξ g}·A₁` and `B = e^{ξ f}·B₀`. If `P, Q` are
continuous on `[s, t]`, `A₁(Q a, Q b) ≤ len(P; B₀; [a, b])` for all `a ≤ b` in `[s, t]`, and `g ∘ Q = f ∘ P` on
`[s, t]`, then `len(Q; A; [s, t]) ≤ len(P; B; [s, t])`. -/
theorem curveLength_weyl_transport_le_rd {ξ : ℝ} {f g : C(Rd d, ℝ)} {A₁ B₀ : ContMetric d}
    (A B : ContMetric d)
    (hA : ∀ x y : Rd d, ENNReal.ofReal (A.1 (x, y)) = weylScale ξ g A₁ x y)
    (hB : ∀ x y : Rd d, ENNReal.ofReal (B.1 (x, y)) = weylScale ξ f B₀ x y)
    {P Q : ℝ → Rd d} {s t : ℝ} (hst : s ≤ t)
    (hP : ContinuousOn P (Icc s t)) (hQ : ContinuousOn Q (Icc s t))
    (hcomp : ∀ a ∈ Icc s t, ∀ b ∈ Icc s t, a ≤ b →
      edist (A₁.pt (Q a)) (A₁.pt (Q b)) ≤ curveLength (B₀.pt ∘ P) a b)
    (hgf : ∀ τ ∈ Icc s t, g (Q τ) = f (P τ)) :
    curveLength (A.pt ∘ Q) s t ≤ curveLength (B.pt ∘ P) s t := by
  -- the base lengths compare on every subinterval
  have hlen : ∀ a b : ℝ, s ≤ a → b ≤ t →
      curveLength (A₁.pt ∘ Q) a b ≤ curveLength (B₀.pt ∘ P) a b := by
    intro a b ha hb
    refine SmallGammaGeodesics.CC.curveLength_le_of_edist_le fun x hx y hy hxy => ?_
    exact hcomp x ⟨ha.trans hx.1, hx.2.trans hb⟩ y ⟨ha.trans hy.1, hy.2.trans hb⟩ hxy
  -- the bound with the factor `e^{2ε}`
  have key : ∀ ε : ℝ, 0 < ε → curveLength (A.pt ∘ Q) s t ≤
      ENNReal.ofReal (Real.exp (2 * ε)) * curveLength (B.pt ∘ P) s t := by
    intro ε hε
    have hfc : Continuous fun x : Rd d => ξ * f x := continuous_const.mul f.continuous
    have huc : UniformContinuousOn ((fun x : Rd d => ξ * f x) ∘ P) (Icc s t) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (hfc.comp_continuousOn hP)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
    obtain ⟨n, u, hu, hu0, hun, humem, hstep⟩ := SmallGammaGeodesics.CC.exists_partition_lt hst hδ
    rw [← hu0, ← hun, ← sum_curveLength_eq (A.pt ∘ Q) hu n,
      ← sum_curveLength_eq (B.pt ∘ P) hu n, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : u i ≤ u (i + 1) := hu (Nat.le_succ i)
    have hsub : Icc (u i) (u (i + 1)) ⊆ Icc s t := Icc_subset_Icc (humem i).1 (humem (i + 1)).2
    set c : ℝ := ξ * f (P (u i)) with hc
    -- on the piece, `ξ f ∘ P` stays within `ε` of `c`
    have hclose : ∀ τ ∈ Icc (u i) (u (i + 1)), c - ε < ξ * f (P τ) ∧ ξ * f (P τ) < c + ε := by
      intro τ hτ
      have hd : dist (u i) τ < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hτ.1)]
        have := hstep i
        linarith [hτ.2]
      have h := hδ' (u i) (humem i) τ (hsub hτ) hd
      rw [Real.dist_eq] at h
      have h' := abs_lt.1 h
      simp only [Function.comp_apply] at h'
      constructor <;> linarith [h'.1, h'.2]
    -- upper bound on the `A`-length
    have h1 : curveLength (A.pt ∘ Q) (u i) (u (i + 1)) ≤
        ENNReal.ofReal (Real.exp (c + ε)) * curveLength (A₁.pt ∘ Q) (u i) (u (i + 1)) := by
      refine HigherDimLQGMetric.curveLength_weyl_le A hA hi
        ((ContMetric.continuous_pt A₁).comp_continuousOn (hQ.mono hsub))
        (V := Q '' Icc (u i) (u (i + 1))) (fun τ hτ => mem_image_of_mem Q hτ) ?_
      rintro _ ⟨τ, hτ, rfl⟩
      rw [hgf τ (hsub hτ)]
      exact (hclose τ hτ).2.le
    -- lower bound on the `B`-length
    have h2 : ENNReal.ofReal (Real.exp (c - ε)) * curveLength (B₀.pt ∘ P) (u i) (u (i + 1)) ≤
        curveLength (B.pt ∘ P) (u i) (u (i + 1)) := by
      refine HigherDimLQGMetric.le_curveLength_weyl B hB
        ((ContMetric.continuous_pt B₀).comp_continuousOn (hP.mono hsub))
        (V := {x : Rd d | c - ε < ξ * f x}) (isOpen_lt continuous_const hfc)
        (fun τ hτ => (hclose τ hτ).1) ?_
      exact fun x hx => le_of_lt hx
    have hexp : ENNReal.ofReal (Real.exp (c + ε)) =
        ENNReal.ofReal (Real.exp (2 * ε)) * ENNReal.ofReal (Real.exp (c - ε)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    calc curveLength (A.pt ∘ Q) (u i) (u (i + 1))
        ≤ ENNReal.ofReal (Real.exp (c + ε)) * curveLength (A₁.pt ∘ Q) (u i) (u (i + 1)) := h1
      _ ≤ ENNReal.ofReal (Real.exp (c + ε)) * curveLength (B₀.pt ∘ P) (u i) (u (i + 1)) := by
          gcongr
          exact hlen _ _ (humem i).1 (humem (i + 1)).2
      _ = ENNReal.ofReal (Real.exp (2 * ε)) *
            (ENNReal.ofReal (Real.exp (c - ε)) * curveLength (B₀.pt ∘ P) (u i) (u (i + 1))) := by
          rw [hexp, mul_assoc]
      _ ≤ ENNReal.ofReal (Real.exp (2 * ε)) * curveLength (B.pt ∘ P) (u i) (u (i + 1)) := by
          gcongr
  -- let `ε → 0`
  by_cases hfin : curveLength (B.pt ∘ P) s t = ⊤
  · rw [hfin]
    exact le_top
  have hcont : Continuous fun ε : ℝ => ENNReal.ofReal (Real.exp (2 * ε)) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have h0 : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (2 * ε))) (𝓝[>] 0) (𝓝 1) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [mul_zero, Real.exp_zero, ENNReal.ofReal_one] using this
  have htend : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (2 * ε)) *
      curveLength (B.pt ∘ P) s t) (𝓝[>] 0) (𝓝 (curveLength (B.pt ∘ P) s t)) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul_const h0 (Or.inr hfin)
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

/-- **The pathwise reversal step** (port of `SmallGammaGeodesics.CC.internal_le_of_reverse`, stated for any map with a
continuous inverse on the image). Let `A = e^{ξ g}·A₁`, `B = e^{ξ f}·B₀`, let `ψ` be continuous on `ϕ(V)` with
`ψ (ϕ z) = z` on `V`, and let `g = f ∘ ϕ` on `V`. If `A₁(ψ u, ψ v; V) ≤ B₀(u, v; ϕ(V))` for all `u, v ∈ ϕ(V)`, then
`A(z, w; V) ≤ B(ϕ z, ϕ w; ϕ(V))` for all `z, w ∈ V`. -/
theorem internal_le_of_reverse_rd {ξ : ℝ} {f g : C(Rd d, ℝ)} {A A₁ B B₀ : ContMetric d}
    (hA : ∀ x y : Rd d, ENNReal.ofReal (A.1 (x, y)) = weylScale ξ g A₁ x y)
    (hB : ∀ x y : Rd d, ENNReal.ofReal (B.1 (x, y)) = weylScale ξ f B₀ x y)
    {ϕ ψ : Rd d → Rd d} {V : Set (Rd d)} (hψc : ContinuousOn ψ (ϕ '' V)) (hψ : ∀ z ∈ V, ψ (ϕ z) = z)
    (hgf : ∀ x ∈ V, g x = f (ϕ x))
    (hle : ∀ u ∈ ϕ '' V, ∀ v ∈ ϕ '' V, A₁.internal V (ψ u) (ψ v) ≤ B₀.internal (ϕ '' V) u v)
    {z w : Rd d} (hz : z ∈ V) (hw : w ∈ V) :
    A.internal V z w ≤ B.internal (ϕ '' V) (ϕ z) (ϕ w) := by
  show A.internal V z w ≤ internalEDist (B.pt '' (ϕ '' V)) (B.pt (ϕ z)) (B.pt (ϕ w))
  unfold internalEDist
  refine le_iInf fun γ' => ?_
  obtain ⟨γ, hγU⟩ := γ'
  -- the path in `U = ϕ '' V`, as a map `ℝ → ℝ^d`
  set P : ℝ → Rd d := fun τ => B.unpt (γ.extend τ) with hPdef
  have hPc : Continuous P := B.continuous_unpt.comp γ.continuous_extend
  have hPU : ∀ τ, P τ ∈ ϕ '' V := fun τ =>
    B.mem_image_pt.1 (hγU (projIcc 0 1 zero_le_one τ))
  -- its pull-back to `V`
  set Q : ℝ → Rd d := fun τ => ψ (P τ) with hQdef
  have hQc : Continuous Q := hψc.comp_continuous hPc hPU
  have hQV : ∀ τ, Q τ ∈ V := by
    intro τ
    obtain ⟨v, hv, hve⟩ := hPU τ
    show ψ (P τ) ∈ V
    rw [← hve, hψ v hv]
    exact hv
  have hϕψ : ∀ τ, ϕ (Q τ) = P τ := by
    intro τ
    obtain ⟨v, hv, hve⟩ := hPU τ
    show ϕ (ψ (P τ)) = P τ
    rw [← hve, hψ v hv]
  have hP0 : P 0 = ϕ z := by
    show B.unpt (γ.extend 0) = ϕ z
    rw [Path.extend_zero]
    rfl
  have hP1 : P 1 = ϕ w := by
    show B.unpt (γ.extend 1) = ϕ w
    rw [Path.extend_one]
    rfl
  have hQ0 : Q 0 = z := by
    show ψ (P 0) = z
    rw [hP0, hψ z hz]
  have hQ1 : Q 1 = w := by
    show ψ (P 1) = w
    rw [hP1, hψ w hw]
  -- the one-sided inequality along the path
  have hcomp : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      edist (A₁.pt (Q a)) (A₁.pt (Q b)) ≤ curveLength (B₀.pt ∘ P) a b := by
    intro a _ b _ hab
    calc edist (A₁.pt (Q a)) (A₁.pt (Q b)) ≤ A₁.internal V (Q a) (Q b) :=
          edist_le_internalEDist _ _ _
      _ ≤ B₀.internal (ϕ '' V) (P a) (P b) := hle _ (hPU a) _ (hPU b)
      _ ≤ curveLength (B₀.pt ∘ P) a b :=
          internalEDist_le_curveLength hab
            ((ContMetric.continuous_pt B₀).comp_continuousOn hPc.continuousOn)
            fun τ _ => mem_image_of_mem B₀.pt (hPU τ)
  have hgf' : ∀ τ ∈ Icc (0 : ℝ) 1, g (Q τ) = f (P τ) := by
    intro τ _
    rw [hgf _ (hQV τ), hϕψ τ]
  have hlen := curveLength_weyl_transport_le_rd A B hA hB zero_le_one hPc.continuousOn
    hQc.continuousOn hcomp hgf'
  calc A.internal V z w = internalEDist (A.pt '' V) (A.pt (Q 0)) (A.pt (Q 1)) := by
        rw [hQ0, hQ1]
        rfl
    _ ≤ curveLength (A.pt ∘ Q) 0 1 :=
        internalEDist_le_curveLength zero_le_one
          ((ContMetric.continuous_pt A).comp_continuousOn hQc.continuousOn)
          fun τ _ => mem_image_of_mem A.pt (hQV τ)
    _ ≤ curveLength (B.pt ∘ P) 0 1 := hlen
    _ = pathLength γ := rfl

/-! ## 3. The reverse inequality ([C] §5) and the two-sided identity -/

/-- **The reversed one-sided inequality** ([C] §5, p. 15; SGG `CC.ae_internal_le_confMetric`): if `D` is a strong
assignment satisfying the one-sided comparison, then for every map of the class and every coupling, a.s.
`D_h(z, w; V) ≤ D^ϕ(z, w)` for all `z, w ∈ V`. -/
theorem ae_internal_le_mobMetric {ξ Q : ℝ} {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D)
    (hLE : MobCovOneSided d ξ Q D) {ϕ : Rd d → Rd d} {σ : Rd d → ℝ} {W V : Set (Rd d)}
    (hϕ : IsMobNbhd ϕ σ W V) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {h hbar : Ω → DistRd d} {f : Ω → C(Rd d, ℝ)} (hh : IsWholeSpaceLGF h P) (hhb : IsWholeSpaceLGF hbar P)
    (hf : Measurable f) (hc : ∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) :
    ∀ᵐ ω ∂P, ∀ z ∈ V, ∀ w ∈ V, (D (h ω)).internal V z w ≤ mobMetric D ϕ V (hbar ω) (f ω) z w := by
  -- the inverse map and the reversed coupling ([C] (5.3); PR-C1, PR-C5)
  obtain ⟨ψ, hψ⟩ := hϕ.exists_leftInverse
  obtain ⟨F, hFm, hF, hFc⟩ := exists_reverse_coupling_measurable (Q := Q) hϕ
  have hψnb : IsMobNbhd ψ (fun y => (σ (ψ y))⁻¹) (ϕ '' W) (ϕ '' V) := hϕ.inverse hψ
  have hψV : ψ '' (ϕ '' V) = V := hϕ.image_leftInverse hψ
  have hFf : Measurable fun ω => F (f ω) := hFm.comp hf
  have hc' : ∀ᵐ ω ∂P, IsMobCoupling Q ψ (fun y => (σ (ψ y))⁻¹) (ϕ '' W) (ϕ '' V) (hbar ω) (h ω) (F (f ω)) :=
    hc.mono fun ω hω => hFc ψ hψ (h ω) (hbar ω) (f ω) hω
  -- the one-sided comparison for `ψ` and the reversed coupling
  have hrev := hLE ψ _ (ϕ '' W) (ϕ '' V) hψnb P hbar h (fun ω => F (f ω)) hhb hh hFf hc'
  -- Weyl scaling for `h + F f` and for `h̄`
  have hW1 := hD.weyl P (fun ω => addFun (h ω) (F (f ω))) (hh.isLGFPlusCont.addFun hFf)
  have hW2 := hD.weyl P hbar hhb.isLGFPlusCont
  have hψc : ContinuousOn ψ (ϕ '' V) := (hϕ.continuousOn_leftInverse hψ).mono hϕ.image_subset
  filter_upwards [hrev, hW1, hW2] with ω hrevω hW1ω hW2ω z hz w hw
  -- `D_h = e^{ξ (−F f)}·D_{h + F f}` and `D_{h̄ + f} = e^{ξ f}·D_{h̄}`
  have hA : ∀ x y : Rd d, ENNReal.ofReal ((D (h ω)).1 (x, y)) =
      weylScale ξ (-F (f ω)) (D (addFun (h ω) (F (f ω)))) x y := by
    intro x y
    rw [hW1ω (-F (f ω)) x y, addFun_neg]
  have hB : ∀ x y : Rd d, ENNReal.ofReal ((D (addFun (hbar ω) (f ω))).1 (x, y)) =
      weylScale ξ (f ω) (D (hbar ω)) x y := fun x y => (hW2ω (f ω) x y).symm
  -- `−F f = f ∘ ϕ` on `V`
  have hgf : ∀ x ∈ V, (-F (f ω)) x = f ω (ϕ x) := by
    intro x hx
    rw [ContinuousMap.neg_apply, hF (f ω) x hx, neg_neg]
  -- the reversed inequality, written on `V = ψ '' (ϕ '' V)`
  have hle : ∀ u ∈ ϕ '' V, ∀ v ∈ ϕ '' V, (D (addFun (h ω) (F (f ω)))).internal V (ψ u) (ψ v) ≤
      (D (hbar ω)).internal (ϕ '' V) u v := by
    intro u hu v hv
    have := hrevω u hu v hv
    rwa [mobMetric, hψV] at this
  rw [mobMetric]
  exact internal_le_of_reverse_rd hA hB hψc (fun x hx => hψ x (hϕ.subset hx)) hgf hle hz hw

/-- **One-sided ⇒ two-sided** ([C] §5, last paragraph of the proof of Theorem 1.3; SGG `CC.reversal_holds`), for every
`d` and every `Q`: a strong assignment satisfying the one-sided coupled Möbius comparison satisfies `MobCovRd`. -/
theorem mobCovRd_of_oneSided {ξ Q : ℝ} {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D)
    (hLE : MobCovOneSided d ξ Q D) : MobCovRd d ξ Q D := by
  intro ϕ σ W V hϕ Ω _ P _ h hbar f hh hhb hf hc
  filter_upwards [hLE ϕ σ W V hϕ P h hbar f hh hhb hf hc,
    ae_internal_le_mobMetric hD hLE hϕ P hh hhb hf hc] with ω h1 h2 z hz w hw
  exact le_antisymm (h2 z hz w hw) (h1 z hz w hw)

/-! ## 4. The targets -/

set_option linter.unusedVariables false in
/-- **Packet C15: the conformal identity (1.3) of G in `d ≥ 3`** (the whole-space Möbius case of [C] Theorem 1.3,
(1.15), p. 4, in coupled form). For `d ≥ 3`, `0 < ξ`, `√(2d) < distExp d ξ` and a strong assignment `D` at
`(ξ, distExp d ξ)`: **given the one-sided comparison `hLE`** (C14's conclusion, `MobCovOneSided`), `D` satisfies
`MobCovRd d ξ (distExp d ξ) D`. The hypotheses `hd`, `hξ`, `hgap` are those under which C14 is to be discharged
(`mobBiLipLE_holds_of_three` has the same list); the reversal itself needs none of them. -/
theorem mobCov_holds (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hgap : Real.sqrt (2 * d) < distExp d ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D)
    (hLE : MobCovOneSided d ξ (distExp d ξ) D) : MobCovRd d ξ (distExp d ξ) D :=
  mobCovRd_of_oneSided hD hLE

/-- **Dispatcher: the conformal identity (1.3) of G for every `d ≥ 2`.** In `d = 2` it is PR-C17's `mobCovRd_two`
(every `ξ` with `0 < ξ`, `2 < distExp 2 ξ` is `ξ_γ` for some `γ ∈ (0, 2)`: `exists_xiGamma_eq`,
`HigherDimLQGContinuity.subcritSet_eq_Ioo`) and needs no further hypothesis; in `d ≥ 3` it is `mobCov_holds`, given
C14's conclusion `hLE`. -/
theorem mobCov_all (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hgap : Real.sqrt (2 * d) < distExp d ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D)
    (hLE : 3 ≤ d → MobCovOneSided d ξ (distExp d ξ) D) : MobCovRd d ξ (distExp d ξ) D := by
  rcases Nat.lt_or_ge d 3 with h3 | h3
  · obtain rfl : d = 2 := by omega
    have hmem : ξ ∈ Ioo 0 (HigherDimLQGContinuity.xiCrit 2) := by
      rw [← HigherDimLQGContinuity.subcritSet_eq_Ioo le_rfl]
      exact ⟨hξ, hgap⟩
    obtain ⟨γ, hγ0, hγ2, rfl⟩ := exists_xiGamma_eq hmem
    exact mobCovRd_two hγ0 hγ2 hD
  · exact mobCov_holds h3 hξ hgap hD (hLE h3)

end SmallParameterAllDim.Mob

end
