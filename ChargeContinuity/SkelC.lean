import ChargeContinuity.SkelCDef

/-!
# Section 3, `StC1` to `C6`: exact statements

The statement of each step is a proposition `StC… d`; the proofs are in the files with the names of the steps. The assembly (`SkelCJoin.lean`, `SkelCJoin2.lean`) takes the propositions as hypotheses.
`StC1` and `C6` are cut into parts: `StC1n` (the noise as a random state), `StC1`; `StC6a` (the gradient, almost surely, deterministic argument), `StC6b` (the measurable choice of `ν`).

**Constants.** `ps` (smallness of `p₀`, `p₁`) depends on `d, K` only. All other constants depend on `K` and on the data `Y : Dat d` only; never on `t ∈ I`, `m`, `λ`, `R`, the targets, or the noise, unless displayed.
Everywhere `R` is a real number `≥ 1` with (up) for `T = {t}`; it plays the role of `R_t`, and `S = log R`. Targets are chosen BEFORE the noise: the same target serves every noise.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence NonposCharge
open NonposCharge.Proofs.Mean (Fld lev kf sh bk xi Vb)
open HigherDimLFPP.DGZ (cbox)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel
open Sec3

/-- the noise without the coordinates `ξ_i = W(e_i)`, as a state -/
def Sec3.perpSt {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {N : ℕ} (e : Fin N → WhiteNoiseIndex d) (L : ℕ) (ω : Ω) : St d :=
  addSt K (-Vb e (xi S.W e ω)) L (stX S ω)

variable (d : ℕ) [NeZero d]

/-- **`StC1`, the noise as a random state** `(X, (H_j)_j)` (no metric). (i) Its law is the same for every noise. (ii) It is stationary. (iii) Its events are events of the noise. (iv) Split: for orthonormal `e₁,…,e_N ∈ 𝓗_L`, `(x, ω) ↦ (x, state^⊥(ω) + Σ x_i e_i)` has
under `γ_N ⊗ P` the law of `(ξ, state)`, `ξ_i = W(e_i)`. -/
def StC1n : Prop := ∀ (K : NoiseKernel d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
  (∀ {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} (S' : Setup K P'), P'.map (stX S') = P.map (stX S)) ∧
  (∀ v : Space d, Measurable (shSt v) ∧ P.map (fun ω => shSt v (stX S ω)) = P.map (stX S)) ∧
  (∀ A : Set (St d), MeasurableSet A → Sep.Loc P (noiseBlockSigma P S.W univ) (stX S ⁻¹' A)) ∧
  ∀ (L N : ℕ) (e : Fin N → WhiteNoiseIndex d), Orthonormal ℝ e → (∀ i, BandL L (e i)) → Measurable (perpSt S e L) ∧
    ((stdGaussian (GSpace N)).prod P).map (fun p => (p.1, addSt K (Vb e p.1) L (perpSt S e L p.2))) = P.map fun ω => (xi S.W e ω, stX S ω)

/-- **`StC1`, the functional.** `g` is almost everywhere measurable for the law of the state, so is `(v,x) ↦ g(x(· + v))`, and `E ḡ = E g`. No hypothesis on `m`, `λ ≥ 1`, `α`, the targets. (`log 2 ≤ g ≤ λm/2` is proved: `Par.log_two_le_g`, `Par.g_le_cap`; the lower bound needs `log 2 ≤ λm/2`, so `m ≥ 2`.) -/
def StC1 : Prop := 2 ≤ d → ∀ (K : NoiseKernel d) (χ pw : ℝ) (Q : Par d), 0 < Q.t → IsMetricAssignment K Q.t χ Q.D → IsBdyWeight (V3 d) Q.w pw (Pl3 d) → 1 ≤ Q.lam →
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
    AEMeasurable Q.g (P.map (stX S)) ∧ AEMeasurable (fun p : Space d × St d => Q.g (shSt p.1 p.2)) ((tru d Q.m).prod (P.map (stX S))) ∧ ∫ ω, Q.gbar (stX S ω) ∂P = ∫ ω, Q.g (stX S ω) ∂P

/-- **`StC2`, Lemma 3.2, the low event.** For `ε > 0` and `m ≥ m₀(ε)`, for all `t ∈ I`, `λ ≥ 1` there is a target with `P(ḡ ≤ λεm + C) ≥ e^{-C₂ m}`. `C`, `C₂` are fixed before `ε`. -/
def StC2 : Prop := 2 ≤ d → ∀ K : NoiseKernel d, ∃ ps : ℝ, 0 < ps ∧ ∀ Y : Dat d, Y.Ok K → Y.p₀ ≤ ps → Y.p₁ ≤ ps → ∃ C C₂ : ℝ, 0 < C ∧ 0 < C₂ ∧
  ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ t ∈ Icc Y.a Y.b, ∀ lam : ℝ, 1 ≤ lam → ∃ T : Tgt d, T.Ok ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ENNReal.ofReal (Real.exp (-(C₂ * m))) ≤ P {ω | (Y.par t lam m T).gbar (stX S ω) ≤ lam * ε * m + C}

omit [NeZero d] in
/-- **`StC3`, cutting a graph in a ball** (deterministic). If any two arms of the band `ρ₁ ≤ |·-x| ≤ ρ₂` are joined, at points on them, inside `B'` (disjoint from `B(x,ρ₁/2)`) at `w`-cost `≤ q(ℓ+ℓ')`, then a graph `G` which meets `B(x,ρ₁)` and leaves `B(x,ρ₂)` can be replaced by `G'` which contains
`G ∖ B(x,ρ₂)`, does not meet `B(x,ρ₁/2)`, and has `𝓜(G') ≤ 𝓜(G) - 𝓜(G ∩ B(x,ρ₁/2)) + 2q·𝓜(G ∩ band) + ε`. The `ε > 0` is there because distances in `B'` need not be attained. -/
def StC3 : Prop := ∀ (D : ExtMetric (Space d)), Tkt.Reg D → ∀ (w : Space d → ℝ) (V B' : Set (Space d)) (x : Space d) (ρ₁ ρ₂ q : ℝ), ContinuousOn w V → (∀ y ∈ V, 0 < w y) → 0 < ρ₁ → ρ₁ < ρ₂ → 0 ≤ q →
  B' ⊆ V → Disjoint B' (Metric.ball x (ρ₁ / 2)) →
  (∀ (P : ℝ → Space d) (u v : ℝ) (P' : ℝ → Space d) (u' v' : ℝ), IsArm .round D x 1 ρ₁ ρ₂ P u v → IsArm .round D x 1 ρ₁ ρ₂ P' u' v' → MapsTo P (Icc u v) V → MapsTo P' (Icc u' v') V →
    ∃ s ∈ Icc u v, ∃ s' ∈ Icc u' v', wdist D w B' (P s) (P' s') ≤ ENNReal.ofReal q * (wlen D w P u v + wlen D w P' u' v')) →
  ∀ G : Gr d, IsGr D V G → (G.im ∩ Metric.ball x ρ₁).Nonempty → ¬ G.im ⊆ Metric.ball x ρ₂ → ∀ ε : ℝ, 0 < ε → ∃ G' : Gr d, IsGr D V G' ∧ G.im \ Metric.ball x ρ₂ ⊆ G'.im ∧ Disjoint G'.im (Metric.ball x (ρ₁ / 2)) ∧
    G'.mass D w univ + G.mass D w (Metric.ball x (ρ₁ / 2)) ≤ G.mass D w univ + ENNReal.ofReal (2 * q) * G.mass D w (cband .round x 1 ρ₁ ρ₂) + ENNReal.ofReal ε

/-- **`StC4`, Lemma 3.3, the mass in small balls.** `C'` is any fixed radius factor, chosen before `c`, `C`. For `m ≥ 2`, `λ ≥ 1`, `λm ≤ log R` and `k ≥ C(log R + 1)`, off probability `Ce^{-ck}`: if `g < λm/2`, then for every `ζ ∈ [0,1]`, every competitor with objective `≤ (1+ζ)F` and every `x`,
`ν_G(B̄(x,C'2^{-k})) ≤ C R/k + Cλm 2^{m-ck} + ζ`. One event for all `ζ`, `G`, `x`. -/
def StC4 : Prop := 2 ≤ d → ∀ K : NoiseKernel d, ∃ ps : ℝ, 0 < ps ∧ ∀ Y : Dat d, Y.Ok K → Y.p₀ ≤ ps → Y.p₁ ≤ ps → ∀ C' : ℝ, 0 < C' → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ t ∈ Icc Y.a Y.b, ∀ R : ℝ, 1 ≤ R → Up K Y.χ Y.D Y.β {t} R Y.p₁ → ∀ (m : ℕ) (lam : ℝ), 2 ≤ m → 1 ≤ lam → lam * m ≤ Real.log R → ∀ T : Tgt d, T.Ok →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ), C * (Real.log R + 1) ≤ k → Off P (C * Real.exp (-(c * k))) fun ω =>
      (Y.par t lam m T).g (stX S ω) < (Y.par t lam m T).cap → ∀ ζ ∈ Icc (0 : ℝ) 1, ∀ G : Gr d, IsGr ((Y.par t lam m T).E (stX S ω)) (V3 d) G →
        (Y.par t lam m T).obj (stX S ω) G ≤ ENNReal.ofReal (1 + ζ) * (Y.par t lam m T).F (stX S ω) → ∀ x : Space d,
          G.mass ((Y.par t lam m T).E (stX S ω)) Y.w (Metric.closedBall x (C' * msh k)) ≤
            ENNReal.ofReal (C * R / k + C * lam * m * (2 : ℝ) ^ ((m : ℝ) - c * k) + ζ) * (Y.par t lam m T).obj (stX S ω) G

/-- **`StC5`, the penalty is Lipschitz in the noise**, (3.9) (deterministic, for every sequence of continuous levels). `C` depends on `d, K` only: not on `α`, `m`, the targets, the compact set, `L`. -/
def StC5 : Prop := ∀ K : NoiseKernel d, ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (m : ℕ) (T : Tgt d) (i : Fin 2) (f : Fld d) (A : Set (Space d)), IsCompact A → ∀ (L : ℕ) (v : WhiteNoiseIndex d), BandL L v →
  |(pen α m T i (f + kf K v) A).toReal - (pen α m T i f A).toReal| ≤ C * ‖v‖

/-- **`C6`, part a: the gradient of `g`**, (3.10). Almost surely, for all `L` and all shifts `v ∈ 𝓗_L` at once: `g` is Lipschitz on `state + 𝓗_L` with the constant `t√L + Cλ`; and at every point `x = state + v` below the cap, for EVERY weak limit `ν` of near minimizers at `x`, wherever `g` has a derivative `δ` in a direction
`y ∈ 𝓗_L`, `|δ - t ∫ y_X dν| ≤ Cλ‖y‖`. `C` depends on `d, K` only. (At the cap the derivative is `0`: `deriv_cap`.) -/
def StC6a : Prop := 2 ≤ d → ∀ K : NoiseKernel d, ∃ C : ℝ, 0 < C ∧ ∀ (χ pw : ℝ) (Q : Par d), 0 < Q.t → IsMetricAssignment K Q.t χ Q.D → IsBdyWeight (V3 d) Q.w pw (Pl3 d) → 1 ≤ Q.lam →
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, ∀ (L : ℕ) (v : WhiteNoiseIndex d), BandL L v →
    (∀ v' : WhiteNoiseIndex d, BandL L v' → |Q.g (addSt K v L (stX S ω)) - Q.g (addSt K v' L (stX S ω))| ≤ (Q.t * √L + C * Q.lam) * ‖v - v'‖) ∧
    (Q.g (addSt K v L (stX S ω)) < Q.cap → ∀ ν : Measure (Space d), Q.IsLim (addSt K v L (stX S ω)) ν → ∀ y : WhiteNoiseIndex d, BandL L y → ∀ δ : ℝ,
      HasDerivAt (fun s : ℝ => Q.g (addSt K (v + s • y) L (stX S ω))) δ 0 → |δ - Q.t * ∫ z, kf K y L z ∂ν| ≤ C * Q.lam * ‖y‖)

/-- **`C6`, part b: the measurable choice.** One Borel map `ν` from the states to the subprobabilities on `V̄` which, for almost every value of the law of the state, is a weak limit of near minimizers below the cap and `0` at the cap. No direction of the noise occurs. -/
def StC6b : Prop := 2 ≤ d → ∀ (K : NoiseKernel d) (χ pw : ℝ) (Q : Par d), 0 < Q.t → IsMetricAssignment K Q.t χ Q.D → IsBdyWeight (V3 d) Q.w pw (Pl3 d) → 1 ≤ Q.lam →
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∃ ν : St d → Measure (Space d), Measurable ν ∧ (∀ x, ν x univ ≤ 1) ∧ (∀ x, ν x (V3c d)ᶜ = 0) ∧
    ∀ᵐ x ∂(P.map (stX S)), (Q.g x < Q.cap → Q.IsLim x (ν x)) ∧ (Q.g x = Q.cap → ν x = 0)

end ChargeContinuity.Skel
