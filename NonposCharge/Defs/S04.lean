import NonposCharge.Defs.S03
import Mathlib.Probability.ConditionalProbability

/-!
# Definitions for Section 4: inserted distances, mesh points, edges

| text | Lean |
|---|---|
| `H_t^{x,y}`, `H_t^x`, (4.1) | `S.inserted ξ t x y`, `S.insertedOne ξ t x` |
| `ℓ₀ = 8d`, `R₀ = 512 d²`, `𝖰 = C_{R₀}` | `ellZero d`, `rZero d`, `cbox 0 (rZero d)` |
| `A_t`, Definition 4.1 | `S.A ξ t ∈ [0,∞]` |
| `L = 4 ℓ₀`, `ρ₀ = 1/16` | `meshL d`, `rhoZero` |
| the vertex `z = L 2^{-k} n ∈ 𝓛_k` | the pair of `k` and `n : Zd d`; its position is `vtx k n` |
| `φ_k(z) = z + L 2^{-k-1} e₁ ∈ 𝓛_{k+1}` | `child n = 2 n + (1,0,…,0)` (`vtx_child`) |
| `μ_t^{(k)}` | `S.mu ξ k t ω` |
| `B^k_z = B(z, ρ₀ 2^{-k})` | `meshBall k n` |
| normalized restriction of `μ` to `B` | `ProbabilityTheory.cond μ B = (μ B)⁻¹ • μ.restrict B` |
| `𝗎^k_z`, `X^k_z = X^{k,t}_z`, Definition 4.3 | `X.unif k n`, `X.pt t k n` for `X : MeshPoints S ξ` |
| `R₁ = 1 + 5√d R₀` | `rOne d` |
| cost `d_e` of a level edge, an interlevel edge | `X.levelCost t k n n'`, `X.interCost t k n` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Function
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd LAdj)
open HigherDimLFPP (e₁)
open scoped NNReal ENNReal unitInterval

namespace NonposCharge

variable {d : ℕ}

/-- `ℓ₀ = 8d`, Definition 4.1. -/
def ellZero (d : ℕ) : ℝ := 8 * d

/-- `R₀ = 512 d²`, Definition 4.1; `𝖰 = C_{R₀}`. -/
def rZero (d : ℕ) : ℝ := 512 * d ^ 2

/-- `L = 4 ℓ₀`, Definition 4.3. -/
def meshL (d : ℕ) : ℝ := 4 * ellZero d

/-- `ρ₀ = 1/16`, Definition 4.3. -/
def rhoZero : ℝ := 1 / 16

/-- `R₁ = 1 + 5 √d R₀`, Definition 4.6. -/
def rOne (d : ℕ) : ℝ := 1 + 5 * Real.sqrt d * rZero d

/-- The vertex of `𝓛_k = L 2^{-k} ℤ^d` with the integer coordinates `n`. -/
def vtx (k : ℕ) (n : Zd d) : Space d := latPt (meshL d * (2 : ℝ) ^ (-(k : ℝ))) n

/-- The coordinates of `φ_k(z) = z + L 2^{-k-1} e₁` in the lattice `𝓛_{k+1}`, if `n` are the coordinates of `z` in `𝓛_k` (`vtx_child`). -/
def child (n : Zd d) : Zd d := fun i => 2 * n i + if (i : ℕ) = 0 then 1 else 0

/-- The closed Euclidean ball `B^k_z = B(z, ρ₀ 2^{-k})`, `z = vtx k n`. -/
def meshBall (k : ℕ) (n : Zd d) : Set (Space d) := Metric.closedBall (vtx k n) (rhoZero * (2 : ℝ) ^ (-(k : ℝ)))

/-- `φ_k(z) = z + L 2^{-k-1} e₁`. -/
theorem vtx_child (k : ℕ) (n : Zd d) :
    vtx (k + 1) (child n) = vtx k n + (meshL d * (2 : ℝ) ^ (-(k : ℝ) - 1)) • e₁ d := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hk : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(k : ℝ)) / 2 := by
    push_cast; rw [neg_add, ← sub_eq_add_neg, Real.rpow_sub h2, Real.rpow_one]
  have hk' : (2 : ℝ) ^ (-(k : ℝ) - 1) = (2 : ℝ) ^ (-(k : ℝ)) / 2 := by rw [Real.rpow_sub h2, Real.rpow_one]
  ext i
  simp only [vtx, HigherDimLFPP.DGZ.latPt_apply, child, hk, hk', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₁]
  split_ifs <;> push_cast <;> ring

namespace Setup

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `H_t^{x,y} = H_t - β C_t(·,x) - β C_t(·,y)`, (4.1). -/
def inserted (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (x y z : Space d) (ω : Ω) : ℝ :=
  S.H 0 t z ω - betaPar d ξ * S.bandCov 0 t z x - betaPar d ξ * S.bandCov 0 t z y

/-- `H_t^x = H_t - β C_t(·,x)`, (4.1). -/
def insertedOne (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (x z : Space d) (ω : Ω) : ℝ :=
  S.H 0 t z ω - betaPar d ξ * S.bandCov 0 t z x

/-- **Definition 4.1** (`def:A`), the inserted normalizer `A_t = ‖D_{H_t^{0,ℓ₀e₁}}(0, ℓ₀e₁; 𝖰)‖_p`, as a number in `[0,∞]`; `0 < A_t < ∞` is part of
Lemma 4.2 (`inserted_distance_comparison`). -/
def A (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  momNorm P (pPar ξ) fun ω =>
    weightedDistanceIn ξ (fun z => S.inserted ξ t 0 (ellZero d • e₁ d) z ω) (cbox 0 (rZero d)) 0 (ellZero d • e₁ d)

/-- `μ_t^{(k)}(dx) = exp{-β H_{k,t}(x) - ½ β² (t-k) log 2} dx`, Definition 4.3, for `k ≤ t`. -/
def mu (S : Setup K P) (ξ : ℝ) (k : ℕ) (t : ℝ≥0) (ω : Ω) : Measure (Space d) :=
  volume.withDensity fun x =>
    ENNReal.ofReal (Real.exp (-betaPar d ξ * S.H k t x ω - 1 / 2 * betaPar d ξ ^ 2 * (t - k) * Real.log 2))

/-- "Given `W`, the random variable `Z` has the law `ν`", where `ν ω` is a random measure: for every `[0,∞]`-valued function `G(W,z)` of the noise and of a point
`z`, `E[G(W,Z)] = E[∫ G(W,z) ν(dz)]`. A function of `W` is a function which is measurable with respect to `σ(W)`, completed by the null sets
(`noiseBlockSigma P S.W univ`). For `Z = (X,Y)` and `ν = ν₁ ⊗ ν₂` this says that given `W` the variables `X, Y` are independent with the laws `ν₁, ν₂`. -/
def HasLawGivenNoise (S : Setup K P) {E : Type*} [mE : MeasurableSpace E] (Z : Ω → E) (ν : Ω → Measure E) : Prop :=
  ∀ G : Ω × E → ℝ≥0∞, @Measurable (Ω × E) ℝ≥0∞ ((noiseBlockSigma P S.W univ).prod mE) _ G →
    ∫⁻ ω, G (ω, Z ω) ∂P = ∫⁻ ω, ∫⁻ z, G (ω, z) ∂(ν ω) ∂P

/-- The normalized restriction of `μ_t^{(k)}` to a set does not change if the constant factor `exp{-½ β² (t-k) log 2}` is omitted. -/
theorem cond_mu (S : Setup K P) (ξ : ℝ) {k : ℕ} {t : ℝ≥0} (hkt : (k : ℝ≥0) ≤ t) (ω : Ω) (B : Set (Space d)) :
    ProbabilityTheory.cond (S.mu ξ k t ω) B =
      ProbabilityTheory.cond (volume.withDensity fun x => ENNReal.ofReal (Real.exp (-betaPar d ξ * S.bandC k t ω x))) B := by
  have hkt' : (k : ℝ) ≤ t := by exact_mod_cast hkt
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(1 / 2 * betaPar d ξ ^ 2 * (t - k) * Real.log 2))) with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (-betaPar d ξ * S.bandC k t ω x)) :=
    (Real.continuous_exp.comp (continuous_const.mul (S.bandC k t ω).continuous)).measurable.ennreal_ofReal
  have h : S.mu ξ k t ω =
      c • volume.withDensity fun x => ENNReal.ofReal (Real.exp (-betaPar d ξ * S.bandC k t ω x)) := by
    rw [mu, ← withDensity_smul c hm]
    congr 1
    funext x
    rw [Pi.smul_apply, smul_eq_mul, hc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, S.bandC_apply hkt']
    congr 2; ring
  rw [h, ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_smul, smul_eq_mul, smul_smul,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl hct), mul_right_comm, ENNReal.inv_mul_cancel hc0 hct, one_mul]

end Setup

/-- **Definition 4.3** (`def:roots`), mesh points. The record contains the independent uniform variables `𝗎^k_z` and measurable functions (`sampler`) with
`X^{k,t}_z = sampler_{k,z}(H_{k,t}, 𝗎^k_z)` (`MeshPoints.pt`). Conditionally on `W` the mesh points are independent, because the uniform variables are independent of each other and
of `W`; and `X^{k,t}_z` has the normalized restriction of `μ_t^{(k)}` to `B^k_z` as its conditional law (`MeshPoints.map_sampler`).

The text says "measurable functions of `W` and of independent uniform variables". Here the function of `W` is a function of the restriction of `H_{k,t}` to the
ball `B^k_z` (`sampler_congr`). This is what the text uses in Lemma 4.7: "the two mesh points, which are functions of `H_{k,t}` and `H_{k+1,t}` near `z`
and of the uniform variables". The points are in the balls for all outcomes. The samplers do not depend on `t`, so the points for different `t` use the same uniform
variables, as in the text. Records exist on every probability space after an extension by uniform variables (`Checks/S04.lean`). -/
structure MeshPoints [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (ξ : ℝ) where
  /-- the uniform variables `𝗎^k_z`, `z = vtx k n` -/
  unif : ℕ → Zd d → Ω → I
  /-- the functions which realize the mesh points -/
  sampler : ℕ → Zd d → C(Space d, ℝ) → I → Space d
  measurable_unif : ∀ k n, Measurable (unif k n)
  map_unif : ∀ k n, P.map (unif k n) = volume
  /-- the uniform variables are independent of each other, and the family is independent of the noise -/
  iIndepFun_unif : iIndepFun (fun (p : ℕ × Zd d) ω => unif p.1 p.2 ω) P
  indepFun_noise : IndepFun (fun ω (p : ℕ × Zd d) => unif p.1 p.2 ω) (fun ω v => S.W v ω) P
  measurable_sampler : ∀ k n, Measurable (uncurry (sampler k n))
  sampler_mem : ∀ k n f u, sampler k n f u ∈ meshBall k n
  sampler_congr : ∀ k n (f g : C(Space d, ℝ)), EqOn f g (meshBall k n) → sampler k n f = sampler k n g
  /-- the law of `sampler_{k,z}(f, 𝗎)` is the normalized restriction of `e^{-βf} dx` to `B^k_z` -/
  map_sampler_eq : ∀ k n (f : C(Space d, ℝ)), (volume : Measure I).map (sampler k n f) =
    ProbabilityTheory.cond (volume.withDensity fun x => ENNReal.ofReal (Real.exp (-betaPar d ξ * f x))) (meshBall k n)

namespace MeshPoints

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {ξ : ℝ}

/-- The mesh point `X^k_z = X^{k,t}_z`, `z = vtx k n`, for `k ≤ t` (Definition 4.3). -/
def pt (X : MeshPoints S ξ) (t : ℝ≥0) (k : ℕ) (n : Zd d) (ω : Ω) : Space d :=
  X.sampler k n (S.bandC k t ω) (X.unif k n ω)

/-- For fixed noise the mesh point is distributed as the normalized restriction of `μ_t^{(k)}` to `B^k_z`. -/
theorem map_sampler (X : MeshPoints S ξ) {t : ℝ≥0} {k : ℕ} (hkt : (k : ℝ≥0) ≤ t) (n : Zd d) (ω : Ω) :
    (volume : Measure I).map (X.sampler k n (S.bandC k t ω)) = ProbabilityTheory.cond (S.mu ξ k t ω) (meshBall k n) := by
  rw [X.map_sampler_eq, S.cond_mu ξ hkt]

theorem measurable_pt (X : MeshPoints S ξ) (t : ℝ≥0) (k : ℕ) (n : Zd d) : Measurable (X.pt t k n) :=
  (X.measurable_sampler k n).comp ((S.measurable_bandC k t).prodMk (X.measurable_unif k n))

/-- **Definition 4.6** (`def:edges`): the cost `D_{H_{k,t}}(X^k_z, X^k_{z'}; C_{R₁2^{-k}}(z))` of the level edge at `z = vtx k n` to its neighbor `z' = vtx k n'`. It is used for
`k ≤ t` and `z' = z ± L 2^{-k} e_i`, which is `LAdj n n'`. -/
def levelCost (X : MeshPoints S ξ) (t : ℝ≥0) (k : ℕ) (n n' : Zd d) (ω : Ω) : ℝ≥0∞ :=
  weightedDistanceIn ξ (fun x => S.H k t x ω) (cbox (vtx k n) (rOne d * (2 : ℝ) ^ (-(k : ℝ)))) (X.pt t k n ω) (X.pt t k n' ω)

/-- **Definition 4.6** (`def:edges`): the cost `D_{H_{k,t}}(X^k_z, X^{k+1}_{φ_k(z)}; C_{R₁2^{-k}}(z))` of the interlevel edge at `z = vtx k n`, for `k + 1 ≤ t`. -/
def interCost (X : MeshPoints S ξ) (t : ℝ≥0) (k : ℕ) (n : Zd d) (ω : Ω) : ℝ≥0∞ :=
  weightedDistanceIn ξ (fun x => S.H k t x ω) (cbox (vtx k n) (rOne d * (2 : ℝ) ^ (-(k : ℝ)))) (X.pt t k n ω)
    (X.pt t (k + 1) (child n) ω)

end MeshPoints
end NonposCharge
