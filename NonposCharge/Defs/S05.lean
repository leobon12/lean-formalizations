import NonposCharge.Defs.S04
import HigherDimLQGMetric.DGZ.Sec41Defs
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Definitions for Section 5: upper profiles, labels, good depths, sections

| text | Lean |
|---|---|
| upper profile `𝔅` on `Θ` with constant `K₀`, Definition 5.1 | `IsUpperProfile S ξ Θ K₀ B` |
| `ρ_t` | `S.rho ξ B t` |
| the geometry `(𝖪, Ω, ϱ)`, `Ω⁺` | `G : Geometry d`, `G.core`, `G.dom`, `G.rad`, `G.domPlus` |
| `C₀, P₀, m₀` and `𝔅`, `(𝖪,Ω,ϱ)` | the fields of `D : DepthParam d`; each statement quantifies them one by one, in the order of the text |
| labels good and nice, event `𝓡_k`, Definition 5.2(a)-(c) | `L.good k`, `L.nice k`, `L.eventR k` for `L = X.labels D t ω` |
| `𝓢_k`, `𝓞_k`, Definition 5.2(d), (e) | `S.eventS ξ D t k`, `S.eventO ξ D t k` |
| `O_k`, "`w` is an admissible value of `v_k(x)`" | `infCluster (L.nice k)`, `L.IsNear k x w` |
| "joined by a path of at most `N` good vertices, edge domains in `B`" | `L.IsRoute k N B u v γ` |
| the polynomial `P₀` of Lemma 5.3 | any `P₀` with `IsRoutePoly d P₀` |
| `M_t`, Definition 5.4 | `X.depth D t ω : ℕ∞` |
| `Y = 2^{C₁M} e^{ξ sup_Ω \|H_M\|}`, Proposition 5.8 | `X.coreY D c₁ t` |
| `𝔤_ℓ(x)`, `𝔠_ℓ`, Proposition 5.7 | `S.gCost ξ D t l x ω`, `S.cCost ξ D t l ω` |
| section `x(·)` of `P` over `I = [a,b]`, Definition 5.9 | `IsSection φ P ϱ a b x` |

The labels at one outcome are a function of the costs of the edges at this outcome. So they are defined for a deterministic record `LabelData` of costs,
and Lemma 5.3, which is a statement about one outcome, is a statement about `LabelData`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Function
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd LAdj WithinInf IsClosedCluster)
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

/-- `sup_A f` for a real function on a set. It is used for continuous `f` and bounded nonempty `A` only, where it is the supremum in the usual sense. -/
def supOn (f : Space d → ℝ) (A : Set (Space d)) : ℝ := sSup (f '' A)

/-! ### Upper profiles -/

/-- **Definition 5.1** (`def:profile`): `𝔅 : Θ → (0,∞)` is an upper profile on `Θ = ℕ₀` or `Θ = [0,∞)` with constant `K₀`, that is `𝔅_t ≥ A_t` and
`𝔅_{t-k} ≤ K₀ 2^{(χ+1/100)k} 𝔅_t` for `t ∈ Θ`, `k ∈ ℕ₀`, `k ≤ t`. The values of `B` outside `Θ` are irrelevant. -/
structure IsUpperProfile [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (ξ : ℝ) (Θ : Set ℝ≥0) (K₀ : ℝ) (B : ℝ≥0 → ℝ) : Prop where
  index : Θ = range ((↑) : ℕ → ℝ≥0) ∨ Θ = univ
  pos : ∀ t ∈ Θ, 0 < B t
  A_le : ∀ t ∈ Θ, S.A ξ t ≤ ENNReal.ofReal (B t)
  sub_le : ∀ t ∈ Θ, ∀ k : ℕ, (k : ℝ≥0) ≤ t → B (t - k) ≤ K₀ * (2 : ℝ) ^ ((chi K ξ + 1 / 100) * k) * B t

/-! ### The geometry and the parameters -/

/-- The geometry `(𝖪, Ω, ϱ)` of Section 5.2: `Ω` is bounded, connected and open; `𝖪 ⊂ Ω` is a connected finite union of closed cubes of positive side
length; `ϱ ∈ (0,1)` and the `|·|_∞`-distance of `𝖪` and `ℝ^d \ Ω` is at least `2ϱ`. (`IsConnected` contains nonemptiness.) -/
structure Geometry (d : ℕ) where
  /-- `𝖪` -/
  core : Set (Space d)
  /-- `Ω` -/
  dom : Set (Space d)
  /-- `ϱ` -/
  rad : ℝ
  isOpen_dom : IsOpen dom
  isBounded_dom : Bornology.IsBounded dom
  isConnected_dom : IsConnected dom
  core_eq : ∃ F : Finset (Space d × ℝ), (∀ c ∈ F, 0 < c.2) ∧ core = ⋃ c ∈ F, cbox c.1 c.2
  isConnected_core : IsConnected core
  core_subset : core ⊆ dom
  rad_pos : 0 < rad
  rad_lt_one : rad < 1
  dist_core : ∀ x ∈ core, ∀ y, y ∉ dom → ∃ i, 2 * rad ≤ |x i - y i|

/-- `Ω⁺ = {x : dist_∞(x,Ω) < 4}`. -/
def Geometry.domPlus (G : Geometry d) : Set (Space d) := {x | ∃ y ∈ G.dom, ∀ i, |x i - y i| < 4}

/-- The parameters of Definitions 5.2 and 5.4: the geometry, the constant `C₀`, the polynomial `P₀`, the integer `m₀` and the upper profile `𝔅`. -/
structure DepthParam (d : ℕ) where
  geo : Geometry d
  /-- `C₀` -/
  C₀ : ℝ
  /-- `P₀` -/
  P₀ : Polynomial ℝ
  /-- `m₀` -/
  m₀ : ℕ
  /-- `𝔅` -/
  B : ℝ≥0 → ℝ

/-! ### Labels -/

/-- The data which determine the labels at one outcome: `Ω`, `⌊t⌋`, the costs of the level edges from `vtx k n` to `vtx k n'` and of the interlevel edges at
`vtx k n`, and the threshold `C₀ 2^{-k} 𝔅_{t-k}`. -/
structure LabelData (d : ℕ) where
  dom : Set (Space d)
  top : ℕ
  level : ℕ → Zd d → Zd d → ℝ≥0∞
  inter : ℕ → Zd d → ℝ≥0∞
  thr : ℕ → ℝ≥0∞

namespace LabelData

variable (L : LabelData d)

/-- **Definition 5.2(a)** (`def:labels`): `z = vtx k n ∈ Ω` is good if all level edges at `z` have cost at most the threshold; vertices outside `Ω` are good. -/
def good (k : ℕ) : Set (Zd d) := {n | vtx k n ∈ L.dom → ∀ n', LAdj n n' → L.level k n n' ≤ L.thr k}

/-- **Definition 5.2(b)** (`def:labels`): for `k < ⌊t⌋` the vertex `z` is nice if it is good, if (in case `z ∈ Ω`) its interlevel edge has cost at most the threshold, and if all
`z' ∈ 𝓛_{k+1}` with `|z' - φ_k(z)|_∞ ≤ L 2^{-k}` are good. For `k = ⌊t⌋` nice means good. -/
def nice (k : ℕ) : Set (Zd d) :=
  {n | n ∈ L.good k ∧ (k < L.top → (vtx k n ∈ L.dom → L.inter k n ≤ L.thr k) ∧
    ∀ n', (∀ i, |vtx (k + 1) n' i - vtx (k + 1) (child n) i| ≤ meshL d * (2 : ℝ) ^ (-(k : ℝ))) → n' ∈ L.good (k + 1))}

/-- **Definition 5.2(c)** (`def:labels`), the event `𝓡_k`: all `*`-connected components of vertices of level `k` which are not good, and all `*`-connected components of vertices
which are not nice, have `|·|_∞`-diameter at most `(k+1)²` in units of the mesh. -/
def eventR (k : ℕ) : Prop :=
  (∀ C, IsClosedCluster (L.good k) C → ∀ x ∈ C, ∀ y ∈ C, WithinInf (((k : ℤ) + 1) ^ 2) x y) ∧
    ∀ C, IsClosedCluster (L.nice k) C → ∀ x ∈ C, ∀ y ∈ C, WithinInf (((k : ℤ) + 1) ^ 2) x y

/-- `w` is an admissible value of `v_k(x)` in Lemma 5.3 (`lem:routes`): `w ∈ O_k`, where `O_k = infCluster (L.nice k)` is the infinite component of nice vertices, and
`|w - x|_∞ ≤ ((k+1)² + 2) L 2^{-k}`.

The text fixes for every `x` one vertex `v_k(x) ∈ O_k` with `|v_k(x) - x|_∞ ≤ ½ P₀(k) 2^{-k}`, which in its proof is within `C(k+1)² 2^{-k}` of `x`. The statements below are made
for every admissible value of `v_k(x)`, so the constant `C` has to be explicit: if all `w ∈ O_k` with `|w - x|_∞ ≤ ½ P₀(k) 2^{-k}` were admissible, then `P₀` would have to
bound the length of routes between points whose distance is of order `P₀` itself. The number `(k+1)² + 2` is the one of the library
(`exists_infCluster_near_point`), and `P₀(k) ≥ 2 ((k+1)² + 2) L` is part of `IsRoutePoly`, so the bound of the text holds (`IsRoutePoly.near`). -/
def IsNear (k : ℕ) (x : Space d) (w : Zd d) : Prop :=
  w ∈ infCluster (L.nice k) ∧ ∀ i, |vtx k w i - x i| ≤ (((k : ℝ) + 1) ^ 2 + 2) * meshL d * (2 : ℝ) ^ (-(k : ℝ))

/-- `γ` is a nearest-neighbor path of at most `N` good vertices of level `k` from `u` to `v`, and the domains `C_{R₁2^{-k}}(z)` of the edges at all its vertices `z` are in `B`. -/
def IsRoute (k : ℕ) (N : ℝ) (B : Set (Space d)) (u v : Zd d) (γ : List (Zd d)) : Prop :=
  γ.IsChain LAdj ∧ γ.head? = some u ∧ γ.getLast? = some v ∧ (γ.length : ℝ) ≤ N ∧
    ∀ z ∈ γ, z ∈ L.good k ∧ cbox (vtx k z) (rOne d * (2 : ℝ) ^ (-(k : ℝ))) ⊆ B

end LabelData

/-- `P₀` is a polynomial as in **Lemma 5.3** (`lem:routes`): it has nonnegative coefficients and degree at least three, `P₀ ≥ 2R₁ + 2^7` on `[0,∞)`, and it has the property of the lemma.
The property is stated for all label data with bounded `Ω`, so it does not involve the noise, `K`, `ξ`, `𝔅`, `C₀`, `Ω` or `t`:
* if `k ≤ ⌊t⌋` and `𝓡_k` holds, then the nice vertices of level `k` have a unique infinite connected component `O_k`, and for every `x ∈ ℝ^d` there is an admissible
  `v_k(x) ∈ O_k`; by `near_le` it satisfies `|v_k(x) - x|_∞ ≤ ½ P₀(k) 2^{-k}`;
* if `k < ⌊t⌋` and `𝓡_k ∩ 𝓡_{k+1}` holds, then for all `x` the vertices `φ_k(v_k(x))` and `v_{k+1}(x)` are joined by a nearest-neighbor path of at most `P₀(k+1)` good vertices of level
  `k+1` with all edge domains in `C_{P₀(k+1)2^{-k-1}}(x)`;
* if `k ≤ ⌊t⌋`, `𝓡_k` holds and `|x - y|_∞ ≤ 4·2^{-k}`, then `v_k(x)` and `v_k(y)` are joined by such a path at level `k` in `C_{P₀(k)2^{-k}}(x)`.
The text states the first item under `𝓡_k ∩ 𝓡_{k+1}`, `k < ⌊t⌋`; it is used also for `k = ⌊t⌋`, where only `𝓡_k` is available. -/
structure IsRoutePoly (d : ℕ) (P₀ : Polynomial ℝ) : Prop where
  coeff_nonneg : ∀ i, 0 ≤ P₀.coeff i
  three_le_natDegree : 3 ≤ P₀.natDegree
  le_eval : ∀ x : ℝ, 0 ≤ x → 2 * rOne d + 2 ^ 7 ≤ P₀.eval x
  near_le : ∀ k : ℕ, 2 * ((((k : ℝ) + 1) ^ 2 + 2) * meshL d) ≤ P₀.eval (k : ℝ)
  component : ∀ (L : LabelData d) (k : ℕ), Bornology.IsBounded L.dom → k ≤ L.top → L.eventR k →
    (IsOpenCluster (L.nice k) (infCluster (L.nice k)) ∧ (infCluster (L.nice k)).Infinite ∧
      ∀ O, IsOpenCluster (L.nice k) O → O.Infinite → O = infCluster (L.nice k)) ∧
    ∀ x, ∃ w, L.IsNear k x w
  route_up : ∀ (L : LabelData d) (k : ℕ), Bornology.IsBounded L.dom → k < L.top → L.eventR k → L.eventR (k + 1) →
    ∀ (x : Space d) (w w' : Zd d), L.IsNear k x w → L.IsNear (k + 1) x w' →
      ∃ γ, L.IsRoute (k + 1) (P₀.eval ((k : ℝ) + 1)) (cbox x (P₀.eval ((k : ℝ) + 1) * (2 : ℝ) ^ (-(k : ℝ) - 1))) (child w) w' γ
  route_level : ∀ (L : LabelData d) (k : ℕ), Bornology.IsBounded L.dom → k ≤ L.top → L.eventR k →
    ∀ (x y : Space d) (w w' : Zd d), (∀ i, |x i - y i| ≤ 4 * (2 : ℝ) ^ (-(k : ℝ))) → L.IsNear k x w → L.IsNear k y w' →
      ∃ γ, L.IsRoute k (P₀.eval (k : ℝ)) (cbox x (P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ)))) w w' γ

/-- The bound of the text for the vertices `v_k(x)`. -/
theorem IsRoutePoly.near {P₀ : Polynomial ℝ} (h : IsRoutePoly d P₀) {L : LabelData d} {k : ℕ} {x : Space d} {w : Zd d}
    (hw : L.IsNear k x w) (i : Fin d) : |vtx k w i - x i| ≤ 1 / 2 * P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) := by
  refine (hw.2 i).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _))
  linarith [h.near_le k]

namespace Setup

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `ρ_t = max{1, max_{0 ≤ k ≤ t, k ∈ ℕ₀} 𝔅_{t-k}/a_{t-k}}`, Definition 5.1. -/
def rho (S : Setup K P) (ξ : ℝ) (B : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  max 1 ((Finset.range (⌊t⌋₊ + 1)).sup' (Finset.nonempty_range_add_one) fun k => B (t - k) / S.a ξ (t - k))

/-- **Definition 5.2(d)** (`def:labels`), the event `𝓢_k`: `D_{H_{k,t}}(∂C_{2^{-k}}(z), ∂C_{2^{1-k}}(z)) ≥ 2^{-(1+1/200)k} a_{t-k}` for all `z ∈ 2^{-k}ℤ^d ∩ Ω⁺`. -/
def eventS (S : Setup K P) (ξ : ℝ) (D : DepthParam d) (t : ℝ≥0) (k : ℕ) (ω : Ω) : Prop :=
  ∀ n : Zd d, latPt ((2 : ℝ) ^ (-(k : ℝ))) n ∈ D.geo.domPlus →
    ENNReal.ofReal ((2 : ℝ) ^ (-(1 + 1 / 200) * (k : ℝ)) * S.a ξ (t - k)) ≤
      shellCross ξ (fun x => S.H k t x ω) k (latPt ((2 : ℝ) ^ (-(k : ℝ))) n)

/-- **Definition 5.2(e)** (`def:labels`), the event `𝓞_k`, with `δ₁ = log 2/(200 ξ)`: `|H_k(x) - H_k(y)| ≤ δ₁ k` for `x, y ∈ Ω⁺` with `|x-y|_∞ ≤ 16 P₀(k) 2^{-k}`, and for
`k = ⌊t⌋` also `sup_{Ω⁺} |H_{k,t}| ≤ δ₁ k`. -/
def eventO (S : Setup K P) (ξ : ℝ) (D : DepthParam d) (t : ℝ≥0) (k : ℕ) (ω : Ω) : Prop :=
  (∀ x ∈ D.geo.domPlus, ∀ y ∈ D.geo.domPlus,
    (∀ i, |x i - y i| ≤ 16 * D.P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ))) →
      |S.H 0 k x ω - S.H 0 k y ω| ≤ Real.log 2 / (200 * ξ) * k) ∧
    (k = ⌊t⌋₊ → ∀ x ∈ D.geo.domPlus, |S.H k t x ω| ≤ Real.log 2 / (200 * ξ) * k)

/-- `𝔤_ℓ(x) = Σ_{i=ℓ}^{⌊t⌋} 2^{-(1-1/40)i} 𝔅_{t-i} e^{ξ H_i(x)}`, Proposition 5.7 (`prop:cone`). -/
def gCost (S : Setup K P) (ξ : ℝ) (D : DepthParam d) (t : ℝ≥0) (l : ℕ) (x : Space d) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc l ⌊t⌋₊, (2 : ℝ) ^ (-(1 - 1 / 40) * (i : ℝ)) * D.B (t - i) * Real.exp (ξ * S.H 0 i x ω)

/-- `𝔠_ℓ = 2^{(d+1)ℓ} 𝔅_{t-ℓ} exp{ξ sup_Ω H_ℓ}`, Proposition 5.7 (`prop:cone`). -/
def cCost (S : Setup K P) (ξ : ℝ) (D : DepthParam d) (t : ℝ≥0) (l : ℕ) (ω : Ω) : ℝ :=
  (2 : ℝ) ^ (((d : ℝ) + 1) * l) * D.B (t - l) * Real.exp (ξ * supOn (fun x => S.H 0 l x ω) D.geo.dom)

end Setup

namespace MeshPoints

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {ξ : ℝ}

/-- The label data at the outcome `ω`: the costs of Definition 4.6 for the cutoff `t`, and the threshold `C₀ 2^{-k} 𝔅_{t-k}`. -/
def labels (X : MeshPoints S ξ) (D : DepthParam d) (t : ℝ≥0) (ω : Ω) : LabelData d where
  dom := D.geo.dom
  top := ⌊t⌋₊
  level k n n' := X.levelCost t k n n' ω
  inter k n := X.interCost t k n ω
  thr k := ENNReal.ofReal (D.C₀ * (2 : ℝ) ^ (-(k : ℝ)) * D.B (t - k))

/-- `ω ∈ 𝓡_k ∩ 𝓢_k ∩ 𝓞_k`. -/
def GoodLevel (X : MeshPoints S ξ) (D : DepthParam d) (t : ℝ≥0) (k : ℕ) (ω : Ω) : Prop :=
  (X.labels D t ω).eventR k ∧ S.eventS ξ D t k ω ∧ S.eventO ξ D t k ω

/-- **Definition 5.4** (`def:M`): the good depth `M_t` is the smallest integer `m` with `m₀ ≤ m ≤ t` such that `𝓡_k ∩ 𝓢_k ∩ 𝓞_k` holds for all integers `m ≤ k ≤ t`, and `∞ = ⊤` if
there is none. "`m₀` is sufficiently large" is a hypothesis of the statements which need it. -/
def depth (X : MeshPoints S ξ) (D : DepthParam d) (t : ℝ≥0) (ω : Ω) : ℕ∞ :=
  ⨅ m ∈ {m : ℕ | D.m₀ ≤ m ∧ (m : ℝ≥0) ≤ t ∧ ∀ k : ℕ, m ≤ k → (k : ℝ≥0) ≤ t → X.GoodLevel D t k ω}, (m : ℕ∞)

/-- `Y = 2^{C₁ M} e^{ξ sup_Ω |H_M|}`, `M = M_t`, of Proposition 5.8 (`prop:core`). It is used on the event `M_t ≤ t` only, where `toNat` has no effect. -/
def coreY (X : MeshPoints S ξ) (D : DepthParam d) (c₁ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (2 : ℝ) ^ (c₁ * ((X.depth D t ω).toNat : ℝ)) *
    Real.exp (ξ * supOn (fun x => |S.H 0 ((X.depth D t ω).toNat : ℝ) x ω|) D.geo.dom)

end MeshPoints

/-! ### Sections of paths -/

/-- **Definition 5.9** (`def:section`): `φ : ℝ^d → ℝ` satisfies `|φ(x) - φ(y)| ≤ |x-y|_∞`, `P` is a path on `[0,1]`, `I = [a,b]` satisfies `[a-ϱ, b+ϱ] ⊂ φ(P)`, and
`x : I → P` is a measurable map with `φ(x(τ)) = τ`. -/
structure IsSection (φ : Space d → ℝ) (P : ℝ → Space d) (ϱ a b : ℝ) (x : ℝ → Space d) : Prop where
  lipschitz : ∀ (u v : Space d) (r : ℝ), (∀ i, |u i - v i| ≤ r) → |φ u - φ v| ≤ r
  le : a ≤ b
  subset : Icc (a - ϱ) (b + ϱ) ⊆ φ '' (P '' Icc 0 1)
  measurable : Measurable fun τ : Icc a b => x τ
  mem : ∀ τ ∈ Icc a b, x τ ∈ P '' Icc 0 1
  eq : ∀ τ ∈ Icc a b, φ (x τ) = τ

end NonposCharge
