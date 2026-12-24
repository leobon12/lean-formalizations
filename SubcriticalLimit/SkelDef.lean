import SubcriticalLimit.StatementCheckMetric
import SubcriticalLimit.StatementCheckQ
import SubcriticalLimit.MxDef
import NonposCharge.Defs.S14
import NonposCharge.Proofs.S14StrLoc
import PositiveQMetric.S03.RoutingBounds
import PositiveQMetric.S03.ClusterTail

/-!
# Good edges, clusters and chains: the definitions of the proof

The paper joins neighbouring scales by random separators and crossings made of tile boundaries (Section 3). Here they are joined by chains of good lattice edges, inside the infinite cluster of good vertices.

`S : Setup K P` is the noise, `Λ ⊆ (0, c]` a countable set of parameters, `D ζ` a strong metric for each `ζ ∈ Λ` (`IsFam Λ D`), `A > 0` a level.

| object | Lean |
|---|---|
| `2^{-l}` | `msh l = (2:ℝ)⁻¹ ^ l` |
| `φ(ζ) = ζ Q_d(ζ)` | `phi d ζ` |
| `X_l`, the noise of scales `< 2^{-l}` | `Xf S l ω`; `Xf S 0 = S.Hfine = X` (`Xf_zero`) |
| edge cost `ec ζ l v v'` | `ec S D ζ l v v' ω ∈ [0,∞]` |
| `Gd l v`, `Gp l v` | events `Gd S D Λ A l v`, `Gp S D Λ A l v` |
| `pE Λ A` | `pE S D Λ A = P (Gd 0 0)ᶜ ∈ [0,∞]` |
| `λ(n) = ⌈n / log 2⌉` | `lam n` |
| `Td n z l`, `Tp n z l` | `Td S D Λ A n z l ω`, `Tp ...`, sets of vertices |
| the condition in the definition of `Jd` at `j` | `Jok S D Λ A n z j ω` |
| `Jd n z` | `Jd S D Λ A n z ω : ℕ`, the least `j` with `Jok j` |
| `dS n z` | `dS S J n z ω ∈ [0,∞]`, the maximum over `0 ≤ i ≤ J`, taken at `J = Jd` |
| `Er n z` | `Er S D Λ A n z ω ∈ [0,∞]` |
| rounding `z_n(x)` | `near n x`: the nearest point of `e^{-n} ℤ^d`, `|near n x - x|_∞ ≤ e^{-n}/2` |
| representative `v_n(x)` | `IsRep S D Λ A n x ω p`: the point `p` is a vertex of the infinite cluster at level `λ(n) + Jd`, `|p - x|_∞ ≤ e^{-n}/100` |

**The default value.** If no `j` satisfies `Jok`, then `Jd = 0` by Lean's convention for `sInf ∅`; `Er` is then `∞` by definition, so a bound for `Er` always contains `∃ j, Jok j`
(`exists_jok_of_er_lt_top`). `Jd` alone must never be used without this.

**The radius.** An edge box at `v` has radius `2·2^{-l}`; it lies in `cbox z (6e^{-n})` only for `l ≥ λ(n) + 1` if `2^{-l} v ∈ cbox z (5e^{-n})`. So edges are used at levels `≥ λ(n) + 1` only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge
open AllChargeCovariance (IsStrongMetric)
open HigherDimLFPP.DGZ (latPt cbox obox)
open HigherDimLFPP.Perc (Zd LAdj SAdj WithinInf IsClosedCluster)
open HigherDimLQGMetric.DGZ (infCluster)
open scoped NNReal ENNReal

namespace SubcriticalLimit.Skel

variable {d : ℕ}

/-! ### Numbers -/

/-- the mesh `2^{-l}` -/
def msh (l : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ l

/-- `φ(ζ) = ζ Q_d(ζ)` -/
def phi (d : ℕ) (ζ : ℝ) : ℝ := ζ * Q d ζ

/-- `λ(n) = ⌈n / log 2⌉`, so that `2^{-λ(n)} ≤ e^{-n} < 2·2^{-λ(n)}` -/
def lam (n : ℕ) : ℕ := ⌈(n : ℝ) / Real.log 2⌉₊

/-- `z_n(x)`: the rounding of `x` to the nearest point of `e^{-n} ℤ^d` -/
def near (n : ℕ) (x : Space d) : Space d := WithLp.toLp 2 fun i => 1 * Real.exp (-n) * (round (x i * Real.exp n) : ℤ)

/-- **The families of parameters**: countably many parameters in `(0, c]`, and a strong metric for each of them. -/
structure IsFam (Λ : Set ℝ) (D : ℝ → Distribution d → LSCMetric (Space d)) : Prop where
  countable : Λ.Countable
  subset : Λ ⊆ Ioc 0 (zetaC d)
  strong : ∀ ζ ∈ Λ, IsStrongMetric ζ (Q d ζ) (D ζ)

section Field
variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `X_l`: the noise of the scales below `2^{-l}`, `H_{0,∞} - H_{0,l}` -/
def Xf (S : Setup K P) (l : ℕ) (ω : Ω) : Distribution d := fineBelow (S.Hfine ω) (S.sharp (l : ℝ≥0) ω)

/-- **The edge cost** `D^ζ_{X_l}(2^{-l}v, 2^{-l}v'; C)`, `C` the closed box of radius `2·2^{-l}` around `2^{-l}v` -/
def ec (S : Setup K P) (D : ℝ → Distribution d → LSCMetric (Space d)) (ζ : ℝ) (l : ℕ) (v v' : Zd d) (ω : Ω) : ℝ≥0∞ :=
  intDist (D ζ (Xf S l ω)).toExtMetric (cbox (latPt (msh l) v) (2 * msh l)) (latPt (msh l) v) (latPt (msh l) v')

/-- **Good vertex** at level `l`: all edges at `v` cost at most `A 2^{-l φ(ζ)}`, for all `ζ ∈ Λ` -/
def Gd (S : Setup K P) (D : ℝ → Distribution d → LSCMetric (Space d)) (Λ : Set ℝ) (A : ℝ) (l : ℕ) (v : Zd d) : Set Ω :=
  {ω | ∀ ζ ∈ Λ, ∀ v' : Zd d, LAdj v v' → ec S D ζ l v v' ω ≤ ENNReal.ofReal (A * msh l ^ phi d ζ)}

/-- **Good⁺ vertex**: `v` is good, and all `u` with `|u - 2v|_∞ ≤ 2` are good at level `l + 1` -/
def Gp (S : Setup K P) (D : ℝ → Distribution d → LSCMetric (Space d)) (Λ : Set ℝ) (A : ℝ) (l : ℕ) (v : Zd d) : Set Ω :=
  {ω | ω ∈ Gd S D Λ A l v ∧ ∀ u : Zd d, WithinInf 2 u (2 • v) → ω ∈ Gd S D Λ A (l + 1) u}

/-- **`pE Λ A`**: the probability that some edge at `0` of `X` costs more than `A` for some `ζ ∈ Λ` -/
def pE (S : Setup K P) (D : ℝ → Distribution d → LSCMetric (Space d)) (Λ : Set ℝ) (A : ℝ) : ℝ≥0∞ := P (Gd S D Λ A 0 0)ᶜ

/-! ### The configuration `(n, z)` -/

/-- the box of the configuration `(n, z)` at level `l` -/
def cfgBox (n : ℕ) (z : Space d) (l : ℕ) : Set (Space d) := cbox z (5 * Real.exp (-n) + 2 * msh l)

/-- good vertices, and all vertices outside the box -/
def Td (S : Setup K P) (D : ℝ → Distribution d → LSCMetric (Space d)) (Λ : Set ℝ) (A : ℝ) (n : ℕ) (z : Space d) (l : ℕ) (ω : Ω) : Set (Zd d) :=
  {v | latPt (msh l) v ∈ cfgBox n z l → ω ∈ Gd S D Λ A l v}

/-- good⁺ vertices, and all vertices outside the box -/
def Tp (S : Setup K P) (D : ℝ → Distribution d → LSCMetric (Space d)) (Λ : Set ℝ) (A : ℝ) (n : ℕ) (z : Space d) (l : ℕ) (ω : Ω) : Set (Zd d) :=
  {v | latPt (msh l) v ∈ cfgBox n z l → ω ∈ Gp S D Λ A l v}

/-- all `∗`-clusters of the complement of `T` have diameter at most `L` (sup norm, lattice units); this is the hypothesis `hdiam` of the routing lemmas of `PositiveQMetric.S03` -/
def SmallHoles (T : Set (Zd d)) (L : ℝ) : Prop := ∀ C, IsClosedCluster T C → ∀ x ∈ C, ∀ y ∈ C, ∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ L

/-- the condition on `j` in the definition of `Jd` -/
def Jok (S : Setup K P) (D : ℝ → Distribution d → LSCMetric (Space d)) (Λ : Set ℝ) (A : ℝ) (n : ℕ) (z : Space d) (j : ℕ) (ω : Ω) : Prop :=
  10 ≤ j ∧ ∀ i : ℕ, j ≤ i → SmallHoles (Tp S D Λ A n z (lam n + i) ω) (2 ^ i / 1000)

/-- **`Jd n z`**: the least `j ≥ 10` such that for all `i ≥ j` the holes of `Tp n z (λ(n) + i)` have diameter at most `2^i / 1000` -/
def Jd (S : Setup K P) (D : ℝ → Distribution d → LSCMetric (Space d)) (Λ : Set ℝ) (A : ℝ) (n : ℕ) (z : Space d) (ω : Ω) : ℕ := sInf {j | Jok S D Λ A n z j ω}

/-- **`dS n z`** up to index `J`: `max_{i ≤ J} sup_{|x - z|_∞ ≤ 6e^{-n}} |H_{0,λ(n)+i}(x) - H_n(x)|` -/
def dS (S : Setup K P) (J n : ℕ) (z : Space d) (ω : Ω) : ℝ≥0∞ :=
  ⨆ i ∈ Iic J, ⨆ x ∈ cbox z (6 * Real.exp (-n)), ENNReal.ofReal |S.H 0 ((lam n + i : ℕ) : ℝ) x ω - Mx.Ht S n x ω|

open Classical in
/-- **`Er n z = Jd n z + dS n z`**, and `∞` if there is no `j` as in the definition of `Jd` -/
def Er (S : Setup K P) (D : ℝ → Distribution d → LSCMetric (Space d)) (Λ : Set ℝ) (A : ℝ) (n : ℕ) (z : Space d) (ω : Ω) : ℝ≥0∞ :=
  if ∃ j, Jok S D Λ A n z j ω then (Jd S D Λ A n z ω : ℝ≥0∞) + dS S (Jd S D Λ A n z ω) n z ω else ∞

/-- **`v_n(x)`**: the point `p` is a vertex of the infinite cluster of the configuration `(n, z_n(x))` at level `λ(n) + Jd`, near `x` -/
def IsRep (S : Setup K P) (D : ℝ → Distribution d → LSCMetric (Space d)) (Λ : Set ℝ) (A : ℝ) (n : ℕ) (x : Space d) (ω : Ω) (p : Space d) : Prop :=
  ∃ v ∈ infCluster (Tp S D Λ A n (near n x) (lam n + Jd S D Λ A n (near n x) ω) ω),
    p = latPt (msh (lam n + Jd S D Λ A n (near n x) ω)) v ∧ p ∈ cbox x (Real.exp (-n) / 100)

/-! ### Chains of edges -/

end Field

/-- an edge: a level and two vertices -/
structure Edge (d : ℕ) where
  l : ℕ
  v : Zd d
  v' : Zd d

/-- the first point of an edge in `ℝ^d` -/
def Edge.src (e : Edge d) : Space d := latPt (msh e.l) e.v

/-- the last point of an edge in `ℝ^d` -/
def Edge.tgt (e : Edge d) : Space d := latPt (msh e.l) e.v'

/-- the edges of the list lead from the point `p` to the point `q`; consecutive edges may have different levels -/
def IsChainFrom : List (Edge d) → Space d → Space d → Prop
  | [], p, q => p = q
  | e :: L, p, q => p = e.src ∧ IsChainFrom L e.tgt q

/-! ### First facts -/

theorem msh_pos (l : ℕ) : 0 < msh l := pow_pos (by norm_num) l

theorem msh_zero : msh 0 = 1 := pow_zero _

theorem msh_succ (l : ℕ) : msh (l + 1) = msh l / 2 := by rw [msh, msh, pow_succ, div_eq_mul_inv]

theorem msh_eq_rpow (l : ℕ) : msh l = (2 : ℝ) ^ (-(l : ℝ)) := by rw [msh, Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]

theorem abs_near_sub_le (n : ℕ) (x : Space d) (i : Fin d) : |near n x i - x i| ≤ Real.exp (-n) / 2 := by
  have he : (0 : ℝ) < Real.exp (-(n : ℝ)) := Real.exp_pos _
  have h1 : Real.exp (n : ℝ) * Real.exp (-(n : ℝ)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : near n x i - x i = Real.exp (-(n : ℝ)) * ((round (x i * Real.exp n) : ℤ) - x i * Real.exp n) := by
    change 1 * Real.exp (-(n : ℝ)) * _ - _ = _
    linear_combination x i * h1
  rw [h2, abs_mul, abs_of_pos he, abs_sub_comm]
  nlinarith [abs_sub_round (x i * Real.exp n)]

theorem near_mem_cbox (n : ℕ) (x : Space d) : near n x ∈ cbox x (Real.exp (-n) / 2) := fun i => abs_near_sub_le n x i

/-- the rounding of a point of a box is a mesh point of the box enlarged by one -/
theorem near_mem_mesh (n : ℕ) {R : ℝ} {x : Space d} (hx : x ∈ cbox (0 : Space d) R) : near n x ∈ Mx.mesh 1 n (cbox (0 : Space d) (R + 1)) := by
  refine ⟨fun i => ?_, fun i => round (x i * Real.exp n), fun i => rfl⟩
  have h1 := abs_near_sub_le n x i
  have h2 := hx i
  have h3 : Real.exp (-(n : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 n.cast_nonneg)
  have h4 := abs_sub_le (near n x i) (x i) ((0 : Space d) i)
  linarith

theorem le_lam (n : ℕ) : (n : ℝ) / Real.log 2 ≤ lam n := Nat.le_ceil _

theorem lam_lt (n : ℕ) : (lam n : ℝ) < n / Real.log 2 + 1 := Nat.ceil_lt_add_one (div_nonneg n.cast_nonneg (Real.log_nonneg one_le_two))

section Facts
variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {S : Setup K P} {D : ℝ → Distribution d → LSCMetric (Space d)} {Λ : Set ℝ} {A : ℝ} {n : ℕ} {z : Space d} {ω : Ω}

theorem Xf_zero (S : Setup K P) (ω : Ω) : Xf S 0 ω = S.Hfine ω := by
  have h : S.sharp ((0 : ℕ) : ℝ≥0) ω = 0 := by
    ext x
    rw [S.sharp_apply]
    simpa using S.band_self 0 x ω
  rw [Xf, h, Proofs.fineBelow_eq_addFun, neg_zero]
  change S.Hfine ω + HigherDimLQGMetric.ofCont 0 = S.Hfine ω
  rw [HigherDimLQGMetric.ofCont_zero, add_zero]

theorem Jok.mono {j j' : ℕ} (h : Jok S D Λ A n z j ω) (hj : j ≤ j') : Jok S D Λ A n z j' ω := ⟨h.1.trans hj, fun i hi => h.2 i (hj.trans hi)⟩

theorem jok_jd (h : ∃ j, Jok S D Λ A n z j ω) : Jok S D Λ A n z (Jd S D Λ A n z ω) ω := Nat.sInf_mem h

theorem jd_le {j : ℕ} (h : Jok S D Λ A n z j ω) : Jd S D Λ A n z ω ≤ j := Nat.sInf_le h

theorem er_eq (h : ∃ j, Jok S D Λ A n z j ω) : Er S D Λ A n z ω = (Jd S D Λ A n z ω : ℝ≥0∞) + dS S (Jd S D Λ A n z ω) n z ω := ite_eq_left h

/-- a finite `Er` means that `Jd` is not its default value -/
theorem exists_jok_of_er_lt_top (h : Er S D Λ A n z ω < ∞) : ∃ j, Jok S D Λ A n z j ω := by
  by_contra hc
  rw [Er, ite_eq_right hc] at h
  exact lt_irrefl _ h

/-- the form in which `Er` is used -/
theorem of_er_le {r : ℝ} (h : Er S D Λ A n z ω ≤ ENNReal.ofReal r) (hr : 0 ≤ r) : (∃ j, Jok S D Λ A n z j ω) ∧ (Jd S D Λ A n z ω : ℝ) ≤ r ∧
    ∀ i ≤ Jd S D Λ A n z ω, ∀ x ∈ cbox z (6 * Real.exp (-n)), |S.H 0 ((lam n + i : ℕ) : ℝ) x ω - Mx.Ht S n x ω| ≤ r - Jd S D Λ A n z ω := by
  have hj := exists_jok_of_er_lt_top (h.trans_lt ENNReal.ofReal_lt_top)
  rw [er_eq hj] at h
  have h1 : (Jd S D Λ A n z ω : ℝ) ≤ r := by
    have h2 := le_self_add.trans h
    rwa [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hr] at h2
  refine ⟨hj, h1, fun i hi x hx => ?_⟩
  have h3 : ENNReal.ofReal |S.H 0 ((lam n + i : ℕ) : ℝ) x ω - Mx.Ht S n x ω| ≤ dS S (Jd S D Λ A n z ω) n z ω :=
    le_iSup₂_of_le i hi (le_iSup₂_of_le x hx le_rfl)
  have h4 := (add_le_add_right h3 _).trans h
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (Nat.cast_nonneg _) (abs_nonneg _), ENNReal.ofReal_le_ofReal_iff hr] at h4
  linarith

theorem Tp_subset_Td (l : ℕ) : Tp S D Λ A n z l ω ⊆ Td S D Λ A n z l ω := fun _ hv hb => (hv hb).1

end Facts

end SubcriticalLimit.Skel
