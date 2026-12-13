import SmallParameterAllDim.G.Line.Triangle
import SmallParameterAllDim.G.Line.GaussMax
import SmallParameterAllDim.G.Line.PairingFacts
import SmallParameterAllDim.G.Chain.Euclid
import SmallParameterAllDim.F.Law
import SmallParameterAllDim.F.FaceMedian
import HigherDimLQGContinuity.Norm.Rho
import SmallParameterAllDim.G.Path.Expansion

/-!
# G Lemma 8.1 (a triangle with three variable endpoints), packet G2-P8b of PLAN-G

G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`, Lemma 8.1 (statement p. 23, proof pp. 23–25).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Lower (horiz transv)

variable {d : ℕ}

/-! ## The input still being proved (planned statement, as a named hypothesis) -/

/-- **G2-P8a `expansion81`** (G (8.1), p. 23; planned statement = `blueprint/G2.md` §8.0 (a) with PLAN-G's fixes, Layer E):
for every fixed `q ≥ 2` there are `C` and `ξ₃ > 0` such that for `ξ ∈ (0, ξ₃]`, every strong assignment `D` at `ξ` and all
`x ≠ y` in `B̄₃`, `‖ρ(x, y) - |x - y| - ξ I_xy‖_{L^q} ≤ C δ² |x - y|^{3/4}` with `δ = ξ^{2/3}`, `I = segLenPairing`. -/
def Expansion81Stmt (d : ℕ) : Prop :=
  ∀ q : ℝ, 2 ≤ q → ∃ C ξ₃ : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
    ∀ x y : Rd d, x ∈ closedBall (0 : Rd d) 3 → y ∈ closedBall (0 : Rd d) 3 → x ≠ y →
      eLpNorm (fun g => (rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y) (ENNReal.ofReal q)
          (normLGFLaw d) ≤
        ENNReal.ofReal (C * (ξ ^ (2 / 3 : ℝ)) ^ 2 * ‖x - y‖ ^ (3 / 4 : ℝ))

/-! ## Step 1: deterministic chain inequalities (G pp. 23–25) -/

namespace L81

/-- The metric error `E(p, q) = ρ(p, q) - |p - q| - ξ L(p, q)` of a metric function `ρ` against a kernel `L`. -/
def errF (ρ : Rd d × Rd d → ℝ) (L : Rd d → Rd d → ℝ) (ξ : ℝ) (p q : Rd d) : ℝ := ρ (p, q) - ‖p - q‖ - ξ * L p q

/-- The triangle defect `L(a, b) + L(b, c) - L(a, c)` of a kernel `L`. -/
def dfct (L : Rd d → Rd d → ℝ) (a b c : Rd d) : ℝ := L a b + L b c - L a c

theorem ofReal_three_le {ξ : ℝ} (hξ : 0 ≤ ξ)
    {a : ℝ≥0∞} {an bn : ℕ → ℝ≥0∞} {e₀ : ℝ} {e₁' e₂ f₁ f₂ : ℕ → ℝ} (N : ℕ)
    (ha : ENNReal.ofReal |e₀| ≤ a)
    (han : ∀ n, ENNReal.ofReal |e₁' n| + ENNReal.ofReal |e₂ n| ≤ an n)
    (hbn : ∀ n, ENNReal.ofReal |f₁ n| + ENNReal.ofReal |f₂ n| ≤ bn n) :
    ENNReal.ofReal (|e₀| + ∑ n ∈ Finset.range N, (|e₁' n| + |e₂ n|) +
        ξ * ∑ n ∈ Finset.range N, (|f₁ n| + |f₂ n|)) ≤
      a + ∑' n, an n + ENNReal.ofReal ξ * ∑' n, bn n := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hξ, ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity)]
  gcongr
  · refine (Finset.sum_le_sum fun n _ => ?_).trans (ENNReal.sum_le_tsum _)
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]; exact han n
  · refine (Finset.sum_le_sum fun n _ => ?_).trans (ENNReal.sum_le_tsum _)
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]; exact hbn n

/-- **Outward pair chain** (G p. 24, "`ρ(a, b) ≥ ρ(a₀, b₀) - Σ [ρ(a_n, a_{n+1}) + ρ(b_n, b_{n+1})]`, first for finite
chains and then by continuity"): for chains `x_n → x`, `y_n → y` whose quadrilateral Euclidean excesses sum to at most
`Λ`, `|x - y| + ξ L(x, y) - Λ - ρ(x, y)` is bounded by the metric errors of the coarse pair and of the short edges plus
`ξ` times the triangle defects. No summability is needed (the bound is in `ℝ≥0∞`). -/
theorem pair_lower {ρ : Rd d × Rd d → ℝ} (hρ : IsMetricFn ρ) (hρc : Continuous ρ) {L : Rd d → Rd d → ℝ}
    (hL : Continuous fun p : Rd d × Rd d => L p.1 p.2) {ξ Λ : ℝ} (hξ : 0 ≤ ξ)
    {x y : Rd d} {xs ys : ℕ → Rd d} (hx : Tendsto xs atTop (𝓝 x)) (hy : Tendsto ys atTop (𝓝 y))
    (hΛ : ∀ N, ∑ n ∈ Finset.range N, (‖xs n - xs (n + 1)‖ + ‖xs (n + 1) - ys (n + 1)‖ +
      ‖ys (n + 1) - ys n‖ - ‖xs n - ys n‖) ≤ Λ)
    {a : ℝ≥0∞} {an bn : ℕ → ℝ≥0∞}
    (ha : ENNReal.ofReal |errF ρ L ξ (xs 0) (ys 0)| ≤ a)
    (han : ∀ n, ENNReal.ofReal |errF ρ L ξ (xs n) (xs (n + 1))| +
      ENNReal.ofReal |errF ρ L ξ (ys (n + 1)) (ys n)| ≤ an n)
    (hbn : ∀ n, ENNReal.ofReal |dfct L (xs n) (xs (n + 1)) (ys n)| +
      ENNReal.ofReal |dfct L (xs (n + 1)) (ys (n + 1)) (ys n)| ≤ bn n) :
    ENNReal.ofReal (‖x - y‖ + ξ * L x y - Λ - ρ (x, y)) ≤ a + ∑' n, an n + ENNReal.ofReal ξ * ∑' n, bn n := by
  set Sh : ℕ → ℝ := fun n => ρ (xs n, xs (n + 1)) + ρ (ys (n + 1), ys n) with hSh
  set Nh : ℕ → ℝ := fun n => ‖xs n - xs (n + 1)‖ + ‖ys (n + 1) - ys n‖ with hNh
  set Lh : ℕ → ℝ := fun n => L (xs n) (xs (n + 1)) + L (ys (n + 1)) (ys n) with hLh
  set Es : ℕ → ℝ := fun n => errF ρ L ξ (xs n) (xs (n + 1)) + errF ρ L ξ (ys (n + 1)) (ys n) with hEs
  set Ds : ℕ → ℝ := fun n => dfct L (xs n) (xs (n + 1)) (ys n) + dfct L (xs (n + 1)) (ys (n + 1)) (ys n)
    with hDs
  have hchain : ∀ N, ρ (xs 0, ys 0) ≤ ∑ n ∈ Finset.range N, Sh n + ρ (xs N, ys N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h1 := hρ.triangle (xs N) (xs (N + 1)) (ys N)
      have h2 := hρ.triangle (xs (N + 1)) (ys (N + 1)) (ys N)
      simp only [hSh]
      linarith
  have hfin : ∀ N, ‖xs N - ys N‖ + ξ * L (xs N) (ys N) - Λ - ρ (xs N, ys N) ≤
      |errF ρ L ξ (xs 0) (ys 0)| + ∑ n ∈ Finset.range N, (|errF ρ L ξ (xs n) (xs (n + 1))| +
        |errF ρ L ξ (ys (n + 1)) (ys n)|) +
      ξ * ∑ n ∈ Finset.range N, (|dfct L (xs n) (xs (n + 1)) (ys n)| +
        |dfct L (xs (n + 1)) (ys (n + 1)) (ys n)|) := by
    intro N
    have i1 : ∑ n ∈ Finset.range N, Sh n = ∑ n ∈ Finset.range N, Nh n + ξ * ∑ n ∈ Finset.range N, Lh n +
        ∑ n ∈ Finset.range N, Es n := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hSh, hNh, hLh, hEs, errF]; ring
    have i2 : ∑ n ∈ Finset.range N, (‖xs n - xs (n + 1)‖ + ‖xs (n + 1) - ys (n + 1)‖ +
        ‖ys (n + 1) - ys n‖ - ‖xs n - ys n‖) =
        ∑ n ∈ Finset.range N, Nh n + (‖xs N - ys N‖ - ‖xs 0 - ys 0‖) := by
      rw [← Finset.sum_range_sub (fun n => ‖xs n - ys n‖), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hNh]; ring
    have i3 : ∑ n ∈ Finset.range N, Ds n =
        ∑ n ∈ Finset.range N, Lh n + (L (xs N) (ys N) - L (xs 0) (ys 0)) := by
      rw [← Finset.sum_range_sub (fun n => L (xs n) (ys n)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hDs, hLh, dfct]; ring
    have i4 : ∑ n ∈ Finset.range N, Es n ≤ ∑ n ∈ Finset.range N, (|errF ρ L ξ (xs n) (xs (n + 1))| +
        |errF ρ L ξ (ys (n + 1)) (ys n)|) :=
      Finset.sum_le_sum fun n _ => add_le_add (le_abs_self _) (le_abs_self _)
    have i5 : ξ * ∑ n ∈ Finset.range N, Ds n ≤ ξ * ∑ n ∈ Finset.range N,
        (|dfct L (xs n) (xs (n + 1)) (ys n)| + |dfct L (xs (n + 1)) (ys (n + 1)) (ys n)|) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => add_le_add (le_abs_self _) (le_abs_self _)) hξ
    have i6 : ρ (xs 0, ys 0) = ‖xs 0 - ys 0‖ + ξ * L (xs 0) (ys 0) + errF ρ L ξ (xs 0) (ys 0) := by
      simp only [errF]; ring
    have i7 := neg_abs_le (errF ρ L ξ (xs 0) (ys 0))
    have h1 := hchain N
    have h2 := hΛ N
    have h3 : ξ * ∑ n ∈ Finset.range N, Ds n = ξ * ∑ n ∈ Finset.range N, Lh n +
        ξ * L (xs N) (ys N) - ξ * L (xs 0) (ys 0) := by rw [i3]; ring
    linarith
  have hxy : Tendsto (fun N => (xs N, ys N)) atTop (𝓝 (x, y)) := hx.prodMk_nhds hy
  have hlim : Tendsto (fun N => ‖xs N - ys N‖ + ξ * L (xs N) (ys N) - Λ - ρ (xs N, ys N)) atTop
      (𝓝 (‖x - y‖ + ξ * L x y - Λ - ρ (x, y))) := by
    have h1 : Tendsto (fun N => ‖xs N - ys N‖) atTop (𝓝 ‖x - y‖) := (hx.sub hy).norm
    have h2 : Tendsto (fun N => L (xs N) (ys N)) atTop (𝓝 (L x y)) := (hL.tendsto (x, y)).comp hxy
    have h3 : Tendsto (fun N => ρ (xs N, ys N)) atTop (𝓝 (ρ (x, y))) := (hρc.tendsto (x, y)).comp hxy
    exact ((h1.add (h2.const_mul ξ)).sub_const Λ).sub h3
  refine le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp hlim) fun N => ?_
  simp only [Function.comp_apply]
  exact (ENNReal.ofReal_le_ofReal (hfin N)).trans
    (ofReal_three_le hξ N ha han hbn)

/-- **Inward pair chain** (G p. 24, "the reversed inequality with a plus sign before the sum for the inward chains"):
`ρ(x, y) - |x - y| - ξ L(x, y) - Λ` is bounded by the same three kinds of terms. -/
theorem pair_upper {ρ : Rd d × Rd d → ℝ} (hρ : IsMetricFn ρ) (hρc : Continuous ρ) {L : Rd d → Rd d → ℝ}
    (hL : Continuous fun p : Rd d × Rd d => L p.1 p.2) {ξ Λ : ℝ} (hξ : 0 ≤ ξ)
    {x y : Rd d} {xs ys : ℕ → Rd d} (hx : Tendsto xs atTop (𝓝 x)) (hy : Tendsto ys atTop (𝓝 y))
    (hΛ : ∀ N, ∑ n ∈ Finset.range N, (‖xs (n + 1) - xs n‖ + ‖xs n - ys n‖ +
      ‖ys n - ys (n + 1)‖ - ‖xs (n + 1) - ys (n + 1)‖) ≤ Λ)
    {a : ℝ≥0∞} {an bn : ℕ → ℝ≥0∞}
    (ha : ENNReal.ofReal |errF ρ L ξ (xs 0) (ys 0)| ≤ a)
    (han : ∀ n, ENNReal.ofReal |errF ρ L ξ (xs (n + 1)) (xs n)| +
      ENNReal.ofReal |errF ρ L ξ (ys n) (ys (n + 1))| ≤ an n)
    (hbn : ∀ n, ENNReal.ofReal |dfct L (xs (n + 1)) (xs n) (ys n)| +
      ENNReal.ofReal |dfct L (xs (n + 1)) (ys n) (ys (n + 1))| ≤ bn n) :
    ENNReal.ofReal (ρ (x, y) - ‖x - y‖ - ξ * L x y - Λ) ≤ a + ∑' n, an n + ENNReal.ofReal ξ * ∑' n, bn n := by
  set Sh : ℕ → ℝ := fun n => ρ (xs (n + 1), xs n) + ρ (ys n, ys (n + 1)) with hSh
  set Nh : ℕ → ℝ := fun n => ‖xs (n + 1) - xs n‖ + ‖ys n - ys (n + 1)‖ with hNh
  set Lh : ℕ → ℝ := fun n => L (xs (n + 1)) (xs n) + L (ys n) (ys (n + 1)) with hLh
  set Es : ℕ → ℝ := fun n => errF ρ L ξ (xs (n + 1)) (xs n) + errF ρ L ξ (ys n) (ys (n + 1)) with hEs
  set Ds : ℕ → ℝ := fun n => dfct L (xs (n + 1)) (xs n) (ys n) + dfct L (xs (n + 1)) (ys n) (ys (n + 1))
    with hDs
  have hchain : ∀ N, ρ (xs N, ys N) ≤ ρ (xs 0, ys 0) + ∑ n ∈ Finset.range N, Sh n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h1 := hρ.triangle (xs (N + 1)) (xs N) (ys (N + 1))
      have h2 := hρ.triangle (xs N) (ys N) (ys (N + 1))
      simp only [hSh]
      linarith
  have hfin : ∀ N, ρ (xs N, ys N) - ‖xs N - ys N‖ - ξ * L (xs N) (ys N) - Λ ≤
      |errF ρ L ξ (xs 0) (ys 0)| + ∑ n ∈ Finset.range N, (|errF ρ L ξ (xs (n + 1)) (xs n)| +
        |errF ρ L ξ (ys n) (ys (n + 1))|) +
      ξ * ∑ n ∈ Finset.range N, (|dfct L (xs (n + 1)) (xs n) (ys n)| +
        |dfct L (xs (n + 1)) (ys n) (ys (n + 1))|) := by
    intro N
    have i1 : ∑ n ∈ Finset.range N, Sh n = ∑ n ∈ Finset.range N, Nh n + ξ * ∑ n ∈ Finset.range N, Lh n +
        ∑ n ∈ Finset.range N, Es n := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hSh, hNh, hLh, hEs, errF]; ring
    have i2 : ∑ n ∈ Finset.range N, (‖xs (n + 1) - xs n‖ + ‖xs n - ys n‖ +
        ‖ys n - ys (n + 1)‖ - ‖xs (n + 1) - ys (n + 1)‖) =
        ∑ n ∈ Finset.range N, Nh n - (‖xs N - ys N‖ - ‖xs 0 - ys 0‖) := by
      rw [← Finset.sum_range_sub (fun n => ‖xs n - ys n‖), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hNh]; ring
    have i3 : ∑ n ∈ Finset.range N, Ds n =
        ∑ n ∈ Finset.range N, Lh n - (L (xs N) (ys N) - L (xs 0) (ys 0)) := by
      rw [← Finset.sum_range_sub (fun n => L (xs n) (ys n)), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hDs, hLh, dfct]; ring
    have i4 : ∑ n ∈ Finset.range N, Es n ≤ ∑ n ∈ Finset.range N, (|errF ρ L ξ (xs (n + 1)) (xs n)| +
        |errF ρ L ξ (ys n) (ys (n + 1))|) :=
      Finset.sum_le_sum fun n _ => add_le_add (le_abs_self _) (le_abs_self _)
    have i5 : ξ * ∑ n ∈ Finset.range N, Ds n ≤ ξ * ∑ n ∈ Finset.range N,
        (|dfct L (xs (n + 1)) (xs n) (ys n)| + |dfct L (xs (n + 1)) (ys n) (ys (n + 1))|) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => add_le_add (le_abs_self _) (le_abs_self _)) hξ
    have i6 : ρ (xs 0, ys 0) = ‖xs 0 - ys 0‖ + ξ * L (xs 0) (ys 0) + errF ρ L ξ (xs 0) (ys 0) := by
      simp only [errF]; ring
    have i7 := le_abs_self (errF ρ L ξ (xs 0) (ys 0))
    have h1 := hchain N
    have h2 := hΛ N
    have h3 : ξ * ∑ n ∈ Finset.range N, Ds n = ξ * ∑ n ∈ Finset.range N, Lh n -
        ξ * L (xs N) (ys N) + ξ * L (xs 0) (ys 0) := by rw [i3]; ring
    linarith
  have hxy : Tendsto (fun N => (xs N, ys N)) atTop (𝓝 (x, y)) := hx.prodMk_nhds hy
  have hlim : Tendsto (fun N => ρ (xs N, ys N) - ‖xs N - ys N‖ - ξ * L (xs N) (ys N) - Λ) atTop
      (𝓝 (ρ (x, y) - ‖x - y‖ - ξ * L x y - Λ)) := by
    have h1 : Tendsto (fun N => ‖xs N - ys N‖) atTop (𝓝 ‖x - y‖) := (hx.sub hy).norm
    have h2 : Tendsto (fun N => L (xs N) (ys N)) atTop (𝓝 (L x y)) := (hL.tendsto (x, y)).comp hxy
    have h3 : Tendsto (fun N => ρ (xs N, ys N)) atTop (𝓝 (ρ (x, y))) := (hρc.tendsto (x, y)).comp hxy
    exact ((h3.sub h1).sub (h2.const_mul ξ)).sub_const Λ
  refine le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp hlim) fun N => ?_
  simp only [Function.comp_apply]
  exact (ENNReal.ofReal_le_ofReal (hfin N)).trans
    (ofReal_three_le hξ N ha han hbn)

/-- **One step of the triple chain** (G p. 25): moving the three vertices one at a time,
`T(A', Z', B') - T(A, Z, B)` (`T(a, z, b) = L_az + L_zb - L_ab`) is a signed sum of six triangle defects, each with
one short side. -/
theorem T_step (L : Rd d → Rd d → ℝ) (A Z B A' Z' B' : Rd d) :
    (L A' Z' + L Z' B' - L A' B') - (L A Z + L Z B - L A B) =
      (dfct L A' A B - dfct L A' A Z) + (dfct L Z Z' B - dfct L A' Z Z') +
        (dfct L A' B B' - dfct L Z' B B') := by
  simp only [dfct]; ring

/-- **The triple chain** (G p. 25): for chains `A_n → a`, `Z_n → z`, `B_n → b`,
`|T(a, z, b)| ≤ |T(A₀, Z₀, B₀)| + Σ_n (the six defects of step n)`. -/
theorem T_bound {L : Rd d → Rd d → ℝ} (hL : Continuous fun p : Rd d × Rd d => L p.1 p.2)
    {a z b : Rd d} {As Zs Bs : ℕ → Rd d} (ha : Tendsto As atTop (𝓝 a)) (hz : Tendsto Zs atTop (𝓝 z))
    (hb : Tendsto Bs atTop (𝓝 b)) {t₀ : ℝ≥0∞} {wn : ℕ → ℝ≥0∞}
    (ht : ENNReal.ofReal |L (As 0) (Zs 0) + L (Zs 0) (Bs 0) - L (As 0) (Bs 0)| ≤ t₀)
    (hwn : ∀ n, ENNReal.ofReal (|dfct L (As (n + 1)) (As n) (Bs n)| + |dfct L (As (n + 1)) (As n) (Zs n)| +
      |dfct L (Zs n) (Zs (n + 1)) (Bs n)| + |dfct L (As (n + 1)) (Zs n) (Zs (n + 1))| +
      |dfct L (As (n + 1)) (Bs n) (Bs (n + 1))| + |dfct L (Zs (n + 1)) (Bs n) (Bs (n + 1))|) ≤ wn n) :
    ENNReal.ofReal |L a z + L z b - L a b| ≤ t₀ + ∑' n, wn n := by
  set T : ℕ → ℝ := fun n => L (As n) (Zs n) + L (Zs n) (Bs n) - L (As n) (Bs n) with hT
  set W : ℕ → ℝ := fun n => |dfct L (As (n + 1)) (As n) (Bs n)| + |dfct L (As (n + 1)) (As n) (Zs n)| +
      |dfct L (Zs n) (Zs (n + 1)) (Bs n)| + |dfct L (As (n + 1)) (Zs n) (Zs (n + 1))| +
      |dfct L (As (n + 1)) (Bs n) (Bs (n + 1))| + |dfct L (Zs (n + 1)) (Bs n) (Bs (n + 1))| with hW
  have hW0 : ∀ n, 0 ≤ W n := fun n => by simp only [hW]; positivity
  have hstep : ∀ n, |T (n + 1) - T n| ≤ W n := by
    intro n
    have e := T_step L (As n) (Zs n) (Bs n) (As (n + 1)) (Zs (n + 1)) (Bs (n + 1))
    simp only [hT, hW]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    have k1 := abs_sub (dfct L (As (n + 1)) (As n) (Bs n)) (dfct L (As (n + 1)) (As n) (Zs n))
    have k2 := abs_sub (dfct L (Zs n) (Zs (n + 1)) (Bs n)) (dfct L (As (n + 1)) (Zs n) (Zs (n + 1)))
    have k3 := abs_sub (dfct L (As (n + 1)) (Bs n) (Bs (n + 1))) (dfct L (Zs (n + 1)) (Bs n) (Bs (n + 1)))
    linarith
  have hfin : ∀ N, |T N| ≤ |T 0| + ∑ n ∈ Finset.range N, W n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have := abs_sub_abs_le_abs_sub (T (N + 1)) (T N)
      linarith [hstep N]
  have hcont : Tendsto T atTop (𝓝 (L a z + L z b - L a b)) := by
    have h1 : Tendsto (fun n => L (As n) (Zs n)) atTop (𝓝 (L a z)) :=
      (hL.tendsto (a, z)).comp (ha.prodMk_nhds hz)
    have h2 : Tendsto (fun n => L (Zs n) (Bs n)) atTop (𝓝 (L z b)) :=
      (hL.tendsto (z, b)).comp (hz.prodMk_nhds hb)
    have h3 : Tendsto (fun n => L (As n) (Bs n)) atTop (𝓝 (L a b)) :=
      (hL.tendsto (a, b)).comp (ha.prodMk_nhds hb)
    exact (h1.add h2).sub h3
  refine le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp hcont.abs) fun N => ?_
  simp only [Function.comp_apply]
  calc ENNReal.ofReal |T N| ≤ ENNReal.ofReal (|T 0| + ∑ n ∈ Finset.range N, W n) :=
        ENNReal.ofReal_le_ofReal (hfin N)
    _ = ENNReal.ofReal |T 0| + ∑ n ∈ Finset.range N, ENNReal.ofReal (W n) := by
        rw [ENNReal.ofReal_add (abs_nonneg _) (Finset.sum_nonneg fun n _ => hW0 n),
          ENNReal.ofReal_sum_of_nonneg fun n _ => hW0 n]
    _ ≤ t₀ + ∑' n, wn n := by
        gcongr
        exact (Finset.sum_le_sum fun n _ => hwn n).trans (ENNReal.sum_le_tsum _)

end L81

/-! ## Step 2: Euclidean geometry of the moving-endpoint chains (G pp. 23–24) -/

namespace L81

open scoped RealInnerProductSpace

/-- The point `X + c (Y - X)` of the line through `X` and `Y` (G p. 23: `a_n = a'_n + ε k_n (b'_n - a'_n)`). -/
def ext (c : ℝ) (X Y : Rd d) : Rd d := X + c • (Y - X)

/-- Rounding of the transverse coordinates at mesh `m`, keeping the longitudinal one (G p. 23: `a'_n = (t, u_n)`). -/
def rnd (m : ℝ) (x : Rd d) : Rd d := horiz x • e₁ d + Chain.roundMesh m (transv x)

theorem ext_sub_ext (s t : ℝ) (x y : Rd d) : ext s x y - ext t x y = (s - t) • (y - x) := by
  simp only [ext]; module

theorem norm_ext_sub_ext (s t : ℝ) (x y : Rd d) : ‖ext s x y - ext t x y‖ = |s - t| * ‖y - x‖ := by
  rw [ext_sub_ext, norm_smul, Real.norm_eq_abs]

theorem ext_swap (c : ℝ) (x y : Rd d) : ext c y x = ext (1 - c) x y := by
  simp only [ext]; module

theorem ext_zero (x y : Rd d) : ext 0 x y = x := by simp [ext]

theorem norm_ext_le (c : ℝ) (x y : Rd d) : ‖ext c x y‖ ≤ ‖x‖ + |c| * ‖y - x‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]

/-- Deviation of a chain point from its exact counterpart: `|ext c X Y - ext c x y| ≤ 2r` for `|c| ≤ 1/2`. -/
theorem norm_ext_dev {X Y x y : Rd d} {r c : ℝ} (hX : ‖X - x‖ ≤ r) (hY : ‖Y - y‖ ≤ r) (hc : |c| ≤ 1 / 2) :
    ‖ext c X Y - ext c x y‖ ≤ 2 * r := by
  have e : ext c X Y - ext c x y = (1 - c) • (X - x) + c • (Y - y) := by simp only [ext]; module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |1 - c| ≤ 3 / 2 := by rw [abs_le] at hc ⊢; constructor <;> linarith
  have hr : 0 ≤ r := (norm_nonneg _).trans hX
  nlinarith [abs_nonneg c, abs_nonneg (1 - c), norm_nonneg (X - x), norm_nonneg (Y - y)]

/-- Distances between perturbed points of a line: `| |P - Q| - |s - t| |y - x| | ≤ ρ₁ + ρ₂`. -/
theorem near_dist {x y P Q : Rd d} {s t ρ₁ ρ₂ : ℝ} (hP : ‖P - ext s x y‖ ≤ ρ₁) (hQ : ‖Q - ext t x y‖ ≤ ρ₂) :
    |s - t| * ‖y - x‖ - ρ₁ - ρ₂ ≤ ‖P - Q‖ ∧ ‖P - Q‖ ≤ |s - t| * ‖y - x‖ + ρ₁ + ρ₂ := by
  have e : P - Q = (P - ext s x y) - (Q - ext t x y) + (ext s x y - ext t x y) := by abel
  have h3 := norm_ext_sub_ext s t x y
  constructor
  · have : ‖ext s x y - ext t x y‖ ≤ ‖P - Q‖ + ‖P - ext s x y‖ + ‖Q - ext t x y‖ := by
      have e2 : ext s x y - ext t x y = (P - Q) - (P - ext s x y) + (Q - ext t x y) := by abel
      rw [e2]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith
  · rw [e]
    have := norm_add_le ((P - ext s x y) - (Q - ext t x y)) (ext s x y - ext t x y)
    have := norm_sub_le (P - ext s x y) (Q - ext t x y)
    linarith

/-- `‖v‖ - ⟪e, v⟫ ≤ |v - t e|² / (2t)` for a unit vector `e` and `t > 0` (G p. 23–24). -/
theorem norm_sub_inner_le {e v : Rd d} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 < t) :
    ‖v‖ - ⟪e, v⟫ ≤ ‖v - t • e‖ ^ 2 / (2 * t) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : ‖v - t • e‖ ^ 2 = ‖v‖ ^ 2 - 2 * (t * ⟪e, v⟫) + t ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, norm_smul, he, Real.norm_eq_abs, abs_of_pos ht]
    ring
  rw [h1]
  nlinarith [sq_nonneg (‖v‖ - t)]

/-- **The quadrilateral excess** (G p. 24): four points within `ρ` of the points of parameters
`s₀ < s₁ < s₂ < s₃` on the line through `x ≠ y` have
`|P₁ - P₀| + |P₂ - P₁| + |P₃ - P₂| - |P₃ - P₀| ≤ (2ρ²/|y - x|) Σ 1/(s_{j+1} - s_j)`. -/
theorem quad_excess (hd : 0 < d) {x y P₀ P₁ P₂ P₃ : Rd d} {s₀ s₁ s₂ s₃ ρ : ℝ} (hxy : x ≠ y)
    (h01 : s₀ < s₁) (h12 : s₁ < s₂) (h23 : s₂ < s₃)
    (hP₀ : ‖P₀ - ext s₀ x y‖ ≤ ρ) (hP₁ : ‖P₁ - ext s₁ x y‖ ≤ ρ) (hP₂ : ‖P₂ - ext s₂ x y‖ ≤ ρ)
    (hP₃ : ‖P₃ - ext s₃ x y‖ ≤ ρ) :
    ‖P₁ - P₀‖ + ‖P₂ - P₁‖ + ‖P₃ - P₂‖ - ‖P₃ - P₀‖ ≤
      2 * ρ ^ 2 / ‖y - x‖ * (1 / (s₁ - s₀) + 1 / (s₂ - s₁) + 1 / (s₃ - s₂)) := by
  have _ := hd
  set D := ‖y - x‖ with hDdef
  have hD : 0 < D := norm_pos_iff.2 (sub_ne_zero.2 hxy.symm)
  set e : Rd d := D⁻¹ • (y - x) with he_def
  have he : ‖e‖ = 1 := by rw [he_def, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hD, inv_mul_cancel₀ hD.ne']
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hP₀
  have one : ∀ {Pa Pb : Rd d} {sa sb : ℝ}, sa < sb → ‖Pa - ext sa x y‖ ≤ ρ → ‖Pb - ext sb x y‖ ≤ ρ →
      ‖Pb - Pa‖ - ⟪e, Pb - Pa⟫ ≤ 2 * ρ ^ 2 / D * (1 / (sb - sa)) := by
    intro Pa Pb sa sb hab ha hb
    have ht : 0 < (sb - sa) * D := mul_pos (by linarith) hD
    refine (norm_sub_inner_le he ht).trans ?_
    have e1 : ((sb - sa) * D) • e = ext sb x y - ext sa x y := by
      rw [he_def, smul_smul, mul_assoc, mul_inv_cancel₀ hD.ne', mul_one, ext_sub_ext]
    have e2 : Pb - Pa - ((sb - sa) * D) • e = (Pb - ext sb x y) - (Pa - ext sa x y) := by rw [e1]; abel
    rw [e2]
    have h3 : ‖(Pb - ext sb x y) - (Pa - ext sa x y)‖ ≤ 2 * ρ := (norm_sub_le _ _).trans (by linarith)
    have h4 : ‖(Pb - ext sb x y) - (Pa - ext sa x y)‖ ^ 2 ≤ (2 * ρ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h3 2
    have e3 : 2 * ρ ^ 2 / D * (1 / (sb - sa)) = (2 * ρ) ^ 2 / (2 * ((sb - sa) * D)) := by
      field_simp
    rw [e3]
    exact div_le_div_of_nonneg_right h4 (by positivity)
  have k1 := one h01 hP₀ hP₁
  have k2 := one h12 hP₁ hP₂
  have k3 := one h23 hP₂ hP₃
  have hsum : ⟪e, P₃ - P₀⟫ = ⟪e, P₁ - P₀⟫ + ⟪e, P₂ - P₁⟫ + ⟪e, P₃ - P₂⟫ := by
    rw [← inner_add_right, ← inner_add_right]; congr 1; abel
  have hle : ⟪e, P₃ - P₀⟫ ≤ ‖P₃ - P₀‖ := by
    have := real_inner_le_norm e (P₃ - P₀); rwa [he, one_mul] at this
  have e4 : 2 * ρ ^ 2 / D * (1 / (s₁ - s₀) + 1 / (s₂ - s₁) + 1 / (s₃ - s₂)) =
      2 * ρ ^ 2 / D * (1 / (s₁ - s₀)) + 2 * ρ ^ 2 / D * (1 / (s₂ - s₁)) +
        2 * ρ ^ 2 / D * (1 / (s₃ - s₂)) := by ring
  rw [e4]
  linarith

/-- Points of the line between two parameters lie on the segment between them. -/
theorem ext_mem_segment {x y : Rd d} {s₁ t s₂ : ℝ} (h1 : s₁ ≤ t) (h2 : t ≤ s₂) :
    ext t x y ∈ segment ℝ (ext s₁ x y) (ext s₂ x y) := by
  rcases eq_or_lt_of_le (h1.trans h2) with h | h
  · subst h
    have : t = s₁ := le_antisymm h2 h1
    subst this
    rw [segment_same]; exact mem_singleton _
  set θ := (t - s₁) / (s₂ - s₁) with hθ
  have hs : 0 < s₂ - s₁ := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hs.le
  have hθ1 : θ ≤ 1 := (div_le_one hs).2 (by linarith)
  refine ⟨1 - θ, θ, by linarith, hθ0, by ring, ?_⟩
  have hc : (1 - θ) * s₁ + θ * s₂ = t := by rw [hθ]; field_simp; ring
  calc (1 - θ) • ext s₁ x y + θ • ext s₂ x y = ext ((1 - θ) * s₁ + θ * s₂) x y := by
        simp only [ext]; module
    _ = ext t x y := by rw [hc]

/-- **Altitude of a perturbed triangle**: `dist(p, [a, c]) ≤ |p - p̂| + |a - â| + |c - ĉ|` when `p̂ ∈ [â, ĉ]`. -/
theorem infDist_le_of_near {p a c p' a' c' : Rd d} (hp' : p' ∈ segment ℝ a' c') :
    infDist p (segment ℝ a c) ≤ ‖p - p'‖ + ‖a - a'‖ + ‖c - c'‖ := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hp'
  have hq : α • a + β • c ∈ segment ℝ a c := ⟨α, β, hα, hβ, hαβ, rfl⟩
  refine (infDist_le_dist_of_mem hq).trans ?_
  rw [dist_eq_norm]
  have e : p - (α • a + β • c) = (p - (α • a' + β • c')) + (α • (a' - a) + β • (c' - c)) := by
    rw [smul_sub, smul_sub]; abel
  rw [e]
  have k1 := norm_add_le (p - (α • a' + β • c')) (α • (a' - a) + β • (c' - c))
  have k2 := norm_add_le (α • (a' - a)) (β • (c' - c))
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hα, abs_of_nonneg hβ,
    norm_sub_rev a' a, norm_sub_rev c' c] at k2
  have hα1 : α ≤ 1 := by linarith
  have hβ1 : β ≤ 1 := by linarith
  nlinarith [norm_nonneg (a - a'), norm_nonneg (c - c')]

theorem infDist_le_left (b a c : Rd d) : infDist b (segment ℝ a c) ≤ ‖b - a‖ := by
  rw [← dist_eq_norm]; exact infDist_le_dist_of_mem (left_mem_segment ℝ a c)

theorem infDist_le_right (b a c : Rd d) : infDist b (segment ℝ a c) ≤ ‖b - c‖ := by
  rw [← dist_eq_norm]; exact infDist_le_dist_of_mem (right_mem_segment ℝ a c)

/-- `|p - q| ≥ |horiz p - horiz q|`. -/
theorem abs_horiz_sub_le (hd : 0 < d) (p q : Rd d) : |horiz p - horiz q| ≤ ‖p - q‖ := by
  rw [← HigherDimLFPP.Lower.horiz_sub]
  have := abs_real_inner_le_norm (e₁ d) (p - q)
  rwa [HigherDimLFPP.Lower.norm_e₁ hd, one_mul] at this

theorem norm_rnd_sub_le {m : ℝ} (hm : 0 < m) (x : Rd d) : ‖rnd m x - x‖ ≤ √d * (m / 2) := by
  have e : rnd m x - x = Chain.roundMesh m (transv x) - transv x := by
    have hx := HigherDimLFPP.Lower.horiz_add_transv x
    calc rnd m x - x = rnd m x - (horiz x • e₁ d + transv x) := by rw [hx]
      _ = _ := by simp only [rnd]; abel
  rw [e]; exact Chain.norm_roundMesh_sub_le hm _

end L81

/-! ## Step 3: `Lq` tools, Gaussian triangle defects (G p. 24, "the count bound and Gaussian moments") -/

namespace L81

section Lq

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem eLpNorm_ofReal_eq {ε : Type*} [ENorm ε] (f : Ω → ε) {q : ℝ} (hq : 0 < q) :
    eLpNorm f (ENNReal.ofReal q) P = (∫⁻ ω, ‖f ω‖ₑ ^ q ∂P) ^ (1 / q) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le]

theorem eLpNorm_le_of_lintegral_le {ε : Type*} [ENorm ε] {f : Ω → ε} {q : ℝ} (hq : 0 < q) {B : ℝ≥0∞}
    (h : ∫⁻ ω, ‖f ω‖ₑ ^ q ∂P ≤ B ^ q) : eLpNorm f (ENNReal.ofReal q) P ≤ B := by
  rw [eLpNorm_ofReal_eq f hq]
  calc _ ≤ (B ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow h (by positivity)
    _ = B := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

theorem lintegral_le_of_eLpNorm_le {ε : Type*} [ENorm ε] {f : Ω → ε} {q : ℝ} (hq : 0 < q) {B : ℝ≥0∞}
    (h : eLpNorm f (ENNReal.ofReal q) P ≤ B) : ∫⁻ ω, ‖f ω‖ₑ ^ q ∂P ≤ B ^ q := by
  rw [eLpNorm_ofReal_eq f hq] at h
  have := ENNReal.rpow_le_rpow h hq.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] at this

/-- **`Lq` norm of a finite maximum** (`‖max_{i ∈ F} X_i‖_q ≤ |F|^{1/q} max_i ‖X_i‖_q`, G p. 24). -/
theorem eLpNorm_finset_sup_le {ι : Type*} (F : Finset ι) (X : ι → Ω → ℝ≥0∞)
    (hX : ∀ i ∈ F, AEMeasurable (X i) P) {q : ℝ} (hq : 0 < q) {B : ℝ≥0∞}
    (hB : ∀ i ∈ F, eLpNorm (X i) (ENNReal.ofReal q) P ≤ B) :
    eLpNorm (fun ω => F.sup fun i => X i ω) (ENNReal.ofReal q) P ≤ (F.card : ℝ≥0∞) ^ (1 / q) * B := by
  apply eLpNorm_le_of_lintegral_le hq
  have hpt : ∀ ω, ‖F.sup (fun i => X i ω)‖ₑ ^ q ≤ ∑ i ∈ F, X i ω ^ q := by
    intro ω
    rw [enorm_eq_self]
    rcases F.eq_empty_or_nonempty with hF | hF
    · simp [hF, ENNReal.zero_rpow_of_pos hq]
    · obtain ⟨i, hi, he⟩ := F.exists_mem_eq_sup hF (fun i => X i ω)
      rw [he]
      exact Finset.single_le_sum (f := fun i => X i ω ^ q) (fun _ _ => bot_le) hi
  calc ∫⁻ ω, ‖F.sup (fun i => X i ω)‖ₑ ^ q ∂P ≤ ∫⁻ ω, ∑ i ∈ F, X i ω ^ q ∂P := lintegral_mono hpt
    _ = ∑ i ∈ F, ∫⁻ ω, X i ω ^ q ∂P := lintegral_finsetSum' _ fun i hi => (hX i hi).pow_const q
    _ ≤ ∑ i ∈ F, B ^ q := Finset.sum_le_sum fun i hi => by
        have := lintegral_le_of_eLpNorm_le hq (hB i hi)
        simpa [enorm_eq_self] using this
    _ = ((F.card : ℝ≥0∞) ^ (1 / q) * B) ^ q := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-- **Countable Minkowski inequality** for `ℝ≥0∞`-valued functions. -/
theorem eLpNorm_tsum_le {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) P) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω => ∑' n, f n ω) (ENNReal.ofReal q) P ≤ ∑' n, eLpNorm (f n) (ENNReal.ofReal q) P := by
  have hq0 : 0 < q := by linarith
  set B := ∑' n, eLpNorm (f n) (ENNReal.ofReal q) P
  apply eLpNorm_le_of_lintegral_le hq0
  have hN : ∀ N, ∫⁻ ω, (∑ n ∈ Finset.range N, f n ω) ^ q ∂P ≤ B ^ q := by
    intro N
    have h1 : eLpNorm (∑ n ∈ Finset.range N, f n) (ENNReal.ofReal q) P ≤ B :=
      (eLpNorm_sum_le (fun n _ => (hf n).aestronglyMeasurable) (by simpa using hq)).trans
        (ENNReal.sum_le_tsum _)
    have := lintegral_le_of_eLpNorm_le hq0 h1
    simpa [enorm_eq_self, Finset.sum_apply] using this
  have hlim : ∀ ω, Tendsto (fun N => (∑ n ∈ Finset.range N, f n ω) ^ q) atTop
      (𝓝 ((∑' n, f n ω) ^ q)) :=
    fun ω => (ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.tendsto_nat_tsum _)
  calc ∫⁻ ω, ‖∑' n, f n ω‖ₑ ^ q ∂P
      = ∫⁻ ω, liminf (fun N => (∑ n ∈ Finset.range N, f n ω) ^ q) atTop ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [enorm_eq_self, (hlim ω).liminf_eq]
    _ ≤ liminf (fun N => ∫⁻ ω, (∑ n ∈ Finset.range N, f n ω) ^ q ∂P) atTop :=
        lintegral_liminf_le' fun N => by
          simpa [Finset.sum_apply] using
            (Finset.aemeasurable_sum (Finset.range N) fun n _ => hf n).pow_const q
    _ ≤ B ^ q := Filter.liminf_le_of_frequently_le' (Frequently.of_forall hN)

/-- **Minkowski for a finite sum** of `k` terms, each with `Lq` norm at most `B`. -/
theorem eLpNorm_fin_sum_le {k : ℕ} {f : Fin k → Ω → ℝ≥0∞} (hf : ∀ j, AEMeasurable (f j) P) {q : ℝ} (hq : 1 ≤ q)
    {B : ℝ≥0∞} (hB : ∀ j, eLpNorm (f j) (ENNReal.ofReal q) P ≤ B) :
    eLpNorm (fun ω => ∑ j, f j ω) (ENNReal.ofReal q) P ≤ k * B := by
  have e : (fun ω => ∑ j, f j ω) = ∑ j, f j := by funext ω; simp [Finset.sum_apply]
  rw [e]
  refine (eLpNorm_sum_le (fun j _ => (hf j).aestronglyMeasurable) (by simpa using hq)).trans ?_
  refine (Finset.sum_le_sum fun j _ => hB j).trans ?_
  simp

theorem tsum_le_geom {X : ℕ → ℝ≥0∞} {A r : ℝ} (hA : 0 ≤ A) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ n, X n ≤ ENNReal.ofReal (A * r ^ n)) : ∑' n, X n ≤ ENNReal.ofReal (A / (1 - r)) := by
  have hs : Summable fun n : ℕ => A * r ^ n := (summable_geometric_of_lt_one hr0 hr1).mul_left A
  calc ∑' n, X n ≤ ∑' n, ENNReal.ofReal (A * r ^ n) := ENNReal.tsum_le_tsum h
    _ = ENNReal.ofReal (∑' n, A * r ^ n) := (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs).symm
    _ = ENNReal.ofReal (A / (1 - r)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

end Lq

theorem measurable_finset_sup {α ι : Type*} [MeasurableSpace α] (F : Finset ι) {X : ι → α → ℝ≥0∞}
    (hX : ∀ i ∈ F, Measurable (X i)) : Measurable fun a => F.sup fun i => X i a := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sup_insert]
    exact (hX i (Finset.mem_insert_self _ _)).sup
      (ih fun j hj => hX j (Finset.mem_insert_of_mem hj))

theorem measurable_segLenPairing (x y : Rd d) : Measurable fun g : DistRd d => segLenPairing g x y :=
  measurable_const.mul (FaceMedian.measurable_segPairing x y)

theorem measurable_dfct (a b c : Rd d) : Measurable fun g : DistRd d => dfct (segLenPairing g) a b c :=
  ((measurable_segLenPairing a b).add (measurable_segLenPairing b c)).sub (measurable_segLenPairing a c)

theorem measurable_errF {D : DistRd d → ContMetric d} (hD : Measurable D) (ξ : ℝ) (x y : Rd d) :
    Measurable fun g => errF (rho D g).1 (segLenPairing g) ξ x y :=
  (((continuous_eval_const (x, y)).measurable.comp (measurable_subtype_coe.comp (measurable_rho hD))).sub
    measurable_const).sub (measurable_const.mul (measurable_segLenPairing x y))

theorem segLenPairing_self (g : DistRd d) (x : Rd d) : segLenPairing g x x = 0 := by
  simp [segLenPairing]

theorem dfct_left (g : DistRd d) (a c : Rd d) : dfct (segLenPairing g) a a c = 0 := by
  simp [dfct, segLenPairing_self]

theorem dfct_right (g : DistRd d) (a b : Rd d) : dfct (segLenPairing g) a b b = 0 := by
  simp [dfct, segLenPairing_self]

section Gauss

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Triangle defects are centred Gaussians**: on any probability space carrying a pinned LGF,
`L_ab + L_bc - L_ac` (`L = segLenPairing`, `a, b, c` pairwise distinct) is a centred Gaussian. The mollified version is
`h(φ_n) - h(ψ_n)` with `∫φ_n = ∫ψ_n` (`ψ_n` carries the mass excess on the mollified unit sphere), and it converges
a.s. by F's `segPairing_spec` and the pin. -/
theorem defect_gaussian (hd : 2 ≤ d) {h : Ω → DistRd d} (hh : IsNormalizedLGF h P)
    {a b c : Rd d} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    HasGaussianLaw (fun ω => dfct (segLenPairing (h ω)) a b c) P ∧
      ∫ ω, dfct (segLenPairing (h ω)) a b c ∂P = 0 := by
  have hW := hh.1
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hae, -⟩ := F.segPairing_spec d hd P h hh
  set m : ℝ := dist a b + dist b c - dist a c with hm_def
  set φ : ℕ → TestRd d := fun n => dist a b • FLaw.segBump n a b + dist b c • FLaw.segBump n b c with hφ
  set ψ : ℕ → TestRd d := fun n => dist a c • FLaw.segBump n a c + m • sphMol (FLaw.epsN n) 0 1 with hψ
  have hm : ∀ n, ∫ x, φ n x = ∫ x, ψ n x := by
    intro n
    simp only [hφ, hψ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add ((integrable_testOn _).const_mul _) ((integrable_testOn _).const_mul _),
      integral_add ((integrable_testOn _).const_mul _) ((integrable_testOn _).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      FLaw.integral_segBump, FLaw.integral_segBump, FLaw.integral_segBump,
      integral_sphMol hd1 (FLaw.epsN_pos n)]
    ring
  set Z : ℕ → Ω → ℝ := fun n ω => h ω (φ n) - h ω (ψ n) with hZdef
  have hG : ∀ n, HasGaussianLaw (Z n) P := fun n => hW.hasGaussianLaw_sub (hm n)
  have hc : ∀ n, P[Z n] = 0 := fun n => hW.integral_sub_eq_zero (hm n)
  have hY : ∀ᵐ ω ∂P, Tendsto (fun n => h ω (sphMol (FLaw.epsN n) 0 1)) atTop (𝓝 0) := by
    filter_upwards [hW.ae_tendsto_sphProc hd le_rfl one_pos (0 : Rd d), hh.2] with ω hω h0
    rw [sphProc_zero, h0] at hω
    refine hω.congr fun n => ?_
    rw [approxScale_zero]
    rfl
  have hZ : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (dfct (segLenPairing (h ω)) a b c)) := by
    filter_upwards [hae, hY] with ω hω hy
    have e : ∀ n, Z n ω = dist a b * (∫ z, h ω (bumpTest n z) ∂(HigherDimLFPP.Upper.segMeasure a b)) +
        dist b c * (∫ z, h ω (bumpTest n z) ∂(HigherDimLFPP.Upper.segMeasure b c)) -
        dist a c * (∫ z, h ω (bumpTest n z) ∂(HigherDimLFPP.Upper.segMeasure a c)) -
        m * h ω (sphMol (FLaw.epsN n) 0 1) := by
      intro n
      simp only [hZdef, hφ, hψ, map_add, map_smul, smul_eq_mul, FLaw.apply_segBump]
      ring
    simp_rw [e]
    have := ((((hω.2 a b hab).const_mul (dist a b)).add ((hω.2 b c hbc).const_mul (dist b c))).sub
      ((hω.2 a c hac).const_mul (dist a c))).sub (hy.const_mul m)
    simpa [dfct, segLenPairing] using this
  have hZm : AEMeasurable (fun ω => dfct (segLenPairing (h ω)) a b c) P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n => (hG n).aemeasurable) hZ
  obtain ⟨hGZ, hcZ, -⟩ := LQGMetric.CircleAvgIndep.gaussian_of_ae_tendsto hG hc hZm hZ
  exact ⟨hGZ, hcZ⟩

end Gauss

/-- **Gaussian `Lq` bound of a triangle defect from its `L²` bound** (G (5.4) with one variable):
`‖X‖_q ≤ 2σ√(q+1)` for a centred Gaussian with `‖X‖₂ ≤ σ`. Degenerate triangles give `0`. -/
theorem defect_eLpNorm_le (hd : 2 ≤ d) {a b c : Rd d} (hac : a ≠ c) {σ : ℝ} (hσ : 0 ≤ σ)
    (h2 : eLpNorm (fun g => dfct (segLenPairing g) a b c) 2 (normLGFLaw d) ≤ ENNReal.ofReal σ) {p : ℝ}
    (hp : 1 ≤ p) :
    eLpNorm (fun g => dfct (segLenPairing g) a b c) (ENNReal.ofReal p) (normLGFLaw d) ≤
      ENNReal.ofReal (2 * σ * Real.sqrt (p + 1)) := by
  by_cases hab : a = b
  · subst hab
    have e : (fun g : DistRd d => dfct (segLenPairing g) a a c) = 0 := by funext g; exact dfct_left g a c
    rw [e, eLpNorm_zero]; exact bot_le
  by_cases hbc : b = c
  · subst hbc
    have e : (fun g : DistRd d => dfct (segLenPairing g) a b b) = 0 := by funext g; exact dfct_right g a b
    rw [e, eLpNorm_zero]; exact bot_le
  obtain ⟨hP, hh, -⟩ := normLGFLaw_spec d hd
  set X : DistRd d → ℝ := fun g => dfct (segLenPairing g) a b c with hX
  obtain ⟨hG, h0⟩ := defect_gaussian hd hh hab hbc hac
  have hLaw := GaussianLQG.hasLaw_of_hasGaussianLaw hG h0
  have hmem : MemLp X 2 (normLGFLaw d) := hG.memLp_two
  have hVar : Var[X; normLGFLaw d] ≤ σ ^ 2 := by
    refine (variance_le_expectation_sq hmem.aestronglyMeasurable).trans ?_
    rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top] at h2
    have h3 := (ENNReal.ofReal_le_ofReal_iff hσ).1 h2
    simp only [ENNReal.toReal_ofNat] at h3
    rw [Real.rpow_inv_le_iff_of_pos (integral_nonneg fun _ => by positivity) hσ two_pos] at h3
    have e : ∫ g, ‖X g‖ ^ (2 : ℝ) ∂(normLGFLaw d) = ∫ g, (X ^ 2) g ∂(normLGFLaw d) := by
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      simp [Real.norm_eq_abs, sq_abs]
    rw [e, Real.rpow_two] at h3
    exact h3
  have key := eLpNorm_iSup_abs_gaussian_le_card (ι := Unit) (Z := fun _ => X)
    (v := fun _ => (Var[X; normLGFLaw d]).toNNReal) (fun _ => hLaw) hσ
    (fun _ => by rw [Real.coe_toNNReal _ (variance_nonneg _ _)]; exact hVar) hp
  have e1 : (fun g => ⨆ _ : Unit, |X g|) = fun g => ‖X g‖ := by
    funext g; rw [ciSup_const, Real.norm_eq_abs]
  rw [e1, eLpNorm_norm] at key
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have hl : Real.log (2 * (Fintype.card Unit : ℝ)) ≤ 1 := by
    simp only [Fintype.card_unit, Nat.cast_one, mul_one]
    exact (Real.log_two_lt_d9).le.trans (by norm_num)
  gcongr

end L81

/-! ## Step 4: family bounds and the concrete chains -/

namespace L81

/-- **Metric errors over a finite family** (G p. 24, "The `Lq` maximum bound by `N_n^{1/q}`, together with (8.1)"):
the maximum over `F` of a sum of `k` metric errors of pairs in `B̄₃` of length at most `r`. -/
theorem err_family_le {D : DistRd d → ContMetric d} (hD : Measurable D) {ξ q r : ℝ} (hq : 1 ≤ q) {B : ℝ≥0∞}
    (hE : ∀ x y : Rd d, ‖x‖ ≤ 3 → ‖y‖ ≤ 3 → ‖x - y‖ ≤ r →
      eLpNorm (fun g => errF (rho D g).1 (segLenPairing g) ξ x y) (ENNReal.ofReal q) (normLGFLaw d) ≤ B)
    {ι : Type*} (F : Finset ι) {k : ℕ} (e : ι → Fin k → Rd d × Rd d)
    (hF : ∀ i ∈ F, ∀ j, ‖(e i j).1‖ ≤ 3 ∧ ‖(e i j).2‖ ≤ 3 ∧ ‖(e i j).1 - (e i j).2‖ ≤ r) :
    eLpNorm (fun g => F.sup fun i => ∑ j, ‖errF (rho D g).1 (segLenPairing g) ξ (e i j).1 (e i j).2‖ₑ)
      (ENNReal.ofReal q) (normLGFLaw d) ≤ (F.card : ℝ≥0∞) ^ (1 / q) * (k * B) := by
  refine eLpNorm_finset_sup_le F _ (fun i _ => ?_) (by linarith) fun i hi => ?_
  · exact (Finset.measurable_sum _ fun j _ => (measurable_errF hD ξ _ _).enorm).aemeasurable
  · refine eLpNorm_fin_sum_le (fun j => (measurable_errF hD ξ _ _).enorm.aemeasurable) hq fun j => ?_
    obtain ⟨h1, h2, h3⟩ := hF i hi j
    rw [eLpNorm_enorm]; exact hE _ _ h1 h2 h3

/-- **Triangle defects over a finite family** (G p. 24, "The count bound and Gaussian moments"): the maximum over `F`
of a sum of `k` defects of triangles in `B̄₃` with chord in `[s₀, s₁]` and altitude at most `H`. -/
theorem dfct_family_le (hd : 2 ≤ d) {C₅ : ℝ} (hC₅ : 0 ≤ C₅)
    (hT : ∀ a b c : Rd d, ‖a‖ ≤ 3 → ‖b‖ ≤ 3 → ‖c‖ ≤ 3 → a ≠ c →
      eLpNorm (fun g => dfct (segLenPairing g) a b c) 2 (normLGFLaw d) ≤
        ENNReal.ofReal (C₅ * Real.sqrt (‖a - c‖ * infDist b (segment ℝ a c)) +
          C₅ * infDist b (segment ℝ a c) * Real.sqrt (Real.log (Real.exp 1 + 1 / ‖a - c‖))))
    {q s₀ s₁ H : ℝ} (hq : 1 ≤ q) (hs₀ : 0 < s₀) (hH : 0 ≤ H)
    {ι : Type*} (F : Finset ι) {k : ℕ} (t : ι → Fin k → Rd d × Rd d × Rd d)
    (hF : ∀ i ∈ F, ∀ j, ‖(t i j).1‖ ≤ 3 ∧ ‖(t i j).2.1‖ ≤ 3 ∧ ‖(t i j).2.2‖ ≤ 3 ∧
      s₀ ≤ ‖(t i j).1 - (t i j).2.2‖ ∧ ‖(t i j).1 - (t i j).2.2‖ ≤ s₁ ∧
      infDist (t i j).2.1 (segment ℝ (t i j).1 (t i j).2.2) ≤ H) :
    eLpNorm (fun g => F.sup fun i => ∑ j, ‖dfct (segLenPairing g) (t i j).1 (t i j).2.1 (t i j).2.2‖ₑ)
      (ENNReal.ofReal q) (normLGFLaw d) ≤
      (F.card : ℝ≥0∞) ^ (1 / q) * (k * ENNReal.ofReal (2 * (C₅ * Real.sqrt (s₁ * H) +
        C₅ * H * Real.sqrt (Real.log (Real.exp 1 + 1 / s₀))) * Real.sqrt (q + 1))) := by
  refine eLpNorm_finset_sup_le F _ (fun i _ => ?_) (by linarith) fun i hi => ?_
  · exact (Finset.measurable_sum _ fun j _ => (measurable_dfct _ _ _).enorm).aemeasurable
  · refine eLpNorm_fin_sum_le (fun j => (measurable_dfct _ _ _).enorm.aemeasurable) hq fun j => ?_
    obtain ⟨ha, hb, hc, hs0, hs1, hHi⟩ := hF i hi j
    rw [eLpNorm_enorm]
    have hac : (t i j).1 ≠ (t i j).2.2 := by
      intro h; rw [h, sub_self, norm_zero] at hs0; linarith
    have hpos : 0 < ‖(t i j).1 - (t i j).2.2‖ := hs₀.trans_le hs0
    refine defect_eLpNorm_le hd hac (by positivity)
      ((hT _ _ _ ha hb hc hac).trans (ENNReal.ofReal_le_ofReal ?_)) hq
    have hI0 : 0 ≤ infDist (t i j).2.1 (segment ℝ (t i j).1 (t i j).2.2) := infDist_nonneg
    have hlog : Real.log (Real.exp 1 + 1 / ‖(t i j).1 - (t i j).2.2‖) ≤ Real.log (Real.exp 1 + 1 / s₀) :=
      Real.log_le_log (by positivity) (by gcongr)
    have k1 : Real.sqrt (‖(t i j).1 - (t i j).2.2‖ * infDist (t i j).2.1 (segment ℝ (t i j).1 (t i j).2.2)) ≤
        Real.sqrt (s₁ * H) := Real.sqrt_le_sqrt (mul_le_mul hs1 hHi hI0 (hpos.le.trans hs1))
    have k2 : infDist (t i j).2.1 (segment ℝ (t i j).1 (t i j).2.2) *
        Real.sqrt (Real.log (Real.exp 1 + 1 / ‖(t i j).1 - (t i j).2.2‖)) ≤
        H * Real.sqrt (Real.log (Real.exp 1 + 1 / s₀)) :=
      mul_le_mul hHi (Real.sqrt_le_sqrt hlog) (Real.sqrt_nonneg _) hH
    have k3 := mul_le_mul_of_nonneg_left k1 hC₅
    have k4 := mul_le_mul_of_nonneg_left k2 hC₅
    rw [mul_assoc C₅ (infDist _ _), mul_assoc C₅ H]
    linarith

/-- `k_n = κ 2^{-n}` (G p. 23). -/
abbrev kk (κ : ℝ) (n : ℕ) : ℝ := Chain.chainLen κ n

/-- The transverse mesh `R k_n^{3/4}` at level `n` (G p. 23, `β = 3/4`). -/
abbrev mm (κ R : ℝ) (n : ℕ) : ℝ := Chain.chainMesh (3 / 4) κ R n

/-- The level-`n` chain point `a_n = a'_n + σ k_n (b'_n - a'_n)` of the pair `(x, y)` (G p. 23; `σ = -1`: outward,
`σ = 1`: inward); the other endpoint is `chP κ R σ n y x`. -/
def chP (κ R σ : ℝ) (n : ℕ) (x y : Rd d) : Rd d := ext (σ * kk κ n) (rnd (mm κ R n) x) (rnd (mm κ R n) y)

/-- The standing hypotheses on one pair `(x, y)` of Lemma 8.1 and on the chain parameters. -/
structure PairHyp (κ τ R : ℝ) (x y : Rd d) : Prop where
  hd : 0 < d
  κpos : 0 < κ
  κle : κ ≤ 1 / 8
  dκ : √(d : ℝ) * κ ^ (3 / 4 : ℝ) ≤ 1
  τpos : 0 < τ
  τle : τ ≤ 1
  Rpos : 0 < R
  Rle : R ≤ τ / 100
  D1 : τ / 2 ≤ ‖y - x‖
  D2 : ‖y - x‖ ≤ 2 * τ
  hx : ‖x‖ ≤ 3 / 2
  hy : ‖y‖ ≤ 3 / 2

namespace PairHyp

variable {κ τ R : ℝ} {x y : Rd d}

theorem symm (H : PairHyp κ τ R x y) : PairHyp κ τ R y x where
  hd := H.hd
  κpos := H.κpos
  κle := H.κle
  dκ := H.dκ
  τpos := H.τpos
  τle := H.τle
  Rpos := H.Rpos
  Rle := H.Rle
  D1 := by rw [norm_sub_rev]; exact H.D1
  D2 := by rw [norm_sub_rev]; exact H.D2
  hx := H.hy
  hy := H.hx

theorem kk_pos (H : PairHyp κ τ R x y) (n : ℕ) : 0 < kk κ n := Chain.chainLen_pos H.κpos n

theorem kk_le (H : PairHyp κ τ R x y) (n : ℕ) : kk κ n ≤ 1 / 8 :=
  (Chain.chainLen_le H.κpos.le n).trans H.κle

theorem kk_succ (n : ℕ) : kk κ (n + 1) = kk κ n / 2 := Chain.chainLen_succ κ n

theorem mm_pos (H : PairHyp κ τ R x y) (n : ℕ) : 0 < mm κ R n := Chain.chainMesh_pos H.κpos H.Rpos n

/-- The deviation `ρ_n = √d R k_n^{3/4}` is at most `R`. -/
theorem dev_le (H : PairHyp κ τ R x y) (n : ℕ) : √(d : ℝ) * mm κ R n ≤ R := by
  have h1 : kk κ n ^ (3 / 4 : ℝ) ≤ κ ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (Chain.chainLen_nonneg H.κpos.le n) (Chain.chainLen_le H.κpos.le n) (by norm_num)
  have h2 : √(d : ℝ) * kk κ n ^ (3 / 4 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans H.dκ
  have : √(d : ℝ) * mm κ R n = R * (√(d : ℝ) * kk κ n ^ (3 / 4 : ℝ)) := by
    simp only [mm, Chain.chainMesh]; ring
  rw [this]
  nlinarith [H.Rpos]

theorem dev_succ_le (H : PairHyp κ τ R x y) (n : ℕ) : √(d : ℝ) * mm κ R (n + 1) ≤ √(d : ℝ) * mm κ R n :=
  mul_le_mul_of_nonneg_left (Chain.chainMesh_succ_le H.κpos.le H.Rpos.le (by norm_num) n) (Real.sqrt_nonneg _)

/-- Rounding deviation `|rnd x - x| ≤ ρ_n / 2`. -/
theorem rnd_dev (H : PairHyp κ τ R x y) (n : ℕ) (w : Rd d) :
    ‖rnd (mm κ R n) w - w‖ ≤ √(d : ℝ) * mm κ R n / 2 := by
  have := norm_rnd_sub_le (H.mm_pos n) w
  linarith

/-- **Deviation of a chain point**: `|chP n x y - ext (σ k_n) x y| ≤ ρ_n` (G p. 23, "Each approximant is within
`C R k_n^β` of its extension or contraction along this chord"). -/
theorem chP_dev (H : PairHyp κ τ R x y) {σ : ℝ} (hσ : |σ| ≤ 1) (n : ℕ) :
    ‖chP κ R σ n x y - ext (σ * kk κ n) x y‖ ≤ √(d : ℝ) * mm κ R n := by
  have hc : |σ * kk κ n| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (H.kk_pos n)]
    have := H.kk_le n
    nlinarith [abs_nonneg σ, H.kk_pos n]
  have := norm_ext_dev (H.rnd_dev n x) (H.rnd_dev n y) hc
  simp only [chP]
  linarith

theorem chP_dev' (H : PairHyp κ τ R x y) {σ : ℝ} (hσ : |σ| ≤ 1) (n : ℕ) :
    ‖chP κ R σ n y x - ext (1 - σ * kk κ n) x y‖ ≤ √(d : ℝ) * mm κ R n := by
  rw [← ext_swap]; exact H.symm.chP_dev hσ n

theorem norm_chP_le (H : PairHyp κ τ R x y) {σ : ℝ} (hσ : |σ| ≤ 1) (n : ℕ) : ‖chP κ R σ n x y‖ ≤ 3 := by
  have h1 := H.chP_dev hσ n
  have h2 := norm_ext_le (σ * kk κ n) x y
  have h3 : |σ * kk κ n| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (H.kk_pos n)]
    have := H.kk_le n
    nlinarith [abs_nonneg σ, H.kk_pos n]
  have h4 : |σ * kk κ n| * ‖y - x‖ ≤ 1 / 8 * (2 * τ) :=
    mul_le_mul h3 H.D2 (norm_nonneg _) (by norm_num)
  have h5 := H.dev_le n
  have h6 : ‖chP κ R σ n x y‖ ≤ ‖chP κ R σ n x y - ext (σ * kk κ n) x y‖ + ‖ext (σ * kk κ n) x y‖ := by
    have := norm_add_le (chP κ R σ n x y - ext (σ * kk κ n) x y) (ext (σ * kk κ n) x y)
    rwa [sub_add_cancel] at this
  have := H.hx; have := H.τle; have := H.Rle
  linarith

/-- **Short edges** (G p. 23, "the short edges have length at most `C τ k_n^β`"):
`|chP n - chP (n+1)| ≤ (2 + 2√d) τ k_n^{3/4}`. -/
theorem chP_edge (H : PairHyp κ τ R x y) {σ : ℝ} (hσ : |σ| ≤ 1) (n : ℕ) :
    ‖chP κ R σ n x y - chP κ R σ (n + 1) x y‖ ≤ (2 + 2 * √(d : ℝ)) * τ * kk κ n ^ (3 / 4 : ℝ) := by
  have h := (near_dist (H.chP_dev hσ n) (H.chP_dev hσ (n + 1))).2
  have hk := kk_succ (κ := κ) n
  have hkn := H.kk_pos n
  have hs : |σ * kk κ n - σ * kk κ (n + 1)| ≤ kk κ n := by
    rw [hk, show σ * kk κ n - σ * (kk κ n / 2) = σ * (kk κ n / 2) by ring, abs_mul,
      abs_of_pos (by positivity : 0 < kk κ n / 2)]
    nlinarith [abs_nonneg σ]
  have h1 : |σ * kk κ n - σ * kk κ (n + 1)| * ‖y - x‖ ≤ kk κ n * (2 * τ) :=
    mul_le_mul hs H.D2 (norm_nonneg _) hkn.le
  have h2 := H.dev_succ_le n
  have hk34 : kk κ n ≤ kk κ n ^ (3 / 4 : ℝ) :=
    Chain.chainLen_le_rpow H.κpos.le (H.κle.trans (by norm_num)) (by norm_num) n
  have hm : √(d : ℝ) * mm κ R n = √(d : ℝ) * R * kk κ n ^ (3 / 4 : ℝ) := by
    simp only [mm, Chain.chainMesh]; ring
  have hR : √(d : ℝ) * R * kk κ n ^ (3 / 4 : ℝ) ≤ √(d : ℝ) * τ * kk κ n ^ (3 / 4 : ℝ) := by
    have := H.Rle; have := H.τpos
    have : 0 ≤ √(d : ℝ) * kk κ n ^ (3 / 4 : ℝ) := by positivity
    nlinarith
  have hτ := H.τpos
  nlinarith

theorem tendsto_kk (_hκ : 0 ≤ κ) : Tendsto (fun n => kk κ n) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul κ
  rw [mul_zero] at h
  exact h

theorem tendsto_dev (H : PairHyp κ τ R x y) :
    Tendsto (fun n => √(d : ℝ) * mm κ R n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => kk κ n ^ (3 / 4 : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_kk H.κpos.le).rpow_const (p := (3 / 4 : ℝ)) (Or.inr (by norm_num))
    rwa [Real.zero_rpow (by norm_num)] at this
  have := (h1.const_mul R).const_mul (√(d : ℝ))
  simp only [mul_zero] at this
  refine this.congr fun n => ?_
  simp only [mm, Chain.chainMesh]

/-- The chains converge to their targets (G p. 23, "All approximants converge to their targets"). -/
theorem tendsto_chP (H : PairHyp κ τ R x y) {σ : ℝ} (hσ : |σ| ≤ 1) :
    Tendsto (fun n => chP κ R σ n x y) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun n => √(d : ℝ) * mm κ R n + kk κ n * ‖y - x‖) atTop (𝓝 0) := by
    have := H.tendsto_dev.add ((tendsto_kk H.κpos.le).mul_const ‖y - x‖)
    simpa using this
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
  have h1 := H.chP_dev hσ n
  have h2 : ‖ext (σ * kk κ n) x y - x‖ ≤ kk κ n * ‖y - x‖ := by
    have : ext (σ * kk κ n) x y - x = (σ * kk κ n) • (y - x) := by simp only [ext]; abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (H.kk_pos n)]
    have k := mul_le_mul_of_nonneg_right hσ (H.kk_pos n).le
    rw [one_mul] at k
    exact mul_le_mul_of_nonneg_right k (norm_nonneg _)
  calc ‖chP κ R σ n x y - x‖ ≤ ‖chP κ R σ n x y - ext (σ * kk κ n) x y‖ + ‖ext (σ * kk κ n) x y - x‖ := by
        have := norm_add_le (chP κ R σ n x y - ext (σ * kk κ n) x y) (ext (σ * kk κ n) x y - x)
        rwa [sub_add_sub_cancel] at this
    _ ≤ _ := add_le_add h1 h2

end PairHyp

end L81

namespace L81

/-- A pair for the metric-error maxima: both points in `B̄₃`, length at most `r`. -/
def EOK (r : ℝ) (e : Rd d × Rd d) : Prop := ‖e.1‖ ≤ 3 ∧ ‖e.2‖ ≤ 3 ∧ ‖e.1 - e.2‖ ≤ r

/-- A triangle `(a, b, c)` for the defect maxima: in `B̄₃`, chord `|a - c| ∈ [s₀, s₁]`, altitude `dist(b, [a, c]) ≤ H`. -/
def DOK (s₀ s₁ H : ℝ) (t : Rd d × Rd d × Rd d) : Prop :=
  ‖t.1‖ ≤ 3 ∧ ‖t.2.1‖ ≤ 3 ∧ ‖t.2.2‖ ≤ 3 ∧ s₀ ≤ ‖t.1 - t.2.2‖ ∧ ‖t.1 - t.2.2‖ ≤ s₁ ∧
    infDist t.2.1 (segment ℝ t.1 t.2.2) ≤ H

namespace PairHyp

variable {κ τ R : ℝ} {x y : Rd d}

/-- Chords of perturbed points of the line `x y` with parameter gap in `[3/4, 5/4]` lie in `[τ/8, 3τ]`. -/
theorem chord_bounds (H : PairHyp κ τ R x y) {P Q : Rd d} {s t ρ₁ ρ₂ : ℝ} (hP : ‖P - ext s x y‖ ≤ ρ₁)
    (hQ : ‖Q - ext t x y‖ ≤ ρ₂) (hρ₁ : ρ₁ ≤ R) (hρ₂ : ρ₂ ≤ R) (h1 : 3 / 4 ≤ |s - t|) (h2 : |s - t| ≤ 5 / 4) :
    τ / 8 ≤ ‖P - Q‖ ∧ ‖P - Q‖ ≤ 3 * τ := by
  obtain ⟨k1, k2⟩ := near_dist hP hQ
  have := H.D1; have := H.D2; have := H.Rle; have := H.τpos
  constructor
  · have : 3 / 4 * (τ / 2) ≤ |s - t| * ‖y - x‖ := mul_le_mul h1 H.D1 (by positivity) (abs_nonneg _)
    linarith
  · have : |s - t| * ‖y - x‖ ≤ 5 / 4 * (2 * τ) := mul_le_mul h2 H.D2 (norm_nonneg _) (by norm_num)
    linarith

/-- The altitude of a perturbed triangle whose middle parameter lies between the outer ones. -/
theorem alt_bound {P M Q : Rd d} {s₁ t s₂ ρ₁ ρ₂ ρ₃ : ℝ} (hP : ‖P - ext s₁ x y‖ ≤ ρ₁)
    (hM : ‖M - ext t x y‖ ≤ ρ₂) (hQ : ‖Q - ext s₂ x y‖ ≤ ρ₃) (h1 : s₁ ≤ t) (h2 : t ≤ s₂) :
    infDist M (segment ℝ P Q) ≤ ρ₂ + ρ₁ + ρ₃ :=
  (infDist_le_of_near (ext_mem_segment h1 h2)).trans (by linarith)

/-- The Euclidean algebra of the excess: `(2ρ_n²/D) S ≤ 24 d (R²/τ) k_n^{1/2}` when `S ≤ 6/k_n`, `D ≥ τ/2`. -/
theorem excess_alg (H : PairHyp κ τ R x y) (n : ℕ) {S : ℝ} (hS : S ≤ 6 / kk κ n) (hS0 : 0 ≤ S) :
    2 * (√(d : ℝ) * mm κ R n) ^ 2 / ‖y - x‖ * S ≤ 24 * d * (R ^ 2 / τ) * kk κ n ^ (1 / 2 : ℝ) := by
  have hk := H.kk_pos n
  have hτ := H.τpos
  have hD : 0 < ‖y - x‖ := by linarith [H.D1]
  have hρ2 : (√(d : ℝ) * mm κ R n) ^ 2 = d * R ^ 2 * (kk κ n ^ (1 / 2 : ℝ) * kk κ n) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp only [mm, Chain.chainMesh]
    rw [mul_pow, Chain.rpow_sq_eq hk, show (2 * (3 / 4 : ℝ) - 1) = 1 / 2 by norm_num]
    ring
  rw [hρ2]
  have hk12 : 0 ≤ kk κ n ^ (1 / 2 : ℝ) := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have e1 : d * R ^ 2 * (kk κ n ^ (1 / 2 : ℝ) * kk κ n) * S ≤ 6 * (d * R ^ 2 * kk κ n ^ (1 / 2 : ℝ)) := by
    have : kk κ n * S ≤ 6 := by rwa [le_div_iff₀ hk, mul_comm] at hS
    have h0 : 0 ≤ d * R ^ 2 * kk κ n ^ (1 / 2 : ℝ) := by positivity
    nlinarith
  have e2 : 2 / ‖y - x‖ ≤ 4 / τ := by
    rw [div_le_div_iff₀ hD hτ]; linarith [H.D1]
  have h0 : 0 ≤ d * R ^ 2 * (kk κ n ^ (1 / 2 : ℝ) * kk κ n) * S := by positivity
  calc 2 * (d * R ^ 2 * (kk κ n ^ (1 / 2 : ℝ) * kk κ n)) / ‖y - x‖ * S
      = 2 / ‖y - x‖ * (d * R ^ 2 * (kk κ n ^ (1 / 2 : ℝ) * kk κ n) * S) := by ring
    _ ≤ 4 / τ * (6 * (d * R ^ 2 * kk κ n ^ (1 / 2 : ℝ))) :=
        mul_le_mul e2 e1 h0 (by positivity)
    _ = 24 * d * (R ^ 2 / τ) * kk κ n ^ (1 / 2 : ℝ) := by ring

theorem kk_succ_lt (H : PairHyp κ τ R x y) (n : ℕ) : kk κ (n + 1) < kk κ n := by
  rw [kk_succ]; linarith [H.kk_pos n]

/-- **The outward chain at level `n`** (G p. 24; `σ = -1`): the two metric-error pairs, the two triangle defects and
the quadrilateral excess `|a_n - a_{n+1}| + |a_{n+1} - b_{n+1}| + |b_{n+1} - b_n| - |a_n - b_n|`. -/
theorem out_facts (H : PairHyp κ τ R x y) (n : ℕ) :
    EOK ((2 + 2 * √(d : ℝ)) * τ * kk κ n ^ (3 / 4 : ℝ)) (chP κ R (-1) n x y, chP κ R (-1) (n + 1) x y) ∧
    EOK ((2 + 2 * √(d : ℝ)) * τ * kk κ n ^ (3 / 4 : ℝ)) (chP κ R (-1) (n + 1) y x, chP κ R (-1) n y x) ∧
    DOK (τ / 8) (3 * τ) (3 * (√(d : ℝ) * mm κ R n))
      (chP κ R (-1) n x y, chP κ R (-1) (n + 1) x y, chP κ R (-1) n y x) ∧
    DOK (τ / 8) (3 * τ) (3 * (√(d : ℝ) * mm κ R n))
      (chP κ R (-1) (n + 1) x y, chP κ R (-1) (n + 1) y x, chP κ R (-1) n y x) ∧
    ‖chP κ R (-1) n x y - chP κ R (-1) (n + 1) x y‖ + ‖chP κ R (-1) (n + 1) x y - chP κ R (-1) (n + 1) y x‖ +
      ‖chP κ R (-1) (n + 1) y x - chP κ R (-1) n y x‖ - ‖chP κ R (-1) n x y - chP κ R (-1) n y x‖ ≤
      24 * d * (R ^ 2 / τ) * kk κ n ^ (1 / 2 : ℝ) := by
  have hσ : |(-1 : ℝ)| ≤ 1 := by norm_num
  have hk := H.kk_pos n
  have hk1 := H.kk_le n
  have hks := kk_succ (κ := κ) n
  set ρ := √(d : ℝ) * mm κ R n with hρ
  have hρR : ρ ≤ R := H.dev_le n
  have hρ0 : 0 ≤ ρ := mul_nonneg (Real.sqrt_nonneg _) (H.mm_pos n).le
  have hP₀ := H.chP_dev hσ n
  have hP₁ := (H.chP_dev hσ (n + 1)).trans (H.dev_succ_le n)
  have hQ₁ := (H.chP_dev' hσ (n + 1)).trans (H.dev_succ_le n)
  have hQ₀ := H.chP_dev' hσ n
  have nP₀ := H.norm_chP_le hσ n
  have nP₁ := H.norm_chP_le hσ (n + 1)
  have nQ₀ := H.symm.norm_chP_le hσ n
  have nQ₁ := H.symm.norm_chP_le hσ (n + 1)
  refine ⟨⟨nP₀, nP₁, H.chP_edge hσ n⟩, ⟨nQ₁, nQ₀, ?_⟩, ⟨nP₀, nP₁, nQ₀, ?_⟩, ⟨nP₁, nQ₁, nQ₀, ?_⟩, ?_⟩
  · rw [norm_sub_rev]; exact H.symm.chP_edge hσ n
  · obtain ⟨c1, c2⟩ := H.chord_bounds hP₀ hQ₀ hρR hρR
      (le_abs.2 (Or.inr (by linarith))) (abs_le.2 ⟨by linarith, by linarith⟩)
    refine ⟨c1, c2, ?_⟩
    have := alt_bound hP₀ hP₁ hQ₀ (by linarith) (by linarith)
    linarith
  · obtain ⟨c1, c2⟩ := H.chord_bounds hP₁ hQ₀ hρR hρR
      (le_abs.2 (Or.inr (by linarith))) (abs_le.2 ⟨by linarith, by linarith⟩)
    refine ⟨c1, c2, ?_⟩
    have := alt_bound hP₁ hQ₁ hQ₀ (by linarith) (by linarith)
    linarith
  · have hxy : x ≠ y := by intro h; have := H.D1; rw [h, sub_self, norm_zero] at this; linarith [H.τpos]
    have key := quad_excess H.hd hxy (s₀ := -1 * kk κ n) (s₁ := -1 * kk κ (n + 1))
      (s₂ := 1 - -1 * kk κ (n + 1)) (s₃ := 1 - -1 * kk κ n) (by linarith) (by linarith) (by linarith)
      hP₀ hP₁ hQ₁ hQ₀
    have hS : 1 / (-1 * kk κ (n + 1) - -1 * kk κ n) + 1 / (1 - -1 * kk κ (n + 1) - -1 * kk κ (n + 1)) +
        1 / (1 - -1 * kk κ n - (1 - -1 * kk κ (n + 1))) ≤ 6 / kk κ n := by
      rw [hks]
      have e1 : 1 / (-1 * (kk κ n / 2) - -1 * kk κ n) = 2 / kk κ n := by
        rw [show -1 * (kk κ n / 2) - -1 * kk κ n = kk κ n / 2 by ring, one_div_div]
      have e2 : 1 / (1 - -1 * kk κ n - (1 - -1 * (kk κ n / 2))) = 2 / kk κ n := by
        rw [show 1 - -1 * kk κ n - (1 - -1 * (kk κ n / 2)) = kk κ n / 2 by ring, one_div_div]
      have e3 : 1 / (1 - -1 * (kk κ n / 2) - -1 * (kk κ n / 2)) ≤ 2 / kk κ n := by
        rw [div_le_div_iff₀ (by linarith) hk]; nlinarith
      rw [e1, e2]
      have : 2 / kk κ n + 2 / kk κ n + 2 / kk κ n = 6 / kk κ n := by ring
      linarith
    have hS0 : 0 ≤ 1 / (-1 * kk κ (n + 1) - -1 * kk κ n) + 1 / (1 - -1 * kk κ (n + 1) - -1 * kk κ (n + 1)) +
        1 / (1 - -1 * kk κ n - (1 - -1 * kk κ (n + 1))) := by
      have := H.kk_succ_lt n
      have h1 : 0 < -1 * kk κ (n + 1) - -1 * kk κ n := by linarith
      have h2 : 0 < 1 - -1 * kk κ (n + 1) - -1 * kk κ (n + 1) := by linarith [H.kk_pos (n + 1)]
      have h3 : 0 < 1 - -1 * kk κ n - (1 - -1 * kk κ (n + 1)) := by linarith
      positivity
    have := H.excess_alg n hS hS0
    have r1 := norm_sub_rev (chP κ R (-1) n x y) (chP κ R (-1) (n + 1) x y)
    have r2 := norm_sub_rev (chP κ R (-1) (n + 1) x y) (chP κ R (-1) (n + 1) y x)
    have r3 := norm_sub_rev (chP κ R (-1) (n + 1) y x) (chP κ R (-1) n y x)
    have r4 := norm_sub_rev (chP κ R (-1) n x y) (chP κ R (-1) n y x)
    linarith

/-- **The inward chain at level `n`** (G p. 24; `σ = 1`): the two metric-error pairs, the two triangle defects and the
quadrilateral excess `|a_{n+1} - a_n| + |a_n - b_n| + |b_n - b_{n+1}| - |a_{n+1} - b_{n+1}|`. -/
theorem in_facts (H : PairHyp κ τ R x y) (n : ℕ) :
    EOK ((2 + 2 * √(d : ℝ)) * τ * kk κ n ^ (3 / 4 : ℝ)) (chP κ R 1 (n + 1) x y, chP κ R 1 n x y) ∧
    EOK ((2 + 2 * √(d : ℝ)) * τ * kk κ n ^ (3 / 4 : ℝ)) (chP κ R 1 n y x, chP κ R 1 (n + 1) y x) ∧
    DOK (τ / 8) (3 * τ) (3 * (√(d : ℝ) * mm κ R n))
      (chP κ R 1 (n + 1) x y, chP κ R 1 n x y, chP κ R 1 n y x) ∧
    DOK (τ / 8) (3 * τ) (3 * (√(d : ℝ) * mm κ R n))
      (chP κ R 1 (n + 1) x y, chP κ R 1 n y x, chP κ R 1 (n + 1) y x) ∧
    ‖chP κ R 1 (n + 1) x y - chP κ R 1 n x y‖ + ‖chP κ R 1 n x y - chP κ R 1 n y x‖ +
      ‖chP κ R 1 n y x - chP κ R 1 (n + 1) y x‖ - ‖chP κ R 1 (n + 1) x y - chP κ R 1 (n + 1) y x‖ ≤
      24 * d * (R ^ 2 / τ) * kk κ n ^ (1 / 2 : ℝ) := by
  have hσ : |(1 : ℝ)| ≤ 1 := by norm_num
  have hk := H.kk_pos n
  have hk1 := H.kk_le n
  have hks := kk_succ (κ := κ) n
  set ρ := √(d : ℝ) * mm κ R n with hρ
  have hρR : ρ ≤ R := H.dev_le n
  have hρ0 : 0 ≤ ρ := mul_nonneg (Real.sqrt_nonneg _) (H.mm_pos n).le
  have hP₀ := H.chP_dev hσ n
  have hP₁ := (H.chP_dev hσ (n + 1)).trans (H.dev_succ_le n)
  have hQ₁ := (H.chP_dev' hσ (n + 1)).trans (H.dev_succ_le n)
  have hQ₀ := H.chP_dev' hσ n
  have nP₀ := H.norm_chP_le hσ n
  have nP₁ := H.norm_chP_le hσ (n + 1)
  have nQ₀ := H.symm.norm_chP_le hσ n
  have nQ₁ := H.symm.norm_chP_le hσ (n + 1)
  refine ⟨⟨nP₁, nP₀, ?_⟩, ⟨nQ₀, nQ₁, H.symm.chP_edge hσ n⟩, ⟨nP₁, nP₀, nQ₀, ?_⟩, ⟨nP₁, nQ₀, nQ₁, ?_⟩, ?_⟩
  · rw [norm_sub_rev]; exact H.chP_edge hσ n
  · obtain ⟨c1, c2⟩ := H.chord_bounds hP₁ hQ₀ hρR hρR
      (le_abs.2 (Or.inr (by linarith))) (abs_le.2 ⟨by linarith, by linarith⟩)
    refine ⟨c1, c2, ?_⟩
    have := alt_bound hP₁ hP₀ hQ₀ (by linarith) (by linarith)
    linarith
  · obtain ⟨c1, c2⟩ := H.chord_bounds hP₁ hQ₁ hρR hρR
      (le_abs.2 (Or.inr (by linarith))) (abs_le.2 ⟨by linarith, by linarith⟩)
    refine ⟨c1, c2, ?_⟩
    have := alt_bound hP₁ hQ₀ hQ₁ (by linarith) (by linarith)
    linarith
  · have hxy : x ≠ y := by intro h; have := H.D1; rw [h, sub_self, norm_zero] at this; linarith [H.τpos]
    have key := quad_excess H.hd hxy (s₀ := 1 * kk κ (n + 1)) (s₁ := 1 * kk κ n)
      (s₂ := 1 - 1 * kk κ n) (s₃ := 1 - 1 * kk κ (n + 1)) (by linarith) (by linarith) (by linarith)
      hP₁ hP₀ hQ₀ hQ₁
    have hS : 1 / (1 * kk κ n - 1 * kk κ (n + 1)) + 1 / (1 - 1 * kk κ n - 1 * kk κ n) +
        1 / (1 - 1 * kk κ (n + 1) - (1 - 1 * kk κ n)) ≤ 6 / kk κ n := by
      rw [hks]
      have e1 : 1 / (1 * kk κ n - 1 * (kk κ n / 2)) = 2 / kk κ n := by
        rw [show 1 * kk κ n - 1 * (kk κ n / 2) = kk κ n / 2 by ring, one_div_div]
      have e2 : 1 / (1 - 1 * (kk κ n / 2) - (1 - 1 * kk κ n)) = 2 / kk κ n := by
        rw [show 1 - 1 * (kk κ n / 2) - (1 - 1 * kk κ n) = kk κ n / 2 by ring, one_div_div]
      have e3 : 1 / (1 - 1 * kk κ n - 1 * kk κ n) ≤ 2 / kk κ n := by
        rw [div_le_div_iff₀ (by linarith) hk]; nlinarith
      rw [e1, e2]
      have : 2 / kk κ n + 2 / kk κ n + 2 / kk κ n = 6 / kk κ n := by ring
      linarith
    have hS0 : 0 ≤ 1 / (1 * kk κ n - 1 * kk κ (n + 1)) + 1 / (1 - 1 * kk κ n - 1 * kk κ n) +
        1 / (1 - 1 * kk κ (n + 1) - (1 - 1 * kk κ n)) := by
      have := H.kk_succ_lt n
      have h1 : 0 < 1 * kk κ n - 1 * kk κ (n + 1) := by linarith
      have h2 : 0 < 1 - 1 * kk κ n - 1 * kk κ n := by linarith
      have h3 : 0 < 1 - 1 * kk κ (n + 1) - (1 - 1 * kk κ n) := by linarith
      positivity
    have := H.excess_alg n hS hS0
    have r1 := norm_sub_rev (chP κ R 1 (n + 1) x y) (chP κ R 1 n x y)
    have r2 := norm_sub_rev (chP κ R 1 n x y) (chP κ R 1 n y x)
    have r3 := norm_sub_rev (chP κ R 1 n y x) (chP κ R 1 (n + 1) y x)
    have r4 := norm_sub_rev (chP κ R 1 (n + 1) x y) (chP κ R 1 (n + 1) y x)
    linarith

/-- The coarse metric-error pair `(a₀, b₀)`: in `B̄₃` with length at most `3τ`. -/
theorem init_facts (H : PairHyp κ τ R x y) {σ : ℝ} (hσ : |σ| ≤ 1) :
    EOK (3 * τ) (chP κ R σ 0 x y, chP κ R σ 0 y x) := by
  refine ⟨H.norm_chP_le hσ 0, H.symm.norm_chP_le hσ 0, ?_⟩
  have hk := H.kk_pos 0
  have hk1 := H.kk_le 0
  have h := (H.chord_bounds (H.chP_dev hσ 0) (H.chP_dev' hσ 0) (H.dev_le 0) (H.dev_le 0) ?_ ?_).2
  · exact h
  · have : |σ * kk κ 0| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos hk]; nlinarith [abs_nonneg σ]
    rw [abs_le] at this
    exact le_abs.2 (Or.inr (by linarith))
  · have : |σ * kk κ 0| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos hk]; nlinarith [abs_nonneg σ]
    rw [abs_le] at this ⊢; constructor <;> linarith

/-- **Summed excess** (G p. 24, "Summing these identities bounds the total deterministic loss by `C(R²/τ)κ^{2β-1}`"):
`Σ_{n<N} 24 d (R²/τ) k_n^{1/2} ≤ 96 d (R²/τ) √κ`. -/
theorem sum_excess_le (H : PairHyp κ τ R x y) (N : ℕ) :
    ∑ n ∈ Finset.range N, 24 * d * (R ^ 2 / τ) * kk κ n ^ (1 / 2 : ℝ) ≤
      96 * d * (R ^ 2 / τ) * κ ^ (1 / 2 : ℝ) := by
  rw [← Finset.mul_sum]
  have h1 := Chain.sum_chainLen_rpow_le H.κpos.le (γ := (1 / 2 : ℝ)) (by norm_num) N
  have h2 : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 4 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
  have h3 : κ ^ (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ≤ 4 * κ ^ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ κ ^ (1 / 2 : ℝ) := Real.rpow_nonneg H.κpos.le _
    nlinarith
  have h0 : 0 ≤ 24 * (d : ℝ) * (R ^ 2 / τ) := by
    have := H.τpos
    exact mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) this.le)
  calc 24 * (d : ℝ) * (R ^ 2 / τ) * ∑ n ∈ Finset.range N, kk κ n ^ (1 / 2 : ℝ)
      ≤ 24 * d * (R ^ 2 / τ) * (4 * κ ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left (h1.trans h3) h0
    _ = 96 * d * (R ^ 2 / τ) * κ ^ (1 / 2 : ℝ) := by ring

end PairHyp

end L81

/-! ## Step 5: admissible triples, the triple chain, lattice nodes and counts (G pp. 24–25) -/

namespace L81

open HigherDimLFPP.Lower in
/-- The admissible triples of Lemma 8.1: `a = (s, u)`, `z = (s + τ/2, w)`, `b = (s + τ, v)`, `|u|, |w|, |v| ≤ Kδ`,
`|v - u| ≤ τ`, `|w - (u + v)/2| ≤ 2R`. -/
def Adm (Kδ τ s R : ℝ) (a z b : Rd d) : Prop :=
  horiz a = s ∧ horiz z = s + τ / 2 ∧ horiz b = s + τ ∧ ‖transv a‖ ≤ Kδ ∧ ‖transv z‖ ≤ Kδ ∧ ‖transv b‖ ≤ Kδ ∧
    ‖transv b - transv a‖ ≤ τ ∧ ‖transv z - (1 / 2 : ℝ) • (transv a + transv b)‖ ≤ 2 * R

/-- The three pairs of an admissible triple satisfy `PairHyp`, and `z` is within `2R` of the midpoint of `[a, b]`. -/
structure TriHyp (κ τ R : ℝ) (a z b : Rd d) : Prop where
  az : PairHyp κ τ R a z
  zb : PairHyp κ τ R z b
  ab : PairHyp κ τ R a b
  mid : ‖z - ext (1 / 2) a b‖ ≤ 2 * R

open HigherDimLFPP.Lower in
theorem Adm.triHyp {Kδ τ s R κ : ℝ} {a z b : Rd d} (hA : Adm Kδ τ s R a z b) (hd : 0 < d) (hκ : 0 < κ)
    (hκ8 : κ ≤ 1 / 8) (hdκ : √(d : ℝ) * κ ^ (3 / 4 : ℝ) ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1 - τ) (hR : 0 < R) (hRτ : R ≤ τ / 100) (hKδ : Kδ ≤ 1 / 2) : TriHyp κ τ R a z b := by
  obtain ⟨ha, hz, hb, hua, huz, hub, hvu, hw⟩ := hA
  have nrm : ∀ w : Rd d, 0 ≤ horiz w → horiz w ≤ 1 → ‖transv w‖ ≤ Kδ → ‖w‖ ≤ 3 / 2 := by
    intro w h0 h1 h2
    have := Chain.norm_le_abs_horiz_add hd w
    rw [abs_of_nonneg h0] at this
    linarith
  have hna : ‖a‖ ≤ 3 / 2 := nrm a (by rw [ha]; exact hs0) (by rw [ha]; linarith) hua
  have hnz : ‖z‖ ≤ 3 / 2 := nrm z (by rw [hz]; linarith) (by rw [hz]; linarith) huz
  have hnb : ‖b‖ ≤ 3 / 2 := nrm b (by rw [hb]; linarith) (by rw [hb]; linarith) hub
  have up : ∀ x y : Rd d, ‖y - x‖ ≤ |horiz y - horiz x| + ‖transv y - transv x‖ := by
    intro x y
    have := Chain.norm_le_abs_horiz_add hd (y - x)
    rwa [horiz_sub, transv_sub] at this
  have tz_a : ‖transv z - transv a‖ ≤ 2 * R + τ / 2 := by
    have e : transv z - transv a = (transv z - (1 / 2 : ℝ) • (transv a + transv b)) +
        (1 / 2 : ℝ) • (transv b - transv a) := by module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have tb_z : ‖transv b - transv z‖ ≤ 2 * R + τ / 2 := by
    have e : transv b - transv z = -(transv z - (1 / 2 : ℝ) • (transv a + transv b)) +
        (1 / 2 : ℝ) • (transv b - transv a) := by module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have mk : ∀ x y : Rd d, ‖x‖ ≤ 3 / 2 → ‖y‖ ≤ 3 / 2 → τ / 2 ≤ |horiz y - horiz x| →
      |horiz y - horiz x| ≤ τ → ‖transv y - transv x‖ ≤ τ → PairHyp κ τ R x y := by
    intro x y hx hy h1 h2 h3
    exact { hd := hd, κpos := hκ, κle := hκ8, dκ := hdκ, τpos := hτ, τle := hτ1, Rpos := hR, Rle := hRτ,
            D1 := h1.trans (abs_horiz_sub_le hd y x), D2 := (up x y).trans (by linarith), hx := hx, hy := hy }
  refine ⟨mk a z hna hnz ?_ ?_ (by linarith), mk z b hnz hnb ?_ ?_ (by linarith),
    mk a b hna hnb ?_ ?_ hvu, ?_⟩
  · rw [hz, ha, show s + τ / 2 - s = τ / 2 by ring, abs_of_pos (by linarith)]
  · rw [hz, ha, show s + τ / 2 - s = τ / 2 by ring, abs_of_pos (by linarith)]; linarith
  · rw [hz, hb, show s + τ - (s + τ / 2) = τ / 2 by ring, abs_of_pos (by linarith)]
  · rw [hz, hb, show s + τ - (s + τ / 2) = τ / 2 by ring, abs_of_pos (by linarith)]; linarith
  · rw [hb, ha, show s + τ - s = τ by ring, abs_of_pos hτ]; linarith
  · rw [hb, ha, show s + τ - s = τ by ring, abs_of_pos hτ]
  · have h1 := Chain.norm_le_abs_horiz_add hd (z - ext (1 / 2) a b)
    have e1 : horiz (z - ext (1 / 2) a b) = 0 := by
      simp only [ext, horiz_sub, horiz_add, horiz_smul, ha, hz, hb]; ring
    have e2 : transv (z - ext (1 / 2) a b) = transv z - (1 / 2 : ℝ) • (transv a + transv b) := by
      simp only [ext, transv_sub, transv_add, transv_smul]; module
    rw [e1, e2, abs_zero, zero_add] at h1
    linarith

/-- The rounded triple at level `n`. -/
def trip (κ R : ℝ) (n : ℕ) (a z b : Rd d) : Fin 3 → Rd d :=
  ![rnd (mm κ R n) a, rnd (mm κ R n) z, rnd (mm κ R n) b]

/-- Lattice nodes at longitudinal position `c` and mesh `m`, transverse integer coordinates in `[-M, M]`. -/
def NS (c : ℝ) (M : ℕ) (m : ℝ) : Finset (Rd d) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(M : ℤ)) M).image
    (fun j => c • e₁ d + WithLp.toLp 2 (fun i => m * (j i : ℝ)))

theorem card_NS_le (c : ℝ) (M : ℕ) (m : ℝ) : ((NS (d := d) c M m).card : ℝ) ≤ (2 * M + 1) ^ d := by
  unfold NS
  refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  have : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
  rw [this]; push_cast; rfl

open HigherDimLFPP.Lower in
theorem rnd_mem_NS {m : ℝ} (hm : 0 < m) {M : ℕ} {x : Rd d} {B : ℝ} (hx : ‖transv x‖ ≤ B)
    (hB : B / m + 1 / 2 ≤ M) : rnd m x ∈ NS (horiz x) M m := by
  unfold NS
  rw [Finset.mem_image]
  refine ⟨fun i => round (transv x i / m), ?_, rfl⟩
  rw [Fintype.mem_piFinset]
  intro i
  have hxi : |transv x i| ≤ B := by
    have := PiLp.norm_apply_le (transv x) i
    rw [Real.norm_eq_abs] at this
    linarith
  have hy : |transv x i / m| ≤ B / m := by
    rw [abs_div, abs_of_pos hm]; exact div_le_div_of_nonneg_right hxi hm.le
  have hr := abs_sub_round (transv x i / m)
  have hround : |(round (transv x i / m) : ℝ)| ≤ (M : ℝ) := by
    have := abs_sub_abs_le_abs_sub (round (transv x i / m) : ℝ) (transv x i / m)
    rw [abs_sub_comm] at hr
    linarith
  rw [abs_le] at hround
  simp only [Finset.mem_Icc]
  constructor
  · have : (-(M : ℝ)) ≤ (round (transv x i / m) : ℝ) := hround.1
    exact_mod_cast this
  · exact_mod_cast hround.2

/-- The lattice nodes of the three rounded points at level `n`. -/
def NS3 (κ R Kδ τ s : ℝ) (n : ℕ) : Finset (Fin 3 → Rd d) :=
  Fintype.piFinset fun j : Fin 3 => NS (![s, s + τ / 2, s + τ] j) (⌈Kδ / mm κ R n⌉₊ + 1) (mm κ R n)

theorem card_NS3_le (κ R Kδ τ s : ℝ) (n : ℕ) :
    ((NS3 (d := d) κ R Kδ τ s n).card : ℝ) ≤ ((2 * (⌈Kδ / mm κ R n⌉₊ + 1 : ℕ) + 1 : ℝ) ^ d) ^ 3 := by
  unfold NS3
  rw [Fintype.card_piFinset, Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) (fun j _ => card_NS_le _ _ _)).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem trip_mem {κ R Kδ τ s : ℝ} {a z b : Rd d} (hA : Adm Kδ τ s R a z b) (hκ : 0 < κ) (hR : 0 < R)
    (n : ℕ) : trip κ R n a z b ∈ NS3 κ R Kδ τ s n := by
  obtain ⟨ha, hz, hb, hua, huz, hub, -, -⟩ := hA
  have hm : 0 < mm κ R n := Chain.chainMesh_pos hκ hR n
  have hB : Kδ / mm κ R n + 1 / 2 ≤ ((⌈Kδ / mm κ R n⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    have := Nat.le_ceil (Kδ / mm κ R n)
    linarith
  unfold NS3 trip
  rw [Fintype.mem_piFinset]
  intro j
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [← ha]; exact rnd_mem_NS hm hua hB
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one]
    rw [← hz]; exact rnd_mem_NS hm huz hB
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    rw [← hb]; exact rnd_mem_NS hm hub hB

end L81

/-! ## Step 6: the families of pairs and triangles, indexed by rounded data -/

namespace L81

namespace PairHyp

variable {κ τ R : ℝ} {x y : Rd d}

theorem chord_near (H : PairHyp κ τ R x y) {X Y : Rd d} (hX : ‖X - x‖ ≤ R) (hY : ‖Y - y‖ ≤ R) :
    τ / 8 ≤ ‖X - Y‖ ∧ ‖X - Y‖ ≤ 3 * τ := by
  have e1 : x - y = (X - Y) - (X - x) + (Y - y) := by abel
  have e2 : X - Y = (x - y) + (X - x) - (Y - y) := by abel
  have k1 : ‖x - y‖ ≤ ‖X - Y‖ + ‖X - x‖ + ‖Y - y‖ := by
    rw [e1]; exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have k2 : ‖X - Y‖ ≤ ‖x - y‖ + ‖X - x‖ + ‖Y - y‖ := by
    rw [e2]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h1 := H.D1; have h2 := H.D2; have := H.Rle; have := H.τpos
  rw [norm_sub_rev] at h1 h2
  constructor <;> linarith

theorem norm_rnd_le (H : PairHyp κ τ R x y) (n : ℕ) : ‖rnd (mm κ R n) x‖ ≤ 3 := by
  have h1 := H.rnd_dev n x
  have h2 := H.dev_le n
  have h3 : ‖rnd (mm κ R n) x‖ ≤ ‖rnd (mm κ R n) x - x‖ + ‖x‖ := by
    have := norm_add_le (rnd (mm κ R n) x - x) x; rwa [sub_add_cancel] at this
  have := H.hx; have := H.Rle; have := H.τle
  linarith

theorem rnd_near (H : PairHyp κ τ R x y) (n : ℕ) (w : Rd d) : ‖rnd (mm κ R n) w - w‖ ≤ R := by
  have h1 := H.rnd_dev n w
  have h2 := H.dev_le n
  have h3 : 0 ≤ √(d : ℝ) * mm κ R n := mul_nonneg (Real.sqrt_nonneg _) (H.mm_pos n).le
  linarith

/-- Two rounded points of the same target at consecutive levels are within `ρ_n`. -/
theorem rnd_step (H : PairHyp κ τ R x y) (n : ℕ) (w : Rd d) :
    ‖rnd (mm κ R n) w - rnd (mm κ R (n + 1)) w‖ ≤ √(d : ℝ) * mm κ R n := by
  have h1 := H.rnd_dev n w
  have h2 := (H.rnd_dev (n + 1) w)
  have h3 := H.dev_succ_le n
  have e : rnd (mm κ R n) w - rnd (mm κ R (n + 1)) w =
      (rnd (mm κ R n) w - w) - (rnd (mm κ R (n + 1)) w - w) := by abel
  rw [e]
  exact (norm_sub_le _ _).trans (by linarith)

end PairHyp

/-- The standing parameter hypotheses of the proof. -/
structure Par (κ τ R Kδ s : ℝ) : Prop where
  hd : 0 < d
  κpos : 0 < κ
  κle : κ ≤ 1 / 8
  dκ : √(d : ℝ) * κ ^ (3 / 4 : ℝ) ≤ 1
  τpos : 0 < τ
  τle : τ ≤ 1
  s0 : 0 ≤ s
  s1 : s ≤ 1 - τ
  Rpos : 0 < R
  Rle : R ≤ τ / 100
  Kδ0 : 0 ≤ Kδ
  Kδ1 : Kδ ≤ 1 / 2

theorem Par.tri {κ τ R Kδ s : ℝ} (P : Par (d := d) κ τ R Kδ s) {a z b : Rd d} (hA : Adm Kδ τ s R a z b) :
    TriHyp κ τ R a z b :=
  hA.triHyp P.hd P.κpos P.κle P.dκ P.τpos P.τle P.s0 P.s1 P.Rpos P.Rle P.Kδ1

/-- The six triangle defects of one step of the triple chain (G p. 25), see `T_step`. -/
theorem T_facts {κ τ R : ℝ} {a z b : Rd d} (H : TriHyp κ τ R a z b) (n : ℕ) :
    let A := rnd (mm κ R n) a; let Z := rnd (mm κ R n) z; let B := rnd (mm κ R n) b
    let A' := rnd (mm κ R (n + 1)) a; let Z' := rnd (mm κ R (n + 1)) z; let B' := rnd (mm κ R (n + 1)) b
    DOK (τ / 8) (3 * τ) (3 * (√(d : ℝ) * mm κ R n)) (A', A, B) ∧
    DOK (τ / 8) (3 * τ) (3 * (√(d : ℝ) * mm κ R n)) (A', A, Z) ∧
    DOK (τ / 8) (3 * τ) (3 * (√(d : ℝ) * mm κ R n)) (Z, Z', B) ∧
    DOK (τ / 8) (3 * τ) (3 * (√(d : ℝ) * mm κ R n)) (A', Z, Z') ∧
    DOK (τ / 8) (3 * τ) (3 * (√(d : ℝ) * mm κ R n)) (A', B, B') ∧
    DOK (τ / 8) (3 * τ) (3 * (√(d : ℝ) * mm κ R n)) (Z', B, B') := by
  intro A Z B A' Z' B'
  have nA := H.az.norm_rnd_le n; have nZ := H.zb.norm_rnd_le n; have nB := H.ab.symm.norm_rnd_le n
  have nA' := H.az.norm_rnd_le (n + 1); have nZ' := H.zb.norm_rnd_le (n + 1)
  have nB' := H.ab.symm.norm_rnd_le (n + 1)
  have dA := H.az.rnd_near n a; have dZ := H.az.rnd_near n z; have dB := H.az.rnd_near n b
  have dA' := H.az.rnd_near (n + 1) a; have dZ' := H.az.rnd_near (n + 1) z
  have dB' := H.az.rnd_near (n + 1) b
  have sA := H.az.rnd_step n a; have sZ := H.az.rnd_step n z; have sB := H.az.rnd_step n b
  have hρ : 0 ≤ √(d : ℝ) * mm κ R n := mul_nonneg (Real.sqrt_nonneg _) (H.az.mm_pos n).le
  have c1 := H.ab.chord_near dA' dB; have c2 := H.az.chord_near dA' dZ; have c3 := H.zb.chord_near dZ dB
  have c4 := H.az.chord_near dA' dZ'; have c5 := H.ab.chord_near dA' dB'; have c6 := H.zb.chord_near dZ' dB'
  have i1 : infDist A (segment ℝ A' B) ≤ 3 * (√(d : ℝ) * mm κ R n) := by
    have := infDist_le_left A A' B; linarith
  have i2 : infDist A (segment ℝ A' Z) ≤ 3 * (√(d : ℝ) * mm κ R n) := by
    have := infDist_le_left A A' Z; linarith
  have i3 : infDist Z' (segment ℝ Z B) ≤ 3 * (√(d : ℝ) * mm κ R n) := by
    have := infDist_le_left Z' Z B; rw [norm_sub_rev] at this; linarith
  have i4 : infDist Z (segment ℝ A' Z') ≤ 3 * (√(d : ℝ) * mm κ R n) := by
    have := infDist_le_right Z A' Z'; linarith
  have i5 : infDist B (segment ℝ A' B') ≤ 3 * (√(d : ℝ) * mm κ R n) := by
    have := infDist_le_right B A' B'; linarith
  have i6 : infDist B (segment ℝ Z' B') ≤ 3 * (√(d : ℝ) * mm κ R n) := by
    have := infDist_le_right B Z' B'; linarith
  exact ⟨⟨nA', nA, nB, c1.1, c1.2, i1⟩, ⟨nA', nA, nZ, c2.1, c2.2, i2⟩, ⟨nZ, nZ', nB, c3.1, c3.2, i3⟩,
    ⟨nA', nZ, nZ', c4.1, c4.2, i4⟩, ⟨nA', nB, nB', c5.1, c5.2, i5⟩, ⟨nZ', nB, nB', c6.1, c6.2, i6⟩⟩

/-- The coarse triple `T(a₀, z₀, b₀)` (G p. 25, "rounding increases the altitude only by `C R κ^β`"). -/
theorem T_init_facts {κ τ R : ℝ} {a z b : Rd d} (H : TriHyp κ τ R a z b) :
    DOK (τ / 8) (3 * τ) (4 * R) (rnd (mm κ R 0) a, rnd (mm κ R 0) z, rnd (mm κ R 0) b) := by
  have nA := H.az.norm_rnd_le 0; have nZ := H.zb.norm_rnd_le 0; have nB := H.ab.symm.norm_rnd_le 0
  have dA := H.az.rnd_dev 0 a; have dZ := H.az.rnd_dev 0 z; have dB := H.az.rnd_dev 0 b
  have hρ := H.az.dev_le 0
  have c1 := H.ab.chord_near (H.az.rnd_near 0 a) (H.az.rnd_near 0 b)
  refine ⟨nA, nZ, nB, c1.1, c1.2, ?_⟩
  have hseg : ext (1 / 2) a b ∈ segment ℝ (ext 0 a b) (ext 1 a b) := ext_mem_segment (by norm_num) (by norm_num)
  rw [ext_zero, show ext 1 a b = b by simp [ext]] at hseg
  have k := infDist_le_of_near (p := rnd (mm κ R 0) z) (a := rnd (mm κ R 0) a) (c := rnd (mm κ R 0) b) hseg
  have k2 : ‖rnd (mm κ R 0) z - ext (1 / 2) a b‖ ≤ ‖rnd (mm κ R 0) z - z‖ + ‖z - ext (1 / 2) a b‖ := by
    have := norm_add_le (rnd (mm κ R 0) z - z) (z - ext (1 / 2) a b); rwa [sub_add_sub_cancel] at this
  have := H.mid
  have := H.az.Rpos
  show infDist (rnd (mm κ R 0) z) (segment ℝ (rnd (mm κ R 0) a) (rnd (mm κ R 0) b)) ≤ 4 * R
  linarith

/-! ### The families (functions of the rounded data `i = (level-n triple, level-(n+1) triple)`) -/

/-- Metric-error pairs of the outward chain of the pair `(jx, jy)` (G p. 24). -/
def eOut (κ : ℝ) (n : ℕ) (jx jy : Fin 3) (i : (Fin 3 → Rd d) × (Fin 3 → Rd d)) : Fin 2 → Rd d × Rd d :=
  ![(ext (-1 * kk κ n) (i.1 jx) (i.1 jy), ext (-1 * kk κ (n + 1)) (i.2 jx) (i.2 jy)),
    (ext (-1 * kk κ (n + 1)) (i.2 jy) (i.2 jx), ext (-1 * kk κ n) (i.1 jy) (i.1 jx))]

/-- Triangle defects of the outward chain of the pair `(jx, jy)`. -/
def dOut (κ : ℝ) (n : ℕ) (jx jy : Fin 3) (i : (Fin 3 → Rd d) × (Fin 3 → Rd d)) :
    Fin 2 → Rd d × Rd d × Rd d :=
  ![(ext (-1 * kk κ n) (i.1 jx) (i.1 jy), ext (-1 * kk κ (n + 1)) (i.2 jx) (i.2 jy),
      ext (-1 * kk κ n) (i.1 jy) (i.1 jx)),
    (ext (-1 * kk κ (n + 1)) (i.2 jx) (i.2 jy), ext (-1 * kk κ (n + 1)) (i.2 jy) (i.2 jx),
      ext (-1 * kk κ n) (i.1 jy) (i.1 jx))]

/-- Metric-error pairs of the inward chain of the pair `(jx, jy)`. -/
def eIn (κ : ℝ) (n : ℕ) (jx jy : Fin 3) (i : (Fin 3 → Rd d) × (Fin 3 → Rd d)) : Fin 2 → Rd d × Rd d :=
  ![(ext (1 * kk κ (n + 1)) (i.2 jx) (i.2 jy), ext (1 * kk κ n) (i.1 jx) (i.1 jy)),
    (ext (1 * kk κ n) (i.1 jy) (i.1 jx), ext (1 * kk κ (n + 1)) (i.2 jy) (i.2 jx))]

/-- Triangle defects of the inward chain of the pair `(jx, jy)`. -/
def dIn (κ : ℝ) (n : ℕ) (jx jy : Fin 3) (i : (Fin 3 → Rd d) × (Fin 3 → Rd d)) :
    Fin 2 → Rd d × Rd d × Rd d :=
  ![(ext (1 * kk κ (n + 1)) (i.2 jx) (i.2 jy), ext (1 * kk κ n) (i.1 jx) (i.1 jy),
      ext (1 * kk κ n) (i.1 jy) (i.1 jx)),
    (ext (1 * kk κ (n + 1)) (i.2 jx) (i.2 jy), ext (1 * kk κ n) (i.1 jy) (i.1 jx),
      ext (1 * kk κ (n + 1)) (i.2 jy) (i.2 jx))]

/-- The six defects of one step of the triple chain. -/
def tFam (i : (Fin 3 → Rd d) × (Fin 3 → Rd d)) : Fin 6 → Rd d × Rd d × Rd d :=
  ![(i.2 0, i.1 0, i.1 2), (i.2 0, i.1 0, i.1 1), (i.1 1, i.2 1, i.1 2), (i.2 0, i.1 1, i.2 1),
    (i.2 0, i.1 2, i.2 2), (i.2 1, i.1 2, i.2 2)]

/-- The coarse metric-error pair of the pair `(jx, jy)` with sign `σ`. -/
def eInit (κ σ : ℝ) (jx jy : Fin 3) (i : Fin 3 → Rd d) : Fin 1 → Rd d × Rd d :=
  ![(ext (σ * kk κ 0) (i jx) (i jy), ext (σ * kk κ 0) (i jy) (i jx))]

/-- The coarse triple. -/
def tInit (i : Fin 3 → Rd d) : Fin 1 → Rd d × Rd d × Rd d := ![(i 0, i 1, i 2)]

open Classical in
/-- The rounded data of admissible triples at levels `n, n+1` (G p. 24, "Only values arising from admissible pairs or
triples are counted"). -/
def SS (κ R Kδ τ s : ℝ) (n : ℕ) : Finset ((Fin 3 → Rd d) × (Fin 3 → Rd d)) :=
  (NS3 κ R Kδ τ s n ×ˢ NS3 κ R Kδ τ s (n + 1)).filter
    (fun i => ∃ a z b : Rd d, Adm Kδ τ s R a z b ∧ i = (trip κ R n a z b, trip κ R (n + 1) a z b))

open Classical in
/-- The rounded data of admissible triples at level `0`. -/
def S0 (κ R Kδ τ s : ℝ) : Finset (Fin 3 → Rd d) :=
  (NS3 κ R Kδ τ s 0).filter (fun i => ∃ a z b : Rd d, Adm Kδ τ s R a z b ∧ i = trip κ R 0 a z b)

section Members

variable {κ τ R Kδ s : ℝ} (P : Par (d := d) κ τ R Kδ s)
include P

theorem mem_SS {a z b : Rd d} (hA : Adm Kδ τ s R a z b) (n : ℕ) :
    (trip κ R n a z b, trip κ R (n + 1) a z b) ∈ SS κ R Kδ τ s n := by
  classical
  unfold SS
  rw [Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨trip_mem hA P.κpos P.Rpos n, trip_mem hA P.κpos P.Rpos (n + 1)⟩, a, z, b, hA, rfl⟩

theorem mem_S0 {a z b : Rd d} (hA : Adm Kδ τ s R a z b) : trip κ R 0 a z b ∈ S0 κ R Kδ τ s := by
  classical
  unfold S0
  rw [Finset.mem_filter]
  exact ⟨trip_mem hA P.κpos P.Rpos 0, a, z, b, hA, rfl⟩

theorem SS_spec {n : ℕ} {i : (Fin 3 → Rd d) × (Fin 3 → Rd d)} (hi : i ∈ SS κ R Kδ τ s n) :
    ∃ a z b : Rd d, TriHyp κ τ R a z b ∧ i = (trip κ R n a z b, trip κ R (n + 1) a z b) := by
  classical
  unfold SS at hi
  obtain ⟨-, a, z, b, hA, rfl⟩ := Finset.mem_filter.1 hi
  exact ⟨a, z, b, P.tri hA, rfl⟩

theorem S0_spec {i : Fin 3 → Rd d} (hi : i ∈ S0 κ R Kδ τ s) :
    ∃ a z b : Rd d, TriHyp κ τ R a z b ∧ i = trip κ R 0 a z b := by
  classical
  unfold S0 at hi
  obtain ⟨-, a, z, b, hA, rfl⟩ := Finset.mem_filter.1 hi
  exact ⟨a, z, b, P.tri hA, rfl⟩

/-- The edge length bound at level `n`. -/
abbrev rE (κ τ : ℝ) (n : ℕ) : ℝ := (2 + 2 * √(d : ℝ)) * τ * kk κ n ^ (3 / 4 : ℝ)

theorem eOut_az_ok {n : ℕ} {i : (Fin 3 → Rd d) × (Fin 3 → Rd d)} (hi : i ∈ SS κ R Kδ τ s n) (j : Fin 2) : EOK (rE (d := d) κ τ n) (eOut κ n 0 1 i j) := by
  obtain ⟨a, z, b, H, rfl⟩ := SS_spec P hi
  have h := H.az.out_facts n
  fin_cases j
  · exact h.1
  · exact h.2.1

theorem eOut_zb_ok {n : ℕ} {i : (Fin 3 → Rd d) × (Fin 3 → Rd d)} (hi : i ∈ SS κ R Kδ τ s n) (j : Fin 2) : EOK (rE (d := d) κ τ n) (eOut κ n 1 2 i j) := by
  obtain ⟨a, z, b, H, rfl⟩ := SS_spec P hi
  have h := H.zb.out_facts n
  fin_cases j
  · exact h.1
  · exact h.2.1

theorem eIn_ab_ok {n : ℕ} {i : (Fin 3 → Rd d) × (Fin 3 → Rd d)} (hi : i ∈ SS κ R Kδ τ s n) (j : Fin 2) : EOK (rE (d := d) κ τ n) (eIn κ n 0 2 i j) := by
  obtain ⟨a, z, b, H, rfl⟩ := SS_spec P hi
  have h := H.ab.in_facts n
  fin_cases j
  · exact h.1
  · exact h.2.1

theorem dOut_az_ok {n : ℕ} {i : (Fin 3 → Rd d) × (Fin 3 → Rd d)} (hi : i ∈ SS κ R Kδ τ s n) (j : Fin 2) :
    DOK (τ / 8) (3 * τ) (3 * (√(d : ℝ) * mm κ R n)) (dOut κ n 0 1 i j) := by
  obtain ⟨a, z, b, H, rfl⟩ := SS_spec P hi
  have h := H.az.out_facts n
  fin_cases j
  · exact h.2.2.1
  · exact h.2.2.2.1

theorem dOut_zb_ok {n : ℕ} {i : (Fin 3 → Rd d) × (Fin 3 → Rd d)} (hi : i ∈ SS κ R Kδ τ s n) (j : Fin 2) :
    DOK (τ / 8) (3 * τ) (3 * (√(d : ℝ) * mm κ R n)) (dOut κ n 1 2 i j) := by
  obtain ⟨a, z, b, H, rfl⟩ := SS_spec P hi
  have h := H.zb.out_facts n
  fin_cases j
  · exact h.2.2.1
  · exact h.2.2.2.1

theorem dIn_ab_ok {n : ℕ} {i : (Fin 3 → Rd d) × (Fin 3 → Rd d)} (hi : i ∈ SS κ R Kδ τ s n) (j : Fin 2) :
    DOK (τ / 8) (3 * τ) (3 * (√(d : ℝ) * mm κ R n)) (dIn κ n 0 2 i j) := by
  obtain ⟨a, z, b, H, rfl⟩ := SS_spec P hi
  have h := H.ab.in_facts n
  fin_cases j
  · exact h.2.2.1
  · exact h.2.2.2.1

theorem tFam_ok {n : ℕ} {i : (Fin 3 → Rd d) × (Fin 3 → Rd d)} (hi : i ∈ SS κ R Kδ τ s n) (j : Fin 6) :
    DOK (τ / 8) (3 * τ) (3 * (√(d : ℝ) * mm κ R n)) (tFam i j) := by
  obtain ⟨a, z, b, H, rfl⟩ := SS_spec P hi
  have h := T_facts H n
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

theorem eInit_az_ok {i : Fin 3 → Rd d} (hi : i ∈ S0 κ R Kδ τ s) (j : Fin 1) : EOK (3 * τ) (eInit κ (-1) 0 1 i j) := by
  obtain ⟨a, z, b, H, rfl⟩ := S0_spec P hi
  fin_cases j
  exact H.az.init_facts (by norm_num)

theorem eInit_zb_ok {i : Fin 3 → Rd d} (hi : i ∈ S0 κ R Kδ τ s) (j : Fin 1) : EOK (3 * τ) (eInit κ (-1) 1 2 i j) := by
  obtain ⟨a, z, b, H, rfl⟩ := S0_spec P hi
  fin_cases j
  exact H.zb.init_facts (by norm_num)

theorem eInit_ab_ok {i : Fin 3 → Rd d} (hi : i ∈ S0 κ R Kδ τ s) (j : Fin 1) : EOK (3 * τ) (eInit κ 1 0 2 i j) := by
  obtain ⟨a, z, b, H, rfl⟩ := S0_spec P hi
  fin_cases j
  exact H.ab.init_facts (by norm_num)

theorem tInit_ok {i : Fin 3 → Rd d} (hi : i ∈ S0 κ R Kδ τ s) (j : Fin 1) : DOK (τ / 8) (3 * τ) (4 * R) (tInit i j) := by
  obtain ⟨a, z, b, H, rfl⟩ := S0_spec P hi
  fin_cases j
  exact T_init_facts H

end Members

end L81

/-! ## Step 7: the pathwise bound -/

namespace L81

/-- The maximum over `F` of the summed metric errors of the family `e`. -/
def ES {ι : Type*} (F : Finset ι) {k : ℕ} (e : ι → Fin k → Rd d × Rd d) (ρ : Rd d × Rd d → ℝ)
    (L : Rd d → Rd d → ℝ) (ξ : ℝ) : ℝ≥0∞ :=
  F.sup fun i => ∑ j, ‖errF ρ L ξ (e i j).1 (e i j).2‖ₑ

/-- The maximum over `F` of the summed triangle defects of the family `t`. -/
def DS {ι : Type*} (F : Finset ι) {k : ℕ} (t : ι → Fin k → Rd d × Rd d × Rd d) (L : Rd d → Rd d → ℝ) : ℝ≥0∞ :=
  F.sup fun i => ∑ j, ‖dfct L (t i j).1 (t i j).2.1 (t i j).2.2‖ₑ

theorem le_ES1 {ι : Type*} {F : Finset ι} {e : ι → Fin 1 → Rd d × Rd d} {ρ L ξ} {i : ι} (hi : i ∈ F) :
    ENNReal.ofReal |errF ρ L ξ (e i 0).1 (e i 0).2| ≤ ES F e ρ L ξ := by
  refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun i => ∑ j, ‖errF ρ L ξ (e i j).1 (e i j).2‖ₑ) hi)
  simp [Real.enorm_eq_ofReal_abs]

theorem le_ES2 {ι : Type*} {F : Finset ι} {e : ι → Fin 2 → Rd d × Rd d} {ρ L ξ} {i : ι} (hi : i ∈ F) :
    ENNReal.ofReal |errF ρ L ξ (e i 0).1 (e i 0).2| + ENNReal.ofReal |errF ρ L ξ (e i 1).1 (e i 1).2| ≤
      ES F e ρ L ξ := by
  refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun i => ∑ j, ‖errF ρ L ξ (e i j).1 (e i j).2‖ₑ) hi)
  simp [Real.enorm_eq_ofReal_abs, Fin.sum_univ_two]

theorem le_DS1 {ι : Type*} {F : Finset ι} {t : ι → Fin 1 → Rd d × Rd d × Rd d} {L} {i : ι} (hi : i ∈ F) :
    ENNReal.ofReal |dfct L (t i 0).1 (t i 0).2.1 (t i 0).2.2| ≤ DS F t L := by
  refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun i => ∑ j, ‖dfct L (t i j).1 (t i j).2.1 (t i j).2.2‖ₑ) hi)
  simp [Real.enorm_eq_ofReal_abs]

theorem le_DS2 {ι : Type*} {F : Finset ι} {t : ι → Fin 2 → Rd d × Rd d × Rd d} {L} {i : ι} (hi : i ∈ F) :
    ENNReal.ofReal |dfct L (t i 0).1 (t i 0).2.1 (t i 0).2.2| +
      ENNReal.ofReal |dfct L (t i 1).1 (t i 1).2.1 (t i 1).2.2| ≤ DS F t L := by
  refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun i => ∑ j, ‖dfct L (t i j).1 (t i j).2.1 (t i j).2.2‖ₑ) hi)
  simp [Real.enorm_eq_ofReal_abs, Fin.sum_univ_two]

theorem le_DS6 {ι : Type*} {F : Finset ι} {t : ι → Fin 6 → Rd d × Rd d × Rd d} {L} {i : ι} (hi : i ∈ F) :
    ENNReal.ofReal (|dfct L (t i 0).1 (t i 0).2.1 (t i 0).2.2| + |dfct L (t i 1).1 (t i 1).2.1 (t i 1).2.2| +
      |dfct L (t i 2).1 (t i 2).2.1 (t i 2).2.2| + |dfct L (t i 3).1 (t i 3).2.1 (t i 3).2.2| +
      |dfct L (t i 4).1 (t i 4).2.1 (t i 4).2.2| + |dfct L (t i 5).1 (t i 5).2.1 (t i 5).2.2|) ≤ DS F t L := by
  refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun i => ∑ j, ‖dfct L (t i j).1 (t i j).2.1 (t i j).2.2‖ₑ) hi)
  simp only [Fin.sum_univ_six, Real.enorm_eq_ofReal_abs]
  rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _), ENNReal.ofReal_add (by positivity) (abs_nonneg _),
    ENNReal.ofReal_add (by positivity) (abs_nonneg _), ENNReal.ofReal_add (by positivity) (abs_nonneg _),
    ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]

/-- The random variable `U` of Lemma 8.1 (as a function of the metric `ρ` and the pairing `L`). -/
def Uf (κ R Kδ τ s : ℝ) (ρ : Rd d × Rd d → ℝ) (L : Rd d → Rd d → ℝ) (ξ : ℝ) : ℝ≥0∞ :=
  ES (S0 κ R Kδ τ s) (eInit κ (-1) 0 1) ρ L ξ + ES (S0 κ R Kδ τ s) (eInit κ (-1) 1 2) ρ L ξ +
    ES (S0 κ R Kδ τ s) (eInit κ 1 0 2) ρ L ξ +
    ∑' n, ES (SS κ R Kδ τ s n) (eOut κ n 0 1) ρ L ξ + ∑' n, ES (SS κ R Kδ τ s n) (eOut κ n 1 2) ρ L ξ +
    ∑' n, ES (SS κ R Kδ τ s n) (eIn κ n 0 2) ρ L ξ

/-- The random variable `V` of Lemma 8.1. -/
def Vf (κ R Kδ τ s : ℝ) (L : Rd d → Rd d → ℝ) : ℝ≥0∞ :=
  ∑' n, DS (SS κ R Kδ τ s n) (dOut κ n 0 1) L + ∑' n, DS (SS κ R Kδ τ s n) (dOut κ n 1 2) L +
    ∑' n, DS (SS κ R Kδ τ s n) (dIn κ n 0 2) L + DS (S0 κ R Kδ τ s) tInit L +
    ∑' n, DS (SS κ R Kδ τ s n) tFam L

theorem tendsto_rnd {κ τ R : ℝ} {x y : Rd d} (H : PairHyp κ τ R x y) :
    Tendsto (fun n => rnd (mm κ R n) x) atTop (𝓝 x) := by
  have := H.tendsto_chP (σ := 0) (by simp)
  simpa [chP, ext] using this

section Spec

variable {κ R : ℝ} {ρ : Rd d × Rd d → ℝ} {L : Rd d → Rd d → ℝ} {ξ : ℝ} {a z b : Rd d}

theorem eInit_le {σ : ℝ} {jx jy : Fin 3} {x y : Rd d} {F : Finset (Fin 3 → Rd d)} {i : Fin 3 → Rd d}
    (hi : i ∈ F) (hx : i jx = rnd (mm κ R 0) x) (hy : i jy = rnd (mm κ R 0) y) :
    ENNReal.ofReal |errF ρ L ξ (chP κ R σ 0 x y) (chP κ R σ 0 y x)| ≤ ES F (eInit κ σ jx jy) ρ L ξ := by
  have := le_ES1 (e := eInit κ σ jx jy) (ρ := ρ) (L := L) (ξ := ξ) hi
  have e : eInit κ σ jx jy i 0 = (chP κ R σ 0 x y, chP κ R σ 0 y x) := by
    simp only [eInit, Matrix.cons_val_fin_one, hx, hy, chP]
  rwa [e] at this

theorem eOut_le {n : ℕ} {jx jy : Fin 3} {x y : Rd d} {F : Finset ((Fin 3 → Rd d) × (Fin 3 → Rd d))}
    {i : (Fin 3 → Rd d) × (Fin 3 → Rd d)} (hi : i ∈ F)
    (hx : i.1 jx = rnd (mm κ R n) x) (hy : i.1 jy = rnd (mm κ R n) y)
    (hx' : i.2 jx = rnd (mm κ R (n + 1)) x) (hy' : i.2 jy = rnd (mm κ R (n + 1)) y) :
    ENNReal.ofReal |errF ρ L ξ (chP κ R (-1) n x y) (chP κ R (-1) (n + 1) x y)| +
      ENNReal.ofReal |errF ρ L ξ (chP κ R (-1) (n + 1) y x) (chP κ R (-1) n y x)| ≤
      ES F (eOut κ n jx jy) ρ L ξ := by
  have := le_ES2 (e := eOut κ n jx jy) (ρ := ρ) (L := L) (ξ := ξ) hi
  have e0 : eOut κ n jx jy i 0 = (chP κ R (-1) n x y, chP κ R (-1) (n + 1) x y) := by
    simp only [eOut, Matrix.cons_val_zero, hx, hy, hx', hy', chP]
  have e1 : eOut κ n jx jy i 1 = (chP κ R (-1) (n + 1) y x, chP κ R (-1) n y x) := by
    simp only [eOut, Matrix.cons_val_one, Matrix.cons_val_zero, hx, hy, hx', hy', chP]
  rwa [e0, e1] at this

theorem eIn_le {n : ℕ} {jx jy : Fin 3} {x y : Rd d} {F : Finset ((Fin 3 → Rd d) × (Fin 3 → Rd d))}
    {i : (Fin 3 → Rd d) × (Fin 3 → Rd d)} (hi : i ∈ F)
    (hx : i.1 jx = rnd (mm κ R n) x) (hy : i.1 jy = rnd (mm κ R n) y)
    (hx' : i.2 jx = rnd (mm κ R (n + 1)) x) (hy' : i.2 jy = rnd (mm κ R (n + 1)) y) :
    ENNReal.ofReal |errF ρ L ξ (chP κ R 1 (n + 1) x y) (chP κ R 1 n x y)| +
      ENNReal.ofReal |errF ρ L ξ (chP κ R 1 n y x) (chP κ R 1 (n + 1) y x)| ≤
      ES F (eIn κ n jx jy) ρ L ξ := by
  have := le_ES2 (e := eIn κ n jx jy) (ρ := ρ) (L := L) (ξ := ξ) hi
  have e0 : eIn κ n jx jy i 0 = (chP κ R 1 (n + 1) x y, chP κ R 1 n x y) := by
    simp only [eIn, Matrix.cons_val_zero, hx, hy, hx', hy', chP]
  have e1 : eIn κ n jx jy i 1 = (chP κ R 1 n y x, chP κ R 1 (n + 1) y x) := by
    simp only [eIn, Matrix.cons_val_one, Matrix.cons_val_zero, hx, hy, hx', hy', chP]
  rwa [e0, e1] at this

theorem dOut_le {n : ℕ} {jx jy : Fin 3} {x y : Rd d} {F : Finset ((Fin 3 → Rd d) × (Fin 3 → Rd d))}
    {i : (Fin 3 → Rd d) × (Fin 3 → Rd d)} (hi : i ∈ F)
    (hx : i.1 jx = rnd (mm κ R n) x) (hy : i.1 jy = rnd (mm κ R n) y)
    (hx' : i.2 jx = rnd (mm κ R (n + 1)) x) (hy' : i.2 jy = rnd (mm κ R (n + 1)) y) :
    ENNReal.ofReal |dfct L (chP κ R (-1) n x y) (chP κ R (-1) (n + 1) x y) (chP κ R (-1) n y x)| +
      ENNReal.ofReal |dfct L (chP κ R (-1) (n + 1) x y) (chP κ R (-1) (n + 1) y x) (chP κ R (-1) n y x)| ≤
      DS F (dOut κ n jx jy) L := by
  have := le_DS2 (t := dOut κ n jx jy) (L := L) hi
  have e0 : dOut κ n jx jy i 0 = (chP κ R (-1) n x y, chP κ R (-1) (n + 1) x y, chP κ R (-1) n y x) := by
    simp only [dOut, Matrix.cons_val_zero, hx, hy, hx', hy', chP]
  have e1 : dOut κ n jx jy i 1 =
      (chP κ R (-1) (n + 1) x y, chP κ R (-1) (n + 1) y x, chP κ R (-1) n y x) := by
    simp only [dOut, Matrix.cons_val_one, Matrix.cons_val_zero, hx, hy, hx', hy', chP]
  rwa [e0, e1] at this

theorem dIn_le {n : ℕ} {jx jy : Fin 3} {x y : Rd d} {F : Finset ((Fin 3 → Rd d) × (Fin 3 → Rd d))}
    {i : (Fin 3 → Rd d) × (Fin 3 → Rd d)} (hi : i ∈ F)
    (hx : i.1 jx = rnd (mm κ R n) x) (hy : i.1 jy = rnd (mm κ R n) y)
    (hx' : i.2 jx = rnd (mm κ R (n + 1)) x) (hy' : i.2 jy = rnd (mm κ R (n + 1)) y) :
    ENNReal.ofReal |dfct L (chP κ R 1 (n + 1) x y) (chP κ R 1 n x y) (chP κ R 1 n y x)| +
      ENNReal.ofReal |dfct L (chP κ R 1 (n + 1) x y) (chP κ R 1 n y x) (chP κ R 1 (n + 1) y x)| ≤
      DS F (dIn κ n jx jy) L := by
  have := le_DS2 (t := dIn κ n jx jy) (L := L) hi
  have e0 : dIn κ n jx jy i 0 = (chP κ R 1 (n + 1) x y, chP κ R 1 n x y, chP κ R 1 n y x) := by
    simp only [dIn, Matrix.cons_val_zero, hx, hy, hx', hy', chP]
  have e1 : dIn κ n jx jy i 1 = (chP κ R 1 (n + 1) x y, chP κ R 1 n y x, chP κ R 1 (n + 1) y x) := by
    simp only [dIn, Matrix.cons_val_one, Matrix.cons_val_zero, hx, hy, hx', hy', chP]
  rwa [e0, e1] at this

theorem tInit_le {F : Finset (Fin 3 → Rd d)} (hi : trip κ R 0 a z b ∈ F) :
    ENNReal.ofReal |L (rnd (mm κ R 0) a) (rnd (mm κ R 0) z) + L (rnd (mm κ R 0) z) (rnd (mm κ R 0) b) -
      L (rnd (mm κ R 0) a) (rnd (mm κ R 0) b)| ≤ DS F tInit L := by
  have := le_DS1 (t := tInit) (L := L) hi
  have e : tInit (trip κ R 0 a z b) 0 = (rnd (mm κ R 0) a, rnd (mm κ R 0) z, rnd (mm κ R 0) b) := by
    simp only [tInit, trip, Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [e] at this
  exact this

theorem tFam_le {n : ℕ} {F : Finset ((Fin 3 → Rd d) × (Fin 3 → Rd d))}
    (hi : (trip κ R n a z b, trip κ R (n + 1) a z b) ∈ F) :
    ENNReal.ofReal (|dfct L (rnd (mm κ R (n + 1)) a) (rnd (mm κ R n) a) (rnd (mm κ R n) b)| +
      |dfct L (rnd (mm κ R (n + 1)) a) (rnd (mm κ R n) a) (rnd (mm κ R n) z)| +
      |dfct L (rnd (mm κ R n) z) (rnd (mm κ R (n + 1)) z) (rnd (mm κ R n) b)| +
      |dfct L (rnd (mm κ R (n + 1)) a) (rnd (mm κ R n) z) (rnd (mm κ R (n + 1)) z)| +
      |dfct L (rnd (mm κ R (n + 1)) a) (rnd (mm κ R n) b) (rnd (mm κ R (n + 1)) b)| +
      |dfct L (rnd (mm κ R (n + 1)) z) (rnd (mm κ R n) b) (rnd (mm κ R (n + 1)) b)|) ≤ DS F tFam L := by
  have := le_DS6 (t := tFam) (L := L) hi
  simpa [tFam, trip] using this

end Spec

/-- **The pathwise inequality** of Lemma 8.1 (G p. 25, "Adding these inequalities ..."). -/
theorem pathwise {κ τ R Kδ s η : ℝ} (P : Par (d := d) κ τ R Kδ s)
    (hΛ : 3 * (96 * d * (R ^ 2 / τ) * κ ^ (1 / 2 : ℝ)) ≤ η * R ^ 2 / τ)
    {ρ : Rd d × Rd d → ℝ} (hρ : IsMetricFn ρ) (hρc : Continuous ρ) {L : Rd d → Rd d → ℝ}
    (hL : Continuous fun p : Rd d × Rd d => L p.1 p.2) {ξ : ℝ} (hξ : 0 ≤ ξ) {a z b : Rd d}
    (hA : Adm Kδ τ s R a z b) :
    ENNReal.ofReal (‖a - z‖ + ‖z - b‖ - ‖a - b‖ - η * R ^ 2 / τ - (ρ (a, z) + ρ (z, b) - ρ (a, b))) ≤
      Uf κ R Kδ τ s ρ L ξ + ENNReal.ofReal ξ * Vf κ R Kδ τ s L := by
  have H := P.tri hA
  have h0 := mem_S0 P hA
  have hn := fun n => mem_SS P hA n
  -- the pair `(a, z)`: outward chain
  have k1 := pair_lower (x := a) (y := z) (xs := fun n => chP κ R (-1) n a z) (ys := fun n => chP κ R (-1) n z a)
    hρ hρc hL (Λ := 96 * d * (R ^ 2 / τ) * κ ^ (1 / 2 : ℝ)) hξ (H.az.tendsto_chP (by norm_num))
    (H.az.symm.tendsto_chP (by norm_num))
    (fun N => (Finset.sum_le_sum fun n _ => (H.az.out_facts n).2.2.2.2).trans (H.az.sum_excess_le N))
    (eInit_le (jx := 0) (jy := 1) h0 rfl rfl) (fun n => eOut_le (jx := 0) (jy := 1) (hn n) rfl rfl rfl rfl)
    (fun n => dOut_le (jx := 0) (jy := 1) (hn n) rfl rfl rfl rfl)
  -- the pair `(z, b)`: outward chain
  have k2 := pair_lower (x := z) (y := b) (xs := fun n => chP κ R (-1) n z b) (ys := fun n => chP κ R (-1) n b z)
    hρ hρc hL (Λ := 96 * d * (R ^ 2 / τ) * κ ^ (1 / 2 : ℝ)) hξ (H.zb.tendsto_chP (by norm_num))
    (H.zb.symm.tendsto_chP (by norm_num))
    (fun N => (Finset.sum_le_sum fun n _ => (H.zb.out_facts n).2.2.2.2).trans (H.zb.sum_excess_le N))
    (eInit_le (jx := 1) (jy := 2) h0 rfl rfl) (fun n => eOut_le (jx := 1) (jy := 2) (hn n) rfl rfl rfl rfl)
    (fun n => dOut_le (jx := 1) (jy := 2) (hn n) rfl rfl rfl rfl)
  -- the pair `(a, b)`: inward chain
  have k3 := pair_upper (x := a) (y := b) (xs := fun n => chP κ R 1 n a b) (ys := fun n => chP κ R 1 n b a)
    hρ hρc hL (Λ := 96 * d * (R ^ 2 / τ) * κ ^ (1 / 2 : ℝ)) hξ (H.ab.tendsto_chP (by norm_num))
    (H.ab.symm.tendsto_chP (by norm_num))
    (fun N => (Finset.sum_le_sum fun n _ => (H.ab.in_facts n).2.2.2.2).trans (H.ab.sum_excess_le N))
    (eInit_le (jx := 0) (jy := 2) h0 rfl rfl) (fun n => eIn_le (jx := 0) (jy := 2) (hn n) rfl rfl rfl rfl)
    (fun n => dIn_le (jx := 0) (jy := 2) (hn n) rfl rfl rfl rfl)
  -- the triangle quantity `T(a, z, b)`
  have k4 := T_bound hL (As := fun n => rnd (mm κ R n) a) (Zs := fun n => rnd (mm κ R n) z)
    (Bs := fun n => rnd (mm κ R n) b) (tendsto_rnd H.az) (tendsto_rnd H.zb) (tendsto_rnd H.ab.symm)
    (tInit_le h0) (fun n => tFam_le (hn n))
  have hT : ‖a - z‖ + ‖z - b‖ - ‖a - b‖ - η * R ^ 2 / τ - (ρ (a, z) + ρ (z, b) - ρ (a, b)) ≤
      (‖a - z‖ + ξ * L a z - 96 * d * (R ^ 2 / τ) * κ ^ (1 / 2 : ℝ) - ρ (a, z)) +
      (‖z - b‖ + ξ * L z b - 96 * d * (R ^ 2 / τ) * κ ^ (1 / 2 : ℝ) - ρ (z, b)) +
      (ρ (a, b) - ‖a - b‖ - ξ * L a b - 96 * d * (R ^ 2 / τ) * κ ^ (1 / 2 : ℝ)) +
      ξ * |L a z + L z b - L a b| := by
    have h1 : -(L a z + L z b - L a b) ≤ |L a z + L z b - L a b| := neg_le_abs _
    have h2 := mul_le_mul_of_nonneg_left h1 hξ
    have h3 : 3 * (96 * d * (R ^ 2 / τ) * κ ^ (1 / 2 : ℝ)) ≤ η * R ^ 2 / τ := hΛ
    linarith
  refine (ENNReal.ofReal_le_ofReal hT).trans ?_
  refine ENNReal.ofReal_add_le.trans ?_
  rw [ENNReal.ofReal_mul hξ]
  refine (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add k1 k2) k3) (mul_le_mul_right k4 _)).trans (le_of_eq ?_)
  simp only [Uf, Vf]
  ring
end L81

/-! ## Step 8: counting and the numerical bounds -/

namespace L81

theorem cc_th_lt : (2 : ℝ) ^ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (3 / 8 : ℝ) < 1 := by
  rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, mul_one_div, div_lt_one (by positivity)]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

/-- Summing a family of level bounds `|S_n|^{1/q} · k · B θ^n` (G p. 24, "the sums converge"). -/
theorem series_bound {X : ℕ → ℝ≥0∞} {M A c θ : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (hcθ : c * θ < 1) (k : ℕ) (h : ∀ n, X n ≤ ENNReal.ofReal (M * c ^ n) * (k * ENNReal.ofReal (A * θ ^ n))) :
    ∑' n, X n ≤ ENNReal.ofReal (M * (k * A) / (1 - c * θ)) := by
  apply tsum_le_geom (by positivity) (by positivity) hcθ
  intro n
  refine (h n).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow]; ring

theorem card_rpow_le {ι : Type*} (F : Finset ι) {Y q : ℝ} {m : ℕ} (hY : 0 ≤ Y) (hq : 0 < q)
    (h : (F.card : ℝ) ≤ Y ^ m) : (F.card : ℝ≥0∞) ^ (1 / q) ≤ ENNReal.ofReal (Y ^ (m / q)) := by
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc (F.card : ℝ) ^ (1 / q) ≤ (Y ^ m) ^ (1 / q) := Real.rpow_le_rpow (Nat.cast_nonneg _) h (by positivity)
    _ = Y ^ (m / q) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hY, mul_one_div]

theorem pow_rpow_comm {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (γ : ℝ) : (x ^ n) ^ γ = (x ^ γ) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm, Real.rpow_mul hx, Real.rpow_natCast]

section Count

variable {κ τ R Kδ s K : ℝ} (P : Par (d := d) κ τ R Kδ s)
include P

/-- The count growth factor `G_n = τ^{-1/2} κ^{-3/4} 2^{3n/4}`. -/
abbrev Gn (κ τ : ℝ) (n : ℕ) : ℝ := τ ^ (-(1 / 2 : ℝ)) * κ ^ (-(3 / 4 : ℝ)) * ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ n

theorem one_le_Gn (n : ℕ) : 1 ≤ Gn κ τ n := by
  have h1 : 1 ≤ τ ^ (-(1 / 2 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos P.τpos P.τle (by norm_num)
  have h2 : 1 ≤ κ ^ (-(3 / 4 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos P.κpos (by linarith [P.κle]) (by norm_num)
  have h3 : 1 ≤ ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ n := one_le_pow₀ (Real.one_le_rpow (by norm_num) (by norm_num))
  calc (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul h1 h2 zero_le_one (by linarith)) h3 zero_le_one (by positivity)

theorem Gn_mul_mm (n : ℕ) : Gn κ τ n * mm κ R n = R / √τ := by
  have hκ := P.κpos
  simp only [Gn, mm, Chain.chainMesh]
  rw [Chain.chainLen_rpow hκ.le]
  have e1 : κ ^ (-(3 / 4 : ℝ)) * κ ^ (3 / 4 : ℝ) = 1 := by
    rw [Real.rpow_neg hκ.le, inv_mul_cancel₀ (by positivity)]
  have e2 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ n * ((1 / 2 : ℝ) ^ (3 / 4 : ℝ)) ^ n = 1 := by
    rw [← mul_pow, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have e3 : τ ^ (-(1 / 2 : ℝ)) = 1 / √τ := by
    rw [Real.rpow_neg P.τpos.le, Real.sqrt_eq_rpow, one_div]; norm_num
  rw [e3]
  calc 1 / √τ * κ ^ (-(3 / 4 : ℝ)) * ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ n *
        (R * (κ ^ (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (3 / 4 : ℝ)) ^ n))
      = R / √τ * (κ ^ (-(3 / 4 : ℝ)) * κ ^ (3 / 4 : ℝ)) *
        (((2 : ℝ) ^ (3 / 4 : ℝ)) ^ n * ((1 / 2 : ℝ) ^ (3 / 4 : ℝ)) ^ n) := by ring
    _ = R / √τ := by rw [e1, e2]; ring

theorem twoM_le (hK : 1 ≤ K) (hKR : Kδ * √τ ≤ K * R) (n : ℕ) :
    (2 * (⌈Kδ / mm κ R n⌉₊ + 1 : ℕ) + 1 : ℝ) ≤ 7 * K * Gn κ τ n := by
  have hm : 0 < mm κ R n := Chain.chainMesh_pos P.κpos P.Rpos n
  have hG := one_le_Gn P n
  have hsq : 0 < √τ := Real.sqrt_pos.2 P.τpos
  have hx : Kδ / mm κ R n ≤ K * Gn κ τ n := by
    rw [div_le_iff₀ hm, mul_assoc, Gn_mul_mm P n, mul_div_assoc']
    rw [le_div_iff₀ hsq]; exact hKR
  have hc : (⌈Kδ / mm κ R n⌉₊ : ℝ) < Kδ / mm κ R n + 1 :=
    Nat.ceil_lt_add_one (div_nonneg P.Kδ0 hm.le)
  push_cast
  nlinarith

theorem card_SS_le (hK : 1 ≤ K) (hKR : Kδ * √τ ≤ K * R) (n : ℕ) :
    ((SS (d := d) κ R Kδ τ s n).card : ℝ) ≤ (14 * K * Gn κ τ n) ^ (6 * d) := by
  classical
  have h1 : ((SS (d := d) κ R Kδ τ s n).card : ℝ) ≤
      ((NS3 (d := d) κ R Kδ τ s n).card : ℝ) * ((NS3 (d := d) κ R Kδ τ s (n + 1)).card : ℝ) := by
    rw [← Nat.cast_mul, ← Finset.card_product]
    exact Nat.cast_le.2 (Finset.card_filter_le _ _)
  have hG := one_le_Gn P n
  have hK0 : 0 ≤ 7 * K * Gn κ τ n := by positivity
  have a1 := twoM_le P hK hKR n
  have a2 := twoM_le P hK hKR (n + 1)
  have hGs : Gn κ τ (n + 1) ≤ 2 * Gn κ τ n := by
    have : ((2 : ℝ) ^ (3 / 4 : ℝ)) ≤ 2 := by
      calc ((2 : ℝ) ^ (3 / 4 : ℝ)) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    simp only [Gn, pow_succ]
    have : 0 ≤ τ ^ (-(1 / 2 : ℝ)) * κ ^ (-(3 / 4 : ℝ)) * ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ n := by positivity
    nlinarith
  have b1 : (2 * (⌈Kδ / mm κ R n⌉₊ + 1 : ℕ) + 1 : ℝ) ≤ 14 * K * Gn κ τ n := by nlinarith
  have b2 : (2 * (⌈Kδ / mm κ R (n + 1)⌉₊ + 1 : ℕ) + 1 : ℝ) ≤ 14 * K * Gn κ τ n := by nlinarith
  have c1 := card_NS3_le (d := d) κ R Kδ τ s n
  have c2 := card_NS3_le (d := d) κ R Kδ τ s (n + 1)
  have d1 : ((2 * (⌈Kδ / mm κ R n⌉₊ + 1 : ℕ) + 1 : ℝ) ^ d) ^ 3 ≤ ((14 * K * Gn κ τ n) ^ d) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) b1 d) 3
  have d2 : ((2 * (⌈Kδ / mm κ R (n + 1)⌉₊ + 1 : ℕ) + 1 : ℝ) ^ d) ^ 3 ≤ ((14 * K * Gn κ τ n) ^ d) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) b2 d) 3
  calc _ ≤ _ := h1
    _ ≤ ((14 * K * Gn κ τ n) ^ d) ^ 3 * ((14 * K * Gn κ τ n) ^ d) ^ 3 :=
        mul_le_mul (c1.trans d1) (c2.trans d2) (Nat.cast_nonneg _) (by positivity)
    _ = (14 * K * Gn κ τ n) ^ (6 * d) := by rw [← pow_mul, ← pow_add]; ring_nf

theorem card_S0_le (hK : 1 ≤ K) (hKR : Kδ * √τ ≤ K * R) :
    ((S0 (d := d) κ R Kδ τ s).card : ℝ) ≤ (14 * K * Gn κ τ 0) ^ (6 * d) := by
  classical
  have h1 : ((S0 (d := d) κ R Kδ τ s).card : ℝ) ≤ ((NS3 (d := d) κ R Kδ τ s 0).card : ℝ) :=
    Nat.cast_le.2 (Finset.card_filter_le _ _)
  have hG := one_le_Gn P 0
  have a1 := twoM_le P hK hKR 0
  have b1 : (2 * (⌈Kδ / mm κ R 0⌉₊ + 1 : ℕ) + 1 : ℝ) ≤ 14 * K * Gn κ τ 0 := by nlinarith
  have hY : 1 ≤ 14 * K * Gn κ τ 0 := by nlinarith
  have c1 := card_NS3_le (d := d) κ R Kδ τ s 0
  calc _ ≤ _ := h1
    _ ≤ ((14 * K * Gn κ τ 0) ^ d) ^ 3 :=
        c1.trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) b1 d) 3)
    _ ≤ (14 * K * Gn κ τ 0) ^ (6 * d) := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hY (by omega)

/-- `|S_n|^{1/q} ≤ W₀ τ^{-4d/q} 2^{n/8}` (G p. 24: "`|S_n| ≤ C τ^{-C} 2^{Cn}`" with the exponents made explicit). -/
theorem card_rpow_bound {q : ℝ} (hq : 64 * ((d : ℝ) + 1) ≤ q) (Y : ℝ) (hY : 0 ≤ Y) (n : ℕ)
    (hc : Y ≤ (14 * K * Gn κ τ n) ^ (6 * d)) (hK : 1 ≤ K) :
    (ENNReal.ofReal Y) ^ (1 / q) ≤ ENNReal.ofReal ((14 * K * κ ^ (-(3 / 4 : ℝ))) ^ (6 * d / q) *
      τ ^ (-(4 * (d : ℝ) / q)) * ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ n) := by
  have hq0 : 0 < q := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hγ : 6 * (d : ℝ) / q ≤ 1 / 6 := by
    rw [div_le_iff₀ hq0]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hγ0 : 0 ≤ 6 * (d : ℝ) / q := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hY (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hτ := P.τpos; have hκ := P.κpos
  have e : 14 * K * Gn κ τ n = (14 * K * κ ^ (-(3 / 4 : ℝ))) * τ ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ n := by
    simp only [Gn]; ring
  calc Y ^ (1 / q) ≤ ((14 * K * Gn κ τ n) ^ (6 * d)) ^ (1 / q) :=
        Real.rpow_le_rpow hY hc (by positivity)
    _ = (14 * K * Gn κ τ n) ^ (6 * d / q) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div]; push_cast; ring_nf
    _ = (14 * K * κ ^ (-(3 / 4 : ℝ))) ^ (6 * d / q) * (τ ^ (-(1 / 2 : ℝ))) ^ (6 * d / q) *
          (((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (6 * d / q)) ^ n := by
        rw [e, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
          pow_rpow_comm (by positivity)]
    _ ≤ _ := by
        have k1 : (τ ^ (-(1 / 2 : ℝ))) ^ (6 * d / q) ≤ τ ^ (-(4 * (d : ℝ) / q)) := by
          rw [← Real.rpow_mul hτ.le]
          apply Real.rpow_le_rpow_of_exponent_ge hτ P.τle
          have : (0 : ℝ) ≤ d / q := by positivity
          have e1 : -(1 / 2 : ℝ) * (6 * d / q) = -(3 * (d / q)) := by ring
          have e2 : -(4 * (d : ℝ) / q) = -(4 * (d / q)) := by ring
          rw [e1, e2]; linarith
        have k2 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (6 * d / q) ≤ (2 : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        gcongr

end Count

theorem sqrt_log_le {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    Real.sqrt (Real.log (Real.exp 1 + 1 / (τ / 8))) ≤ 2 * Real.sqrt (Real.log (Real.exp 1 / τ)) := by
  have he := Real.exp_one_gt_d9
  have hl : Real.exp 1 + 1 / (τ / 8) ≤ (Real.exp 1 / τ) ^ 3 := by
    rw [div_pow, one_div_div, le_div_iff₀ (by positivity)]
    have h3 : τ ^ 3 ≤ τ := by nlinarith [pow_le_one₀ hτ.le hτ1 (n := 2)]
    have : (Real.exp 1 + 8 / τ) * τ ^ 3 = Real.exp 1 * τ ^ 3 + 8 * τ ^ 2 := by field_simp
    rw [this]
    have h2 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le hτ1
    have h3' : τ ^ 3 ≤ 1 := pow_le_one₀ hτ.le hτ1
    have : (0 : ℝ) ≤ τ ^ 3 := by positivity
    have he' := Real.exp_one_lt_d9
    have hc : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have : Real.exp 1 * τ ^ 3 ≤ Real.exp 1 := by nlinarith
    nlinarith
  have hpos : 0 < Real.exp 1 + 1 / (τ / 8) := by positivity
  have h1 : Real.log (Real.exp 1 + 1 / (τ / 8)) ≤ 3 * Real.log (Real.exp 1 / τ) := by
    have e := Real.log_pow (Real.exp 1 / τ) 3
    push_cast at e
    rw [← e]; exact Real.log_le_log hpos hl
  have hL : 0 ≤ Real.log (Real.exp 1 / τ) := Real.log_nonneg (by rw [le_div_iff₀ hτ]; linarith)
  calc Real.sqrt (Real.log (Real.exp 1 + 1 / (τ / 8))) ≤ Real.sqrt (3 * Real.log (Real.exp 1 / τ)) :=
        Real.sqrt_le_sqrt h1
    _ = Real.sqrt 3 * Real.sqrt (Real.log (Real.exp 1 / τ)) := Real.sqrt_mul (by norm_num) _
    _ ≤ 2 * Real.sqrt (Real.log (Real.exp 1 / τ)) := by
        gcongr
        rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- `θ = 2^{-3/8}`. -/
abbrev th : ℝ := (1 / 2 : ℝ) ^ (3 / 8 : ℝ)

theorem th_nonneg : 0 ≤ th := by positivity

theorem th_le_one : th ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)

theorem rE_rpow_le {κ τ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hτ : 0 < τ) (n : ℕ) :
    rE (d := d) κ τ n ^ (3 / 4 : ℝ) ≤ (2 + 2 * √(d : ℝ)) * τ ^ (3 / 4 : ℝ) * th ^ n := by
  have ha : 1 ≤ 2 + 2 * √(d : ℝ) := by have := Real.sqrt_nonneg (d : ℝ); linarith
  simp only [rE]
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (Chain.chainLen_nonneg hκ.le n) _),
    Real.mul_rpow (by positivity) hτ.le, ← Real.rpow_mul (Chain.chainLen_nonneg hκ.le n),
    Chain.chainLen_rpow hκ.le]
  have k1 : (2 + 2 * √(d : ℝ)) ^ (3 / 4 : ℝ) ≤ 2 + 2 * √(d : ℝ) := by
    calc (2 + 2 * √(d : ℝ)) ^ (3 / 4 : ℝ) ≤ (2 + 2 * √(d : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
      _ = _ := Real.rpow_one _
  have k2 : κ ^ (3 / 4 * (3 / 4) : ℝ) ≤ 1 := Real.rpow_le_one hκ.le hκ1 (by norm_num)
  have k3 : ((1 / 2 : ℝ) ^ (3 / 4 * (3 / 4) : ℝ)) ^ n ≤ th ^ n :=
    pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)) n
  have k4 : 0 ≤ ((1 / 2 : ℝ) ^ (3 / 4 * (3 / 4) : ℝ)) ^ n := by positivity
  calc (2 + 2 * √(d : ℝ)) ^ (3 / 4 : ℝ) * τ ^ (3 / 4 : ℝ) *
        (κ ^ (3 / 4 * (3 / 4) : ℝ) * ((1 / 2 : ℝ) ^ (3 / 4 * (3 / 4) : ℝ)) ^ n)
      ≤ (2 + 2 * √(d : ℝ)) * τ ^ (3 / 4 : ℝ) * (1 * th ^ n) := by gcongr
    _ = _ := by ring

theorem three_rpow_le {τ : ℝ} (hτ : 0 < τ) : (3 * τ) ^ (3 / 4 : ℝ) ≤ 3 * τ ^ (3 / 4 : ℝ) := by
  rw [Real.mul_rpow (by norm_num) hτ.le]
  gcongr
  calc (3 : ℝ) ^ (3 / 4 : ℝ) ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 3 := Real.rpow_one 3

/-- The defect bound at level `n` (altitude `3 ρ_n`, `ρ_n = √d m_n ≤ R θ^{2n}`). -/
theorem dterm_le {κ τ R Kδ s : ℝ} (P : Par (d := d) κ τ R Kδ s) {C₅ q : ℝ} (hC₅ : 0 ≤ C₅) (n : ℕ) :
    2 * (C₅ * Real.sqrt (3 * τ * (3 * (√(d : ℝ) * mm κ R n))) +
      C₅ * (3 * (√(d : ℝ) * mm κ R n)) * Real.sqrt (Real.log (Real.exp 1 + 1 / (τ / 8)))) * Real.sqrt (q + 1) ≤
    12 * C₅ * Real.sqrt (q + 1) * (Real.sqrt (τ * R) + R * Real.sqrt (Real.log (Real.exp 1 / τ))) * th ^ n := by
  have hκ := P.κpos; have hτ := P.τpos; have hR := P.Rpos
  have hρ : √(d : ℝ) * mm κ R n ≤ R * (th ^ n) ^ 2 := by
    simp only [mm, Chain.chainMesh]
    rw [Chain.chainLen_rpow hκ.le]
    have e : (th ^ n) ^ 2 = ((1 / 2 : ℝ) ^ (3 / 4 : ℝ)) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul, th, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (3 / 8 : ℝ)) 2,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [e]
    have := P.dκ
    have h0 : 0 ≤ ((1 / 2 : ℝ) ^ (3 / 4 : ℝ)) ^ n := by positivity
    calc √(d : ℝ) * (R * (κ ^ (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (3 / 4 : ℝ)) ^ n))
        = R * ((√(d : ℝ) * κ ^ (3 / 4 : ℝ)) * ((1 / 2 : ℝ) ^ (3 / 4 : ℝ)) ^ n) := by ring
      _ ≤ R * (1 * ((1 / 2 : ℝ) ^ (3 / 4 : ℝ)) ^ n) := by gcongr
      _ = _ := by ring
  have hρ0 : 0 ≤ √(d : ℝ) * mm κ R n := mul_nonneg (Real.sqrt_nonneg _) (Chain.chainMesh_pos hκ hR n).le
  have ht0 : 0 ≤ th ^ n := pow_nonneg th_nonneg n
  have ht1 : th ^ n ≤ 1 := pow_le_one₀ th_nonneg th_le_one
  have s1 : Real.sqrt (3 * τ * (3 * (√(d : ℝ) * mm κ R n))) ≤ 3 * Real.sqrt (τ * R) * th ^ n := by
    calc Real.sqrt (3 * τ * (3 * (√(d : ℝ) * mm κ R n))) ≤ Real.sqrt (3 ^ 2 * (τ * R) * (th ^ n) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 3 * Real.sqrt (τ * R) * th ^ n := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
            Real.sqrt_sq ht0]
  have s2 : 3 * (√(d : ℝ) * mm κ R n) ≤ 3 * R * th ^ n := by
    have : (th ^ n) ^ 2 ≤ th ^ n := by nlinarith
    nlinarith
  have s3 := sqrt_log_le hτ P.τle
  have hq : 0 ≤ Real.sqrt (q + 1) := Real.sqrt_nonneg _
  have hL : 0 ≤ Real.sqrt (Real.log (Real.exp 1 + 1 / (τ / 8))) := Real.sqrt_nonneg _
  have hL' : 0 ≤ Real.sqrt (Real.log (Real.exp 1 / τ)) := Real.sqrt_nonneg _
  have k1 : C₅ * Real.sqrt (3 * τ * (3 * (√(d : ℝ) * mm κ R n))) ≤ C₅ * (3 * Real.sqrt (τ * R) * th ^ n) :=
    mul_le_mul_of_nonneg_left s1 hC₅
  have k2 : C₅ * (3 * (√(d : ℝ) * mm κ R n)) * Real.sqrt (Real.log (Real.exp 1 + 1 / (τ / 8))) ≤
      C₅ * (3 * R * th ^ n) * (2 * Real.sqrt (Real.log (Real.exp 1 / τ))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left s2 hC₅) s3 hL (by positivity)
  calc _ ≤ 2 * (C₅ * (3 * Real.sqrt (τ * R) * th ^ n) +
        C₅ * (3 * R * th ^ n) * (2 * Real.sqrt (Real.log (Real.exp 1 / τ)))) * Real.sqrt (q + 1) := by
        gcongr
    _ ≤ _ := by
        have : 0 ≤ C₅ * Real.sqrt (τ * R) * th ^ n * Real.sqrt (q + 1) := by positivity
        nlinarith

/-- The coarse defect bound (altitude `4R`). -/
theorem t0term_le {τ R C₅ q : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hR : 0 < R) (hC₅ : 0 ≤ C₅) :
    2 * (C₅ * Real.sqrt (3 * τ * (4 * R)) +
      C₅ * (4 * R) * Real.sqrt (Real.log (Real.exp 1 + 1 / (τ / 8)))) * Real.sqrt (q + 1) ≤
    16 * C₅ * Real.sqrt (q + 1) * (Real.sqrt (τ * R) + R * Real.sqrt (Real.log (Real.exp 1 / τ))) * th ^ 0 := by
  have s1 : Real.sqrt (3 * τ * (4 * R)) ≤ 4 * Real.sqrt (τ * R) := by
    calc Real.sqrt (3 * τ * (4 * R)) ≤ Real.sqrt (4 ^ 2 * (τ * R)) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 4 * Real.sqrt (τ * R) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have s3 := sqrt_log_le hτ hτ1
  have hq : 0 ≤ Real.sqrt (q + 1) := Real.sqrt_nonneg _
  have hL : 0 ≤ Real.sqrt (Real.log (Real.exp 1 + 1 / (τ / 8))) := Real.sqrt_nonneg _
  have k1 : C₅ * Real.sqrt (3 * τ * (4 * R)) ≤ C₅ * (4 * Real.sqrt (τ * R)) := mul_le_mul_of_nonneg_left s1 hC₅
  have k2 : C₅ * (4 * R) * Real.sqrt (Real.log (Real.exp 1 + 1 / (τ / 8))) ≤
      C₅ * (4 * R) * (2 * Real.sqrt (Real.log (Real.exp 1 / τ))) :=
    mul_le_mul_of_nonneg_left s3 (by positivity)
  rw [pow_zero, mul_one]
  calc _ ≤ 2 * (C₅ * (4 * Real.sqrt (τ * R)) + C₅ * (4 * R) * (2 * Real.sqrt (Real.log (Real.exp 1 / τ)))) *
        Real.sqrt (q + 1) := by gcongr
    _ ≤ _ := by
        have : 0 ≤ C₅ * Real.sqrt (τ * R) * Real.sqrt (q + 1) := by positivity
        nlinarith

end L81

/-! ## Step 9: the `Lq` bounds for `U` and `V` -/

namespace L81

theorem measurable_ES {D : DistRd d → ContMetric d} (hD : Measurable D) {ι : Type*} (F : Finset ι) {k : ℕ}
    (e : ι → Fin k → Rd d × Rd d) (ξ : ℝ) :
    Measurable fun g => ES F e (rho D g).1 (segLenPairing g) ξ :=
  measurable_finset_sup F fun _ _ => Finset.measurable_sum _ fun _ _ => (measurable_errF hD ξ _ _).enorm

theorem measurable_DS {ι : Type*} (F : Finset ι) {k : ℕ} (t : ι → Fin k → Rd d × Rd d × Rd d) :
    Measurable fun g : DistRd d => DS F t (segLenPairing g) :=
  measurable_finset_sup F fun _ _ => Finset.measurable_sum _ fun _ _ => (measurable_dfct _ _ _).enorm

theorem eLpNorm_add_le' {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω => f ω + g ω) (ENNReal.ofReal q) μ ≤
      eLpNorm f (ENNReal.ofReal q) μ + eLpNorm g (ENNReal.ofReal q) μ :=
  eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable (ENNReal.one_le_ofReal.2 hq)

theorem add_ofReal_le {a b : ℝ≥0∞} {x y : ℝ} (ha : a ≤ ENNReal.ofReal x) (hb : b ≤ ENNReal.ofReal y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : a + b ≤ ENNReal.ofReal (x + y) := by
  rw [ENNReal.ofReal_add hx hy]; exact add_le_add ha hb

/-- `(8.1)` with the `x = y` case and a length bound `r` (the form used for the families). -/
theorem expansion_r {D : DistRd d → ContMetric d} {ξ q C : ℝ}
    (hC : ∀ x y : Rd d, x ∈ closedBall (0 : Rd d) 3 → y ∈ closedBall (0 : Rd d) 3 → x ≠ y →
      eLpNorm (fun g => (rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y) (ENNReal.ofReal q)
        (normLGFLaw d) ≤ ENNReal.ofReal (C * (ξ ^ (2 / 3 : ℝ)) ^ 2 * ‖x - y‖ ^ (3 / 4 : ℝ)))
    (r : ℝ) (_hr : 0 ≤ r) (x y : Rd d) (hx : ‖x‖ ≤ 3) (hy : ‖y‖ ≤ 3) (hxy : ‖x - y‖ ≤ r) :
    eLpNorm (fun g => errF (rho D g).1 (segLenPairing g) ξ x y) (ENNReal.ofReal q) (normLGFLaw d) ≤
      ENNReal.ofReal (max C 0 * (ξ ^ (2 / 3 : ℝ)) ^ 2 * r ^ (3 / 4 : ℝ)) := by
  by_cases h : x = y
  · subst h
    have : (fun g => errF (rho D g).1 (segLenPairing g) ξ x x) = 0 := by
      funext g
      simp [errF, (rho D g).2.self_eq_zero, segLenPairing_self]
    rw [this, eLpNorm_zero]; exact bot_le
  · refine (hC x y (mem_closedBall_zero_iff.2 hx) (mem_closedBall_zero_iff.2 hy) h).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have h1 : ‖x - y‖ ^ (3 / 4 : ℝ) ≤ r ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) hxy (by norm_num)
    have h2 : 0 ≤ ‖x - y‖ ^ (3 / 4 : ℝ) := by positivity
    have h3 : 0 ≤ (ξ ^ (2 / 3 : ℝ)) ^ 2 := by positivity
    have h4 : C ≤ max C 0 := le_max_left _ _
    have h5 : 0 ≤ max C 0 := le_max_right _ _
    calc C * (ξ ^ (2 / 3 : ℝ)) ^ 2 * ‖x - y‖ ^ (3 / 4 : ℝ) ≤ max C 0 * (ξ ^ (2 / 3 : ℝ)) ^ 2 * ‖x - y‖ ^ (3 / 4 : ℝ) := by
          gcongr
      _ ≤ _ := by gcongr

/-- The `|S_n|^{1/q}` prefactor. -/
abbrev W0 (K κ q : ℝ) : ℝ := (14 * K * κ ^ (-(3 / 4 : ℝ))) ^ (6 * (d : ℝ) / q)

/-- `c = 2^{1/8}`, the growth ratio of the count factor. -/
abbrev cc : ℝ := (2 : ℝ) ^ (1 / 8 : ℝ)

theorem one_le_q {q : ℝ} (hq : 64 * ((d : ℝ) + 1) ≤ q) : 1 ≤ q := by
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith

theorem M_nonneg {κ τ R Kδ s K q : ℝ} (P : Par (d := d) κ τ R Kδ s) (hK : 1 ≤ K) :
    0 ≤ W0 (d := d) K κ q * τ ^ (-(4 * (d : ℝ) / q)) := by
  have := P.τpos; have := P.κpos
  have : 0 ≤ 14 * K * κ ^ (-(3 / 4 : ℝ)) := by
    have := Real.rpow_nonneg P.κpos.le (-(3 / 4 : ℝ)); nlinarith
  positivity

section Bounds

variable {κ τ R Kδ s K q : ℝ} (P : Par (d := d) κ τ R Kδ s) (hK : 1 ≤ K) (hKR : Kδ * √τ ≤ K * R)
  (hq : 64 * ((d : ℝ) + 1) ≤ q)
include P hK hKR hq

theorem cardSS_rpow (n : ℕ) :
    ((SS (d := d) κ R Kδ τ s n).card : ℝ≥0∞) ^ (1 / q) ≤
      ENNReal.ofReal (W0 (d := d) K κ q * τ ^ (-(4 * (d : ℝ) / q)) * cc ^ n) := by
  rw [← ENNReal.ofReal_natCast]
  exact card_rpow_bound P hq _ (Nat.cast_nonneg _) n (card_SS_le P hK hKR n) hK

theorem cardS0_rpow :
    ((S0 (d := d) κ R Kδ τ s).card : ℝ≥0∞) ^ (1 / q) ≤
      ENNReal.ofReal (W0 (d := d) K κ q * τ ^ (-(4 * (d : ℝ) / q)) * cc ^ 0) := by
  rw [← ENNReal.ofReal_natCast]
  exact card_rpow_bound P hq _ (Nat.cast_nonneg _) 0 (card_S0_le P hK hKR) hK

section E

variable {D : DistRd d → ContMetric d} (hD : Measurable D) {ξ C' δ2 : ℝ} (hC' : 0 ≤ C') (hδ2 : 0 ≤ δ2)
  (hE : ∀ r : ℝ, 0 ≤ r → ∀ x y : Rd d, ‖x‖ ≤ 3 → ‖y‖ ≤ 3 → ‖x - y‖ ≤ r →
    eLpNorm (fun g => errF (rho D g).1 (segLenPairing g) ξ x y) (ENNReal.ofReal q) (normLGFLaw d) ≤
      ENNReal.ofReal (C' * δ2 * r ^ (3 / 4 : ℝ)))
include hD hC' hδ2 hE

theorem initE_le {σ : ℝ} {jx jy : Fin 3}
    (hok : ∀ i ∈ S0 (d := d) κ R Kδ τ s, ∀ j, EOK (3 * τ) (eInit κ σ jx jy i j)) :
    eLpNorm (fun g => ES (S0 (d := d) κ R Kδ τ s) (eInit κ σ jx jy) (rho D g).1 (segLenPairing g) ξ)
      (ENNReal.ofReal q) (normLGFLaw d) ≤
      ENNReal.ofReal (W0 (d := d) K κ q * τ ^ (-(4 * (d : ℝ) / q)) * (3 * C' * δ2 * τ ^ (3 / 4 : ℝ))) := by
  have hτ := P.τpos
  refine (err_family_le hD (one_le_q hq) (hE (3 * τ) (by positivity)) _ _ hok).trans ?_
  have hM := M_nonneg (q := q) P hK
  calc _ ≤ ENNReal.ofReal (W0 (d := d) K κ q * τ ^ (-(4 * (d : ℝ) / q)) * cc ^ 0) *
        (((1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C' * δ2 * (3 * τ) ^ (3 / 4 : ℝ))) := by
        exact mul_le_mul' (cardS0_rpow P hK hKR hq) le_rfl
    _ ≤ _ := by
        rw [Nat.cast_one, one_mul, pow_zero, mul_one, ← ENNReal.ofReal_mul hM]
        apply ENNReal.ofReal_le_ofReal
        have := three_rpow_le hτ
        have : C' * δ2 * (3 * τ) ^ (3 / 4 : ℝ) ≤ 3 * C' * δ2 * τ ^ (3 / 4 : ℝ) := by
          have h0 : 0 ≤ C' * δ2 := mul_nonneg hC' hδ2
          nlinarith
        exact mul_le_mul_of_nonneg_left this hM

theorem levelE_le (e : ℕ → (Fin 3 → Rd d) × (Fin 3 → Rd d) → Fin 2 → Rd d × Rd d)
    (hok : ∀ n, ∀ i ∈ SS (d := d) κ R Kδ τ s n, ∀ j, EOK (rE (d := d) κ τ n) (e n i j)) :
    eLpNorm (fun g => ∑' n, ES (SS (d := d) κ R Kδ τ s n) (e n) (rho D g).1 (segLenPairing g) ξ)
      (ENNReal.ofReal q) (normLGFLaw d) ≤
      ENNReal.ofReal (W0 (d := d) K κ q * τ ^ (-(4 * (d : ℝ) / q)) *
        (2 * ((2 + 2 * √(d : ℝ)) * C' * δ2 * τ ^ (3 / 4 : ℝ))) / (1 - cc * th)) := by
  have hτ := P.τpos; have hκ := P.κpos
  have hq1 := one_le_q hq
  have hM := M_nonneg (q := q) P hK
  refine (eLpNorm_tsum_le (fun n => (measurable_ES hD _ _ ξ).aemeasurable) hq1).trans ?_
  apply series_bound hM (by positivity) (by positivity) th_nonneg cc_th_lt 2
  intro n
  have hr : 0 ≤ rE (d := d) κ τ n := by
    have := Real.rpow_nonneg (Chain.chainLen_nonneg hκ.le n) (3 / 4 : ℝ)
    simp only [rE]; positivity
  refine (err_family_le hD hq1 (hE _ hr) _ _ (hok n)).trans ?_
  refine mul_le_mul' (cardSS_rpow P hK hKR hq n) (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
  have := rE_rpow_le (d := d) hκ (by linarith [P.κle]) hτ n
  have h0 : 0 ≤ C' * δ2 := mul_nonneg hC' hδ2
  calc C' * δ2 * rE (d := d) κ τ n ^ (3 / 4 : ℝ) ≤ C' * δ2 * ((2 + 2 * √(d : ℝ)) * τ ^ (3 / 4 : ℝ) * th ^ n) :=
        mul_le_mul_of_nonneg_left this h0
    _ = _ := by ring

end E

section Dfct

variable {C₅ : ℝ} (hC₅ : 0 ≤ C₅)
  (hT : ∀ a b c : Rd d, ‖a‖ ≤ 3 → ‖b‖ ≤ 3 → ‖c‖ ≤ 3 → a ≠ c →
      eLpNorm (fun g => dfct (segLenPairing g) a b c) 2 (normLGFLaw d) ≤
        ENNReal.ofReal (C₅ * Real.sqrt (‖a - c‖ * infDist b (segment ℝ a c)) +
          C₅ * infDist b (segment ℝ a c) * Real.sqrt (Real.log (Real.exp 1 + 1 / ‖a - c‖))))
include hC₅ hT

theorem levelD_le (hd : 2 ≤ d) {k : ℕ} (t : ℕ → (Fin 3 → Rd d) × (Fin 3 → Rd d) → Fin k → Rd d × Rd d × Rd d)
    (hok : ∀ n, ∀ i ∈ SS (d := d) κ R Kδ τ s n, ∀ j,
      DOK (τ / 8) (3 * τ) (3 * (√(d : ℝ) * mm κ R n)) (t n i j)) :
    eLpNorm (fun g => ∑' n, DS (SS (d := d) κ R Kδ τ s n) (t n) (segLenPairing g))
      (ENNReal.ofReal q) (normLGFLaw d) ≤
      ENNReal.ofReal (W0 (d := d) K κ q * τ ^ (-(4 * (d : ℝ) / q)) *
        (k * (12 * C₅ * Real.sqrt (q + 1) *
          (Real.sqrt (τ * R) + R * Real.sqrt (Real.log (Real.exp 1 / τ))))) / (1 - cc * th)) := by
  have hτ := P.τpos; have hκ := P.κpos; have hR := P.Rpos
  have hq1 := one_le_q hq
  have hM := M_nonneg (q := q) P hK
  refine (eLpNorm_tsum_le (fun n => (measurable_DS _ _).aemeasurable) hq1).trans ?_
  apply series_bound hM (by positivity) (by positivity) th_nonneg cc_th_lt k
  intro n
  have hH : 0 ≤ 3 * (√(d : ℝ) * mm κ R n) :=
    mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (Chain.chainMesh_pos hκ hR n).le)
  refine (dfct_family_le hd hC₅ hT hq1 (by positivity) hH _ _ (hok n)).trans ?_
  exact mul_le_mul' (cardSS_rpow P hK hKR hq n) (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (dterm_le P hC₅ n)))

theorem initT_le (hd : 2 ≤ d)
    (hok : ∀ i ∈ S0 (d := d) κ R Kδ τ s, ∀ j, DOK (τ / 8) (3 * τ) (4 * R) (tInit i j)) :
    eLpNorm (fun g => DS (S0 (d := d) κ R Kδ τ s) tInit (segLenPairing g)) (ENNReal.ofReal q) (normLGFLaw d) ≤
      ENNReal.ofReal (W0 (d := d) K κ q * τ ^ (-(4 * (d : ℝ) / q)) *
        (16 * C₅ * Real.sqrt (q + 1) * (Real.sqrt (τ * R) + R * Real.sqrt (Real.log (Real.exp 1 / τ))))) := by
  have hτ := P.τpos; have hR := P.Rpos
  have hq1 := one_le_q hq
  have hM := M_nonneg (q := q) P hK
  refine (dfct_family_le hd hC₅ hT hq1 (by positivity) (by positivity) _ _ hok).trans ?_
  calc _ ≤ ENNReal.ofReal (W0 (d := d) K κ q * τ ^ (-(4 * (d : ℝ) / q)) * cc ^ 0) *
        (((1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (16 * C₅ * Real.sqrt (q + 1) *
          (Real.sqrt (τ * R) + R * Real.sqrt (Real.log (Real.exp 1 / τ))) * th ^ 0)) := by
        exact mul_le_mul' (cardS0_rpow P hK hKR hq)
          (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (t0term_le hτ P.τle hR hC₅)))
    _ = _ := by
        rw [Nat.cast_one, one_mul, pow_zero, mul_one, pow_zero, mul_one, ← ENNReal.ofReal_mul hM]

end Dfct

end Bounds

end L81

namespace L81

theorem eLpNorm_add6_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f1 f2 f3 f4 f5 f6 : Ω → ℝ≥0∞}
    (h1 : Measurable f1) (h2 : Measurable f2) (h3 : Measurable f3) (h4 : Measurable f4) (h5 : Measurable f5)
    (h6 : Measurable f6) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω => f1 ω + f2 ω + f3 ω + f4 ω + f5 ω + f6 ω) (ENNReal.ofReal q) μ ≤
      eLpNorm f1 (ENNReal.ofReal q) μ + eLpNorm f2 (ENNReal.ofReal q) μ + eLpNorm f3 (ENNReal.ofReal q) μ +
      eLpNorm f4 (ENNReal.ofReal q) μ + eLpNorm f5 (ENNReal.ofReal q) μ + eLpNorm f6 (ENNReal.ofReal q) μ := by
  refine (eLpNorm_add_le' ((((h1.add h2).add h3).add h4).add h5).aemeasurable h6.aemeasurable hq).trans ?_
  refine add_le_add ?_ le_rfl
  refine (eLpNorm_add_le' (((h1.add h2).add h3).add h4).aemeasurable h5.aemeasurable hq).trans ?_
  refine add_le_add ?_ le_rfl
  refine (eLpNorm_add_le' ((h1.add h2).add h3).aemeasurable h4.aemeasurable hq).trans ?_
  refine add_le_add ?_ le_rfl
  refine (eLpNorm_add_le' (h1.add h2).aemeasurable h3.aemeasurable hq).trans ?_
  exact add_le_add (eLpNorm_add_le' h1.aemeasurable h2.aemeasurable hq) le_rfl

theorem eLpNorm_add5_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f1 f2 f3 f4 f5 : Ω → ℝ≥0∞}
    (h1 : Measurable f1) (h2 : Measurable f2) (h3 : Measurable f3) (h4 : Measurable f4) (h5 : Measurable f5)
    {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω => f1 ω + f2 ω + f3 ω + f4 ω + f5 ω) (ENNReal.ofReal q) μ ≤
      eLpNorm f1 (ENNReal.ofReal q) μ + eLpNorm f2 (ENNReal.ofReal q) μ + eLpNorm f3 (ENNReal.ofReal q) μ +
      eLpNorm f4 (ENNReal.ofReal q) μ + eLpNorm f5 (ENNReal.ofReal q) μ := by
  refine (eLpNorm_add_le' (((h1.add h2).add h3).add h4).aemeasurable h5.aemeasurable hq).trans ?_
  refine add_le_add ?_ le_rfl
  refine (eLpNorm_add_le' ((h1.add h2).add h3).aemeasurable h4.aemeasurable hq).trans ?_
  refine add_le_add ?_ le_rfl
  refine (eLpNorm_add_le' (h1.add h2).aemeasurable h3.aemeasurable hq).trans ?_
  exact add_le_add (eLpNorm_add_le' h1.aemeasurable h2.aemeasurable hq) le_rfl

/-- The choice of `κ` (G p. 24: "choose `κ` small enough that `C κ^{1/2} ≤ η/3`"). -/
theorem kappa_facts (hd : 0 < d) {η : ℝ} (hη : 0 < η) :
    let κ := min (1 / 8 : ℝ) (min (1 / (d : ℝ) ^ 2) ((η / (288 * d)) ^ 2))
    0 < κ ∧ κ ≤ 1 / 8 ∧ √(d : ℝ) * κ ^ (3 / 4 : ℝ) ≤ 1 ∧
      ∀ τ R : ℝ, 0 < τ → 3 * (96 * d * (R ^ 2 / τ) * κ ^ (1 / 2 : ℝ)) ≤ η * R ^ 2 / τ := by
  intro κ
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hκ : 0 < κ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hκ8 : κ ≤ 1 / 8 := min_le_left _ _
  have hκd : κ ≤ 1 / (d : ℝ) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκη : κ ≤ (η / (288 * d)) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsq : κ ^ (1 / 2 : ℝ) = √κ := (Real.sqrt_eq_rpow κ).symm
  refine ⟨hκ, hκ8, ?_, ?_⟩
  · have k1 : κ ^ (3 / 4 : ℝ) ≤ κ ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hκ (by linarith) (by norm_num)
    have k2 : √κ ≤ 1 / d := by
      rw [show (1 / (d : ℝ)) = √((1 / (d : ℝ)) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by rw [div_pow, one_pow]; exact hκd)
    have k3 : √(d : ℝ) ≤ d := Real.sqrt_le_iff.2 ⟨hd'.le, by nlinarith⟩
    rw [hsq] at k1
    calc √(d : ℝ) * κ ^ (3 / 4 : ℝ) ≤ d * (1 / d) := by
          apply mul_le_mul k3 (k1.trans k2) (by positivity) hd'.le
      _ = 1 := by field_simp
  · intro τ R hτ
    rw [hsq]
    have k2 : √κ ≤ η / (288 * d) := by
      rw [show η / (288 * (d : ℝ)) = √((η / (288 * (d : ℝ))) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt hκη
    have h0 : 0 ≤ 96 * d * (R ^ 2 / τ) := by positivity
    calc 3 * (96 * d * (R ^ 2 / τ) * √κ) ≤ 3 * (96 * d * (R ^ 2 / τ) * (η / (288 * d))) := by gcongr
      _ = η * R ^ 2 / τ := by field_simp; ring

end L81

namespace L81

/-- The constant of the `U` bound. -/
abbrev CUc (K κ q C' : ℝ) : ℝ :=
  W0 (d := d) K κ q * (9 * C' + 3 * (2 * ((2 + 2 * √(d : ℝ)) * C')) / (1 - cc * th))

/-- The constant of the `V` bound. -/
abbrev CVc (K κ q C₅ : ℝ) : ℝ := W0 (d := d) K κ q * (C₅ * Real.sqrt (q + 1) * (16 + 144 / (1 - cc * th)))

/-- **The `Lq` bound for `U`** (G p. 24, the metric-error sums). -/
theorem U_total {κ τ R Kδ s K q : ℝ} (P : Par (d := d) κ τ R Kδ s) (hK : 1 ≤ K) (hKR : Kδ * √τ ≤ K * R)
    (hq : 64 * ((d : ℝ) + 1) ≤ q) {D : DistRd d → ContMetric d} (hDm : Measurable D) {ξ C' : ℝ} (hC' : 0 ≤ C')
    (hδ2 : 0 ≤ (ξ ^ (2 / 3 : ℝ)) ^ 2)
    (hE' : ∀ r : ℝ, 0 ≤ r → ∀ x y : Rd d, ‖x‖ ≤ 3 → ‖y‖ ≤ 3 → ‖x - y‖ ≤ r →
      eLpNorm (fun g => errF (rho D g).1 (segLenPairing g) ξ x y) (ENNReal.ofReal q) (normLGFLaw d) ≤
        ENNReal.ofReal (C' * (ξ ^ (2 / 3 : ℝ)) ^ 2 * r ^ (3 / 4 : ℝ))) :
    eLpNorm (fun g => Uf κ R Kδ τ s (rho D g).1 (segLenPairing g) ξ) (ENNReal.ofReal q) (normLGFLaw d) ≤
      ENNReal.ofReal (CUc (d := d) K κ q C' * (ξ ^ (2 / 3 : ℝ)) ^ 2 * τ ^ ((3 / 4 : ℝ) - 4 * d / q)) := by
  have hτ := P.τpos
  have hq1 := one_le_q hq
  have hcθ : 0 < 1 - cc * th := by linarith [cc_th_lt]
  set CU := CUc (d := d) K κ q C' with hCU
  have m1 := measurable_ES hDm (S0 (d := d) κ R Kδ τ s) (eInit κ (-1) 0 1) ξ
  have m2 := measurable_ES hDm (S0 (d := d) κ R Kδ τ s) (eInit κ (-1) 1 2) ξ
  have m3 := measurable_ES hDm (S0 (d := d) κ R Kδ τ s) (eInit κ 1 0 2) ξ
  have m4 : Measurable fun g => ∑' n, ES (SS (d := d) κ R Kδ τ s n) (eOut κ n 0 1) (rho D g).1 (segLenPairing g) ξ :=
    Measurable.tsum fun n => measurable_ES hDm (SS (d := d) κ R Kδ τ s n) (eOut κ n 0 1) ξ
  have m5 : Measurable fun g => ∑' n, ES (SS (d := d) κ R Kδ τ s n) (eOut κ n 1 2) (rho D g).1 (segLenPairing g) ξ :=
    Measurable.tsum fun n => measurable_ES hDm (SS (d := d) κ R Kδ τ s n) (eOut κ n 1 2) ξ
  have m6 : Measurable fun g => ∑' n, ES (SS (d := d) κ R Kδ τ s n) (eIn κ n 0 2) (rho D g).1 (segLenPairing g) ξ :=
    Measurable.tsum fun n => measurable_ES hDm (SS (d := d) κ R Kδ τ s n) (eIn κ n 0 2) ξ
  unfold Uf
  have hM := M_nonneg (q := q) P hK
  set M := W0 (d := d) K κ q * τ ^ (-(4 * (d : ℝ) / q)) with hMdef
  set A := 3 * C' * (ξ ^ (2 / 3 : ℝ)) ^ 2 * τ ^ (3 / 4 : ℝ) with hAdef
  set B := 2 * ((2 + 2 * √(d : ℝ)) * C' * (ξ ^ (2 / 3 : ℝ)) ^ 2 * τ ^ (3 / 4 : ℝ)) with hBdef
  have hA : 0 ≤ M * A := by positivity
  have hB : 0 ≤ M * B / (1 - cc * th) := by positivity
  have b1 := initE_le P hK hKR hq hDm hC' hδ2 hE' (σ := -1) (jx := 0) (jy := 1) (fun i hi j => eInit_az_ok P hi j)
  have b2 := initE_le P hK hKR hq hDm hC' hδ2 hE' (σ := -1) (jx := 1) (jy := 2) (fun i hi j => eInit_zb_ok P hi j)
  have b3 := initE_le P hK hKR hq hDm hC' hδ2 hE' (σ := 1) (jx := 0) (jy := 2) (fun i hi j => eInit_ab_ok P hi j)
  have b4 := levelE_le P hK hKR hq hDm hC' hδ2 hE' (fun n => eOut κ n 0 1) (fun n i hi j => eOut_az_ok P hi j)
  have b5 := levelE_le P hK hKR hq hDm hC' hδ2 hE' (fun n => eOut κ n 1 2) (fun n i hi j => eOut_zb_ok P hi j)
  have b6 := levelE_le P hK hKR hq hDm hC' hδ2 hE' (fun n => eIn κ n 0 2) (fun n i hi j => eIn_ab_ok P hi j)
  refine (eLpNorm_add6_le m1 m2 m3 m4 m5 m6 hq1).trans ?_
  refine (add_ofReal_le (add_ofReal_le (add_ofReal_le (add_ofReal_le (add_ofReal_le b1 b2 hA hA) b3
    (by positivity) hA) b4 (by positivity) hB) b5 (by positivity) hB) b6 (by positivity) hB).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hsplit : τ ^ ((3 / 4 : ℝ) - 4 * d / q) = τ ^ (3 / 4 : ℝ) * τ ^ (-(4 * (d : ℝ) / q)) := by
    rw [sub_eq_add_neg, Real.rpow_add hτ]
  have e : M * A + M * A + M * A + M * B / (1 - cc * th) + M * B / (1 - cc * th) + M * B / (1 - cc * th) =
      CU * (ξ ^ (2 / 3 : ℝ)) ^ 2 * τ ^ ((3 / 4 : ℝ) - 4 * d / q) := by
    rw [hsplit, hMdef, hAdef, hBdef, hCU, CUc]; field_simp; ring
  rw [e]

/-- **The `Lq` bound for `V`** (G pp. 24–25, the defect sums and the triple chain). -/
theorem V_total {κ τ R Kδ s K q : ℝ} (P : Par (d := d) κ τ R Kδ s) (hK : 1 ≤ K) (hKR : Kδ * √τ ≤ K * R)
    (hq : 64 * ((d : ℝ) + 1) ≤ q) {C₅ : ℝ} (hC₅0 : 0 ≤ C₅)
    (hT : ∀ a b c : Rd d, ‖a‖ ≤ 3 → ‖b‖ ≤ 3 → ‖c‖ ≤ 3 → a ≠ c →
      eLpNorm (fun g => dfct (segLenPairing g) a b c) 2 (normLGFLaw d) ≤
        ENNReal.ofReal (C₅ * Real.sqrt (‖a - c‖ * infDist b (segment ℝ a c)) +
          C₅ * infDist b (segment ℝ a c) * Real.sqrt (Real.log (Real.exp 1 + 1 / ‖a - c‖))))
    (hd : 2 ≤ d) :
    eLpNorm (fun g => Vf κ R Kδ τ s (segLenPairing g)) (ENNReal.ofReal q) (normLGFLaw d) ≤
      ENNReal.ofReal (CVc (d := d) K κ q C₅ * τ ^ (-(4 * (d : ℝ) / q)) *
        (Real.sqrt (τ * R) + R * Real.sqrt (Real.log (Real.exp 1 / τ)))) := by
  have hτ := P.τpos; have hR := P.Rpos
  have hq1 := one_le_q hq
  have hcθ : 0 < 1 - cc * th := by linarith [cc_th_lt]
  set CV := CVc (d := d) K κ q C₅ with hCV
  have v1 : Measurable fun g : DistRd d => ∑' n, DS (SS (d := d) κ R Kδ τ s n) (dOut κ n 0 1) (segLenPairing g) :=
    Measurable.tsum fun n => measurable_DS (SS (d := d) κ R Kδ τ s n) (dOut κ n 0 1)
  have v2 : Measurable fun g : DistRd d => ∑' n, DS (SS (d := d) κ R Kδ τ s n) (dOut κ n 1 2) (segLenPairing g) :=
    Measurable.tsum fun n => measurable_DS (SS (d := d) κ R Kδ τ s n) (dOut κ n 1 2)
  have v3 : Measurable fun g : DistRd d => ∑' n, DS (SS (d := d) κ R Kδ τ s n) (dIn κ n 0 2) (segLenPairing g) :=
    Measurable.tsum fun n => measurable_DS (SS (d := d) κ R Kδ τ s n) (dIn κ n 0 2)
  have v4 := measurable_DS (S0 (d := d) κ R Kδ τ s) tInit
  have v5 : Measurable fun g : DistRd d => ∑' n, DS (SS (d := d) κ R Kδ τ s n) (tFam (d := d)) (segLenPairing g) :=
    Measurable.tsum fun n => measurable_DS (SS (d := d) κ R Kδ τ s n) (tFam (d := d))
  have hM := M_nonneg (q := q) P hK
  set M := W0 (d := d) K κ q * τ ^ (-(4 * (d : ℝ) / q)) with hMdef
  set BV := Real.sqrt (τ * R) + R * Real.sqrt (Real.log (Real.exp 1 / τ)) with hBVdef
  have hBV : 0 ≤ BV := by positivity
  have c1 := levelD_le P hK hKR hq hC₅0 hT hd (fun n => dOut κ n 0 1) (fun n i hi j => dOut_az_ok P hi j)
  have c2 := levelD_le P hK hKR hq hC₅0 hT hd (fun n => dOut κ n 1 2) (fun n i hi j => dOut_zb_ok P hi j)
  have c3 := levelD_le P hK hKR hq hC₅0 hT hd (fun n => dIn κ n 0 2) (fun n i hi j => dIn_ab_ok P hi j)
  have c4 := initT_le P hK hKR hq hC₅0 hT hd (fun i hi j => tInit_ok P hi j)
  have c5 := levelD_le P hK hKR hq hC₅0 hT hd (fun _ => tFam (d := d)) (fun n i hi j => tFam_ok P hi j)
  have hX : 0 ≤ 12 * C₅ * √(q + 1) * BV := by positivity
  have p2 : 0 ≤ M * (((2 : ℕ) : ℝ) * (12 * C₅ * √(q + 1) * BV)) / (1 - cc * th) :=
    div_nonneg (mul_nonneg hM (mul_nonneg (Nat.cast_nonneg 2) hX)) hcθ.le
  have p6 : 0 ≤ M * (((6 : ℕ) : ℝ) * (12 * C₅ * √(q + 1) * BV)) / (1 - cc * th) :=
    div_nonneg (mul_nonneg hM (mul_nonneg (Nat.cast_nonneg 6) hX)) hcθ.le
  have p16 : 0 ≤ M * (16 * C₅ * √(q + 1) * BV) := by
    have : 0 ≤ 16 * C₅ * √(q + 1) * BV := by positivity
    exact mul_nonneg hM this
  unfold Vf
  refine (eLpNorm_add5_le v1 v2 v3 v4 v5 hq1).trans ?_
  refine (add_ofReal_le (add_ofReal_le (add_ofReal_le (add_ofReal_le c1 c2 p2 p2) c3
    (add_nonneg p2 p2) p2) c4 (add_nonneg (add_nonneg p2 p2) p2) p16) c5
    (add_nonneg (add_nonneg (add_nonneg p2 p2) p2) p16) p6).trans ?_
  apply ENNReal.ofReal_le_ofReal
  simp only [Nat.cast_ofNat]
  have e : M * (2 * (12 * C₅ * √(q + 1) * BV)) / (1 - cc * th) +
      M * (2 * (12 * C₅ * √(q + 1) * BV)) / (1 - cc * th) +
      M * (2 * (12 * C₅ * √(q + 1) * BV)) / (1 - cc * th) + M * (16 * C₅ * √(q + 1) * BV) +
      M * (6 * (12 * C₅ * √(q + 1) * BV)) / (1 - cc * th) = CV * τ ^ (-(4 * (d : ℝ) / q)) * BV := by
    rw [hMdef, hCV, CVc]; ring
  rw [e]

end L81

/-! ## Lemma 8.1 -/

/-- **G Lemma 8.1** (a triangle with three variable endpoints; packet G2-P8b). Fix `K ≥ 1`, `q ≥ 64(d+1)` and `η > 0`.
For `ξ` small (depending on `K, q, η`), every strong `D` at `ξ`, `0 < τ ≤ 1`, `s ∈ [0, 1 - τ]` and
`δ√τ ≤ R ≤ τ/100` (`δ = ξ^{2/3}`), there are measurable `U, V ≥ 0` with, almost surely, simultaneously over all triples
`a = (s, u)`, `z = (s + τ/2, w)`, `b = (s + τ, v)` with `|u|, |w|, |v| ≤ Kδ`, `|v - u| ≤ τ`, `|w - (u+v)/2| ≤ 2R`,
`ρ(a,z) + ρ(z,b) - ρ(a,b) ≥ |a-z| + |z-b| - |a-b| - ηR²/τ - U - ξV`, and
`‖U‖_q ≤ C δ² τ^{3/4 - 4d/q}`, `‖V‖_q ≤ C τ^{-4d/q} (√(τR) + R √(log(e/τ)))`. -/
theorem lemma81_threePoint (hd : 2 ≤ d) (hE : Expansion81Stmt d) :
    ∀ K : ℝ, 1 ≤ K → ∀ q : ℝ, 64 * ((d : ℝ) + 1) ≤ q → ∀ η : ℝ, 0 < η →
    ∃ C ξ₃ : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ τ s R : ℝ, 0 < τ → τ ≤ 1 → 0 ≤ s → s ≤ 1 - τ → ξ ^ (2 / 3 : ℝ) * Real.sqrt τ ≤ R → R ≤ τ / 100 →
      ∃ U V : DistRd d → ℝ≥0∞, Measurable U ∧ Measurable V ∧
        (∀ᵐ g ∂(normLGFLaw d), ∀ a z b : Rd d,
          horiz a = s → horiz z = s + τ / 2 → horiz b = s + τ →
          ‖transv a‖ ≤ K * ξ ^ (2 / 3 : ℝ) → ‖transv z‖ ≤ K * ξ ^ (2 / 3 : ℝ) →
          ‖transv b‖ ≤ K * ξ ^ (2 / 3 : ℝ) →
          ‖transv b - transv a‖ ≤ τ → ‖transv z - (1 / 2 : ℝ) • (transv a + transv b)‖ ≤ 2 * R →
          ENNReal.ofReal (‖a - z‖ + ‖z - b‖ - ‖a - b‖ - η * R ^ 2 / τ -
            ((rho D g).1 (a, z) + (rho D g).1 (z, b) - (rho D g).1 (a, b))) ≤
            U g + ENNReal.ofReal ξ * V g) ∧
        eLpNorm U (ENNReal.ofReal q) (normLGFLaw d) ≤
          ENNReal.ofReal (C * (ξ ^ (2 / 3 : ℝ)) ^ 2 * τ ^ ((3 / 4 : ℝ) - 4 * d / q)) ∧
        eLpNorm V (ENNReal.ofReal q) (normLGFLaw d) ≤
          ENNReal.ofReal (C * τ ^ (-(4 * (d : ℝ) / q)) *
            (Real.sqrt (τ * R) + R * Real.sqrt (Real.log (Real.exp 1 / τ)))) := by
  open L81 in
  intro K hK q hq η hη
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq2 : 2 ≤ q := by linarith
  have hq1 : 1 ≤ q := by linarith
  obtain ⟨C₈, ξ₈, hξ₈, hC₈⟩ := hE q hq2
  obtain ⟨C₅, hC₅0, hC₅⟩ := lemma52_triangle_nonneg hd 3
  have hT : ∀ a b c : Rd d, ‖a‖ ≤ 3 → ‖b‖ ≤ 3 → ‖c‖ ≤ 3 → a ≠ c →
      eLpNorm (fun g => dfct (segLenPairing g) a b c) 2 (normLGFLaw d) ≤
        ENNReal.ofReal (C₅ * Real.sqrt (‖a - c‖ * infDist b (segment ℝ a c)) +
          C₅ * infDist b (segment ℝ a c) * Real.sqrt (Real.log (Real.exp 1 + 1 / ‖a - c‖))) :=
    fun a b c ha hb hc hac => hC₅ a b c (mem_closedBall_zero_iff.2 ha) (mem_closedBall_zero_iff.2 hb)
      (mem_closedBall_zero_iff.2 hc) hac
  obtain ⟨hκ, hκ8, hdκ, hΛ⟩ := kappa_facts hd0 hη
  set κ : ℝ := min (1 / 8 : ℝ) (min (1 / (d : ℝ) ^ 2) ((η / (288 * d)) ^ 2)) with hκdef
  set C' : ℝ := max C₈ 0 with hC'def
  have hC' : 0 ≤ C' := le_max_right _ _
  have hcθ : 0 < 1 - cc * th := by linarith [cc_th_lt]
  have hW : 0 ≤ W0 (d := d) K κ q := by
    have : 0 ≤ 14 * K * κ ^ (-(3 / 4 : ℝ)) := by
      have := Real.rpow_nonneg hκ.le (-(3 / 4 : ℝ)); nlinarith
    positivity
  set CU : ℝ := CUc (d := d) K κ q C' with hCU
  set CV : ℝ := CVc (d := d) K κ q C₅ with hCV
  have hCU0 : 0 ≤ CU := by positivity
  have hCV0 : 0 ≤ CV := by positivity
  refine ⟨CU + CV, min ξ₈ ((1 / (2 * K)) ^ (3 / 2 : ℝ)),
    lt_min hξ₈ (Real.rpow_pos_of_pos (div_pos one_pos (by linarith)) _), ?_⟩
  intro ξ hξ D hD τ s R hτ hτ1 hs0 hs1 hR1 hR2
  have hξ0 : 0 < ξ := hξ.1
  have hξ8 : ξ ≤ ξ₈ := hξ.2.trans (min_le_left _ _)
  have hξK : ξ ≤ (1 / (2 * K)) ^ (3 / 2 : ℝ) := hξ.2.trans (min_le_right _ _)
  have hδ : 0 < ξ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hξ0 _
  have hKδ : K * ξ ^ (2 / 3 : ℝ) ≤ 1 / 2 := by
    have k1 : ξ ^ (2 / 3 : ℝ) ≤ ((1 / (2 * K)) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow hξ0.le hξK (by norm_num)
    have hK0 : 0 < K := by linarith
    rw [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one] at k1
    calc K * ξ ^ (2 / 3 : ℝ) ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left k1 hK0.le
      _ = 1 / 2 := by field_simp
  have hRpos : 0 < R := lt_of_lt_of_le (mul_pos hδ (Real.sqrt_pos.2 hτ)) hR1
  have P : Par (d := d) κ τ R (K * ξ ^ (2 / 3 : ℝ)) s :=
    ⟨hd0, hκ, hκ8, hdκ, hτ, hτ1, hs0, hs1, hRpos, hR2, by positivity, hKδ⟩
  have hKR : K * ξ ^ (2 / 3 : ℝ) * √τ ≤ K * R := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hR1 (by linarith)
  have hDm : Measurable D := hD.measurable
  have hE' := expansion_r (hC₈ ξ ⟨hξ0, hξ8⟩ D hD)
  have hδ2 : 0 ≤ (ξ ^ (2 / 3 : ℝ)) ^ 2 := by positivity
  -- the measurable pieces
  set Kδ := K * ξ ^ (2 / 3 : ℝ) with hKδdef
  have m1 := measurable_ES hDm (S0 (d := d) κ R Kδ τ s) (eInit κ (-1) 0 1) ξ
  have m2 := measurable_ES hDm (S0 (d := d) κ R Kδ τ s) (eInit κ (-1) 1 2) ξ
  have m3 := measurable_ES hDm (S0 (d := d) κ R Kδ τ s) (eInit κ 1 0 2) ξ
  have m4 : Measurable fun g => ∑' n, ES (SS (d := d) κ R Kδ τ s n) (eOut κ n 0 1) (rho D g).1 (segLenPairing g) ξ :=
    Measurable.tsum fun n => measurable_ES hDm (SS (d := d) κ R Kδ τ s n) (eOut κ n 0 1) ξ
  have m5 : Measurable fun g => ∑' n, ES (SS (d := d) κ R Kδ τ s n) (eOut κ n 1 2) (rho D g).1 (segLenPairing g) ξ :=
    Measurable.tsum fun n => measurable_ES hDm (SS (d := d) κ R Kδ τ s n) (eOut κ n 1 2) ξ
  have m6 : Measurable fun g => ∑' n, ES (SS (d := d) κ R Kδ τ s n) (eIn κ n 0 2) (rho D g).1 (segLenPairing g) ξ :=
    Measurable.tsum fun n => measurable_ES hDm (SS (d := d) κ R Kδ τ s n) (eIn κ n 0 2) ξ
  have v1 : Measurable fun g : DistRd d => ∑' n, DS (SS (d := d) κ R Kδ τ s n) (dOut κ n 0 1) (segLenPairing g) :=
    Measurable.tsum fun n => measurable_DS (SS (d := d) κ R Kδ τ s n) (dOut κ n 0 1)
  have v2 : Measurable fun g : DistRd d => ∑' n, DS (SS (d := d) κ R Kδ τ s n) (dOut κ n 1 2) (segLenPairing g) :=
    Measurable.tsum fun n => measurable_DS (SS (d := d) κ R Kδ τ s n) (dOut κ n 1 2)
  have v3 : Measurable fun g : DistRd d => ∑' n, DS (SS (d := d) κ R Kδ τ s n) (dIn κ n 0 2) (segLenPairing g) :=
    Measurable.tsum fun n => measurable_DS (SS (d := d) κ R Kδ τ s n) (dIn κ n 0 2)
  have v4 := measurable_DS (S0 (d := d) κ R Kδ τ s) tInit
  have v5 : Measurable fun g : DistRd d => ∑' n, DS (SS (d := d) κ R Kδ τ s n) (tFam (d := d)) (segLenPairing g) :=
    Measurable.tsum fun n => measurable_DS (SS (d := d) κ R Kδ τ s n) (tFam (d := d))
  refine ⟨fun g => Uf κ R Kδ τ s (rho D g).1 (segLenPairing g) ξ, fun g => Vf κ R Kδ τ s (segLenPairing g),
    ((((m1.add m2).add m3).add m4).add m5).add m6, (((v1.add v2).add v3).add v4).add v5, ?_, ?_, ?_⟩
  · -- the almost-sure pathwise inequality
    obtain ⟨hP, hh, -⟩ := normLGFLaw_spec d hd
    filter_upwards [(F.segPairing_spec d hd (normLGFLaw d) id hh).1] with g hg
    intro a z b h1 h2 h3 h4 h5 h6 h7 h8
    exact pathwise P (hΛ τ R hτ) (rho D g).2.toIsMetricFn (rho D g).1.continuous hg.1 hξ0.le
      ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · exact (U_total P hK hKR hq hDm hC' hδ2 hE').trans (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ (ξ ^ (2 / 3 : ℝ)) ^ 2 * τ ^ ((3 / 4 : ℝ) - 4 * d / q) := by positivity
      calc CU * (ξ ^ (2 / 3 : ℝ)) ^ 2 * τ ^ ((3 / 4 : ℝ) - 4 * d / q)
          = CU * ((ξ ^ (2 / 3 : ℝ)) ^ 2 * τ ^ ((3 / 4 : ℝ) - 4 * d / q)) := by ring
        _ ≤ (CU + CV) * ((ξ ^ (2 / 3 : ℝ)) ^ 2 * τ ^ ((3 / 4 : ℝ) - 4 * d / q)) :=
            mul_le_mul_of_nonneg_right (by linarith) this
        _ = _ := by ring))
  · exact (V_total P hK hKR hq hC₅0 hT hd).trans (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ τ ^ (-(4 * (d : ℝ) / q)) * (Real.sqrt (τ * R) + R * Real.sqrt (Real.log (Real.exp 1 / τ))) := by
        positivity
      calc CV * τ ^ (-(4 * (d : ℝ) / q)) * (Real.sqrt (τ * R) + R * Real.sqrt (Real.log (Real.exp 1 / τ)))
          = CV * (τ ^ (-(4 * (d : ℝ) / q)) * (Real.sqrt (τ * R) + R * Real.sqrt (Real.log (Real.exp 1 / τ)))) := by ring
        _ ≤ (CU + CV) * (τ ^ (-(4 * (d : ℝ) / q)) * (Real.sqrt (τ * R) + R * Real.sqrt (Real.log (Real.exp 1 / τ)))) :=
            mul_le_mul_of_nonneg_right (by linarith) this
        _ = _ := by ring))

/-- The landed G2-P8a `expansion81` (conditional on `Prop72Stmt d`, `Lemma74Stmt d`) implies the named hypothesis
`Expansion81Stmt d` (it is stronger: it also covers `x = y` and exports `C ≥ 0`). -/
theorem expansion81Stmt_of (hd : 2 ≤ d) (h72 : Prop72Stmt d) (h74 : Lemma74Stmt d) : Expansion81Stmt d := by
  intro q hq
  obtain ⟨ξ₃, C, hξ₃, -, hC⟩ := expansion81 hd h72 h74 q hq
  exact ⟨C, ξ₃, hξ₃, fun ξ hξ D hD x y hx hy _ => hC ξ hξ D hD x y hx hy⟩

/-- **G Lemma 8.1** with the input `(8.1)` discharged by the landed `expansion81`; it remains conditional only on G2-P7f's
named hypotheses `Prop72Stmt d` and `Lemma74Stmt d`. -/
theorem lemma81_threePoint_of (hd : 2 ≤ d) (h72 : Prop72Stmt d) (h74 : Lemma74Stmt d) :
    ∀ K : ℝ, 1 ≤ K → ∀ q : ℝ, 64 * ((d : ℝ) + 1) ≤ q → ∀ η : ℝ, 0 < η →
    ∃ C ξ₃ : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ τ s R : ℝ, 0 < τ → τ ≤ 1 → 0 ≤ s → s ≤ 1 - τ → ξ ^ (2 / 3 : ℝ) * Real.sqrt τ ≤ R → R ≤ τ / 100 →
      ∃ U V : DistRd d → ℝ≥0∞, Measurable U ∧ Measurable V ∧
        (∀ᵐ g ∂(normLGFLaw d), ∀ a z b : Rd d,
          horiz a = s → horiz z = s + τ / 2 → horiz b = s + τ →
          ‖transv a‖ ≤ K * ξ ^ (2 / 3 : ℝ) → ‖transv z‖ ≤ K * ξ ^ (2 / 3 : ℝ) →
          ‖transv b‖ ≤ K * ξ ^ (2 / 3 : ℝ) →
          ‖transv b - transv a‖ ≤ τ → ‖transv z - (1 / 2 : ℝ) • (transv a + transv b)‖ ≤ 2 * R →
          ENNReal.ofReal (‖a - z‖ + ‖z - b‖ - ‖a - b‖ - η * R ^ 2 / τ -
            ((rho D g).1 (a, z) + (rho D g).1 (z, b) - (rho D g).1 (a, b))) ≤
            U g + ENNReal.ofReal ξ * V g) ∧
        eLpNorm U (ENNReal.ofReal q) (normLGFLaw d) ≤
          ENNReal.ofReal (C * (ξ ^ (2 / 3 : ℝ)) ^ 2 * τ ^ ((3 / 4 : ℝ) - 4 * d / q)) ∧
        eLpNorm V (ENNReal.ofReal q) (normLGFLaw d) ≤
          ENNReal.ofReal (C * τ ^ (-(4 * (d : ℝ) / q)) *
            (Real.sqrt (τ * R) + R * Real.sqrt (Real.log (Real.exp 1 / τ)))) :=
  lemma81_threePoint hd (expansion81Stmt_of hd h72 h74)

end SmallParameterAllDim.G

#print axioms SmallParameterAllDim.G.lemma81_threePoint
#print axioms SmallParameterAllDim.G.lemma81_threePoint_of
#print axioms SmallParameterAllDim.G.L81.pathwise
#print axioms SmallParameterAllDim.G.L81.U_total
#print axioms SmallParameterAllDim.G.L81.V_total
