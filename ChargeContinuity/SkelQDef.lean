import ChargeContinuity.SkelDef2
import ChargeContinuity.SkelPDef
import ChargeContinuity.Q3

/-!
# Words of Section 6 (`StQ1` to `StQ10`)

`M` is the primary metric `D = D_t`, `N` the secondary metric `E = D_s`. A weight `w` on `𝓥` is `e^{tf}`; `D^f = e^{tf}·D`.

| notation | Lean |
|---|---|
| `𝓥 = {1/200 < \|z\| < 12}`, compact `F = {1/150 ≤ \|z\| ≤ 11}`, at `(z,r)` | `insp z r`, `inspC z r` |
| shift `f((· - z)/r)`; weight `e^{tf}` | `mvf f z r`; `ew t f` |
| "path which is a geodesic for comparisons in `𝓥`", for `w·M` | `IsVis M w z r P u v`: the time is the length; only the internal metric in `𝓥` is used |
| first and last visit to `F`; "the span at radius 5 is at most `A`" | `fstV`, `lstV`; `SpanLe P u v z r A` |
| the two alternatives of (ii) | `QActive`, `QSkip` (Section 7 has its own `Active`, `Skip` for the metrics of the changed field) |
| conclusion of Proposition 6.1 for one pair of metrics | `TwoEnt` |
| regular at `t` and at `s` with data `≤ Λ` (margin `1/Λ`, height `Λ`, depth `Λ`) | `Reg2 φ g χ t s Λ` |
| contacts of `StQ1` | `IsCtc` |
| successful trial of `Q2b`(b), `h₀ = a_* = 1/Λ` | `Trial` |
| exterior path of `StQ4`, stopped at small distances from the entrance | `ExtPath` |
| lead of `StQ4` | `LeadPath` |
| `γ_±` with the two stopping times, of `Q5b` | `Door` |
| requirement (a), (b) on the height `B` of `Q5b` | `Barr` |
| the opening radius `ι` of `Q5b` | `Snap` |
| the numbers `v, A₀, a₀, …, ι`; (6.4) | `QNum`, `QNum.Ok` |
| all geometric objects belonging to one pair of contacts | `QGeo`, `QPkg` |
| specifications (i), (ii), (iii) of the multiplier `m` | `IsMult` |
| (6.5) | `IsNear` |

One number `Λ` bounds several data at once (`1/Λ ≤ ·`, `· ≤ Λ`): all these conditions become weaker when `Λ` grows, except where it is said.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open scoped Distributions ENNReal NNReal RealInnerProductSpace

namespace ChargeContinuity.Skel

variable {d : ℕ}

/-! ### Regions, shifts, visiting paths -/

/-- **`𝓥_{z,r} = {r/200 < |x - z| < 12 r}`**, the inspection region -/
def insp (z : Space d) (r : ℝ) : Set (Space d) := oband .round z r (1 / 200) 12
/-- the compact region `{r/150 ≤ |x - z| ≤ 11 r} ⊂ 𝓥_{z,r}` in which all replacements are made -/
def inspC (z : Space d) (r : ℝ) : Set (Space d) := cband .round z r (1 / 150) 11

theorem inspC_subset (z : Space d) {r : ℝ} (hr : 0 < r) : inspC z r ⊆ insp z r := fun x hx => by
  constructor
  · exact lt_of_lt_of_le (by linarith) hx.1
  · exact lt_of_le_of_lt hx.2 (by linarith)

/-- the shift `f((· - z)/r)` -/
def mvf (f : Space d → ℝ) (z : Space d) (r : ℝ) : Space d → ℝ := fun x => f (r⁻¹ • (x - z))
@[simp] theorem mvf_unit (f : Space d → ℝ) : mvf f 0 1 = f := by ext x; simp [mvf]

/-- the weight `e^{tf}` -/
def ew (t : ℝ) (f : Space d → ℝ) : Space d → ℝ := fun x => Real.exp (t * f x)
@[simp] theorem ew_zero (t : ℝ) : ew t (fun _ : Space d => 0) = fun _ => 1 := by ext x; simp [ew]

/-- **A visiting path for `w·M` at `(z,r)`** (Section 6: "geodesic for local comparisons"). A Euclidean continuous path `P` on `[u,v]` with both ends outside `B(z,5r)`, whose time is its length: a subarc inside `𝓥` has `w`-length equal to its time, and between
two times at which `P` is in `𝓥` at most the `(w·M)`-distance of the two points inside `𝓥` elapses. `P` may leave `𝓥`, also through the hole; what happens there is not described. So the notion uses only the internal metric of `M` in `𝓥` and `w` on `𝓥`: this is
"both assertions remain valid with other changes of field outside `𝓥`". A minimizing path of any metric `w'·M` with `w' = w` on `𝓥`, parametrized by its length, is a visiting path. -/
structure IsVis (M : ExtMetric (Space d)) (w : Space d → ℝ) (z : Space d) (r : ℝ) (P : ℝ → Space d) (u v : ℝ) : Prop where
  le : u ≤ v
  cont : ContinuousOn P (Icc u v)
  left : 5 * r ≤ ‖P u - z‖
  right : 5 * r ≤ ‖P v - z‖
  time : ∀ s s', u ≤ s → s ≤ s' → s' ≤ v → MapsTo P (Icc s s') (insp z r) → wlen M w P s s' = ENNReal.ofReal (s' - s)
  geo : ∀ s s', u ≤ s → s ≤ s' → s' ≤ v → P s ∈ insp z r → P s' ∈ insp z r → ENNReal.ofReal (s' - s) ≤ wdist M w (insp z r) (P s) (P s')

/-- the first time in `F` -/
def fstV (P : ℝ → Space d) (u v : ℝ) (F : Set (Space d)) : ℝ := sInf (visits P u v F)
/-- the last time in `F` -/
def lstV (P : ℝ → Space d) (u v : ℝ) (F : Set (Space d)) : ℝ := sSup (visits P u v F)

/-- **"of span at most `A`"**: at most the time `A` passes between any two visits to `B̄(z,5r)` -/
def SpanLe (P : ℝ → Space d) (u v : ℝ) (z : Space d) (r A : ℝ) : Prop := ∀ s ∈ visits P u v (Metric.closedBall z (5 * r)), ∀ s' ∈ visits P u v (Metric.closedBall z (5 * r)), s' - s ≤ A

theorem SpanLe.mono {P : ℝ → Space d} {u v : ℝ} {z : Space d} {r A A' : ℝ} (h : SpanLe P u v z r A) (hA : A ≤ A') : SpanLe P u v z r A' := fun s hs s' hs' => (h s hs s' hs').trans hA

/-- **The first alternative of (ii)**: a subarc of `Q` in `B̄_1 ∩ F` of shifted length `l ≥ b`, whose ends are joined in `F` at `N^f`-cost `≤ (1+12v) l`; each metric in its own unit. -/
def QActive (N : ExtMetric (Space d)) (s : ℝ) (f : Space d → ℝ) (z : Space d) (r uM uN b v : ℝ) (Q : ℝ → Space d) (p q : ℝ) : Prop :=
  ∃ σ σ', p ≤ σ ∧ σ ≤ σ' ∧ σ' ≤ q ∧ MapsTo Q (Icc σ σ') (Metric.closedBall z r ∩ inspC z r) ∧ b * uM ≤ σ' - σ ∧
    wdist N (ew s (mvf f z r)) (inspC z r) (Q σ) (Q σ') ≤ ENNReal.ofReal ((1 + 12 * v) * (uN / uM) * (σ' - σ))

/-- **The second alternative of (ii)**: at most two time intervals `[σ_i, σ_i']`, one after the other, whose ends are joined in `F` at total cost `≤ c` in the original metric `M`, and `f ≥ 0` on `Q` at all other times. -/
def QSkip (M : ExtMetric (Space d)) (f : Space d → ℝ) (z : Space d) (r c : ℝ) (Q : ℝ → Space d) (p q : ℝ) : Prop :=
  ∃ (n : ℕ) (σ σ' : Fin n → ℝ), n ≤ 2 ∧ (∀ i, p ≤ σ i ∧ σ i ≤ σ' i ∧ σ' i ≤ q ∧ Q (σ i) ∈ inspC z r ∧ Q (σ' i) ∈ inspC z r) ∧ (∀ i j, i < j → σ' i ≤ σ j) ∧
    ∑ i, intDist M (inspC z r) (Q (σ i)) (Q (σ' i)) ≤ ENNReal.ofReal c ∧ ∀ τ ∈ Icc p q, (∀ i, τ ∉ Ioo (σ i) (σ' i)) → 0 ≤ mvf f z r (Q τ)

/-- **Proposition 6.1, (i) and (ii), for one pair of metrics `M = D_t`, `N = D_s`** at `(z,r)`, with the units `uM`, `uN` and the list `𝓛` of shifts (on the unit scale). -/
def TwoEnt (M N : ExtMetric (Space d)) (t s : ℝ) (𝓛 : Finset (Space d → ℝ)) (z : Space d) (r uM uN A₀ g₀ b v : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (p q : ℝ), IsVis M (fun _ => 1) z r P p q → SpanLe P p q z r (A₀ * uM) → (∃ τ ∈ Icc p q, ‖P τ - z‖ ≤ r / 1000) →
    ∃ f ∈ 𝓛,
      (wdist M (ew t (mvf f z r)) (inspC z r) (P (fstV P p q (Metric.closedBall z r))) (P (lstV P p q (Metric.closedBall z r))) ≤
        ENNReal.ofReal (lstV P p q (Metric.closedBall z r) - fstV P p q (Metric.closedBall z r) - 2 * g₀ * uM)) ∧
      2 * g₀ * uM ≤ lstV P p q (Metric.closedBall z r) - fstV P p q (Metric.closedBall z r) ∧
      ∀ (Q : ℝ → Space d) (p' q' : ℝ), IsVis M (ew t (mvf f z r)) z r Q p' q' → SpanLe Q p' q' z r (A₀ * uM) →
        QActive N s f z r uM uN b v Q p' q' ∨ QSkip M f z r (g₀ / 4 * uM) Q p' q'

/-- a member of the list: smooth, supported in `{1/20 < |z| < 1}`, with all derivatives up to the order `d + 2` bounded by `L` and Cameron–Martin norm `≤ L` -/
structure IsShift (f : Space d → ℝ) (L : ℝ) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f
  supp : tsupport f ⊆ oband .round 0 1 (1 / 20) 1
  deriv : ∀ j ≤ d + 2, ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ L
  cm : HigherDimLQGMetric.IsCMBounded f L

/-! ### Regular points, contacts -/

/-- **regular at `t` and at `s` with data bounded by `Λ`**: margin `1/Λ`, height `Λ`, depth `Λ` -/
def Reg2 (φ : PinDensity (Space d)) (g : Distr d) (χ : ℝ → ℝ) (t s Λ : ℝ) (x : Space d) : Prop := RegPt φ g (chg χ t) Λ⁻¹ Λ Λ x ∧ RegPt φ g (chg χ s) Λ⁻¹ Λ Λ x

theorem Reg2.mono {φ : PinDensity (Space d)} {g : Distr d} {χ : ℝ → ℝ} {t s Λ Λ' : ℝ} {x : Space d} (h : Reg2 φ g χ t s Λ x) (h0 : 0 < Λ) (hΛ : Λ ≤ Λ') : Reg2 φ g χ t s Λ' x :=
  ⟨h.1.mono (inv_anti₀ h0 hΛ) hΛ hΛ, h.2.mono (inv_anti₀ h0 hΛ) hΛ hΛ⟩

/-- **Contacts**, the conclusion of `StQ1` -/
structure IsCtc (reg : Space d → Prop) (a₁ : ℝ) (x y : Space d) : Prop where
  norm_x : ‖x‖ = 1
  norm_y : ‖y‖ = 1
  far : a₁ ≤ ‖x - y‖
  reg_x : reg x
  reg_y : reg y

/-! ### The trial, the paths -/

/-- the weight `W(z) = w_B((z-o)/r')` of the trial ball -/
def trW (wB : Space d → ℝ) (o : Space d) (r' : ℝ) : Space d → ℝ := fun z => wB (r'⁻¹ • (z - o))

/-- **A successful trial**, (6.3): in the ball `B' = B(o,r')` near `e₂/3` a path `γ` from `pm` to `pp` which is cheap for `N = E`, and every path of `M = D` in `B'` between the levels `⟪e₁,pm⟫ + h₀` and `⟪e₁,pp⟫ - h₀` is dear. `h₀ = a_* = Λ⁻¹`.
`Wm` bounds the weight on the ball of radius `r' - a_*/10`; it is much larger than `Λ`. -/
structure Trial (M N : ExtMetric (Space d)) (reg : Space d → Prop) (wB : Space d → ℝ) (v Λ Wm : ℝ) (e₁ e₂ o pm pp : Space d) (r' L : ℝ) (γ : ℝ → Space d) : Prop where
  ball : ‖o - (1 / 3 : ℝ) • e₂‖ + r' ≤ 1 / 100
  rad : Λ⁻¹ < r'
  disp : 2 * Λ⁻¹ < ⟪e₁, pp⟫ - ⟪e₁, pm⟫
  L_ge : Λ⁻¹ ≤ L
  L_le : L ≤ Λ
  path : IsPath N γ 0 1
  left : γ 0 = pm
  right : γ 1 = pp
  inside : MapsTo γ (Icc 0 1) (Metric.closedBall o (r' - Λ⁻¹))
  cheap : wlen N (trW wB o r') γ 0 1 ≤ ENNReal.ofReal ((1 + v) * L)
  dear : ∀ (π : ℝ → Space d) (α β : ℝ), IsPath M π α β → MapsTo π (Icc α β) (Metric.ball o r') → ⟪e₁, π α⟫ = ⟪e₁, pm⟫ + Λ⁻¹ → ⟪e₁, π β⟫ = ⟪e₁, pp⟫ - Λ⁻¹ → ENNReal.ofReal ((1 - v) * L) ≤ wlen M (trW wB o r') π α β
  regular : ∀ τ ∈ Icc (0 : ℝ) 1, reg (γ τ)
  weight : ∀ z ∈ Metric.closedBall o (r' - Λ⁻¹ / 10), 1 ≤ trW wB o r' z ∧ trW wB o r' z ≤ Wm

/-- **An exterior path** from the contact `x` to the entrance point `g`, `|g| = s₀`: total cost `≤ c`, in the outer cone (`Q3.Config.outer_cone_m`), and for every small `ℓ` there is a time at which it is at a regular point within `ℓ` of `g` while before it stayed at distance
`≥ ℓ/10`. The number `c` is fixed before `v`; `T` may depend on `v`. -/
structure ExtPath (N : ExtMetric (Space d)) (reg : Space d → Prop) (x g : Space d) (s₀ ρ c T : ℝ) (α : ℝ → Space d) : Prop where
  path : IsPath N α 0 1
  left : α 0 = x
  right : α 1 = g
  cost : N.len α 0 1 ≤ ENNReal.ofReal c
  height : ∀ τ ∈ Icc (0 : ℝ) 1, 1 / 2 * dist (α τ) g ≤ ‖α τ‖ - s₀ ∧ ‖α τ‖ ≤ 1 + 2 * ρ
  stops : ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ T⁻¹ → ∃ τ ∈ Icc (0 : ℝ) 1, reg (α τ) ∧ dist (α τ) g ≤ ℓ ∧ ∀ τ' ∈ Icc 0 τ, ℓ / 10 ≤ dist (α τ') g

/-- **A lead** from the entrance point `g` to the end `p` of the trial path, in the frame `e` (`e₁` on the side of `x`, `-e₁` on the side of `y`): it is in the entrance ball or in the tube of half the width of `StQ3`, and in the inner cone. -/
structure LeadPath (N : ExtMetric (Space d)) (reg : Space d → Prop) (e g p : Space d) (s₀ ρ Λ T : ℝ) (β : ℝ → Space d) : Prop where
  path : IsPath N β 0 1
  left : β 0 = g
  right : β 1 = p
  cost : N.len β 0 1 ≤ ENNReal.ofReal T
  tube : ∀ τ ∈ Icc (0 : ℝ) 1, β τ ∈ Metric.ball g (ρ / 8) ∨ Metric.infDist (β τ) (Q3.lead e g p) ≤ Q3.width Λ⁻¹ Λ⁻¹ ρ / 2
  depth : ∀ τ ∈ Icc (0 : ℝ) 1, ‖β τ‖ - s₀ ≤ -(1 / 6) * dist (β τ) g
  stops : ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ T⁻¹ → ∃ τ ∈ Icc (0 : ℝ) 1, reg (β τ) ∧ dist (β τ) g ≤ ℓ ∧ ∀ τ' ∈ Icc τ 1, ℓ / 10 ≤ dist (β τ') g

/-- **An entrance** `γ_±`: a path of cost `≤ h` in the ball `B̄(g,ρ/8)` from the exterior path, stopped at the time `τα`, to the lead, started at the time `τβ`. The stopped paths are at height `d₀ ≥ 6w₀`, `≤ -6w₀`; the points of `γ` with `0 ≤ d₀ ≤ 3w₀` are regular. `d₀(z) = |z| - s₀`. -/
structure Door (N : ExtMetric (Space d)) (reg : Space d → Prop) (g : Space d) (s₀ ρ h w₀ : ℝ) (α β : ℝ → Space d) (τα τβ : ℝ) (γ : ℝ → Space d) : Prop where
  memα : τα ∈ Icc (0 : ℝ) 1
  memβ : τβ ∈ Icc (0 : ℝ) 1
  path : IsPath N γ 0 1
  left : γ 0 = α τα
  right : γ 1 = β τβ
  cost : N.len γ 0 1 ≤ ENNReal.ofReal h
  inside : MapsTo γ (Icc 0 1) (Metric.closedBall g (ρ / 8))
  high : ∀ τ ∈ Icc 0 τα, 6 * w₀ ≤ ‖α τ‖ - s₀
  low : ∀ τ ∈ Icc τβ 1, ‖β τ‖ - s₀ ≤ -(6 * w₀)
  regular : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ ‖γ τ‖ - s₀ → ‖γ τ‖ - s₀ ≤ 3 * w₀ → reg (γ τ)

/-- **Requirements (a), (b) on the height `B`**: a path of `M` in `{1/20 ≤ |z| ≤ 2}` between points at distance `≥ η` has `B`-weighted length `≥ 3A₀`. -/
def Barr (M : ExtMetric (Space d)) (A₀ B η : ℝ) : Prop :=
  ∀ (π : ℝ → Space d) (α β : ℝ), IsPath M π α β → MapsTo π (Icc α β) (cband .round 0 1 (1 / 20) 2) → η ≤ dist (π α) (π β) → ENNReal.ofReal (3 * A₀) ≤ ENNReal.ofReal B * M.len π α β

/-- **The opening radius `ι`** at the entrance `γ`: for every weight between `lo` and `hi` on `𝓥`, every contact of a visiting path of span `≤ A₀` in `w₀ ≤ d₀ ≤ 2w₀` within `ι` of `γ` is regular and is `N`-joined to a point of `γ` in the entrance ball at cost `≤ c`. -/
def Snap (M N : ExtMetric (Space d)) (reg : Space d → Prop) (g : Space d) (s₀ ρ w₀ A₀ lo hi ι c : ℝ) (γ : ℝ → Space d) : Prop :=
  ∀ w : Space d → ℝ, ContinuousOn w (insp 0 1) → (∀ z ∈ insp (0 : Space d) 1, lo ≤ w z ∧ w z ≤ hi) → ∀ (Q : ℝ → Space d) (p q : ℝ), IsVis M w 0 1 Q p q → SpanLe Q p q 0 1 A₀ →
    ∀ τ ∈ Icc p q, w₀ ≤ ‖Q τ‖ - s₀ → ‖Q τ‖ - s₀ ≤ 2 * w₀ → Metric.infDist (Q τ) (γ '' Icc 0 1) ≤ ι → reg (Q τ) ∧ ∃ τ' ∈ Icc (0 : ℝ) 1, intDist N (Metric.closedBall g (ρ / 4)) (Q τ) (γ τ') ≤ ENNReal.ofReal c

/-! ### Numbers -/

/-- The numbers of Section 6. `Λ`: data of the trial (`h₀ = a_* = 1/Λ`, `L₋ = 1/Λ`, `L₊ = Λ`); `Wm`: bound of `W`; `T`: cost of one lead; `R`: data of regular points. -/
structure QNum where
  (v A₀ a₀ a₁ C₀ ρ Λ Wm T lam lam' h w₀ B ι R : ℝ)

/-- **(6.4)** and the other inequalities between the numbers -/
structure QNum.Ok (n : QNum) : Prop where
  v_pos : 0 < n.v
  v_lt : n.v < 1 / 100
  A₀_ge : 1 ≤ n.A₀
  a₀_pos : 0 < n.a₀
  a₀_le : n.a₀ ≤ 1
  a₁_pos : 0 < n.a₁
  C₀_ge : 4 ≤ n.C₀
  ρ_pos : 0 < n.ρ
  ρ_le : n.ρ ≤ 1 / 100
  Λ_ge : 100 ≤ n.Λ
  Wm_ge : 1 ≤ n.Wm
  T_ge : 1 ≤ n.T
  lam_pos : 0 < n.lam
  lam_W : n.lam * n.Wm ≤ 1 / 2
  lam_L : n.lam * n.Λ ≤ n.a₀ / (100 * n.C₀)
  lam'_pos : 0 < n.lam'
  lam'_lt : n.lam' < n.lam / 2
  lam'_T : n.lam' * (1 + 2 * n.T) ≤ n.v * n.lam * n.Λ⁻¹ / 100
  h_pos : 0 < n.h
  h_lt : n.h < n.v * n.lam * n.Λ⁻¹ / 100
  h_lt' : n.h < n.a₀ / (8000 * n.C₀)
  w₀_pos : 0 < n.w₀
  w₀_le : n.w₀ ≤ n.ρ / 100
  B_gt : 2 < n.B
  ι_pos : 0 < n.ι
  ι_le : n.ι ≤ n.w₀ / 10
  R_ge : 1 ≤ n.R

/-- all numbers are bounded by `X`, and so are the reciprocals of the small ones -/
structure QNum.Bdd (n : QNum) (X : ℝ) : Prop where
  Λ_le : n.Λ ≤ X
  Wm_le : n.Wm ≤ X
  T_le : n.T ≤ X
  lam'_ge : X⁻¹ ≤ n.lam'
  h_ge : X⁻¹ ≤ n.h
  w₀_ge : X⁻¹ ≤ n.w₀
  B_le : n.B ≤ X
  ι_ge : X⁻¹ ≤ n.ι
  R_le : n.R ≤ X
  v_ge : X⁻¹ ≤ n.v
  A₀_le : n.A₀ ≤ X
  a₀_ge : X⁻¹ ≤ n.a₀
  ρ_ge : X⁻¹ ≤ n.ρ

/-! ### The package of one pair of contacts -/

/-- the geometric objects which belong to one pair of contacts `x`, `y`; `m`: side of `x`, `p`: side of `y` -/
structure QGeo (d : ℕ) where
  (x y e₁ e₂ o pm pp gm gp : Space d)
  (s₀ r' L τm τm' τp τp' : ℝ)
  (γ αm αp βm βp γm γp : ℝ → Space d)
  (O₁ Om Op : Set (Space d))

/-- **The package**: the conclusions of `StQ1` to `Q5b` for one pair of contacts. `reg` is "regular at `t` and `s` with data `n.R`". -/
structure QPkg (M N : ExtMetric (Space d)) (reg : Space d → Prop) (wB : Space d → ℝ) (n : QNum) (G : QGeo d) : Prop where
  cfg : Q3.Config G.e₁ G.e₂ n.a₁ n.ρ G.s₀ G.x G.y G.gm G.gp G.o G.pm G.pp G.r' n.Λ⁻¹ n.Λ⁻¹
  lay : Q3.Layout G.e₁ n.ρ G.s₀ G.gm G.gp G.o G.pm G.pp G.r' n.Λ⁻¹ n.Λ⁻¹ G.O₁ G.Om G.Op (Metric.ball G.o (G.r' - n.Λ⁻¹ / 5))
  reg_x : reg G.x
  reg_y : reg G.y
  trial : Trial M N reg wB n.v n.Λ n.Wm G.e₁ G.e₂ G.o G.pm G.pp G.r' G.L G.γ
  extm : ExtPath N reg G.x G.gm G.s₀ n.ρ (n.a₀ / (200 * n.C₀)) n.T G.αm
  extp : ExtPath N reg G.y G.gp G.s₀ n.ρ (n.a₀ / (200 * n.C₀)) n.T G.αp
  leadm : LeadPath N reg G.e₁ G.gm G.pm G.s₀ n.ρ n.Λ n.T G.βm
  leadp : LeadPath N reg (-G.e₁) G.gp G.pp G.s₀ n.ρ n.Λ n.T G.βp
  doorm : Door N reg G.gm G.s₀ n.ρ n.h n.w₀ G.αm G.βm G.τm G.τm' G.γm
  doorp : Door N reg G.gp G.s₀ n.ρ n.h n.w₀ G.αp G.βp G.τp G.τp' G.γp
  barr : Barr M n.A₀ n.B (min n.w₀ (Q3.width n.Λ⁻¹ n.Λ⁻¹ n.ρ))
  snapm : Snap M N reg G.gm G.s₀ n.ρ n.w₀ n.A₀ (n.lam' / 2) (2 * n.B) n.ι (n.h / (2 * n.B)) G.γm
  snapp : Snap M N reg G.gp G.s₀ n.ρ n.w₀ n.A₀ (n.lam' / 2) (2 * n.B) n.ι (n.h / (2 * n.B)) G.γp

/-! ### The multiplier -/

/-- **The specifications (i), (ii), (iii) of the multiplier `m`** (p. 31). -/
structure IsMult (wB : Space d → ℝ) (n : QNum) (G : QGeo d) (m : Space d → ℝ) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m
  range : ∀ z, n.lam' ≤ m z ∧ m z ≤ n.B
  one : ∀ z, ‖z‖ ≤ 3 / 50 ∨ 1 - n.ρ ≤ ‖z‖ → m z = 1
  /-- (i), off the corridors -/
  high : ∀ z, ‖z‖ - G.s₀ ≤ 3 * n.w₀ → 7 / 100 ≤ ‖z‖ → z ∉ G.O₁ → n.B ≤ m z
  /-- (i), the barrier with its two openings -/
  barrier : ∀ z, n.w₀ ≤ ‖z‖ - G.s₀ → ‖z‖ - G.s₀ ≤ 2 * n.w₀ → n.ι ≤ Metric.infDist z (G.γm '' Icc 0 1) → n.ι ≤ Metric.infDist z (G.γp '' Icc 0 1) → n.B ≤ m z
  /-- (ii) -/
  ext_m : ∀ τ ∈ Icc 0 G.τm, m (G.αm τ) = 1
  ext_p : ∀ τ ∈ Icc 0 G.τp, m (G.αp τ) = 1
  door_m : ∀ τ ∈ Icc (0 : ℝ) 1, m (G.γm τ) ≤ 1
  door_p : ∀ τ ∈ Icc (0 : ℝ) 1, m (G.γp τ) ≤ 1
  deep : ∀ z, m z < 1 → ‖z‖ - G.s₀ < -(4 * n.w₀) ∧ 7 / 100 < ‖z‖
  lead_m : ∀ τ ∈ Icc G.τm' 1, m (G.βm τ) = n.lam'
  lead_p : ∀ τ ∈ Icc G.τp' 1, m (G.βp τ) = n.lam'
  /-- (iii) -/
  slab : ∀ z ∈ Metric.closedBall G.o (G.r' - n.Λ⁻¹ / 5), z ∈ Q3.slab G.e₁ G.o G.pm G.pp G.r' n.Λ⁻¹ → n.lam * trW wB G.o G.r' z ≤ m z
  trial : ∀ τ ∈ Icc (0 : ℝ) 1, m (G.γ τ) ≤ n.lam * trW wB G.o G.r' (G.γ τ)

/-- **(6.5)**: `m ≤ e^{tf} ≤ (1+v/4) m`, `(1-v/2) m ≤ e^{sf} ≤ (1+v/2) m` -/
def IsNear (t s v : ℝ) (m f : Space d → ℝ) : Prop := ∀ z, m z ≤ ew t f z ∧ ew t f z ≤ (1 + v / 4) * m z ∧ (1 - v / 2) * m z ≤ ew s f z ∧ ew s f z ≤ (1 + v / 2) * m z

/-! ### The conditions become weaker when the numbers grow -/

section Mono
variable {M N : ExtMetric (Space d)} {reg reg' : Space d → Prop}

theorem IsCtc.imp {a₁ : ℝ} {x y : Space d} (h : IsCtc reg a₁ x y) (hr : ∀ x, reg x → reg' x) : IsCtc reg' a₁ x y := ⟨h.norm_x, h.norm_y, h.far, hr _ h.reg_x, hr _ h.reg_y⟩

theorem Trial.imp {wB : Space d → ℝ} {v Λ Wm : ℝ} {e₁ e₂ o pm pp : Space d} {r' L : ℝ} {γ : ℝ → Space d} (h : Trial M N reg wB v Λ Wm e₁ e₂ o pm pp r' L γ) (hr : ∀ x, reg x → reg' x) :
    Trial M N reg' wB v Λ Wm e₁ e₂ o pm pp r' L γ := { h with regular := fun τ hτ => hr _ (h.regular τ hτ) }

theorem ExtPath.imp {x g : Space d} {s₀ ρ c T : ℝ} {α : ℝ → Space d} (h : ExtPath N reg x g s₀ ρ c T α) (hr : ∀ x, reg x → reg' x) : ExtPath N reg' x g s₀ ρ c T α :=
  { h with stops := fun ℓ h0 hℓ => by obtain ⟨τ, h1, h2, h3⟩ := h.stops ℓ h0 hℓ; exact ⟨τ, h1, hr _ h2, h3⟩ }

theorem LeadPath.imp {e g p : Space d} {s₀ ρ Λ T : ℝ} {β : ℝ → Space d} (h : LeadPath N reg e g p s₀ ρ Λ T β) (hr : ∀ x, reg x → reg' x) : LeadPath N reg' e g p s₀ ρ Λ T β :=
  { h with stops := fun ℓ h0 hℓ => by obtain ⟨τ, h1, h2, h3⟩ := h.stops ℓ h0 hℓ; exact ⟨τ, h1, hr _ h2, h3⟩ }

theorem ExtPath.mono_T {x g : Space d} {s₀ ρ c T T' : ℝ} {α : ℝ → Space d} (h : ExtPath N reg x g s₀ ρ c T α) (h0 : 0 < T) (hT : T ≤ T') : ExtPath N reg x g s₀ ρ c T' α :=
  { h with stops := fun ℓ h1 hℓ => h.stops ℓ h1 (hℓ.trans (inv_anti₀ h0 hT)) }

theorem LeadPath.mono_T {e g p : Space d} {s₀ ρ Λ T T' : ℝ} {β : ℝ → Space d} (h : LeadPath N reg e g p s₀ ρ Λ T β) (h0 : 0 < T) (hT : T ≤ T') : LeadPath N reg e g p s₀ ρ Λ T' β :=
  { h with
    cost := h.cost.trans (ENNReal.ofReal_le_ofReal hT)
    stops := fun ℓ h1 hℓ => h.stops ℓ h1 (hℓ.trans (inv_anti₀ h0 hT)) }

theorem Door.imp {g : Space d} {s₀ ρ h w₀ : ℝ} {α β γ : ℝ → Space d} {τα τβ : ℝ} (H : Door N reg g s₀ ρ h w₀ α β τα τβ γ) (hr : ∀ x, reg x → reg' x) : Door N reg' g s₀ ρ h w₀ α β τα τβ γ :=
  { H with regular := fun τ h1 h2 h3 => hr _ (H.regular τ h1 h2 h3) }

theorem Door.mono_h {g : Space d} {s₀ ρ h h' w₀ : ℝ} {α β γ : ℝ → Space d} {τα τβ : ℝ} (H : Door N reg g s₀ ρ h w₀ α β τα τβ γ) (hh : h ≤ h') : Door N reg g s₀ ρ h' w₀ α β τα τβ γ :=
  { H with cost := H.cost.trans (ENNReal.ofReal_le_ofReal hh) }

theorem Snap.mono {g : Space d} {s₀ ρ w₀ A₀ A₀' lo lo' hi hi' ι ι' c c' : ℝ} {γ : ℝ → Space d} (h : Snap M N reg g s₀ ρ w₀ A₀ lo hi ι c γ) (hr : ∀ x, reg x → reg' x)
    (hA : A₀' ≤ A₀) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) (hι : ι' ≤ ι) (hc : c ≤ c') : Snap M N reg' g s₀ ρ w₀ A₀' lo' hi' ι' c' γ := fun w hw hb Q p q hQ hs τ hτ h1 h2 h3 => by
  obtain ⟨h4, τ', h5, h6⟩ := h w hw (fun z hz => ⟨hlo.trans (hb z hz).1, (hb z hz).2.trans hhi⟩) Q p q hQ (hs.mono hA) τ hτ h1 h2 (h3.trans hι)
  exact ⟨hr _ h4, τ', h5, h6.trans (ENNReal.ofReal_le_ofReal hc)⟩

theorem QActive.mono {s : ℝ} {f : Space d → ℝ} {z : Space d} {r uM uN b b' v : ℝ} {Q : ℝ → Space d} {p q : ℝ} (h : QActive N s f z r uM uN b v Q p q) (hu : 0 ≤ uM) (hb : b' ≤ b) : QActive N s f z r uM uN b' v Q p q := by
  obtain ⟨σ, σ', h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨σ, σ', h1, h2, h3, h4, (mul_le_mul_of_nonneg_right hb hu).trans h5, h6⟩

theorem TwoEnt.mono {t s : ℝ} {𝓛 : Finset (Space d → ℝ)} {z : Space d} {r uM uN A₀ g₀ b b' v : ℝ} (h : TwoEnt M N t s 𝓛 z r uM uN A₀ g₀ b v) (hu : 0 ≤ uM) (hb : b' ≤ b) : TwoEnt M N t s 𝓛 z r uM uN A₀ g₀ b' v := fun P p q h1 h2 h3 => by
  obtain ⟨f, hf, h4, h5, h6⟩ := h P p q h1 h2 h3
  exact ⟨f, hf, h4, h5, fun Q p' q' h7 h8 => (h6 Q p' q' h7 h8).imp (fun h9 => h9.mono hu hb) id⟩

end Mono

end ChargeContinuity.Skel
