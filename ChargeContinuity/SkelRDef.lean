import ChargeContinuity.SkelPDef
import ChargeContinuity.SkelDDef
import PositiveQMetric.Lit.CMCompletedCounting

/-!
# Words for Section 7 (`StR1` to `StR9`)

| notation | Lean |
|---|---|
| the annulus `𝒜`, the plateau of `w₀` | `annA d = {1/4 < \|x\| < 4}`, `platA d = {2/5 ≤ \|x\| ≤ 7/2}` |
| "fixed": chosen after `K`, the family, `I`, the density `φ` and the weight `w₀` | `RNode d body` |
| `D^g` for the field `g` pinned at `(0,1)` | `dz D t g` |
| `D^{g+f}`, `f` a continuous shift | `dm D t g f`, `dm D t g 0 = dz D t g` |
| `D_0(x,y) = (w₀·D)(x,y;𝒜)` | `wdist D w₀ (annA d) x y` |
| `D_0`-geodesic | `IsMin D w₀ (annA d) P u v` (`SkelPDef`) |
| the class `𝓡` of regular points of the plateau `0.9 ≤ \|z\| ≤ 2.1` | `clsR φ g q δ H k₀` |
| `𝓖(c')`, (7.3) | `GTest D E w₀ 𝓡 c' ε cap` |
| `f((· - z)/r)`; the sum `f_Z` of the shifts of a labelled set `Z` | `plc f z r`; `fsum Z r`, `Z : Finset (Space d × C(Space d, ℝ))` |
| `𝒱` at `(z,r)` | `insR z r = {r/200 < \|x - z\| < 12 r}` |
| the list `𝓛` of Prop. 6.1 | `IsList a b lam M 𝓛` |
| "active", "the second alternative" | `Active`, `Skip` |
| (i) and (ii) of Prop. 6.1 for one label `f` and one path `P` | `IsLab` |
| (4.5), (7.6), the crossing bound at one site | `IsSite` |
| a supplied site with its label | `IsSup` |
| a bin | `IsBin` |
| legal set of sites | `Legal` |
| the predicate `A_Z` | `AZ q …`, its numbers are the record `q : Cnt` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open HigherDimLQGMetric (IsCMBounded)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel

variable {d : ℕ}

/-! ### The annulus, the field, the shifts -/

variable (d) in
/-- `𝒜 = {1/4 < |x| < 4}` -/
def annA : Set (Space d) := oband .round 0 1 (1 / 4) 4
variable (d) in
/-- the plateau of `w₀`, a neighbourhood of `𝒜₀ = {1/2 ≤ |x| ≤ 3}` -/
def platA : Set (Space d) := cband .round 0 1 (2 / 5) (7 / 2)

theorem mem_annA {x : Space d} : x ∈ annA d ↔ 1 / 4 < ‖x‖ ∧ ‖x‖ < 4 := by simp [annA, oband, gau]
theorem mem_platA {x : Space d} : x ∈ platA d ↔ 2 / 5 ≤ ‖x‖ ∧ ‖x‖ ≤ 7 / 2 := by simp [platA, cband, gau]

/-- the metric of the field `g` pinned at `(0,1)` -/
def dz (D : ℝ → Distr d → LSCMetric (Space d)) (t : ℝ) (g : Distr d) : ExtMetric (Space d) := (D t (pinF (pinA d) g 0 1)).toExtMetric

/-- **`D^{g+f}`**: the metric after the change of the field by the continuous function `f` -/
def dm (D : ℝ → Distr d → LSCMetric (Space d)) (t : ℝ) (g : Distr d) (f : C(Space d, ℝ)) : ExtMetric (Space d) := dz D t (addF g f)

theorem addF_eq (g : Distr d) (f : C(Space d, ℝ)) : addF g f = g + HigherDimLQGMetric.ofCont f := rfl
theorem addF_zero (g : Distr d) : addF g (0 : C(Space d, ℝ)) = g := by rw [addF_eq, HigherDimLQGMetric.ofCont_zero, add_zero]
theorem addF_addF (g : Distr d) (f f' : C(Space d, ℝ)) : addF (addF g f) f' = addF g (f + f' : C(Space d, ℝ)) := by
  rw [addF_eq, addF_eq, addF_eq, HigherDimLQGMetric.ofCont_add, add_assoc]
theorem dm_zero (D : ℝ → Distr d → LSCMetric (Space d)) (t : ℝ) (g : Distr d) : dm D t g 0 = dz D t g := by rw [dm, addF_zero]

/-- the shift `f` moved to `(z,r)`: `f((· - z)/r)` -/
def plc (f : C(Space d, ℝ)) (z : Space d) (r : ℝ) : C(Space d, ℝ) := f.comp ⟨fun x => r⁻¹ • (x - z), by fun_prop⟩
theorem plc_apply (f : C(Space d, ℝ)) (z : Space d) (r : ℝ) (x : Space d) : plc f z r x = f (r⁻¹ • (x - z)) := rfl

/-- **`f_Z`**, the sum of the shifts of a labelled set of sites at one depth -/
def fsum (Z : Finset (Space d × C(Space d, ℝ))) (r : ℝ) : C(Space d, ℝ) := ∑ p ∈ Z, plc p.2 p.1 r

/-- the inspection region `𝒱` at `(z,r)` -/
def insR (z : Space d) (r : ℝ) : Set (Space d) := oband .round z r (1 / 200) 12

/-- **The list `𝓛` of Proposition 6.1**: supports in `1/20 < |x| < 1`, all weights `e^{tf}`, `t ∈ I`, in `[lam, 1/lam]`, Cameron–Martin norms `≤ M`. (`lam = min(λ₀, 1/B₀)` in the notation of the paper.) -/
structure IsList (a b lam M : ℝ) (𝓛 : Finset C(Space d, ℝ)) : Prop where
  support : ∀ f ∈ 𝓛, ∀ x, f x ≠ 0 → 1 / 20 < ‖x‖ ∧ ‖x‖ < 1
  lower : ∀ f ∈ 𝓛, ∀ t ∈ Icc a b, ∀ x, lam ≤ Real.exp (t * f x)
  upper : ∀ f ∈ 𝓛, ∀ t ∈ Icc a b, ∀ x, Real.exp (t * f x) ≤ lam⁻¹
  cm : ∀ f ∈ 𝓛, IsCMBounded f M

/-! ### The class of regular points, the event `𝓖` -/

/-- the points of the plateau `0.9 ≤ |z| ≤ 2.1` which are regular with the data `(q,δ,H,k₀)` for the field pinned at `(0,1)` -/
def clsR (φ : PinDensity (Space d)) (g : Distr d) (q δ H k₀ : ℝ) : Set (Space d) := {z | 9 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 21 / 10 ∧ RegPt φ (pinF (pinA d) g 0 1) q δ H k₀ z}

theorem clsR_mono {φ : PinDensity (Space d)} {g : Distr d} {q δ H k₀ δ' H' k₀' : ℝ} (h1 : δ' ≤ δ) (h2 : H ≤ H') (h3 : k₀ ≤ k₀') : clsR φ g q δ H k₀ ⊆ clsR φ g q δ' H' k₀' :=
  fun _ h => ⟨h.1, h.2.1, h.2.2.mono h1 h2 h3⟩

/-- **`𝓖(c')`**, (7.3): `E_0 ≤ c' D_0 + ε` for all pairs of the class with `D_0 ≤ cap` -/
def GTest (D E : ExtMetric (Space d)) (w₀ : Space d → ℝ) (Rc : Set (Space d)) (c ε cap : ℝ) : Prop :=
  ∀ x ∈ Rc, ∀ y ∈ Rc, wdist D w₀ (annA d) x y ≤ ENNReal.ofReal cap → wdist E w₀ (annA d) x y ≤ ENNReal.ofReal c * wdist D w₀ (annA d) x y + ENNReal.ofReal ε

theorem GTest.mono {D E : ExtMetric (Space d)} {w₀ : Space d → ℝ} {Rc Rc' : Set (Space d)} {c c' ε ε' cap cap' : ℝ} (h : GTest D E w₀ Rc c ε cap) (hR : Rc' ⊆ Rc) (hc : c ≤ c') (hε : ε ≤ ε') (hcap : cap' ≤ cap) :
    GTest D E w₀ Rc' c' ε' cap' := fun x hx y hy h1 => (h x (hR hx) y (hR hy) (h1.trans (ENNReal.ofReal_le_ofReal hcap))).trans (by gcongr)

/-! ### Proposition 6.1 at one site -/

/-- the change `f` vanishes off the shell `1.2 < |x| < 1.8`. So it does not touch the place where the field is pinned: with `η = pinA d`, supported in `3.1 < |x| < 3.3`, one has `⟨f,η⟩ = 0`, and `dm D t g f = e^{tf}·dz D t g` without a further factor. -/
def OffShell (f : C(Space d, ℝ)) : Prop := ∀ x, f x ≠ 0 → 6 / 5 < ‖x‖ ∧ ‖x‖ < 9 / 5

theorem offShell_zero : OffShell (0 : C(Space d, ℝ)) := fun _ h => absurd rfl h

/-- **active**: `Q` has a subarc in `B̄(z,r) ∩ 𝒱` of `D`-length `l ≥ β` whose ends are `E`-joined in `𝒱` at cost `≤ (1+14v) l` -/
def Active (D E : ExtMetric (Space d)) (v β : ℝ) (z : Space d) (r : ℝ) (Q : ℝ → Space d) (a b : ℝ) : Prop :=
  ∃ a₁ b₁, a ≤ a₁ ∧ a₁ ≤ b₁ ∧ b₁ ≤ b ∧ MapsTo Q (Icc a₁ b₁) (Metric.closedBall z r ∩ insR z r) ∧ ENNReal.ofReal β ≤ D.len Q a₁ b₁ ∧
    intDist E (insR z r) (Q a₁) (Q b₁) ≤ ENNReal.ofReal (1 + 14 * v) * D.len Q a₁ b₁

theorem Active.mono {D E : ExtMetric (Space d)} {v β β' : ℝ} {z : Space d} {r : ℝ} {Q : ℝ → Space d} {a b : ℝ} (h : Active D E v β z r Q a b) (hβ : β' ≤ β) : Active D E v β' z r Q a b := by
  obtain ⟨a₁, b₁, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨a₁, b₁, h1, h2, h3, h4, (ENNReal.ofReal_le_ofReal hβ).trans h5, h6⟩

/-- **the second alternative**: at most two intervals of `Q` can be cut out (an interval may be one point: then nothing is cut), the ends are joined in `𝒱` at total cost `≤ c` in the original metric `D`, and `f ≥ 0` on the rest of `Q` -/
def Skip (D : ExtMetric (Space d)) (f : C(Space d, ℝ)) (c : ℝ) (z : Space d) (r : ℝ) (Q : ℝ → Space d) (a b : ℝ) : Prop :=
  ∃ (a₁ b₁ a₂ b₂ : ℝ) (c₁ c₂ : ℝ≥0∞), a ≤ a₁ ∧ a₁ ≤ b₁ ∧ b₁ ≤ a₂ ∧ a₂ ≤ b₂ ∧ b₂ ≤ b ∧ c₁ + c₂ ≤ ENNReal.ofReal c ∧ (a₁ = b₁ ∨ intDist D (insR z r) (Q a₁) (Q b₁) ≤ c₁) ∧ (a₂ = b₂ ∨ intDist D (insR z r) (Q a₂) (Q b₂) ≤ c₂) ∧
    ∀ τ ∈ Icc a b, τ ∉ Ioo a₁ b₁ → τ ∉ Ioo a₂ b₂ → 0 ≤ f (Q τ)

/-- **Proposition 6.1 (i), (ii) at `(z,r)`** in the original metrics, for one path `P` and one shift `f` of the list. `𝔇 f' = D^{h+f'}`, `𝔈 f' = E^{h+f'}`; `σ = s_t(z,r)` is the unit.
(i) the change gains `2 g₀ σ` between the first and the last visit of `P` to `B̄(z,r)`. (ii) after the change by `f` and by any `f'` which vanishes on `B̄(z,12r)` and off the shell, every path which is minimizing for comparisons in `𝒱`, has its ends outside `B(z,5r)` and span at most `A₀σ` at radius `5r` is active or allows the cut.
The hypothesis `OffShell f'` cannot be dropped: a change with `⟨f',η⟩ ≠ 0` multiplies `D` and `E` by different factors, while the unit `σ` stays the same. -/
structure IsLab (𝔇 𝔈 : C(Space d, ℝ) → ExtMetric (Space d)) (v g₀ bv A₀ σ : ℝ) (z : Space d) (r : ℝ) (f : C(Space d, ℝ)) (P : ℝ → Space d) (u₁ u₂ : ℝ) : Prop where
  gain : intDist (𝔇 (plc f z r)) (insR z r) (P (sInf (visits P u₁ u₂ (Metric.closedBall z r)))) (P (sSup (visits P u₁ u₂ (Metric.closedBall z r)))) + ENNReal.ofReal (2 * g₀ * σ) ≤ spn (𝔇 0) P u₁ u₂ (Metric.closedBall z r)
  alt : ∀ f' : C(Space d, ℝ), (∀ x ∈ Metric.closedBall z (12 * r), f' x = 0) → OffShell f' → ∀ (Q : ℝ → Space d) (a b : ℝ), IsQGeo (𝔇 (plc f z r + f')) (insR z r) 1 Q a b → 5 * r ≤ ‖Q a - z‖ → 5 * r ≤ ‖Q b - z‖ →
    spn (𝔇 (plc f z r + f')) Q a b (Metric.closedBall z (5 * r)) ≤ ENNReal.ofReal (A₀ * σ) →
      Active (𝔇 (plc f z r + f')) (𝔈 (plc f z r + f')) v (bv * σ) z r Q a b ∨ Skip (𝔇 0) (plc f z r) (g₀ / 4 * σ) z r Q a b

/-- **What Lemma 4.4 gives at one site** `(z,r)` with unit `σ`: the crossing from `r` to `r/2` costs at least `a₀σ`; and for every change `f` of the field which vanishes on `5.5r ≤ |x-z| ≤ ρ` and off the shell (`OffShell`, needed as in `IsLab`), every `D_0^f`-geodesic of cost `≤ U₀` with ends at distance `≥ ρ` has span `≤ A₀σ` at radius `5r`, (7.6). -/
structure IsSite (𝔇 : C(Space d, ℝ) → ExtMetric (Space d)) (w₀ : Space d → ℝ) (U₀ A₀ a₀ ρ σ : ℝ) (z : Space d) (r : ℝ) : Prop where
  shell : 139 / 100 ≤ ‖z‖ ∧ ‖z‖ ≤ 161 / 100
  cross : ENNReal.ofReal (a₀ * σ) ≤ armCost .round (𝔇 0) z r (1 / 2) 1
  span : ∀ f : C(Space d, ℝ), (∀ x, 11 / 2 * r ≤ ‖x - z‖ → ‖x - z‖ ≤ ρ → f x = 0) → OffShell f → ∀ (Q : ℝ → Space d) (a b : ℝ), IsMin (𝔇 f) w₀ (annA d) Q a b → ρ ≤ ‖Q a - z‖ → ρ ≤ ‖Q b - z‖ →
    wlen (𝔇 f) w₀ Q a b ≤ ENNReal.ofReal U₀ → spn (𝔇 f) Q a b (Metric.closedBall z (5 * r)) ≤ ENNReal.ofReal (A₀ * σ)

/-- the fixed numbers of Section 7 (independent of `v`): `U₀`, the span bound `A₀`, the crossing bound `a₀`, the gain `g₀` -/
structure Fix where
  U₀ : ℝ
  A₀ : ℝ
  a₀ : ℝ
  g₀ : ℝ

/-- **a supplied site** `z` with the label `f`, at radius `r` in the bin with unit interval `[u,2u)`: `P` visits `B̄(z,r/1000)`, and `IsSite`, `IsLab` hold with one `σ ∈ [u,2u)` -/
def IsSup (𝔇 𝔈 : C(Space d, ℝ) → ExtMetric (Space d)) (w₀ : Space d → ℝ) (F : Fix) (v bv ρ r u : ℝ) (P : ℝ → Space d) (u₁ u₂ : ℝ) (z : Space d) (f : C(Space d, ℝ)) : Prop :=
  ∃ σ : ℝ, u ≤ σ ∧ σ < 2 * u ∧ IsSite 𝔇 w₀ F.U₀ F.A₀ F.a₀ ρ σ z r ∧ (visits P u₁ u₂ (Metric.closedBall z (r / 1000))).Nonempty ∧ IsLab 𝔇 𝔈 v F.g₀ bv F.A₀ σ z r f P u₁ u₂

/-- `r_i = A^{-i}` -/
def rad (A : ℝ) (i : ℕ) : ℝ := A ^ (-(i : ℤ))
/-- the outer radius `ρ_n = A^{-⌊n/2⌋}` up to which the bands of the last `⌊n/3⌋` ancestors reach -/
def rho (A : ℝ) (n : ℕ) : ℝ := rad A (n / 2)

theorem rad_pos {A : ℝ} (hA : 0 < A) (i : ℕ) : 0 < rad A i := zpow_pos hA _

/-- **a bin** of level `n`, `Δ = 2^{-n}`: the depth `i ∈ [n,2n]`, the unit `u ∈ [Δ^{B₁}/2, Δ^θ]`, and the possible centres `cen`, at most `CΔ^{-D₃}`, in the shell `1.39 ≤ |z| ≤ 1.61`, with disjoint closed balls of radius `12 r_i` -/
structure IsBin (A B₁ θ D₃ C : ℝ) (n i : ℕ) (u : ℝ) (cen : Finset (Space d)) : Prop where
  depth : n ≤ i ∧ i ≤ 2 * n
  unit_ge : (2 : ℝ) ^ (-(B₁ * n)) / 2 ≤ u
  unit_le : u ≤ (2 : ℝ) ^ (-(θ * n))
  card_le : (cen.card : ℝ) ≤ C * (2 : ℝ) ^ (D₃ * n)
  shell : ∀ z ∈ cen, 139 / 100 ≤ ‖z‖ ∧ ‖z‖ ≤ 161 / 100
  apart : ∀ z ∈ cen, ∀ z' ∈ cen, z ≠ z' → 24 * rad A i < ‖z - z'‖

/-- **legal**: distances at least `2ρ`, and between two visits of `P` to `B̄(z,5r)` there is no visit to `B̄(z',5r)` -/
def Legal (ρ r : ℝ) (P : ℝ → Space d) (u₁ u₂ : ℝ) (𝒮 : Finset (Space d)) : Prop :=
  ∀ z ∈ 𝒮, ∀ z' ∈ 𝒮, z ≠ z' → 2 * ρ ≤ ‖z - z'‖ ∧ ∀ τ₁ τ τ₂, u₁ ≤ τ₁ → τ₁ ≤ τ → τ ≤ τ₂ → τ₂ ≤ u₂ → P τ₁ ∈ Metric.closedBall z (5 * r) → P τ₂ ∈ Metric.closedBall z (5 * r) → P τ ∉ Metric.closedBall z' (5 * r)

/-- the two collars of the end points: `||x| - 1| ≤ 1/50` and `||y| - 2| ≤ 1/50` -/
def Collars (x y : Space d) : Prop := |‖x‖ - 1| ≤ 1 / 50 ∧ |‖y‖ - 2| ≤ 1 / 50

/-! ### The predicate `A_Z` -/

/-- the numbers of the count: parameters `t`, `s`; the coefficient `c'`; `Γ`, `ε` of (7.8); `U₀`, `g₀`, `C₆ = 2A₀/lam`, `v`, `b_v`; the radius `r`, the unit `u`; the size `k` -/
structure Cnt where
  (t s c' Γ ε U₀ g₀ C₆ v bv r u : ℝ)
  k : ℕ

/-- **The predicate `A_Z(g)`** of page 36 for the pair of end points `X g`, `Y g`. `sel g'` is the chosen `D_0`-geodesic at the output field `g' = g + f_Z`, parametrized by `[0,1]`; `Rc g` is the class `𝓡_v` of the source field `g`.
The common references of the paper are replaced by what is used of them: the clause `contacts`. -/
structure AZ (q : Cnt) (D : ℝ → Distr d → LSCMetric (Space d)) (w₀ : Space d → ℝ) (Rc : Distr d → Set (Space d)) (X Y : Distr d → Space d) (sel : Distr d → ℝ → Space d) (Z : Finset (Space d × C(Space d, ℝ))) (g : Distr d) : Prop where
  good : GTest (dz D q.t g) (dz D q.s g) w₀ (Rc g) q.c' q.ε (2 * q.U₀)
  left : X g ∈ Rc g
  right : Y g ∈ Rc g
  cost : wdist (dz D q.t g) w₀ (annA d) (X g) (Y g) ≤ ENNReal.ofReal q.U₀
  /-- (7.9) -/
  bad : ENNReal.ofReal (q.c' - q.Γ) * wdist (dz D q.t g) w₀ (annA d) (X g) (Y g) ≤ wdist (dz D q.s g) w₀ (annA d) (X g) (Y g)
  geo : IsMin (dm D q.t g (fsum Z q.r)) w₀ (annA d) (sel (addF g (fsum Z q.r))) 0 1
  start : sel (addF g (fsum Z q.r)) 0 = X g
  stop : sel (addF g (fsum Z q.r)) 1 = Y g
  /-- (7.7) -/
  gain : wdist (dm D q.t g (fsum Z q.r)) w₀ (annA d) (X g) (Y g) + ENNReal.ofReal (q.g₀ * q.k * q.u) ≤ wdist (dz D q.t g) w₀ (annA d) (X g) (Y g)
  /-- undoing the changes on this path costs at most `C₆ m u` -/
  undo : wlen (dz D q.t g) w₀ (sel (addF g (fsum Z q.r))) 0 1 ≤ wdist (dm D q.t g (fsum Z q.r)) w₀ (annA d) (X g) (Y g) + ENNReal.ofReal (q.C₆ * Z.card * q.u)
  contacts : ∀ τ ∈ Icc (0 : ℝ) 1, 6 / 5 ≤ ‖sel (addF g (fsum Z q.r)) τ‖ → ‖sel (addF g (fsum Z q.r)) τ‖ ≤ 9 / 5 → sel (addF g (fsum Z q.r)) τ ∈ Rc g
  active : ∀ p ∈ Z, Active (dm D q.t g (fsum Z q.r)) (dm D q.s g (fsum Z q.r)) q.v (q.bv * q.u) p.1 q.r (sel (addF g (fsum Z q.r))) 0 1

/-! ### The order of the constants -/

section Node
variable [NeZero d]

/-- **The frame of the steps of Section 7.** Order: `K`; `p₀`, `p₁`; the exponents `χ` and the interval; `b₀` (exponent for the calibration (4.8)); the family with its `β`, `θ`, `R`; the calibration `E log Z_t = 0`; the density `φ` of the averages; `b₁`; the weight `w₀` on `𝒜` with exponent `> b₁`.
What is chosen inside `body` is a "fixed constant" of Section 7. Only `StR2` (through `StQ10`) uses the calibration; `b₀` must not depend on the family, because the calibration changes the family. -/
def RNode (d : ℕ) [NeZero d] (body : NoiseKernel d → (ℝ → ℝ) → (ℝ → Distr d → LSCMetric (Space d)) → ℝ → ℝ → PinDensity (Space d) → (Space d → ℝ) → Prop) : Prop :=
  ∀ K : NoiseKernel d, ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧ ∀ (χ : ℝ → ℝ) (a b : ℝ), ∃ b₀ : ℝ, ∀ (D : ℝ → Distr d → LSCMetric (Space d)) (β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ →
    ∀ (wB : Space d → ℝ) (Pw pw : ℝ) (η : PinDensity (Space d)), IsCal b₀ wB Pw pw η → IsCalib K D wB Pw η a b → ∀ φ : PinDensity (Space d),
      ∃ b₁ : ℝ, ∀ (w₀ : Space d → ℝ) (p : ℝ), b₁ < p → IsBdyWeight (annA d) w₀ p (platA d) → body K χ D a b φ w₀

end Node

end ChargeContinuity.Skel
