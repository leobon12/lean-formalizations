import ChargeContinuity.SkelDef2
import ChargeContinuity.S3
import ChargeContinuity.StatementCheckTopology
import NonposCharge.Defs.S15

/-!
# Words of Sections 8 and 9 (`StS1` to `StS10`, `StU1` to Corollary 9.2)

| notation | Lean |
|---|---|
| template: ball `U = B(c,R)`, weight `w` as in `StA6` with exponent `p`, compact plateau `Pl ⊆ U` | `IsTpl p c R w Pl` |
| `M_t(x,y) = (w·D_t^g)(x,y;U)` | `Mloc D w U g t x y`; it is `∞` if `x ∉ U` or `y ∉ U` |
| `φ(l) = l/(1+l)`, `φ(∞) = 1` | `phi l` |
| test function `f ≥ 0`, Lipschitz, compact support in `U² × [0,1]`; `Y = sup{f(x,y,a) : a ≥ φ(F(x,y))}` | `IsTest U f`, `Yt U f F` |
| `\|log(1+A) - log(1+B)\|` for `A, B ∈ [0,∞]` (`0` if both are `∞`, `∞` if one is) | `ldist A B` |
| `𝓡 = {x ∈ F : x regular with data (q,δ,H,k₀)}` | `Reg φ g q δ H k₀ F` |
| parameters `t ∈ I` with `q ≤ q(t)` | `parI χ I q` |
| the tail bound of (8.1) | `S3.Tail P Ψ I ρ` (`S3`) |
| `F_n → F` in the epigraph topology over `U × U` | `EpiOn U Fn F` |
| `F` extends `M_s`, `s ∈ S`, continuously to `t ∈ I` | `EpiExt S I U M F` |
| two arms of the band `6r ≤ \|x-z\| ≤ 7r` are joined in the buffer at cost `≤ C(ℓ+ℓ')` | `JoinBand E z r C` |
| "every curve of finite length is Euclidean continuous" | `Curves D` |
| the event of `S4a` to `S6a`, as a statement about one realization | `SimEvent S I E p w C` |
| continuous modification on a set `J` of parameters | `IsModOn J D Dhat` |

Constants of the band: radii `6r`, `7r`; buffer `5.5r < |x-z| < 7.5r`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel

variable {d : ℕ}

/-! ### Local penalized metrics and their epigraphs -/

/-- a template: the ball `U = B(c,R)` and a weight which blows up like `dist^{-p}` at `∂U` and is `1` on the compact plateau `Pl` -/
structure IsTpl (p : ℝ) (c : Space d) (R : ℝ) (w : Space d → ℝ) (Pl : Set (Space d)) : Prop where
  pos : 0 < R
  compact : IsCompact Pl
  subset : Pl ⊆ Metric.ball c R
  weight : IsBdyWeight (Metric.ball c R) w p Pl

/-- `M_t(x,y) = (w·D_t^g)(x,y;U)` -/
def Mloc (D : ℝ → Distr d → LSCMetric (Space d)) (w : Space d → ℝ) (U : Set (Space d)) (g : Distr d) (t : ℝ) (x y : Space d) : ℝ≥0∞ := wdist (D t g).toExtMetric w U x y

/-- `φ(l) = l/(1+l)`, `φ(∞) = 1` -/
def phi (l : ℝ≥0∞) : ℝ := 1 - ((1 + l)⁻¹).toReal

/-- the epigraph `{(x,y,a) ∈ U² × [0,1] : a ≥ φ(F(x,y))}` -/
def epiS (U : Set (Space d)) (F : Space d → Space d → ℝ≥0∞) : Set (Space d × Space d × ℝ) :=
  {e | e.1 ∈ U ∧ e.2.1 ∈ U ∧ e.2.2 ∈ Icc (0 : ℝ) 1 ∧ phi (F e.1 e.2.1) ≤ e.2.2}

/-- a nonnegative Lipschitz function with compact support in `U² × [0,1]` -/
structure IsTest (U : Set (Space d)) (f : Space d × Space d × ℝ → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ f e
  lipschitz : ∃ C : ℝ≥0, LipschitzWith C f
  support : ∃ Q : Set (Space d), IsCompact Q ∧ Q ⊆ U ∧ ∀ e, f e ≠ 0 → e.1 ∈ Q ∧ e.2.1 ∈ Q

/-- `Y = sup f` over the epigraph -/
def Yt (U : Set (Space d)) (f : Space d × Space d × ℝ → ℝ) (F : Space d → Space d → ℝ≥0∞) : ℝ := sSup (f '' epiS U F)

/-- `|log(1+A) - log(1+B)|`, with values in `[0,∞]` -/
def ldist (A B : ℝ≥0∞) : ℝ≥0∞ := ⨅ (u : ℝ) (_ : 0 ≤ u ∧ 1 + A ≤ ENNReal.ofReal (Real.exp u) * (1 + B) ∧ 1 + B ≤ ENNReal.ofReal (Real.exp u) * (1 + A)), ENNReal.ofReal u

/-- the points of `F` which are regular with the data `(q,δ,H,k₀)` -/
def Reg (φ : PinDensity (Space d)) (g : Distr d) (q δ H k₀ : ℝ) (F : Set (Space d)) : Set (Space d) := {x | x ∈ F ∧ RegPt φ g q δ H k₀ x}

/-- the parameters of `I` with `q ≤ q(t)` -/
def parI (χ : ℝ → ℝ) (I : Set ℝ) (q : ℝ) : Set ℝ := {t | t ∈ I ∧ q ≤ chg χ t}

/-! ### Convergence of epigraphs over `U × U` -/

/-- **`F_n → F` in the epigraph topology over `U × U`**: (L) and (R) at the points of `U` -/
structure EpiOn (U : Set (Space d)) (Fn : ℕ → Space d → Space d → ℝ≥0∞) (F : Space d → Space d → ℝ≥0∞) : Prop where
  lower : ∀ x ∈ U, ∀ y ∈ U, ∀ xn yn : ℕ → Space d, Tendsto xn atTop (𝓝 x) → Tendsto yn atTop (𝓝 y) → F x y ≤ liminf (fun n => Fn n (xn n) (yn n)) atTop
  recovery : ∀ x ∈ U, ∀ y ∈ U, ∃ xn yn : ℕ → Space d, Tendsto xn atTop (𝓝 x) ∧ Tendsto yn atTop (𝓝 y) ∧ Tendsto (fun n => Fn n (xn n) (yn n)) atTop (𝓝 (F x y))

/-- **`F` is the continuous extension of `M_s`, `s ∈ S`, to `I`**: `M_{s_n} → F_t` over `U × U` for every sequence `s_n ∈ S`, `s_n → t ∈ I` -/
def EpiExt (S I : Set ℝ) (U : Set (Space d)) (M F : ℝ → Space d → Space d → ℝ≥0∞) : Prop :=
  ∀ t ∈ I, ∀ sn : ℕ → ℝ, (∀ n, sn n ∈ S) → Tendsto sn atTop (𝓝 t) → EpiOn U (fun n => M (sn n)) (F t)

theorem epiOn_univ {Dn : ℕ → LSCMetric (Space d)} {D : LSCMetric (Space d)} : EpiOn univ (fun n x y => Dn n (x, y)) (fun x y => D (x, y)) ↔ LscConverges Dn D :=
  ⟨fun h => ⟨fun x y xn yn => h.lower x (mem_univ _) y (mem_univ _) xn yn, fun x y => h.recovery x (mem_univ _) y (mem_univ _)⟩,
    fun h => ⟨fun x _ y _ xn yn => h.lower x y xn yn, fun x _ y _ => h.recovery x y⟩⟩

theorem EpiOn.mono {U V : Set (Space d)} {Fn : ℕ → Space d → Space d → ℝ≥0∞} {F : Space d → Space d → ℝ≥0∞} (h : EpiOn U Fn F) (hV : V ⊆ U) : EpiOn V Fn F :=
  ⟨fun x hx y hy => h.lower x (hV hx) y (hV hy), fun x hx y hy => h.recovery x (hV hx) y (hV hy)⟩

/-! ### Bands, curves -/

/-- **(8.3) at one band**: any two arms of `6r ≤ |x-z| ≤ 7r` are joined, at points on them, inside `5.5r < |x-z| < 7.5r`, at cost `≤ C(ℓ+ℓ')` -/
def JoinBand (E : ExtMetric (Space d)) (z : Space d) (r C : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (u v : ℝ) (Q : ℝ → Space d) (u' v' : ℝ), IsArm .round E z r 6 7 P u v → IsArm .round E z r 6 7 Q u' v' →
    Join E (oband .round z r (11 / 2) (15 / 2)) P u v Q u' v' (ENNReal.ofReal C * (E.len P u v + E.len Q u' v'))

/-- the curves of finite length are Euclidean continuous (clause `curves` of Definition 1.1) -/
def Curves (D : LSCMetric (Space d)) : Prop :=
  ∀ (γ : ℝ → Space d) (a b : ℝ), D.toExtMetric.IsCurve γ a b → D.toExtMetric.len γ a b ≠ ∞ → ContinuousOn γ (Icc a b)

/-- the ball `U_j = B(0, 3(j+1))` and the plateau `B̄(0, 2(j+1))` of (8.4) -/
def Uj (d j : ℕ) : Set (Space d) := Metric.ball 0 (3 * (j + 1))
def Pj (d j : ℕ) : Set (Space d) := Metric.closedBall 0 (2 * (j + 1))

/-- **The simultaneous event**, for one realization `E_s`, `s ∈ S`, of the metrics: what `S4a`, `StS5` and `S6a` give almost surely and what `StS7`, `StS8` and `StS10` use. `w j` is the weight on `U_j`. -/
structure SimEvent (S I : Set ℝ) (E : ℝ → LSCMetric (Space d)) (p : ℝ) (w : ℕ → Space d → ℝ) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  tpl : ∀ j : ℕ, IsTpl p 0 (3 * (j + 1)) (w j) (Pj d j)
  length : ∀ s ∈ S, (E s).toExtMetric.IsLength
  curves : ∀ s ∈ S, Curves (E s)
  /-- `S4a`: the local families extend continuously to `I` -/
  ext : ∀ j, ∃ F, EpiExt S I (Uj d j) (fun s => wdist (E s).toExtMetric (w j) (Uj d j)) F
  /-- `StS5`, (8.2) -/
  sep : ∀ j, ∀ F : Set (Space d), IsCompact F → F ⊆ Uj d j → ∀ a' : ℝ, 0 < a' → ∃ m : ℝ, 0 < m ∧ ∀ s ∈ S, ∀ x ∈ F, ∀ y ∈ F, a' ≤ ‖x - y‖ → ENNReal.ofReal m ≤ wdist (E s).toExtMetric (w j) (Uj d j) x y
  /-- `S6a`: good bands about every point, at arbitrarily small scales -/
  small : ∀ (x : Space d) (ε : ℝ), 0 < ε → ∃ (z : Space d) (r : ℝ), 0 < r ∧ r ≤ ε ∧ ‖x - z‖ ≤ r ∧ ∀ s ∈ S, JoinBand (E s).toExtMetric z r C
  /-- `S6a`: good bands about `0`, at arbitrarily large scales -/
  large : ∀ M : ℝ, ∃ r : ℝ, M ≤ r ∧ 0 < r ∧ ∀ s ∈ S, JoinBand (E s).toExtMetric 0 r C

/-! ### Modifications on a set of parameters, scalar multiples -/

/-- `M_{ψ_n} → M_ψ` in the lsc topology for all `ψ_n → ψ` in `J` -/
def LscContOn (J : Set ℝ) (M : ℝ → LSCMetric (Space d)) : Prop :=
  ∀ (ψn : ℕ → ℝ) (ψ : ℝ), (∀ n, ψn n ∈ J) → ψ ∈ J → Tendsto ψn atTop (𝓝 ψ) → LscConverges (fun n => M (ψn n)) (M ψ)

/-- **`D̂` is a continuous modification of `t ↦ D_t`, `t ∈ J`**: the clauses of `IsContinuousModification` with `J` for `(0,∞)`. The clause `curves` follows from the others and from Definition 1.1 (`IsModOn.curves`). -/
structure IsModOn (J : Set ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (Dhat : Distr d → ℝ → LSCMetric (Space d)) : Prop where
  measurable : Measurable[(AllChargeCovariance.cylinder ⊤).prod inferInstance] fun p : Distr d × J => Dhat p.1 p.2
  modification : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P → ∀ t ∈ J, ∀ᵐ ω ∂P, Dhat (h ω) t = D t (h ω)
  length : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P → ∀ᵐ ω ∂P, ∀ t ∈ J, (Dhat (h ω) t).toExtMetric.IsLength
  continuous : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P → ∀ᵐ ω ∂P, LscContOn J (Dhat (h ω))

/-- `c · D` for `c > 0` (and `D` for `c ≤ 0`, which is not used) -/
def scal (c : ℝ) (D : LSCMetric (Space d)) : LSCMetric (Space d) := if h : 0 < c then ST.smul c h D else D

theorem scal_apply {c : ℝ} (hc : 0 < c) (D : LSCMetric (Space d)) (x : Space d × Space d) : scal c D x = ENNReal.ofReal c * D x := by rw [scal, dite_eq_left hc]; rfl

/-- the family `t ↦ c(t) · D_t` -/
def scalF (c : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) : ℝ → Distr d → LSCMetric (Space d) := fun t g => scal (c t) (D t g)

/-- the norm `|x|_∞` as a seminorm, for the levels of Lemma 9.1 -/
def supN (d : ℕ) : Seminorm ℝ (Space d) := Seminorm.of (fun x => ‖WithLp.ofLp x‖) (fun x y => by simpa using norm_add_le (WithLp.ofLp x) (WithLp.ofLp y)) fun c x => by simp [norm_smul]

theorem supN_apply (x : Space d) : supN d x = gau .cubic x := rfl

end ChargeContinuity.Skel
