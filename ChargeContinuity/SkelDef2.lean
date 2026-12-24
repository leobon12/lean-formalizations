import ChargeContinuity.SkelDef
import ChargeContinuity.CanHiChaosZoom

/-!
# The common words, part 2: sites, edge costs, the simultaneous data, the annular test

| notation | Lean |
|---|---|
| chaos `μ^{(k)}` of `-X_k` at `β` | `chaosK S β k ω` (`StCH`, `CanHi.chaosK`), the vague limit of `exp(-β(H_n - H_k) - ½β²(n-k) log 2) dx`; `chaosK S β 0 = chaos S β` |
| ball `A_{k,i} = B̄(8·2^{-k} i, 2^{-k}/32)` | `sball k i`, centre `sctr k i` |
| normalized measure `μ_{A_{k,i}}` | `smeas S β k i ω` |
| `L₀ = 1000(d+1)` | `L0 d` |
| cost of an edge at the site `(k,i)`: `2^{kχ(t)} D_t^{X_k}(z,z'; B̄(8·2^{-k} i, L 2^{-k}))` | `ecost S χ D L t k i z z' ω`, `L = L0 d` |
| edges `i ~ i'` on one level, `i → 2i + e₁` to the next | `IsEdge k i k' i'`; `child i` |
| (up) for `T`, `R` with the allowance `p₁` | `Up K χ D β T R p₁` |
| `R_t(β)` | `Rq K χ D β p₁ t ∈ [0,∞]`; (up) holds for `T = {t}` with every `R > R_t(β)` (`up_of_Rq_lt`) |
| good point, open site, eligible site | `GoodPt`, `OpenSite`, `EligSite` |
| simultaneous data `(θ, R, T)` | `IsSimData K χ D β I T θ R p₀ p₁` |
| `𝒜`, `𝒜₀`, `𝒜₁`, the test `𝓗(b')` of (5.5) | `oband .round 0 1 (1/4) 4`, `cband .round 0 1 (1/2) 3`, `cband .round 0 1 1 2`; `HTest D E Mcap b'` |

A site carries the ball about its own centre: the edge from `(k,i)` uses the ball of radius `L₀ 2^{-k}` about `sctr k i`. So `i → i'` and `i' → i` are two different edges, and both are tested, each at its own site. The edge from the parent does not count for the child, so the law of "open" does not depend on the site.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open HigherDimLFPP.DGZ (latPt)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel

variable {d : ℕ}

/-! ### Sites -/

/-- the centre `8·2^{-k} i` -/
def sctr (k : ℕ) (i : Zd d) : Space d := latPt (8 * msh k) i
/-- the ball `A_{k,i}` -/
def sball (k : ℕ) (i : Zd d) : Set (Space d) := Metric.closedBall (sctr k i) (msh k / 32)

/-- `L₀ = 1000(d+1)` -/
def L0 (d : ℕ) : ℝ := 1000 * (d + 1)

section
variable [NeZero d]

/-- the first coordinate direction of the lattice -/
def e1 : Zd d := Pi.single 0 1
/-- the child `2i + e₁` of the site `i`, on the next level (literally `B4.child e1 i`) -/
def child (i : Zd d) : Zd d := (2 : ℤ) • i + e1

/-- **The edges**: to a nearest neighbour on the same level, and to the child -/
def IsEdge (k : ℕ) (i : Zd d) (k' : ℕ) (i' : Zd d) : Prop := (k' = k ∧ LAdj i i') ∨ (k' = k + 1 ∧ i' = child i)

variable {K : NoiseKernel d}

section Noise
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **`μ^{(k)}`, the chaos of `-X_k`** at `β`: the vague limit of `exp(-β(H_n - H_k) - ½ β² (n-k) log 2) dx` as `n → ∞`. It is `CanHi.chaosK` of `StCH` at the integer depth `k`; all facts are there: existence, mean, positivity, thickness, change of the depth,
the scale rule. -/
def chaosK (S : Setup K P) (β : ℝ) (k : ℕ) (ω : Ω) : Measure (Space d) := CanHi.chaosK S β k ω

theorem chaosK_zero (S : Setup K P) (β : ℝ) (ω : Ω) : chaosK S β 0 ω = chaos S β ω := by rw [chaosK, Nat.cast_zero, CanHi.chaosK_zero]

/-- **the normalized chaos in the ball of a site** -/
def smeas (S : Setup K P) (β : ℝ) (k : ℕ) (i : Zd d) (ω : Ω) : Measure (Space d) := (chaosK S β k ω)[|sball k i]

/-- **the cost of an edge at the site `(k,i)`** between the points `z`, `z'`, in units of level `k`, for paths in the ball of radius `L 2^{-k}` -/
def ecost (S : Setup K P) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (L t : ℝ) (k : ℕ) (i : Zd d) (z z' : Space d) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (k * χ t)) * intDist (D t (Xk S k ω)).toExtMetric (Metric.closedBall (sctr k i) (L * msh k)) z z'

theorem ecost_zero (S : Setup K P) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (L t : ℝ) (i : Zd d) (z z' : Space d) (ω : Ω) :
    ecost S χ D L t 0 i z z' ω = intDist (D t (S.Hfine ω)).toExtMetric (Metric.closedBall (sctr 0 i) L) z z' := by simp [ecost, Xk_zero]

/-- the pairs of points of the edge which cost more than `R` for some `t ∈ T` -/
def dear (S : Setup K P) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (T : Set ℝ) (R : ℝ) (k : ℕ) (i : Zd d) (ω : Ω) : Set (Space d × Space d) :=
  {p | ∃ t ∈ T, ENNReal.ofReal R < ecost S χ D (L0 d) t k i p.1 p.2 ω}

/-- **`z` is a good point of the site `(k,i)`**: for each edge from the site, all but `1/10` of the mass at the other end is reached at cost `≤ R`, for all `t ∈ T` at once -/
def GoodPt (S : Setup K P) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β : ℝ) (T : Set ℝ) (R : ℝ) (k : ℕ) (i : Zd d) (ω : Ω) (z : Space d) : Prop :=
  z ∈ sball k i ∧ ∀ (k' : ℕ) (i' : Zd d), IsEdge k i k' i' → smeas S β k' i' ω {z' | (z, z') ∈ dear S χ D T R k i ω} ≤ 1 / 10

/-- **the site `(k,i)` is open**: its measure and those at the other ends of its edges are probability measures, and at most `1/10` of its mass is not good -/
def OpenSite (S : Setup K P) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β : ℝ) (T : Set ℝ) (R : ℝ) (k : ℕ) (i : Zd d) (ω : Ω) : Prop :=
  IsProbabilityMeasure (smeas S β k i ω) ∧ (∀ (k' : ℕ) (i' : Zd d), IsEdge k i k' i' → IsProbabilityMeasure (smeas S β k' i' ω)) ∧
    smeas S β k i ω {z | ¬ GoodPt S χ D β T R k i ω z} ≤ 1 / 10

/-- **eligible sites** of a family of sets `O k` of open sites: `i` is open, and on the next level its child and all neighbours of its child are open. So for eligible neighbours `i`, `i'` the two-step path `child i, child i + (i' - i), child i'` is open;
this is the form which `StB4` uses. The children of the other neighbours of `i` are not asked for. -/
def EligSite (O : ℕ → Set (Zd d)) (k : ℕ) (i : Zd d) : Prop := i ∈ O k ∧ child i ∈ O (k + 1) ∧ ∀ w, LAdj (child i) w → w ∈ O (k + 1)

end Noise

/-! ### The simultaneous data -/

/-- **(up)**: for each unit edge from the site `0`, the edge law of `sup_{t ∈ T} cost_t` gives mass at most `p₁` to `(R,∞]`. The edge law is: a noise, then two points which are independent samples of the normalized chaos in the two balls. -/
def Up (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β : ℝ) (T : Set ℝ) (R p₁ : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k' : ℕ) (i' : Zd d), IsEdge 0 0 k' i' →
    ∫⁻ ω, ((smeas S β 0 0 ω).prod (smeas S β k' i' ω)) (dear S χ D T R 0 0 ω) ∂P ≤ ENNReal.ofReal p₁

theorem dear_anti {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {T T' : Set ℝ} {R R' : ℝ} (hT : T' ⊆ T) (hR : R ≤ R') (k : ℕ) (i : Zd d) (ω : Ω) :
    dear S χ D T' R' k i ω ⊆ dear S χ D T R k i ω := fun _ ⟨t, ht, h⟩ => ⟨t, hT ht, (ENNReal.ofReal_le_ofReal hR).trans_lt h⟩

theorem Up.mono {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {β : ℝ} {T T' : Set ℝ} {R R' p₁ p₁' : ℝ} (h : Up K χ D β T R p₁) (hT : T' ⊆ T) (hR : R ≤ R') (hp : p₁ ≤ p₁') :
    Up K χ D β T' R' p₁' := fun S k' i' he =>
  (lintegral_mono fun ω => measure_mono (dear_anti S hT hR 0 0 ω)).trans ((h S k' i' he).trans (ENNReal.ofReal_le_ofReal hp))

/-- without parameters (up) holds -/
theorem up_empty (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β R p₁ : ℝ) : Up K χ D β ∅ R p₁ := fun S k' i' _ => by simp [dear]

/-- **`R_t(β)`**: the infimum of the `R ≥ 1` with (up) for `T = {t}`; `∞` if there is none. -/
def Rq (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β p₁ t : ℝ) : ℝ≥0∞ := ⨅ (R : ℝ) (_ : 1 ≤ R ∧ Up K χ D β {t} R p₁), ENNReal.ofReal R

theorem Rq_lt_top_iff {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {β p₁ t : ℝ} : Rq K χ D β p₁ t < ∞ ↔ ∃ R : ℝ, 1 ≤ R ∧ Up K χ D β {t} R p₁ := by
  simp only [Rq, iInf_lt_iff]
  exact ⟨fun ⟨R, h, _⟩ => ⟨R, h⟩, fun ⟨R, h⟩ => ⟨R, h, ENNReal.ofReal_lt_top⟩⟩

theorem one_le_Rq {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {β p₁ t : ℝ} : 1 ≤ Rq K χ D β p₁ t := le_iInf₂ fun _ h => ENNReal.one_le_ofReal.2 h.1

theorem Rq_le {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {β p₁ t R : ℝ} (h1 : 1 ≤ R) (h : Up K χ D β {t} R p₁) : Rq K χ D β p₁ t ≤ ENNReal.ofReal R := iInf₂_le R ⟨h1, h⟩

/-- every `R > R_t(β)` is allowed -/
theorem up_of_Rq_lt {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {β p₁ t R : ℝ} (h : Rq K χ D β p₁ t < ENNReal.ofReal R) : 1 ≤ R ∧ Up K χ D β {t} R p₁ := by
  simp only [Rq, iInf_lt_iff] at h
  obtain ⟨R', h', hlt⟩ := h
  have h1 : R' ≤ R := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith [h'.1])).1 hlt |>.le
  have h2 : Up K χ D β {t} R' p₁ := h'.2
  exact ⟨h'.1.trans h1, Up.mono h2 Subset.rfl h1 le_rfl⟩

/-- **The simultaneous data**: a countable set `T ⊆ I` of parameters with (low) for `θ` and (up) for `R`. -/
structure IsSimData (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β : ℝ) (I T : Set ℝ) (θ R p₀ p₁ : ℝ) : Prop where
  countable : T.Countable
  subset : T ⊆ I
  theta_pos : 0 < θ
  theta_le : θ ≤ 1
  one_le_R : 1 ≤ R
  low : Low K D T θ p₀
  up : Up K χ D β T R p₁

/-- one parameter: `T = {t}`, `θ = 1`, any `R > R_t(β)` -/
theorem IsSimData.single {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {β p₀ p₁ t R : ℝ} {I : Set ℝ} (hI : IsUnit2 K D I p₀) (ht : t ∈ I) (h : Rq K χ D β p₁ t < ENNReal.ofReal R) :
    IsSimData K χ D β I {t} 1 R p₀ p₁ := ⟨countable_singleton t, singleton_subset_iff.2 ht, one_pos, le_rfl, (up_of_Rq_lt h).1, hI.low t ht, (up_of_Rq_lt h).2⟩

end

/-! ### The annular test, (5.5) -/

/-- **`𝓗(b')`**, (5.5), for the two metrics `D`, `E` in the unit annulus: for every parent `P` (a `D`-path in `𝒜₀ = {1/2 ≤ |x| ≤ 3}` between its boundary spheres, `2`-quasigeodesic for comparisons in `𝒜 = {1/4 < |x| < 4}`, of length `≤ Mcap`)
and every middle crossing `P_{uv}` in `𝒜₁ = {1 ≤ |x| ≤ 2}`: `E(P(u),P(v);𝒜) ≤ b' len_D(P_{uv})`. The pin of the field in `3.1 < |x| < 3.3` is in the choice of `D` and `E`. -/
def HTest (D E : ExtMetric (Space d)) (Mcap b' : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (u v : ℝ), IsArm .round D 0 1 (1 / 2) 3 P u v → IsQGeo D (oband .round 0 1 (1 / 4) 4) 2 P u v → D.len P u v ≤ ENNReal.ofReal Mcap →
    ∀ s t, u ≤ s → s ≤ t → t ≤ v → IsArm .round D 0 1 1 2 P s t → intDist E (oband .round 0 1 (1 / 4) 4) (P s) (P t) ≤ ENNReal.ofReal b' * D.len P s t

theorem HTest.mono {D E : ExtMetric (Space d)} {Mcap Mcap' b b' : ℝ} (h : HTest D E Mcap b) (hM : Mcap' ≤ Mcap) (hb : b ≤ b') : HTest D E Mcap' b' := fun P u v h1 h2 h3 s t hs hst ht h4 =>
  (h P u v h1 h2 (h3.trans (ENNReal.ofReal_le_ofReal hM)) s t hs hst ht h4).trans (by gcongr)

/-- extreme case: for `D = E` the test holds with `b' = 1` -/
theorem hTest_self (D : ExtMetric (Space d)) (Mcap : ℝ) : HTest D D Mcap 1 := fun P u v h1 _ _ s t hs hst ht h4 => by
  rw [ENNReal.ofReal_one, one_mul]
  refine Tkt.intDist_le_len' h4.curve (fun x hx => ?_) le_rfl hst le_rfl
  have h5 := h4.mapsTo hx
  simp only [cband, oband, mem_ofPred_eq] at h5 ⊢
  constructor <;> linarith [h5.1, h5.2]

end ChargeContinuity.Skel
