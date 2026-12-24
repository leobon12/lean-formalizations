import StrongConfluence.UsaMain

/-!
# The chaining, part 1: routes of the mesh, one realization

* `site` in the sup norm: `site_dist`, `withinInf_of_site`, `exists_near_site`, `site_two` (the child is the same point of space).
* `edge_to_D`: an edge of cost `≤ M` in `𝓛_r`, `H_r ≤ u` on its constraint: distance `≤ r^{ξq} e^{ξu} M` in `D(h)`.
* **`route_cost`**: along a lattice path of good sites the marked points have distance `≤ (number of sites)·r^{ξq} e^{ξu} M` in every set `V` which contains the constraints of its edges and on which `H_r ≤ u`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric StrongConfluence.Noi StrongConfluence.Nrm StrongConfluence.Lem StrongConfluence.Msh StrongConfluence.Usa
open NonposCharge hiding cbox_mono isCompact_cbox
open HigherDimLFPP.DGZ (cbox obox latPt latPt_apply)
open HigherDimLFPP.Perc
open AllChargeCovariance hiding intDist
open scoped ENNReal

namespace StrongConfluence.Chn

variable {d : ℕ}

/-! ### Sites -/

theorem site_apply (k : ℕ) (z : Zd d) (i : Fin d) : site k z i = 2⁻¹ ^ k * z i := rfl

theorem site_dist (k : ℕ) (y z : Zd d) (i : Fin d) : |site k y i - site k z i| = 2⁻¹ ^ k * |(y i : ℝ) - z i| := by
  rw [site_apply, site_apply, ← mul_sub, abs_mul, abs_of_pos (by positivity)]

theorem site_two (k : ℕ) (z : Zd d) : site (k + 1) ((2 : ℤ) • z) = site k z := by
  ext i
  have h : ((((2 : ℤ) • z) i : ℤ) : ℝ) = 2 * z i := by simp
  rw [site_apply, site_apply, h, pow_succ]; ring

theorem withinInf_of_site {k n : ℕ} {y z : Zd d} (h : ∀ i, |site k y i - site k z i| ≤ n * 2⁻¹ ^ k) : WithinInf (n : ℤ) y z := fun i => by
  have h1 := h i
  rw [site_dist, mul_comm] at h1
  have h2 : |(y i : ℝ) - z i| ≤ n := le_of_mul_le_mul_right h1 (by positivity)
  exact_mod_cast h2

theorem site_mem {k : ℕ} {n : ℤ} {y z : Zd d} (h : WithinInf n y z) {x : Space d} {a : ℝ} (hz : site k z ∈ cbox x (a * 2⁻¹ ^ k)) : site k y ∈ cbox x ((a + n) * 2⁻¹ ^ k) := fun i => by
  have h1 : |(y i : ℝ) - z i| ≤ n := by exact_mod_cast h i
  have h2 := abs_sub_le (site k y i) (site k z i) (x i)
  have h3 : |site k z i - x i| ≤ a * 2⁻¹ ^ k := hz i
  rw [site_dist] at h2
  have h4 : (2⁻¹ : ℝ) ^ k * |(y i : ℝ) - z i| ≤ 2⁻¹ ^ k * n := mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

theorem cbox_sub {x y : Space d} {a b c : ℝ} (hy : y ∈ cbox x a) (h : a + b ≤ c) : cbox y b ⊆ cbox x c := fun w hw i =>
  (abs_sub_le (w i) (y i) (x i)).trans (by linarith [hw i, hy i])

theorem exists_near_site (k : ℕ) (x : Space d) : ∃ z : Zd d, site k z ∈ cbox x (2⁻¹ ^ k) := by
  refine ⟨fun i => round (2 ^ k * x i), fun i => ?_⟩
  have h1 := abs_sub_round (2 ^ k * x i)
  have h2 : (2⁻¹ : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
  have h3 : site k (fun i => round (2 ^ k * x i)) i - x i = -(2⁻¹ ^ k * (2 ^ k * x i - round (2 ^ k * x i))) := by
    rw [site_apply]; linear_combination (x i) * h2
  rw [h3, abs_neg, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (by linarith)

/-! ### Costs along a path -/

/-- the triangle inequality along a lattice path -/
theorem chain_cost {E : ExtMetric (Space d)} {V : Set (Space d)} {a : Zd d → Space d} {B : ℝ≥0∞} : ∀ (γ : List (Zd d)) {u v : Zd d}, γ.IsChain LAdj → γ.head? = some u → γ.getLast? = some v → (∀ y ∈ γ, a y ∈ V) →
    (∀ y ∈ γ, ∀ w, LAdj y w → intDist E V (a y) (a w) ≤ B) → intDist E V (a u) (a v) ≤ γ.length * B
  | [], _, _, _, h, _, _, _ => by simp at h
  | [y], u, v, _, h, h', hV, _ => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h h'
    subst h; subst h'
    rw [Tkt.intDist_self (hV y (by simp))]; exact zero_le
  | y :: w :: l, u, v, hc, h, h', hV, hB => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at h'
    have ih := chain_cost (w :: l) hc.2 rfl h' (fun z hz => hV z (List.mem_cons_of_mem _ hz)) fun z hz => hB z (List.mem_cons_of_mem _ hz)
    refine (Tkt.intDist_triangle _ (a w) _).trans ((add_le_add (hB y (by simp) w hc.1) ih).trans_eq ?_)
    rw [List.length_cons (a := y)]; push_cast; ring

variable [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-- the conclusion of `Msh.cost_to_D` at the level `k`, for one `ω` -/
def CostAt (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (k : ℕ) (ω : Ω) : Prop :=
  ∀ (F : Set (Space d)) (u : ℝ), (∀ x ∈ F, H S (2⁻¹ ^ k) ω x ≤ u) → ∀ x y,
    intDist (nrm ξ ρ D (field S ω)).toExtMetric F x y ≤ ENNReal.ofReal ((2⁻¹ ^ k) ^ (ξ * q) * Real.exp (ξ * u)) * intDist (strip ξ q ρ D S (2⁻¹ ^ k) ω) F x y

theorem ae_costAt (hD : IsExponentialMetric ξ q ρ D) (hξ : 0 ≤ ξ) (S : Setup K P) : ∀ᵐ ω ∂P, ∀ k, CostAt ξ q ρ D S k ω := ae_all_iff.2 fun k => cost_to_D hD hξ S (by positivity)

/-- one edge -/
theorem edge_to_D {S : Setup K P} {k : ℕ} {ω : Ω} (hc : CostAt ξ q ρ D S k ω) {R M u : ℝ} {z : Zd d} {j : ℕ} {w : Zd d} (hM : ecost ξ q ρ D S R k z j w ω ≤ ENNReal.ofReal M) {V : Set (Space d)}
    (hV : cbox (site k z) (R * 2⁻¹ ^ k) ⊆ V) (hH : ∀ x ∈ V, H S (2⁻¹ ^ k) ω x ≤ u) :
    intDist (nrm ξ ρ D (field S ω)).toExtMetric V (mpt ξ q ρ D S k z ω) (mpt ξ q ρ D S (k + j) w ω) ≤ ENNReal.ofReal ((2⁻¹ ^ k) ^ (ξ * q) * Real.exp (ξ * u) * M) := by
  refine (Tkt.intDist_anti hV _ _).trans ((hc _ u (fun x hx => hH x (hV hx)) _ _).trans ?_)
  rw [ENNReal.ofReal_mul (q := M) (by positivity)]
  exact mul_le_mul_right hM _

theorem mpt_mem' (S : Setup K P) {R : ℝ} (hR : 1 / 10 ≤ R) (k : ℕ) (z : Zd d) (ω : Ω) : mpt ξ q ρ D S k z ω ∈ cbox (site k z) (R * 2⁻¹ ^ k) :=
  cbox_mono _ (by have : (0 : ℝ) < 2⁻¹ ^ k := by positivity
                  nlinarith) (mpt_mem S k z ω)

/-- **The cost of a good route.** -/
theorem route_cost {S : Setup K P} {k : ℕ} {ω : Ω} (hc : CostAt ξ q ρ D S k ω) {R M u : ℝ} (hR : 1 / 10 ≤ R) {γ : List (Zd d)} {z w : Zd d} (h1 : γ.IsChain LAdj) (h2 : γ.head? = some z) (h3 : γ.getLast? = some w)
    (hg : ∀ y ∈ γ, y ∈ good ξ q ρ D S R M k ω) {V : Set (Space d)} (hV : ∀ y ∈ γ, cbox (site k y) (R * 2⁻¹ ^ k) ⊆ V) (hH : ∀ x ∈ V, H S (2⁻¹ ^ k) ω x ≤ u) :
    intDist (nrm ξ ρ D (field S ω)).toExtMetric V (mpt ξ q ρ D S k z ω) (mpt ξ q ρ D S k w ω) ≤ γ.length * ENNReal.ofReal ((2⁻¹ ^ k) ^ (ξ * q) * Real.exp (ξ * u) * M) :=
  chain_cost γ h1 h2 h3 (fun y hy => hV y hy (mpt_mem' S hR k y ω)) fun y hy w hw => edge_to_D (j := 0) hc ((hg y hy) w hw).1 (hV y hy) hH

end StrongConfluence.Chn
