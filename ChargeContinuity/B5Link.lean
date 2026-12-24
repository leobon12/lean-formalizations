import ChargeContinuity.B5Det
import ChargeContinuity.B5Routes

/-!
# `StB5`, part 3: the links in one realization

`linked_of`: from the routes (`Near`, `Routed`), the costs of `StB3`(c), the Weyl rule and a bound for the coarse fields in the ball `nr Λ' k x`, the conclusion `Linked`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B5
open Skel

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {β b Λ : ℝ} {T : Set ℝ} {R : ℝ}

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- the costs of `StB3`(c) at `(k,i)` -/
def Costs (S : Setup K P) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β : ℝ) (T : Set ℝ) (R : ℝ) (ω : Ω) (k : ℕ) (i : Zd d) (z : Space d) : Prop :=
  (∀ z', GoodPt S χ D β T R k i ω z' → ∀ t ∈ T, ecost S χ D (2 * L0 d) t k i z z' ω ≤ ENNReal.ofReal (2 * R)) ∧
    (∀ i' z', LAdj i i' → OpenSite S χ D β T R k i' ω → GoodPt S χ D β T R k i' ω z' → ∀ t ∈ T, ecost S χ D (2 * L0 d) t k i z z' ω ≤ ENNReal.ofReal (3 * R)) ∧
    ∀ z', OpenSite S χ D β T R (k + 1) (child i) ω → GoodPt S χ D β T R (k + 1) (child i) ω z' →
      ∃ w, ∀ t ∈ T, ecost S χ D (2 * L0 d) t k i z w ω ≤ ENNReal.ofReal R ∧ ecost S χ D (2 * L0 d) t (k + 1) (child i) w z' ω ≤ ENNReal.ofReal (2 * R)

/-- **the representatives**: the good points of the open sites in `G k` -/
def reps (S : Setup K P) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β : ℝ) (T : Set ℝ) (R : ℝ) (G : ℕ → Set (Zd d)) (ω : Ω) (k : ℕ) : Set (Space d) :=
  {z | ∃ i ∈ G k, OpenSite S χ D β T R k i ω ∧ GoodPt S χ D β T R k i ω z}

/-- the Weyl bound for the level `k`, the metrics `E t` and the constant `M` -/
def WB (S : Setup K P) (D : ℝ → Distr d → LSCMetric (Space d)) (T : Set ℝ) (E : ℝ → ExtMetric (Space d)) (F : Set (Space d)) (M : ℝ) (k : ℕ) (ω : Ω) : Prop :=
  ∀ t ∈ T, ∀ x y, intDist (E t) F x y ≤ ENNReal.ofReal (Real.exp (t * M)) * intDist (D t (Xk S k ω)).toExtMetric F x y

/-- a route of level `k` with good points at its ends -/
theorem route_cost {S : Setup K P} {ω : Ω} {k : ℕ} (hR : 0 ≤ R) (hC : ∀ i z, OpenSite S χ D β T R k i ω → GoodPt S χ D β T R k i ω z → Costs S χ D β T R ω k i z) {E : ℝ → ExtMetric (Space d)} {F : Set (Space d)} {M : ℝ} (hW : WB S D T E F M k ω)
    {i j : Zd d} {γ : List (Zd d)} (hγ : B4.OpenPath {i | OpenSite S χ D β T R k i ω} i j γ) (hF : ∀ y ∈ γ, Metric.closedBall (sctr k y) (2 * L0 d * msh k) ⊆ F) {z w : Space d}
    (hz : GoodPt S χ D β T R k i ω z) (hw : GoodPt S χ D β T R k j ω w) {t : ℝ} (ht : t ∈ T) :
    intDist (E t) F z w ≤ ENNReal.ofReal (γ.length * (Real.exp (t * M) * (msh k ^ χ t * (3 * R)))) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine chain (G := fun i z => GoodPt S χ D β T R k i ω z) hw γ i z hγ.chain hγ.head hγ.last (fun y hy => exists_good (hγ.mem y hy)) (fun y hy z z' h h' => ?_) (fun y hy y' hy' ha z z' h h' => ?_) hz
  · exact tr (hW t ht) (hF y hy) (((hC y z (hγ.mem y hy) h).1 z' h' t ht).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  · exact tr (hW t ht) (hF y hy) ((hC y z (hγ.mem y hy) h).2.1 y' z' ha (hγ.mem y' hy') h' t ht)

end

omit [NeZero d] in
theorem ball_sub {k j : ℕ} {i : Zd d} {x : Space d} {Λ₀ Λ₁ : ℝ} (h : dist (sctr j i) x ≤ Λ₀ * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k) (hj : msh j ≤ msh k) (hΛ : Λ₀ + 2 * L0 d ≤ Λ₁) :
    Metric.closedBall (sctr j i) (2 * L0 d * msh j) ⊆ nr Λ₁ k x := by
  refine Metric.closedBall_subset_closedBall' ?_
  have h0 := msh_pos k
  have hL : 0 ≤ L0 d := by unfold L0; positivity
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h2 : 2 * L0 d * msh j ≤ 2 * L0 d * (((k : ℝ) + 1) ^ 2 * msh k) := by
    refine mul_le_mul_of_nonneg_left (hj.trans ?_) (by positivity)
    exact le_mul_of_one_le_left h0.le h1
  have h3 := mul_le_mul_of_nonneg_right hΛ (by positivity : 0 ≤ ((k : ℝ) + 1) ^ 2 * msh k)
  change dist (sctr j i) x ≤ Λ₀ * ((k : ℝ) + 1) ^ 2 * msh k at h
  linarith

omit [NeZero d] in
theorem site_near {k : ℕ} {i : Zd d} {z x : Space d} {A : ℝ} (hz : z ∈ sball k i) (h : z ∈ nr A k x) : dist (B4.pt 8 k i) x ≤ (A + 1 / 32) * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k := by
  have h0 := msh_pos k
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h2 : dist z (B4.pt 8 k i) ≤ msh k / 32 := hz
  have h3 : dist z x ≤ A * ((k : ℝ) + 1) ^ 2 * msh k := h
  have h4 := dist_triangle_left (B4.pt 8 k i) x z
  have h5 : msh k ≤ ((k : ℝ) + 1) ^ 2 * msh k := le_mul_of_one_le_left h0.le h1
  change _ ≤ (A + 1 / 32) * ((k : ℝ) + 1) ^ 2 * msh k
  linarith

theorem msh_succ_rpow (k : ℕ) {s Λ₂ : ℝ} (h : |s| ≤ Λ₂) : msh (k + 1) ^ s ≤ 2 ^ Λ₂ * msh k ^ s := by
  rw [show msh (k + 1) = msh k * 2⁻¹ from pow_succ _ _, Real.mul_rpow (msh_pos k).le (by norm_num), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (msh_pos k).le _)
  rw [Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [neg_abs_le s])

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The links, one realization.** `B`: the half side of the region, `Λ₄` the constant of the routes. -/
theorem linked_of (hD : IsPar K χ D b Λ T) (hR : 1 ≤ R) {A B Λ₄ Λ₁ Λ₂ M δ : ℝ} (hA : 8 * (d + 1) ≤ A) (hΛ₄ : 0 < Λ₄) (hΛ₁ : Λ₄ + A + 1 / 32 + 2 * L0 d ≤ Λ₁) (hΛ₂ : Λ ≤ Λ₂) (hΛ₂0 : 0 ≤ Λ₂) {S : Setup K P} {ω : Ω} {k : ℕ}
    {Eg : ℕ → Set (Zd d)} (hEO : ∀ j, Eg j ⊆ {i | OpenSite S χ D β T R j i ω}) {G : ℕ → Set (Zd d)} (hnear : Near 8 (G k) k)
    (hrt : B4.Routed 8 e1 (fun j => {i | OpenSite S χ D β T R j i ω}) Eg G (B4.reg d B 0 k) (A + 1 / 32) Λ₄ k)
    (hC : ∀ j i z, OpenSite S χ D β T R j i ω → GoodPt S χ D β T R j i ω z → Costs S χ D β T R ω j i z) {E : ℝ → ExtMetric (Space d)} {x : Space d} (hx : ∀ i, |x i| ≤ B) (hx' : ∀ v ∈ G k, dist (B4.pt 8 k v) x ≤ (A + 1 / 32) * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k → v ∈ Eg k)
    (hM : M ≤ S.H 0 k x ω + δ) (hW : WB S D T E (nr Λ₁ k x) M k ω) (hW' : WB S D T E (nr Λ₁ k x) M (k + 1) ω) {c : ℝ → ℝ} (hc : ∀ t ∈ T, 2 ^ Λ₂ * (3 + 3 * Λ₄) * ((k : ℝ) + 1) ^ 4 * (R * Real.exp (t * δ) * uk S χ k t x ω) ≤ c t) :
    Linked E T (reps S χ D β T R G ω) A Λ₁ c k x := by
  have h0 := msh_pos k
  have hK : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hK4 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hL : 0 ≤ L0 d := by unfold L0; positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hV : x ∈ B4.reg d B 0 k := fun i => by simpa using hx i
  have h2 : (1 : ℝ) ≤ 2 ^ Λ₂ := Real.one_le_rpow one_le_two hΛ₂0
  have hj : msh (k + 1) ≤ msh k := by rw [show msh (k + 1) = msh k * 2⁻¹ from pow_succ _ _]; linarith
  have hu : ∀ t ∈ T, Real.exp (t * M) * msh k ^ χ t ≤ Real.exp (t * δ) * uk S χ k t x ω := fun t ht => by
    rw [uk, mul_left_comm, ← Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by rw [← mul_add, add_comm δ]; exact mul_le_mul_of_nonneg_left hM (hD.pos t ht).le)) (Real.rpow_nonneg h0.le _)
  have hu' : ∀ t ∈ T, Real.exp (t * M) * msh (k + 1) ^ χ t ≤ 2 ^ Λ₂ * (Real.exp (t * δ) * uk S χ k t x ω) := fun t ht => by
    refine (mul_le_mul_of_nonneg_left (msh_succ_rpow k ((hD.chi t ht).trans hΛ₂)) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hu t ht) (by linarith)
  have hU : ∀ t, 0 < Real.exp (t * δ) * uk S χ k t x ω := fun t => mul_pos (Real.exp_pos _) (uk_pos _ _ _ _ _ _)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, hi, h⟩ := hnear x
    have h1 : i ∈ Eg k := hx' i hi (h.trans (by
      rw [mul_assoc, mul_assoc (A + 1 / 32)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    obtain ⟨z, hz⟩ := exists_good (hEO k h1)
    refine ⟨z, ⟨i, hi, hEO k h1, hz⟩, ?_⟩
    have h3 : dist z (B4.pt 8 k i) ≤ msh k / 32 := hz.1
    have h4 := dist_triangle z (B4.pt 8 k i) x
    change dist (B4.pt 8 k i) x ≤ d * 8 * ((k : ℝ) + 1) ^ 2 * msh k at h
    change dist z x ≤ A * ((k : ℝ) + 1) ^ 2 * msh k
    have h5 : msh k ≤ ((k : ℝ) + 1) ^ 2 * msh k := le_mul_of_one_le_left h0.le hK
    have h6 := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ ((k : ℝ) + 1) ^ 2 * msh k)
    linarith
  · rintro y hy v ⟨i, hi, -, hv⟩ w ⟨j, hj', -, hw⟩ hvx hwy t ht
    have hxy : dist x y ≤ (A + 1 / 32) * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k := by
      have h3 : dist y x ≤ A * ((k : ℝ) + 1) ^ 2 * msh k := hy
      change _ ≤ (A + 1 / 32) * ((k : ℝ) + 1) ^ 2 * msh k
      rw [dist_comm]; linarith [(by positivity : 0 ≤ ((k : ℝ) + 1) ^ 2 * msh k)]
    obtain ⟨γ, hγ, hl, hb⟩ := hrt.join x hV y hxy i hi j hj' (site_near hv.1 hvx) (site_near hw.1 hwy)
    refine (route_cost (by linarith) (hC k) hW hγ (fun y hy => ball_sub (hb y hy) le_rfl (by linarith)) hv hw ht).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ (hc t ht)))
    have hq := hU t
    calc (γ.length : ℝ) * (Real.exp (t * M) * (msh k ^ χ t * (3 * R))) = γ.length * ((Real.exp (t * M) * msh k ^ χ t) * (3 * R)) := by ring
      _ ≤ (Λ₄ * ((k : ℝ) + 1) ^ 4) * ((Real.exp (t * δ) * uk S χ k t x ω) * (3 * R)) := by have := hu t ht; gcongr
      _ = 1 * (3 * Λ₄) * ((k : ℝ) + 1) ^ 4 * (R * Real.exp (t * δ) * uk S χ k t x ω) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul h2 (by linarith) (by positivity) (by positivity)) (by positivity)) ?_
        rw [mul_assoc]; positivity
  · rintro v ⟨i, hi, -, hv⟩ w ⟨j, hj', -, hw⟩ hvx hwx t ht
    have hix := site_near hv.1 hvx
    have hio : OpenSite S χ D β T R k i ω := hEO k (hx' i hi hix)
    obtain ⟨γ, hγ, hl, hb⟩ := hrt.link x hV i hi j hj' hix (site_near hw.1 hwx)
    have hch : child i ∈ γ := List.mem_of_mem_head? hγ.head
    obtain ⟨z, hz⟩ := exists_good (hγ.mem _ hch)
    obtain ⟨w', hw'⟩ := (hC k i v hio hv).2.2 z (hγ.mem _ hch) hz
    have c1 := tr (hW t ht) (ball_sub (Λ₀ := A + 1 / 32) hix le_rfl (by linarith)) (hw' t ht).1
    have c2 := tr (hW' t ht) (ball_sub (hb _ hch) hj (by linarith)) (hw' t ht).2
    have c3 := route_cost (by linarith) (hC (k + 1)) hW' hγ (fun y hy => ball_sub (hb y hy) hj (by linarith)) hz hw ht
    have p : ∀ j, 0 ≤ Real.exp (t * M) * msh j ^ χ t := fun j => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (msh_pos j).le _)
    refine (Tkt.intDist_triangle v w' w).trans ((add_le_add c1 ((Tkt.intDist_triangle w' z w).trans (add_le_add c2 c3))).trans ?_)
    have hR0 : 0 ≤ R := by linarith
    have q1 : 0 ≤ Real.exp (t * M) * (msh k ^ χ t * R) := by rw [← mul_assoc]; exact mul_nonneg (p k) hR0
    have q2 : 0 ≤ Real.exp (t * M) * (msh (k + 1) ^ χ t * (2 * R)) := by rw [← mul_assoc]; exact mul_nonneg (p _) (by linarith)
    have q3 : 0 ≤ (γ.length : ℝ) * (Real.exp (t * M) * (msh (k + 1) ^ χ t * (3 * R))) := by rw [← mul_assoc (Real.exp _)]; exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (p _) (by linarith))
    rw [← ENNReal.ofReal_add q2 q3, ← ENNReal.ofReal_add q1 (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hc t ht))
    set U := Real.exp (t * δ) * uk S χ k t x ω with hUd
    have hq : 0 < U := hU t
    set V := 2 ^ Λ₂ * U
    have hUV : U ≤ V := le_mul_of_one_le_left hq.le h2
    have hV0 : 0 < V := hq.trans_le hUV
    have r1 : Real.exp (t * M) * (msh k ^ χ t * R) ≤ V * R := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((hu t ht).trans hUV) hR0
    have r2 : Real.exp (t * M) * (msh (k + 1) ^ χ t * (2 * R)) ≤ V * (2 * R) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hu' t ht) (by linarith)
    have r3 : (γ.length : ℝ) * (Real.exp (t * M) * (msh (k + 1) ^ χ t * (3 * R))) ≤ (Λ₄ * ((k : ℝ) + 1) ^ 4) * (V * (3 * R)) := by
      rw [← mul_assoc (Real.exp _)]
      exact mul_le_mul hl (mul_le_mul_of_nonneg_right (hu' t ht) (by linarith)) (mul_nonneg (p _) (by linarith)) (by positivity)
    calc _ ≤ V * R + (V * (2 * R) + (Λ₄ * ((k : ℝ) + 1) ^ 4) * (V * (3 * R))) := add_le_add r1 (add_le_add r2 r3)
      _ = 3 * (V * R) * 1 + 3 * Λ₄ * ((k : ℝ) + 1) ^ 4 * (V * R) := by ring
      _ ≤ 3 * (V * R) * ((k : ℝ) + 1) ^ 4 + 3 * Λ₄ * ((k : ℝ) + 1) ^ 4 * (V * R) := by gcongr
      _ = _ := by rw [mul_assoc R]; ring

end ChargeContinuity.B5
