import StrongConfluence.ChnRoute

/-!
# The chaining, part 2: one realization

`goodX`, `eligX`: the two labelings of the level `k`, all sites outside the testing cube `cbox 0 L'` declared good (eligible).
`IsRep … k ω x z`: the site `z` is a representative of `x` at the level `k`: in the infinite component of `eligX`, at distance `≤ (k²+1) 2^{-k}`.

* `exists_rep`: representatives exist (`Lat.exists_ray_infComp`); `rep_eligible`: they are really eligible.
* `child_mem`: the child is in the infinite good component of the next level (`Lat.two_smul_mem_infComp`).
* **`link_det`**, **`join_det`**: the distances in (c) and (d) of the chaining, before the choice of the large level. `Pol R k = 5(k+1)² + 5 + R` is the polynomial `Π`, it does not depend on `σ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric StrongConfluence.Noi StrongConfluence.Nrm StrongConfluence.Lem StrongConfluence.Msh StrongConfluence.Usa
open NonposCharge hiding cbox_mono isCompact_cbox
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc
open AllChargeCovariance hiding intDist
open scoped ENNReal

namespace StrongConfluence.Chn

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-- the good sites of level `k`, the exterior of the testing cube declared good -/
def goodX (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (R M L' : ℝ) (k : ℕ) (ω : Ω) : Set (Zd d) := good ξ q ρ D S R M k ω ∪ (boxSites k (0 : Space d) L' : Set (Zd d))ᶜ

/-- the eligible sites of level `k`, the exterior of the testing cube declared eligible -/
def eligX (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (R M L' : ℝ) (k : ℕ) (ω : Ω) : Set (Zd d) := eligible ξ q ρ D S R M k ω ∪ (boxSites k (0 : Space d) L' : Set (Zd d))ᶜ

/-- **`z` is a representative of `x` at the level `k`** -/
def IsRep (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (R M L' : ℝ) (k : ℕ) (ω : Ω) (x : Space d) (z : Zd d) : Prop :=
  z ∈ Lat.infComp (eligX ξ q ρ D S R M L' k ω) ∧ site k z ∈ cbox x (((k : ℝ) ^ 2 + 1) * 2⁻¹ ^ k)

/-- the polynomial `Π` -/
def Pol (R : ℝ) (k : ℕ) : ℝ := 5 * ((k : ℝ) + 1) ^ 2 + 5 + R

variable {S : Setup K P} {R M L L' : ℝ} {k : ℕ} {ω : Ω}

theorem goodX_fin : (goodX ξ q ρ D S R M L' k ω)ᶜ.Finite := finite_compl_union _ _
theorem eligX_fin : (eligX ξ q ρ D S R M L' k ω)ᶜ.Finite := finite_compl_union _ _

theorem eligX_subset : eligX ξ q ρ D S R M L' k ω ⊆ goodX ξ q ρ D S R M L' k ω := union_subset_union_left _ (eligible_subset S R M k ω)

omit [NeZero d] in
/-- inside the testing cube nothing is declared -/
theorem of_inside {O : Set (Zd d)} {z : Zd d} (h : z ∈ O ∪ (boxSites k (0 : Space d) L' : Set (Zd d))ᶜ) (hz : site k z ∈ cbox (0 : Space d) L') : z ∈ O :=
  h.resolve_right fun h' => h' (Finset.mem_coe.2 (mem_boxSites.2 hz))

/-- (b), existence -/
theorem exists_rep (hd : 2 ≤ d) (hE : Lat.ClusterBound (eligX ξ q ρ D S R M L' k ω) (k ^ 2)) (x : Space d) : ∃ z, IsRep ξ q ρ D S R M L' k ω x z := by
  obtain ⟨z₀, h0⟩ := exists_near_site k x
  obtain ⟨t, ht, h⟩ := Lat.exists_ray_infComp hd eligX_fin hE z₀ ⟨0, by omega⟩
  refine ⟨_, h, ?_⟩
  have h1 : WithinInf ((k ^ 2 : ℕ) : ℤ) (z₀ + Pi.single ⟨0, by omega⟩ (t : ℤ)) z₀ := fun i => by
    rw [Pi.add_apply, add_sub_cancel_left]
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; rw [Pi.single_eq_same, Nat.abs_cast]; exact_mod_cast ht
    · rw [Pi.single_eq_of_ne hi, abs_zero]; positivity
  have h2 := site_mem h1 (x := x) (a := 1) (by rwa [one_mul])
  push_cast at h2
  rwa [add_comm (1 : ℝ)] at h2

/-- the cube of the polynomial radius around a point of the working cube is in the testing cube -/
def Inside (R L L' : ℝ) (k : ℕ) : Prop := L + Pol R k * 2⁻¹ ^ k ≤ L'

omit [NeZero d] in
theorem inside_sub (hI : Inside R L L' k) {x : Space d} (hx : x ∈ cbox (0 : Space d) L) : cbox x (Pol R k * 2⁻¹ ^ k) ⊆ cbox (0 : Space d) L' := cbox_sub hx hI

omit [NeZero d] in
theorem rad_mono (x : Space d) {a b : ℝ} (h : a ≤ b) : cbox x (a * 2⁻¹ ^ k) ⊆ cbox x (b * 2⁻¹ ^ k) := cbox_mono x (mul_le_mul_of_nonneg_right h (by positivity))

/-- (b), representatives are eligible -/
theorem rep_eligible (hR : 0 ≤ R) (hI : Inside R L L' k) {x : Space d} (hx : x ∈ cbox (0 : Space d) L) {z : Zd d} (hz : IsRep ξ q ρ D S R M L' k ω x z) : z ∈ eligible ξ q ρ D S R M k ω :=
  of_inside hz.1.1 (inside_sub hI hx (rad_mono x (by unfold Pol; nlinarith [Nat.cast_nonneg (α := ℝ) k]) hz.2))

/-- the child of a representative is in the infinite good component of the next level -/
theorem child_mem (hd : 2 ≤ d) (hR : 0 ≤ R) (hI : Inside R L L' k) (hG : Lat.ClusterBound (goodX ξ q ρ D S R M L' (k + 1) ω) ((k + 1) ^ 2)) {x : Space d} (hx : x ∈ cbox (0 : Space d) L) {z : Zd d} (hz : IsRep ξ q ρ D S R M L' k ω x z) :
    (2 : ℤ) • z ∈ Lat.infComp (goodX ξ q ρ D S R M L' (k + 1) ω) := by
  refine Lat.two_smul_mem_infComp hd goodX_fin hG hz.1 fun z' hz' hzz' => ?_
  have h1 := site_mem hzz' hz.2
  push_cast at h1
  have h2 : z' ∈ eligible ξ q ρ D S R M k ω := of_inside hz' (inside_sub hI hx (rad_mono x (by unfold Pol; nlinarith [Nat.cast_nonneg (α := ℝ) k]) h1))
  exact ⟨Or.inl (eligible_child S h2).1, fun w hw => Or.inl ((eligible_child S h2).2 w hw)⟩

/-- the constant in the number of steps of a route -/
def Lam (d : ℕ) : ℝ := 2 * 3 ^ d * (5 * d + 1)

omit [NeZero d] in
theorem route_length {n m l : ℕ} (hl : l ≤ 3 ^ d * (d * n + 1) * (m + 1)) (hn : (n : ℝ) ≤ 5 * ((k : ℝ) + 1) ^ 2) (hm : (m : ℝ) ≤ ((k : ℝ) + 1) ^ 2) : (l : ℝ) ≤ Lam d * ((k : ℝ) + 1) ^ 4 := by
  have hk : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h1 : (l : ℝ) ≤ 3 ^ d * (d * n + 1) * (m + 1) := by exact_mod_cast hl
  have h2 : (d : ℝ) * n + 1 ≤ (5 * d + 1) * ((k : ℝ) + 1) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) d)]
  have h3 : (m : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) ^ 2 := by linarith
  calc (l : ℝ) ≤ 3 ^ d * (d * n + 1) * (m + 1) := h1
    _ ≤ 3 ^ d * ((5 * d + 1) * ((k : ℝ) + 1) ^ 2) * (2 * ((k : ℝ) + 1) ^ 2) := by gcongr
    _ = Lam d * ((k : ℝ) + 1) ^ 4 := by unfold Lam; ring

omit [NeZero d] in
theorem Lam_pos : 0 < Lam d := by unfold Lam; positivity

/-- **(d), one realization**: representatives at one level of two points at distance `≤ k² 2^{-k}` -/
theorem join_det (hd : 2 ≤ d) (hR : 1 / 10 ≤ R) (hM : 0 ≤ M) (hI : Inside R L L' k) (hG : Lat.ClusterBound (goodX ξ q ρ D S R M L' k ω) (k ^ 2)) (hc : CostAt ξ q ρ D S k ω) {x y : Space d} (hx : x ∈ cbox (0 : Space d) L)
    (hxy : y ∈ cbox x ((k : ℝ) ^ 2 * 2⁻¹ ^ k)) {z w : Zd d} (hz : IsRep ξ q ρ D S R M L' k ω x z) (hw : IsRep ξ q ρ D S R M L' k ω y w) {u : ℝ} (hH : ∀ p ∈ cbox x (Pol R k * 2⁻¹ ^ k), H S (2⁻¹ ^ k) ω p ≤ u) :
    intDist (nrm ξ ρ D (field S ω)).toExtMetric (cbox x (Pol R k * 2⁻¹ ^ k)) (mpt ξ q ρ D S k z ω) (mpt ξ q ρ D S k w ω) ≤ ENNReal.ofReal (Lam d * ((k : ℝ) + 1) ^ 4 * ((2⁻¹ ^ k) ^ (ξ * q) * Real.exp (ξ * u) * M)) := by
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hr : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  have hzw : WithinInf ((3 * k ^ 2 + 2 : ℕ) : ℤ) z w := withinInf_of_site (k := k) fun i => by
    have h1 := hz.2 i; have h2 := hw.2 i; have h3 := hxy i
    have h4 := abs_sub_le (site k z i) (x i) (site k w i)
    have h5 := abs_sub_le (x i) (y i) (site k w i)
    rw [abs_sub_comm (x i) (y i), abs_sub_comm (y i) (site k w i)] at h5
    push_cast; linarith
  obtain ⟨γ, g1, g2, g3, -, g5, g6⟩ := Lat.exists_good_route_of_near hd goodX_fin hG (Lat.infComp_mono eligX_subset hz.1) (Lat.infComp_mono eligX_subset hw.1) hzw
  have hy : ∀ p ∈ γ, site k p ∈ cbox x ((5 * (k : ℝ) ^ 2 + 3) * 2⁻¹ ^ k) := fun p hp => by
    have h1 := site_mem (g6 p hp).2 hz.2
    push_cast at h1
    exact rad_mono x (by linarith) h1
  have h1 := route_cost (V := cbox x (Pol R k * 2⁻¹ ^ k)) hc hR g1 g2 g3 (fun p hp => of_inside (g6 p hp).1.1 (inside_sub hI hx (rad_mono x (by unfold Pol; nlinarith) (hy p hp))))
    (fun p hp => cbox_sub (hy p hp) (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by unfold Pol; nlinarith) hr.le)) hH
  refine h1.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (route_length g5 (by push_cast; nlinarith) (by push_cast; nlinarith)) (by positivity))

/-- **(c), one realization**: representatives of one point at two successive levels -/
theorem link_det (hd : 2 ≤ d) (hR : 1 / 10 ≤ R) (hM : 0 ≤ M) (hI : Inside R L L' k) (hG : Lat.ClusterBound (goodX ξ q ρ D S R M L' (k + 1) ω) ((k + 1) ^ 2)) (hc : CostAt ξ q ρ D S k ω) (hc' : CostAt ξ q ρ D S (k + 1) ω)
    {x : Space d} (hx : x ∈ cbox (0 : Space d) L) {z w : Zd d} (hz : IsRep ξ q ρ D S R M L' k ω x z) (hw : IsRep ξ q ρ D S R M L' (k + 1) ω x w) {u : ℝ}
    (hH : ∀ p ∈ cbox x (Pol R k * 2⁻¹ ^ k), H S (2⁻¹ ^ k) ω p ≤ u ∧ H S (2⁻¹ ^ (k + 1)) ω p ≤ u) :
    intDist (nrm ξ ρ D (field S ω)).toExtMetric (cbox x (Pol R k * 2⁻¹ ^ k)) (mpt ξ q ρ D S k z ω) (mpt ξ q ρ D S (k + 1) w ω) ≤
      ENNReal.ofReal ((2⁻¹ ^ k) ^ (ξ * q) * Real.exp (ξ * u) * M + Lam d * ((k : ℝ) + 1) ^ 4 * ((2⁻¹ ^ (k + 1)) ^ (ξ * q) * Real.exp (ξ * u) * M)) := by
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hr : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  have hr' : (2⁻¹ : ℝ) ^ (k + 1) = 2⁻¹ ^ k / 2 := by rw [pow_succ]; ring
  have hz2 : site (k + 1) ((2 : ℤ) • z) ∈ cbox x ((2 * ((k : ℝ) ^ 2 + 1)) * 2⁻¹ ^ (k + 1)) := by
    rw [site_two, hr']; convert hz.2 using 2; ring
  -- the vertical edge
  have h0 : intDist (nrm ξ ρ D (field S ω)).toExtMetric (cbox x (Pol R k * 2⁻¹ ^ k)) (mpt ξ q ρ D S k z ω) (mpt ξ q ρ D S (k + 1) ((2 : ℤ) • z) ω) ≤ ENNReal.ofReal ((2⁻¹ ^ k) ^ (ξ * q) * Real.exp (ξ * u) * M) :=
    edge_to_D (j := 1) hc (rep_eligible (by linarith) hI hx hz).2.1 (cbox_sub hz.2 (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by unfold Pol; nlinarith) hr.le)) fun p hp => (hH p hp).1
  -- the good route at the next level
  have hzw : WithinInf ((2 * (k ^ 2 + 1) + ((k + 1) ^ 2 + 1) : ℕ) : ℤ) ((2 : ℤ) • z) w := withinInf_of_site (k := k + 1) fun i => by
    have h1 := hz2 i; have h2 := hw.2 i
    have h4 := abs_sub_le (site (k + 1) ((2 : ℤ) • z) i) (x i) (site (k + 1) w i)
    rw [abs_sub_comm (x i) (site (k + 1) w i)] at h4
    push_cast at h2 ⊢; linarith
  obtain ⟨γ, g1, g2, g3, -, g5, g6⟩ := Lat.exists_good_route_of_near hd goodX_fin hG (child_mem hd (by linarith) hI hG hx hz) (Lat.infComp_mono eligX_subset hw.1) hzw
  have hy : ∀ p ∈ γ, site (k + 1) p ∈ cbox x ((4 * ((k : ℝ) ^ 2 + 1) + 2 * ((k : ℝ) + 1) ^ 2 + 1) * 2⁻¹ ^ (k + 1)) := fun p hp => by
    have h1 := site_mem (g6 p hp).2 hz2
    push_cast at h1
    exact rad_mono x (by linarith) h1
  have hsub : ∀ a : ℝ, a ≤ 2 * Pol R k → a * 2⁻¹ ^ (k + 1) ≤ Pol R k * 2⁻¹ ^ k := fun a ha => by rw [hr']; nlinarith
  have h1 := route_cost (V := cbox x (Pol R k * 2⁻¹ ^ k)) hc' hR g1 g2 g3 (fun p hp => of_inside (g6 p hp).1.1 (inside_sub hI hx (cbox_mono x (hsub _ (by unfold Pol; nlinarith)) (hy p hp))))
    (fun p hp => cbox_sub (hy p hp) (by rw [← add_mul]; exact hsub _ (by unfold Pol; nlinarith))) fun p hp => (hH p hp).2
  refine (Tkt.intDist_triangle _ (mpt ξ q ρ D S (k + 1) ((2 : ℤ) • z) ω) _).trans ((add_le_add h0 h1).trans ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl (mul_le_mul_of_nonneg_right (route_length g5 (by push_cast; nlinarith) (by push_cast; nlinarith)) (by positivity)))

end StrongConfluence.Chn
