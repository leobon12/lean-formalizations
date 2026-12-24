import StrongConfluence.LatObservation
import PositiveQMetric.Field.WhiteNoise

/-!
# `StB4`, part 1: routes around bad clusters, words and lattice (paper, pages 8, 9)

Sites of level `k` are the points `i ∈ ℤ^d`; the site `i` sits at `pt ℓ k i = ℓ 2^{-k} i` (the paper has `ℓ = 8`). The edge to the next level goes from `i` to `child a i = 2i + a` (the paper has `a = e₁`).

* `mainSites F M`: the sites in the infinite component of `F`, all sites outside the box `{|i|_∞ ≤ M}` declared to be in `F`.
* `Routed`: the conclusion of `StB4` at one level, for one realization. Representatives of `x` are ALL main sites near `x`.
* `child_mem_infComp`: the landing of the interlevel edge is in the exterior open component of the next level.
* `exists_route`: one route, in units of the lattice.
-/

set_option autoImplicit false

open Relation HigherDimLFPP.Perc StrongConfluence
open PositiveQMetric (Space)

namespace ChargeContinuity.B4

variable {d : ℕ}

/-! ### Words -/

/-- the landing `2i + a` of the edge from the site `i` to the next level -/
def child (a z : Zd d) : Zd d := (2 : ℤ) • z + a

/-- the place `ℓ 2^{-k} i` of the site `i` of level `k` -/
noncomputable def pt (ℓ : ℝ) (k : ℕ) (z : Zd d) : Space d := WithLp.toLp 2 fun i => ℓ * 2⁻¹ ^ k * (z i : ℝ)

/-- `F`, all sites outside the box `{|i|_∞ ≤ M}` declared to be in `F` -/
def ext (F : Set (Zd d)) (M : ℕ) : Set (Zd d) := F ∪ (boxF (0 : Zd d) M : Set (Zd d))ᶜ

/-- **the main sites**: the infinite component of `ext F M` -/
def mainSites (F : Set (Zd d)) (M : ℕ) : Set (Zd d) := Lat.infComp (ext F M)

/-- a nearest-neighbour path without repetition from `u` to `w` whose sites are all in `O`; its number of steps is `γ.length - 1` -/
structure OpenPath (O : Set (Zd d)) (u w : Zd d) (γ : List (Zd d)) : Prop where
  chain : γ.IsChain LAdj
  head : γ.head? = some u
  last : γ.getLast? = some w
  nodup : γ.Nodup
  mem : ∀ z ∈ γ, z ∈ O

/-- **The conclusion of `StB4` at the level `k`, for one realization.** `O j`, `E j`: open and eligible sites of level `j`; `G j ⊆ ℤ^d`: the main sites; `V`: the region. "Near `x`" is: within `A (k+1)² 2^{-k}` of `x`. -/
structure Routed (ℓ : ℝ) (a : Zd d) (O E G : ℕ → Set (Zd d)) (V : Set (Space d)) (A Λ : ℝ) (k : ℕ) : Prop where
  /-- every point has a main site near it -/
  rep : ∀ x : Space d, ∃ v ∈ G k, dist (pt ℓ k v) x ≤ A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k
  /-- main sites near the region are really eligible -/
  elig : ∀ x ∈ V, ∀ v ∈ G k, dist (pt ℓ k v) x ≤ A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k → v ∈ E k
  /-- any main sites `v`, `w` of level `k` near two near points `x`, `y` are joined by an open path -/
  join : ∀ x ∈ V, ∀ y, dist x y ≤ A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k → ∀ v ∈ G k, ∀ w ∈ G k, dist (pt ℓ k v) x ≤ A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k → dist (pt ℓ k w) y ≤ A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k →
    ∃ γ, OpenPath (O k) v w γ ∧ (γ.length : ℝ) ≤ Λ * ((k : ℝ) + 1) ^ 4 ∧ ∀ z ∈ γ, dist (pt ℓ k z) x ≤ Λ * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k
  /-- for any main sites `v` of level `k` and `w` of level `k + 1` near `x`, the child of `v` and `w` are joined by an open path of level `k + 1` -/
  link : ∀ x ∈ V, ∀ v ∈ G k, ∀ w ∈ G (k + 1), dist (pt ℓ k v) x ≤ A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k → dist (pt ℓ (k + 1) w) x ≤ A * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 * 2⁻¹ ^ (k + 1) →
    ∃ γ, OpenPath (O (k + 1)) (child a v) w γ ∧ (γ.length : ℝ) ≤ Λ * ((k : ℝ) + 1) ^ 4 ∧ ∀ z ∈ γ, dist (pt ℓ (k + 1) z) x ≤ Λ * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k

/-! ### The lattice -/

theorem ext_fin (F : Set (Zd d)) (M : ℕ) : (ext F M)ᶜ.Finite := by
  rw [ext, Set.compl_union, compl_compl]; exact (Finset.finite_toSet _).subset Set.inter_subset_right

theorem ext_mono {F F' : Set (Zd d)} (h : F ⊆ F') (M : ℕ) : ext F M ⊆ ext F' M := Set.union_subset_union_left _ h

theorem ext_anti (F : Set (Zd d)) {M M' : ℕ} (h : M ≤ M') : ext F M' ⊆ ext F M :=
  Set.union_subset_union_right _ (Set.compl_subset_compl.2 fun z hz => Finset.mem_coe.2 (mem_boxF.2 ((mem_boxF.1 (Finset.mem_coe.1 hz)).mono (by exact_mod_cast h))))

/-- a larger testing box has fewer main sites -/
theorem mainSites_anti (F : Set (Zd d)) {M M' : ℕ} (h : M ≤ M') : mainSites F M' ⊆ mainSites F M := Lat.infComp_mono (ext_anti F h)

/-- inside the box nothing is declared -/
theorem of_inside {F : Set (Zd d)} {M : ℕ} {z : Zd d} (h : z ∈ ext F M) (hz : ∀ i, |z i| ≤ M) : z ∈ F :=
  h.resolve_right fun h' => h' (Finset.mem_coe.2 (mem_boxF.2 fun i => by simpa using hz i))

/-- **An open site with a long open path is a main site for `O`.** -/
theorem mem_mainSites_of_far (hd : 2 ≤ d) {O : Set (Zd d)} {M m : ℕ} (hm : Lat.ClusterBound (ext O M) m) {x y : Zd d} (h : ReflTransGen (StepIn O LAdj) x y) (hy : ¬ WithinInf (m : ℤ) y x) : x ∈ mainSites O M :=
  Lat.mem_infComp_of_far hd (ext_fin O M) hm (reflTransGen_stepIn_mono Set.subset_union_left h) hy

/-- **Children** (the shift `a` is the only change against `Lat.two_smul_mem_infComp`). -/
theorem child_mem_infComp (hd : 2 ≤ d) (a : Zd d) {E O' : Set (Zd d)} {m : ℕ} (hfin : O'ᶜ.Finite) (hm : Lat.ClusterBound O' m) {x : Zd d} (hx : x ∈ Lat.infComp E)
    (hchild : ∀ z ∈ E, WithinInf ((m : ℤ) + 1) z x → child a z ∈ O' ∧ ∀ w, LAdj (child a z) w → w ∈ O') : child a x ∈ Lat.infComp O' := by
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ Lat.goodComp E x, ¬ WithinInf (m : ℤ) y x := by
    by_contra hcon
    push Not at hcon
    exact hx.2 ((boxF x m).finite_toSet.subset fun y hy => Finset.mem_coe.mpr (mem_boxF.mpr (hcon y hy)))
  obtain ⟨z, hz, hpath⟩ := Lat.exists_first_exit (by positivity) hy hyx
  have himg : ReflTransGen (StepIn O' LAdj) (child a x) (child a z) := by
    clear hz
    induction hpath with
    | refl => exact ReflTransGen.refl
    | @tail b e _ hbe ih =>
      obtain ⟨hb, hb'⟩ := hchild b hbe.1.1 hbe.1.2
      obtain ⟨he, -⟩ := hchild e hbe.2.1.1 hbe.2.1.2
      have h1 : LAdj (child a b) (b + e + a) := by
        have := hbe.2.2
        unfold LAdj at this ⊢
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [child, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        congr 1; ring
      have h2 : LAdj (b + e + a) (child a e) := by
        have := hbe.2.2
        unfold LAdj at this ⊢
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [child, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        congr 1; ring
      exact (ih.tail ⟨hb, hb' _ h1, h1⟩).tail ⟨hb' _ h1, he, h2⟩
  refine Lat.mem_infComp_of_far hd hfin hm himg fun h => hz fun i => ?_
  have := h i
  simp only [child, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [abs_le] at this ⊢
  constructor <;> omega

/-! ### Places -/

theorem pt_apply (ℓ : ℝ) (k : ℕ) (z : Zd d) (i : Fin d) : pt ℓ k z i = ℓ * 2⁻¹ ^ k * z i := rfl

theorem coord_le_dist (x y : Space d) (i : Fin d) : |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (x - y) i

theorem dist_le_of_coord {x y : Space d} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ i, |x i - y i| ≤ ρ) : dist x y ≤ d * ρ := by
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin d, ρ ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (by rw [Real.dist_eq]; exact h i) 2
    _ = d * ρ ^ 2 := by simp
    _ ≤ (d * ρ) ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rcases Nat.eq_zero_or_pos d with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ d := by exact_mod_cast h
        nlinarith

/-- **One route**, in units `s` of the lattice. -/
theorem exists_route (hd : 2 ≤ d) {O : Set (Zd d)} {M m n : ℕ} (hm : Lat.ClusterBound (ext O M) m) {u w : Zd d} (hu : u ∈ mainSites O M) (hw : w ∈ mainSites O M) {x : Fin d → ℝ} {s ρ ρ' : ℝ} (hs : 0 < s)
    (hux : ∀ i, |s * u i - x i| ≤ ρ) (huw : ∀ i, |(u i : ℝ) - w i| ≤ n) (hρ : ρ + s * (n + m) ≤ ρ') (hM : ∀ i, |x i| + ρ' ≤ s * M) :
    ∃ γ, OpenPath O u w γ ∧ γ.length ≤ 3 ^ d * (d * n + 1) * (m + 1) ∧ ∀ z ∈ γ, ∀ i, |s * z i - x i| ≤ ρ' := by
  obtain ⟨γ, h1, h2, h3, h4, h5, h6⟩ := Lat.exists_good_route_of_near hd (ext_fin O M) hm hu hw (n := n) fun i => by exact_mod_cast huw i
  have key : ∀ z ∈ γ, ∀ i, |s * z i - x i| ≤ ρ' := fun z hz i => by
    have h7 : |(z i : ℝ) - u i| ≤ n + m := by exact_mod_cast (h6 z hz).2 i
    have h8 : |s * z i - s * u i| ≤ s * (n + m) := by rw [← mul_sub, abs_mul, abs_of_pos hs]; exact mul_le_mul_of_nonneg_left h7 hs.le
    linarith [abs_sub_le (s * z i) (s * u i) (x i), hux i]
  refine ⟨γ, ⟨h1, h2, h3, h4, fun z hz => of_inside (h6 z hz).1.1 fun i => ?_⟩, h5, key⟩
  have h7 : |s * z i| ≤ s * M := by linarith [hM i, key z hz i, abs_sub_abs_le_abs_sub (s * z i) (x i)]
  rw [abs_mul, abs_of_pos hs] at h7
  exact_mod_cast le_of_mul_le_mul_left h7 hs

/-! ### One realization -/

/-- the radius of the routes in units of `(k+1)² 2^{-k}`, one coordinate -/
def Rad (ℓ α A : ℝ) : ℝ := 4 * A + (α + 2) * ℓ

/-- the constant `C` of `StB4` -/
noncomputable def Lam (d : ℕ) (ℓ α A : ℝ) : ℝ := d * Rad ℓ α A + 2 * 3 ^ d * (d * (6 * A / ℓ + α + 1) + 1)

theorem length_le {k n m l : ℕ} {ℓ α A : ℝ} (hℓ : 0 < ℓ) (hα : 0 ≤ α) (hA : 0 ≤ A) (hl : l ≤ 3 ^ d * (d * n + 1) * (m + 1)) (hn : (n : ℝ) ≤ (6 * A / ℓ + α + 1) * ((k : ℝ) + 1) ^ 2) (hm : (m : ℝ) ≤ ((k : ℝ) + 1) ^ 2) : (l : ℝ) ≤ Lam d ℓ α A * ((k : ℝ) + 1) ^ 4 := by
  have hk : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h1 : (l : ℝ) ≤ 3 ^ d * (d * n + 1) * (m + 1) := by exact_mod_cast hl
  set B := 6 * A / ℓ + α + 1 with hB
  have hB0 : 0 ≤ B := by positivity
  have h2 : (d : ℝ) * n + 1 ≤ (d * B + 1) * ((k : ℝ) + 1) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) d)]
  have h3 : (m : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) ^ 2 := by linarith
  have h4 : 0 ≤ d * Rad ℓ α A * ((k : ℝ) + 1) ^ 4 := by unfold Rad; positivity
  calc (l : ℝ) ≤ 3 ^ d * (d * n + 1) * (m + 1) := h1
    _ ≤ 3 ^ d * ((d * B + 1) * ((k : ℝ) + 1) ^ 2) * (2 * ((k : ℝ) + 1) ^ 2) := by gcongr
    _ = 2 * 3 ^ d * (d * B + 1) * ((k : ℝ) + 1) ^ 4 := by ring
    _ ≤ Lam d ℓ α A * ((k : ℝ) + 1) ^ 4 := by unfold Lam; linarith

theorem dist_pt_le {ℓ α A : ℝ} (hℓ : 0 < ℓ) (hα : 0 ≤ α) (hA : 0 ≤ A) {j k : ℕ} {z : Zd d} {x : Space d} (h : ∀ i, |ℓ * 2⁻¹ ^ j * z i - x i| ≤ Rad ℓ α A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k) : dist (pt ℓ j z) x ≤ Lam d ℓ α A * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k := by
  have h0 : 0 ≤ Rad ℓ α A := by unfold Rad; positivity
  refine (dist_le_of_coord (by positivity) h).trans ?_
  have h1 : (0 : ℝ) ≤ 2 * 3 ^ d * (d * (6 * A / ℓ + α + 1) + 1) * (((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k) := by positivity
  unfold Lam; linarith

end ChargeContinuity.B4
