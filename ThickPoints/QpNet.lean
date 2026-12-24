import ThickPoints.SkelRT8
import ThickPoints.OnPath
import ThickPoints.NcTools

/-!
# Step M18: from paths to chains in a net, and from chains to annular crossings

* `net M`: the points of `M⁻¹ ℤ^m` in `Q_2`, at most `(4M+1)^m`;
* `IsChain M A`: a chain of points of `A` with steps `≤ 3(m+1)/M` from (nearly) `Q_1` to (nearly) `∂Q_2`;
* `exists_chain`: an annular crossing is followed by a chain of the net at distance `≤ 1/M`;
* `lift`: the image of a chain under a map `X` close to `v ↦ (v,0)` gives a crossing of a small annulus around a point of a finite set.
-/

set_option autoImplicit false
open Set PositiveQMetric
open scoped unitInterval

namespace ThickPoints.Qp
open RT8 (pt incl eT)

variable {m : ℕ}

theorem pt_castSucc (u : Space m) (i : Fin m) : pt u 0 i.castSucc = u i := by simp [pt, incl]
theorem pt_last (u : Space m) : pt u 0 (Fin.last m) = 0 := by simp [pt, incl]
theorem continuous_pt : Continuous fun u : Space m => pt u 0 := by unfold pt; fun_prop

theorem pt_mem_cube {u : Space m} {s : ℝ} (hs : 0 ≤ s) (h : u ∈ cube s) : pt u 0 ∈ cube s := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [pt_last]; simpa using hs
  · rw [pt_castSucc]; exact h j

theorem pt_sub_coord {u v : Space m} {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, |u i - v i| ≤ s) : ∀ i, |pt u 0 i - pt v 0 i| ≤ s := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [pt_last, pt_last]; simpa using hs
  · rw [pt_castSucc, pt_castSucc]; exact h j

/-- The norm on `Q_2`. -/
theorem norm_le_of_mem_cube {u : Space m} (h : u ∈ cube 2) : ‖u‖ ≤ 2 * √m := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖u i‖ ^ 2 ≤ ∑ _i : Fin m, (2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = _ := by simp; ring

/-- The point `j/M`. -/
noncomputable def np (M : ℕ) (j : Fin m → ℤ) : Space m := WithLp.toLp 2 fun i => (j i : ℝ) / M

open Classical in
/-- The net `M⁻¹ ℤ^m ∩ Q_2`. -/
noncomputable def net (m M : ℕ) : Finset (Space m) := (Fintype.piFinset fun _ : Fin m => Finset.Icc (-(2 * M : ℤ)) (2 * M)).image (np M)

theorem card_net (m M : ℕ) : (net m M).card ≤ (4 * M + 1) ^ m := by
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Nat.pow_le_pow_left (by omega) _

theorem net_subset_cube {M : ℕ} (hM : 1 ≤ M) {v : Space m} (hv : v ∈ net m M) : v ∈ cube 2 := by
  classical
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
  intro i
  have h := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hj i)
  have h1 : (-(2 * M) : ℝ) ≤ j i := by exact_mod_cast h.1
  have h2 : (j i : ℝ) ≤ 2 * M := by exact_mod_cast h.2
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  change |(j i : ℝ) / M| ≤ 2
  rw [abs_div, abs_of_pos hM', div_le_iff₀ hM', abs_le]
  constructor <;> linarith

/-- The nearest point of the net. -/
theorem exists_net {M : ℕ} (hM : 1 ≤ M) {x : Space m} (hx : x ∈ cube 2) : ∃ v ∈ net m M, ∀ i, |v i - x i| ≤ 1 / M := by
  classical
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨np M fun i => round (x i * M), Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_), fun i => ?_⟩
  · have h := abs_le.1 (hx i)
    have h3 := abs_le.1 (abs_sub_round (x i * M))
    have h1 : (-(2 * M) : ℝ) - 1 < round (x i * M) := by nlinarith
    have h2 : (round (x i * M) : ℝ) < 2 * M + 1 := by nlinarith
    have h1' : (-(2 * M) : ℤ) - 1 < round (x i * M) := by exact_mod_cast h1
    have h2' : round (x i * M) < (2 * M : ℤ) + 1 := by exact_mod_cast h2
    constructor <;> omega
  · change |(round (x i * M) : ℝ) / M - x i| ≤ _
    rw [show (round (x i * M) : ℝ) / M - x i = (round (x i * M) - x i * M) / M by field_simp, abs_div, abs_of_pos hM']
    gcongr
    rw [abs_sub_comm]; exact (abs_sub_round _).trans (by norm_num)

/-- A chain of points of `A` with small steps from (nearly) `Q_1` to (nearly) `∂Q_2`. -/
def IsChain (M : ℕ) (A : Set (Space m)) : Prop := ∃ (r : ℕ) (γ : ℕ → Space m), (∀ k, |γ 0 k| ≤ 1 + 1 / M) ∧ (∃ k, 2 - 1 / M ≤ |γ r k|) ∧
  (∀ i < r, ‖γ (i + 1) - γ i‖ ≤ (m + 1) * (3 / M)) ∧ ∀ i ≤ r, γ i ∈ A

/-- **From a crossing to a chain** of points of the net at distance `≤ 1/M` from the path. -/
theorem exists_chain {M : ℕ} (hM : 1 ≤ M) {p : Curve m} (hp : p ∈ crossings m) {A : Set (Space m)} (hA : ∀ v ∈ net m M, ∀ t, (∀ i, |v i - p t i| ≤ 1 / M) → v ∈ A) : IsChain M A := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨hp2, hp0, hp1⟩ := hp
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous p.continuous) (1 / M) (by positivity)
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hδ
  choose f hf hf' using fun t => exists_net hM (hp2 t)
  let τ : ℕ → I := fun i => projIcc 0 1 zero_le_one ((i : ℝ) / (r + 1))
  have hr0 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hτ0 : τ 0 = 0 := by simp only [τ, Nat.cast_zero, zero_div]; exact projIcc_left zero_le_one
  have hτ1 : τ (r + 1) = 1 := by simp only [τ, Nat.cast_add, Nat.cast_one, div_self hr0.ne']; exact projIcc_right zero_le_one
  refine ⟨r + 1, fun i => f (τ i), fun k => ?_, ?_, fun i _ => ?_, fun i _ => hA _ (hf _) _ (hf' _)⟩
  · have h1 := hf' (τ 0) k
    have h2 := abs_add_le (f (τ 0) k - p (τ 0) k) (p (τ 0) k)
    have h3 := hp0 k
    rw [sub_add_cancel] at h2
    rw [← hτ0] at h3
    linarith
  · obtain ⟨-, k, hk⟩ := (ST.mem_frontier_cube two_pos).1 hp1
    refine ⟨k, ?_⟩
    have h1 := hf' (τ (r + 1)) k
    have h2 := abs_add_le (p (τ (r + 1)) k - f (τ (r + 1)) k) (f (τ (r + 1)) k)
    rw [sub_add_cancel, abs_sub_comm] at h2
    rw [← hτ1] at hk
    change _ ≤ |f (τ (r + 1)) k|
    linarith
  · refine Nc.norm_le_of_coord (by positivity) fun k => ?_
    have hd : dist (τ (i + 1)) (τ i) < δ := by
      refine lt_of_le_of_lt ?_ hr
      have h1 := (LipschitzWith.projIcc (zero_le_one (α := ℝ))).dist_le_mul (((i + 1 : ℕ) : ℝ) / (r + 1)) ((i : ℝ) / (r + 1))
      refine h1.trans (le_of_eq ?_)
      rw [Real.dist_eq, show ((i + 1 : ℕ) : ℝ) / (r + 1) - (i : ℝ) / (r + 1) = 1 / (r + 1) by push_cast; ring, abs_of_pos (by positivity)]; simp
    have h0 := hu hd
    rw [dist_eq_norm] at h0
    have h1 := (PiLp.norm_apply_le (p (τ (i + 1)) - p (τ i)) k).trans h0.le
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
    have h2 := hf' (τ (i + 1)) k
    have h3 := hf' (τ i) k
    rw [PiLp.sub_apply]
    rw [abs_le] at h1 h2 h3 ⊢
    have h4 : (3 : ℝ) / M = 1 / M + 1 / M + 1 / M := by ring
    rw [h4]
    constructor <;> linarith

/-- The centres: the points of `¼ ℤ^d ∩ Q_2`. -/
noncomputable abbrev centres (d : ℕ) : Finset (Space d) := net d 4

theorem centres_rat {d : ℕ} {z : Space d} (hz : z ∈ centres d) (i : Fin d) : ∃ c : ℚ, z i = c := by
  classical
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
  exact ⟨(j i : ℚ) / 4, by change (j i : ℝ) / ((4 : ℕ) : ℝ) = _; push_cast; ring⟩

/-- Rounding to `¼ ℤ` with error `≤ 1/8`. -/
theorem exists_centre {d : ℕ} {x : Space d} (hx : x ∈ cube 2) : ∃ z ∈ centres d, ∀ i, |x i - z i| ≤ 1 / 8 := by
  classical
  refine ⟨np 4 fun i => round (x i * (4 : ℕ)), Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_), fun i => ?_⟩
  · have h := abs_le.1 (hx i)
    have h3 := abs_le.1 (abs_sub_round (x i * (4 : ℕ)))
    push_cast at h3 ⊢
    have h1 : (-(2 * 4) : ℝ) - 1 < round (x i * 4) := by linarith
    have h2 : (round (x i * 4) : ℝ) < 2 * 4 + 1 := by linarith
    have h1' : (-(2 * 4) : ℤ) - 1 < round (x i * 4) := by exact_mod_cast h1
    have h2' : round (x i * 4) < (2 * 4 : ℤ) + 1 := by exact_mod_cast h2
    constructor <;> omega
  · change |x i - (round (x i * (4 : ℕ)) : ℝ) / (4 : ℕ)| ≤ _
    have h3 := abs_le.1 (abs_sub_round (x i * (4 : ℕ)))
    push_cast at h3 ⊢
    rw [abs_le]; constructor <;> linarith

/-- **From a chain to a crossing.** `X` is close to `v ↦ (v,0)` and `L`-Lipschitz on the net, `f ≥ h` on the image of the chain, and `f` changes by at most `o` at distance `ε`, with `L · 3(m+1)/M ≤ ε`. -/
theorem lift {M : ℕ} (hM : 8 ≤ M) {A : Set (Space m)} (hA : IsChain M A) {X : Space m → Space (m + 1)} {f : Space (m + 1) → ℝ} (hf : Continuous f) {h o ε L : ℝ} (hε : ε ≤ 1 / 8)
    (hX : ∀ v ∈ A, ‖X v - pt v 0‖ ≤ 1 / 10) (hL : ∀ v ∈ A, ∀ v' ∈ A, ‖X v - X v'‖ ≤ L * ‖v - v'‖) (hL0 : 0 ≤ L) (hLM : L * ((m + 1) * (3 / M)) ≤ ε)
    (hh : ∀ v ∈ A, h ≤ f (X v)) (hmod : ∀ x ∈ cube 3, ∀ y ∈ cube 3, ‖y - x‖ ≤ ε → |f y - f x| ≤ o) :
    ∃ z ∈ centres (m + 1), h - o ≤ annularHeight fun x => f (z + (2 : ℝ)⁻¹ ^ 3 • x) := by
  obtain ⟨r, γ, h0, ⟨k, hk⟩, hs, hγ⟩ := hA
  have hM' : (8 : ℝ) ≤ M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) / M ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hM'
  have hcoord : ∀ i ≤ r, ∀ k, |X (γ i) k - pt (γ i) 0 k| ≤ 1 / 10 := fun i hi k => by
    have := (PiLp.norm_apply_le (X (γ i) - pt (γ i) 0) k).trans (hX _ (hγ i hi))
    rwa [PiLp.sub_apply, Real.norm_eq_abs] at this
  have hx0 : ∀ k, |pt (γ 0) 0 k| ≤ 1 + 1 / M := pt_mem_cube (by positivity) h0
  have hx : X (γ 0) ∈ cube 2 := fun k => by
    have h1 := hcoord 0 (Nat.zero_le _) k
    have h2 := abs_add_le (X (γ 0) k - pt (γ 0) 0 k) (pt (γ 0) 0 k)
    rw [sub_add_cancel] at h2
    have := hx0 k; linarith
  obtain ⟨z, hz, hz1⟩ := exists_centre hx
  have hz2 : z ∈ cube 2 := net_subset_cube (by norm_num) hz
  have e8 : ((2 : ℝ)⁻¹ ^ 3) = 1 / 8 := by norm_num
  refine ⟨z, hz, On.le_annularHeight_of_chain (hf.comp (by fun_prop : Continuous fun x : Space (m + 1) => z + (2 : ℝ)⁻¹ ^ 3 • x)) (ρ := 8 * ε) (by linarith) (fun x hx y hy hxy => ?_)
    (r := r) (γ := fun i => (8 : ℝ) • (X (γ i) - z)) ?_ ?_ (fun i hi => ?_) fun i hi => ?_⟩
  · have hin : ∀ x ∈ cube 3, z + (2 : ℝ)⁻¹ ^ 3 • x ∈ (cube 3 : Set (Space (m + 1))) := fun x hx i => by
      have h1 := hz2 i
      have h2 := hx i
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e8]
      rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
    refine hmod _ (hin x hx) _ (hin y hy) ?_
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, e8, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith
  · intro i
    have h1 := hz1 i
    change |8 * (X (γ 0) i - z i)| ≤ 1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  · intro hcon
    have h1 := hcon k.castSucc
    change |8 * (X (γ r) k.castSucc - z k.castSucc)| ≤ 2 at h1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
    have h2 := hcoord r le_rfl k.castSucc
    have h3 := hcoord 0 (Nat.zero_le _) k.castSucc
    have h4 := hz1 k.castSucc
    have h5 := h0 k
    rw [pt_castSucc] at h2 h3
    have h6 : |γ r k| ≤ |γ r k - X (γ r) k.castSucc| + |X (γ r) k.castSucc - z k.castSucc| + |z k.castSucc - X (γ 0) k.castSucc| + |X (γ 0) k.castSucc - γ 0 k| + |γ 0 k| := by
      have e : γ r k = (γ r k - X (γ r) k.castSucc) + (X (γ r) k.castSucc - z k.castSucc) + (z k.castSucc - X (γ 0) k.castSucc) + (X (γ 0) k.castSucc - γ 0 k) + γ 0 k := by ring
      calc |γ r k| = _ := congrArg _ e
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
    rw [abs_sub_comm] at h2 h4
    linarith
  · rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h1 := hL _ (hγ (i + 1) hi) _ (hγ i hi.le)
    have h2 := mul_le_mul_of_nonneg_left (hs i hi) hL0
    linarith
  · have e : z + (2 : ℝ)⁻¹ ^ 3 • ((8 : ℝ) • (X (γ i) - z)) = X (γ i) := by
      rw [smul_smul, show (2 : ℝ)⁻¹ ^ 3 * 8 = 1 by norm_num, one_smul, add_sub_cancel]
    change h ≤ f (z + (2 : ℝ)⁻¹ ^ 3 • ((8 : ℝ) • (X (γ i) - z)))
    rw [e]; exact hh _ (hγ i hi)

end ThickPoints.Qp
