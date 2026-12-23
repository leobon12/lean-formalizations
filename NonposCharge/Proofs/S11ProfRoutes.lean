import NonposCharge.Defs.S05
import PositiveQMetric.S03.NiceGeometry
import PositiveQMetric.S03.RoutingBounds

/-!
# Lemma 5.3 (`lem:routes`): routes of good vertices

Deterministic. `route_of_near` is the routing theorem of the library at one level; `child_infCluster` transports the infinite nice component of level `k` into the
infinite good component of level `k+1`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt latPt_apply)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc
open HigherDimLFPP (e₁)

namespace NonposCharge.Proofs

variable {d : ℕ}

namespace Routes

/-- The mesh `L 2^{-k}`. -/
def mesh (d k : ℕ) : ℝ := meshL d * (2 : ℝ) ^ (-(k : ℝ))

theorem one_le_meshL (hd : 3 ≤ d) : 1 ≤ meshL d := by
  have : (3 : ℝ) ≤ d := by exact_mod_cast hd
  unfold meshL ellZero; linarith

theorem mesh_pos (hd : 3 ≤ d) (k : ℕ) : 0 < mesh d k := mul_pos (by linarith [one_le_meshL hd]) (Real.rpow_pos_of_pos two_pos _)

theorem mesh_succ (d k : ℕ) : mesh d k = 2 * mesh d (k + 1) := by
  have : (2 : ℝ) ^ (-(k : ℝ)) = 2 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
    push_cast
    rw [neg_add, Real.rpow_add two_pos, Real.rpow_neg_one]; ring
  unfold mesh; rw [this]; ring

theorem vtx_apply (k : ℕ) (n : Zd d) (i : Fin d) : vtx k n i = mesh d k * n i := rfl

theorem good_compl_finite (hd : 3 ≤ d) (L : LabelData d) (hb : Bornology.IsBounded L.dom) (k : ℕ) : (L.good k)ᶜ.Finite := by
  obtain ⟨r, hr⟩ := hb.subset_closedBall (0 : Space d)
  have hs := mesh_pos hd k
  refine finite_of_forall_withinInf (R' := ⌈r / mesh d k⌉) fun n hn i => ?_
  have hdom : vtx k n ∈ L.dom := by
    by_contra h
    exact hn fun h' => absurd h' h
  have h1 : ‖vtx k n‖ ≤ r := mem_closedBall_zero_iff.1 (hr hdom)
  have h2 := (PiLp.norm_apply_le (vtx k n) i).trans h1
  rw [vtx_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hs] at h2
  have h3 : |(n i : ℝ)| ≤ r / mesh d k := by rw [le_div_iff₀ hs]; linarith
  have h4 := h3.trans (Int.le_ceil _)
  rw [Pi.zero_apply, sub_zero]
  exact_mod_cast h4

/-- The condition on level `k+1` in the definition of nice, in lattice units. -/
theorem near_child_iff (hd : 3 ≤ d) (k : ℕ) (n n' : Zd d) :
    (∀ i, |vtx (k + 1) n' i - vtx (k + 1) (child n) i| ≤ meshL d * (2 : ℝ) ^ (-(k : ℝ))) ↔ WithinInf 2 n' (child n) := by
  have hs := mesh_pos hd (k + 1)
  refine forall_congr' fun i => ?_
  rw [show meshL d * (2 : ℝ) ^ (-(k : ℝ)) = mesh d k from rfl, mesh_succ, vtx_apply, vtx_apply, ← mul_sub, abs_mul, abs_of_pos hs,
    mul_comm 2, mul_le_mul_iff_right₀ hs]
  rw [← Int.cast_sub, ← Int.cast_abs]
  exact_mod_cast Iff.rfl

theorem nice_compl_finite (hd : 3 ≤ d) (L : LabelData d) (hb : Bornology.IsBounded L.dom) (k : ℕ) : (L.nice k)ᶜ.Finite := by
  obtain ⟨r, hr⟩ := hb.subset_closedBall (0 : Space d)
  have hdfin : {n : Zd d | vtx k n ∈ L.dom}.Finite := by
    have := good_compl_finite hd ⟨L.dom, 0, fun _ _ _ => 1, fun _ _ => 0, fun _ => 0⟩ hb k
    refine this.subset fun n hn h => ?_
    have h' := h hn (n + Pi.single ⟨0, by omega⟩ 1) (lAdj_add_single _ _)
    exact absurd h' (by simp)
  obtain ⟨T, hT⟩ := exists_forall_withinInf_of_finite (good_compl_finite hd L hb (k + 1))
  have h3 : {n : Zd d | ∃ n', WithinInf 2 n' (child n) ∧ n' ∉ L.good (k + 1)}.Finite := by
    refine finite_of_forall_withinInf (R' := T + 3) fun n ⟨n', hn, hn'⟩ i => ?_
    have h1 := hT n' hn' i
    have h2 := hn i
    simp only [child, Pi.zero_apply, sub_zero] at h1 h2 ⊢
    rw [abs_le] at h1 h2 ⊢
    split_ifs at h2 <;> omega
  refine ((good_compl_finite hd L hb k).union (hdfin.union h3)).subset fun n hn => ?_
  by_contra hcon
  simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_not, not_exists, not_and] at hcon
  exact hn ⟨hcon.1, fun _ => ⟨fun h => absurd h hcon.2.1, fun n' hn' => hcon.2.2 n' ((near_child_iff hd k n n').1 hn')⟩⟩

theorem smallClusters {O : Set (Zd d)} (hf : Oᶜ.Finite) {k : ℕ}
    (h : ∀ C, IsClosedCluster O C → ∀ x ∈ C, ∀ y ∈ C, WithinInf (((k : ℤ) + 1) ^ 2) x y) : SmallClusters O ((k + 1) ^ 2) := by
  obtain ⟨R, hR⟩ := exists_forall_withinInf_of_finite hf
  refine fun C hC => ⟨⟨R, fun x hx => hR x (hC.2.1 hx)⟩, fun x hx y hy => ?_⟩
  have := h C hC x hx y hy
  push_cast
  exact this

/-- The infinite nice component of level `k` is mapped into the infinite good component of level `k+1`. -/
theorem child_infCluster (hd : 3 ≤ d) (L : LabelData d) {k : ℕ} (hk : k < L.top) {w : Zd d} (hw : w ∈ infCluster (L.nice k)) :
    child w ∈ infCluster (L.good (k + 1)) := by
  let e : Zd d := fun i => if (i : ℕ) = 0 then 1 else 0
  have he : ∀ n : Zd d, child n = 2 • n + e := fun n => by ext i; simp [child, e]
  have hstep : ∀ n ∈ L.nice k, ∀ n', WithinInf 2 n' (child n) → n' ∈ L.good (k + 1) := fun n hn n' hn' =>
    (hn.2 hk).2 n' ((near_child_iff hd k n n').2 hn')
  let F : Set (Zd d) := {n | n + e ∈ L.good (k + 1)}
  have h1 : ∀ n ∈ L.nice k, 2 • n ∈ F := fun n hn => by
    change 2 • n + e ∈ L.good (k + 1)
    rw [← he]; exact hstep n hn _ (withinInf_refl (by norm_num) _)
  have hpath : ∀ {n}, Relation.ReflTransGen (StepIn (L.nice k) LAdj) w n →
      Relation.ReflTransGen (StepIn (L.good (k + 1)) LAdj) (child w) (child n) := fun {n} h => by
    have := reflTransGen_two_smul (T := F) (fun n hn => h1 n hn) (fun a b ha _ hab => ?_) h
    · rw [he, he]
      refine this.lift (fun n => n + e) fun a b hab => ⟨hab.1, hab.2.1, ?_⟩
      have := hab.2.2
      simpa only [LAdj, Pi.add_apply, add_sub_add_right_eq_sub] using this
    · change a + b + e ∈ L.good (k + 1)
      refine hstep a ha _ fun i => ?_
      have hh := hab.withinInf i
      rw [he]
      simp only [Pi.add_apply, two_smul_apply]
      rw [abs_le] at hh ⊢
      omega
  refine ⟨by rw [he]; exact h1 w hw.1, fun R => ?_⟩
  obtain ⟨n, hn, hwn⟩ := hw.2 (max R 1)
  refine ⟨child n, fun hbd => hn fun i => ?_, hpath hwn⟩
  have hh := hbd i
  simp only [child, Pi.zero_apply, sub_zero] at hh ⊢
  rw [abs_le] at hh ⊢
  split_ifs at hh <;> omega

/-- The routing theorem of the library at level `k`: two vertices of the infinite good component within `a` meshes of `x`. -/
theorem route_of_near (hd : 3 ≤ d) (L : LabelData d) (hb : Bornology.IsBounded L.dom) {k : ℕ} (hR : L.eventR k) {u v : Zd d}
    (hu : u ∈ infCluster (L.good k)) (hv : v ∈ infCluster (L.good k)) {x : Space d} {a : ℕ}
    (hux : ∀ i, |vtx k u i - x i| ≤ a * mesh d k) (hvx : ∀ i, |vtx k v i - x i| ≤ a * mesh d k) {N r : ℝ}
    (hN : (2 * (2 * a + ((k : ℝ) + 1) ^ 2 + 1) + 1) ^ d ≤ N) (hr : (a + ((k : ℝ) + 1) ^ 2 + 1) * meshL d + rOne d ≤ r) :
    ∃ γ, L.IsRoute k N (cbox x (r * (2 : ℝ) ^ (-(k : ℝ)))) u v γ := by
  have hs := mesh_pos hd k
  have hf := good_compl_finite hd L hb k
  have huv : WithinInf ((2 * a : ℕ) : ℤ) u v := fun i => by
    have h1 := abs_le.1 (hux i); have h2 := abs_le.1 (hvx i)
    rw [vtx_apply] at h1 h2
    have h3 : |(u i : ℝ) - v i| ≤ 2 * a := by
      rw [abs_le]
      constructor
      · by_contra! h; nlinarith [mul_lt_mul_of_pos_left h hs]
      · by_contra! h; nlinarith [mul_lt_mul_of_pos_left h hs]
    exact_mod_cast h3
  obtain ⟨γ, -, h1, h2, h3, h4, h5⟩ := good_route_box hd hf (smallClusters hf hR.1) hs hu hv huv (w := x) (B := a * mesh d k) hux hvx
  refine ⟨γ, h1, h2, h3, le_trans (by exact_mod_cast h4) hN, fun z hz => ⟨(h5 z hz).1, fun y hy i => ?_⟩⟩
  have e1 := (h5 z hz).2.1 i
  have e2 := hy i
  have h2k : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have e3 := mul_le_mul_of_nonneg_right hr h2k.le
  have e4 := abs_sub_le (y i) (vtx k z i) (x i)
  change |vtx k z i - x i| ≤ _ at e1
  push_cast at e1
  unfold mesh at e1
  nlinarith

/-! ### The polynomial -/

/-- Nonnegative coefficients. -/
def Nn (p : Polynomial ℝ) : Prop := ∀ i, 0 ≤ p.coeff i

theorem Nn.add {p q : Polynomial ℝ} (hp : Nn p) (hq : Nn q) : Nn (p + q) := fun i => by
  rw [Polynomial.coeff_add]; exact add_nonneg (hp i) (hq i)

theorem Nn.mul {p q : Polynomial ℝ} (hp : Nn p) (hq : Nn q) : Nn (p * q) := fun i => by
  rw [Polynomial.coeff_mul]; exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

theorem nn_C {a : ℝ} (ha : 0 ≤ a) : Nn (Polynomial.C a) := fun i => by
  rw [Polynomial.coeff_C]; split_ifs <;> simp [ha]

theorem nn_X : Nn Polynomial.X := fun i => by
  rw [Polynomial.coeff_X]; split_ifs <;> simp

theorem Nn.pow {p : Polynomial ℝ} (hp : Nn p) (n : ℕ) : Nn (p ^ n) := by
  induction n with
  | zero => simpa using nn_C zero_le_one
  | succ n ih => rw [pow_succ]; exact ih.mul hp

/-- `(X+1)²`. -/
def quad : Polynomial ℝ := (Polynomial.X + Polynomial.C 1) ^ 2

theorem nn_quad : Nn quad := (nn_X.add (nn_C zero_le_one)).pow 2

/-- `P₀ = X³ + (10 (X+1)² + 27)^d + 3L ((X+1)² + 3) + 2R₁ + 2⁷`. -/
def routePoly (d : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ 3 + ((Polynomial.C 10 * quad + Polynomial.C 27) ^ d + (Polynomial.C (3 * meshL d) * (quad + Polynomial.C 3) +
    Polynomial.C (2 * rOne d + 2 ^ 7)))

theorem eval_routePoly (d : ℕ) (x : ℝ) : (routePoly d).eval x =
    x ^ 3 + ((10 * (x + 1) ^ 2 + 27) ^ d + (3 * meshL d * ((x + 1) ^ 2 + 3) + (2 * rOne d + 2 ^ 7))) := by
  simp only [routePoly, quad, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]

theorem rOne_pos (d : ℕ) : 0 < rOne d := by unfold rOne rZero; positivity

end Routes

open Routes

/-- **Lemma 5.3** (`lem:routes`). -/
theorem good_routes (hd : 3 ≤ d) : ∃ P₀ : Polynomial ℝ, IsRoutePoly d P₀ := by
  have hL := one_le_meshL hd
  have hR1 := rOne_pos d
  have hrest : Nn ((Polynomial.C 10 * quad + Polynomial.C 27) ^ d + (Polynomial.C (3 * meshL d) * (quad + Polynomial.C 3) +
      Polynomial.C (2 * rOne d + 2 ^ 7))) :=
    (((nn_C (by norm_num)).mul nn_quad).add (nn_C (by norm_num))).pow d |>.add
      (((nn_C (by positivity)).mul (nn_quad.add (nn_C (by norm_num)))).add (nn_C (by positivity)))
  -- the two bounds which routes need, at level `k` and for vertices within `2(k+1)² + 5` or `(k+1)² + 6` meshes
  have hlen : ∀ (k a : ℕ), a ≤ 2 * (k + 1) ^ 2 + 6 → (2 * (2 * a + ((k : ℝ) + 1) ^ 2 + 1) + 1) ^ d ≤ (routePoly d).eval (k : ℝ) := fun k a ha => by
    have ha' : (a : ℝ) ≤ 2 * ((k : ℝ) + 1) ^ 2 + 6 := by exact_mod_cast ha
    have h1 : (2 * (2 * (a : ℝ) + ((k : ℝ) + 1) ^ 2 + 1) + 1) ^ d ≤ (10 * ((k : ℝ) + 1) ^ 2 + 27) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d
    rw [eval_routePoly]
    have h2 : 0 ≤ (k : ℝ) ^ 3 := by positivity
    have h3 : 0 ≤ 3 * meshL d * (((k : ℝ) + 1) ^ 2 + 3) := by positivity
    linarith
  have hrad : ∀ (k a : ℕ), a ≤ 2 * (k + 1) ^ 2 + 6 → (a + ((k : ℝ) + 1) ^ 2 + 1) * meshL d + rOne d ≤ (routePoly d).eval (k : ℝ) := fun k a ha => by
    have ha' : (a : ℝ) ≤ 2 * ((k : ℝ) + 1) ^ 2 + 6 := by exact_mod_cast ha
    have h1 : (a + ((k : ℝ) + 1) ^ 2 + 1) * meshL d ≤ (3 * (((k : ℝ) + 1) ^ 2 + 3)) * meshL d :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [eval_routePoly]
    have h2 : 0 ≤ (k : ℝ) ^ 3 := by positivity
    have h3 : 0 ≤ (10 * ((k : ℝ) + 1) ^ 2 + 27) ^ d := by positivity
    linarith
  refine ⟨routePoly d, (nn_X.pow 3).add hrest, ?_, fun x hx => ?_, fun k => ?_, fun L k hb _ hR => ⟨?_, fun x => ?_⟩,
    fun L k hb hk hR hR' x w w' hw hw' => ?_, fun L k hb hk hR x y w w' hxy hw hw' => ?_⟩
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [routePoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_left rfl]
    have := hrest 3
    positivity
  · rw [eval_routePoly]
    have h1 : 0 ≤ x ^ 3 := by positivity
    have h2 : 0 ≤ (10 * (x + 1) ^ 2 + 27) ^ d := by positivity
    have h3 : 0 ≤ 3 * meshL d * ((x + 1) ^ 2 + 3) := by positivity
    linarith
  · rw [eval_routePoly]
    have h1 : 0 ≤ (k : ℝ) ^ 3 := by positivity
    have h2 : 0 ≤ (10 * ((k : ℝ) + 1) ^ 2 + 27) ^ d := by positivity
    have h3 : 0 ≤ meshL d * (((k : ℝ) + 1) ^ 2 + 5) := by positivity
    nlinarith
  · exact unique_infinite_good_component hd (nice_compl_finite hd L hb k)
  · have hf := nice_compl_finite hd L hb k
    obtain ⟨w, hw, hwx⟩ := exists_infCluster_near_point hd hf (smallClusters hf hR.2) (mesh_pos hd k) x
    refine ⟨w, hw, fun i => (hwx i).le.trans (le_of_eq ?_)⟩
    push_cast
    unfold mesh; ring
  · have hs := mesh_pos hd (k + 1)
    have hq := mesh_succ d k
    have key := route_of_near hd L hb hR' (child_infCluster hd L hk hw.1) (infCluster_mono (fun n hn => hn.1) hw'.1) (x := x)
      (a := 2 * (k + 2) ^ 2 + 5) (fun i => ?_) (fun i => ?_) (hlen (k + 1) _ (by ring_nf; omega)) (hrad (k + 1) _ (by ring_nf; omega))
    · have e : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(k : ℝ) - 1) := by push_cast; ring_nf
      rw [e] at key
      push_cast at key
      exact key
    · have h1 := hw.2 i
      have h2 : |vtx (k + 1) (child w) i - vtx k w i| ≤ mesh d (k + 1) := by
        rw [vtx_apply, vtx_apply, hq]
        have : mesh d (k + 1) * (child w i : ℝ) - 2 * mesh d (k + 1) * w i = mesh d (k + 1) * (if (i : ℕ) = 0 then 1 else 0) := by
          simp only [child]; push_cast; ring
        rw [this]
        split_ifs
        · rw [mul_one, abs_of_pos hs]
        · rw [mul_zero, abs_zero]; exact hs.le
      have h3 := abs_sub_le (vtx (k + 1) (child w) i) (vtx k w i) (x i)
      rw [mul_assoc, show meshL d * (2 : ℝ) ^ (-(k : ℝ)) = mesh d k from rfl, hq] at h1
      have h4 : 0 ≤ (k : ℝ) * mesh d (k + 1) := by positivity
      push_cast
      nlinarith
    · have h1 := hw'.2 i
      rw [mul_assoc, show meshL d * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) = mesh d (k + 1) from rfl] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hs.le)
      push_cast
      nlinarith [sq_nonneg ((k : ℝ) + 2)]
  · have hs := mesh_pos hd k
    have h2k : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos two_pos _
    have hsk : (2 : ℝ) ^ (-(k : ℝ)) ≤ mesh d k := by unfold mesh; nlinarith
    have hmono : infCluster (L.nice k) ⊆ infCluster (L.good k) := infCluster_mono fun n hn => hn.1
    refine route_of_near hd L hb hR (hmono hw.1) (hmono hw'.1) (a := (k + 1) ^ 2 + 6) (fun i => ?_) (fun i => ?_)
      (hlen k _ (by nlinarith)) (hrad k _ (by nlinarith))
    · have h1 := hw.2 i
      rw [mul_assoc, show meshL d * (2 : ℝ) ^ (-(k : ℝ)) = mesh d k from rfl] at h1
      push_cast
      nlinarith
    · have h1 := hw'.2 i
      rw [mul_assoc, show meshL d * (2 : ℝ) ^ (-(k : ℝ)) = mesh d k from rfl] at h1
      have h2 := hxy i
      rw [abs_sub_comm] at h2
      have h3 := abs_sub_le (vtx k w' i) (y i) (x i)
      push_cast
      nlinarith

end NonposCharge.Proofs
