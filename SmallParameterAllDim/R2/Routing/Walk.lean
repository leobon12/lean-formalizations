import SmallParameterAllDim.R2.Routing.Rook
import HigherDimLQGContinuity.Routing.Grid

/-!
# Discretizing planar paths into rook walks; simple chains (packet RB-LEAD2, (DL), (SC))

`planning/reports/RB-LEAD2.md` §2.6.

* `snap η o' z` — the lattice point `o' + η ⌊(z - o')/η⌋` (coordinatewise floor);
* `exists_rook_walk` — **(DL)** a path from `x` to `y` is shadowed by a rook walk on `o' + ηℤ²` from `snap x` to
  `snap y` (consecutive vertices equal or rook-adjacent) all of whose edge points are within `2η` of the path;
* `exists_simple_chain` — **(SC)** a walk with vertices in a finite set contains a chain with distinct vertices and
  fewer steps than the set has elements (a copy of HDLC's `exists_shortChain_lt_card` that also exports
  distinctness);
* `exists_rookPath_of_walk` — together: a rook path with distinct vertices, all of them walk vertices.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Metric
open HigherDimLFPP (Rd)
open HigherDimLQGContinuity.Routing (OnGrid)

namespace SmallParameterAllDim.R2.Routing

/-! ### Snapping -/

/-- The lattice point `o' + η ⌊(z - o')/η⌋` (coordinatewise). -/
def snap (η : ℝ) (o' z : Rd 2) : Rd 2 := WithLp.toLp 2 fun i => o' i + η * ⌊(z i - o' i) / η⌋

lemma snap_apply (η : ℝ) (o' z : Rd 2) (i : Fin 2) : snap η o' z i = o' i + η * ⌊(z i - o' i) / η⌋ :=
  rfl

variable {η : ℝ}

lemma onGrid_snap (η : ℝ) (o' z : Rd 2) : OnGrid η o' (snap η o' z) :=
  ⟨fun i => ⌊(z i - o' i) / η⌋, fun _ => rfl⟩

lemma snap_le (hη : 0 < η) (o' z : Rd 2) (i : Fin 2) : snap η o' z i ≤ z i := by
  rw [snap_apply]
  have h := Int.floor_le ((z i - o' i) / η)
  have := mul_le_mul_of_nonneg_left h hη.le
  rw [mul_div_cancel₀ _ hη.ne'] at this
  linarith

lemma lt_snap_add (hη : 0 < η) (o' z : Rd 2) (i : Fin 2) : z i < snap η o' z i + η := by
  rw [snap_apply]
  have h := Int.lt_floor_add_one ((z i - o' i) / η)
  have := mul_lt_mul_of_pos_left h hη
  rw [mul_div_cancel₀ _ hη.ne', mul_add, mul_one] at this
  linarith

/-- A lattice point snaps to itself. -/
lemma snap_eq_self (hη : 0 < η) {o' z : Rd 2} (hz : OnGrid η o' z) : snap η o' z = z := by
  obtain ⟨k, hk⟩ := hz
  ext i
  rw [snap_apply, hk i]
  have : (o' i + η * k i - o' i) / η = (k i : ℝ) := by field_simp; ring
  rw [this, Int.floor_intCast]

/-- Snaps of points closer than `η` in a coordinate differ by `0` or `±η` there. -/
lemma snap_sub_mem (hη : 0 < η) (o' : Rd 2) {z z' : Rd 2} (i : Fin 2) (h : |z i - z' i| < η) :
    snap η o' z' i = snap η o' z i ∨ snap η o' z' i = snap η o' z i + η ∨
      snap η o' z' i = snap η o' z i - η := by
  rw [snap_apply, snap_apply]
  set a := (z i - o' i) / η
  set a' := (z' i - o' i) / η
  have haa' : |a - a'| < 1 := by
    have e : a - a' = (z i - z' i) / η := by simp only [a, a']; ring
    rw [e, abs_div, abs_of_pos hη, div_lt_one hη]
    exact h
  have h1 := Int.floor_le a
  have h2 := Int.lt_floor_add_one a
  have h3 := Int.floor_le a'
  have h4 := Int.lt_floor_add_one a'
  rw [abs_lt] at haa'
  have hlo : ⌊a⌋ - 1 ≤ ⌊a'⌋ := by
    have : ((⌊a⌋ : ℤ) : ℝ) - 1 < (⌊a'⌋ : ℝ) + 1 := by linarith
    have : ⌊a⌋ - 1 < ⌊a'⌋ + 1 := by exact_mod_cast this
    omega
  have hhi : ⌊a'⌋ ≤ ⌊a⌋ + 1 := by
    have : ((⌊a'⌋ : ℤ) : ℝ) < (⌊a⌋ : ℝ) + 1 + 1 := by linarith
    have : ⌊a'⌋ < ⌊a⌋ + 1 + 1 := by exact_mod_cast this
    omega
  rcases (show ⌊a'⌋ = ⌊a⌋ ∨ ⌊a'⌋ = ⌊a⌋ + 1 ∨ ⌊a'⌋ = ⌊a⌋ - 1 by omega) with h | h | h <;> rw [h]
  · left; rfl
  · right; left; push_cast; ring
  · right; right; push_cast; ring

/-! ### (DL) Discretization -/

/-- Coordinatewise closeness gives Euclidean closeness in `ℝ²`. -/
lemma dist_le_of_coord_le {z p : Rd 2} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |z i - p i| ≤ c) :
    dist z p ≤ √2 * c := by
  rw [dist_eq_norm]
  have := HigherDimLQGContinuity.Routing.norm_le_sqrt_mul_of_abs_le (v := z - p) hc
    (fun i => by simpa using h i)
  simpa using this

lemma sqrt_two_mul_le (η : ℝ) (hη : 0 ≤ η) : √2 * (5 / 4 * η) ≤ 2 * η := by
  have : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  nlinarith

/-- **(DL)** A path is shadowed by a rook walk on `o' + ηℤ²`: from `snap x` to `snap y`, consecutive vertices equal or
rook-adjacent, every edge point within `2η` of the path. -/
theorem exists_rook_walk (hη : 0 < η) (o' : Rd 2) {x y : Rd 2} (γ : Path x y) :
    ∃ (M : ℕ) (w : ℕ → Rd 2), w 0 = snap η o' x ∧ w M = snap η o' y ∧
      (∀ j ≤ M, OnGrid η o' (w j)) ∧
      (∀ j < M, w j = w (j + 1) ∨ RookAdj η (w j) (w (j + 1))) ∧
      (∀ j < M, ∀ z ∈ segment ℝ (w j) (w (j + 1)), ∃ t, dist z (γ t) ≤ 2 * η) ∧
      (∀ j ≤ M, ∃ t, dist (w j) (γ t) ≤ 2 * η) := by
  -- uniform continuity of `γ.extend` on `[0, 1]`
  have huc : UniformContinuousOn γ.extend (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous γ.continuous_extend.continuousOn
  obtain ⟨δ, hδ, hδγ⟩ := Metric.uniformContinuousOn_iff.1 huc (η / 4) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (one_div_pos.2 hδ) hN
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  set p : ℕ → Rd 2 := fun i => γ.extend (min ((i : ℝ) / N) 1) with hp
  have hpmem : ∀ i : ℕ, min ((i : ℝ) / N) 1 ∈ Icc (0 : ℝ) 1 :=
    fun i => ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hpγ : ∀ i : ℕ, ∃ t, p i = γ t := fun i =>
    ⟨⟨_, hpmem i⟩, by rw [hp]; exact Path.extend_extends' γ ⟨_, hpmem i⟩⟩
  have hpclose : ∀ i : ℕ, dist (p i) (p (i + 1)) < η / 4 := by
    intro i
    simp only [hp]
    apply hδγ _ (hpmem i) _ (hpmem (i + 1))
    rw [Real.dist_eq]
    calc |min ((i : ℝ) / N) 1 - min (((i + 1 : ℕ) : ℝ) / N) 1|
        ≤ |(i : ℝ) / N - ((i + 1 : ℕ) : ℝ) / N| := abs_min_sub_min_le_max _ _ _ _ |>.trans
          (by simp)
      _ = 1 / N := by
          push_cast
          rw [show (i : ℝ) / N - (i + 1) / N = -(1 / N) by ring, abs_neg, abs_of_pos (by positivity)]
      _ < δ := by
          rw [div_lt_iff₀ hNpos]
          rw [div_lt_iff₀ hδ] at hN
          linarith
  have hcoord : ∀ i k, |p i k - p (i + 1) k| < η / 4 := by
    intro i k
    have := PiLp.norm_apply_le (p i - p (i + 1)) k
    rw [Real.norm_eq_abs] at this
    have h2 := hpclose i
    rw [dist_eq_norm] at h2
    simp only [PiLp.sub_apply] at this
    linarith
  set q : ℕ → Rd 2 := fun i => snap η o' (p i) with hq
  set mid : ℕ → Rd 2 := fun i => WithLp.toLp 2 fun k => if k = 0 then q (i + 1) 0 else q i 1 with hmid
  set w : ℕ → Rd 2 := fun j => if j % 2 = 0 then q (j / 2) else mid (j / 2) with hw
  have hw_even : ∀ i, w (2 * i) = q i := fun i => by simp [hw]
  have hw_odd : ∀ i, w (2 * i + 1) = mid i := fun i => by
    simp only [hw]
    rw [if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
  have hmid0 : ∀ i, mid i 0 = q (i + 1) 0 := fun i => by simp [hmid]
  have hmid1 : ∀ i, mid i 1 = q i 1 := fun i => by simp [hmid]
  -- coordinates of `q i`, `q (i+1)`, `mid i` are within `5η/4` of `p i`
  have hqp : ∀ i k, |q i k - p i k| ≤ η := by
    intro i k
    have h1 := snap_le hη o' (p i) k
    have h2 := lt_snap_add hη o' (p i) k
    rw [abs_le]; constructor <;> linarith
  have hq1p : ∀ i k, |q (i + 1) k - p i k| ≤ 5 / 4 * η := by
    intro i k
    have h1 := hqp (i + 1) k
    have h2 := hcoord i k
    have : |q (i + 1) k - p i k| ≤ |q (i + 1) k - p (i + 1) k| + |p (i + 1) k - p i k| := by
      have := abs_add_le (q (i + 1) k - p (i + 1) k) (p (i + 1) k - p i k)
      rwa [sub_add_sub_cancel] at this
    rw [abs_sub_comm (p (i + 1) k)] at this
    linarith
  have hmidp : ∀ i k, |mid i k - p i k| ≤ 5 / 4 * η := by
    intro i k
    fin_cases k
    · show |mid i 0 - p i 0| ≤ _
      rw [hmid0]; exact hq1p i 0
    · show |mid i 1 - p i 1| ≤ _
      rw [hmid1]; linarith [hqp i 1]
  have hgrid_mid : ∀ i, OnGrid η o' (mid i) := by
    intro i
    obtain ⟨k1, hk1⟩ := onGrid_snap η o' (p (i + 1))
    obtain ⟨k0, hk0⟩ := onGrid_snap η o' (p i)
    refine ⟨fun k => if k = 0 then k1 0 else k0 1, fun k => ?_⟩
    fin_cases k
    · simp only [hmid, Fin.zero_eta, Fin.isValue, ↓reduceIte]
      exact hk1 0
    · simp only [hmid, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      exact hk0 1
  refine ⟨2 * N, w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (0 : ℕ) = 2 * 0 by rfl, hw_even]
    simp [hq, hp, Path.extend_zero]
  · rw [hw_even]
    simp only [hq, hp]
    rw [div_self hNpos.ne', min_self, Path.extend_one]
  · intro j _
    rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [← two_mul, hw_even]; exact onGrid_snap η o' _
    · rw [hw_odd]; exact hgrid_mid i
  · intro j _
    rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [← two_mul, show 2 * i + 1 = 2 * i + 1 from rfl, hw_even, hw_odd]
      -- `q i → mid i`: only coordinate `0` moves
      have h0 := snap_sub_mem hη o' (z := p i) (z' := p (i + 1)) 0 ((hcoord i 0).trans (by linarith))
      rcases h0 with h | h | h
      · left; ext k; fin_cases k
        · exact (hmid0 i).trans h |>.symm
        · exact (hmid1 i).symm
      · right; left
        exact ⟨(hmid1 i).symm, Or.inl ((hmid0 i).trans h)⟩
      · right; left
        exact ⟨(hmid1 i).symm, Or.inr ((hmid0 i).trans h)⟩
    · rw [hw_odd, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, hw_even]
      have h1 := snap_sub_mem hη o' (z := p i) (z' := p (i + 1)) 1 ((hcoord i 1).trans (by linarith))
      rcases h1 with h | h | h
      · left; ext k; fin_cases k
        · exact hmid0 i
        · exact (hmid1 i).trans h.symm
      · right; right
        exact ⟨hmid0 i, Or.inl (by rw [hmid1]; exact h)⟩
      · right; right
        exact ⟨hmid0 i, Or.inr (by rw [hmid1]; exact h)⟩
  · -- every edge point is within `5η/4` of `p i` in each coordinate
    intro j _ z hz
    have key : ∀ i (a b : Rd 2), (∀ k, |a k - p i k| ≤ 5 / 4 * η) → (∀ k, |b k - p i k| ≤ 5 / 4 * η) →
        z ∈ segment ℝ a b → ∃ t, dist z (γ t) ≤ 2 * η := by
      intro i a b ha hb hzab
      obtain ⟨t, ht⟩ := hpγ i
      refine ⟨t, ?_⟩
      rw [← ht]
      refine (dist_le_of_coord_le (by positivity) fun k => ?_).trans (sqrt_two_mul_le η hη.le)
      have hk := coord_bounds_of_mem_segment hzab k
      have h1 := ha k
      have h2 := hb k
      rw [abs_le] at h1 h2 ⊢
      constructor
      · rcases le_total (a k) (b k) with h | h
        · rw [min_eq_left h] at hk; linarith [hk.1]
        · rw [min_eq_right h] at hk; linarith [hk.1]
      · rcases le_total (a k) (b k) with h | h
        · rw [max_eq_right h] at hk; linarith [hk.2]
        · rw [max_eq_left h] at hk; linarith [hk.2]
    rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [← two_mul, hw_even, hw_odd] at hz
      exact key i _ _ (fun k => (hqp i k).trans (by linarith)) (hmidp i) hz
    · rw [hw_odd, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, hw_even] at hz
      exact key i _ _ (hmidp i) (hq1p i) hz
  · intro j _
    rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [← two_mul, hw_even]
      obtain ⟨t, ht⟩ := hpγ i
      refine ⟨t, ?_⟩
      rw [← ht]
      exact (dist_le_of_coord_le (by positivity) fun k => (hqp i k).trans (by linarith)).trans
        (sqrt_two_mul_le η hη.le)
    · rw [hw_odd]
      obtain ⟨t, ht⟩ := hpγ i
      refine ⟨t, ?_⟩
      rw [← ht]
      exact (dist_le_of_coord_le (by positivity) (hmidp i)).trans (sqrt_two_mul_le η hη.le)

/-! ### (SC) Simple chains -/

/-- A chain `z 0 = x, …, z N = y` with vertices in a finite set `F` and steps in `R` can be replaced by one with
**distinct** vertices (HDLC's `exists_shortChain_lt_card`, also exporting distinctness). -/
lemma exists_simple_chain {E : Type*} (F : Finset E) (R : E → E → Prop) {x y : E}
    (h : ∃ (N : ℕ) (z : ℕ → E), z 0 = x ∧ z N = y ∧ (∀ i ≤ N, z i ∈ F) ∧
      ∀ i < N, R (z i) (z (i + 1))) :
    ∃ (n : ℕ) (z : ℕ → E), z 0 = x ∧ z n = y ∧ (∀ i ≤ n, z i ∈ F) ∧
      (∀ i < n, R (z i) (z (i + 1))) ∧ ∀ i ≤ n, ∀ j ≤ n, z i = z j → i = j := by
  classical
  set n := Nat.find h with hn
  obtain ⟨z, hz0, hzn, hzF, hzR⟩ := Nat.find_spec h
  refine ⟨n, z, hz0, hzn, hzF, hzR, ?_⟩
  have key : ∀ i j, i < j → j ≤ n → z i = z j → False := by
    intro i j hij hjn hz
    set z' : ℕ → E := fun k => if k ≤ i then z k else z (k + (j - i)) with hz'
    have hlt : n - (j - i) < n := by omega
    apply Nat.find_min h hlt
    refine ⟨z', ?_, ?_, ?_, ?_⟩
    · simp only [hz', Nat.zero_le, ↓reduceIte, hz0]
    · simp only [hz']
      split_ifs with h1
      · have : n - (j - i) = i := by omega
        rw [this, hz, show j = n by omega, hzn]
      · rw [show n - (j - i) + (j - i) = n by omega, hzn]
    · intro k hk
      simp only [hz']
      split_ifs with h1
      · exact hzF k (by omega)
      · exact hzF _ (by omega)
    · intro k hk
      simp only [hz']
      by_cases h1 : k + 1 ≤ i
      · have h0 : k ≤ i := by omega
        simp only [h0, h1, ↓reduceIte]
        exact hzR k (by omega)
      · simp only [h1, ↓reduceIte]
        by_cases h2 : k ≤ i
        · simp only [h2, ↓reduceIte]
          have hki : k = i := by omega
          subst hki
          rw [hz, show k + 1 + (j - k) = j + 1 by omega]
          exact hzR j (by omega)
        · simp only [h2, ↓reduceIte]
          rw [show k + 1 + (j - i) = k + (j - i) + 1 by omega]
          exact hzR _ (by omega)
  intro i hi j hj hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact key i j h1 hj hij
  · exact key j i h1 hi hij.symm

/-- **(DL + SC)** A rook walk (steps: equal or rook-adjacent) contains a rook path with distinct vertices, between
the same endpoints, all of whose vertices are walk vertices. Its length is below the size of any finite set containing
the walk vertices. -/
theorem exists_rookPath_of_walk (hη : 0 < η) {o' : Rd 2} {M : ℕ} {w : ℕ → Rd 2}
    (hw0 : OnGrid η o' (w 0)) (hstep : ∀ j < M, w j = w (j + 1) ∨ RookAdj η (w j) (w (j + 1))) :
    ∃ (n : ℕ) (z : ℕ → Rd 2), z 0 = w 0 ∧ z n = w M ∧ IsRookPath η o' z n ∧
      (∀ i ≤ n, ∃ j ≤ M, z i = w j) ∧
      ∀ G : Finset (Rd 2), (∀ j ≤ M, w j ∈ G) → n < G.card := by
  classical
  set F := (Finset.range (M + 1)).image w with hF
  obtain ⟨n, z, hz0, hzn, hzF, hzR, hzinj⟩ := exists_simple_chain F
    (fun a b => a = b ∨ RookAdj η a b) ⟨M, w, rfl, rfl,
      fun i hi => Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩, hstep⟩
  have hmem : ∀ i ≤ n, ∃ j ≤ M, z i = w j := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 (hzF i hi)
    exact ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), hji.symm⟩
  refine ⟨n, z, hz0, hzn, ⟨hz0 ▸ hw0, fun j hj => ?_, hzinj⟩, hmem, fun G hG => ?_⟩
  · rcases hzR j hj with h | h
    · exact absurd (hzinj j hj.le (j + 1) hj h) (by omega)
    · exact h
  · have hsub : (Finset.range (n + 1)).image z ⊆ G := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨j, hj, hji⟩ := hmem i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      rw [hji]
      exact hG j hj
    have hinj : InjOn z ((Finset.range (n + 1) : Finset ℕ) : Set ℕ) := by
      intro i hi j hj hij
      simp only [Finset.coe_range, mem_Iio] at hi hj
      exact hzinj i (by omega) j (by omega) hij
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at this
    omega

end SmallParameterAllDim.R2.Routing
