import SmallParameterAllDim.R2.Routing.Walk
import SmallParameterAllDim.R2.Routing.Tube
import HigherDimLQGContinuity.Routing.ArcModuli
import HigherDimLQGContinuity.Routing.LeadsDefs

/-!
# The planar leads, packet (e): lead 0 (packet LEAD-EF; `planning/reports/RB-LEAD2.md` §2.4, §2.8)

Lead 0 runs from the port stub of `p₀ = m - L u` to the rounded tip `ĝ₀ = gridRound ν o (γ 0)`. This file builds its
**rook part**: a rook path on the coarse lattice `Λ₀ = ĝ₀ + Hℤ²` from the stub corner `w = w₂⁰` to `ĝ₀`, split at an
index `i` into a *far part* (edges `j < i`) and a *near part* (edges `j ≥ i`), with the properties lead 1 (packet (f),
`Lead1.lean`) and the assembly (packet (g)) need. We use the **along-the-arc** variant of RB-LEAD2.md §2.8 (the
RB-LEAD2B simplification):

1. **Escape.** Planar Lemma 4.1′ (`lemma41_clearance_explicit_two`) for the truncated arc `γ[t₀/2, 1]` (moduli
   `(2A, α, β)`, `arcModuli_truncate`) gives a path `Z` in the domain `Ω` from the run end `e = run J` to `γ 0`, at
   distance `> Cl = clr A α β U` from `γ[t₀/2, 1]`.
2. **Discretization.** `exists_rook_walk` (Walk.lean) shadows `Z` by a rook walk `W` on `Λ₀`.
3. **First entry (discrete).** `k₀` is the first index with `W k₀` within `ρT` of `γ[0, 1 - t₀]`; then `W k₀` is within
   `ρT` of some `γ s₀` with `s₀ < t₀/2` (because `W k₀` is within `2H` of `Z` and `ρT + 2H < Cl`).
4. **Far chain.** The run `w = run 0, …, run J = e` followed by `W 0, …, W k₀`; a simple chain using only walk edges
   (`exists_rookPath_of_walk_pred`).
5. **Near chain.** The near guide `W k₀ → γ s₀` (segment), `γ s₀ → γ 0` (along the arc), `γ 0 → ĝ₀` (segment), all
   within `ρT` of `γ[0, s₀]`; discretized and simplified the same way.
6. **Surgery (first hit).** The far chain up to its first vertex on the near chain, then the near chain
   (`exists_join`).

Main result: `exists_lead0` (in namespace `SmallParameterAllDim.R2.Routing.LeadEF`). Helper results:
`exists_rookPath_of_walk_pred` (simple chain through walk edges only), `exists_join` (first-hit surgery of two rook
paths), `wcat` (walk concatenation), `le_dep_of_pos`, `eq_of_rookAdj_dep` (lattice depth), `clr_le` (`Cl ≤ U`),
`lead0_clear` (clearance of the near part from `γ[t₀, 1]`).

Constants: the lattice spacing `H > 0`, the entry threshold `ρT` with `2H < ρT` and `ρT + 2H < Cl`. Discretization
errors are those of the landed `exists_rook_walk` (`2η`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Metric
open HigherDimLFPP (Rd)
open HigherDimLQGContinuity.Routing (OnGrid arcModuli_truncate arcModuli_endpoint_sep_zero
  arcModuli_le_norm_sub inv_sq_ge_one)
open HigherDimLQGContinuity.Topology (ArcModuli clearanceConst clearanceConst_pos clearanceConst_le_one)
open SmallParameterAllDim.R2.Topology (lemma41_clearance_explicit_two)

namespace SmallParameterAllDim.R2.Routing

namespace LeadEF

/-! ### Depth and lattice values -/

/-- The depth `σ (x_k - c)` along the coordinate `k` (sign `σ = ±1`) from the level `c`. -/
def dep (k : Fin 2) (σ c : ℝ) (x : Rd 2) : ℝ := σ * (x k - c)

lemma abs_sign_mul' {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (a : ℝ) : |σ * a| = |a| := by
  rcases hσ with rfl | rfl <;> simp

lemma abs_coord_sub_le_dist' (x y : Rd 2) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm]
  have := PiLp.norm_apply_le (x - y) i
  simpa [Real.norm_eq_abs] using this

/-- The depth is `1`-Lipschitz. -/
lemma dep_sub_le {k : Fin 2} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (c : ℝ) (x y : Rd 2) :
    |dep k σ c x - dep k σ c y| ≤ dist x y := by
  have e : dep k σ c x - dep k σ c y = σ * (x k - y k) := by unfold dep; ring
  rw [e, abs_sign_mul' hσ]
  exact abs_coord_sub_le_dist' x y k

lemma dep_le_of_dist_le {k : Fin 2} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (c : ℝ) {x y : Rd 2} {D : ℝ}
    (hxy : dist x y ≤ D) : dep k σ c y - D ≤ dep k σ c x := by
  have := dep_sub_le (k := k) hσ c x y
  rw [abs_le] at this
  linarith [this.1]

/-- On a segment, the depth is between the endpoint depths. -/
lemma le_dep_of_mem_segment {k : Fin 2} {σ c a : ℝ} {x y z : Rd 2} (hz : z ∈ segment ℝ x y)
    (hx : a ≤ dep k σ c x) (hy : a ≤ dep k σ c y) : a ≤ dep k σ c z := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  have e : dep k σ c (s • x + t • y) = s * dep k σ c x + t * dep k σ c y := by
    unfold dep
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (σ * c) * hst
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left hx hs
  have h2 := mul_le_mul_of_nonneg_left hy ht
  have h3 : a = s * a + t * a := by rw [← add_mul, hst, one_mul]
  linarith

/-- A lattice point of positive depth (depth measured from a lattice level) has depth `≥ η`. -/
lemma le_dep_of_pos {η : ℝ} (hη : 0 < η) {o w x : Rd 2} (hw : OnGrid η o w) (hx : OnGrid η o x)
    {k : Fin 2} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hpos : 0 < dep k σ (w k) x) : η ≤ dep k σ (w k) x := by
  obtain ⟨a, ha⟩ := hw
  obtain ⟨b, hb⟩ := hx
  have e : dep k σ (w k) x = η * (σ * ((b k : ℝ) - a k)) := by
    unfold dep; rw [ha k, hb k]; ring
  rw [e] at hpos ⊢
  have hpos' : 0 < σ * ((b k : ℝ) - a k) := pos_of_mul_pos_right hpos hη.le
  have h1 : (1 : ℝ) ≤ σ * ((b k : ℝ) - a k) := by
    rcases hσ with rfl | rfl
    · have : (0 : ℤ) < b k - a k := by
        have : (0 : ℝ) < ((b k - a k : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have : (1 : ℤ) ≤ b k - a k := this
      have : (1 : ℝ) ≤ ((b k - a k : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    · have : (0 : ℤ) < a k - b k := by
        have : (0 : ℝ) < ((a k - b k : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have : (1 : ℤ) ≤ a k - b k := this
      have : (1 : ℝ) ≤ ((a k - b k : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
  nlinarith

/-- A rook neighbour of `w` of depth `≥ η` (from `w k`) is `w` moved by `σ η` in coordinate `k`. -/
lemma coord_of_rookAdj_dep {η : ℝ} (hη : 0 < η) {w x : Rd 2} (h : RookAdj η w x) {k : Fin 2} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hd : η ≤ dep k σ (w k) x) :
    x k = w k + σ * η ∧ ∀ i, i ≠ k → x i = w i := by
  unfold dep at hd
  have hk : ∀ i : Fin 2, i = 0 ∨ i = 1 := by intro i; fin_cases i <;> simp
  rcases hk k with rfl | rfl
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨?_, fun i hi => ?_⟩
      · rcases hσ with rfl | rfl <;> rcases h2 with h2 | h2 <;> rw [h2] at hd ⊢ <;> linarith
      · rcases hk i with rfl | rfl
        · exact absurd rfl hi
        · exact h1.symm
    · exfalso; rw [← h1, sub_self, mul_zero] at hd; linarith
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso; rw [← h1, sub_self, mul_zero] at hd; linarith
    · refine ⟨?_, fun i hi => ?_⟩
      · rcases hσ with rfl | rfl <;> rcases h2 with h2 | h2 <;> rw [h2] at hd ⊢ <;> linarith
      · rcases hk i with rfl | rfl
        · exact h1.symm
        · exact absurd rfl hi

/-- Two rook neighbours of `w` of depth `≥ η` coincide. -/
lemma eq_of_rookAdj_dep {η : ℝ} (hη : 0 < η) {w x y : Rd 2} (hx : RookAdj η w x) (hy : RookAdj η w y)
    {k : Fin 2} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hdx : η ≤ dep k σ (w k) x)
    (hdy : η ≤ dep k σ (w k) y) : x = y := by
  obtain ⟨hx1, hx2⟩ := coord_of_rookAdj_dep hη hx hσ hdx
  obtain ⟨hy1, hy2⟩ := coord_of_rookAdj_dep hη hy hσ hdy
  ext i
  by_cases hi : i = k
  · subst hi; rw [hx1, hy1]
  · rw [hx2 i hi, hy2 i hi]

/-! ### Rook steps -/

/-- A rook edge has length `η`. -/
lemma dist_of_rookAdj {η : ℝ} (hη : 0 < η) {a b : Rd 2} (h : RookAdj η a b) : dist a b = η := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
    simp only [Real.dist_eq, h1, h2, sub_self, abs_zero, sq_abs] <;>
    first
    | (rw [show a 0 - (a 0 + η) = -η by ring]; simp [Real.sqrt_sq hη.le])
    | (rw [show a 0 - (a 0 - η) = η by ring]; simp [Real.sqrt_sq hη.le])
    | (rw [show a 1 - (a 1 + η) = -η by ring]; simp [Real.sqrt_sq hη.le])
    | (rw [show a 1 - (a 1 - η) = η by ring]; simp [Real.sqrt_sq hη.le])

/-- A point of a walk step (equal or rook-adjacent) is within `η` of the first endpoint. -/
lemma dist_le_of_step {η : ℝ} (hη : 0 < η) {a b x : Rd 2} (h : a = b ∨ RookAdj η a b)
    (hx : x ∈ segment ℝ a b) : dist x a ≤ η := by
  rcases h with rfl | h
  · rw [segment_same, mem_singleton_iff] at hx; rw [hx, dist_self]; exact hη.le
  · have h1 : segment ℝ a b ⊆ closedBall a (dist a b) :=
      (convex_closedBall a _).segment_subset (mem_closedBall_self dist_nonneg)
        (by rw [mem_closedBall, dist_comm])
    have := h1 hx
    rw [mem_closedBall, dist_of_rookAdj hη h] at this
    exact this


/-! ### Simple chains through walk edges, concatenation, first-hit surgery -/

/-- **(SC) through walk edges.** A rook walk (steps equal or rook-adjacent) all of whose steps satisfy a relation `P`
contains a rook path with distinct vertices between the same endpoints, whose vertices are walk vertices and whose
steps all satisfy `P` (a variant of `exists_rookPath_of_walk` keeping track of the edges). -/
theorem exists_rookPath_of_walk_pred {η : ℝ} (_hη : 0 < η) {o' : Rd 2} {M : ℕ} {w : ℕ → Rd 2}
    (hw0 : OnGrid η o' (w 0)) (hstep : ∀ j < M, w j = w (j + 1) ∨ RookAdj η (w j) (w (j + 1)))
    (P : Rd 2 → Rd 2 → Prop) (hP : ∀ j < M, P (w j) (w (j + 1))) :
    ∃ (n : ℕ) (z : ℕ → Rd 2), z 0 = w 0 ∧ z n = w M ∧ IsRookPath η o' z n ∧
      (∀ i ≤ n, ∃ j ≤ M, z i = w j) ∧ (∀ i < n, P (z i) (z (i + 1))) := by
  classical
  set F := (Finset.range (M + 1)).image w with hF
  obtain ⟨n, z, hz0, hzn, hzF, hzR, hzinj⟩ := exists_simple_chain F
    (fun a b => (a = b ∨ RookAdj η a b) ∧ P a b) ⟨M, w, rfl, rfl,
      fun i hi => Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩,
      fun j hj => ⟨hstep j hj, hP j hj⟩⟩
  have hmem : ∀ i ≤ n, ∃ j ≤ M, z i = w j := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 (hzF i hi)
    exact ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), hji.symm⟩
  refine ⟨n, z, hz0, hzn, ⟨hz0 ▸ hw0, fun j hj => ?_, hzinj⟩, hmem, fun i hi => (hzR i hi).2⟩
  rcases (hzR j hj).1 with h | h
  · exact absurd (hzinj j hj.le (j + 1) hj h) (by omega)
  · exact h

/-- Concatenation of two sequences at index `M`. -/
def wcat {E : Type*} (a b : ℕ → E) (M : ℕ) : ℕ → E := fun j => if j ≤ M then a j else b (j - M)

lemma wcat_of_le {E : Type*} {a b : ℕ → E} {M j : ℕ} (hj : j ≤ M) : wcat a b M j = a j := by
  simp [wcat, hj]

lemma wcat_of_ge {E : Type*} {a b : ℕ → E} {M j : ℕ} (hab : a M = b 0) (hj : M ≤ j) :
    wcat a b M j = b (j - M) := by
  unfold wcat
  split_ifs with h
  · rw [show j = M by omega, hab, Nat.sub_self]
  · rfl

/-- Steps of a concatenation. -/
lemma wcat_step {E : Type*} (R : E → E → Prop) {a b : ℕ → E} {M M' : ℕ} (hab : a M = b 0)
    (ha : ∀ j < M, R (a j) (a (j + 1))) (hb : ∀ j < M', R (b j) (b (j + 1))) :
    ∀ j < M + M', R (wcat a b M j) (wcat a b M (j + 1)) := by
  intro j hj
  by_cases h : j + 1 ≤ M
  · rw [wcat_of_le (by omega : j ≤ M), wcat_of_le h]; exact ha j (by omega)
  · rw [wcat_of_ge hab (by omega : M ≤ j), wcat_of_ge hab (by omega : M ≤ j + 1),
      show j + 1 - M = j - M + 1 by omega]
    exact hb _ (by omega)

/-- Vertices of a concatenation. -/
lemma wcat_mem {E : Type*} {a b : ℕ → E} {M M' : ℕ} (hab : a M = b 0) {j : ℕ} (hj : j ≤ M + M') :
    (∃ i ≤ M, wcat a b M j = a i) ∨ ∃ i ≤ M', wcat a b M j = b i := by
  by_cases h : j ≤ M
  · exact Or.inl ⟨j, h, wcat_of_le h⟩
  · exact Or.inr ⟨j - M, by omega, wcat_of_ge hab (by omega)⟩

/-- **First-hit surgery.** Two rook paths `a` (ending at `a na`) and `b` (starting there) are joined at the first
vertex of `a` lying on `b`: the result `wcat a (fun k => b (k + j)) i` is a rook path from `a 0` to `b nb`, equal to
`a` up to the junction index `i` and to `b` (shifted) afterwards. -/
theorem exists_join {η : ℝ} {o' : Rd 2} {a b : ℕ → Rd 2} {na nb : ℕ} (ha : IsRookPath η o' a na)
    (hb : IsRookPath η o' b nb) (hab : a na = b 0) :
    ∃ i ≤ na, ∃ j ≤ nb, a i = b j ∧
      IsRookPath η o' (wcat a (fun k => b (k + j)) i) (i + (nb - j)) ∧
      (∀ k ≤ i, wcat a (fun k => b (k + j)) i k = a k) ∧
      (∀ k, i ≤ k → wcat a (fun k => b (k + j)) i k = b (k - i + j)) := by
  classical
  have hP : ∃ i, i ≤ na ∧ ∃ j ≤ nb, a i = b j := ⟨na, le_rfl, 0, Nat.zero_le _, hab⟩
  obtain ⟨hi, j, hj, hij⟩ := Nat.find_spec hP
  set i := Nat.find hP with hidef
  have hfirst : ∀ i' < i, ∀ j' ≤ nb, a i' ≠ b j' := fun i' hi' j' hj' he =>
    Nat.find_min hP hi' ⟨by omega, j', hj', he⟩
  have hab' : a i = (fun k => b (k + j)) 0 := by simp [hij]
  have h1 : ∀ k ≤ i, wcat a (fun k => b (k + j)) i k = a k := fun k hk => wcat_of_le hk
  have h2 : ∀ k, i ≤ k → wcat a (fun k => b (k + j)) i k = b (k - i + j) := fun k hk => by
    rw [wcat_of_ge hab' hk]
  refine ⟨i, hi, j, hj, hij, ⟨?_, fun k hk => ?_, fun k hk k' hk' he => ?_⟩, h1, h2⟩
  · rw [h1 0 (Nat.zero_le _)]; exact ha.start
  · by_cases h : k + 1 ≤ i
    · rw [h1 k (by omega), h1 (k + 1) h]; exact ha.adj k (by omega)
    · rw [h2 k (by omega), h2 (k + 1) (by omega), show k + 1 - i + j = k - i + j + 1 by omega]
      exact hb.adj _ (by omega)
  · by_cases hk1 : k < i
    · by_cases hk2 : k' < i
      · rw [h1 k hk1.le, h1 k' hk2.le] at he; exact ha.inj k (by omega) k' (by omega) he
      · rw [h1 k hk1.le, h2 k' (by omega)] at he
        exact (hfirst k hk1 _ (by omega) he).elim
    · by_cases hk2 : k' < i
      · rw [h2 k (by omega), h1 k' hk2.le] at he
        exact (hfirst k' hk2 _ (by omega) he.symm).elim
      · rw [h2 k (by omega), h2 k' (by omega)] at he
        have := hb.inj _ (by omega) _ (by omega) he
        omega


/-! ### Constants and paths -/

/-- The clearance `c(2A, α, β) U^{1/(αβ)²}` of planar Lemma 4.1′ for the truncated arcs (moduli `(2A, α, β)`,
`arcModuli_truncate`) at scale `U`. With `U = leadU A β L t₀` it equals `20·2^{1/(αβ)²}·leadR A α β L t₀ ≥ 40 r`. -/
def clr (A α β U : ℝ) : ℝ := clearanceConst (2 * A) α β * U ^ ((α * β) ^ 2)⁻¹

lemma clr_pos {A α β U : ℝ} (hA : 1 ≤ A) (hU : 0 < U) : 0 < clr A α β U := by
  unfold clr
  have := clearanceConst_pos (α := α) (β := β) (by linarith : (0 : ℝ) < 2 * A)
  have := Real.rpow_pos_of_pos hU ((α * β) ^ 2)⁻¹
  positivity

/-- `Cl ≤ U` (for `U ≤ 1`). -/
lemma clr_le {A α β U : ℝ} (hA : 1 ≤ A) (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hU : 0 < U) (hU1 : U ≤ 1) : clr A α β U ≤ U := by
  unfold clr
  have hc := clearanceConst_le_one (by linarith : (1 : ℝ) ≤ 2 * A) hα hβ
  have hc0 := clearanceConst_pos (α := α) (β := β) (by linarith : (0 : ℝ) < 2 * A)
  have hp := inv_sq_ge_one hα hα1 hβ hβ1
  have hpow : U ^ ((α * β) ^ 2)⁻¹ ≤ U := by
    have := Real.rpow_le_rpow_of_exponent_ge hU hU1 hp
    rwa [Real.rpow_one] at this
  have hpow0 : 0 ≤ U ^ ((α * β) ^ 2)⁻¹ := Real.rpow_nonneg hU.le _
  nlinarith

/-- The arc `γ` traversed backwards from `γ s₀` to `γ 0`. -/
def arcBack {γ : ℝ → Rd 2} (hγc : ContinuousOn γ (Icc 0 1)) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    Path (γ s₀) (γ 0) where
  toFun t := γ (s₀ * (1 - (t : ℝ)))
  continuous_toFun := by
    refine hγc.comp_continuous (by fun_prop) fun t => ⟨?_, ?_⟩
    · exact mul_nonneg hs₀.1 (by linarith [unitInterval.le_one t])
    · have h1 : 1 - (t : ℝ) ≤ 1 := by linarith [unitInterval.nonneg t]
      have h0 : 0 ≤ 1 - (t : ℝ) := by linarith [unitInterval.le_one t]
      nlinarith [hs₀.2, hs₀.1]
  source' := by simp
  target' := by simp

lemma arcBack_apply {γ : ℝ → Rd 2} (hγc : ContinuousOn γ (Icc 0 1)) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (t : unitInterval) : arcBack hγc hs₀ t = γ (s₀ * (1 - (t : ℝ))) := rfl

/-- The snap of a point to the lattice is within `2η` of it. -/
lemma dist_snap_le {η : ℝ} (hη : 0 < η) (o' x : Rd 2) : dist (snap η o' x) x ≤ 2 * η := by
  refine (dist_le_of_coord_le (by positivity) fun i => ?_).trans (sqrt_two_mul_le η hη.le)
  have h1 := snap_le hη o' x i
  have h2 := lt_snap_add hη o' x i
  rw [abs_le]; constructor <;> linarith

/-- A rook path with distinct vertices from `run 0` to a lattice point: its run vertices. -/
lemma onGrid_run_of_adj {η : ℝ} {o w : Rd 2} (hw : OnGrid η o w) {J : ℕ} {run : ℕ → Rd 2}
    (hrun0 : run 0 = w) (hrunadj : ∀ j < J, RookAdj η (run j) (run (j + 1))) :
    ∀ j ≤ J, OnGrid η o (run j) := by
  intro j
  induction j with
  | zero => intro _; rw [hrun0]; exact hw
  | succ j ih => intro hj; exact (hrunadj j (by omega)).onGrid (ih (by omega))

/-! ### Lead 0 -/

/-- Near part of lead 0, clearance: a point within `ρT + 2H` of `γ[0, t₀/2]` is at distance `≥ U - ρT - 2H` from
`γ[t₀, 1]` (when `U ≤ (t₀/(2A))^{1/β}`). -/
lemma lead0_clear {A α β : ℝ} (hA : 1 ≤ A) (hβ : 0 < β) {γ : ℝ → Rd 2} (hγ : ArcModuli γ A α β)
    {t₀ U D : ℝ} (ht₀ : 0 < t₀) (hUt : U ≤ (t₀ / (2 * A)) ^ β⁻¹) {x : Rd 2} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (t₀ / 2)) (hxs : dist x (γ s) ≤ D) {t : ℝ} (ht : t ∈ Icc t₀ 1) :
    U - D ≤ dist x (γ t) := by
  have hA0 : 0 < A := by linarith
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2, ht.1, ht.2]⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have h1 := arcModuli_le_norm_sub hγ hA0 hβ hsI htI
  have h2 : (t₀ / (2 * A)) ^ β⁻¹ ≤ (|s - t| / A) ^ β⁻¹ := by
    apply Real.rpow_le_rpow (by positivity) _ (inv_nonneg.2 hβ.le)
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2, ht.1]), div_le_div_iff₀ (by positivity) hA0]
    nlinarith [hs.2, ht.1]
  have h3 := dist_triangle (γ s) x (γ t)
  rw [dist_comm] at hxs
  rw [← dist_eq_norm] at h1
  linarith


/-- **Lead 0, rook part** (packet (e); RB-LEAD2.md §2.4 with the along-the-arc near part of §2.8).

Data: the arc `γ` with moduli `(A, α, β)`, `0 < t₀ ≤ 1/6`, a scale `0 < U ≤ min(1, (t₀/(2A))^{1/β})` (in the
assembly `U = leadU A β L t₀`), the coarse lattice `Λ₀ = g + Hℤ²` (`g = ĝ₀ = gridRound ν o (γ 0)`), the threshold `ρT`
(`2H < ρT`, `ρT + 2H < Cl = clr A α β U`), the stub of lead 0 (coordinate `k`, inward sign `σ = ±1`, corner
`w = w₂⁰ ∈ Λ₀`, run `run 0 = w, …, run J` of rook steps, `run j` of depth `jH`, all run edges at distance `≥ U` from
the arc), and an open convex domain `Ω` containing the `2U`-balls around the arc and the run end, inside the
half-plane of depth `> 2H` (in the assembly: an open box between the two stubs).

Result: a rook path `z 0 = w, …, z n = g` on `Λ₀` (distinct vertices), `z 1 = run 1`, every vertex after `z 0` of
depth `≥ H`, every vertex a run vertex or within `2H` of `Ω`, and a split index `i ≤ n` such that
* (**far part**) every point `x` of an edge `j < i` is on a run edge or within `2H` of `Ω`, at distance `> ρT - H`
  from `γ[0, 1 - t₀]` and `> Cl - 2H` from `γ[t₀/2, 1]`;
* (**near part**) every point of an edge `j ≥ i` is within `ρT + 2H` of `γ[0, t₀/2]`. -/
theorem exists_lead0 {A α β : ℝ} (hA : 1 ≤ A) (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (hβ1 : β ≤ 1) {γ : ℝ → Rd 2} (hγ : ArcModuli γ A α β) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (ht₀' : t₀ ≤ 1 / 6) {U : ℝ} (hU : 0 < U) (hU1 : U ≤ 1) (hUt : U ≤ (t₀ / (2 * A)) ^ β⁻¹)
    {H ρT : ℝ} (hH : 0 < H) (hHρ : 2 * H < ρT) (hρCl : ρT + 2 * H < clr A α β U)
    {g : Rd 2} (hg : dist g (γ 0) ≤ ρT)
    {k : Fin 2} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {w : Rd 2} (hw : OnGrid H g w)
    {J : ℕ} (hJ : 1 ≤ J) {run : ℕ → Rd 2} (hrun0 : run 0 = w)
    (hrunadj : ∀ j < J, RookAdj H (run j) (run (j + 1)))
    (hrundep : ∀ j ≤ J, dep k σ (w k) (run j) = j * H)
    (hrunfar : ∀ j < J, ∀ x ∈ segment ℝ (run j) (run (j + 1)), ∀ t ∈ Icc (0 : ℝ) 1,
      U ≤ dist x (γ t))
    {Ω : Set (Rd 2)} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hΩγ : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (γ t) (2 * U) ⊆ Ω)
    (hΩdep : ∀ x ∈ Ω, 2 * H < dep k σ (w k) x) (heΩ : run J ∈ Ω) :
    ∃ (n i : ℕ) (z : ℕ → Rd 2), z 0 = w ∧ z n = g ∧ IsRookPath H g z n ∧ i ≤ n ∧ 1 ≤ n ∧
      z 1 = run 1 ∧
      (∀ j, 1 ≤ j → j ≤ n → H ≤ dep k σ (w k) (z j)) ∧
      (∀ j ≤ n, (∃ i' ≤ J, z j = run i') ∨ ∃ q ∈ Ω, dist (z j) q ≤ 2 * H) ∧
      (∀ j < i, ∀ x ∈ segment ℝ (z j) (z (j + 1)),
        ((∃ i' < J, x ∈ segment ℝ (run i') (run (i' + 1))) ∨ ∃ q ∈ Ω, dist x q ≤ 2 * H) ∧
        (∀ s ∈ Icc (0 : ℝ) (1 - t₀), ρT - H < dist x (γ s)) ∧
        (∀ s ∈ Icc (t₀ / 2) 1, clr A α β U - 2 * H < dist x (γ s))) ∧
      (∀ j, i ≤ j → j < n → ∀ x ∈ segment ℝ (z j) (z (j + 1)),
        ∃ s ∈ Icc (0 : ℝ) (t₀ / 2), dist x (γ s) ≤ ρT + 2 * H) := by
  classical
  set Cl := clr A α β U with hCl
  have hA0 : 0 < A := by linarith
  have hClU : Cl ≤ U := clr_le hA hα hα1 hβ hβ1 hU hU1
  have hγc : ContinuousOn γ (Icc 0 1) := hγ.continuousOn hα
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hrungrid := onGrid_run_of_adj hw hrun0 hrunadj
  have hgg : OnGrid H g g := ⟨fun _ => 0, fun i => by simp⟩
  -- Step 1: planar Lemma 4.1′ for the truncated arc `γ[t₀/2, 1]`
  have ht2 : 0 < t₀ / 2 := by linarith
  have hγ' := (arcModuli_truncate hγ hA0.le hα ht2 (by linarith)).1
  have hmemT : ∀ ς ∈ Icc (0 : ℝ) 1, t₀ / 2 + ς * (1 - t₀ / 2) ∈ Icc (0 : ℝ) 1 := fun ς hς =>
    ⟨by nlinarith [hς.1], by nlinarith [hς.2]⟩
  have hmemT' : ∀ ς ∈ Icc (0 : ℝ) 1, t₀ / 2 + ς * (1 - t₀ / 2) ∈ Icc (t₀ / 2) 1 := fun ς hς =>
    ⟨by nlinarith [hς.1], by nlinarith [hς.2]⟩
  have hγ0far : ∀ ς ∈ Icc (0 : ℝ) 1, U ≤ dist (γ 0) (γ (t₀ / 2 + ς * (1 - t₀ / 2))) := by
    intro ς hς
    have := arcModuli_endpoint_sep_zero hγ hA0 hβ ht2.le (hmemT' ς hς)
    rw [dist_eq_norm]
    have e2 : t₀ / 2 / A = t₀ / (2 * A) := by field_simp
    rw [e2] at this
    linarith
  have hefar : ∀ t ∈ Icc (0 : ℝ) 1, U ≤ dist (run J) (γ t) := fun t ht =>
    hrunfar (J - 1) (by omega) (run J)
      (by rw [show J - 1 + 1 = J by omega]; exact right_mem_segment ℝ _ _) t ht
  have hJn := lemma41_clearance_explicit_two (by linarith : (1 : ℝ) ≤ 2 * A) hα hα1 hβ hβ1 hγ'
    hΩo hΩc (b₀ := 2 * U) (fun ς hς => hΩγ _ (hmemT ς hς)) hU hU1 (by linarith) heΩ
    (hΩγ 0 h0I (mem_closedBall_self (by linarith))) (fun ς hς => hefar _ (hmemT ς hς)) hγ0far
  set Z := hJn.somePath with hZ
  have hZΩ : ∀ t, Z t ∈ Ω := fun t => (hJn.somePath_mem t).1
  have hZfar : ∀ t, ∀ s ∈ Icc (t₀ / 2) 1, Cl < dist (Z t) (γ s) := by
    intro t s hs
    have h1 : (1 : ℝ) - t₀ / 2 > 0 := by linarith
    have hς : (s - t₀ / 2) / (1 - t₀ / 2) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hs.1]) h1.le, (div_le_one h1).2 (by linarith [hs.2])⟩
    have := (hJn.somePath_mem t).2 _ hς
    have e3 : t₀ / 2 + (s - t₀ / 2) / (1 - t₀ / 2) * (1 - t₀ / 2) = s := by
      rw [div_mul_cancel₀ _ h1.ne']; ring
    simp only [e3] at this
    exact this
  -- Step 2: discretize `Z`
  obtain ⟨M, W, hW0, hWM, hWg, hWstep, hWedge, hWvert⟩ := exists_rook_walk hH g Z
  rw [snap_eq_self hH (hrungrid J le_rfl)] at hW0
  -- Step 3: first entry
  have hex : ∃ j, j ≤ M ∧ ∃ s ∈ Icc (0 : ℝ) (1 - t₀), dist (W j) (γ s) ≤ ρT :=
    ⟨M, le_rfl, 0, ⟨le_rfl, by linarith⟩, by rw [hWM]; linarith [dist_snap_le hH g (γ 0)]⟩
  obtain ⟨hk₀M, s₀, hs₀, hvs₀⟩ := Nat.find_spec hex
  set k₀ := Nat.find hex with hk₀
  have hbefore : ∀ j < k₀, ∀ s ∈ Icc (0 : ℝ) (1 - t₀), ρT < dist (W j) (γ s) := by
    intro j hj s hs
    by_contra hle
    push Not at hle
    exact Nat.find_min hex hj ⟨by omega, s, hs, hle⟩
  have hs₀lt : s₀ < t₀ / 2 := by
    by_contra hge
    push Not at hge
    obtain ⟨t, ht⟩ := hWvert k₀ hk₀M
    have h1 := hZfar t s₀ ⟨hge, by linarith [hs₀.2]⟩
    have h2 := dist_triangle (Z t) (W k₀) (γ s₀)
    rw [dist_comm] at ht
    linarith
  -- Step 4: the far chain (run, then `W 0, …, W k₀`)
  have hrunW : run J = W 0 := hW0.symm
  set Pf : Rd 2 → Rd 2 → Prop := fun a b => ∀ x ∈ segment ℝ a b,
      ((∃ i' < J, x ∈ segment ℝ (run i') (run (i' + 1))) ∨ ∃ q ∈ Ω, dist x q ≤ 2 * H) ∧
      (∀ s ∈ Icc (0 : ℝ) (1 - t₀), ρT - H < dist x (γ s)) ∧
      (∀ s ∈ Icc (t₀ / 2) 1, Cl - 2 * H < dist x (γ s)) with hPf
  set Rs : Rd 2 → Rd 2 → Prop := fun a b => (a = b ∨ RookAdj H a b) ∧ Pf a b with hRs
  have hrunR : ∀ j < J, Rs (run j) (run (j + 1)) := by
    intro j hj
    refine ⟨Or.inr (hrunadj j hj), fun x hx => ⟨Or.inl ⟨j, hj, hx⟩, fun s hs => ?_, fun s hs => ?_⟩⟩
    · have := hrunfar j hj x hx s ⟨hs.1, by linarith [hs.2]⟩; linarith
    · have := hrunfar j hj x hx s ⟨by linarith [hs.1], hs.2⟩; linarith
  have hWR : ∀ j < k₀, Rs (W j) (W (j + 1)) := by
    intro j hj
    refine ⟨hWstep j (by omega), fun x hx => ⟨Or.inr ?_, fun s hs => ?_, fun s hs => ?_⟩⟩
    · obtain ⟨t, ht⟩ := hWedge j (by omega) x hx
      exact ⟨Z t, hZΩ t, ht⟩
    · have h1 := dist_le_of_step hH (hWstep j (by omega)) hx
      have h2 := hbefore j hj s hs
      have h3 := dist_triangle (W j) x (γ s)
      rw [dist_comm] at h1
      linarith
    · obtain ⟨t, ht⟩ := hWedge j (by omega) x hx
      have h2 := hZfar t s hs
      have h3 := dist_triangle (Z t) x (γ s)
      rw [dist_comm] at ht
      linarith
  have hFWR := wcat_step Rs hrunW hrunR hWR
  have hFW0 : wcat run W J 0 = w := by rw [wcat_of_le (Nat.zero_le _), hrun0]
  have hFWend : wcat run W J (J + k₀) = W k₀ := by
    rw [wcat_of_ge hrunW (by omega)]; congr 1; omega
  obtain ⟨nf, F, hF0, hFn, hFrook, hFmem, hFP⟩ := exists_rookPath_of_walk_pred hH
    (by rw [hFW0]; exact hw) (fun j hj => (hFWR j hj).1) Pf (fun j hj => (hFWR j hj).2)
  -- Step 5: the near chain
  have hs₀I : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hs₀.1, by linarith [hs₀.2]⟩
  set NP : Path (W k₀) g :=
    ((Path.segment (W k₀) (γ s₀)).trans (arcBack hγc hs₀I)).trans (Path.segment (γ 0) g) with hNPdef
  have hNP : ∀ t, ∃ s ∈ Icc (0 : ℝ) (t₀ / 2), dist (NP t) (γ s) ≤ ρT := by
    intro t
    have hmem : NP t ∈ range NP := mem_range_self t
    rw [hNPdef, Path.trans_range, Path.trans_range, Path.range_segment, Path.range_segment] at hmem
    rcases hmem with (h | h) | h
    · refine ⟨s₀, ⟨hs₀.1, hs₀lt.le⟩, ?_⟩
      have := (convex_closedBall (γ s₀) ρT).segment_subset (mem_closedBall.2 hvs₀)
        (mem_closedBall_self (by linarith)) h
      exact mem_closedBall.1 this
    · obtain ⟨t', ht'⟩ := h
      rw [← ht', arcBack_apply]
      refine ⟨s₀ * (1 - (t' : ℝ)), ⟨mul_nonneg hs₀.1 (by linarith [unitInterval.le_one t']), ?_⟩,
        by rw [dist_self]; linarith⟩
      have : s₀ * (1 - (t' : ℝ)) ≤ s₀ :=
        mul_le_of_le_one_right hs₀.1 (by linarith [unitInterval.nonneg t'])
      linarith
    · refine ⟨0, ⟨le_rfl, by linarith⟩, ?_⟩
      have := (convex_closedBall (γ 0) ρT).segment_subset (mem_closedBall_self (by linarith))
        (mem_closedBall.2 hg) h
      exact mem_closedBall.1 this
  have hρU : ρT ≤ 2 * U := by linarith
  have hNPΩ : ∀ t, NP t ∈ Ω := by
    intro t
    obtain ⟨s, hs, hd⟩ := hNP t
    exact hΩγ s ⟨hs.1, by linarith [hs.2]⟩ (mem_closedBall.2 (by linarith))
  have hvgrid : OnGrid H g (W k₀) := hWg k₀ hk₀M
  obtain ⟨M', NW, hNW0, hNWM, hNWg, hNWstep, hNWedge, hNWvert⟩ := exists_rook_walk hH g NP
  rw [snap_eq_self hH hvgrid] at hNW0
  rw [snap_eq_self hH hgg] at hNWM
  set Pn : Rd 2 → Rd 2 → Prop := fun a b => ∀ x ∈ segment ℝ a b,
    ∃ s ∈ Icc (0 : ℝ) (t₀ / 2), dist x (γ s) ≤ ρT + 2 * H with hPn
  have hNWP : ∀ j < M', Pn (NW j) (NW (j + 1)) := by
    intro j hj x hx
    obtain ⟨t, ht⟩ := hNWedge j hj x hx
    obtain ⟨s, hs, hd⟩ := hNP t
    exact ⟨s, hs, by linarith [dist_triangle x (NP t) (γ s)]⟩
  obtain ⟨nn, Nn, hN0, hNn, hNrook, hNmem, hNP'⟩ := exists_rookPath_of_walk_pred hH
    (by rw [hNW0]; exact hvgrid) hNWstep Pn hNWP
  -- Step 6: first-hit surgery
  have hFN : F nf = Nn 0 := by rw [hFn, hFWend, hN0, hNW0]
  obtain ⟨i, hi, j, hj, hij, hzrook, hz1, hz2⟩ := exists_join hFrook hNrook hFN
  set z := wcat F (fun k => Nn (k + j)) i with hzdef
  set n := i + (nn - j) with hndef
  -- every vertex is `w` or of positive depth and located near the run or `Ω`
  have hdepΩ : ∀ x : Rd 2, ∀ q ∈ Ω, dist x q ≤ 2 * H → 0 < dep k σ (w k) x := by
    intro x q hq hxq
    have := dep_le_of_dist_le (k := k) hσ (w k) hxq
    linarith [hΩdep q hq]
  have hvert : ∀ m ≤ n, z m = w ∨ (0 < dep k σ (w k) (z m) ∧
      ((∃ i' ≤ J, z m = run i') ∨ ∃ q ∈ Ω, dist (z m) q ≤ 2 * H)) := by
    intro m hm
    by_cases hmi : m ≤ i
    · rw [hz1 m hmi]
      obtain ⟨j', hj', hFj'⟩ := hFmem m (by omega)
      rcases wcat_mem (M' := k₀) hrunW hj' with ⟨i', hi', he⟩ | ⟨i', hi', he⟩
      · rw [hFj', he]
        rcases Nat.eq_zero_or_pos i' with h0 | hpos
        · left; rw [h0, hrun0]
        · right
          refine ⟨?_, Or.inl ⟨i', hi', rfl⟩⟩
          rw [hrundep i' hi']
          have : (0 : ℝ) < i' := by exact_mod_cast hpos
          positivity
      · rw [hFj', he]
        right
        obtain ⟨t, ht⟩ := hWvert i' (by omega)
        exact ⟨hdepΩ _ (Z t) (hZΩ t) ht, Or.inr ⟨Z t, hZΩ t, ht⟩⟩
    · rw [hz2 m (by omega)]
      obtain ⟨j', hj', hNj'⟩ := hNmem (m - i + j) (by omega)
      rw [hNj']
      right
      obtain ⟨t, ht⟩ := hNWvert j' hj'
      exact ⟨hdepΩ _ (NP t) (hNPΩ t) ht, Or.inr ⟨NP t, hNPΩ t, ht⟩⟩
  have hz0 : z 0 = w := by rw [hz1 0 (Nat.zero_le _), hF0, hFW0]
  have hdepH : ∀ m, 1 ≤ m → m ≤ n → H ≤ dep k σ (w k) (z m) := by
    intro m hm1 hmn
    rcases hvert m hmn with h | ⟨h, -⟩
    · exfalso
      have := hzrook.inj m hmn 0 (Nat.zero_le _) (by rw [h, hz0])
      omega
    · exact le_dep_of_pos hH hw (hzrook.onGrid m hmn) hσ h
  have hzn : z n = g := by
    rw [hz2 n (by omega), show n - i + j = nn by omega, hNn, hNWM]
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hgw : g = w := by rw [← hzn, hn0, hz0]
    have hgΩ : g ∈ Ω := hΩγ 0 h0I (mem_closedBall.2 (by linarith))
    have h1 := hΩdep g hgΩ
    rw [hgw] at h1
    unfold dep at h1
    simp at h1
    linarith
  refine ⟨n, i, z, hz0, hzn, hzrook, by omega, hn1, ?_, hdepH, ?_, ?_, ?_⟩
  · -- `z 1 = run 1`
    have h1 := hzrook.adj 0 hn1
    rw [hz0] at h1
    have h2 := hrunadj 0 hJ
    rw [hrun0] at h2
    refine eq_of_rookAdj_dep hH h1 h2 hσ (hdepH 1 le_rfl hn1) ?_
    rw [hrundep 1 hJ]; simp
  · intro m hm
    rcases hvert m hm with h | ⟨-, h⟩
    · exact Or.inl ⟨0, Nat.zero_le _, by rw [h, hrun0]⟩
    · exact h
  · intro m hm x hx
    rw [hz1 m hm.le, hz1 (m + 1) hm] at hx
    exact hFP m (by omega) x hx
  · intro m hm1 hm2 x hx
    rw [hz2 m hm1, hz2 (m + 1) (by omega), show m + 1 - i + j = m - i + j + 1 by omega] at hx
    exact hNP' (m - i + j) (by omega) x hx

end LeadEF

end SmallParameterAllDim.R2.Routing
