import HigherDimLQGMetric.Sharp.W3Geom
import HigherDimLQGMetric.Shell.EpsilonChain

/-!
# Deterministic chaining of point distances (blueprint A §A4.6, steps 0–2; packet MA-3)

Source: [MC] §4.3 (point distances from crossing and connection costs); blueprint `blueprint/A.md` §A4.6.
Deterministic: `D` is a length metric on `ℝ^d`, `U` an open set.

At a point `z` and scale `ρ` the **crossing cost** `crossAt D z ρ = D(∂B(z, ρ/8), ∂B(z, ρ); A(z, ρ/16, 2ρ))` and the
**connection cost** `aroundAt D z ρ = aroundDist(D; z, 3ρ/16, 3ρ/8)` are those of HigherDimLQGMetric's multiscale
chaining lemma (`internalDiam_le_of_multiscale`) and of ConformalDimension's one-point tails
(`MetricTails.shell_cross_tail`, `MetricTails.shell_around_tail`). The **point cost** is
`ptCost D z ρ₀ = Σₙ (crossAt + aroundAt)(D; z, ρ₀ 2^{-n})`.

* `exists_descent` (one point, all scales): a near-optimal level-0 crossing path `P` around `z` has a point at
  internal distance `≤ 2 ptCost D z ρ₀ + ε` from `z` (consecutive near-optimal crossings are linked by the
  connection cost, HDM's `w3_link_nearby_across`; the linked points converge to `z`).
* `internal_le_ptCost` (two nearby points): `‖u − v‖ ≤ ρ₀/16`, `B̄(u, 2ρ₀), B̄(v, 2ρ₀) ⊆ U` ⇒
  `D(u, v; U) ≤ 3 ptCost D u ρ₀ + 3 ptCost D v ρ₀`.
* `exists_chain_bound` (connected open `U`): for `u, v ∈ U` there are `ρ₀ ∈ (0, 1]`, `N` and a finite set `F` with
  `D(u, v; U) ≤ N Σ_{z ∈ F} 3 ptCost D z ρ₀` for **every** length metric `D`.
* `setDistIn_le_mul`, `aroundDist_le_mul`, `ptCost_le_mul`: monotonicity under internal comparisons (Weyl factors).

The chaining runs through ONE point per scale (no grid, no union bound): this is what gives point distances every
moment below the sharp threshold `2Q/ξ` (blueprint A4.6), whereas diameters of sets lose an entropy factor.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Metric Filter Topology
open scoped ENNReal
open HigherDimLFPP (Rd)
open HigherDimLQGMetric (ContMetric setDistIn aroundDist ann isOpen_ann)

namespace MinkowskiContent.Moments

variable {d : ℕ}

/-- **Crossing cost** at `z`, scale `ρ`: `D(∂B(z, ρ/8), ∂B(z, ρ); A(z, ρ/16, 2ρ))`. -/
def crossAt (D : ContMetric d) (z : Rd d) (ρ : ℝ) : ℝ≥0∞ :=
  setDistIn D (ann z (ρ / 16) (2 * ρ)) (sphere z (ρ / 8)) (sphere z ρ)

/-- **Connection cost** at `z`, scale `ρ`: `aroundDist(D; z, 3ρ/16, 3ρ/8)`. -/
def aroundAt (D : ContMetric d) (z : Rd d) (ρ : ℝ) : ℝ≥0∞ :=
  aroundDist D z (3 * ρ / 16) (3 * ρ / 8)

/-- **Point cost** `T(z) = Σₙ (crossAt + aroundAt)(D; z, ρ₀ 2^{-n})`. -/
def ptCost (D : ContMetric d) (z : Rd d) (ρ₀ : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, (crossAt D z (ρ₀ / 2 ^ n) + aroundAt D z (ρ₀ / 2 ^ n))

theorem crossAt_add_aroundAt_le_ptCost (D : ContMetric d) (z : Rd d) (ρ₀ : ℝ) (n : ℕ) :
    crossAt D z (ρ₀ / 2 ^ n) + aroundAt D z (ρ₀ / 2 ^ n) ≤ ptCost D z ρ₀ :=
  ENNReal.le_tsum (f := fun n => crossAt D z (ρ₀ / 2 ^ n) + aroundAt D z (ρ₀ / 2 ^ n)) n

theorem crossAt_le_ptCost (D : ContMetric d) (z : Rd d) (ρ₀ : ℝ) (n : ℕ) :
    crossAt D z (ρ₀ / 2 ^ n) ≤ ptCost D z ρ₀ :=
  le_self_add.trans (crossAt_add_aroundAt_le_ptCost D z ρ₀ n)

theorem aroundAt_le_ptCost (D : ContMetric d) (z : Rd d) (ρ₀ : ℝ) (n : ℕ) :
    aroundAt D z (ρ₀ / 2 ^ n) ≤ ptCost D z ρ₀ :=
  le_add_self.trans (crossAt_add_aroundAt_le_ptCost D z ρ₀ n)

/-- A summable chain reaches its limit at cost at most twice the summed budget (as HDM's private `w3_chain_limit`). -/
theorem chain_limit {X : Type*} [TopologicalSpace X] (δ : X → X → ℝ≥0∞)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) (a : ℕ → X) (z : X) (hself : δ (a 0) (a 0) = 0)
    (hcont : ContinuousAt (fun p : X × X => δ p.1 p.2) (a 0, z)) (ha : Tendsto a atTop (𝓝 z))
    (B : ℕ → ℝ≥0∞) (hBfin : (∑' n, B n) ≠ ⊤) (hstep : ∀ n, δ (a n) (a (n + 1)) ≤ B n + B (n + 1)) :
    δ (a 0) z ≤ 2 * ∑' n, B n := by
  have hB0 : Tendsto B atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hBfin
  have hchain : ∀ n, δ (a 0) (a n) ≤ 2 * (∑ i ∈ Finset.range n, B i) + B n := by
    intro n
    induction n with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, hself, zero_le]
    | succ n ih =>
        calc δ (a 0) (a (n + 1)) ≤ δ (a 0) (a n) + δ (a n) (a (n + 1)) := htri _ _ _
          _ ≤ (2 * (∑ i ∈ Finset.range n, B i) + B n) + (B n + B (n + 1)) := add_le_add ih (hstep n)
          _ = 2 * (∑ i ∈ Finset.range (n + 1), B i) + B (n + 1) := by rw [Finset.sum_range_succ]; ring
  have hbound : ∀ n, δ (a 0) (a n) ≤ 2 * (∑' i, B i) + B n := fun n =>
    (hchain n).trans (add_le_add (mul_le_mul_of_nonneg_left (ENNReal.sum_le_tsum _) (by norm_num)) le_rfl)
  have hlimδ : Tendsto (fun n => δ (a 0) (a n)) atTop (𝓝 (δ (a 0) z)) :=
    hcont.tendsto.comp (tendsto_const_nhds.prodMk_nhds ha)
  have hlimB : Tendsto (fun n => 2 * (∑' i, B i) + B n) atTop (𝓝 (2 * ∑' i, B i)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := 2 * ∑' i, B i)).add hB0
  exact le_of_tendsto_of_tendsto hlimδ hlimB (Eventually.of_forall hbound)

theorem ann_subset_closedBall {z : Rd d} {a b : ℝ} : ann z a b ⊆ closedBall z b := fun x hx => by
  rw [mem_closedBall, dist_eq_norm]; exact hx.2.le

/-- **One-point descent.** For a length metric `D`, `B̄(z, 2ρ₀) ⊆ U` and `ptCost D z ρ₀ < ∞`: there is a level-0
near-optimal crossing path `P` (from `∂B(z, ρ₀/8)` to `∂B(z, ρ₀)` in `A(z, ρ₀/16, 2ρ₀)`, of length
`≤ crossAt D z ρ₀ + ε`) with a point at `D(·,·;U)`-distance `≤ 2 ptCost D z ρ₀ + ε` from `z`. -/
theorem exists_descent (D : ContMetric d) (hD : D.IsLength) {U : Set (Rd d)} (hU : IsOpen U) {z : Rd d}
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hball : closedBall z (2 * ρ₀) ⊆ U) (hfin : ptCost D z ρ₀ ≠ ⊤) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ P : ℝ → Rd d, ContinuousOn P (Icc 0 1) ∧ P 0 ∈ sphere z (ρ₀ / 8) ∧ P 1 ∈ sphere z ρ₀ ∧
      MapsTo P (Icc 0 1) (ann z (ρ₀ / 16) (2 * ρ₀)) ∧ D.len P 0 1 ≤ crossAt D z ρ₀ + ENNReal.ofReal ε ∧
      ∃ s ∈ Icc (0 : ℝ) 1, D.internal U (P s) z ≤ 2 * ptCost D z ρ₀ + ENNReal.ofReal ε := by
  classical
  set ρ : ℕ → ℝ := fun n => ρ₀ / 2 ^ n with hρdef
  have hρpos : ∀ n, 0 < ρ n := fun n => by positivity
  have hρsucc : ∀ n, ρ (n + 1) = ρ n / 2 := fun n => by simp only [hρdef, pow_succ]; ring
  have hρ0 : ρ 0 = ρ₀ := by simp only [hρdef, pow_zero, div_one]
  have hρle : ∀ n, ρ n ≤ ρ₀ := fun n => div_le_self hρ₀.le (one_le_pow₀ (by norm_num))
  have hc : ∀ n, crossAt D z (ρ n) ≠ ⊤ := fun n => ne_top_of_le_ne_top hfin (crossAt_le_ptCost D z ρ₀ n)
  have ha : ∀ n, aroundAt D z (ρ n) ≠ ⊤ := fun n => ne_top_of_le_ne_top hfin (aroundAt_le_ptCost D z ρ₀ n)
  set η : ℕ → ℝ := fun n => ε / 8 * (1 / 2) ^ n with hηdef
  have hη : ∀ n, 0 < η n := fun n => by positivity
  have hballn : ∀ n, closedBall z (2 * ρ n) ⊆ U := fun n =>
    (closedBall_subset_closedBall (by linarith [hρle n])).trans hball
  have hannU : ∀ n, ann z (ρ n / 16) (2 * ρ n) ⊆ U := fun n => ann_subset_closedBall.trans (hballn n)
  -- near-optimal crossing paths at every scale
  have hpath : ∀ n, ∃ P : ℝ → Rd d, ContinuousOn P (Icc 0 1) ∧ P 0 ∈ sphere z (ρ n / 8) ∧
      P 1 ∈ sphere z (ρ n) ∧ MapsTo P (Icc 0 1) (ann z (ρ n / 16) (2 * ρ n)) ∧
      D.len P 0 1 ≤ crossAt D z (ρ n) + ENNReal.ofReal (η n) := fun n => by
    have hle : setDistIn D (ann z (ρ n / 16) (2 * ρ n)) (sphere z (ρ n / 8)) (sphere z (ρ n)) ≤
        ENNReal.ofReal (crossAt D z (ρ n)).toReal := by
      rw [ENNReal.ofReal_toReal (hc n)]; rfl
    obtain ⟨P, hPc, hP0, hP1, hPV, hPL⟩ := HigherDimLQGMetric.w3_short_across_path D (hη n) hle
    exact ⟨P, hPc, hP0, hP1, hPV, by rwa [ENNReal.ofReal_toReal (hc n)] at hPL⟩
  choose p hpc hp0 hp1 hpV hpL using hpath
  -- links between consecutive scales
  have hlink : ∀ n, ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      D.internal U (p n s) (p (n + 1) t) ≤ aroundAt D z (ρ n) + ENNReal.ofReal (η n) := fun n => by
    have har : aroundDist D z (3 * ρ n / 16) (3 * ρ n / 8) ≤ ENNReal.ofReal (aroundAt D z (ρ n)).toReal := by
      rw [ENNReal.ofReal_toReal (ha n)]; rfl
    have h := HigherDimLQGMetric.w3_link_nearby_across D (hρpos n) (hη n)
      (show ρ n / 2 ≤ ρ (n + 1) by rw [hρsucc]) (show ρ (n + 1) ≤ ρ n by rw [hρsucc]; linarith [hρpos n])
      (show ‖z - z‖ ≤ ρ n / 16 by rw [sub_self, norm_zero]; linarith [hρpos n]) (hballn n) har
      (hpc n) (hpc (n + 1)) (hp0 n) (hp1 n) (hp0 (n + 1)) (hp1 (n + 1))
    rwa [ENNReal.ofReal_toReal (ha n)] at h
  choose s hs t ht hst using hlink
  set x : ℕ → Rd d := fun n => p n (s n) with hxdef
  set B : ℕ → ℝ≥0∞ := fun n => crossAt D z (ρ n) + aroundAt D z (ρ n) + ENNReal.ofReal (η n) with hBdef
  have hxU : ∀ n, x n ∈ U := fun n => hannU n (hpV n (hs n))
  have hstep : ∀ n, D.internal U (x n) (x (n + 1)) ≤ B n + B (n + 1) := fun n => by
    have htail : D.internal U (p (n + 1) (t n)) (x (n + 1)) ≤
        crossAt D z (ρ (n + 1)) + ENNReal.ofReal (η (n + 1)) :=
      (HigherDimLQGMetric.w3_internal_le_path_len D (hpc (n + 1))
        (fun u hu => hannU (n + 1) (hpV (n + 1) hu)) (ht n) (hs (n + 1))).trans (hpL (n + 1))
    calc D.internal U (x n) (x (n + 1))
        ≤ D.internal U (x n) (p (n + 1) (t n)) + D.internal U (p (n + 1) (t n)) (x (n + 1)) :=
          D.internal_triangle U _ _ _
      _ ≤ (aroundAt D z (ρ n) + ENNReal.ofReal (η n)) +
            (crossAt D z (ρ (n + 1)) + ENNReal.ofReal (η (n + 1))) := add_le_add (hst n) htail
      _ ≤ B n + B (n + 1) := by
          show _ ≤ (crossAt D z (ρ n) + aroundAt D z (ρ n) + ENNReal.ofReal (η n)) +
            (crossAt D z (ρ (n + 1)) + aroundAt D z (ρ (n + 1)) + ENNReal.ofReal (η (n + 1)))
          refine add_le_add ?_ ?_
          · rw [add_assoc]; exact le_add_self
          · exact add_le_add (le_self_add : crossAt D z (ρ (n + 1)) ≤
              crossAt D z (ρ (n + 1)) + aroundAt D z (ρ (n + 1))) le_rfl
  -- the linked points converge to `z`
  have hρlim : Tendsto ρ atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul ρ₀
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    simp only [hρdef]
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hxlim : Tendsto x atTop (𝓝 z) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
      (by simpa only [mul_zero] using hρlim.const_mul 2))
    rw [dist_eq_norm]
    exact (hpV n (hs n)).2.le
  have hcont : ContinuousAt (fun q : Rd d × Rd d => D.internal U q.1 q.2) (x 0, z) :=
    ((D.continuousOn_internal hD hU) (x 0, z) ⟨hxU 0, hball (mem_closedBall_self (by linarith))⟩).continuousAt
      ((hU.prod hU).mem_nhds ⟨hxU 0, hball (mem_closedBall_self (by linarith))⟩)
  have hηsum : ∑' n, ENNReal.ofReal (η n) = ENNReal.ofReal (ε / 4) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (hη n).le) ((summable_geometric_two).mul_left _), hηdef,
      tsum_mul_left, tsum_geometric_two]
    congr 1; ring
  have hBsum : ∑' n, B n = ptCost D z ρ₀ + ENNReal.ofReal (ε / 4) := by
    rw [hBdef, ENNReal.tsum_add, hηsum]; rfl
  have hBfin : ∑' n, B n ≠ ⊤ := by
    rw [hBsum]; exact ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩
  have hlim := chain_limit (fun a b => D.internal U a b) (D.internal_triangle U) x z
    (D.internal_self (hxU 0)) hcont hxlim B hBfin hstep
  refine ⟨p 0, hpc 0, by simpa only [hρ0] using hp0 0, by simpa only [hρ0] using hp1 0,
    by simpa only [hρ0] using hpV 0, ?_, s 0, hs 0, ?_⟩
  · calc D.len (p 0) 0 1 ≤ crossAt D z (ρ 0) + ENNReal.ofReal (η 0) := hpL 0
      _ ≤ crossAt D z ρ₀ + ENNReal.ofReal ε := by
          rw [hρ0]
          gcongr
          simp only [hηdef, pow_zero, mul_one]
          linarith
  · calc D.internal U (p 0 (s 0)) z ≤ 2 * ∑' n, B n := hlim
      _ = 2 * ptCost D z ρ₀ + 2 * ENNReal.ofReal (ε / 4) := by rw [hBsum, mul_add]
      _ ≤ 2 * ptCost D z ρ₀ + ENNReal.ofReal ε := by
          gcongr
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Two nearby points.** For a length metric `D`, `‖u − v‖ ≤ ρ₀/16` and `B̄(u, 2ρ₀), B̄(v, 2ρ₀) ⊆ U`:
`D(u, v; U) ≤ 3 ptCost D u ρ₀ + 3 ptCost D v ρ₀`. -/
theorem internal_le_ptCost (D : ContMetric d) (hD : D.IsLength) {U : Set (Rd d)} (hU : IsOpen U)
    {u v : Rd d} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (huv : ‖u - v‖ ≤ ρ₀ / 16) (hu : closedBall u (2 * ρ₀) ⊆ U)
    (hv : closedBall v (2 * ρ₀) ⊆ U) :
    D.internal U u v ≤ 3 * ptCost D u ρ₀ + 3 * ptCost D v ρ₀ := by
  rcases eq_or_ne (ptCost D u ρ₀) ⊤ with hu' | hu'
  · rw [hu', ENNReal.mul_top (by norm_num), top_add]; exact le_top
  rcases eq_or_ne (ptCost D v ρ₀) ⊤ with hv' | hv'
  · rw [hv', ENNReal.mul_top (by norm_num), add_top]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set e : ℝ := (ε : ℝ) / 5 with hedef
  have he : 0 < e := by positivity
  obtain ⟨Pu, hPuc, hPu0, hPu1, hPuV, hPuL, su, hsu, hdu⟩ := exists_descent D hD hU hρ₀ hu hu' he
  obtain ⟨Pv, hPvc, hPv0, hPv1, hPvV, hPvL, sv, hsv, hdv⟩ := exists_descent D hD hU hρ₀ hv hv' he
  have h0 : ρ₀ / 2 ^ 0 = ρ₀ := by rw [pow_zero, div_one]
  have hcu : crossAt D u ρ₀ + aroundAt D u ρ₀ ≤ ptCost D u ρ₀ := by
    simpa only [h0] using crossAt_add_aroundAt_le_ptCost D u ρ₀ 0
  have hcv : crossAt D v ρ₀ ≤ ptCost D v ρ₀ := by simpa only [h0] using crossAt_le_ptCost D v ρ₀ 0
  have ha0 : aroundAt D u ρ₀ ≠ ⊤ := ne_top_of_le_ne_top hu' (le_add_self.trans hcu)
  have har : aroundDist D u (3 * ρ₀ / 16) (3 * ρ₀ / 8) ≤ ENNReal.ofReal (aroundAt D u ρ₀).toReal := by
    rw [ENNReal.ofReal_toReal ha0]; rfl
  obtain ⟨σ, hσ, τ, hτ, hστ⟩ := HigherDimLQGMetric.w3_link_nearby_across D hρ₀ he (by linarith) le_rfl huv hu
    har hPuc hPvc hPu0 hPu1 hPv0 hPv1
  rw [ENNReal.ofReal_toReal ha0] at hστ
  have hPuU : MapsTo Pu (Icc 0 1) U := fun x hx => hu (ann_subset_closedBall (hPuV hx))
  have hPvU : MapsTo Pv (Icc 0 1) U := fun x hx => hv (ann_subset_closedBall (hPvV hx))
  have h1 : D.internal U u (Pu su) ≤ 2 * ptCost D u ρ₀ + ENNReal.ofReal e := by rw [D.internal_comm]; exact hdu
  have h2 : D.internal U (Pu su) (Pu σ) ≤ crossAt D u ρ₀ + ENNReal.ofReal e :=
    (HigherDimLQGMetric.w3_internal_le_path_len D hPuc hPuU hsu hσ).trans hPuL
  have h4 : D.internal U (Pv τ) (Pv sv) ≤ crossAt D v ρ₀ + ENNReal.ofReal e :=
    (HigherDimLQGMetric.w3_internal_le_path_len D hPvc hPvU hτ hsv).trans hPvL
  have h5 : D.internal U (Pv sv) v ≤ 2 * ptCost D v ρ₀ + ENNReal.ofReal e := hdv
  have h5e : 5 * ENNReal.ofReal e = (ε : ℝ≥0∞) := by
    rw [show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by simp, ← ENNReal.ofReal_mul (by norm_num), hedef,
      show (5 : ℝ) * ((ε : ℝ) / 5) = ε by ring, ENNReal.ofReal_coe_nnreal]
  calc D.internal U u v
      ≤ D.internal U u (Pu su) + D.internal U (Pu su) (Pu σ) + D.internal U (Pu σ) (Pv τ) +
          D.internal U (Pv τ) (Pv sv) + D.internal U (Pv sv) v := by
        refine (D.internal_triangle U u (Pv sv) v).trans (add_le_add ?_ le_rfl)
        refine (D.internal_triangle U u (Pv τ) (Pv sv)).trans (add_le_add ?_ le_rfl)
        refine (D.internal_triangle U u (Pu σ) (Pv τ)).trans (add_le_add ?_ le_rfl)
        exact D.internal_triangle U u (Pu su) (Pu σ)
    _ ≤ (2 * ptCost D u ρ₀ + ENNReal.ofReal e) + (crossAt D u ρ₀ + ENNReal.ofReal e) +
          (aroundAt D u ρ₀ + ENNReal.ofReal e) + (crossAt D v ρ₀ + ENNReal.ofReal e) +
          (2 * ptCost D v ρ₀ + ENNReal.ofReal e) := by gcongr
    _ = 2 * ptCost D u ρ₀ + (crossAt D u ρ₀ + aroundAt D u ρ₀) + crossAt D v ρ₀ + 2 * ptCost D v ρ₀ +
          5 * ENNReal.ofReal e := by ring
    _ ≤ 2 * ptCost D u ρ₀ + ptCost D u ρ₀ + ptCost D v ρ₀ + 2 * ptCost D v ρ₀ + 5 * ENNReal.ofReal e := by
        gcongr
    _ = 3 * ptCost D u ρ₀ + 3 * ptCost D v ρ₀ + ε := by rw [h5e]; ring

/-- Chaining along a finite `ρ₀/16`-chain of points whose `2ρ₀`-balls lie in `U`. -/
theorem chain_bound_of_reflTransGen {U K : Set (Rd d)} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hU : IsOpen U)
    (hballK : ∀ w ∈ K, closedBall w (2 * ρ₀) ⊆ U) {u v : Rd d} (hu : u ∈ U)
    (hchain : Relation.ReflTransGen (fun a b : Rd d => a ∈ K ∧ b ∈ K ∧ dist a b < ρ₀ / 16) u v) :
    ∃ (N : ℕ) (F : Finset (Rd d)), ∀ D : ContMetric d, D.IsLength →
      D.internal U u v ≤ N * ∑ z ∈ F, 3 * ptCost D z ρ₀ := by
  classical
  induction hchain with
  | refl => exact ⟨0, ∅, fun D _ => by rw [D.internal_self hu]; exact zero_le⟩
  | @tail w z _ hwz ih =>
      obtain ⟨N, F, hNF⟩ := ih
      refine ⟨N + 2, F ∪ {w, z}, fun D hD => ?_⟩
      have hwzle : ‖w - z‖ ≤ ρ₀ / 16 := by rw [← dist_eq_norm]; exact hwz.2.2.le
      have h2 := internal_le_ptCost D hD hU hρ₀ hwzle (hballK w hwz.1) (hballK z hwz.2.1)
      have hF : ∑ y ∈ F, 3 * ptCost D y ρ₀ ≤ ∑ y ∈ F ∪ {w, z}, 3 * ptCost D y ρ₀ :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
      have hw : 3 * ptCost D w ρ₀ ≤ ∑ y ∈ F ∪ {w, z}, 3 * ptCost D y ρ₀ :=
        Finset.single_le_sum (f := fun y => 3 * ptCost D y ρ₀) (fun _ _ => zero_le) (by simp)
      have hz : 3 * ptCost D z ρ₀ ≤ ∑ y ∈ F ∪ {w, z}, 3 * ptCost D y ρ₀ :=
        Finset.single_le_sum (f := fun y => 3 * ptCost D y ρ₀) (fun _ _ => zero_le) (by simp)
      calc D.internal U u z ≤ D.internal U u w + D.internal U w z := D.internal_triangle U _ _ _
        _ ≤ N * ∑ y ∈ F, 3 * ptCost D y ρ₀ + (3 * ptCost D w ρ₀ + 3 * ptCost D z ρ₀) :=
          add_le_add (hNF D hD) h2
        _ ≤ N * ∑ y ∈ F ∪ {w, z}, 3 * ptCost D y ρ₀ +
            (∑ y ∈ F ∪ {w, z}, 3 * ptCost D y ρ₀ + ∑ y ∈ F ∪ {w, z}, 3 * ptCost D y ρ₀) := by
          gcongr
        _ = ((N + 2 : ℕ) : ℝ≥0∞) * ∑ y ∈ F ∪ {w, z}, 3 * ptCost D y ρ₀ := by push_cast; ring

/-- **Chaining in a connected open set.** For `u, v` in a connected open `U` there are `ρ₀ ∈ (0, 1]`, `N` and a finite
set `F` such that `D(u, v; U) ≤ N Σ_{z ∈ F} 3 ptCost D z ρ₀` for every length metric `D`. -/
theorem exists_chain_bound {U : Set (Rd d)} (hU : IsOpen U) (hUc : IsConnected U) {u v : Rd d} (hu : u ∈ U)
    (hv : v ∈ U) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∃ (N : ℕ) (F : Finset (Rd d)), ∀ D : ContMetric d, D.IsLength →
      D.internal U u v ≤ N * ∑ z ∈ F, 3 * ptCost D z ρ₀ := by
  obtain ⟨γ, hγ⟩ := ((hU.isConnected_iff_isPathConnected.1 hUc).joinedIn u hu v hv)
  have hK : IsCompact (range γ) := isCompact_range γ.continuous
  have hKc : IsConnected (range γ) := isConnected_range γ.continuous
  have hKU : range γ ⊆ U := by rintro _ ⟨t, rfl⟩; exact hγ t
  have huK : u ∈ range γ := ⟨0, γ.source⟩
  have hvK : v ∈ range γ := ⟨1, γ.target⟩
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hU hKU
  have hρ₀ : 0 < min 1 (δ / 4) := lt_min one_pos (by positivity)
  have hballK : ∀ w ∈ range γ, closedBall w (2 * min 1 (δ / 4)) ⊆ U := fun w hw y hy => by
    refine hδU (mem_thickening_iff.2 ⟨w, hw, ?_⟩)
    have h1 : dist y w ≤ 2 * min 1 (δ / 4) := hy
    have h2 : min 1 (δ / 4) ≤ δ / 4 := min_le_right _ _
    linarith
  exact ⟨min 1 (δ / 4), hρ₀, min_le_left _ _, chain_bound_of_reflTransGen hρ₀ hU hballK hu
    (HigherDimLQGMetric.connected_epsilon_chain hKc (show 0 < min 1 (δ / 4) / 16 by positivity) huK hvK)⟩

/-! ## Monotonicity under internal comparisons -/

theorem setDistIn_le_mul {D₁ D₂ : ContMetric d} {V A B : Set (Rd d)} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (h : ∀ x y, D₁.internal V x y ≤ c * D₂.internal V x y) :
    setDistIn D₁ V A B ≤ c * setDistIn D₂ V A B := by
  unfold setDistIn
  simp only [ENNReal.mul_iInf_of_ne hc0 hc]
  exact iInf₂_mono fun x _ => iInf₂_mono fun y _ => h x y

theorem aroundDist_le_mul {D₁ D₂ : ContMetric d} {z : Rd d} {a b : ℝ} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (h : ∀ x y, D₁.internal (ann z a b) x y ≤ c * D₂.internal (ann z a b) x y) :
    aroundDist D₁ z a b ≤ c * aroundDist D₂ z a b := by
  unfold aroundDist
  simp only [ENNReal.mul_iSup, ENNReal.mul_iInf_of_ne hc0 hc]
  exact iSup₂_mono fun _ _ => iSup₂_mono fun _ _ => iInf₂_mono fun _ _ => iInf₂_mono fun _ _ => h _ _

/-- **Weyl factors pass to point costs**: an internal comparison `D₁^V ≤ c D₂^V` on every open `V ⊆ B(z, 2ρ₀)` gives
`ptCost D₁ z ρ₀ ≤ c ptCost D₂ z ρ₀`. -/
theorem ptCost_le_mul {D₁ D₂ : ContMetric d} {z : Rd d} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : c ≠ ⊤) (h : ∀ V : Set (Rd d), IsOpen V → V ⊆ ball z (2 * ρ₀) →
      ∀ x y, D₁.internal V x y ≤ c * D₂.internal V x y) :
    ptCost D₁ z ρ₀ ≤ c * ptCost D₂ z ρ₀ := by
  unfold ptCost
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hρn : 0 < ρ₀ / 2 ^ n := by positivity
  have hρle : ρ₀ / 2 ^ n ≤ ρ₀ := div_le_self hρ₀.le (one_le_pow₀ (by norm_num))
  have hsub : ∀ {a b : ℝ}, b ≤ 2 * ρ₀ → b < 2 * ρ₀ ∨ b ≤ 2 * (ρ₀ / 2 ^ n) → ann z a b ⊆ ball z (2 * ρ₀) := by
    intro a b hb _ x hx
    rw [mem_ball, dist_eq_norm]
    rcases lt_or_eq_of_le hb with hb' | hb'
    · exact hx.2.trans hb'
    · exact hb' ▸ hx.2
  rw [mul_add]
  refine add_le_add ?_ ?_
  · exact setDistIn_le_mul hc0 hc (h _ (isOpen_ann _ _ _) (hsub (by linarith) (Or.inr le_rfl)))
  · exact aroundDist_le_mul hc0 hc (h _ (isOpen_ann _ _ _) (hsub (by linarith) (Or.inl (by linarith))))

end MinkowskiContent.Moments
