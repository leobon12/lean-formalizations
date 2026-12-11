import ConformalDimension.Graph.Params

/-!
# Nets, parents, neighbours and ancestors (blueprint A §A8.2 Node A8.NET; packet PA-34)

For `D : ContMetric d` and scales `r_j = R₀ α^j` (`Hull.rScale`):

* `NetSystem D α ζ η R₀`: for every level `j ∈ ℤ` a set `A j ⊆ ℝ^d` which is `r_j`-separated (`D(x, y) > r_j` for distinct
  points) and `r_j`-covering (every point within `D`-distance `≤ r_j` of `A j`); such systems exist
  (`NetSystem.nonempty`: maximal separated sets, Zorn); each `A j` meets every closed `D`-ball in a finite set and is
  countable (`finite_inter_closedBall`, `countable`, under `[ProperSpace D.Space]`). The parameters `ζ η` do not enter
  the nets: they are carried in the type for the weights of `Graph.NetWeights`.
* vertices `Vtx N` (a level `lev` and a centre `pt ∈ A lev`), parents `v.par` (a chosen point of `A (lev − 1)` within
  `r_{lev−1}`), ancestors `v.anc k` (`k ≤ lev`), neighbours `v.Adj w` (same level, `D(x_v, x_w) < 8 r_{lev}`);
* **(N1)** `D(x_v, x_{anc_k v}) ≤ (r_k − r_{lev v})/(1 − α) ≤ 2 r_k` (`metric_anc_le`, `metric_anc_le_two`);
* **(N2)** same level and `D(x_v, x_{v'}) < 24 r_j` ⇒ `p(v) ∼ p(v')` (`adj_par_of_lt`); hence `v ∼ w ⇒ anc_k v ∼ anc_k w`
  (`Adj.anc`), the set `{k : anc_k v ∼ anc_k w}` is a down-set, it is nonempty (`exists_adj_anc`), and
  `kLev v w = max{k ≤ min(lev v, lev w) : anc_k v ∼ anc_k w}` (blueprint A §A8.3 `k(v, w)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set

namespace ConformalDimension.Graph

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull

variable {d : ℕ}

/-- **A8.NET** A system of nets: for every level `j ∈ ℤ`, a set `A j` that is `r_j`-separated (`D(x, y) > r_j` for
distinct points) and `r_j`-covering (every point is within `D`-distance `≤ r_j` of `A j`), `r_j = R₀ α^j`.
The parameters `ζ η` do not enter; they are carried for the weights built on the nets. -/
structure NetSystem (D : ContMetric d) (α ζ η R₀ : ℝ) where
  /-- The net of level `j`. -/
  A : ℤ → Set (Rd d)
  sep : ∀ j, ∀ x ∈ A j, ∀ y ∈ A j, x ≠ y → rScale α R₀ j < D.1 (x, y)
  cover : ∀ j (x : Rd d), ∃ y ∈ A j, D.1 (x, y) ≤ rScale α R₀ j

/-- A maximal `r`-separated set is `r`-covering (Zorn). -/
theorem exists_separated_covering (D : ContMetric d) {r : ℝ} (hr : 0 ≤ r) :
    ∃ A : Set (Rd d), (∀ x ∈ A, ∀ y ∈ A, x ≠ y → r < D.1 (x, y)) ∧ ∀ x, ∃ y ∈ A, D.1 (x, y) ≤ r := by
  let S : Set (Set (Rd d)) := {A | ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r < D.1 (x, y)}
  have hS : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc _
    refine ⟨⋃₀ c, ?_, fun s hs => subset_sUnion_of_mem hs⟩
    intro x hx y hy hxy
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨t, ht, hyt⟩ := hy
    rcases hc.total hs ht with hst | hts
    · exact hcS ht x (hst hxs) y hyt hxy
    · exact hcS hs x hxs y (hts hyt) hxy
  obtain ⟨m, -, hm⟩ := zorn_subset_nonempty S hS ∅ (by simp [S])
  refine ⟨m, hm.prop, fun x => ?_⟩
  by_contra hcon
  push Not at hcon
  have hins : insert x m ∈ S := by
    intro a ha b hb hab
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact hcon b hb
    · rw [D.apply_comm]
      exact hcon a ha
    · exact hm.prop a ha b hb hab
  have hx : x ∈ m := hm.2 hins (subset_insert x m) (mem_insert x m)
  have h := hcon x hx
  rw [D.apply_self] at h
  linarith

namespace NetSystem

variable {D : ContMetric d} {α ζ η R₀ : ℝ}

/-- **A8.NET** Net systems exist (maximal `r_j`-separated sets, `α > 0`, `R₀ ≥ 0`). -/
theorem nonempty (D : ContMetric d) {α R₀ : ℝ} (ζ η : ℝ) (hα : 0 < α) (hR₀ : 0 ≤ R₀) :
    Nonempty (NetSystem D α ζ η R₀) := by
  have h : ∀ j : ℤ, ∃ A : Set (Rd d), (∀ x ∈ A, ∀ y ∈ A, x ≠ y → rScale α R₀ j < D.1 (x, y)) ∧
      ∀ x, ∃ y ∈ A, D.1 (x, y) ≤ rScale α R₀ j :=
    fun j => exists_separated_covering D (mul_nonneg hR₀ (Real.rpow_nonneg hα.le _))
  choose A hsep hcov using h
  exact ⟨⟨A, hsep, hcov⟩⟩

/-- A fixed choice of a net system (maximal separated sets; `α > 0`, `R₀ ≥ 0`). -/
def some (D : ContMetric d) {α R₀ : ℝ} (ζ η : ℝ) (hα : 0 < α) (hR₀ : 0 ≤ R₀) : NetSystem D α ζ η R₀ :=
  Classical.choice (NetSystem.nonempty D ζ η hα hR₀)

variable (N : NetSystem D α ζ η R₀)

/-- **Local finiteness**: a net meets every closed `D`-ball in a finite set. -/
theorem finite_inter_closedBall [ProperSpace D.Space] {j : ℤ} (hr : 0 < rScale α R₀ j) (y : Rd d) (ρ : ℝ) :
    {x | x ∈ N.A j ∧ D.1 (y, x) ≤ ρ}.Finite := by
  have hK : IsCompact (Metric.closedBall (D.pt y) ρ) := isCompact_closedBall _ _
  have : Nonempty D.Space := ⟨D.pt y⟩
  obtain ⟨t, htf, hcov⟩ := Metric.totallyBounded_iff.1 hK.totallyBounded (rScale α R₀ j / 2) (by linarith)
  have hmem : ∀ x : Rd d, x ∈ N.A j ∧ D.1 (y, x) ≤ ρ → ∃ z ∈ t, dist (D.pt x) z < rScale α R₀ j / 2 := by
    intro x hx
    have hxK : D.pt x ∈ Metric.closedBall (D.pt y) ρ := by
      rw [Metric.mem_closedBall, ContMetric.dist_pt, D.apply_comm]
      exact hx.2
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcov hxK)
    exact ⟨z, hz, hxz⟩
  choose! f hft hfd using hmem
  refine Set.Finite.of_finite_image (f := f) (htf.subset ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hft x hx
  · intro x₁ hx₁ x₂ hx₂ heq
    by_contra hne
    have h1 := N.sep j x₁ hx₁.1 x₂ hx₂.1 hne
    have h2 : dist (D.pt x₁) (D.pt x₂) ≤ dist (D.pt x₁) (f x₁) + dist (f x₂) (D.pt x₂) := by
      rw [heq]
      exact dist_triangle _ _ _
    rw [ContMetric.dist_pt, dist_comm (f x₂)] at h2
    linarith [hfd x₁ hx₁, hfd x₂ hx₂]

/-- Each net is countable. -/
theorem countable [ProperSpace D.Space] {j : ℤ} (hr : 0 < rScale α R₀ j) : (N.A j).Countable := by
  have hsub : N.A j ⊆ ⋃ n : ℕ, {x | x ∈ N.A j ∧ D.1 (0, x) ≤ n} := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_ge (D.1 (0, x))
    exact mem_iUnion.2 ⟨n, hx, hn⟩
  exact (countable_iUnion fun n : ℕ => (N.finite_inter_closedBall hr 0 (n : ℝ)).countable).mono hsub

/-- The chosen parent point: a point of `A (j − 1)` within `D`-distance `r_{j−1}` of `x`. -/
def parPt (j : ℤ) (x : Rd d) : Rd d := Classical.choose (N.cover (j - 1) x)

theorem parPt_mem (j : ℤ) (x : Rd d) : N.parPt j x ∈ N.A (j - 1) :=
  (Classical.choose_spec (N.cover (j - 1) x)).1

theorem metric_parPt_le (j : ℤ) (x : Rd d) : D.1 (x, N.parPt j x) ≤ rScale α R₀ (j - 1) :=
  (Classical.choose_spec (N.cover (j - 1) x)).2

end NetSystem

variable {D : ContMetric d} {α ζ η R₀ : ℝ}

/-- A vertex of the graph: a level `lev ∈ ℤ` and a centre `pt ∈ A lev`. -/
@[ext] structure Vtx (N : NetSystem D α ζ η R₀) where
  lev : ℤ
  pt : Rd d
  mem : pt ∈ N.A lev

namespace Vtx

variable {N : NetSystem D α ζ η R₀}

/-- The parent `p(v)`: level `lev v − 1`, centre `N.parPt (lev v) (x_v)`. -/
def par (v : Vtx N) : Vtx N := ⟨v.lev - 1, N.parPt v.lev v.pt, N.parPt_mem v.lev v.pt⟩

@[simp] theorem lev_par (v : Vtx N) : v.par.lev = v.lev - 1 := rfl

@[simp] theorem pt_par (v : Vtx N) : v.par.pt = N.parPt v.lev v.pt := rfl

theorem metric_par_le (v : Vtx N) : D.1 (v.pt, v.par.pt) ≤ rScale α R₀ (v.lev - 1) :=
  N.metric_parPt_le _ _

theorem par_ne (v : Vtx N) : v.par ≠ v := fun h => by
  have := congrArg Vtx.lev h
  simp at this

/-- Neighbours `v ∼ w`: same level `j` and `D(x_v, x_w) < 8 r_j`. -/
def Adj (v w : Vtx N) : Prop := v.lev = w.lev ∧ D.1 (v.pt, w.pt) < 8 * rScale α R₀ v.lev

theorem Adj.symm {v w : Vtx N} (h : v.Adj w) : w.Adj v :=
  ⟨h.1.symm, by rw [D.apply_comm, ← h.1]; exact h.2⟩

theorem Adj.lev_eq {v w : Vtx N} (h : v.Adj w) : v.lev = w.lev := h.1

theorem adj_refl (hα : 0 < α) (hR₀ : 0 < R₀) (v : Vtx N) : v.Adj v :=
  ⟨rfl, by rw [D.apply_self]; have := rScale_pos hα hR₀ v.lev; linarith⟩

/-! ### Iterated parents and ancestors -/

theorem lev_iterate_par (n : ℕ) (v : Vtx N) : (Vtx.par^[n] v).lev = v.lev - n := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, lev_par]
    push_cast
    ring

/-- The ancestor `anc_k v` (meaningful for `k ≤ lev v`): `lev v − k` parent steps. -/
def anc (k : ℤ) (v : Vtx N) : Vtx N := Vtx.par^[(v.lev - k).toNat] v

theorem lev_anc {k : ℤ} {v : Vtx N} (h : k ≤ v.lev) : (v.anc k).lev = k := by
  rw [anc, lev_iterate_par, Int.toNat_of_nonneg (by omega)]
  ring

@[simp] theorem anc_self (v : Vtx N) : v.anc v.lev = v := by
  simp [anc]

theorem anc_par {k : ℤ} {v : Vtx N} (h : k ≤ v.lev - 1) : v.par.anc k = v.anc k := by
  simp only [anc, lev_par]
  rw [← Function.iterate_succ_apply]
  congr 1
  omega

theorem anc_lev_sub_one (v : Vtx N) : v.anc (v.lev - 1) = v.par := by
  simp only [anc, show (v.lev - (v.lev - 1)).toNat = 1 by omega, Function.iterate_one]

theorem anc_anc {i k : ℤ} {v : Vtx N} (hik : i ≤ k) (hk : k ≤ v.lev) : (v.anc k).anc i = v.anc i := by
  simp only [anc]
  rw [lev_iterate_par, ← Function.iterate_add_apply]
  congr 1
  omega

theorem par_anc {k : ℤ} {v : Vtx N} (h : k + 1 ≤ v.lev) : (v.anc (k + 1)).par = v.anc k := by
  simp only [anc]
  rw [← Function.iterate_succ_apply' Vtx.par]
  congr 1
  omega

/-! ### (N1) and (N2) -/

/-- **(N1)**, iterate form: `D(x_v, x_{p^n v}) ≤ (r_{lev v − n} − r_{lev v})/(1 − α)`. -/
theorem metric_iterate_par_le (hP : ParamsA α ζ η) (n : ℕ) (v : Vtx N) :
    D.1 (v.pt, (Vtx.par^[n] v).pt) ≤ (rScale α R₀ (v.lev - n) - rScale α R₀ v.lev) / (1 - α) := by
  have h1α : 0 < 1 - α := by linarith [hP.alpha_lt_one]
  induction n generalizing v with
  | zero => simp [D.apply_self]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hp := ih v.par
    have he : v.par.lev - (n : ℤ) = v.lev - ((n + 1 : ℕ) : ℤ) := by
      simp only [lev_par]
      push_cast
      ring
    rw [he] at hp
    have htri := D.apply_triangle v.pt v.par.pt (Vtx.par^[n] v.par).pt
    have hpar := v.metric_par_le
    have hr := hP.r_eq R₀ v.lev
    simp only [lev_par] at hp
    calc D.1 (v.pt, (Vtx.par^[n] v.par).pt)
        ≤ rScale α R₀ (v.lev - 1) +
            (rScale α R₀ (v.lev - ((n + 1 : ℕ) : ℤ)) - rScale α R₀ (v.lev - 1)) / (1 - α) := by linarith
      _ = (rScale α R₀ (v.lev - ((n + 1 : ℕ) : ℤ)) - rScale α R₀ v.lev) / (1 - α) := by
        rw [hr]
        field_simp
        ring

/-- **(N1)** `D(x_v, x_{anc_k v}) ≤ r_k/(1 − α)` for `k ≤ lev v`. -/
theorem metric_anc_le (hP : ParamsA α ζ η) (hR₀ : 0 ≤ R₀) {k : ℤ} {v : Vtx N} (h : k ≤ v.lev) :
    D.1 (v.pt, (v.anc k).pt) ≤ rScale α R₀ k / (1 - α) := by
  have h1α : 0 < 1 - α := by linarith [hP.alpha_lt_one]
  have hb := metric_iterate_par_le hP (v.lev - k).toNat v
  rw [Int.toNat_of_nonneg (by omega), show v.lev - (v.lev - k) = k by ring] at hb
  have hL : 0 ≤ rScale α R₀ v.lev := mul_nonneg hR₀ (Real.rpow_nonneg hP.alpha_pos.le _)
  calc D.1 (v.pt, (v.anc k).pt) ≤ (rScale α R₀ k - rScale α R₀ v.lev) / (1 - α) := hb
    _ ≤ rScale α R₀ k / (1 - α) := div_le_div_of_nonneg_right (by linarith) h1α.le

/-- **(N1)** `D(x_v, x_{anc_k v}) ≤ 2 r_k` for `k ≤ lev v`. -/
theorem metric_anc_le_two (hP : ParamsA α ζ η) (hR₀ : 0 ≤ R₀) {k : ℤ} {v : Vtx N} (h : k ≤ v.lev) :
    D.1 (v.pt, (v.anc k).pt) ≤ 2 * rScale α R₀ k := by
  have h1α : 0 < 1 - α := by linarith [hP.alpha_lt_one]
  have hk : 0 ≤ rScale α R₀ k := mul_nonneg hR₀ (Real.rpow_nonneg hP.alpha_pos.le _)
  have h2 := hP.one_div_one_sub_alpha_le_two
  calc D.1 (v.pt, (v.anc k).pt) ≤ rScale α R₀ k / (1 - α) := metric_anc_le hP hR₀ h
    _ = rScale α R₀ k * (1 / (1 - α)) := by ring
    _ ≤ rScale α R₀ k * 2 := mul_le_mul_of_nonneg_left h2 hk
    _ = 2 * rScale α R₀ k := by ring

/-- **(N2)** Same level `j` and `D(x_v, x_{v'}) < 24 r_j` ⇒ `p(v) ∼ p(v')`. -/
theorem adj_par_of_lt (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) {v w : Vtx N} (hlev : v.lev = w.lev)
    (h : D.1 (v.pt, w.pt) < 24 * rScale α R₀ v.lev) : v.par.Adj w.par := by
  refine ⟨by simp [hlev], ?_⟩
  have h1 := v.metric_par_le
  have h2 := w.metric_par_le
  rw [← hlev] at h2
  have h3 := D.apply_triangle v.par.pt v.pt w.par.pt
  have h4 := D.apply_triangle v.pt w.pt w.par.pt
  have h5 := hP.r24_add_lt hR₀ v.lev
  rw [D.apply_comm v.par.pt v.pt] at h3
  simp only [lev_par]
  linarith

theorem Adj.par (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) {v w : Vtx N} (h : v.Adj w) : v.par.Adj w.par :=
  adj_par_of_lt hP hR₀ h.1 (by have := hP.r_pos hR₀ v.lev; linarith [h.2])

theorem Adj.iterate_par (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) (n : ℕ) {v w : Vtx N} (h : v.Adj w) :
    (Vtx.par^[n] v).Adj (Vtx.par^[n] w) := by
  induction n generalizing v w with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (h.par hP hR₀)

/-- `v ∼ w ⇒ anc_k v ∼ anc_k w` for `k ≤ lev v`. -/
theorem Adj.anc (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) {v w : Vtx N} (h : v.Adj w) (k : ℤ) :
    (v.anc k).Adj (w.anc k) := by
  simp only [Vtx.anc, ← h.lev_eq]
  exact h.iterate_par hP hR₀ _

/-- The set `{k : anc_k v ∼ anc_k w}` is a down-set (below `min(lev v, lev w)`). -/
theorem adj_anc_of_le (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) {v w : Vtx N} {i k : ℤ}
    (h : (v.anc k).Adj (w.anc k)) (hik : i ≤ k) (hkv : k ≤ v.lev) (hkw : k ≤ w.lev) :
    (v.anc i).Adj (w.anc i) := by
  rw [← anc_anc hik hkv, ← anc_anc hik hkw]
  exact h.anc hP hR₀ i

/-- Some ancestors at a common level are neighbours (as `r_k → ∞` when `k → −∞`). -/
theorem exists_adj_anc (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) (v w : Vtx N) :
    ∃ k ≤ min v.lev w.lev, (v.anc k).Adj (w.anc k) := by
  have hα := hP.alpha_pos
  have hα1 := hP.alpha_lt_one
  set Dvw := D.1 (v.pt, w.pt)
  have hDvw : 0 ≤ Dvw := D.nonneg _ _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 4 * R₀ / (Dvw + 1) by positivity) hα1
  set m : ℕ := max n (-(min v.lev w.lev)).toNat
  set k : ℤ := -(m : ℤ)
  have hkmin : k ≤ min v.lev w.lev := by simp only [k, m]; omega
  refine ⟨k, hkmin, ?_⟩
  have hkv : k ≤ v.lev := hkmin.trans (min_le_left _ _)
  have hkw : k ≤ w.lev := hkmin.trans (min_le_right _ _)
  refine ⟨by rw [lev_anc hkv, lev_anc hkw], ?_⟩
  rw [lev_anc hkv]
  -- `4 r_k > D(v, w)`
  have hrk : Dvw < 4 * rScale α R₀ k := by
    have hpow : α ^ m ≤ α ^ n := pow_le_pow_of_le_one hα.le hα1.le (le_max_left _ _)
    have hαm : 0 < α ^ m := pow_pos hα m
    have hlt : α ^ m < 4 * R₀ / (Dvw + 1) := hpow.trans_lt hn
    have hrk' : rScale α R₀ k = R₀ * (α ^ m)⁻¹ := by
      simp only [rScale, k, Int.cast_neg, Int.cast_natCast]
      rw [Real.rpow_neg hα.le, Real.rpow_natCast]
    rw [hrk']
    rw [lt_div_iff₀ (by linarith)] at hlt
    have : (Dvw + 1) * α ^ m < 4 * R₀ := by linarith
    calc Dvw < Dvw + 1 := by linarith
      _ = (Dvw + 1) * α ^ m * (α ^ m)⁻¹ := by field_simp
      _ ≤ 4 * R₀ * (α ^ m)⁻¹ := by
        apply mul_le_mul_of_nonneg_right this.le (inv_nonneg.2 hαm.le)
      _ = 4 * (R₀ * (α ^ m)⁻¹) := by ring
  have h1 := metric_anc_le_two hP hR₀.le hkv
  have h2 := metric_anc_le_two hP hR₀.le hkw
  have h3 := D.apply_triangle (v.anc k).pt v.pt (w.anc k).pt
  have h4 := D.apply_triangle v.pt w.pt (w.anc k).pt
  rw [D.apply_comm (v.anc k).pt v.pt] at h3
  linarith

/-- `k(v, w) = max{k ≤ min(lev v, lev w) : anc_k v ∼ anc_k w}` (blueprint A §A8.3). -/
def kLev (v w : Vtx N) : ℤ := sSup {k : ℤ | k ≤ min v.lev w.lev ∧ (v.anc k).Adj (w.anc k)}

theorem kLev_spec (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) (v w : Vtx N) :
    v.kLev w ≤ min v.lev w.lev ∧ (v.anc (v.kLev w)).Adj (w.anc (v.kLev w)) := by
  obtain ⟨k, hk, hadj⟩ := exists_adj_anc hP hR₀ v w
  have hmem : v.kLev w ∈ {k : ℤ | k ≤ min v.lev w.lev ∧ (v.anc k).Adj (w.anc k)} :=
    Int.csSup_mem (s := {k : ℤ | k ≤ min v.lev w.lev ∧ (v.anc k).Adj (w.anc k)}) ⟨k, hk, hadj⟩
      ⟨min v.lev w.lev, fun _ hi => hi.1⟩
  exact hmem

theorem le_kLev {v w : Vtx N} {k : ℤ} (hk : k ≤ min v.lev w.lev) (h : (v.anc k).Adj (w.anc k)) :
    k ≤ v.kLev w :=
  le_csSup (s := {k : ℤ | k ≤ min v.lev w.lev ∧ (v.anc k).Adj (w.anc k)})
    ⟨min v.lev w.lev, fun _ hi => hi.1⟩ ⟨hk, h⟩

/-- Non-neighbouring ancestors at level `i` force `k(v, w) < i` (down-set property). -/
theorem kLev_lt_of_not_adj (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) {v w : Vtx N} {i : ℤ}
    (h : ¬(v.anc i).Adj (w.anc i)) : v.kLev w < i := by
  by_contra hle
  push Not at hle
  obtain ⟨hk, hadj⟩ := kLev_spec hP hR₀ v w
  exact h (adj_anc_of_le hP hR₀ hadj hle (hk.trans (min_le_left _ _)) (hk.trans (min_le_right _ _)))

end Vtx

end ConformalDimension.Graph
