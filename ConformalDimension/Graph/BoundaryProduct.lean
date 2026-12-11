import ConformalDimension.Graph.BoundaryComparison
import ConformalDimension.Graph.Lemma82

/-!
# The diameter bound (8.8) and the product bound (8.9) (blueprint A §A8.4 (P8), (P9); packet PA-5)

Standing hypotheses (SH) `D.IsLength`, `[ProperSpace D.Space]`; parameters (PA), `R₀ > 0`; `N` any net system.

* **(P8) (8.8)** (`NetSystem.bdryDist_le_pi`, `NetSystem.ediam_le_pi`): for a vertex `v` of level `n` and `y` with
  `D(x_v, y) ≤ r_n`, `δ(x_v, y) ≤ (2 + 4/η) η⁻² π(v)`; hence the `δ`-diameter of the closed `D`-ball `B̄_{r_n}(x_v)` is
  `≤ 2(2 + 4/η) η⁻² π(v)` (and `π(v) ≤ (1 − η)^n` for `n ≥ 0`, `Vtx.pi_le_pow`).
  Proof: the scale `k` of `D(x_v, y)` is `≥ n`; (8.10) with `z = z_k(x_v)` and AC (`z'' = v`).
* **(P9) (8.9)** (`Vtx.pi_le_prod_vWeight`, `Vtx.pi_le_prod_vWeight_Icc`): for a vertex `v` of level `n ∈ ℕ` and `z` with
  `D(x_v, z) ≤ r_n/3`: `π(v) ≤ ∏_{j=1}^n v_j(z)`, and `≤ ∏_{j=m}^n v_j(z)` for `1 ≤ m`, with the weights
  `v_j = vWeight D α ζ η R₀ 1 j` of PA-2.
  Proof: `π(v) = ∏_{t<n} ρ(p^t v)` (`π(anc_0 v) = 1`); for `u = p^t v` (level `j = n − t ≥ 1`), (W5′) with
  `c = τ_26(x_v, j)`: every `w ∼ u` has `μ(w) ≤ min(1, η + ν(w)) ≤ τ_26(x_v, j)` because `ν(w)` takes `σ` at points
  within `D(x_v, x_u) + 24 r_j ≤ 26 r_j` of `x_v` (N1: `D(x_v, x_u) ≤ r_j/(1 − α) ≤ 2 r_j`); then Lemma 8.2:
  `τ_26(x_v, j) ≤ τ_27(z, j) ≤ v_j(z)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology

namespace ConformalDimension.Graph

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull

variable {d : ℕ} {D : ContMetric d} {α ζ η R₀ : ℝ}

namespace NetSystem

variable (N : NetSystem D α ζ η R₀)

/-- **(P8)** For a vertex `v` and `D(x_v, y) ≤ r_{lev v}`: `δ(x_v, y) ≤ (2 + 4/η) η⁻² π(v)`. -/
theorem bdryDist_le_pi (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) {v : Vtx N}
    {y : Rd d} (hy : D.1 (v.pt, y) ≤ rScale α R₀ v.lev) : N.bdryDist v.pt y ≤ (2 + 4 / η) / η ^ 2 * v.pi := by
  have hη0 := hP.eta_pos
  have hη1 := hP.eta_lt_one
  have hv := Vtx.pi_pos hP v
  by_cases hxy : v.pt = y
  · rw [← hxy, N.bdryDist_self hP hR₀]
    positivity
  obtain ⟨k, hk1, hk2⟩ := hP.exists_scale hR₀ (D.apply_pos hxy)
  have hNk : v.lev ≤ k := hP.le_of_rScale_lt hR₀ hk1 hy
  have h1 := (N.bdryDist_comparison hL hP hR₀ hk1 hk2 (z := N.near k v.pt) rfl (N.metric_near_le k v.pt)).2
  obtain ⟨-, -, h2⟩ := Vtx.anc_comparison hP hR₀ (x := v.pt) hNk (z' := N.near k v.pt) (z'' := v) rfl rfl
    (N.metric_near_le k v.pt) (by rw [D.apply_self]; exact (hP.r_pos hR₀ _).le)
  have h3 : (1 - η) ^ (k - v.lev).toNat ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h4 : η * (N.near k v.pt).pi ≤ v.pi := h2.trans (mul_le_of_le_one_left hv.le h3)
  have h5 : (N.near k v.pt).pi ≤ v.pi / η := by
    rw [le_div_iff₀ hη0]
    linarith
  calc N.bdryDist v.pt y ≤ (2 + 4 / η) / η * (N.near k v.pt).pi := h1
    _ ≤ (2 + 4 / η) / η * (v.pi / η) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = (2 + 4 / η) / η ^ 2 * v.pi := by ring

/-- **(P8) (8.8)** The `δ`-diameter of the closed `D`-ball `B̄_{r_n}(x_v)` (`n = lev v`) is at most
`2 (2 + 4/η) η⁻² π(v)`. -/
theorem ediam_le_pi (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) (v : Vtx N) :
    Metric.ediam ({y | D.1 (v.pt, y) ≤ rScale α R₀ v.lev} : Set (N.bdryMetric hL hP hR₀).Space) ≤
      ENNReal.ofReal (2 * ((2 + 4 / η) / η ^ 2) * v.pi) := by
  refine Metric.ediam_le fun y hy y' hy' => ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := N.bdryDist_le_pi hL hP hR₀ (y := y) hy
  have h2 := N.bdryDist_le_pi hL hP hR₀ (y := y') hy'
  have t := N.bdryDist_triangle hP hR₀ y v.pt y'
  rw [N.bdryDist_comm hP hR₀ y v.pt] at t
  show N.bdryDist y y' ≤ _
  linarith

end NetSystem

namespace Vtx

variable {N : NetSystem D α ζ η R₀}

/-- **(P9) (8.9)** For a vertex `v` of level `n ∈ ℕ` and `D(x_v, z) ≤ r_n/3`: `π(v) ≤ ∏_{j=1}^n v_j(z)`. -/
theorem pi_le_prod_vWeight (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) {n : ℕ}
    {v : Vtx N} (hv : v.lev = n) {z : Rd d} (hz : D.1 (v.pt, z) ≤ rScale α R₀ n / 3) :
    v.pi ≤ ∏ j ∈ Finset.Icc 1 n, vWeight D α ζ η R₀ 1 (j : ℤ) z := by
  have hη0 := hP.eta_pos
  have hprod := pi_eq_anc_mul_prod hP 0 v
  rw [pi_anc_zero (show 0 ≤ v.lev by rw [hv]; positivity), one_mul, hv, sub_zero, Int.toNat_natCast] at hprod
  rw [hprod]
  have hfac : ∀ t ∈ Finset.range n, (Vtx.par^[t] v).rho ≤ vWeight D α ζ η R₀ 1 ((n : ℤ) - t) z := by
    intro t ht
    have ht' : t < n := Finset.mem_range.1 ht
    set u := Vtx.par^[t] v with hu
    set j : ℤ := (n : ℤ) - t with hj
    have hul : u.lev = j := by rw [hu, lev_iterate_par, hv]
    have hj1 : 0 < u.lev := by rw [hul]; omega
    have hjn : j ≤ n := by omega
    have hrj := hP.r_pos hR₀ j
    have hvu : D.1 (v.pt, u.pt) ≤ 2 * rScale α R₀ j := by
      have h1 := metric_iterate_par_le hP t v
      rw [hv] at h1
      have h2 := hP.one_div_one_sub_alpha_le_two
      have hα1 := hP.alpha_lt_one
      have hrn := (hP.r_pos hR₀ (n : ℤ)).le
      have h3 : (rScale α R₀ ((n : ℤ) - t) - rScale α R₀ n) / (1 - α) ≤ rScale α R₀ ((n : ℤ) - t) / (1 - α) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      have h4 : rScale α R₀ ((n : ℤ) - t) / (1 - α) ≤ 2 * rScale α R₀ ((n : ℤ) - t) := by
        rw [div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_right h2 hrj.le
      linarith
    refine (rho_le_of_forall_mu_le hP hR₀ hj1 (c := tauW D α ζ η R₀ 26 j v.pt) fun w hw => ?_).trans
      ((tau26_le_tau27 hP hR₀.le hjn hz).trans (tau27_le_vWeight hL hP hR₀ j z))
    have hwl : w.lev = j := hw.lev_eq.symm.trans hul
    have hm := N.muW_le_min hη0.le w.lev w.pt
    have hnu : N.nuW w.lev w.pt ≤
        2 * sSup (sigmaW D α ζ R₀ w.lev '' {y | D.1 (v.pt, y) ≤ 26 * rScale α R₀ j}) := by
      refine N.nuW_le_of_subset fun w' _ z' _ h1 h2 => ?_
      rw [hwl] at h1 h2
      have huw : D.1 (u.pt, w.pt) < 8 * rScale α R₀ j := by
        have := hw.2
        rwa [hul] at this
      have t1 := D.apply_triangle v.pt u.pt w'
      have t2 := D.apply_triangle u.pt w.pt w'
      have t3 := D.apply_triangle w.pt z' w'
      show D.1 (v.pt, w') ≤ 26 * rScale α R₀ j
      linarith
    rw [hwl] at hm hnu
    show N.muW w.lev w.pt ≤ _
    rw [hwl]
    unfold tauW
    calc N.muW j w.pt ≤ min 1 (η + N.nuW j w.pt) := hm
      _ ≤ min 1 (η + 2 * sSup (sigmaW D α ζ R₀ j '' {y | D.1 (v.pt, y) ≤ 26 * rScale α R₀ j})) :=
          min_le_min_left 1 (by linarith)
  calc ∏ t ∈ Finset.range n, (Vtx.par^[t] v).rho
      ≤ ∏ t ∈ Finset.range n, vWeight D α ζ η R₀ 1 ((n : ℤ) - t) z :=
        Finset.prod_le_prod₀ (fun t _ => (rho_pos hP _).le) hfac
    _ = ∏ j ∈ Finset.Icc 1 n, vWeight D α ζ η R₀ 1 (j : ℤ) z := by
        refine Finset.prod_nbij' (fun t => n - t) (fun j => n - j) (fun t ht => ?_) (fun j hj => ?_)
          (fun t ht => ?_) (fun j hj => ?_) (fun t ht => ?_)
        · have := Finset.mem_range.1 ht
          rw [Finset.mem_Icc]
          omega
        · have := Finset.mem_Icc.1 hj
          rw [Finset.mem_range]
          omega
        · have := Finset.mem_range.1 ht
          omega
        · have := Finset.mem_Icc.1 hj
          omega
        · have := Finset.mem_range.1 ht
          congr 1
          push_cast [Nat.cast_sub this.le]
          ring

/-- **(P9) (8.9)**, the blueprint's form: `π(v) ≤ ∏_{j=m}^n v_j(z)` for `1 ≤ m` (the factors `j < m` are `≤ 1`). -/
theorem pi_le_prod_vWeight_Icc (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) (hR₀ : 0 < R₀)
    {n m : ℕ} (hm : 1 ≤ m) {v : Vtx N} (hv : v.lev = n) {z : Rd d} (hz : D.1 (v.pt, z) ≤ rScale α R₀ n / 3) :
    v.pi ≤ ∏ j ∈ Finset.Icc m n, vWeight D α ζ η R₀ 1 (j : ℤ) z := by
  have hη0 := hP.eta_pos.le
  refine (pi_le_prod_vWeight hL hP hR₀ hv hz).trans ?_
  have hsub : Finset.Icc m n ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_left hm
  rw [← Finset.prod_sdiff hsub]
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun j _ => vWeight_nonneg hη0 1 z) ?_
  exact Finset.prod_le_one₀ (fun j _ => vWeight_nonneg hη0 1 z) fun j _ => vWeight_le_one 1 z

end Vtx

end ConformalDimension.Graph
