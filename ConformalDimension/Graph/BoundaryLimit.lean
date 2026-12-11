import ConformalDimension.Graph.Lemma83

/-!
# The boundary metric `δ = lim d_G` (blueprint A §A8.4, (P1), (P2); packet PA-5)

For a net system `N : NetSystem D α ζ η R₀` (parameters (PA), `R₀ > 0`):

* scales: every `t > 0` has a scale `k ∈ ℤ` with `r_{k+1} < t ≤ r_k` (`ParamsA.exists_scale`; unique by the order
  facts `le_of_rScale_lt`, `le_of_rScale_le`);
* the chosen net points `N.near n x ∈ A_n` with `D(x, ·) ≤ r_n` (the blueprint's `z_n(x)`), as vertices of level `n`;
* bounds of the weights by the level: `π(v) ≤ (1 − η)^K` for `lev v ≥ K ≥ 0` and `π(v) ≥ η^K` for `lev v ≤ K`, `K ≥ 0`;
* **(P1)** `d_G(z_{n+1}(x), z_n(x)) ≤ 4(1 − η)^n` (two links: the parent of `z_{n+1}(x)` neighbours `z_n(x)`), so
  `n ↦ d_G(z_n(x), z_n(y))` is Cauchy; `N.bdryDist x y` is its limit (no metric completion), and the limit is the same for
  ANY choice of level-`n` vertices within `r_n` of `x` and `y` (`tendsto_bdryDist_of_near`: independence of the choices);
* **(P2)** `δ` is a pseudometric (`bdryDist_self`, `bdryDist_comm`, `bdryDist_triangle`, `bdryDist_nonneg`).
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

/-! ### Scales -/

/-- `r_K = R₀ α^K` for `K ∈ ℕ`. -/
theorem rScale_natCast (α R₀ : ℝ) (K : ℕ) : rScale α R₀ (K : ℤ) = R₀ * α ^ K := by
  simp only [rScale, Int.cast_natCast, Real.rpow_natCast]

namespace ParamsA

variable (hP : ParamsA α ζ η)
include hP

/-- `r_{−K} = R₀ / α^K` for `K ∈ ℕ`. -/
theorem rScale_neg_natCast (R₀ : ℝ) (K : ℕ) : rScale α R₀ (-(K : ℤ)) = R₀ / α ^ K := by
  simp only [rScale, Int.cast_neg, Int.cast_natCast]
  rw [Real.rpow_neg hP.alpha_pos.le, Real.rpow_natCast, div_eq_mul_inv]

/-- The scales are strictly decreasing. -/
theorem rScale_lt_of_lt {R₀ : ℝ} (hR₀ : 0 < R₀) {j k : ℤ} (h : j < k) : rScale α R₀ k < rScale α R₀ j := by
  unfold rScale
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_gt hP.alpha_pos hP.alpha_lt_one (by exact_mod_cast h)) hR₀

/-- Small scales: `r_K < t` for some `K ∈ ℕ`. -/
theorem exists_rScale_lt {R₀ : ℝ} (hR₀ : 0 < R₀) {t : ℝ} (ht : 0 < t) : ∃ K : ℕ, rScale α R₀ K < t := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos ht hR₀) hP.alpha_lt_one
  refine ⟨K, ?_⟩
  rw [rScale_natCast]
  rwa [lt_div_iff₀ hR₀, mul_comm] at hK

/-- Large scales: `t ≤ r_k` for some `k ∈ ℤ`. -/
theorem exists_le_rScale {R₀ : ℝ} (hR₀ : 0 < R₀) (t : ℝ) : ∃ k : ℤ, t ≤ rScale α R₀ k := by
  have ht : 0 < R₀ / (|t| + 1) := div_pos hR₀ (by positivity)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one ht hP.alpha_lt_one
  refine ⟨-(K : ℤ), ?_⟩
  rw [hP.rScale_neg_natCast]
  have hαK : 0 < α ^ K := pow_pos hP.alpha_pos K
  rw [lt_div_iff₀ (by positivity)] at hK
  rw [le_div_iff₀ hαK]
  nlinarith [le_abs_self t, abs_nonneg t]

/-- **Scale of a distance**: every `t > 0` has some `k ∈ ℤ` with `r_{k+1} < t ≤ r_k`. -/
theorem exists_scale {R₀ : ℝ} (hR₀ : 0 < R₀) {t : ℝ} (ht : 0 < t) :
    ∃ k : ℤ, rScale α R₀ (k + 1) < t ∧ t ≤ rScale α R₀ k := by
  obtain ⟨K, hK⟩ := hP.exists_rScale_lt hR₀ ht
  have hbdd : ∃ b : ℤ, ∀ z : ℤ, t ≤ rScale α R₀ z → z ≤ b := by
    refine ⟨K, fun z hz => ?_⟩
    by_contra hlt
    push Not at hlt
    have := hP.rScale_lt_of_lt hR₀ hlt
    linarith
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd hbdd (hP.exists_le_rScale hR₀ t)
  refine ⟨k, ?_, hk⟩
  by_contra hle
  push Not at hle
  have := hmax (k + 1) hle
  omega

/-- If `r_{k+1} < t ≤ r_K` then `K ≤ k`. -/
theorem le_of_rScale_lt {R₀ : ℝ} (hR₀ : 0 < R₀) {k K : ℤ} {t : ℝ} (h1 : rScale α R₀ (k + 1) < t)
    (h2 : t ≤ rScale α R₀ K) : K ≤ k := by
  by_contra hlt
  push Not at hlt
  have := hP.rScale_anti hR₀.le (show k + 1 ≤ K by omega)
  linarith

/-- If `r_K ≤ t ≤ r_k` then `k ≤ K`. -/
theorem le_of_rScale_le {R₀ : ℝ} (hR₀ : 0 < R₀) {k K : ℤ} {t : ℝ} (h1 : rScale α R₀ K ≤ t)
    (h2 : t ≤ rScale α R₀ k) : k ≤ K := by
  by_contra hlt
  push Not at hlt
  have := hP.rScale_lt_of_lt hR₀ hlt
  linarith

/-- `r_n ≤ r_0 = R₀` for `n ≥ 0`. -/
theorem rScale_natCast_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (n : ℕ) : rScale α R₀ n ≤ R₀ := by
  have h := hP.rScale_anti hR₀ (show (0 : ℤ) ≤ n by positivity)
  simpa [rScale] using h

/-- `r_n → 0` as `n → ∞`. -/
theorem tendsto_rScale {R₀ : ℝ} : Tendsto (fun n : ℕ => rScale α R₀ n) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hP.alpha_pos.le hP.alpha_lt_one).const_mul R₀
  rw [mul_zero] at h
  exact h.congr fun n => (rScale_natCast α R₀ n).symm

end ParamsA

/-! ### The chosen net points `z_n(x)` -/

namespace NetSystem

variable (N : NetSystem D α ζ η R₀)

/-- `z_n(x)`: a chosen point of `A_n` within `D`-distance `r_n` of `x`, as a vertex of level `n`. -/
def near (n : ℤ) (x : Rd d) : Vtx N :=
  ⟨n, Classical.choose (N.cover n x), (Classical.choose_spec (N.cover n x)).1⟩

@[simp] theorem lev_near (n : ℤ) (x : Rd d) : (N.near n x).lev = n := rfl

theorem metric_near_le (n : ℤ) (x : Rd d) : D.1 (x, (N.near n x).pt) ≤ rScale α R₀ n :=
  (Classical.choose_spec (N.cover n x)).2

end NetSystem

/-! ### Weights bounded by the level -/

namespace Vtx

variable {N : NetSystem D α ζ η R₀}
variable (hP : ParamsA α ζ η)
include hP

omit hP in
/-- `π(anc_0 v) = 1` for `lev v ≥ 0`. -/
theorem pi_anc_zero {v : Vtx N} (h : 0 ≤ v.lev) : (v.anc 0).pi = 1 := by
  rw [pi_eq_piNat (n := 0) (by rw [lev_anc h]; rfl)]
  rfl

/-- `π(v) ≤ (1 − η)^K` when `lev v ≥ K ≥ 0`. -/
theorem pi_le_pow_of_le (hR₀ : 0 < R₀) {v : Vtx N} {K : ℕ} (h : (K : ℤ) ≤ v.lev) : v.pi ≤ (1 - η) ^ K := by
  have h0 : 0 ≤ v.lev := le_trans (by positivity) h
  refine (pi_le_pow hP hR₀ h0).trans (pow_le_pow_of_le_one (by linarith [hP.eta_lt_one]) (by linarith [hP.eta_pos])
    (by omega))

/-- `π(v) ≥ η^K` when `lev v ≤ K`, `K ≥ 0`. -/
theorem pow_le_pi_of_le (hR₀ : 0 < R₀) {v : Vtx N} {K : ℕ} (h : v.lev ≤ K) : η ^ K ≤ v.pi := by
  have hη0 := hP.eta_pos
  have hη1 := hP.eta_lt_one
  rcases le_or_gt v.lev 0 with h0 | h0
  · rw [pi_of_nonpos h0]
    have hβ : 0 < 32 * α := by linarith [hP.alpha_pos]
    exact (pow_le_one₀ hη0.le hη1.le).trans
      (one_le_zpow_of_nonpos₀ hβ (by linarith [hP.beta_lt_half]) h0)
  · have h1 := (pi_anc_bounds hP hR₀ 0 v).1
    rw [pi_anc_zero h0.le, mul_one, sub_zero] at h1
    exact (pow_le_pow_of_le_one hη0.le hη1.le (by omega)).trans h1

/-! ### Elementary bounds for `d_G` -/

/-- One link: `d_G(v, w) ≤ π(v) + π(w)`. -/
theorem dG_le_of_link {v w : Vtx N} (h : v.Link w) : v.dG w ≤ v.pi + w.pi := by
  have := dG_le_wcost hP (v := v) (w := w) (l := [w]) ⟨h, trivial⟩ rfl
  simp only [wcost_cons, wcost_nil, add_zero] at this
  exact this.trans (ell_le hP v w)

/-- `|d_G(v, w) − d_G(v', w')| ≤ d_G(v, v') + d_G(w, w')`. -/
theorem abs_dG_sub_le (hR₀ : 0 < R₀) (v w v' w' : Vtx N) :
    |v.dG w - v'.dG w'| ≤ v.dG v' + w.dG w' := by
  have h1 := dG_triangle hP hR₀ v v' w
  have h2 := dG_triangle hP hR₀ v' w' w
  have h3 := dG_triangle hP hR₀ v' v w'
  have h4 := dG_triangle hP hR₀ v w w'
  have e1 := dG_comm hP hR₀ w' w
  have e2 := dG_comm hP hR₀ v' v
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Two level-`n` vertices (`n ≥ 0`) within `r_n` of the same point are neighbours, so `d_G ≤ 2(1 − η)^n`. -/
theorem dG_le_of_near (hR₀ : 0 < R₀) {x : Rd d} {n : ℕ} {v u : Vtx N} (hv : v.lev = n) (hu : u.lev = n)
    (hxv : D.1 (x, v.pt) ≤ rScale α R₀ n) (hxu : D.1 (x, u.pt) ≤ rScale α R₀ n) :
    v.dG u ≤ 2 * (1 - η) ^ n := by
  have hr := hP.r_pos hR₀ n
  have hadj : v.Adj u := by
    refine ⟨hv.trans hu.symm, ?_⟩
    rw [hv]
    have t := D.apply_triangle v.pt x u.pt
    rw [D.apply_comm v.pt x] at t
    linarith
  have h1 := pi_le_pow_of_le hP hR₀ (K := n) hv.ge
  have h2 := pi_le_pow_of_le hP hR₀ (K := n) hu.ge
  linarith [dG_le_of_link hP hadj.link]

/-- **(P1)** A level-`(n+1)` vertex and a level-`n` vertex (`n ≥ 0`) within `r_{n+1}`, resp. `r_n`, of the same point
are joined by two links (through the parent of the first), so `d_G ≤ 4(1 − η)^n`. -/
theorem dG_le_of_near_succ (hR₀ : 0 < R₀) {x : Rd d} {n : ℕ} {v u : Vtx N} (hv : v.lev = n + 1) (hu : u.lev = n)
    (hxv : D.1 (x, v.pt) ≤ rScale α R₀ (n + 1)) (hxu : D.1 (x, u.pt) ≤ rScale α R₀ n) :
    v.dG u ≤ 4 * (1 - η) ^ n := by
  have hr := hP.r_pos hR₀ n
  have hr1 : rScale α R₀ ((n : ℤ) + 1) ≤ rScale α R₀ n := hP.rScale_anti hR₀.le (by omega)
  have hpl : v.par.lev = n := by rw [lev_par, hv]; ring
  have hpar := metric_par_le v
  rw [hv, show (n : ℤ) + 1 - 1 = n by ring] at hpar
  have hadj : v.par.Adj u := by
    refine ⟨hpl.trans hu.symm, ?_⟩
    rw [hpl]
    have t1 := D.apply_triangle v.par.pt v.pt u.pt
    have t2 := D.apply_triangle v.pt x u.pt
    rw [D.apply_comm v.par.pt v.pt] at t1
    rw [D.apply_comm v.pt x] at t2
    linarith
  have h1 := dG_le_of_link hP (link_par v)
  have h2 := dG_le_of_link hP hadj.link
  have h3 := dG_triangle hP hR₀ v v.par u
  have hη0 := hP.eta_pos
  have hη1 := hP.eta_lt_one
  have p1 : v.pi ≤ (1 - η) ^ n := pi_le_pow_of_le hP hR₀ (K := n) (by rw [hv]; omega)
  have p2 : v.par.pi ≤ (1 - η) ^ n := pi_le_pow_of_le hP hR₀ (K := n) hpl.ge
  have p3 : u.pi ≤ (1 - η) ^ n := pi_le_pow_of_le hP hR₀ (K := n) hu.ge
  linarith

end Vtx

/-! ### The limit `δ(x, y) = lim_n d_G(z_n(x), z_n(y))` -/

namespace NetSystem

variable (N : NetSystem D α ζ η R₀)

/-- **The boundary metric** (blueprint A §A8.4, no metric completion): `δ(x, y) = lim_{n → ∞} d_G(z_n(x), z_n(y))`
(`limUnder`; the limit exists by (P1), `tendsto_bdryDist`). -/
def bdryDist (x y : Rd d) : ℝ :=
  limUnder atTop fun n : ℕ => (N.near n x).dG (N.near n y)

variable (hP : ParamsA α ζ η)
include hP

/-- `d_G(z_{n+1}(x), z_n(x)) ≤ 4(1 − η)^n`. -/
theorem dG_near_succ_le (hR₀ : 0 < R₀) (x : Rd d) (n : ℕ) :
    (N.near ((n + 1 : ℕ) : ℤ) x).dG (N.near n x) ≤ 4 * (1 - η) ^ n :=
  Vtx.dG_le_of_near_succ hP hR₀ (x := x) (by simp) rfl
    (by simpa using N.metric_near_le ((n + 1 : ℕ) : ℤ) x) (N.metric_near_le n x)

/-- **(P1)** `|d_G(z_n x, z_n y) − d_G(z_{n+1} x, z_{n+1} y)| ≤ 8(1 − η)^n`. -/
theorem dist_dG_near_succ_le (hR₀ : 0 < R₀) (x y : Rd d) (n : ℕ) :
    dist ((N.near n x).dG (N.near n y)) ((N.near ((n + 1 : ℕ) : ℤ) x).dG (N.near ((n + 1 : ℕ) : ℤ) y)) ≤
      8 * (1 - η) ^ n := by
  rw [Real.dist_eq]
  have h := Vtx.abs_dG_sub_le hP hR₀ (N.near n x) (N.near n y) (N.near ((n + 1 : ℕ) : ℤ) x)
    (N.near ((n + 1 : ℕ) : ℤ) y)
  have hx := N.dG_near_succ_le hP hR₀ x n
  have hy := N.dG_near_succ_le hP hR₀ y n
  rw [Vtx.dG_comm hP hR₀] at hx hy
  linarith

/-- **(P1)** The sequence `d_G(z_n(x), z_n(y))` is Cauchy. -/
theorem cauchySeq_dG_near (hR₀ : 0 < R₀) (x y : Rd d) :
    CauchySeq fun n : ℕ => (N.near n x).dG (N.near n y) :=
  cauchySeq_of_le_geometric (1 - η) 8 (by linarith [hP.eta_pos]) fun n => N.dist_dG_near_succ_le hP hR₀ x y n

/-- **(P1)** `d_G(z_n(x), z_n(y)) → δ(x, y)`. -/
theorem tendsto_bdryDist (hR₀ : 0 < R₀) (x y : Rd d) :
    Tendsto (fun n : ℕ => (N.near n x).dG (N.near n y)) atTop (𝓝 (N.bdryDist x y)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (N.cauchySeq_dG_near hP hR₀ x y))

/-- **(P1), independence of the choices**: for ANY level-`n` vertices `v_n`, `w_n` within `r_n` of `x`, resp. `y`,
`d_G(v_n, w_n) → δ(x, y)`. -/
theorem tendsto_bdryDist_of_near (hR₀ : 0 < R₀) {x y : Rd d} (v w : ℕ → Vtx N) (hv : ∀ n, (v n).lev = n)
    (hw : ∀ n, (w n).lev = n) (hxv : ∀ n : ℕ, D.1 (x, (v n).pt) ≤ rScale α R₀ n)
    (hyw : ∀ n : ℕ, D.1 (y, (w n).pt) ≤ rScale α R₀ n) :
    Tendsto (fun n => (v n).dG (w n)) atTop (𝓝 (N.bdryDist x y)) := by
  have hlim := N.tendsto_bdryDist hP hR₀ x y
  have hg : Tendsto (fun n : ℕ => 4 * (1 - η) ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hP.eta_lt_one] : (0 : ℝ) ≤ 1 - η)
      (by linarith [hP.eta_pos])).const_mul 4
    rwa [mul_zero] at this
  have hbound : ∀ n : ℕ, |(v n).dG (w n) - (N.near n x).dG (N.near n y)| ≤ 4 * (1 - η) ^ n := by
    intro n
    have h := Vtx.abs_dG_sub_le hP hR₀ (v n) (w n) (N.near n x) (N.near n y)
    have h1 := Vtx.dG_le_of_near hP hR₀ (hv n) rfl (hxv n) (N.metric_near_le n x)
    have h2 := Vtx.dG_le_of_near hP hR₀ (hw n) rfl (hyw n) (N.metric_near_le n y)
    linarith
  have hlo := hlim.sub hg
  have hhi := hlim.add hg
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => ?_) (fun n => ?_)
  · have := (abs_sub_le_iff.1 (hbound n)).2
    simp only
    linarith
  · have := (abs_sub_le_iff.1 (hbound n)).1
    simp only
    linarith

/-! ### (P2) `δ` is a pseudometric -/

theorem bdryDist_self (hR₀ : 0 < R₀) (x : Rd d) : N.bdryDist x x = 0 := by
  refine tendsto_nhds_unique (N.tendsto_bdryDist hP hR₀ x x) ?_
  simp only [Vtx.dG_self hP hR₀]
  exact tendsto_const_nhds

theorem bdryDist_comm (hR₀ : 0 < R₀) (x y : Rd d) : N.bdryDist x y = N.bdryDist y x := by
  refine tendsto_nhds_unique (N.tendsto_bdryDist hP hR₀ x y) ?_
  simp only [Vtx.dG_comm hP hR₀ (N.near _ x)]
  exact N.tendsto_bdryDist hP hR₀ y x

theorem bdryDist_triangle (hR₀ : 0 < R₀) (x y z : Rd d) :
    N.bdryDist x z ≤ N.bdryDist x y + N.bdryDist y z :=
  le_of_tendsto_of_tendsto' (N.tendsto_bdryDist hP hR₀ x z)
    ((N.tendsto_bdryDist hP hR₀ x y).add (N.tendsto_bdryDist hP hR₀ y z)) fun _ => Vtx.dG_triangle hP hR₀ _ _ _

theorem bdryDist_nonneg (hR₀ : 0 < R₀) (x y : Rd d) : 0 ≤ N.bdryDist x y :=
  ge_of_tendsto' (N.tendsto_bdryDist hP hR₀ x y) fun _ => Vtx.dG_nonneg hP hR₀ _ _

end NetSystem

end ConformalDimension.Graph
