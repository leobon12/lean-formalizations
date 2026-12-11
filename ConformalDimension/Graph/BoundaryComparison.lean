import ConformalDimension.Graph.BoundaryLimit
import ConformalDimension.Frozen.MetricOnPt
import ConformalDimension.Frozen.MetricOnInstMetricSpace

/-!
# The two-sided comparison (8.10) and the metric `δ` (blueprint A §A8.4 (P3)–(P5); packet PA-5)

Standing hypotheses (SH) `D.IsLength`, `[ProperSpace D.Space]` where Lemma 8.3 is used; parameters (PA), `R₀ > 0`;
`N : NetSystem D α ζ η R₀` any net system.

* **(P5) ancestor comparison AC** (`Vtx.anc_comparison`): for `k ≤ k'`, `z' ∈ A_{k'}` within `r_{k'}` of `x` and
  `z'' ∈ A_k` within `r_k` of `x`: `anc_k z' ∼ z''` and `η^{k'−k+1} π(z'') ≤ π(z')`, `η π(z') ≤ (1 − η)^{k'−k} π(z'')`;
* **(8.10) at a finite level** (`Vtx.dG_comparison`): if `r_{k+1} < D(x, y) ≤ r_k`, `z ∈ A_k` within `r_k` of `x`, and
  `v, w` are vertices of a common level `n ≥ k + 2` within `r_n` of `x`, resp. `y`, then
  `η⁹ π(z) ≤ d_G(v, w) ≤ (2 + 4/η) η⁻¹ π(z)` (Lemma 8.3 with `k(v, w) ∈ {k, k + 1}`);
* **(P3) (8.10)** (`NetSystem.bdryDist_comparison`): the same bounds for `δ(x, y)` (limit `n → ∞`);
* **(P4)** `δ(x, y) > 0` for `x ≠ y` (`bdryDist_pos`), so `δ` is a metric: `NetSystem.bdryMetric : MetricOn D.Space`.

(The blueprint's upper constant is `(2 + 4/η) η⁻²`; the proof gives the sharper `(2 + 4/η) η⁻¹`.)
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

namespace Vtx

variable {N : NetSystem D α ζ η R₀}
variable (hP : ParamsA α ζ η)
include hP

/-- **(P5) Ancestor comparison AC.** If `k ≤ k'`, `z'` has level `k'` and `z''` level `k`, both within `r_{k'}`,
resp. `r_k`, of `x`, then `anc_k z' ∼ z''`, `η^{k'−k+1} π(z'') ≤ π(z')` and `η π(z') ≤ (1 − η)^{k'−k} π(z'')`. -/
theorem anc_comparison (hR₀ : 0 < R₀) {x : Rd d} {k k' : ℤ} (hkk : k ≤ k') {z' z'' : Vtx N}
    (hz' : z'.lev = k') (hz'' : z''.lev = k) (hx' : D.1 (x, z'.pt) ≤ rScale α R₀ k')
    (hx'' : D.1 (x, z''.pt) ≤ rScale α R₀ k) :
    (z'.anc k).Adj z'' ∧ η ^ ((k' - k).toNat + 1) * z''.pi ≤ z'.pi ∧
      η * z'.pi ≤ (1 - η) ^ (k' - k).toNat * z''.pi := by
  have hk : k ≤ z'.lev := hz' ▸ hkk
  have hl : (z'.anc k).lev = k := lev_anc hk
  have hr := hP.r_pos hR₀ k
  have hrr : rScale α R₀ k' ≤ rScale α R₀ k := hP.rScale_anti hR₀.le hkk
  have hadj : (z'.anc k).Adj z'' := by
    refine ⟨hl.trans hz''.symm, ?_⟩
    rw [hl]
    have h1 := metric_anc_le_two hP hR₀.le hk
    have t1 := D.apply_triangle (z'.anc k).pt z'.pt z''.pt
    have t2 := D.apply_triangle z'.pt x z''.pt
    rw [D.apply_comm (z'.anc k).pt z'.pt] at t1
    rw [D.apply_comm z'.pt x] at t2
    linarith
  obtain ⟨hb1, hb2⟩ := pi_anc_bounds hP hR₀ k z'
  rw [hz'] at hb1 hb2
  have ha1 := pi_adj hP hR₀ hadj
  have ha2 := pi_adj hP hR₀ hadj.symm
  have hη0 := hP.eta_pos
  have hpow0 : 0 ≤ η ^ (k' - k).toNat := pow_nonneg hη0.le _
  have hpow1 : 0 ≤ (1 - η) ^ (k' - k).toNat := pow_nonneg (by linarith [hP.eta_lt_one]) _
  refine ⟨hadj, ?_, ?_⟩
  · calc η ^ ((k' - k).toNat + 1) * z''.pi = η ^ (k' - k).toNat * (η * z''.pi) := by ring
      _ ≤ η ^ (k' - k).toNat * (z'.anc k).pi := mul_le_mul_of_nonneg_left ha1 hpow0
      _ ≤ z'.pi := hb1
  · calc η * z'.pi ≤ η * ((1 - η) ^ (k' - k).toNat * (z'.anc k).pi) :=
          mul_le_mul_of_nonneg_left hb2 hη0.le
      _ = (1 - η) ^ (k' - k).toNat * (η * (z'.anc k).pi) := by ring
      _ ≤ (1 - η) ^ (k' - k).toNat * z''.pi := mul_le_mul_of_nonneg_left ha2 hpow1

/-- **(8.10) at a finite level.** Let `r_{k+1} < D(x, y) ≤ r_k`, `z` a level-`k` vertex within `r_k` of `x`, and
`v, w` vertices of a common level `n ≥ k + 2` within `r_n` of `x`, resp. `y`. Then
`η⁹ π(z) ≤ d_G(v, w) ≤ (2 + 4/η) η⁻¹ π(z)`. -/
theorem dG_comparison (hL : D.IsLength) [ProperSpace D.Space] (hR₀ : 0 < R₀) {x y : Rd d} {k : ℤ}
    (hk1 : rScale α R₀ (k + 1) < D.1 (x, y)) (hk2 : D.1 (x, y) ≤ rScale α R₀ k)
    {z v w : Vtx N} (hz : z.lev = k) (hxz : D.1 (x, z.pt) ≤ rScale α R₀ k)
    (hvw : v.lev = w.lev) (hkv : k + 2 ≤ v.lev)
    (hxv : D.1 (x, v.pt) ≤ rScale α R₀ v.lev) (hyw : D.1 (y, w.pt) ≤ rScale α R₀ w.lev) :
    η ^ 9 * z.pi ≤ v.dG w ∧ v.dG w ≤ (2 + 4 / η) / η * z.pi := by
  have hkn : k ≤ v.lev := by omega
  have hkw : k ≤ w.lev := by omega
  have hkw2 : k + 2 ≤ w.lev := by omega
  rw [← hvw] at hyw
  have hr := hP.r_pos hR₀ k
  have hrn : rScale α R₀ v.lev ≤ rScale α R₀ (k + 2) := hP.rScale_anti hR₀.le hkv
  have hr2 : rScale α R₀ (k + 2) ≤ rScale α R₀ k := hP.rScale_anti hR₀.le (by omega)
  have hr21 : rScale α R₀ (k + 2) = α * rScale α R₀ (k + 1) := by
    rw [show k + 2 = (k + 1) + 1 by ring]
    exact hP.rScale_succ R₀ (k + 1)
  have hr1 := hP.r_pos hR₀ (k + 1)
  have hα := hP.alpha_lt
  have hα0 := hP.alpha_pos
  have hη0 := hP.eta_pos
  have hη1 := hP.eta_lt_one
  have hva := metric_anc_le_two hP hR₀.le (k := k) (v := v) hkn
  have hwa := metric_anc_le_two hP hR₀.le (k := k) (v := w) hkw
  have hva2 := metric_anc_le_two hP hR₀.le (k := k + 2) (v := v) hkv
  have hwa2 := metric_anc_le_two hP hR₀.le (k := k + 2) (v := w) hkw2
  have hlva : (v.anc k).lev = k := lev_anc hkn
  have hlwa : (w.anc k).lev = k := lev_anc hkw
  have hlva2 : (v.anc (k + 2)).lev = k + 2 := lev_anc hkv
  have hlwa2 : (w.anc (k + 2)).lev = k + 2 := lev_anc hkw2
  -- (a) the ancestors of level `k` are neighbours
  have hadj : (v.anc k).Adj (w.anc k) := by
    refine ⟨hlva.trans hlwa.symm, ?_⟩
    rw [hlva]
    have t1 := D.apply_triangle (v.anc k).pt v.pt (w.anc k).pt
    have t2 := D.apply_triangle v.pt x (w.anc k).pt
    have t3 := D.apply_triangle x y (w.anc k).pt
    have t4 := D.apply_triangle y w.pt (w.anc k).pt
    rw [D.apply_comm (v.anc k).pt v.pt] at t1
    rw [D.apply_comm v.pt x] at t2
    linarith
  -- (b) the ancestors of level `k + 2` are not neighbours
  have hnadj : ¬(v.anc (k + 2)).Adj (w.anc (k + 2)) := by
    rintro ⟨-, hlt⟩
    rw [hlva2] at hlt
    have t1 := D.apply_triangle x v.pt y
    have t2 := D.apply_triangle v.pt (v.anc (k + 2)).pt y
    have t3 := D.apply_triangle (v.anc (k + 2)).pt (w.anc (k + 2)).pt y
    have t4 := D.apply_triangle (w.anc (k + 2)).pt w.pt y
    rw [D.apply_comm (w.anc (k + 2)).pt w.pt] at t4
    rw [D.apply_comm w.pt y] at t4
    have h14 : 14 * (α * rScale α R₀ (k + 1)) < rScale α R₀ (k + 1) := by nlinarith
    linarith
  have hK1 : k ≤ v.kLev w := le_kLev (le_min hkn hkw) hadj
  have hK2 : v.kLev w < k + 2 := kLev_lt_of_not_adj hP hR₀ hnadj
  have hne : v ≠ w := by
    rintro rfl
    exact hnadj (adj_refl hP.alpha_pos hR₀ _)
  obtain ⟨hlow, hup⟩ := lemma83 hL hP hR₀ hne
  -- the ancestors of level `k` neighbour `z`
  have hza : (v.anc k).Adj z := by
    refine ⟨hlva.trans hz.symm, ?_⟩
    rw [hlva]
    have t1 := D.apply_triangle (v.anc k).pt v.pt z.pt
    have t2 := D.apply_triangle v.pt x z.pt
    rw [D.apply_comm (v.anc k).pt v.pt] at t1
    rw [D.apply_comm v.pt x] at t2
    linarith
  have hzb : (w.anc k).Adj z := by
    refine ⟨hlwa.trans hz.symm, ?_⟩
    rw [hlwa]
    have t1 := D.apply_triangle (w.anc k).pt w.pt z.pt
    have t2 := D.apply_triangle w.pt y z.pt
    have t3 := D.apply_triangle y x z.pt
    rw [D.apply_comm (w.anc k).pt w.pt] at t1
    rw [D.apply_comm w.pt y] at t2
    rw [D.apply_comm y x] at t3
    linarith
  have a1 := pi_adj hP hR₀ hza
  have a2 := pi_adj hP hR₀ hza.symm
  have b2 := pi_adj hP hR₀ hzb.symm
  have hzpos := pi_pos hP z
  have hPb : η ^ 2 * z.pi ≤ v.P w ∧ η * v.P w ≤ z.pi := by
    have hη2 : η ^ 2 * z.pi ≤ η * z.pi := by nlinarith
    rcases (show v.kLev w = k ∨ v.kLev w = k + 1 by omega) with hK | hK
    · unfold P
      rw [hK]
      refine ⟨hη2.trans (a1.trans (le_max_left _ _)), ?_⟩
      rw [mul_max_of_nonneg _ _ hη0.le]
      exact max_le a2 b2
    · unfold P
      rw [hK]
      have hpv : (v.anc (k + 1)).par = v.anc k := par_anc (by omega)
      have hpw : (w.anc (k + 1)).par = w.anc k := par_anc (by omega)
      have c1 := eta_mul_pi_par_le hP (v.anc (k + 1))
      have c2 := pi_le_mul_pi_par hP hR₀ (v.anc (k + 1))
      have c3 := pi_le_mul_pi_par hP hR₀ (w.anc (k + 1))
      rw [hpv] at c1 c2
      rw [hpw] at c3
      have hva0 := pi_pos hP (v.anc k)
      have hwa0 := pi_pos hP (w.anc k)
      refine ⟨?_, ?_⟩
      · calc η ^ 2 * z.pi = η * (η * z.pi) := by ring
          _ ≤ η * (v.anc k).pi := mul_le_mul_of_nonneg_left a1 hη0.le
          _ ≤ (v.anc (k + 1)).pi := c1
          _ ≤ _ := le_max_left _ _
      · rw [mul_max_of_nonneg _ _ hη0.le]
        refine max_le ?_ ?_
        · nlinarith
        · nlinarith
  obtain ⟨hP1, hP2⟩ := hPb
  have hPle : v.P w ≤ z.pi / η := by
    rw [le_div_iff₀ hη0]
    linarith
  have hc : 0 ≤ 2 + 4 / η := by positivity
  constructor
  · calc η ^ 9 * z.pi = η ^ 7 * (η ^ 2 * z.pi) := by ring
      _ ≤ η ^ 7 * v.P w := mul_le_mul_of_nonneg_left hP1 (by positivity)
      _ ≤ v.dG w := hlow
  · calc v.dG w ≤ (2 + 4 / η) * v.P w := hup
      _ ≤ (2 + 4 / η) * (z.pi / η) := mul_le_mul_of_nonneg_left hPle hc
      _ = (2 + 4 / η) / η * z.pi := by ring

end Vtx

namespace NetSystem

variable (N : NetSystem D α ζ η R₀)

/-- **(P3) (8.10)**: if `r_{k+1} < D(x, y) ≤ r_k` and `z ∈ A_k` is within `r_k` of `x`, then
`η⁹ π(z) ≤ δ(x, y) ≤ (2 + 4/η) η⁻¹ π(z)`. -/
theorem bdryDist_comparison (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) (hR₀ : 0 < R₀)
    {x y : Rd d} {k : ℤ} (hk1 : rScale α R₀ (k + 1) < D.1 (x, y)) (hk2 : D.1 (x, y) ≤ rScale α R₀ k)
    {z : Vtx N} (hz : z.lev = k) (hxz : D.1 (x, z.pt) ≤ rScale α R₀ k) :
    η ^ 9 * z.pi ≤ N.bdryDist x y ∧ N.bdryDist x y ≤ (2 + 4 / η) / η * z.pi := by
  have hev : ∀ᶠ n : ℕ in atTop, η ^ 9 * z.pi ≤ (N.near n x).dG (N.near n y) ∧
      (N.near n x).dG (N.near n y) ≤ (2 + 4 / η) / η * z.pi := by
    refine eventually_atTop.2 ⟨(k + 2).toNat, fun n hn => ?_⟩
    have h1 := Int.self_le_toNat (k + 2)
    exact Vtx.dG_comparison hP hL hR₀ hk1 hk2 hz hxz rfl (by simp only [lev_near]; omega)
      (N.metric_near_le n x) (N.metric_near_le n y)
  have hlim := N.tendsto_bdryDist hP hR₀ x y
  exact ⟨ge_of_tendsto hlim (hev.mono fun _ h => h.1), le_of_tendsto hlim (hev.mono fun _ h => h.2)⟩

/-- **(P4)** `δ(x, y) > 0` for `x ≠ y`. -/
theorem bdryDist_pos (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) {x y : Rd d}
    (h : x ≠ y) : 0 < N.bdryDist x y := by
  obtain ⟨k, hk1, hk2⟩ := hP.exists_scale hR₀ (D.apply_pos h)
  have h1 := (N.bdryDist_comparison hL hP hR₀ hk1 hk2 (z := N.near k x) rfl (N.metric_near_le k x)).1
  have h2 : 0 < η ^ 9 * (N.near k x).pi := mul_pos (pow_pos hP.eta_pos 9) (Vtx.pi_pos hP _)
  linarith

/-- **(P4) The boundary metric** `δ` as a metric on `D.Space` (the set `ℝ^d`; its `MetricOn.Space` carries `δ`). -/
def bdryMetric (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) :
    MetricOn D.Space where
  toFun x y := N.bdryDist x y
  self_eq_zero x := N.bdryDist_self hP hR₀ x
  eq_of_eq_zero x y h := by
    by_contra hne
    exact (N.bdryDist_pos hL hP hR₀ hne).ne' h
  symm x y := N.bdryDist_comm hP hR₀ x y
  triangle x y z := N.bdryDist_triangle hP hR₀ x y z

@[simp] theorem bdryMetric_toFun (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) (hR₀ : 0 < R₀)
    (x y : D.Space) : (N.bdryMetric hL hP hR₀).toFun x y = N.bdryDist x y := rfl

/-- The distance of `δ.Space` is `δ`. -/
theorem dist_bdryMetric (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) (hR₀ : 0 < R₀)
    (x y : (N.bdryMetric hL hP hR₀).Space) : dist x y = N.bdryDist x y := rfl

end NetSystem

end ConformalDimension.Graph
