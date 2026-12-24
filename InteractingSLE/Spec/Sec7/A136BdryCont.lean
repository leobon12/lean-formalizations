/-
Copyright (c) 2026 InteractingSLE contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InteractingSLE.Spec.Sec7.FanTipFiberSimul

/-!
# Aux. lemma 136 without the optional section theorem, part 1: continuity of the boundary maps

Packet PROVE-AUX136-INPUTS (specification §7.5, proof of Aux. lemma 136, `source/spec/p433-480.md`
L153–L201, pp. 441–442).

The specification proves Aux. 136 with the general optional section theorem. The exceptional set it
uses is the zero set of a process that is in fact **continuous in time**, so its first entrance time is
an ordinary stopping time and lies in the set (`A136Hit.lean`). This file proves the deterministic
input: along a continuous Loewner trace, the centred boundary map `(t, v) ↦ F̄_t(v) = f_t(W_t + v)` is
jointly continuous at every point `(t₀, v₀)` with `v₀ ≠ 0`.

## Main results

* `IsLoewnerTrace.extendFrom_shift_comp`: `F̄_a ∘ F̄^{(a)}_u = F̄_{a+u}` on `ℍ̄` (the shift identity of
  `YuanShift.lean` in function form).
* `norm_extendFrom_fwdMapInv_sub_le`: `‖F̄_u(x) − x‖ ≤ 24 M + 8 √u` on `ℍ̄` if `|V| ≤ M` on `[0, u]`.
* `exists_extendFrom_fwdMapInv_eq_of_lt_abs`: a real point `v` with `|v| > M + 3 √u` (outside the
  hull's disc, QuantumZipper `CaraR.fwdHull_subset_closedBall`) is a boundary value `v = F̄_u(y)` of a
  point `y ∈ ℍ̄` with `‖y − v‖ ≤ 24 M + 8 √u`.
* `IsLoewnerTrace.continuousAt_extendFrom_fwdMapInv`: joint continuity at `(t₀, v₀)`, `v₀ ≠ 0`.

## Proof of the joint continuity

For `t ≥ t₀`, `F̄_t(v) = F̄_{t₀}(F̄^{(t₀)}_{t−t₀}(v))` and the inner map moves `v` by at most
`24 osc + 8 √(t − t₀)`. For `t < t₀`, the real point `v` (away from `0`) is not in the small hull of the
chain driven by `W(t + ·) − W(t)` on `[0, t₀ − t]`, so `v = F̄^{(t)}_{t₀−t}(y)` with `y` close to `v`,
and `F̄_t(v) = F̄_t(F̄^{(t)}_{t₀−t}(y)) = F̄_{t₀}(y)`. In both cases continuity of the single map `F̄_{t₀}`
at `v₀` concludes. (At `v₀ = 0` the second case fails: just before a swallowing time the map `F̄_t`
spreads a whole boundary arc over a short interval next to `0`.)
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology
open scoped NNReal

open QuantumZipper (H Hbar fwdHull fwdMapInv)
open QuantumZipper.RS (shiftDrive)

namespace InteractingSLE

namespace Sec7

namespace A136

variable {W : ℝ → ℝ} {η : ℝ → ℂ}

/-- **The shift identity in function form**: `F̄_a(F̄^{(a)}_u(x)) = F̄_{a+u}(x)` for `x ∈ ℍ̄`, and
`F̄^{(a)}_u(x) ∈ ℍ̄`. -/
theorem _root_.InteractingSLE.IsLoewnerTrace.extendFrom_shift_comp (hη : IsLoewnerTrace W η)
    (hW : Continuous W) (hW0 : W 0 = 0) {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) {x : ℂ}
    (hx : x ∈ Hbar) :
    extendFrom H (fwdMapInv (shiftDrive W a) u) x ∈ Hbar ∧
      extendFrom H (fwdMapInv W a) (extendFrom H (fwdMapInv (shiftDrive W a) u) x) =
        extendFrom H (fwdMapInv W (a + u)) x := by
  obtain ⟨ξ, hξ, hFξ, hlim⟩ := hη.exists_tendsto_shift hW hW0 ha hu hx
  have h : extendFrom H (fwdMapInv (shiftDrive W a) u) x = ξ :=
    extendFrom_eq (by rw [closure_H]; exact hx) hlim
  rw [h]
  exact ⟨hξ, hFξ⟩

/-- **Displacement bound on `ℍ̄`**: `‖F̄_u(x) − x‖ ≤ 24 M + 8 √u` if `|V| ≤ M` on `[0, u]` (the bound
`norm_fwdMapInv_sub_le` on `ℍ`, passed to the boundary). -/
theorem norm_extendFrom_fwdMapInv_sub_le {V : ℝ → ℝ} (hV : Continuous V) (hV0 : V 0 = 0) {u M : ℝ}
    (hu : 0 ≤ u) (hM : ∀ r ∈ Icc (0 : ℝ) u, |V r| ≤ M) (hb : HasBdryLimits (fwdMapInv V u))
    {x : ℂ} (hx : x ∈ Hbar) :
    ‖extendFrom H (fwdMapInv V u) x - x‖ ≤ 24 * M + 8 * Real.sqrt u := by
  have hne : (𝓝[H] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_H]; exact hx)
  have hlim : Tendsto (fun w => fwdMapInv V u w - w) (𝓝[H] x)
      (𝓝 (extendFrom H (fwdMapInv V u) x - x)) :=
    (hb.tendsto hx).sub (tendsto_id.mono_left nhdsWithin_le_nhds)
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact norm_fwdMapInv_sub_le hV hV0 hu hM hw

/-- **A real point far from the hull is a boundary value.** If `|V| ≤ M` on `[0, u]` (`u > 0`) and
`v ∈ ℝ` has `|v| > M + 3 √u`, then `v = F̄_u(y)` for some `y ∈ ℍ̄` with `‖y − v‖ ≤ 24 M + 8 √u`. -/
theorem exists_extendFrom_fwdMapInv_eq_of_lt_abs {V : ℝ → ℝ} (hV : Continuous V) (hV0 : V 0 = 0)
    {u M : ℝ} (hu : 0 < u) (hM : ∀ r ∈ Icc (0 : ℝ) u, |V r| ≤ M)
    (hb : HasBdryLimits (fwdMapInv V u)) {v : ℝ} (hv : M + 3 * Real.sqrt u < |v|) :
    ∃ y ∈ Hbar, extendFrom H (fwdMapInv V u) y = v ∧ ‖y - v‖ ≤ 24 * M + 8 * Real.sqrt u := by
  set B : ℝ := 24 * M + 8 * Real.sqrt u with hB
  set w : ℕ → ℂ := fun k => (v : ℂ) + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * I with hw
  have hwH : ∀ k, w k ∈ H := fun k => im_add_inv_mul_I_pos v k
  have hwK : ∀ k, w k ∉ fwdHull V u := by
    intro k hk
    have h1 := QuantumZipper.CaraR.fwdHull_subset_closedBall hV hu hM hk
    rw [mem_closedBall, dist_zero_right] at h1
    have h2 : |v| ≤ ‖w k‖ := by
      have := Complex.abs_re_le_norm (w k)
      simpa [hw] using this
    linarith
  have hcb := isConformalBijection_fwdMapInv hV hV0 hu.le
  have hsurj : ∀ k, ∃ y ∈ H, fwdMapInv V u y = w k := fun k => hcb.2.surjOn ⟨hwH k, hwK k⟩
  choose y hyH hyw using hsurj
  have hyB : ∀ k, ‖y k - w k‖ ≤ B := by
    intro k
    have := norm_fwdMapInv_sub_le hV hV0 hu.le hM (hyH k)
    rw [hyw k] at this
    rwa [norm_sub_rev] at this
  have hwb : ∀ k, ‖w k‖ ≤ |v| + 1 := by
    intro k
    have h1 : ‖w k‖ ≤ ‖(v : ℂ)‖ + ‖((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * I‖ := norm_add_le _ _
    have h2 : ‖((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * I‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by positivity)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    linarith
  have hyb : ∀ k, y k ∈ closedBall (0 : ℂ) (|v| + 1 + B) := by
    intro k
    rw [mem_closedBall, dist_zero_right]
    have := norm_le_norm_add_norm_sub' (y k) (w k)
    linarith [hyB k, hwb k]
  obtain ⟨y₀, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall hyb
  have hy₀ : y₀ ∈ Hbar := by
    have hc : IsClosed Hbar := by rw [← closure_H]; exact isClosed_closure
    exact hc.mem_of_tendsto hlim (Eventually.of_forall fun k => H_subset_Hbar (hyH (φ k)))
  have hwlim : Tendsto w atTop (𝓝 (v : ℂ)) :=
    (tendsto_add_inv_mul_I v).mono_right nhdsWithin_le_nhds
  have hE : Tendsto (fun k => extendFrom H (fwdMapInv V u) (y (φ k))) atTop
      (𝓝 (extendFrom H (fwdMapInv V u) y₀)) := by
    have hcont := (hb.continuousOn y₀ hy₀).tendsto
    exact hcont.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim, Eventually.of_forall fun k => H_subset_Hbar (hyH (φ k))⟩)
  have hE' : (fun k => extendFrom H (fwdMapInv V u) (y (φ k))) = fun k => w (φ k) := by
    funext k
    rw [extendFrom_H_eq (continuousOn_fwdMapInv hV hV0 hu.le) (hyH (φ k)), hyw]
  rw [hE'] at hE
  refine ⟨y₀, hy₀, tendsto_nhds_unique hE (hwlim.comp hφ.tendsto_atTop), ?_⟩
  have hd : Tendsto (fun k => ‖y (φ k) - w (φ k)‖) atTop (𝓝 ‖y₀ - v‖) :=
    (hlim.sub (hwlim.comp hφ.tendsto_atTop)).norm
  exact le_of_tendsto' hd fun k => hyB (φ k)

theorem dist_ofReal_le_of_norm_sub_le {y : ℂ} {v v₀ : ℝ} {a : ℝ} (hy : ‖y - v‖ ≤ a) :
    dist y (v₀ : ℂ) ≤ a + |v - v₀| := by
  rw [dist_eq_norm]
  have h1 : ‖y - (v₀ : ℂ)‖ ≤ ‖y - v‖ + ‖((v : ℂ) - v₀)‖ := by
    have := norm_add_le (y - v) ((v : ℂ) - v₀)
    rwa [sub_add_sub_cancel] at this
  have h2 : ‖((v : ℂ) - v₀)‖ = |v - v₀| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith

/-- **Joint continuity of the boundary map away from the tip.** Along a continuous Loewner trace,
`(t, v) ↦ F̄_t(v) = f_t(W_t + v)` is continuous at every `(t₀, v₀) ∈ ℝ≥0 × ℝ` with `v₀ ≠ 0`. -/
theorem _root_.InteractingSLE.IsLoewnerTrace.continuousAt_extendFrom_fwdMapInv
    (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {t₀ : ℝ≥0} {v₀ : ℝ}
    (hv₀ : v₀ ≠ 0) :
    ContinuousAt (fun p : ℝ≥0 × ℝ => extendFrom H (fwdMapInv W (p.1 : ℝ)) (p.2 : ℂ)) (t₀, v₀) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set E₀ := extendFrom H (fwdMapInv W (t₀ : ℝ)) with hE₀def
  have hE₀ : ContinuousOn E₀ Hbar := (hη.hasBdryLimits hW hW0 t₀.coe_nonneg).continuousOn
  have hv₀H : (v₀ : ℂ) ∈ Hbar := mem_Hbar_of_im_eq_zero (by simp)
  obtain ⟨ρ, hρ, hρE⟩ := Metric.continuousWithinAt_iff.1 (hE₀ (v₀ : ℂ) hv₀H) ε hε
  have hv₀pos : 0 < |v₀| := abs_pos.2 hv₀
  set c : ℝ := min ρ |v₀| / 400 with hcdef
  have hc : 0 < c := by positivity
  have hcρ : c ≤ ρ / 400 := by rw [hcdef]; gcongr; exact min_le_left _ _
  have hcv : c ≤ |v₀| / 400 := by rw [hcdef]; gcongr; exact min_le_right _ _
  obtain ⟨δ₂, hδ₂, hWc⟩ := Metric.continuous_iff.1 hW (t₀ : ℝ) c hc
  refine ⟨min (min (c ^ 2) δ₂) c, by positivity, ?_⟩
  rintro ⟨t, v⟩ hp
  simp only
  rw [Prod.dist_eq, max_lt_iff, NNReal.dist_eq, Real.dist_eq] at hp
  obtain ⟨htt, hvv⟩ := hp
  have htc : |(t : ℝ) - t₀| < c ^ 2 := htt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have htδ : |(t : ℝ) - t₀| < δ₂ := htt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hvc : |v - v₀| < c := hvv.trans_le (min_le_right _ _)
  have hsq : ∀ u : ℝ, 0 ≤ u → u ≤ |(t : ℝ) - t₀| → Real.sqrt u ≤ c := fun u hu h => by
    rw [show c = Real.sqrt (c ^ 2) from (Real.sqrt_sq hc.le).symm]
    exact Real.sqrt_le_sqrt (h.trans htc.le)
  have hosc : ∀ r : ℝ, |r - t₀| ≤ |(t : ℝ) - t₀| → |W r - W t₀| < c := fun r hr => by
    have := hWc r (by rw [Real.dist_eq]; exact hr.trans_lt htδ)
    rwa [Real.dist_eq] at this
  have hvH : (v : ℂ) ∈ Hbar := mem_Hbar_of_im_eq_zero (by simp)
  rcases le_or_gt (t₀ : ℝ) t with h | h
  · -- `t ≥ t₀`: compose `F̄_{t₀}` with the shifted map, which moves `v` a little.
    set u : ℝ := t - t₀ with hu
    have hu0 : 0 ≤ u := sub_nonneg.2 h
    have hM : ∀ r ∈ Icc (0 : ℝ) u, |shiftDrive W t₀ r| ≤ c := fun r hr => by
      have h1 := hosc ((t₀ : ℝ) + r) (by
        rw [add_sub_cancel_left, abs_of_nonneg hr.1, abs_of_nonneg hu0]; exact hr.2)
      exact h1.le
    obtain ⟨hmem, hcomp⟩ := hη.extendFrom_shift_comp hW hW0 t₀.coe_nonneg hu0 hvH
    have htu : (t₀ : ℝ) + u = t := by rw [hu]; ring
    rw [htu] at hcomp
    have hb := norm_extendFrom_fwdMapInv_sub_le (QuantumZipper.RS.continuous_shiftDrive hW _)
      (shiftDrive_zero W _) hu0 hM (hη.hasBdryLimits_shift hW hW0 t₀.coe_nonneg hu0) hvH
    have hsu : Real.sqrt u ≤ c := hsq u hu0 (by rw [abs_of_nonneg hu0])
    have hd := dist_ofReal_le_of_norm_sub_le (v₀ := v₀) hb
    rw [← hcomp]
    exact hρE hmem (by linarith)
  · -- `t < t₀`: the real point `v` is a boundary value of the shifted map at time `t₀ − t`.
    set u : ℝ := t₀ - t with hu
    have hu0 : 0 < u := sub_pos.2 h
    have hM : ∀ r ∈ Icc (0 : ℝ) u, |shiftDrive W t r| ≤ 2 * c := fun r hr => by
      have h1 := hosc ((t : ℝ) + r) (by
        rw [abs_of_nonpos (by linarith [hr.2]), abs_of_neg (by linarith)]; linarith [hr.1])
      have h2 := hosc (t : ℝ) le_rfl
      have : shiftDrive W t r = (W ((t : ℝ) + r) - W t₀) - (W t - W t₀) := by
        simp only [shiftDrive]; ring
      rw [this]
      calc |(W ((t : ℝ) + r) - W t₀) - (W t - W t₀)|
          ≤ |W ((t : ℝ) + r) - W t₀| + |W t - W t₀| := abs_sub _ _
        _ ≤ 2 * c := by linarith
    have hsu : Real.sqrt u ≤ c := hsq u hu0.le (by rw [hu, abs_of_neg (by linarith)]; linarith)
    have hvabs : 2 * c + 3 * Real.sqrt u < |v| := by
      have : |v₀| - |v - v₀| ≤ |v| := by
        have := abs_sub_abs_le_abs_sub v₀ v
        rw [abs_sub_comm v₀ v] at this
        linarith
      linarith
    obtain ⟨y, hy, hEy, hyv⟩ := exists_extendFrom_fwdMapInv_eq_of_lt_abs
      (QuantumZipper.RS.continuous_shiftDrive hW _) (shiftDrive_zero W _) hu0 hM
      (hη.hasBdryLimits_shift hW hW0 t.coe_nonneg hu0.le) hvabs
    obtain ⟨-, hcomp⟩ := hη.extendFrom_shift_comp hW hW0 t.coe_nonneg hu0.le hy
    have htu : (t : ℝ) + u = t₀ := by rw [hu]; ring
    rw [htu, hEy] at hcomp
    have hd := dist_ofReal_le_of_norm_sub_le (v₀ := v₀) hyv
    rw [hcomp]
    exact hρE hy (by linarith)

end A136

end Sec7

end InteractingSLE
