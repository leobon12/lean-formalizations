import ParameterizedWalk.Coupling.DeltaBound
import BouRabeeGwynne.ContinuousExitProperties

/-!
# The deterministic comparison in the proof of Paper Theorem 7.1

Blueprint W4, proof of Theorem 7.1, *Comparison* and *Boundary*. All probabilistic input is summarized in the structure `ChainComparison`, for one trajectory `x` of the walk and one path `X`:

* `ChainComparison.norm_sub_le`: the bound (7.25), from Paper Lemma 7.2;
* `ChainComparison.deltaBound`: `Δ^{n,z} ≤ ε`, in the form `DeltaBound`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

variable {d : ℕ} {V : Type*}

/-- The pathwise situation on the good event `G` of the proof of Paper Theorem 7.1. Here `T k` are the times of the continuous chain, `Tn k` those of the walk chain, `xk k`, `xn k` the positions, `ω k`, `ωn k` the grid points, and
`R`, `S'` the times of the event `G₃` in the clock of `X`. -/
structure ChainComparison (pos : V → Euc d) (U : Set (Euc d)) (x : ℝ≥0 → Option V) (X : C(ℝ≥0, Euc d)) (K : ℕ)
    (T Tn : ℕ → ℝ≥0) (xk xn ω ωn : ℕ → Euc d) (R S' : ℝ≥0) (ρ a r ε : ℝ) : Prop where
  T_zero : T 0 = 0
  Tn_zero : Tn 0 = 0
  Tn_mono : ∀ k ≤ K + 1, Tn k ≤ Tn (k + 1)
  /-- `G₁`. -/
  gap : ∀ k ≤ K + 1, r ≤ (T (k + 1) : ℝ) - T k
  /-- `G₀`. -/
  time_close : ∀ k ≤ K + 2, |(Tn k : ℝ) - T k| ≤ r / 2
  time_lt : (Tn K : ℝ) < T (K + 1)
  pos_close : ∀ k ≤ K + 1, ‖xk k - xn k‖ ≤ ρ
  r_nonneg : 0 ≤ r
  /-- Paper Lemma 7.C(c): `X` stays in `B̄_ρ(ω_k)`. -/
  X_near : ∀ k ≤ K + 1, ∀ s ∈ Icc (T k) (T (k + 1)), ‖X s - ω k‖ ≤ ρ
  X_val : ∀ k ≤ K + 1, X (T k) = xk k
  /-- The oscillation of the walk. -/
  walk_near : ∀ k ≤ K + 1, ∀ t ∈ Icc (Tn k) (Tn (k + 1)), ∀ u, x t = some u → ‖pos u - ωn k‖ ≤ 3 / 2 * ρ
  walk_val : ∀ k ≤ K + 2, ∃ u, x (Tn k) = some u ∧ pos u = xn k
  /-- The steps of the interpolation. -/
  hold : HasCompleteHoldingIntervals x
  adj : ∀ v w s t, IsHoldingInterval x v w s t → ‖pos w - pos v‖ ≤ a
  a_nonneg : 0 ≤ a
  a_lt : a < ρ / 2
  ρ_pos : 0 < ρ
  /-- `X_{T_K} ∉ U` and `X^n_{T^n_K}` is at distance `≥ ρ/2` from `U`. -/
  X_exit : xk K ∉ U
  walk_exit : ∀ y ∈ U, ρ / 2 ≤ dist (xn K) y
  /-- Before `R`, the process `X` is more than `11ρ` inside `U`. -/
  inner : ∀ t < R, X t ∈ U ∧ ∀ y, 11 * ρ > dist y (X t) → y ∈ U
  /-- `G₃`. -/
  osc : ∀ s s', s ∈ Icc R S' → s' ∈ Icc R S' → dist (X s) (X s') ≤ ε / 2
  K_le : T K ≤ S'
  /-- The numbers. -/
  ten_le : 10 * ρ ≤ ε
  four_le : 4 * ρ ≤ ε

namespace ChainComparison

variable {pos : V → Euc d} {U : Set (Euc d)} {x : ℝ≥0 → Option V} {X : C(ℝ≥0, Euc d)} {K : ℕ} {T Tn : ℕ → ℝ≥0}
  {xk xn ω ωn : ℕ → Euc d} {R S' : ℝ≥0} {ρ a r ε : ℝ}

/-- The position of the interpolated walk is within `a` of the vertex. -/
lemma dist_interpolatedPosition_le (h : ChainComparison pos U x X K T Tn xk xn ω ωn R S' ρ a r ε) {s : ℝ≥0} {u : V} (hs : x s = some u) :
    ‖interpolatedPosition pos x s - pos u‖ ≤ a := by
  obtain ⟨w, p, q, hI, hmem⟩ := h.hold s u hs
  rw [interpolatedPosition_eq_interpolation, interpolation_eq_of_mem hI hmem]
  exact (norm_affinePiece_sub_left_le _ _ ⟨hmem.1, hmem.2.le⟩ hI.lt).trans (h.adj _ _ _ _ hI)

/-- **The bound (7.25)**, from Paper Lemma 7.2, for the jump walk. -/
theorem norm_sub_pos_le (h : ChainComparison pos U x X K T Tn xk xn ω ωn R S' ρ a r ε) {t : ℝ≥0} (ht : t ≤ T (K + 1)) {u : V} (hu : x t = some u) :
    ‖X t - pos u‖ ≤ 9 * ρ := by
  have hρ := h.ρ_pos
  let f : ℝ → Euc d := fun q => X q.toNNReal
  let g : ℝ → Option (Euc d) := fun q => (x q.toNNReal).map pos
  have hIcc : ∀ {α β : ℝ≥0} {q : ℝ}, q ∈ Icc (α : ℝ) (β : ℝ) → q.toNNReal ∈ Icc α β := by
    intro α β q hq
    have hq0 : 0 ≤ q := α.2.trans hq.1
    exact ⟨NNReal.le_toNNReal_of_coe_le hq.1, Real.toNNReal_le_iff_le_coe.2 hq.2⟩
  have hbound := norm_sub_le_of_chain (f := f) (g := g) (N := K + 1) (t := fun i => (T i : ℝ)) (s := fun i => (Tn i : ℝ))
    (G := xn) (gap := r) (Cf := 2 * ρ) (Cm := ρ) (Cg := 3 * ρ) (r := (t : ℝ)) (a := pos u) (by omega)
    (by simp [h.T_zero, h.Tn_zero])
    (fun i hi => NNReal.coe_le_coe.2 (h.Tn_mono i hi))
    (fun i hi => by
      obtain ⟨v, hv, hpv⟩ := h.walk_val i (by omega)
      simp only [g, Real.toNNReal_coe, hv, Option.map_some, hpv])
    (fun i hi => h.gap i hi)
    (fun i hi => h.time_close i (by omega))
    h.r_nonneg
    (fun i hi q hq => by
      have hq' := hIcc hq
      have h₁ := h.X_near i (by omega) _ hq'
      have h₂ := h.X_near i (by omega) (T i) ⟨le_rfl, (hIcc ⟨le_rfl, hq.1.trans hq.2⟩).2.trans' (by simp)⟩
      calc ‖f q - f (T i : ℝ)‖ = ‖(X q.toNNReal - ω i) - (X (T i) - ω i)‖ := by
            simp only [f, Real.toNNReal_coe, sub_sub_sub_cancel_right]
        _ ≤ ρ + ρ := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
        _ = 2 * ρ := by ring)
    (fun i hi => by
      simp only [f, Real.toNNReal_coe, h.X_val i hi]
      exact h.pos_close i hi)
    (fun i hi q q' hq hq' b c hb hc => by
      simp only [g, Option.map_eq_some_iff] at hb hc
      obtain ⟨v, hv, rfl⟩ := hb
      obtain ⟨v', hv', rfl⟩ := hc
      have h₁ := h.walk_near i hi _ (hIcc hq) v hv
      have h₂ := h.walk_near i hi _ (hIcc hq') v' hv'
      calc ‖pos v - pos v'‖ = ‖(pos v - ωn i) - (pos v' - ωn i)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ 3 / 2 * ρ + 3 / 2 * ρ := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
        _ = 3 * ρ := by ring)
    (by simp [h.T_zero]) (NNReal.coe_le_coe.2 ht) (by simp only [g, Real.toNNReal_coe, hu, Option.map_some])
  simp only [f, Real.toNNReal_coe] at hbound
  linarith

/-- **The bound (7.25)**: for the interpolated walk. -/
theorem norm_sub_interpolated_le (h : ChainComparison pos U x X K T Tn xk xn ω ωn R S' ρ a r ε) {t : ℝ≥0} (ht : t ≤ T (K + 1)) (hx : x t ≠ none) :
    dist (interpolatedPosition pos x t) (X t) ≤ 10 * ρ := by
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hx
  have h₁ := h.norm_sub_pos_le ht hu
  have h₂ := h.dist_interpolatedPosition_le hu
  have ha := h.a_lt
  have hρ := h.ρ_pos
  rw [dist_eq_norm]
  calc ‖interpolatedPosition pos x t - X t‖ = ‖(interpolatedPosition pos x t - pos u) - (X t - pos u)‖ := by
        rw [sub_sub_sub_cancel_right]
    _ ≤ a + 9 * ρ := (norm_sub_le _ _).trans (add_le_add h₂ h₁)
    _ ≤ 10 * ρ := by linarith

/-- **`Δ^{n,z} ≤ ε`** on the good event. -/
theorem deltaBound (h : ChainComparison pos U x X K T Tn xk xn ω ωn R S' ρ a r ε) (hU : IsOpen U) :
    DeltaBound pos U x X ε := by
  have hρ := h.ρ_pos
  have ha := h.a_lt
  have hTK : T K ≤ T (K + 1) := by
    have := h.gap K (by omega)
    have hr := h.r_nonneg
    exact NNReal.coe_le_coe.1 (by linarith)
  -- the exit times
  have hτz : pathExitTime U X ≤ T K := by
    refine continuousExitTime_le_of_not_mem ?_
    rw [zero_add, h.X_val K (by omega)]
    exact h.X_exit
  have hτzfin : pathExitTime U X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hτz
  obtain ⟨uK, huK, hpK⟩ := h.walk_val K (by omega)
  have hnotU : interpolatedPosition pos x (Tn K) ∉ U := by
    intro hmem
    have h₁ := h.walk_exit _ hmem
    have h₂ := h.dist_interpolatedPosition_le huK
    rw [hpK, ← dist_eq_norm, dist_comm] at h₂
    linarith
  have hτ : interpolatedExitTime pos U x ≤ Tn K :=
    iInf₂_le (f := fun (t : ℝ≥0) (_ : t ∈ {t : ℝ≥0 | x t ≠ none ∧ interpolatedPosition pos x t ∉ U}) => (t : ℝ≥0∞)) _
      ⟨by simp [huK], hnotU⟩
  have hτfin : interpolatedExitTime pos U x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hτ
  set τ := (interpolatedExitTime pos U x).toNNReal with hτdef
  set τz := (pathExitTime U X).toNNReal with hτzdef
  have hτcoe : (τ : ℝ≥0∞) = interpolatedExitTime pos U x := ENNReal.coe_toNNReal hτfin
  have hτzcoe : (τz : ℝ≥0∞) = pathExitTime U X := ENNReal.coe_toNNReal hτzfin
  have hτle : τ ≤ Tn K := ENNReal.coe_le_coe.1 (by rw [hτcoe]; exact hτ)
  have hτzle : τz ≤ T K := ENNReal.coe_le_coe.1 (by rw [hτzcoe]; exact hτz)
  have hτlt : τ ≤ T (K + 1) := by
    have : (τ : ℝ) ≤ T (K + 1) := (NNReal.coe_le_coe.2 hτle).trans h.time_lt.le
    exact NNReal.coe_le_coe.1 this
  -- `R` comes before both exit times
  have hRτz : R ≤ τz := by
    by_contra hcon
    have hnot : (0 : Euc d) + X (continuousExitTime U 0 X).toNNReal ∉ U :=
      continuousExitTime_not_mem hU hτzfin
    rw [zero_add] at hnot
    exact hnot (h.inner τz (not_le.1 hcon)).1
  have hRK : R ≤ T K := hRτz.trans hτzle
  have hRτ : R ≤ τ := by
    rw [← ENNReal.coe_le_coe, hτcoe]
    refine le_iInf₂ fun t ht => ?_
    by_contra hcon
    have htR : t < R := ENNReal.coe_lt_coe.1 (not_le.1 hcon)
    have hbound := h.norm_sub_interpolated_le (htR.le.trans (hRK.trans hTK)) ht.1
    refine ht.2 ((h.inner t htR).2 _ ?_)
    linarith
  refine ⟨hτfin, hτzfin, ?_, ?_⟩
  · intro s hs hx
    have hsτ : s ≤ τ := ENNReal.coe_le_coe.1 (by rw [hτcoe]; exact hs)
    exact (h.norm_sub_interpolated_le (hsτ.trans hτlt) hx).trans h.ten_le
  · -- the oscillation
    have hε2 : 2 * ρ ≤ ε / 2 := by
      have := h.four_le
      linarith
    have hlow : ∀ q, R ≤ q → q ≤ T K → dist (X q) (X (T K)) ≤ ε / 2 := fun q hq₁ hq₂ =>
      h.osc q (T K) ⟨hq₁, hq₂.trans h.K_le⟩ ⟨hRK, h.K_le⟩
    have hhigh : ∀ q, T K ≤ q → q ≤ T (K + 1) → dist (X q) (X (T K)) ≤ 2 * ρ := by
      intro q hq₁ hq₂
      have h₁ := h.X_near K (by omega) q ⟨hq₁, hq₂⟩
      have h₂ := h.X_near K (by omega) (T K) ⟨le_rfl, hTK⟩
      rw [dist_eq_norm]
      calc ‖X q - X (T K)‖ = ‖(X q - ω K) - (X (T K) - ω K)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ρ + ρ := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
        _ = 2 * ρ := by ring
    have hmin : R ≤ min τ τz := le_min hRτ hRτz
    have hmax : max τ τz ≤ T (K + 1) := max_le hτlt (hτzle.trans hTK)
    intro q q' hq hq'
    have hq₁ := hmin.trans hq.1
    have hq₂ := hq.2.trans hmax
    have hq₁' := hmin.trans hq'.1
    have hq₂' := hq'.2.trans hmax
    rcases le_total q (T K) with hqK | hqK <;> rcases le_total q' (T K) with hqK' | hqK'
    · have := h.osc q q' ⟨hq₁, hqK.trans h.K_le⟩ ⟨hq₁', hqK'.trans h.K_le⟩
      linarith
    · have h₁ := hlow q hq₁ hqK
      have h₂ := hhigh q' hqK' hq₂'
      have := dist_triangle_right (X q) (X q') (X (T K))
      linarith
    · have h₁ := hhigh q hqK hq₂
      have h₂ := hlow q' hq₁' hqK'
      have := dist_triangle_right (X q) (X q') (X (T K))
      linarith
    · have h₁ := hhigh q hqK hq₂
      have h₂ := hhigh q' hqK' hq₂'
      have := dist_triangle_right (X q) (X q') (X (T K))
      linarith

end ChainComparison

end ParameterizedWalk
