import ParameterizedWalk.Coupling.BrownianPhases
import ParameterizedWalk.Coupling.ChainComparison
import ParameterizedWalk.Coupling.BoundaryOscillation

/-!
# On the good event of the proof of Paper Theorem 7.1

Blueprint W4, proof of Theorem 7.1: on `G = G₀ ∩ G₁ ∩ G₂ ∩ G₃`, `Δ^{n,z} ≤ ε`. This file only assembles the pathwise facts: `walkChain_facts` for the walk, `bmChain_facts` for `B`, and the deterministic
`ChainComparison.deltaBound`.

* `chainVariable_close`: the meaning of `dist(𝒴^{n,z}, 𝒴^z) < η`;
* `deltaBound_of_good`: `DeltaBound` on the good event.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
open Classical

open BouRabeeGwynne

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.Theorem16

variable {d : ℕ}

/-- `dist(𝒴^{n,z}, 𝒴^z) < η ≤ 1`: the same `K ∧ (m + 1)`, and close positions and times. -/
theorem chainVariable_close {h : ℝ} {γ₀ : Euc d} {S : Set (Euc d)} {x₀ x₀' : Euc d} {m : ℕ} {y y' : Fin (m + 2) → ChainState d} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hd : dist (chainVariable h γ₀ S x₀ y) (chainVariable h γ₀ S x₀' y') < η) :
    chainStepCount h γ₀ S y = chainStepCount h γ₀ S y' ∧
      ∀ k ≤ m + 2, dist (chainPos x₀ y k) (chainPos x₀' y' k) < η ∧ dist (chainTime y k) (chainTime y' k) < η := by
  rw [Prod.dist_eq, max_lt_iff] at hd
  obtain ⟨h₁, h₂⟩ := hd
  have h₁' : dist (chainStepCount h γ₀ S y) (chainStepCount h γ₀ S y') < η := h₁
  have hcount : chainStepCount h γ₀ S y = chainStepCount h γ₀ S y' := by
    by_contra hne
    have := Nat.pairwise_one_le_dist hne
    linarith
  refine ⟨hcount, fun k hk => ?_⟩
  have hpi := (dist_pi_lt_iff hη).1 h₂
  cases k with
  | zero =>
    have := hpi 0
    simp only [chainVariable, chainTrack, Fin.cases_zero, Prod.dist_eq, max_lt_iff] at this
    refine ⟨this.1, ?_⟩
    simp [chainTime_zero, hη]
  | succ k =>
    have := hpi ⟨k + 1, by omega⟩
    have heq : ∀ (x : Euc d) (w : Fin (m + 2) → ChainState d), chainTrack x w ⟨k + 1, by omega⟩ =
        ((w ⟨k, by omega⟩).1, chainTime w (k + 1)) := fun x w => rfl
    simp only [chainVariable, heq, Prod.dist_eq, max_lt_iff] at this
    have hpos : ∀ (x : Euc d) (w : Fin (m + 2) → ChainState d), chainPos x w (k + 1) = (w ⟨k, by omega⟩).1 := by
      intro x w
      simp [chainPos, show k < m + 2 by omega]
    rw [hpos, hpos]
    exact ⟨this.1, this.2⟩

/-- **`Δ^{n,z} ≤ ε` on the good event** of the proof of Paper Theorem 7.1, for a trajectory `γ` of the walk from `v₀` and a path `f` of `B` from `z`. -/
theorem deltaBound_of_good {V : Type*} [Countable V] {pos : V → Euc d} {bd : Euc d → Set V} {U D : Set (Euc d)}
    {A : BrownianPath d → ℝ≥0 → ℝ≥0} {h ρ r ε a η₁ : ℝ} {δ : ℝ≥0} {𝔊 : Set (Euc d)} {z : Euc d} {m : ℕ} {v₀ : V} {γ : Trajectory V}
    {f : BrownianPath d} (hd : 0 < d) (hh : 0 < h) (hρ : ρ = gridRadius d h) (hUo : IsOpen U) (hDo : IsOpen D) (hzU : z ∈ U) (hUD : U ⊆ D)
    (hgrid : ∀ ω ∈ range (gridPoint (d := d) h), (∃ u ∈ U, ‖ω - u‖ < 12 * ρ) → ω ∈ 𝔊)
    (hball : ∀ c ∈ 𝔊, closedBall c ρ ⊆ D) (hthick : thickening (11 * ρ) U ⊆ D)
    (hf : ClockPath D A f) (hf0 : f 0 = z)
    (hrc : ∀ t, (∃ v, γ t = some v) → ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s ∈ Ico t (t + ε), γ s = γ t) (h0 : γ 0 = some v₀)
    (hγbad : γ ∉ stepBad pos (bd (gridRound h z)) δ (gridRound h z) (3 / 2 * ρ))
    (hphase : ∀ i ≤ m, (walkGridShift (fun u => gridRound h (pos u) ∈ 𝔊) (fun u => bd (gridRound h (pos u))) δ)^[i] (walkShift (bd (gridRound h z)) δ γ) ∉
      phaseBad pos (fun u => gridRound h (pos u) ∈ 𝔊) (fun u => bd (gridRound h (pos u))) δ (fun u => gridRound h (pos u)) (3 / 2 * ρ))
    (hhold : HasCompleteHoldingIntervals γ) (hadj : ∀ v w s t, IsHoldingInterval γ v w s t → ‖pos w - pos v‖ ≤ a) (ha0 : 0 ≤ a) (ha : a < ρ / 2)
    (hη₁ : 0 < η₁) (hη₁1 : η₁ ≤ 1) (hη₁ρ : η₁ ≤ ρ) (hη₁r : η₁ ≤ r / 2) (hr : 0 < r)
    (hvar : dist (chainVariable h (gridRound h z) (thickening ρ U) (pos v₀)
        (walkChainTuple pos (bd (gridRound h z)) (fun u => gridRound h (pos u) ∈ 𝔊) (fun u => bd (gridRound h (pos u))) δ m γ))
      (chainVariable h (gridRound h z) (thickening ρ U) z (bmChainTuple A (ball (gridRound h z) ρ) h ρ 𝔊 m f)) < η₁)
    (hK : chainStepCount h (gridRound h z) (thickening ρ U) (bmChainTuple A (ball (gridRound h z) ρ) h ρ 𝔊 m f) < m + 1)
    (hsmall : ∀ k : Fin (m + 2), AllowedStep h (gridRound h z) (thickening ρ U) (bmChainTuple A (ball (gridRound h z) ρ) h ρ 𝔊 m f) k →
      r < (bmChainTuple A (ball (gridRound h z) ρ) h ρ 𝔊 m f k).2)
    (hosc : ∀ s ∈ Icc (pathExitTime (innerDomain U (11 * ρ)) f).toNNReal (pathExitTime (thickening (11 * ρ) U) f).toNNReal,
      ∀ s' ∈ Icc (pathExitTime (innerDomain U (11 * ρ)) f).toNNReal (pathExitTime (thickening (11 * ρ) U) f).toNNReal, dist (f s) (f s') ≤ ε / 2)
    (hnum₁ : 10 * ρ ≤ ε) (hnum₂ : 4 * ρ ≤ ε) :
    DeltaBound pos U γ (timeChangedPath D A f) ε := by
  set γ₀ := gridRound h z with hγ₀
  set S := thickening ρ U with hS
  set y := bmChainTuple A (ball γ₀ ρ) h ρ 𝔊 m f with hy
  set yn := walkChainTuple pos (bd γ₀) (fun u => gridRound h (pos u) ∈ 𝔊) (fun u => bd (gridRound h (pos u))) δ m γ with hyn
  have hρpos : 0 < ρ := hρ ▸ gridRadius_pos hd hh
  have hzγ : ‖z - γ₀‖ ≤ ρ / 2 := hρ ▸ norm_sub_gridRound_le hh z
  have hzB : z ∈ ball γ₀ ρ := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hγ₀range : γ₀ ∈ range (gridPoint (d := d) h) := gridRound_mem_range h z
  have hγ₀U : ‖γ₀ - z‖ < ρ := by
    rw [norm_sub_rev]
    linarith
  have hγ₀𝔊 : γ₀ ∈ 𝔊 := hgrid _ hγ₀range ⟨z, hzU, by linarith⟩
  have hγ₀S : γ₀ ∈ S := mem_thickening_iff.2 ⟨z, hzU, by rwa [dist_eq_norm]⟩
  obtain ⟨hB₁, hB₂⟩ := ClockPath.bmChain_facts (A := A) hDo hf hh hρ hd hf0 (hUD hzU) hzB (hball _ hγ₀𝔊) hball m
  obtain ⟨hW₁, hW₂⟩ := walkChain_facts pos hrc h0 hγbad hphase
  obtain ⟨hcount, hclose⟩ := chainVariable_close hη₁ hη₁1 hvar
  set t := bmTime (ball γ₀ ρ) h ρ 𝔊 f with ht
  set K := chainStepCount h γ₀ S y with hKdef
  set ω := chainOmega h γ₀ y with hω
  set ωn := chainOmega h γ₀ yn with hωn
  set xk := chainPos z y with hxk
  set xn := chainPos (pos v₀) yn with hxn
  have hKω : ω K ∉ S := firstIndex_spec (p := fun k => chainOmega h γ₀ y k ∉ S) hK
  have hKlt : ∀ k < K, ω k ∈ S := fun k hk => not_not.1 (not_of_lt_firstIndex (p := fun k => chainOmega h γ₀ y k ∉ S) hk)
  have hKn : ωn K ∉ S := by
    have hlt : chainStepCount h γ₀ S yn < m + 1 := by rw [hcount]; exact hK
    have := firstIndex_spec (p := fun k => chainOmega h γ₀ yn k ∉ S) hlt
    rwa [show firstIndex (fun k => chainOmega h γ₀ yn k ∉ S) (m + 1) = K from hcount] at this
  have hK0 : K ≠ 0 := by
    intro hK0
    rw [hK0] at hKω
    exact hKω hγ₀S
  obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have hKm : K ≤ m := by omega
  have hrangeω : ∀ k ≤ m + 2, ω k ∈ range (gridPoint (d := d) h) := fun k hk => chainOmega_mem_range γ₀ hγ₀range y hk
  have hrangeωn : ∀ k ≤ m + 2, ωn k ∈ range (gridPoint (d := d) h) := fun k hk => chainOmega_mem_range γ₀ hγ₀range yn hk
  have hnear : ∀ k, 0 < k → k ≤ m + 2 → ‖xk k - ω k‖ ≤ ρ / 2 := by
    intro k hk₀ hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hρ]
    exact norm_chainPos_sub_chainOmega_le hh z γ₀ y (by omega)
  have hnearn : ∀ k, 0 < k → k ≤ m + 2 → ‖xn k - ωn k‖ ≤ ρ / 2 := by
    intro k hk₀ hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hρ]
    exact norm_chainPos_sub_chainOmega_le hh (pos v₀) γ₀ yn (by omega)
  have hTval : ∀ k ≤ m + 2, chainTime y k = A f (t k) := fun k hk => (hB₁ k hk).2.2.2
  have hxval : ∀ k ≤ m + 2, xk k = f (t k) := fun k hk => (hB₁ k hk).2.2.1
  have htT : ∀ k ≤ m + 2, t k ≤ (pathExitTime D f).toNNReal := fun k hk =>
    ENNReal.le_toNNReal_of_coe_le (hB₁ k hk).1.le hf.exit_ne_top
  have hstep : ∀ k ≤ m + 1, ω k ∈ 𝔊 → ‖xk (k + 1) - ω k‖ ≤ ρ := by
    intro k hk hmem
    have hs := (hB₂ k hk).2 (Or.inl hmem) (t (k + 1)) ⟨(hB₂ k hk).1, le_rfl⟩
    rw [mem_closedBall, dist_eq_norm] at hs
    rwa [hxval (k + 1) (by omega)]
  -- Paper Lemma 7.C(c)
  have hgeom := chain_geometry (U := U) (𝔊 := 𝔊) (x := xk) (ω := ω) hρpos (K := K')
    (by
      obtain ⟨u, hu, hlt⟩ := mem_thickening_iff.1 (hKlt K' (by omega))
      exact ⟨u, hu, by rwa [← dist_eq_norm]⟩)
    (fun k _ hk hc => hgrid _ (hrangeω k (by omega)) hc)
    (fun k hk₁ hk₂ => hnear k (by omega) (by omega))
    (fun k _ hk₂ hmem => hstep k (by omega) hmem)
  obtain ⟨hg₁, hg₂, hg₃, hg₄, hg₅, hg₆, hg₇⟩ := hgeom
  have hnearU : ∀ k ≤ K + 2, ∃ u ∈ U, ‖ω k - u‖ < 5.5 * ρ := by
    intro k hk
    by_cases hkK : k < K
    · obtain ⟨u, hu, hlt⟩ := mem_thickening_iff.1 (hKlt k hkK)
      refine ⟨u, hu, ?_⟩
      rw [← dist_eq_norm]
      linarith
    · have hcases : k = K' + 1 ∨ k = K' + 2 ∨ k = K' + 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact hg₁
      · exact hg₂
      · exact hg₃
  have hω𝔊 : ∀ k ≤ K + 1, ω k ∈ 𝔊 := by
    intro k hk
    obtain ⟨u, hu, hlt⟩ := hnearU k (by omega)
    exact hgrid _ (hrangeω k (by omega)) ⟨u, hu, by linarith⟩
  have hωn𝔊 : ∀ k ≤ K + 1, ωn k ∈ 𝔊 := by
    intro k hk
    cases k with
    | zero => exact hγ₀𝔊
    | succ j =>
      obtain ⟨u, hu, hlt⟩ := hnearU (j + 1) (by omega)
      refine hgrid _ (hrangeωn (j + 1) (by omega)) ⟨u, hu, ?_⟩
      have h₁ := hnear (j + 1) (by omega) (by omega)
      have h₂ := hnearn (j + 1) (by omega) (by omega)
      have h₃ := (hclose (j + 1) (by omega)).1
      rw [dist_eq_norm] at h₃
      calc ‖ωn (j + 1) - u‖ = ‖(ω (j + 1) - u) + (xk (j + 1) - ω (j + 1)) + (xn (j + 1) - xk (j + 1)) - (xn (j + 1) - ωn (j + 1))‖ := by
            congr 1
            abel
        _ ≤ ‖ω (j + 1) - u‖ + ‖xk (j + 1) - ω (j + 1)‖ + ‖xn (j + 1) - xk (j + 1)‖ + ‖xn (j + 1) - ωn (j + 1)‖ :=
            (norm_sub_le _ _).trans (add_le_add_left norm_add₃_le _)
        _ < 12 * ρ := by linarith
  -- the times of `G₃`
  set Tin := (pathExitTime (innerDomain U (11 * ρ)) f).toNNReal with hTin
  set Tth := (pathExitTime (thickening (11 * ρ) U) f).toNNReal with hTth
  set TD := (pathExitTime D f).toNNReal with hTD
  have hinnerU : innerDomain U (11 * ρ) ⊆ U := by
    intro p hp
    by_contra hpU
    have h₀ : infDist p Uᶜ = 0 := infDist_zero_of_mem hpU
    have hp' : 11 * ρ < infDist p Uᶜ := hp
    linarith
  have hUthick : U ⊆ thickening (11 * ρ) U := self_subset_thickening (by positivity) U
  have hfinth : pathExitTime (thickening (11 * ρ) U) f ≠ ⊤ :=
    ne_top_of_le_ne_top hf.exit_ne_top (pathExitTime_mono hthick f)
  have hfinin : pathExitTime (innerDomain U (11 * ρ)) f ≠ ⊤ :=
    ne_top_of_le_ne_top hfinth (pathExitTime_mono (hinnerU.trans hUthick) f)
  have hTthD : Tth ≤ TD := ENNReal.toNNReal_mono hf.exit_ne_top (pathExitTime_mono hthick f)
  have hTinth : Tin ≤ Tth := ENNReal.toNNReal_mono hfinth (pathExitTime_mono (hinnerU.trans hUthick) f)
  have hXapply : ∀ q, timeChangedPath D A f q = f (clockTime (A f) TD q) := fun q =>
    timeChangedPath_apply_of_isClock hf.exit_ne_top hf.clock q
  have hc := hf.clock
  have hK_le : t K ≤ Tth := by
    by_contra hcon
    have hlt : Tth < t K := not_le.1 hcon
    have hnot : (0 : Euc d) + f (continuousExitTime (thickening (11 * ρ) U) 0 f).toNNReal ∉ thickening (11 * ρ) U :=
      continuousExitTime_not_mem isOpen_thickening hfinth
    rw [zero_add] at hnot
    have hnot' : f Tth ∉ thickening (11 * ρ) U := hnot
    obtain ⟨j, hj, hj₁, hj₂⟩ := exists_mem_Icc_of_le_of_le (t := fun i => (t i : ℝ)) (N := K) (r := (Tth : ℝ)) (by omega)
      (by
        have : t 0 = 0 := rfl
        rw [this]
        exact Tth.2) (NNReal.coe_le_coe.2 hlt.le)
    have hmem := (hB₂ j (by omega)).2 (Or.inl (hω𝔊 j (by omega))) Tth ⟨NNReal.coe_le_coe.1 hj₁, NNReal.coe_le_coe.1 hj₂⟩
    obtain ⟨u, hu, hlt'⟩ := mem_thickening_iff.1 (hKlt j hj)
    refine hnot' (mem_thickening_iff.2 ⟨u, hu, ?_⟩)
    have := dist_triangle (f Tth) (ω j) u
    rw [mem_closedBall] at hmem
    linarith
  refine ChainComparison.deltaBound (K := K) (T := chainTime y) (Tn := chainTime yn) (xk := xk) (xn := xn) (ω := ω) (ωn := ωn)
    (R := A f Tin) (S' := A f Tth) (ρ := ρ) (a := a) (r := r) (ε := ε) ?_ hUo
  refine
  { T_zero := chainTime_zero y
    Tn_zero := chainTime_zero yn
    Tn_mono := fun k hk => chainTime_mono yn (by omega)
    gap := fun k hk => ?_
    time_close := fun k hk => ?_
    time_lt := ?_
    pos_close := fun k hk => ?_
    r_nonneg := hr.le
    X_near := fun k hk s hs => ?_
    X_val := fun k hk => ?_
    walk_near := fun k hk s hs u hu => hW₂ k (by omega) (hωn𝔊 k hk) s hs.1 hs.2 u hu
    walk_val := fun k hk => ?_
    hold := hhold
    adj := hadj
    a_nonneg := ha0
    a_lt := ha
    ρ_pos := hρpos
    X_exit := ?_
    walk_exit := ?_
    inner := fun q hq => ?_
    osc := fun s s' hs hs' => ?_
    K_le := hc.mono hK_le |>.trans' ?_
    ten_le := hnum₁
    four_le := hnum₂ }
  · -- `gap`
    have hk' : k < m + 2 := by omega
    have hallowed : AllowedStep h γ₀ S y k := fun j hj => hKlt j (by omega)
    have := hsmall ⟨k, hk'⟩ hallowed
    rw [chainTime_succ y hk']
    push_cast
    linarith
  · -- `time_close`
    have := (hclose k (by omega)).2
    rw [NNReal.dist_eq] at this
    linarith
  · -- `time_lt`
    have h₁ := (hclose K (by omega)).2
    rw [NNReal.dist_eq, abs_lt] at h₁
    have hallowedK : AllowedStep h γ₀ S y K := fun j hj => hKlt j (by omega)
    have h₂ := hsmall ⟨K, by omega⟩ hallowedK
    have h₃ : ((chainTime y (K + 1) : ℝ≥0) : ℝ) = chainTime y K + (y ⟨K, by omega⟩).2 := by
      rw [chainTime_succ y (by omega)]
      push_cast
      rfl
    have h₂' : r < ((y ⟨K, by omega⟩).2 : ℝ) := h₂
    rw [h₃]
    linarith [h₁.2]
  · -- `pos_close`
    have := (hclose k (by omega)).1
    rw [dist_comm, dist_eq_norm] at this
    linarith
  · -- `X_near`
    have hclock := hc.clockTime_mem_Icc (a := t k) (b := t (k + 1)) (t := s) (htT (k + 1) (by omega))
      (by rw [← hTval k (by omega)]; exact hs.1) (hB₂ k (by omega)).1 (by rw [← hTval (k + 1) (by omega)]; exact hs.2)
    have hmem := (hB₂ k (by omega)).2 (Or.inl (hω𝔊 k hk)) _ hclock
    rw [mem_closedBall, dist_eq_norm] at hmem
    rw [hXapply]
    exact hmem
  · -- `X_val`
    rw [hTval k (by omega), timeChangedPath_clock hf.exit_ne_top hf.clock (htT k (by omega)), hxval k (by omega)]
  · -- `walk_val`
    obtain ⟨u, hu, hp⟩ := hW₁ k (by omega)
    exact ⟨u, hu, hp.symm⟩
  · -- `X_exit`
    intro hmem
    refine hKω (mem_thickening_iff.2 ⟨xk K, hmem, ?_⟩)
    have := hnear K (by omega) (by omega)
    rw [dist_eq_norm, norm_sub_rev]
    linarith
  · -- `walk_exit`
    intro u hu
    rw [dist_eq_norm]
    refine half_le_norm_sub_of_forall_le (hnearn K (by omega) (by omega)) ?_
    by_contra hcon
    exact hKn (mem_thickening_iff.2 ⟨u, hu, by rw [dist_eq_norm]; exact not_le.1 hcon⟩)
  · -- `inner`
    have hqT : q ≤ A f TD := hq.le.trans (hc.mono (hTinth.trans hTthD))
    have hval := hc.clock_clockTime hqT
    have hlt : clockTime (A f) TD q < Tin := by
      by_contra hcon
      have hle := hc.mono (not_lt.1 hcon)
      rw [hval] at hle
      exact absurd hq (not_lt.2 hle)
    have hmem : f (clockTime (A f) TD q) ∈ innerDomain U (11 * ρ) := by
      refine mem_of_lt_pathExitTime ?_
      rw [← ENNReal.coe_toNNReal hfinin]
      exact ENNReal.coe_lt_coe.2 hlt
    rw [hXapply]
    have hinner : ∀ p, 11 * ρ > dist p (f (clockTime (A f) TD q)) → p ∈ U := by
      intro p hp
      by_contra hpU
      have h₁ : infDist (f (clockTime (A f) TD q)) Uᶜ ≤ dist (f (clockTime (A f) TD q)) p := infDist_le_dist_of_mem hpU
      have h₂ : 11 * ρ < infDist (f (clockTime (A f) TD q)) Uᶜ := hmem
      rw [dist_comm] at h₁
      linarith
    exact ⟨hinnerU hmem, hinner⟩
  · -- `osc`
    have hc₁ := hc.clockTime_mem_Icc hTthD hs.1 hTinth hs.2
    have hc₂ := hc.clockTime_mem_Icc hTthD hs'.1 hTinth hs'.2
    rw [hXapply, hXapply]
    exact hosc _ hc₁ _ hc₂
  · -- `K_le`
    rw [hTval K (by omega)]

end ParameterizedWalk
