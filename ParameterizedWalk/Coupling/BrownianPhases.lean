import ParameterizedWalk.Coupling.BrownianStepCount
import ParameterizedWalk.Coupling.TimeChange
import ParameterizedWalk.Coupling.WalkPhases
import ParameterizedWalk.Joint.KillingFunction

/-!
# The path of `B` along its chain (Paper Lemma 7.C(c) and the proof of Theorem 7.1)

Blueprint W4 §7, *The continuous chain*: for a path `f` on which the PCAF is a clock and additive, the tuple `bmChainTuple` of the blueprint's chain is `(f(t_k), A_{t_k} - A_{t_{k-1}})`, for the exit times `t_k` of the
successive grid balls. All facts are pathwise.

* `bmPhase`, `gridExit`, `bmTime`;
* `bmChain_facts`: `t_k < τ_D`, `x_k = f(t_k)`, `T_k = A_{t_k}`, and `f` stays in `B̄_ρ(ω_k)` on `[t_k, t_{k+1}]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
open Classical

open BouRabeeGwynne

namespace ParameterizedWalk

variable {d : ℕ}

/-- The time of a step of the chain: the exit time from `B_ρ(ϖ(g 0))` if `ϖ(g 0)` is in the grid, and `0` otherwise. -/
noncomputable def gridExit (h ρ : ℝ) (𝔊 : Set (Euc d)) (g : BrownianPath d) : ℝ≥0 :=
  if gridRound h (g 0) ∈ 𝔊 then exitNN (ball (gridRound h (g 0)) ρ) g else 0

/-- The path after `k` steps of the chain. -/
noncomputable def bmPhase (W : Set (Euc d)) (h ρ : ℝ) (𝔊 : Set (Euc d)) (k : ℕ) (f : BrownianPath d) : BrownianPath d :=
  match k with
  | 0 => f
  | k + 1 => (gridShift h ρ 𝔊)^[k] (ballShift W f)

/-- The exit times `t_k`. -/
noncomputable def bmTime (W : Set (Euc d)) (h ρ : ℝ) (𝔊 : Set (Euc d)) (f : BrownianPath d) : ℕ → ℝ≥0
  | 0 => 0
  | 1 => exitNN W f
  | k + 2 => bmTime W h ρ 𝔊 f (k + 1) + gridExit h ρ 𝔊 (bmPhase W h ρ 𝔊 (k + 1) f)

lemma bmPhase_succ_succ (W : Set (Euc d)) (h ρ : ℝ) (𝔊 : Set (Euc d)) (k : ℕ) (f : BrownianPath d) :
    bmPhase W h ρ 𝔊 (k + 2) f = gridShift h ρ 𝔊 (bmPhase W h ρ 𝔊 (k + 1) f) := by
  simp only [bmPhase, Function.iterate_succ_apply']

lemma bmChainTuple_zero (A : BrownianPath d → ℝ≥0 → ℝ≥0) (W : Set (Euc d)) (h ρ : ℝ) (𝔊 : Set (Euc d)) (m : ℕ) (f : BrownianPath d) :
    bmChainTuple A W h ρ 𝔊 m f 0 = ballVal A W f := rfl

lemma bmChainTuple_succ (A : BrownianPath d → ℝ≥0 → ℝ≥0) (W : Set (Euc d)) (h ρ : ℝ) (𝔊 : Set (Euc d)) (m : ℕ) (f : BrownianPath d)
    (i : Fin (m + 1)) : bmChainTuple A W h ρ 𝔊 m f i.succ = gridVal A h ρ 𝔊 (bmPhase W h ρ 𝔊 (i + 1) f) := by
  change stepValues (gridVal A h ρ 𝔊) (gridShift h ρ 𝔊) i (ballShift W f) = _
  rw [stepValues_eq_iterate]
  rfl

lemma shiftPath_zero (f : BrownianPath d) : shiftPath 0 f = f := by
  ext t
  simp [shiftPath]

lemma shiftPath_shiftPath (s t : ℝ≥0) (f : BrownianPath d) : shiftPath s (shiftPath t f) = shiftPath (t + s) f := by
  refine ContinuousMap.ext fun r => ?_
  simp [shiftPath, add_assoc]

/-- One step of the chain from a time `τ < τ_D`, by the exit from a ball with closure in `D`. -/
structure ClockPath (D : Set (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0) (f : BrownianPath d) : Prop where
  exit_ne_top : pathExitTime D f ≠ ⊤
  clock : IsClock (A f) (pathExitTime D f).toNNReal
  add : ∀ s t : ℝ≥0, (s : ℝ≥0∞) < pathExitTime D f → A f (s + t) = A f s + A (shiftPath s f) t

/-- Almost surely, a path of `B` from a point of `D` is a clock path. -/
theorem ae_clockPath {μ : Measure (Euc d)} {D : Set (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hd : 1 ≤ d) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (hA : IsRevuzPCAF D μ A) (hF : HasFullSupport D A) {x : Euc d} (hx : x ∈ D) :
    ∀ᵐ ω ∂euclideanWienerLaw d, ClockPath D A (startAt x ω) := by
  filter_upwards [ae_isClock hd hDo hDb hA hF hx, hA.pathwise x hx] with ω ⟨h₁, h₂⟩ h₃
  exact ⟨h₁, h₂, h₃.2.2.2.2⟩

namespace ClockPath

variable {D : Set (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0} {f : BrownianPath d}

lemma continuous_shift (hf : ClockPath D A f) {τ : ℝ≥0} (hτ : (τ : ℝ≥0∞) < pathExitTime D f) : Continuous (A (shiftPath τ f)) := by
  have heq : A (shiftPath τ f) = fun t => A f (τ + t) - A f τ := by
    ext1 t
    rw [hf.add τ t hτ, add_tsub_cancel_left]
  rw [heq]
  exact (hf.clock.cont.comp (continuous_const.add continuous_id)).sub continuous_const

/-- The step of a chain, by the exit from `W` with `closure W ⊆ D`. -/
theorem step (hDo : IsOpen D) (hf : ClockPath D A f) (h0 : f 0 ∈ D) {τ : ℝ≥0} (hτ : (τ : ℝ≥0∞) < pathExitTime D f) {W : Set (Euc d)} (hWo : IsOpen W)
    (hWD : closure W ⊆ D) (hg : f τ ∈ W) :
    (((τ + exitNN W (shiftPath τ f) : ℝ≥0) : ℝ≥0∞) < pathExitTime D f) ∧
    A f (τ + exitNN W (shiftPath τ f)) = A f τ + clockAt A (shiftPath τ f) (exitNN W (shiftPath τ f)) ∧
    (∀ s ≤ exitNN W (shiftPath τ f), f (τ + s) ∈ closure W) := by
  set g := shiftPath τ f with hgdef
  have hgapply : ∀ s, g s = f (τ + s) := fun s => rfl
  have hg0 : g 0 ∈ W := by simpa [hgapply] using hg
  have hadd := add_pathExitTime_shiftPath hτ
  have hDg : pathExitTime D g ≠ ⊤ := by
    intro htop
    rw [← hgdef, htop, add_top] at hadd
    exact hf.exit_ne_top hadd.symm
  have hWD' : W ⊆ D := subset_closure.trans hWD
  have hWg : pathExitTime W g ≠ ⊤ := ne_top_of_le_ne_top hDg (pathExitTime_mono hWD' g)
  have hcoe : ((exitNN W g : ℝ≥0) : ℝ≥0∞) = pathExitTime W g := ENNReal.coe_toNNReal hWg
  have hclosure : ∀ s ≤ exitNN W g, f (τ + s) ∈ closure W := by
    intro s hs
    rw [← hgapply]
    exact mem_closure_of_le_pathExitTime hWo hg0 (by rw [← hcoe]; exact ENNReal.coe_le_coe.2 hs)
  refine ⟨?_, ?_, hclosure⟩
  · have hle : ((τ + exitNN W g : ℝ≥0) : ℝ≥0∞) ≤ pathExitTime D f := by
      rw [← hadd, ENNReal.coe_add, hcoe, ← hgdef]
      gcongr
      exact pathExitTime_mono hWD' g
    refine lt_of_le_of_ne hle fun heq => ?_
    have hfr := continuousExitTime_mem_frontier (z := 0) (ω := f) hDo (by simpa using h0) (by
      change pathExitTime D f ≠ ⊤
      exact hf.exit_ne_top)
    have htval : (continuousExitTime D 0 f).toNNReal = τ + exitNN W g := by
      change (pathExitTime D f).toNNReal = _
      rw [← heq, ENNReal.toNNReal_coe]
    rw [htval] at hfr
    have hmem : (0 : Euc d) + f (τ + exitNN W g) ∈ D := by
      rw [zero_add]
      exact hWD (hclosure _ le_rfl)
    rw [hDo.frontier_eq] at hfr
    exact hfr.2 hmem
  · rw [clockAt_eq_of_continuous (hf.continuous_shift hτ)]
    exact hf.add τ _ hτ

/-- **The path along its chain**: for a clock path from `z`, with the first ball `B_ρ(γ₀) ∋ z` and all the balls of the grid having closure in `D`:
`t_k < τ_D`, `x_k = f(t_k)`, `T_k = A_{t_k}`, and `f` stays in `B̄_ρ(ω_k)` on `[t_k, t_{k+1}]`, if `ω_k` is in the grid. -/
theorem bmChain_facts (hDo : IsOpen D) (hf : ClockPath D A f) {z γ₀ : Euc d} {h ρ : ℝ} (hh : 0 < h) (hρ : ρ = gridRadius d h) (hd : 0 < d) {𝔊 : Set (Euc d)}
    (hz : f 0 = z) (hzD : z ∈ D) (hzB : z ∈ ball γ₀ ρ) (hγ₀ : closedBall γ₀ ρ ⊆ D) (h𝔊 : ∀ γ ∈ 𝔊, closedBall γ ρ ⊆ D) (m : ℕ) :
    (∀ k ≤ m + 2, ((bmTime (ball γ₀ ρ) h ρ 𝔊 f k : ℝ≥0) : ℝ≥0∞) < pathExitTime D f ∧
      bmPhase (ball γ₀ ρ) h ρ 𝔊 k f = shiftPath (bmTime (ball γ₀ ρ) h ρ 𝔊 f k) f ∧
      chainPos z (bmChainTuple A (ball γ₀ ρ) h ρ 𝔊 m f) k = f (bmTime (ball γ₀ ρ) h ρ 𝔊 f k) ∧
      chainTime (bmChainTuple A (ball γ₀ ρ) h ρ 𝔊 m f) k = A f (bmTime (ball γ₀ ρ) h ρ 𝔊 f k)) ∧
    ∀ k ≤ m + 1, bmTime (ball γ₀ ρ) h ρ 𝔊 f k ≤ bmTime (ball γ₀ ρ) h ρ 𝔊 f (k + 1) ∧
      (chainOmega h γ₀ (bmChainTuple A (ball γ₀ ρ) h ρ 𝔊 m f) k ∈ 𝔊 ∨ k = 0 →
        ∀ s ∈ Icc (bmTime (ball γ₀ ρ) h ρ 𝔊 f k) (bmTime (ball γ₀ ρ) h ρ 𝔊 f (k + 1)),
          f s ∈ closedBall (chainOmega h γ₀ (bmChainTuple A (ball γ₀ ρ) h ρ 𝔊 m f) k) ρ) := by
  set W := ball γ₀ ρ with hW
  set t := bmTime W h ρ 𝔊 f with ht
  set ψ : ℕ → BrownianPath d := fun k => bmPhase W h ρ 𝔊 k f with hψ
  set y := bmChainTuple A W h ρ 𝔊 m f with hy
  have hρpos : 0 < ρ := hρ ▸ gridRadius_pos hd hh
  have hclW : closure W ⊆ D := (closure_ball_subset_closedBall).trans hγ₀
  have hf0 : f 0 ∈ D := hz ▸ hzD
  have hchainPos : ∀ k (hk : k < m + 2), chainPos z y (k + 1) = (y ⟨k, hk⟩).1 := by
    intro k hk
    simp [chainPos, hk]
  -- the step from a phase `k + 1`
  have hval : ∀ k (hk : k ≤ m), y ⟨k + 1, by omega⟩ = gridVal A h ρ 𝔊 (ψ (k + 1)) := fun k hk =>
    bmChainTuple_succ A W h ρ 𝔊 m f ⟨k, by omega⟩
  have hgridball : ∀ {τ : ℝ≥0}, (τ : ℝ≥0∞) < pathExitTime D f → gridRound h (f τ) ∈ 𝔊 →
      closure (ball (gridRound h (f τ)) ρ) ⊆ D ∧ f τ ∈ ball (gridRound h (f τ)) ρ := by
    intro τ _ hmem
    refine ⟨closure_ball_subset_closedBall.trans (h𝔊 _ hmem), ?_⟩
    rw [mem_ball, dist_eq_norm]
    have := norm_sub_gridRound_le hh (f τ)
    rw [← hρ] at this
    linarith
  have hmain : ∀ k ≤ m + 2, ((t k : ℝ≥0) : ℝ≥0∞) < pathExitTime D f ∧ ψ k = shiftPath (t k) f ∧ chainPos z y k = f (t k) ∧
      chainTime y k = A f (t k) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, (shiftPath_zero f).symm, hz.symm, ?_⟩
      · change ((0 : ℝ≥0) : ℝ≥0∞) < _
        rw [ENNReal.coe_zero]
        exact pathExitTime_pos_of_mem hDo hf0
      · rw [chainTime_zero]
        exact hf.clock.zero.symm
    | succ k ih =>
      obtain ⟨h₁, h₂, h₃, h₄⟩ := ih (by omega)
      have hk' : k < m + 2 := by omega
      cases k with
      | zero =>
        -- the first step
        have ht0 : t 0 = 0 := rfl
        rw [ht0] at h₁ h₂ h₃ h₄
        have hzW : f 0 ∈ W := by simpa [hz] using hzB
        obtain ⟨hs₁, hs₂, -⟩ := hf.step hDo hf0 h₁ isOpen_ball hclW hzW
        simp only [shiftPath_zero, zero_add] at hs₁ hs₂
        have ht1 : t (0 + 1) = exitNN W f := rfl
        refine ⟨by rw [ht1]; exact hs₁, ?_, ?_, ?_⟩
        · rw [ht1]
          rfl
        · rw [hchainPos 0 hk', ht1]
          rfl
        · rw [chainTime_succ y hk', ht1, h₄, hs₂]
          rfl
      | succ k =>
        have hkm : k ≤ m := by omega
        have hψ' : ψ (k + 1 + 1) = gridShift h ρ 𝔊 (ψ (k + 1)) := bmPhase_succ_succ W h ρ 𝔊 k f
        have hψ0 : ψ (k + 1) 0 = f (t (k + 1)) := by
          rw [h₂, shiftPath_apply, add_zero]
        by_cases hact : gridRound h (f (t (k + 1))) ∈ 𝔊
        · obtain ⟨hcl, hmem⟩ := hgridball h₁ hact
          obtain ⟨hs₁, hs₂, -⟩ := hf.step hDo hf0 h₁ isOpen_ball hcl hmem
          have hact' : gridRound h (ψ (k + 1) 0) ∈ 𝔊 := by rwa [hψ0]
          have hexit : gridExit h ρ 𝔊 (ψ (k + 1)) = exitNN (ball (gridRound h (f (t (k + 1)))) ρ) (shiftPath (t (k + 1)) f) := by
            rw [gridExit, hψ0, h₂]
            simp [hact]
          have htnext : t (k + 1 + 1) = t (k + 1) + exitNN (ball (gridRound h (f (t (k + 1)))) ρ) (shiftPath (t (k + 1)) f) := by
            change t (k + 1) + gridExit h ρ 𝔊 (ψ (k + 1)) = _
            rw [hexit]
          have hgv : gridVal A h ρ 𝔊 (ψ (k + 1)) = ballVal A (ball (gridRound h (f (t (k + 1)))) ρ) (shiftPath (t (k + 1)) f) := by
            simp only [gridVal]
            rw [hψ0]
            simp only [hact, ↓reduceIte, h₂]
          have hgs : gridShift h ρ 𝔊 (ψ (k + 1)) = ballShift (ball (gridRound h (f (t (k + 1)))) ρ) (shiftPath (t (k + 1)) f) := by
            simp only [gridShift]
            rw [hψ0]
            simp only [hact, ↓reduceIte, h₂]
          refine ⟨by rwa [htnext], ?_, ?_, ?_⟩
          · rw [hψ', hgs, ballShift, shiftPath_shiftPath, htnext]
          · rw [hchainPos (k + 1) hk', hval k hkm, hgv, htnext]
            rfl
          · rw [chainTime_succ y hk', hval k hkm, hgv, htnext, h₄, hs₂]
            rfl
        · have hexit : gridExit h ρ 𝔊 (ψ (k + 1)) = 0 := by
            rw [gridExit, hψ0]
            simp [hact]
          have htnext : t (k + 1 + 1) = t (k + 1) := by
            change t (k + 1) + gridExit h ρ 𝔊 (ψ (k + 1)) = _
            rw [hexit, add_zero]
          have hgv : gridVal A h ρ 𝔊 (ψ (k + 1)) = (f (t (k + 1)), 0) := by
            simp only [gridVal]
            rw [hψ0]
            simp [hact]
          have hgs : gridShift h ρ 𝔊 (ψ (k + 1)) = ψ (k + 1) := by
            simp only [gridShift]
            rw [hψ0]
            simp [hact]
          refine ⟨by rwa [htnext], ?_, ?_, ?_⟩
          · rw [hψ', hgs, htnext]
            exact h₂
          · rw [hchainPos (k + 1) hk', hval k hkm, hgv, htnext]
          · rw [chainTime_succ y hk', hval k hkm, hgv, htnext, h₄, add_zero]
  refine ⟨hmain, fun k hk => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hmain k (by omega)
  cases k with
  | zero =>
    have ht0 : t 0 = 0 := rfl
    have ht1 : t 1 = exitNN W f := rfl
    rw [ht0] at h₁ ⊢
    have hzW : f 0 ∈ W := by simpa [hz] using hzB
    obtain ⟨-, -, hs₃⟩ := hf.step hDo hf0 h₁ isOpen_ball hclW hzW
    rw [shiftPath_zero] at hs₃
    refine ⟨zero_le, fun _ s hs => ?_⟩
    rw [zero_add, ht1] at hs
    have := hs₃ s hs.2
    rw [zero_add] at this
    exact closure_ball_subset_closedBall this
  | succ k =>
    have hkm : k ≤ m := by omega
    have hω : chainOmega h γ₀ y (k + 1) = gridRound h (f (t (k + 1))) := by
      rw [chainOmega_eq_gridRound h γ₀ y (show k < m + 2 by omega)]
      have hthis : chainPos γ₀ y (k + 1) = f (t (k + 1)) := by
        rw [← h₃]
        simp [chainPos, show k < m + 2 by omega]
      rw [hthis]
    have hψ0 : ψ (k + 1) 0 = f (t (k + 1)) := by
      rw [h₂, shiftPath_apply, add_zero]
    by_cases hact : gridRound h (f (t (k + 1))) ∈ 𝔊
    · obtain ⟨hcl, hmem⟩ := hgridball h₁ hact
      obtain ⟨-, -, hs₃⟩ := hf.step hDo hf0 h₁ isOpen_ball hcl hmem
      have hexit : gridExit h ρ 𝔊 (ψ (k + 1)) = exitNN (ball (gridRound h (f (t (k + 1)))) ρ) (shiftPath (t (k + 1)) f) := by
        rw [gridExit, hψ0, h₂]
        simp [hact]
      have htnext : t (k + 1 + 1) = t (k + 1) + exitNN (ball (gridRound h (f (t (k + 1)))) ρ) (shiftPath (t (k + 1)) f) := by
        change t (k + 1) + gridExit h ρ 𝔊 (ψ (k + 1)) = _
        rw [hexit]
      refine ⟨by rw [htnext]; exact le_self_add, fun _ s hs => ?_⟩
      rw [hω]
      rw [htnext] at hs
      have hsub : s - t (k + 1) ≤ exitNN (ball (gridRound h (f (t (k + 1)))) ρ) (shiftPath (t (k + 1)) f) := tsub_le_iff_left.2 hs.2
      have := hs₃ _ hsub
      rw [add_tsub_cancel_of_le hs.1] at this
      exact closure_ball_subset_closedBall this
    · have hexit : gridExit h ρ 𝔊 (ψ (k + 1)) = 0 := by
        rw [gridExit, hψ0]
        simp [hact]
      have htnext : t (k + 1 + 1) = t (k + 1) := by
        change t (k + 1) + gridExit h ρ 𝔊 (ψ (k + 1)) = _
        rw [hexit, add_zero]
      refine ⟨htnext.ge, ?_⟩
      rintro (hmem | hk0)
      · rw [hω] at hmem
        exact absurd hmem hact
      · omega

end ClockPath

end ParameterizedWalk
