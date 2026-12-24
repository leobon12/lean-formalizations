import OddDimQuantumCones.Frozen.IsWienerIntegral
import OddDimQuantumCones.MmFiltration
import OddDimQuantumCones.MkMarkov
import OddDimQuantumCones.MkSemigroup

/-!
# Theorem 7.3: evolution from any initial state, and assembly

`initial_state` is the last sentence of Theorem 7.3; `theorem73_of` proves the theorem from the three Wiener integrals (7.6),
(7.7) and (7.8), which are proved in `WiInst`. The Markov property and the semigroup identities are in `MkMarkov` and
`MkSemigroup`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OddDimQuantumCones.Ms

open GMCTilings GMCTilings.Forgetting OddDimQuantumCones.Mm

universe u v

/-! ### The three Wiener integrals, as propositions -/

/-- (7.6): `M_t(r)` is the Wiener integral of `-1_{s ≤ t} H_d(r + t - s)`. -/
def StW76 (d : ℕ) : Prop :=
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (B : Ω → C(ℝ, ℝ)), LBMHigherDim.Copy.IsBMPath B P →
    ∀ (t : ℝ) (r : ℝ≥0), IsWienerIntegral B
      (fun s => -(Set.Iic t).indicator
        (fun s => 1 - (1 - Real.exp (-2 * ((r : ℝ) + t - s))) ^ (((d : ℝ) - 2) / 2)) s)
      (fun ω => Mt d (B ω) t r) P

/-- The noise term of (7.7): the pathwise `pwzH d r u` is the Wiener integral of `H_d(r + u - v)` over `[0, u]`. -/
def StW77 (d : ℕ) : Prop :=
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (W : Ω → C(ℝ, ℝ)), LBMHigherDim.Copy.IsBMPath W P →
    ∀ u r : ℝ≥0, IsWienerIntegral W
      ((Set.Icc 0 (u : ℝ)).indicator
        (fun v => 1 - (1 - Real.exp (-2 * ((r : ℝ) + u - v))) ^ (((d : ℝ) - 2) / 2)))
      (fun ω => pwzH d r u (W ω)) P

/-- The noise term of (7.8): the pathwise `Lam d u` is the Wiener integral of `K_d(u - v)` over `[0, u]`. -/
def StW78 (d : ℕ) : Prop :=
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (W : Ω → C(ℝ, ℝ)), LBMHigherDim.Copy.IsBMPath W P →
    ∀ u : ℝ≥0, IsWienerIntegral W
      ((Set.Icc 0 (u : ℝ)).indicator (fun v => (1 - Real.exp (-2 * ((u : ℝ) - v))) ^ (((d : ℝ) - 2) / 2)))
      (fun ω => Lam d u (W ω)) P

/-- `IsWienerIntegral` does not see null sets. -/
theorem wiener_congr {Ω : Type*} [MeasurableSpace Ω] {B : Ω → C(ℝ, ℝ)} {f : ℝ → ℝ} {I J : Ω → ℝ} {P : Measure Ω}
    (h : IsWienerIntegral B f I P) (hIJ : I =ᵐ[P] J) : IsWienerIntegral B f J P := by
  refine ⟨h.1, h.2.1, h.2.2.1.congr hIJ, fun n a b c hab => ?_⟩
  rw [← h.2.2.2 n a b c hab]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hIJ] with ω hω
  rw [hω]

/-! ### The evolution from any initial state -/

/-- For a path which vanishes at `0`, the increments after `0` are the path on `[0, ∞)`. -/
theorem futAt_zero_eq {w : C(ℝ, ℝ)} (h0 : w 0 = 0) (u : ℝ≥0) : ∀ v ∈ Set.Icc (0 : ℝ) u, w v = futAt 0 w v :=
  fun v hv => by rw [futAt_apply_of_nonneg 0 w hv.1, zero_add, h0, sub_zero]

/-- **Evolution from any initial state**: from every initial state `(x, m)` and for every two-sided Brownian motion `W`, the
equations (7.7), (7.8) have a solution with jointly continuous profiles, whose laws are the kernels. -/
theorem initial_state {d : ℕ} (hd : 3 ≤ d) (h77 : StW77.{v} d) (h78 : StW78.{v} d)
    (x : ℝ) (m : C(ℝ≥0, ℝ)) {Ω' : Type v} [MeasurableSpace Ω'] {P' : Measure Ω'} {W : Ω' → C(ℝ, ℝ)}
    (hW : LBMHigherDim.Copy.IsBMPath W P') :
    ∃ (X : Ω' → ℝ≥0 → ℝ) (Y : Ω' → ℝ≥0 → C(ℝ≥0, ℝ)),
      (∀ u, Measurable fun ω => X ω u) ∧ (∀ u, Measurable fun ω => Y ω u) ∧
      (∀ ω, Continuous fun p : ℝ≥0 × ℝ≥0 => Y ω p.1 p.2) ∧
      (∀ u r : ℝ≥0, IsWienerIntegral W
        ((Set.Icc 0 (u : ℝ)).indicator
          (fun v => 1 - (1 - Real.exp (-2 * ((r : ℝ) + u - v))) ^ (((d : ℝ) - 2) / 2)))
        (fun ω => m (r + u) - Y ω u r) P') ∧
      (∀ u : ℝ≥0, IsWienerIntegral W
        ((Set.Icc 0 (u : ℝ)).indicator (fun v => (1 - Real.exp (-2 * ((u : ℝ) - v))) ^ (((d : ℝ) - 2) / 2)))
        (fun ω => X ω u - x - m u + m 0) P') ∧
      ∀ u : ℝ≥0, P'.map (fun ω => Y ω u) = memKernel d u m ∧ P'.map (fun ω => (X ω u, Y ω u)) = pairKernel d u (x, m) := by
  have hW' := isBMPath_of_copy hW
  refine ⟨fun ω u => x + m u - m 0 + Lam d u (W ω), fun ω u => memFlow d u m (W ω),
    fun u => ((measurable_Lam (u : ℝ)).comp hW.measurable).const_add _,
    fun u => (measurable_memFlow_right d u m).comp hW.measurable,
    fun ω => continuous_memFlow_joint d m (W ω), fun u r => ?_, fun u => ?_, fun u => ⟨?_, ?_⟩⟩
  · have e : (fun ω => m (r + u) - memFlow d u m (W ω) r) = fun ω => pwzH d r u (W ω) := by
      funext ω; rw [memFlow_apply hd]; ring
    rw [e]; exact h77 Ω' P' W hW u r
  · have e : (fun ω => x + m u - m 0 + Lam d u (W ω) - x - m u + m 0) = fun ω => Lam d u (W ω) := by
      funext ω; ring
    rw [e]; exact h78 Ω' P' W hW u
  · rw [← map_memFlow hW' u m]
    refine Measure.map_congr ?_
    filter_upwards [hW'.zero] with ω h0
    exact memFlow_congr (futAt_zero_eq h0 u) m
  · rw [← map_pairFlow hW' u (x, m)]
    refine Measure.map_congr ?_
    filter_upwards [hW'.zero] with ω h0
    exact pairFlow_congr (futAt_zero_eq h0 u) (x, m)

/-! ### The assembly -/

theorem theorem73_of (d : ℕ) (hd : 3 ≤ d)
    (h76 : StW76.{u} d) (h77 : StW77.{u} d) (h78 : StW78.{u} d) (h77' : StW77.{v} d) (h78' : StW78.{v} d)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω → C(ℝ, ℝ)} (hB : LBMHigherDim.Copy.IsBMPath B P) :
    ∃ M : Ω → ℝ → C(ℝ≥0, ℝ),
      -- (7.6) and the version: `M_t(r) = −∫_{−∞}^t H_d(r + t − s) dB_s` a.s.; measurable states; joint continuity
      (∀ (t : ℝ) (r : ℝ≥0), IsWienerIntegral B
        (fun s => -(Set.Iic t).indicator
          (fun s => 1 - (1 - Real.exp (-2 * ((r : ℝ) + t - s))) ^ (((d : ℝ) - 2) / 2)) s)
        (fun ω => M ω t r) P) ∧
      (∀ t : ℝ, Measurable fun ω => M ω t) ∧
      (∀ ω, Continuous fun p : ℝ × ℝ≥0 => M ω p.1 p.2) ∧
      -- (7.7): `∫_0^u H_d(r + u − v) dW_v = M_t(r + u) − M_{t+u}(r)`, `W = θ_t B`
      (∀ (t : ℝ) (u r : ℝ≥0), IsWienerIntegral (fun ω => GMCTilings.pathShift t (B ω))
        ((Set.Icc 0 (u : ℝ)).indicator
          (fun v => 1 - (1 - Real.exp (-2 * ((r : ℝ) + u - v))) ^ (((d : ℝ) - 2) / 2)))
        (fun ω => M ω t (r + u) - M ω (t + u) r) P) ∧
      -- (7.8): `∫_0^u K_d(u − v) dW_v = S_{t+u} − S_t − M_t(u) + M_t(0)`, `W = θ_t B`
      (∀ (t : ℝ) (u : ℝ≥0), IsWienerIntegral (fun ω => GMCTilings.pathShift t (B ω))
        ((Set.Icc 0 (u : ℝ)).indicator (fun v => (1 - Real.exp (-2 * ((u : ℝ) - v))) ^ (((d : ℝ) - 2) / 2)))
        (fun ω => (∫ x in Set.Ioi (0 : ℝ), LBMHigherDim.Copy.qd d x * (B ω (t + u - x) - B ω (-x))) -
          (∫ x in Set.Ioi (0 : ℝ), LBMHigherDim.Copy.qd d x * (B ω (t - x) - B ω (-x))) - M ω t u + M ω t 0) P) ∧
      -- the Markov property of `M` and of `(S, M)`, the kernels, and the evolution from any initial state
      ∃ (κ : ℝ≥0 → Kernel C(ℝ≥0, ℝ) C(ℝ≥0, ℝ)) (κ' : ℝ≥0 → Kernel (ℝ × C(ℝ≥0, ℝ)) (ℝ × C(ℝ≥0, ℝ))),
        (∀ u, IsMarkovKernel (κ u)) ∧ (∀ u, IsMarkovKernel (κ' u)) ∧
        (∀ (t : ℝ) (u : ℝ≥0) (A : Set C(ℝ≥0, ℝ)), MeasurableSet A →
          condExp (MeasurableSpace.comap (fun ω (p : Set.Iic t × Set.Iic t) => B ω p.1 - B ω p.2)
              MeasurableSpace.pi) P (fun ω => A.indicator (fun _ => (1 : ℝ)) (M ω (t + u)))
            =ᵐ[P] fun ω => (κ u (M ω t)).real A) ∧
        (∀ (t u : ℝ≥0) (A : Set (ℝ × C(ℝ≥0, ℝ))), MeasurableSet A →
          condExp (MeasurableSpace.comap (fun ω (p : Set.Iic (t : ℝ) × Set.Iic (t : ℝ)) => B ω p.1 - B ω p.2)
              MeasurableSpace.pi) P
            (fun ω => A.indicator (fun _ => (1 : ℝ))
              (∫ x in Set.Ioi (0 : ℝ), LBMHigherDim.Copy.qd d x * (B ω (t + u - x) - B ω (-x)), M ω (t + u)))
            =ᵐ[P] fun ω => (κ' u (∫ x in Set.Ioi (0 : ℝ), LBMHigherDim.Copy.qd d x * (B ω (t - x) - B ω (-x)),
              M ω t)).real A) ∧
        (∀ u v : ℝ≥0, κ (u + v) = Kernel.comp (κ v) (κ u)) ∧
        (∀ u v : ℝ≥0, κ' (u + v) = Kernel.comp (κ' v) (κ' u)) ∧
        ∀ (x : ℝ) (m : C(ℝ≥0, ℝ)) {Ω' : Type v} [MeasurableSpace Ω'] {P' : Measure Ω'} {W : Ω' → C(ℝ, ℝ)},
          LBMHigherDim.Copy.IsBMPath W P' →
          ∃ (X : Ω' → ℝ≥0 → ℝ) (Y : Ω' → ℝ≥0 → C(ℝ≥0, ℝ)),
            (∀ u, Measurable fun ω => X ω u) ∧ (∀ u, Measurable fun ω => Y ω u) ∧
            (∀ ω, Continuous fun p : ℝ≥0 × ℝ≥0 => Y ω p.1 p.2) ∧
            (∀ u r : ℝ≥0, IsWienerIntegral W
              ((Set.Icc 0 (u : ℝ)).indicator
                (fun v => 1 - (1 - Real.exp (-2 * ((r : ℝ) + u - v))) ^ (((d : ℝ) - 2) / 2)))
              (fun ω => m (r + u) - Y ω u r) P') ∧
            (∀ u : ℝ≥0, IsWienerIntegral W
              ((Set.Icc 0 (u : ℝ)).indicator (fun v => (1 - Real.exp (-2 * ((u : ℝ) - v))) ^ (((d : ℝ) - 2) / 2)))
              (fun ω => X ω u - x - m u + m 0) P') ∧
            ∀ u : ℝ≥0, P'.map (fun ω => Y ω u) = κ u m ∧ P'.map (fun ω => (X ω u, Y ω u)) = κ' u (x, m) := by
  have hB' := isBMPath_of_copy hB
  have hpoly := hB'.ae_polyGrowth
  have hshift : ∀ t : ℝ, LBMHigherDim.Copy.IsBMPath (fun ω => GMCTilings.pathShift t (B ω)) P := fun t =>
    have h := hB'.pathShift t
    ⟨h.1, h.2, h.3, h.4, h.5⟩
  refine ⟨fun ω t => memVer d (B ω) t, fun t r => ?_, fun t => (measurable_memVer d t).comp hB.measurable,
    fun ω => continuous_memVer_joint d (B ω), fun t u r => ?_, fun t u => ?_, memKernel d, pairKernel d,
    fun u => inferInstance, fun u => inferInstance, Mk.condExp_indicator_memVer hd hB',
    Mk.condExp_indicator_pair hd hB', Mk.memKernel_add hd, Mk.pairKernel_add hd,
    fun x m _ _ _ _ hW => initial_state hd h77' h78' x m hW⟩
  · refine wiener_congr (h76 Ω P B hB t r) ?_
    filter_upwards [hpoly] with ω hω
    exact (memVer_apply hd hω t r).symm
  · refine wiener_congr (h77 Ω P _ (hshift t) u r) ?_
    filter_upwards [hpoly] with ω hω
    exact (memVer_sub hd hω t u r).symm
  · refine wiener_congr (h78 Ω P _ (hshift t) u) ?_
    filter_upwards [hpoly] with ω hω
    exact (Sd_sub_memVer hd hω t u).symm

end OddDimQuantumCones.Ms
