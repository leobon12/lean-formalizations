import OddDimQuantumCones.MsMain
import OddDimQuantumCones.WiInst

/-!
# Theorem 7.3: the memory process

`theorem73_of` together with the Wiener integrals of `WiInst`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OddDimQuantumCones.Ms

theorem stW76 {d : ℕ} (hd : 3 ≤ d) : StW76 d := fun _ _ _ _ hB t r => Wi.isWienerIntegral_Mt hd hB t r.coe_nonneg

theorem stW77 {d : ℕ} (hd : 3 ≤ d) : StW77 d := fun _ _ _ _ hW u r =>
  Wi.isWienerIntegral_pwzH hd hW u.coe_nonneg r.coe_nonneg

theorem stW78 {d : ℕ} (hd : 3 ≤ d) : StW78 d := fun _ _ _ _ hW u => Wi.isWienerIntegral_Lam hd hW u.coe_nonneg

/-- **Theorem 7.3**: the memory profile `M_t` has a jointly continuous version, evolves by (7.7) and (7.8), and `M` and `(S, M)`
are time-homogeneous Markov processes. -/
theorem theorem73 (d : ℕ) (hd : 2 < d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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
        ∀ (x : ℝ) (m : C(ℝ≥0, ℝ)) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {W : Ω' → C(ℝ, ℝ)},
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
            ∀ u : ℝ≥0, P'.map (fun ω => Y ω u) = κ u m ∧ P'.map (fun ω => (X ω u, Y ω u)) = κ' u (x, m) :=
  theorem73_of d hd (stW76 hd) (stW77 hd) (stW78 hd) (stW77 hd) (stW78 hd) hB

end OddDimQuantumCones.Ms
