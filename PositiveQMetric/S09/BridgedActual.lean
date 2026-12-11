import PositiveQMetric.S09.BridgedBernstein
import PositiveQMetric.Bridges.F0.CoordinateRealizationCanonical

/-!
# Proposition 9.3 for the actual sharp fields: the full-field realization discharged (bridged)

COORD-1 (`Bridges/F0/CoordinateRealization*.lean`) proves the shift-covariant white-noise coordinate
realization of the actual sharp fields with no input. This file instantiates the full-field
realization hypotheses `v, q, Rf, hRfm, hRf, hHX` of `network_bernstein_bridged_sharp` with it:

* `coordRf K n y = ((k ↦ coordField v (k-th sharp kernel) y), coordField v (n-th sharp kernel) y)`
  in the coordinates of the complete orthonormal sequence `v = coordBasis d`;
* `coordRf_realization`: `coordRf K n` is measurable, `S06CoordinateCovariant` with the sharp
  terminal kernel, and almost surely equals the actual sharp fields at the white-noise coordinates;
* `network_bernstein_actual_sharp`: Proposition 9.3, (9.8), on the paper's probability space for the
  actual sharp fields (`IsSharpVersion`), whose remaining hypotheses are the coarse × fine split
  `Rc, split` of SV-09.1 (relative to `coordRf`) and the block presentations `S09BlockPresentation`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The full-field coordinate realization of the sharp fields (`Xₙ = Hₙ`) in the coordinates of
`coordBasis d`. -/
def coordRf (K : NoiseKernel d) (n : ℕ) (y : Coord) : (ℕ → C(Space d, ℝ)) × C(Space d, ℝ) :=
  ((fun k => coordField (coordBasis d) (sharpKernelMap K k) y),
    coordField (coordBasis d) (sharpKernelMap K n) y)

/-- **The full-field realization of the actual sharp fields** (COORD-1). -/
theorem coordRf_realization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x)) (n : ℕ) :
    Measurable (coordRf K n) ∧ S06CoordinateCovariant K (sharpKernelMap K n) (coordBasis d)
      (coordRf K n) ∧
      ∀ᵐ ω ∂P, ((fun k => H k ω), H n ω) = coordRf K n (fun i => W (coordBasis d i) ω) := by
  have hH : ∀ k z, (fun ω => H k ω z) =ᵐ[P] W (sharpKernelMap K k z) := by
    intro k z
    rw [sharpKernelMap_apply, bandVector_eq_bandVec]
    exact (hsharp k).ae_eq z
  let G : Option ℕ → C(Space d, WhiteNoiseIndex d) := fun o => o.elim (sharpKernelMap K n)
    (sharpKernelMap K)
  let F : Option ℕ → Ω → C(Space d, ℝ) := fun o => o.elim (H n) H
  have hF : ∀ c z, (fun ω => F c ω z) =ᵐ[P] W (G c z) := by
    rintro (_ | k) z
    · exact hH n z
    · exact hH k z
  obtain ⟨-, hae, hcov⟩ := exists_coordinateRealization hW orthonormal_coordBasis
    hasCoordExpansion_coordBasis G F hF
  refine ⟨(measurable_pi_iff.2 fun k => measurable_coordField _ _).prodMk
    (measurable_coordField _ _), fun j => ?_, ?_⟩
  · filter_upwards [hcov j] with y hy x
    refine Prod.ext ?_ ?_
    · funext k
      change coordField (coordBasis d) (G (some k)) (joinN j x y) = _
      rw [hy x (some k)]
      ext z
      rfl
    · change coordField (coordBasis d) (G none) (joinN j x y) = _
      rw [hy x none]
      ext z
      rfl
  · filter_upwards [hae] with ω hω
    exact Prod.ext (funext fun k => (hω (some k)).symm) (hω none).symm

/-- `IsSharpVersion` at an integer depth is the band version on `(2^{-k}, 1)`. -/
theorem isBandVersion_of_isSharpVersion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d} {k : ℕ} {H : Space d → Ω → ℝ}
    (h : IsSharpVersion P W K (k : ℝ≥0) H) :
    HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ) ^ (-(k : ℝ))) 1 H := by
  have : ((dyadicScale (k : ℝ≥0)).1 : ℝ) = (2 : ℝ) ^ (-(k : ℝ)) := by
    simp [dyadicScale]
  rw [← this]
  exact h

/-- **Proposition 9.3, (9.8), for the actual sharp fields on the paper's probability space.**
The full-field coordinate realization is COORD-1's (no input). Remaining hypotheses: the coarse ×
fine split of SV-09.1 relative to `coordRf` (`vc, qc, Rc, hRc, split, hsp, hsplit`) and the block
presentations `hblocks`. -/
theorem network_bernstein_actual_sharp [NeZero d] (Kn : NoiseKernel d) {CW cI V ξ α : ℝ}
    (hCW : 0 ≤ CW) (hcI : 0 < cI) (hV : 1 ≤ V)
    {F : Type} [MeasurableSpace F] (μF : Measure F) [IsProbabilityMeasure μF]
    (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n) (Cs : ℕ → Scale)
    (InFamily : ℕ → NetworkGeometry d → Prop)
    (hfam : ∀ m T, InFamily m T →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i))
    (vc : ℕ → ℕ → ℕ → WhiteNoiseIndex d) (hvc : ∀ n k, Orthonormal ℝ (vc n k))
    (qc : ℕ → ℕ → C(Space d, WhiteNoiseIndex d))
    (hqc : ∀ n k x, ‖qc n k x‖ ^ 2 ≤ V * ((k : ℝ) + 1))
    (Rc : ℕ → ℕ → Coord × F → (ℕ → C(Space d, ℝ)) × C(Space d, ℝ))
    (hRcm : ∀ n k, Measurable (Rc n k))
    (hRc : ∀ n k, k ≤ n →
      ∀ᵐ f ∂μF, S06CoordinateCovariant Kn (qc n k) (vc n k) (fun y => Rc n k (y, f)))
    (split : ℕ → ℕ → Coord → Coord × F)
    (hsp : ∀ n k, k ≤ n → MeasurePreserving (split n k) stdP (stdP.prod μF))
    (hsplit : ∀ n k, k ≤ n → coordRf Kn n =ᵐ[stdP] fun y => Rc n k (split n k y))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W Kn (k : ℝ≥0) (fun x ω => H k ω x))
    {C H₀ aT k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {qo : ℕ} (C₀ L₀ : ℕ)
    (haT : 0 < aT) (hξ : 0 < ξ) (hH₀ : 0 ≤ H₀) (hqo : 1 ≤ qo) (hN : 0 ≤ N) (hk : 0 ≤ k)
    (hqrate : gc / (qo : ℝ) ≤ gaussianTruncationRate aT ξ / 4)
    (hcarm : 0 < carm) (hΘ : 0 ≤ Θ) (hDδ : 0 < Dδ) (hBx : 0 ≤ Bx) (hAco : 1 ≤ Aco)
    (hEexp : 0 ≤ Eexp)
    (hblocks : ∀ n m T (lam : NetworkPenaltyParameter) (K L : ℕ), InFamily m T →
      m ≤ n → m + C₀ ≤ K → K ≤ n → L₀ ≤ L →
      S09BlockPresentation μF
        (coarseAverage stdP (fun p => s06_logRatioF T ξ α m n (Cs n) lam (Rc n K p)))
        (∫ y, s06_logRatioF T ξ α m n (Cs n) lam (coordRf Kn n y) ∂stdP)
        (R n) (1 + Real.log (R n)) lam.val m K L (Cs n).val C H₀ aT ξ k N gc Eexp Θ carm
        Dδ Bx Cent Aco qo) :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (n m : ℕ) (T : NetworkGeometry d) (lam : NetworkPenaltyParameter),
        InFamily m T → m ≤ n → (m : ℝ) ≤ κ₀ * (1 + Real.log (R n)) →
        ∀ t : ℝ, 0 ≤ t →
          P {ω | t < |Real.log (s06_fieldF T ξ α (fun k => H k ω) (H n ω) m n (Cs n) lam) -
              ∫ ω', Real.log (s06_fieldF T ξ α (fun k => H k ω') (H n ω') m n (Cs n) lam) ∂P|} ≤
            ENNReal.ofReal (C * Real.exp
              (-c * t ^ 2 / (1 + Real.log (R n) + lam.val ^ 2 + t))) := by
  have hreal := fun n => coordRf_realization hW Kn H hsharp n
  have hq : ∀ n x, ‖sharpKernelMap Kn n x‖ ^ 2 ≤ V * ((n : ℝ) + 1) := by
    intro n x
    rw [norm_sharpKernelMap_sq]
    have hl : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  exact network_bernstein_bridged_sharp Kn hCW hcI (lt_of_lt_of_le one_pos hV) μF R hR Cs
    InFamily hfam (fun _ => coordBasis d) (fun _ => orthonormal_coordBasis)
    (sharpKernelMap Kn) hq (coordRf Kn) (fun n => (hreal n).1) (fun n => (hreal n).2.1)
    vc hvc qc hqc Rc hRcm hRc split hsp hsplit hW H
    (fun j => isBandVersion_of_isSharpVersion (hsharp j)) (fun n => (hreal n).2.2)
    C₀ L₀ haT hξ hH₀ hqo hN hk hqrate hcarm hΘ hDδ hBx hAco hEexp hblocks

end PositiveQMetric

#print axioms PositiveQMetric.coordRf_realization
#print axioms PositiveQMetric.isBandVersion_of_isSharpVersion
#print axioms PositiveQMetric.network_bernstein_actual_sharp
