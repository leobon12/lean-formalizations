import OddDimQuantumCones.RsAssembly
import OddDimQuantumCones.TfMain
import OddDimQuantumCones.LtDecomp
import OddDimQuantumCones.FdMain

/-!
# Proposition 7.2

Part (i) from Corollary 4.3 (`Tf.corollary43`), part (ii) from the second moments of the differences of `S` (`Fd`) and the
decomposition of the output of a finite linear system (`Lt.lti_decomp`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory

namespace OddDimQuantumCones.Rs

/-- The decomposition of the output, in the form of `LtiDecomp`. -/
theorem ltiDecomp {m : ℕ} (hm : 1 ≤ m) : LtiDecomp m :=
  fun _n A b c _Ω _ _P _ _W _Y hW _ hY hsde => Lt.lti_decomp hm A b c hW hY hsde

theorem diffLe (m : ℕ) : DiffLe m := fun _ hj hjm => Fd.finDiff_Sd_sq_le_eventually hj hjm

theorem diffGe {m : ℕ} (hm : 1 ≤ m) : DiffGe m := Fd.finDiff_Sd_sq_ge_eventually hm

/-- **Proposition 7.2.** -/
theorem proposition72 :
    ∀ d m : ℕ, d = 2 * m + 1 → 2 < d →
    (¬ ∃ p q : Polynomial ℝ, q ≠ 0 ∧ ∀ ξ : ℝ,
      ‖∫ t in Set.Ioi (0 : ℝ), (LBMHigherDim.Copy.qd d t : ℂ) * Complex.exp (-((ξ : ℂ) * t * Complex.I))‖ ^ 2 *
          q.eval ξ = p.eval ξ) ∧
    ¬ ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (_ : IsProbabilityMeasure P) (W : Ω → C(ℝ, ℝ)) (Y : Ω → C(ℝ, Fin n → ℝ)),
      LBMHigherDim.Copy.IsBMPath W P ∧ Measurable Y ∧
      IsGaussianProcess (fun (p : ℝ × Fin n) (ω : Ω) => Y ω p.1 p.2) P ∧
      (∀ r : ℝ, P.map (fun ω (t : ℝ) => Y ω (t + r)) = P.map (fun ω (t : ℝ) => Y ω t)) ∧
      (∀ᵐ ω ∂P, ∀ s t : ℝ, s ≤ t →
        Y ω t - Y ω s = (∫ u in s..t, A.mulVec (Y ω u)) + (W ω t - W ω s) • b) ∧
      P.map (fun ω (t : ℝ) => ∫ u in (0 : ℝ)..t, c ⬝ᵥ Y ω u) =
        (GMCTilings.lgfRadialLaw d).map (fun S (t : ℝ) => S t) :=
  proposition72_of Tf.corollary43 (fun m _ => diffLe m) (fun _ hm => diffGe hm) fun _ hm => ltiDecomp hm

end OddDimQuantumCones.Rs
