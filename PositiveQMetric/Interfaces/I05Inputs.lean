import PositiveQMetric.Assembly.Interfaces
import PositiveQMetric.Field.Stationary
import HigherDimLQGMetric.DGZ.FunctionalsMeas

/-!
# I05: outstanding source result

One explicitly conditional source input, the uniform real-cutoff inverse
crossing moment of SV-10.11. It is not a proved section theorem or a frozen
anchor. The stationary field is characterized by its white-noise integral,
rather than by a normalizer comparison. (The second input of the earlier draft,
the SV-02.9 coupling, is now proved from F-0 in `I05Coupling.lean`.)
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- Producing step **SV-10.11**, "uniform inverse crossing tail and moments":

"For each `q'>0`, there is `K_{A,q'}<∞` with
`E[(b_t/D_t(across A))^{q'}]≤K_{A,q'}` for every `t≥0`."

Specialization: `q'=1` and the fixed cubical annulus with radii `1/4,1/2`.
The high point level is chosen once in `(3/4,1)`, subject to the earlier
counting constraints (the fixed setup of `blueprint/SV-10.md`). The real
cutoff and the literal reference point geometry are retained. The field is
the stationary convolution of the displayed white noise, not the pinned
field. The exponent premise is I02, as required by assembly row I05.

Producer: PR-SV-10, from SV-10.7–10.10, Lemma 5.2 and §2's real scale split;
this input does not assert that those missing steps have been proved. -/
def I05StationaryInverseCrossingInput (p : Parameters) : Prop :=
  letI : NeZero p.d := ⟨by have := p.dimension; omega⟩
  ExponentStatement p → 0 < Q p →
  ∀ K : NoiseKernel p.d,
    ∃ q : ℝ, 3 / 4 < q ∧ q < 1 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
        {W : WhiteNoiseIndex p.d → Ω → ℝ}, IsWhiteNoise P W →
        ∀ X : ℝ≥0 → Space p.d → Ω → ℝ,
          (∀ t ω, Continuous fun x => X t x ω) →
          (∀ t x, Measurable (X t x)) →
          (∀ t x, X t x =ᵐ[P] stationaryIntegral W K p.ρ t x) →
          ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ t : ℝ≥0,
            (∫⁻ ω, ENNReal.ofReal (LQGMetric.lowerQuantile
                (P.map fun ω => HigherDimLFPP.lfppDistance p.d p.ξ.1
                  (fun x => X t x ω)) (ENNReal.ofReal q)) /
              ENNReal.ofReal (HigherDimLQGMetric.DGZ.acrossDist p.ξ.1
                (fun x => X t x ω) 0 (1 / 2) (1 / 4)) ∂P) ≤ M

end PositiveQMetric.Interfaces
