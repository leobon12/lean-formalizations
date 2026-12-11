import GMCTilings.Limit.Theorem11
import GMCTilings.ConeMass.Discharge
import GMCTilings.Voronoi.Inputs
import GMCTilings.Cone.Discharged

/-!
# Item 1 (`theorem11`), reduced to the open named inputs (worker GST-SPEC)

GST-W7's `theorem11_of_inputs` takes `Theorem11Inputs`. Four of its nine fields are discharged in committed modules:
`RadialLawInput` (`Cone.radialLawInput`, GST-W1/W2), `PoissonInput` (`Voronoi.poissonInput`, GST-W5), `RetainedTilingInput`
(`Voronoi.retainedTilingInput`, GST-W5), and `GoodConfigInput` from `GMCInput` and `MassBoundsInput` (`Voronoi.goodConfigInput_of`,
GST-W5, with GST-CONEMASS's `ConeMass.coneMassInput_of_gmcInput`). What remains is `GMCInput`, `MassBoundsInput` (block D),
`ClockInput` (block E), `ClockLawInput` (block I, with F and B) and `NormalizerInput` (block H).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GMCTilings

/-- `Theorem11Inputs` from the five open inputs. -/
theorem Spec.theorem11Inputs_of (hg : GMCInput) (hm : MassBoundsInput) (hc : ClockInput) (hl : ClockLawInput)
    (hn : NormalizerInput) : Theorem11Inputs :=
  ⟨Cone.radialLawInput, hg, hm, hc, hl, hn, Voronoi.poissonInput,
    Voronoi.goodConfigInput_of hg hm (ConeMass.coneMassInput_of_gmcInput hg hm), Voronoi.retainedTilingInput⟩

/-- Item 1 (`theorem11`), modulo the five open inputs. -/
theorem Spec.theorem11_of_open_inputs (hg : GMCInput) (hm : MassBoundsInput) (hc : ClockInput) (hl : ClockLawInput)
    (hn : NormalizerInput) : Theorem11Statement :=
  theorem11_of_inputs (Spec.theorem11Inputs_of hg hm hc hl hn)

end GMCTilings
