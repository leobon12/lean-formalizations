import PositiveQMetric.Interfaces.I03Pinned
import PositiveQMetric.Interfaces.I03RawMesh
import PositiveQMetric.S06.BridgedFinal

/-!
# I03 with no input

Interface I03 (`AnnularExponentStatement`, Proposition 4.4 after the identification of
Proposition 6.2) was conditional on one input, Proposition 6.2 in the sharp form
`S06AnnularPointExponentInput` (`i03_holds_of_prop62`, `I03Pinned`). Its producers:

* §6's bridged Proposition 6.2 with every landed producer plugged in
  (`s06_annularPointExponentInput_holds_of_raw`, `S06/BridgedFinal.lean`): COORD-1's coordinate
  realization, PR-SV-05-B's Lemma 5.4 and Lemma 5.5, IF-04's and PR-SV-04's (4.10). Its only
  remaining hypothesis is Proposition 3.3 for the sharp field at §6's proximity constant
  `C₀ = 12d` (`S03SharpRawMeshInput d`, `S06/BridgedAssembly.lean`);
* that hypothesis is proved in `I03RawMesh` (`i03_sv03_sharp_twelve`): PR-SV-03's sharp
  good-mesh event with the skeleton's cluster multiplier enlarged to `B = 12d`.

`i03_holds_proved` is I03 for every parameter set under the standing `0 < Q p` of ASSEMBLY's
I01–I05 paragraph, with no named input. The existing signatures (`i03_holds`,
`i03_holds_of_section_inputs`, `i03_holds_of_annular_inputs`, `i03_holds_of_prop62`) are
unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric.Interfaces

open Assembly

/-- **§6's named input `S03SharpRawMeshInput` holds** (Proposition 3.3 for the sharp field at
proximity `12d` on `B̄₃`), for every dimension `d ≥ 3`. -/
theorem i03_s03SharpRawMeshInput {d : ℕ} (hd : 3 ≤ d) : S03SharpRawMeshInput d := by
  intro Ω _ P W hW K Hs hH ξ hξ
  exact i03_sv03_sharp_twelve hd hW K hH hξ

/-- **I03's last input, Proposition 6.2 (`S06AnnularPointExponentInput`), proved.** -/
theorem i03_annularPointExponentInput_holds (p : Parameters) :
    S06AnnularPointExponentInput p :=
  s06_annularPointExponentInput_holds_of_raw p (i03_s03SharpRawMeshInput p.dimension)

/-- **Interface I03, with no input.** For every parameter set with the standing `0 < Q p`:
every fixed cubical annulus and every level `0 < q < 1`, the pinned crossing quantile is
positive and finite at every scale and `log q_ε / log ε → χ = 1 - ξQ`. -/
theorem i03_holds_proved (p : Parameters) (hQ : 0 < Q p) : AnnularExponentStatement p :=
  i03_holds_of_prop62 p hQ (i03_annularPointExponentInput_holds p)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i03_s03SharpRawMeshInput
#print axioms PositiveQMetric.Interfaces.i03_annularPointExponentInput_holds
#print axioms PositiveQMetric.Interfaces.i03_holds_proved
