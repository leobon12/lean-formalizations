import MinkowskiContent.CoarseOcc.Weights
import MinkowskiContent.Cube.Interfaces

/-!
# The interface B-OCC (blueprint A §A13.I; MA-6's `BOccStatement`)

Source: [MC] §12, Theorem 12.1; blueprint `blueprint/A.md` §A13.I (**B-OCC**), `blueprint/C.md` **C.12.1**.

* **`bOccStatement_holds`** proves exactly `MinkowskiContent.Cube.BOccStatement d γ δ Q ρp` (stated by packet MA-6 in
  `MinkowskiContent/Cube/Interfaces.lean`), for every `d` with `NeZero d` and all reals `γ, δ, Q, ρp`: (i) from
  `theorem12_1_abs` at every `T_j = √j + b₀` (countably many, one almost sure event), (ii) from `theorem12_1_weights`. The
  marks hypothesis `IsLocalMarks` is field by field MC-4's `Occupation.IsMarks`.
* `bOccStatement_profR` — the instance `ρp = profR d` used by MA-6's `cube_content` / `dyadic_content` (`hOcc`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MinkowskiContent.CoarseOcc

/-- **B-OCC** (blueprint A §A13.I): Theorem 12.1 in the form consumed by the cube assembly (packet MA-6). -/
theorem bOccStatement_holds (d : ℕ) [NeZero d] (γ δ Q ρp : ℝ) : MinkowskiContent.Cube.BOccStatement d γ δ Q ρp := by
  intro hp hρ Ω _ P _ W hW 𝒵 _ ν _ Z R t₀ ℓ _ ht₀ hℓ hZ φ η κ C p hη hκ hC hp1 hφ1 hφp a b₀ ha K hK w ws M hwm
    hwsm hwM hwsM hwK hwsK hunif
  have hZ' : MinkowskiContent.Occupation.IsMarks P W R t₀ ℓ Z ν := ⟨hZ.meas, hZ.loc, hZ.law⟩
  refine ⟨?_, ?_⟩
  · exact ae_all_iff.2 fun j =>
      (theorem12_1_abs hW hp hρ ht₀ hℓ hZ' hη hC hφ1 ha hK hwsm hwsM (fun n x hx => hwsK n x hx) _).2
  · exact theorem12_1_weights hW hp hρ ht₀ hℓ hZ' hη hκ hC hp1 hφ1 hφp ha hK hwm hwsm hwM hwsM
      (fun x hx => hwK x hx) (fun n x hx => hwsK n x hx) hunif b₀

/-- **B-OCC for the profile radius of §13** (`ρp = profR d = 2√d + 1`): the hypothesis `hOcc` of MA-6's `cube_content` and
`dyadic_content`. -/
theorem bOccStatement_profR (d : ℕ) [NeZero d] (γ δ Q : ℝ) :
    MinkowskiContent.Cube.BOccStatement d γ δ Q (MinkowskiContent.Cube.profR d) :=
  bOccStatement_holds d γ δ Q _

end MinkowskiContent.CoarseOcc
