import PositiveQMetric.S18.Constrained
import PositiveQMetric.Interfaces.I10Inputs
import PositiveQMetric.Interfaces.I11Inputs
import PositiveQMetric.Interfaces.TransferInputs
import PositiveQMetric.A112.Interfaces.TransferInputs

/-!
# L-ShellConn: the open cubical shell is connected; field 4's `hfinae`

Field 4's ledger clause (`t18pdd_hlabLCV_C4`, `_E4`, `S18/T18LedgerC4.lean`) and O14/O16 of the gate
(`S18/T18F4Gate.lean`, correction (f)) carry the almost-sure fact `hfinae`: the constrained distance
`D_ω[K_{0,R}](pt₁ R e.1, pt₂ R e.2)` between the two menu points is finite. This file proves it from
Corollary 12.12 (`Interfaces.I10DeterministicPointFinitenessInput`, discharged by
`Interfaces.I10DeterministicPointFinitenessInput_holds` from `XferS11Inputs`), once the menu points
lie in the open cubical shell `R/4 < ρ < 4R` (the C5 record's clause `hptS`).

* `isPathConnected_openAnnulus_normed`: in a real normed space of rank `> 1`, the open annulus
  `{r₁ < ‖y‖ < r₂}` (`0 ≤ r₁ < r₂`) is path-connected — the image of `(r₁, r₂) × S(0, 1)` under
  `(t, u) ↦ t • u`;
* `cubicalShell_eq_image`: the open cubical shell around `c` is the image of the sup-norm annulus of
  `Fin d → ℝ` under `y ↦ c + toLp y`;
* **`cubical_open_shell_isPathConnected`, `cubical_open_shell_isConnected`** (target (1)),
  `cubical_open_shell_isOpen`;
* `t18_constrained_lt_top_of_openShell`: Corollary 12.12 on the open shell, transferred to the
  closed constraint `K_{z,R}` by `ExtMetric.internal_anti`;
* **`t18_hfinae_of_openShell`** (target (2)): `hfinae` verbatim, from Corollary 12.12, a canonical
  rule and the shell clause; `t18_hfinae_of_openShell_xferA` / `_xfer`: the same with Corollary 12.12
  discharged from `XferS11InputsA` (ruling Q27's allowed-cutoff bundle) / `XferS11Inputs`.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped ENNReal
open Assembly Interfaces

/-! ## Open annuli of real normed spaces -/

/-- **Open annuli are path-connected** in a real normed space of rank `> 1`: for `0 ≤ r₁ < r₂`,
`{y | r₁ < ‖y‖ < r₂}` is the image of `(r₁, r₂) × S(0, 1)` under `(t, u) ↦ t • u`. -/
theorem isPathConnected_openAnnulus_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : 1 < Module.rank ℝ E) {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (h : r₁ < r₂) :
    IsPathConnected {y : E | r₁ < ‖y‖ ∧ ‖y‖ < r₂} := by
  have hI : IsPathConnected (Ioo r₁ r₂) :=
    (convex_Ioo r₁ r₂).isPathConnected (nonempty_Ioo.mpr h)
  have hS : IsPathConnected (Metric.sphere (0 : E) 1) := isPathConnected_sphere hE 0 zero_le_one
  have himg : (fun q : ℝ × E => q.1 • q.2) '' (Ioo r₁ r₂ ×ˢ Metric.sphere (0 : E) 1) =
      {y : E | r₁ < ‖y‖ ∧ ‖y‖ < r₂} := by
    ext y
    constructor
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      have hu1 : ‖u‖ = 1 := by simpa using hu
      have htpos : 0 < t := h0.trans_lt ht.1
      simp only [mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos htpos, hu1, mul_one]
      exact ht
    · rintro ⟨h1, h2⟩
      have hy : 0 < ‖y‖ := h0.trans_lt h1
      refine ⟨(‖y‖, ‖y‖⁻¹ • y), ⟨⟨h1, h2⟩, ?_⟩, ?_⟩
      · simp [norm_smul, hy.ne']
      · simp [smul_smul, hy.ne']
  rw [← himg]
  exact (hI.prod hS).image (continuous_fst.smul continuous_snd)

/-! ## The open cubical shell -/

/-- `cubicalRadius` is continuous (the sup norm of the coordinate vector). -/
theorem t18sc_continuous_cubicalRadius {d : ℕ} : Continuous (cubicalRadius (d := d)) := by
  unfold cubicalRadius
  exact continuous_norm.comp (continuous_pi fun i =>
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)))

/-- The open cubical shell `{r₁ < ρ(x − c) < r₂}` is open. -/
theorem cubical_open_shell_isOpen {d : ℕ} (c : Space d) (r₁ r₂ : ℝ) :
    IsOpen {x : Space d | r₁ < cubicalRadius (x - c) ∧ cubicalRadius (x - c) < r₂} := by
  have hρ : Continuous fun x : Space d => cubicalRadius (x - c) :=
    t18sc_continuous_cubicalRadius.comp (continuous_id.sub continuous_const)
  exact (isOpen_lt continuous_const hρ).inter (isOpen_lt hρ continuous_const)

/-- The open cubical shell around `c` is the image of the sup-norm annulus of `Fin d → ℝ` under
`y ↦ c + toLp y`. -/
theorem cubicalShell_eq_image {d : ℕ} (c : Space d) (r₁ r₂ : ℝ) :
    {x : Space d | r₁ < cubicalRadius (x - c) ∧ cubicalRadius (x - c) < r₂} =
      (fun y : Fin d → ℝ => c + WithLp.toLp 2 y) '' {y | r₁ < ‖y‖ ∧ ‖y‖ < r₂} := by
  ext x
  constructor
  · intro hx
    refine ⟨fun i => (x - c) i, hx, ?_⟩
    ext i
    simp
  · rintro ⟨y, hy, rfl⟩
    simpa [cubicalRadius] using hy

/-- **The open cubical shell is path-connected** in dimension `d ≥ 2`, for `0 ≤ r₁ < r₂`. -/
theorem cubical_open_shell_isPathConnected {d : ℕ} (hd : 2 ≤ d) {c : Space d} {r₁ r₂ : ℝ}
    (h0 : 0 ≤ r₁) (h : r₁ < r₂) :
    IsPathConnected {x | r₁ < cubicalRadius (x - c) ∧ cubicalRadius (x - c) < r₂} := by
  have hrank : 1 < Module.rank ℝ (Fin d → ℝ) := by
    rw [rank_fin_fun]
    exact_mod_cast (show 1 < d by omega)
  rw [cubicalShell_eq_image]
  exact (isPathConnected_openAnnulus_normed hrank h0 h).image
    (continuous_const.add (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)))

/-- **Target (1): the open cubical shell is connected** in dimension `d ≥ 2`, for `0 ≤ r₁ < r₂`. -/
theorem cubical_open_shell_isConnected {d : ℕ} (hd : 2 ≤ d) {c : Space d} {r₁ r₂ : ℝ}
    (h0 : 0 ≤ r₁) (h : r₁ < r₂) :
    IsConnected {x | r₁ < cubicalRadius (x - c) ∧ cubicalRadius (x - c) < r₂} :=
  (cubical_open_shell_isPathConnected hd h0 h).isConnected

/-- The open shell `{R/4 < ρ(x − z) < 4R}` lies inside the closed constraint `K_{z,R}`. -/
theorem openShell_subset_cappedConstraint {d : ℕ} (z : Space d) (R : ℝ) :
    {x : Space d | R / 4 < cubicalRadius (x - z) ∧ cubicalRadius (x - z) < 4 * R} ⊆
      cappedConstraint z R :=
  fun _ hx => ⟨hx.1.le, hx.2.le⟩

/-! ## Corollary 12.12 on the shell: `hfinae` -/

/-- **Finite constrained distances between points of the open shell** (Corollary 12.12 on the open
connected shell `{R/4 < ρ(· − z) < 4R}`, then `ExtMetric.internal_anti` to the closed constraint
`K_{z,R}`). The two points are deterministic; the a.s. event depends on them. -/
theorem t18_constrained_lt_top_of_openShell (p : Parameters)
    (hpoint : I10DeterministicPointFinitenessInput p) (D : Rule p) (hD : Canonical p D)
    (z : Space p.d) {R : ℝ} (hR : 0 < R) (x y : Space p.d)
    (hx : R / 4 < cubicalRadius (x - z) ∧ cubicalRadius (x - z) < 4 * R)
    (hy : R / 4 < cubicalRadius (y - z) ∧ cubicalRadius (y - z) < 4 * R)
    (hxK : x ∈ cappedConstraint z R) (hyK : y ∈ cappedConstraint z R) :
    ∀ᵐ ω ∂(i11Law p),
      (D ω).toExtMetric.internal (cappedConstraint z R) (⟨x, hxK⟩, ⟨y, hyK⟩) < ⊤ := by
  set U : Set (Space p.d) :=
    {x : Space p.d | R / 4 < cubicalRadius (x - z) ∧ cubicalRadius (x - z) < 4 * R} with hUdef
  have hUo : IsOpen U := cubical_open_shell_isOpen z (R / 4) (4 * R)
  have hUc : IsConnected U :=
    cubical_open_shell_isConnected (by have := p.dimension; omega) (by positivity) (by linarith)
  filter_upwards [hpoint D hD ⟨U, hUo⟩ hUc x y hx hy] with ω hω
  calc (D ω).toExtMetric.internal (cappedConstraint z R) (⟨x, hxK⟩, ⟨y, hyK⟩)
      ≤ (D ω).toExtMetric.internal U (⟨x, hx⟩, ⟨y, hy⟩) :=
        ExtMetric.internal_anti _ (openShell_subset_cappedConstraint z R) ⟨x, hx⟩ ⟨y, hy⟩
    _ < ⊤ := hω

/-- **Target (2): field 4's `hfinae`** (D4-LedgerC4's hypothesis of `t18pdd_hlabLCV_C4`/`_E4`,
verbatim): for every `R > 0` and menu pair `e`, almost surely the constrained distance
`D_ω[K_{0,R}](pt₁ R e.1, pt₂ R e.2)` is finite — from Corollary 12.12, a canonical rule, and the
menu points in the open shell `R/4 < ρ < 4R` (the C5 record's clause `hptS`, verbatim). -/
theorem t18_hfinae_of_openShell (p : Parameters)
    (hpoint : I10DeterministicPointFinitenessInput p) (D : Rule p) (hD : Canonical p D)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hptS : ∀ R, 0 < R → ∀ q,
      (R / 4 < cubicalRadius (pt₁ R q - 0) ∧ cubicalRadius (pt₁ R q - 0) < 4 * R) ∧
      (R / 4 < cubicalRadius (pt₂ R q - 0) ∧ cubicalRadius (pt₂ R q - 0) < 4 * R)) :
    ∀ R : ℝ, ∀ hR : 0 < R, ∀ e : (Fin p.d → ℚ) × (Fin p.d → ℚ), ∀ᵐ ω ∂(i11Law p),
      (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) < ⊤ :=
  fun R hR e => t18_constrained_lt_top_of_openShell p hpoint D hD 0 hR _ _
    (hptS R hR e.1).1 (hptS R hR e.2).2 _ _

/-- `t18_hfinae_of_openShell` with Corollary 12.12 discharged from `XferS11Inputs`
(`I10DeterministicPointFinitenessInput_holds`). -/
theorem t18_hfinae_of_openShell_xfer (p : Parameters) (H : XferS11Inputs p)
    (D : Rule p) (hD : Canonical p D)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hptS : ∀ R, 0 < R → ∀ q,
      (R / 4 < cubicalRadius (pt₁ R q - 0) ∧ cubicalRadius (pt₁ R q - 0) < 4 * R) ∧
      (R / 4 < cubicalRadius (pt₂ R q - 0) ∧ cubicalRadius (pt₂ R q - 0) < 4 * R)) :
    ∀ R : ℝ, ∀ hR : 0 < R, ∀ e : (Fin p.d → ℚ) × (Fin p.d → ℚ), ∀ᵐ ω ∂(i11Law p),
      (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) < ⊤ :=
  t18_hfinae_of_openShell p (I10DeterministicPointFinitenessInput_holds H) D hD pt₁ pt₂
    hpt₁ hpt₂ hptS

/-- `t18_hfinae_of_openShell` with Corollary 12.12 discharged from ruling Q27's allowed-cutoff
bundle `XferS11InputsA` (`I10DeterministicPointFinitenessInput_holdsA`). -/
theorem t18_hfinae_of_openShell_xferA (p : Parameters) (H : XferS11InputsA p)
    (D : Rule p) (hD : Canonical p D)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hptS : ∀ R, 0 < R → ∀ q,
      (R / 4 < cubicalRadius (pt₁ R q - 0) ∧ cubicalRadius (pt₁ R q - 0) < 4 * R) ∧
      (R / 4 < cubicalRadius (pt₂ R q - 0) ∧ cubicalRadius (pt₂ R q - 0) < 4 * R)) :
    ∀ R : ℝ, ∀ hR : 0 < R, ∀ e : (Fin p.d → ℚ) × (Fin p.d → ℚ), ∀ᵐ ω ∂(i11Law p),
      (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) < ⊤ :=
  t18_hfinae_of_openShell p (I10DeterministicPointFinitenessInput_holdsA H) D hD pt₁ pt₂
    hpt₁ hpt₂ hptS

end PositiveQMetric

end
