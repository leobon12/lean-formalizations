import ParameterizedWalk.Revised.S35Bounds

/-!
# The printed energies (5.5), (5.14), (5.25): the vertex sum over `V̄[U]` (packet PW2-FX3)

Revised paper (L. Bonanno, 7 Dec 2026, `source/parameterized-walk-2026-12-07.pdf`), §5, PDF pp. 31–33. The energies
(5.5) (= (5.14)) and (5.25) sum the vertex term over `\overline{V[U]} = V̄[U]` (overline checked on 200-dpi renders, audit
AUD-B records 19, 20, 22):
`E(u) = ∑_{e ∈ Ē[U]} a(e) ∇u(e)² + ∑_{v ∈ V̄[U]} b^G(v) u(v)²` (5.5), (5.14), and
`∑_{e ∈ Ē[U]} a(e) ∇u(e)² + ∑_{v ∈ V̄[U]} µ(P_v) u(v)²` (5.25).
The functionals of packet PW2-S35 sum the vertex term over `V[U]` only: `energy55` (`Revised/S35LInfty.lean`, used by
`Case51`, `Case52`) and `printedEnergy T µ (cellsMeeting T U)` (the energy (4.8) on `A = V[U]`, used by `Case54`). On the
functions with `u = u_C` on `∂V[U] = V̄[U] \ V[U]` the two differ by the constant `∑_{v ∈ ∂V[U]} b^G(v) u_C(v)²` (resp.
`∑_{v ∈ ∂V[U]} µ(P_v) u_C(v)²`), which is finite, so they have exactly the same minimisers.

* `energy55Printed`, `energy525Printed`: the printed (5.5) = (5.14) and (5.25);
* `Case51Printed`, `Case52Printed`, `Case54Printed`: the hypotheses on `u_D` of Lemma 5.1, Proposition 5.2 and Theorem 5.4
  with the printed energies;
* `isMinimizerAmong_iff_of_eq_add`: adding a finite constant on the admissible class does not change the minimisers;
* `energy55Printed_eq_add`, `energy525Printed_eq_add`: printed energy = the `V[U]` energy + the vertex sum over `∂V[U]`;
* `Setting4.boundaryMass_lt_top`: `∑_{v ∈ ∂V[U]} µ(P_v) u_C(v)² ≤ µ(V) M_{u_C}² < ∞` for `µ` with the decay condition on `V`
  (`µ = b dx` for (5.5), Lemma 4.A(f) `tsum_measure_cell_inter_le` for the sum of the cell masses);
* `Setting4.case51Printed_iff`, `.case52Printed_iff`, `.case54Printed_iff`: the printed hypotheses are equivalent to
  `Case51`, `Case52`, `Case54`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk.Revised.S35

variable {d : ℕ}

/-! ## The printed energies and the printed hypotheses on `u_D` -/

section Printed

variable (T : OrthogonalTiling d) (U : Set (Euc d))

/-- **The energy (5.5)** (also (5.14)) as printed, PDF pp. 31–32:
`E(u) = ∑_{e ∈ Ē[U]} a(e) ∇u(e)² + ∑_{v ∈ V̄[U]} b^G(v) u(v)²`, in `ℝ≥0∞` (`Ē[U]` the edges with an endpoint in `V[U]`,
(1.3); `b^G : V̄[U] → ℝ` the cell integrals (5.2)). -/
noncomputable def energy55Printed (b : Euc d → ℝ) (u : T.V → ℝ) : ℝ≥0∞ :=
  dirichletEnergyOn T u (touchingEdges T (cellsMeeting T U)) +
    ∑' v : closedCellsMeeting T U, ENNReal.ofReal (cellIntegral T b v * u v ^ 2)

/-- **The energy (5.25)** as printed, PDF p. 33: `∑_{e ∈ Ē[U]} a(e) ∇u(e)² + ∑_{v ∈ V̄[U]} µ(P_v) u(v)²`, in `ℝ≥0∞`. -/
noncomputable def energy525Printed (μ : Measure (Euc d)) (u : T.V → ℝ) : ℝ≥0∞ :=
  dirichletEnergyOn T u (touchingEdges T (cellsMeeting T U)) +
    ∑' v : closedCellsMeeting T U, μ (T.cell v).carrier * ENNReal.ofReal (u v ^ 2)

end Printed

/-- **The hypothesis of Lemma 5.1 on `u_D`, as printed** (PDF pp. 30–31): if `G` is finite, `u_D : V̄[U] → ℝ` solves (5.4);
if `G` is infinite, `u_D` minimizes the printed `E` (5.5) (`energy55Printed`, vertex sum over `V̄[U]`) among all functions
with `u = u_C` on `∂V[U]`. -/
def Case51Printed (T : OrthogonalTiling d) (U : Set (Euc d)) (b f uC : Euc d → ℝ)
    (uD : closedCellsMeeting T U → ℝ) : Prop :=
  (Finite T.V ∧ SolvesCellSystem T U b f uC uD) ∨
    (¬ Finite T.V ∧ IsMinimizerAmong (fun u => energy55Printed T U b (extendZero _ u))
      {v | (v : T.V) ∈ boundaryCellsMeeting T U} (fun v => uC (T.pos v)) uD)

/-- **The hypothesis of Proposition 5.2 on `u_D`, as printed** (PDF p. 32): if `G` is finite, `u_D` solves (5.13); if `G` is
infinite, `f ≡ 0` (as an element of `L^∞(D)`) and `u_D` minimizes the printed (5.14) (= (5.5), `energy55Printed`, vertex sum
over `V̄[U]`) among all functions with `u = u_C` on `∂V[U]`. -/
def Case52Printed {T : OrthogonalTiling d} {U : Set (Euc d)} (D : Set (Euc d)) (b f uC : Euc d → ℝ)
    (uD : closedCellsMeeting T U → ℝ) : Prop :=
  (Finite T.V ∧ SolvesCellSystem T U b f uC uD) ∨
    (¬ Finite T.V ∧ f =ᵐ[volume.restrict D] 0 ∧ IsMinimizerAmong (fun u => energy55Printed T U b (extendZero _ u))
      {v | (v : T.V) ∈ boundaryCellsMeeting T U} (fun v => uC (T.pos v)) uD)

/-- **The hypothesis of Theorem 5.4 on `u_D`, as printed** (PDF p. 33): if `G` is finite, `u_D : V̄[U] → ℝ` solves (5.24)
(`Revised.SolvesPrintedPDE`); if `G` is infinite, `ν ≡ 0` and `u_D` minimizes the printed (5.25) (`energy525Printed`,
vertex sum over `V̄[U]`) among all functions with `u = u_C` on `∂V[U]`. -/
def Case54Printed {T : OrthogonalTiling d} {U : Set (Euc d)} (μ : Measure (Euc d)) (ν : SignedMeasure (Euc d))
    (uC : Euc d → ℝ) (uD : closedCellsMeeting T U → ℝ) : Prop :=
  (Finite T.V ∧ Revised.SolvesPrintedPDE μ ν uC uD) ∨
    (¬ Finite T.V ∧ ν = 0 ∧ IsMinimizerAmong (fun u => energy525Printed T U μ (extendZero _ u))
      {v | (v : T.V) ∈ boundaryCellsMeeting T U} (fun v => uC (T.pos v)) uD)

/-! ## A finite additive constant does not change the minimisers -/

/-- If `G = F + c` on the admissible class `{g : g = φ on B}`, with a finite constant `c`, then `F` and `G` have the same
minimisers among the functions with `g = φ` on `B`. -/
theorem isMinimizerAmong_iff_of_eq_add {α : Type*} {F G : (α → ℝ) → ℝ≥0∞} {B : Set α} {φ u : α → ℝ} {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (h : ∀ g : α → ℝ, EqOn g φ B → G g = F g + c) :
    IsMinimizerAmong G B φ u ↔ IsMinimizerAmong F B φ u := by
  refine ⟨fun hu => ⟨hu.1, fun g hg => ?_⟩, fun hu => ⟨hu.1, fun g hg => ?_⟩⟩
  · have := hu.2 g hg
    rwa [h u hu.1, h g hg, ENNReal.add_le_add_iff_right hc] at this
  · rw [h u hu.1, h g hg, ENNReal.add_le_add_iff_right hc]
    exact hu.2 g hg

/-! ## The printed energies are the `V[U]` energies plus the vertex sum over `∂V[U]` -/

section Split

variable {T : OrthogonalTiling d} {U : Set (Euc d)}

/-- `∑_{v ∈ V̄[U]} = ∑_{v ∈ V[U]} + ∑_{v ∈ ∂V[U]}` (`V̄[U] = V[U] ∪ ∂V[U]`, a disjoint union). -/
lemma tsum_closedCellsMeeting (g : T.V → ℝ≥0∞) :
    ∑' v : closedCellsMeeting T U, g v =
      ∑' v : cellsMeeting T U, g v + ∑' v : boundaryCellsMeeting T U, g v := by
  have hd : Disjoint (cellsMeeting T U) (boundaryCellsMeeting T U) :=
    Set.disjoint_left.2 fun _ hv hb => hb.1 hv
  exact ENNReal.summable.tsum_union_disjoint hd ENNReal.summable

/-- The printed (5.5) is `energy55` (vertex sum over `V[U]`) plus the vertex sum over `∂V[U]`. -/
lemma energy55Printed_eq_add (b : Euc d → ℝ) (u : T.V → ℝ) :
    energy55Printed T U b u = energy55 T U b u +
      ∑' v : boundaryCellsMeeting T U, ENNReal.ofReal (cellIntegral T b v * u v ^ 2) := by
  rw [energy55Printed, energy55, tsum_closedCellsMeeting (fun v => ENNReal.ofReal (cellIntegral T b v * u v ^ 2)),
    add_assoc]

/-- The printed (5.25) is `printedEnergy` on `V[U]` plus the vertex sum over `∂V[U]`. -/
lemma energy525Printed_eq_add (μ : Measure (Euc d)) (u : T.V → ℝ) :
    energy525Printed T U μ u = printedEnergy T μ (cellsMeeting T U) u +
      ∑' v : boundaryCellsMeeting T U, μ (T.cell v).carrier * ENNReal.ofReal (u v ^ 2) := by
  rw [energy525Printed, printedEnergy,
    tsum_closedCellsMeeting (fun v => μ (T.cell v).carrier * ENNReal.ofReal (u v ^ 2)), add_assoc]

/-- On the admissible class (`g = u_C` on `∂V[U]`), the extension of `g` by `0` is `u_C` at the vertices of `∂V[U]`. -/
lemma extendZero_eq_of_eqOn_boundary {uC : Euc d → ℝ} {g : closedCellsMeeting T U → ℝ}
    (hg : EqOn g (fun v => uC (T.pos v)) {v | (v : T.V) ∈ boundaryCellsMeeting T U})
    (v : boundaryCellsMeeting T U) : extendZero _ g v = uC (T.pos v) := by
  have hv : (v : T.V) ∈ closedCellsMeeting T U := Or.inr v.2
  rw [extendZero_of_mem _ hv]
  exact hg (show ((⟨v, hv⟩ : closedCellsMeeting T U) : T.V) ∈ boundaryCellsMeeting T U from v.2)

end Split

/-! ## In the setting of §§4–5 the constant is finite, and the printed hypotheses are those of PW2-S35 -/

namespace Setting4

variable {T : OrthogonalTiling d} {U V D : Set (Euc d)} {δ : ℝ} {uC : Euc d → ℝ} (S : Setting4 T U V D δ uC)
include S

/-- **The constant is finite**: `∑_{v ∈ ∂V[U]} µ(P_v) u_C(v)² ≤ µ(V) M_{u_C}² < ∞` for `µ` with the decay condition on `V`
(the cells of `V̄[U]` lie in `V` and do not overlap for `µ`, Lemma 4.A(f); `|u_C| ≤ M_{u_C} = sup_V |u_C|` on `V`). -/
theorem boundaryMass_lt_top {μ : Measure (Euc d)} (hμ : ∃ δ' C, DecayCondition V μ δ' C) :
    ∑' v : boundaryCellsMeeting T U, μ (T.cell v).carrier * ENNReal.ofReal (uC (T.pos v) ^ 2) < ⊤ := by
  obtain ⟨δ', C, h⟩ := hμ
  have hM : ∀ v : boundaryCellsMeeting T U,
      ENNReal.ofReal (uC (T.pos v) ^ 2) ≤ ENNReal.ofReal (supAbs uC V ^ 2) := fun v => by
    have habs := S.regularOn.abs_le _ (S.meshCondition.pos_mem (Or.inr v.2))
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsum : ∑' v : boundaryCellsMeeting T U, μ (T.cell v).carrier ≤ μ V :=
    calc ∑' v : boundaryCellsMeeting T U, μ (T.cell v).carrier
        = ∑' v : boundaryCellsMeeting T U, μ ((T.cell v).carrier ∩ V) :=
          tsum_congr fun v => by rw [inter_eq_left.mpr (S.cell_subset_V (Or.inr v.2))]
      _ ≤ ∑' v : T.V, μ ((T.cell v).carrier ∩ V) :=
          ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective fun v : T.V => μ ((T.cell v).carrier ∩ V)
      _ ≤ μ V := tsum_measure_cell_inter_le T h S.one_le_d S.isOpen_V.measurableSet
  calc ∑' v : boundaryCellsMeeting T U, μ (T.cell v).carrier * ENNReal.ofReal (uC (T.pos v) ^ 2)
      ≤ ∑' v : boundaryCellsMeeting T U, μ (T.cell v).carrier * ENNReal.ofReal (supAbs uC V ^ 2) :=
        ENNReal.tsum_le_tsum fun v => mul_le_mul_right (hM v) _
    _ = (∑' v : boundaryCellsMeeting T U, μ (T.cell v).carrier) * ENNReal.ofReal (supAbs uC V ^ 2) :=
        ENNReal.tsum_mul_right
    _ ≤ μ V * ENNReal.ofReal (supAbs uC V ^ 2) := mul_le_mul_left hsum _
    _ < ⊤ := ENNReal.mul_lt_top (measure_lt_top_of_isBounded h S.isBounded_V) ENNReal.ofReal_lt_top

/-- **The printed (5.25) and `printedEnergy` on `V[U]` have the same minimisers** among the functions with `u = u_C` on
`∂V[U]`, for `µ` with the decay condition on `V`. -/
theorem isMinimizerAmong_energy525Printed_iff {μ : Measure (Euc d)} (hμ : ∃ δ' C, DecayCondition V μ δ' C)
    {uD : closedCellsMeeting T U → ℝ} :
    IsMinimizerAmong (fun u => energy525Printed T U μ (extendZero _ u))
        {v | (v : T.V) ∈ boundaryCellsMeeting T U} (fun v => uC (T.pos v)) uD ↔
      IsMinimizerAmong (fun u => printedEnergy T μ (cellsMeeting T U) (extendZero _ u))
        {v | (v : T.V) ∈ boundaryCellsMeeting T U} (fun v => uC (T.pos v)) uD :=
  isMinimizerAmong_iff_of_eq_add (S.boundaryMass_lt_top hμ).ne fun g hg => by
    rw [energy525Printed_eq_add]
    congr 1
    exact tsum_congr fun v => by rw [extendZero_eq_of_eqOn_boundary hg v]

/-- The printed (5.5) is the printed (5.25) for `µ = b dx` on `V` (as `energy55_eq` for the `V[U]` energies). -/
lemma energy55Printed_eq {b f : Euc d → ℝ} (hb : DensityData D b f) (u : T.V → ℝ) :
    energy55Printed T U b u = energy525Printed T U (hb.μ V) u := by
  rw [energy55Printed, energy525Printed]
  congr 1
  refine tsum_congr fun v => ?_
  have hv := v.2
  have h1 : hb.μ V (T.cell v).carrier = ENNReal.ofReal (cellIntegral T b v) := by
    rw [← ENNReal.ofReal_toReal (S.measure_cell_ne_top_μ hb hv)]
    congr 1
    exact hb.cellMass_μ T S.V_subset_D (S.cell_subset_V hv)
  rw [h1, ← ENNReal.ofReal_mul]
  rw [← S.cellKilling_eq hb hv]
  exact NNReal.coe_nonneg _

/-- **The printed (5.5) and `energy55` have the same minimisers** among the functions with `u = u_C` on `∂V[U]`. -/
theorem isMinimizerAmong_energy55Printed_iff {b f : Euc d → ℝ} (hb : DensityData D b f)
    {uD : closedCellsMeeting T U → ℝ} :
    IsMinimizerAmong (fun u => energy55Printed T U b (extendZero _ u))
        {v | (v : T.V) ∈ boundaryCellsMeeting T U} (fun v => uC (T.pos v)) uD ↔
      IsMinimizerAmong (fun u => energy55 T U b (extendZero _ u))
        {v | (v : T.V) ∈ boundaryCellsMeeting T U} (fun v => uC (T.pos v)) uD := by
  obtain ⟨Mb, hMb0, hMb⟩ := hb.bounded_b'
  have h1 : (fun u : closedCellsMeeting T U → ℝ => energy55Printed T U b (extendZero _ u)) =
      fun u => energy525Printed T U (hb.μ V) (extendZero _ u) := funext fun u => S.energy55Printed_eq hb _
  have h2 : (fun u : closedCellsMeeting T U → ℝ => energy55 T U b (extendZero _ u)) =
      fun u => printedEnergy T (hb.μ V) (cellsMeeting T U) (extendZero _ u) := funext fun u => S.energy55_eq hb _
  rw [h1, h2]
  exact S.isMinimizerAmong_energy525Printed_iff ⟨0, _, decayCondition_withDensity S.one_le_d V hMb0 hMb⟩

/-- **Lemma 5.1's hypothesis as printed is `Case51`.** -/
theorem case51Printed_iff {b f : Euc d → ℝ} (hb : DensityData D b f) {uD : closedCellsMeeting T U → ℝ} :
    Case51Printed T U b f uC uD ↔ Case51 T U b f uC uD :=
  or_congr Iff.rfl (and_congr Iff.rfl (S.isMinimizerAmong_energy55Printed_iff hb))

/-- **Proposition 5.2's hypothesis as printed is `Case52`.** -/
theorem case52Printed_iff {b f : Euc d → ℝ} (hb : DensityData D b f) {uD : closedCellsMeeting T U → ℝ} :
    Case52Printed D b f uC uD ↔ Case52 D b f uC uD :=
  or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (S.isMinimizerAmong_energy55Printed_iff hb)))

/-- **Theorem 5.4's hypothesis as printed is `Case54`**, for `µ` with the decay condition on `D`. -/
theorem case54Printed_iff {μ : Measure (Euc d)} {ν : SignedMeasure (Euc d)} (hμ : ∃ δ' C, DecayCondition D μ δ' C)
    {uD : closedCellsMeeting T U → ℝ} : Case54Printed μ ν uC uD ↔ Case54 μ ν uC uD := by
  obtain ⟨δ', C, h⟩ := hμ
  exact or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (S.isMinimizerAmong_energy525Printed_iff ⟨δ', C, decayCondition_mono h S.V_subset_D⟩)))

end Setting4

end ParameterizedWalk.Revised.S35
