import PositiveQMetric.S09.R7AsmGeo
import PositiveQMetric.S09.R7WindowOpt
import PositiveQMetric.S09.R7MarkNets
import PositiveQMetric.S09.R7MarkSurgery
import PositiveQMetric.S09.R7Convert
import PositiveQMetric.S09.R7Residual
import PositiveQMetric.S09.T092iiAssembly

/-!
# Round 7 (item 4): the objects of the per-cell assembly

* `R7SelSpec`: what `r7_select` gives for one cell (stage `k ≤ d`, moved centre `v`, the ambient orthant,
  and per target either "far" or a closed target orthant with `v` moved only in its clipped coordinates).
* `r7Yb`: the core budget `cellBudget(v, Y_graph) + 2 cellBudget(v, Y_marks) + 1`.
* `r7Pc`: T09-2ii's bound for `1 + log A` at the template of the cell, with the mark budget at the moved
  centre and oscillation `2 G_K`.
* `r7_budget_ae_ne_top`: a.s. finiteness of the budgets at the moved centres.
-/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP (Osc.box)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- What `r7_select` gives for one cell with centre `c`: stage `k`, moved centre `v`. -/
def R7SelSpec (T : NetworkGeometry d) (r : ℝ) (S : ℕ → ℝ) (c : Space d) (k : ℕ) (v : Space d) :
    Prop :=
  k ≤ d ∧ (∀ j, |v j - c j| ≤ r * S k) ∧
    ∃ (clG : Finset (Fin d)) (sgG : Fin d → ℤ), IsSignVec clG sgG ∧
      (∀ α : ℝ, blockHomothety v r '' ((fun x => v + x) ''
          (s08Band α (S (k + 1)) ∩ s08OrthantInt clG sgG)) ⊆ openBox (fun _ => -2) (fun _ => 2)) ∧
      openBox (fun _ => -2) (fun _ => 2) ⊆
        blockHomothety v r '' ((fun x => v + x) '' s08OrthantInt clG sgG) ∧
      ∀ i : Fin 2, (T.target i ∩ obox v (r * S (k + 1)) = ∅ ∨
        ∃ (clM : Finset (Fin d)) (sgM : Fin d → ℤ), IsSignVec clM sgM ∧
          (∀ α : ℝ, blockHomothety v r '' ((fun x => v + x) ''
            (s08Band α (S (k + 1)) ∩ s08Orthant clM sgM)) ⊆ T.target i) ∧
          T.target i ⊆ blockHomothety v r '' ((fun x => v + x) '' s08Orthant clM sgM) ∧
          (∀ j, j ∉ clM → v j = c j) ∧
          (∀ j, j ∈ clM → v j = T.center i j - T.halfSide i ∨ v j = T.center i j + T.halfSide i))

omit [NeZero d] in
theorem r7SelSpec_of_select (T : NetworkGeometry d) {r : ℝ} (hr : 0 < r) (S : ℕ → ℝ)
    (hS0 : 0 ≤ S 0) (hS : Monotone S) (hsmall : r * S (d + 1) ≤ 1 / 32)
    (hG1 : ∀ i, T.target i ⊆ cbox (0 : Space d) (3 / 2))
    (hG2 : ∀ x ∈ T.target 0, ∀ y ∈ T.target 1, ∃ j, 1 / 4 ≤ |x j - y j|)
    (hside : ∀ i, r * S (d + 1) < 2 * T.halfSide i)
    (c : Space d) (hc : c ∈ openBox (fun _ => -2 - r * S 0) (fun _ => 2 + r * S 0)) :
    ∃ k v, R7SelSpec T r S c k v := by
  obtain ⟨k, hkd, clG, sgG, v, hsg, hvc, hband, hall, hmarks⟩ :=
    r7_select T hr S hS0 hS hsmall hG1 hG2 hside c hc
  exact ⟨k, v, hkd, hvc, clG, sgG, hsg, hband, hall, hmarks⟩

/-- The core budget at the moved centres. -/
def r7Yb (K Mb : ℕ) (Yg Ym : Coord → ℝ≥0∞)
    (vc : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Space d) :
    {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ≥0∞ :=
  fun z ω => cellBudget K Mb (vc z) Yg ω + 2 * cellBudget K Mb (vc z) Ym ω + 1

/-- The penalty coefficient of the assembly: T09-2ii's bound for `1 + log A` at the template `kz z`,
mark budget at the moved centre `vc z`, oscillation `2 G_K`. -/
def r7Pc (Kn : NoiseKernel d) (ρ : Mollifier d) (RK Rρ : ℝ) (Mdep : Fin (d + 1) → ℕ → Coord → ℕ)
    (C0 : Fin (d + 1) → ℝ) (ξ cT p : ℝ) (R : ℕ) (η₇ p₀ : ℝ) (K Mb n : ℕ) (Ym : Coord → ℝ≥0∞)
    (Sbox Rosc Sb : ℝ) (vc : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Space d)
    (kz : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Fin (d + 1)) :
    Fin 2 → CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ
  | _, none => fun _ => 1
  | _, some z => fun q => (C0 (kz z) + cT + 3) *
      (1 + Real.posLog (refB Kn ρ ξ p R η₇ p₀ (n - K) * (cellBudget K Mb (vc z) Ym q.2).toReal /
          t092iiEnv Kn ρ ξ p₀ R η₇ (n - K)) +
        t092iiRefZ Kn (Mdep (kz z)) (r7r1 RK Rρ (kz z) + (1 + r7S RK Rρ (kz z))) (n - K)
          (cellPoint K Mb (cellCenter K z.1) q) +
        (2 * ξ * (2 * coarseBufferOsc (cellCoarseField Kn K Mb) 0 Sbox Rosc K q.1) +
          2 * depthSupMax (t092iiOldH Kn K Mb) 0 Sb n K q))

omit [NeZero d] in
theorem r7_budget_ae_ne_top (K Mb : ℕ) {Yf : Coord → ℝ≥0∞} (hY : Measurable Yf)
    {a : ℝ} (ha : 0 < a)
    (hmom : ∀ z : Space d, ∫⁻ ω, cellBudget K Mb z Yf ω ^ a
      ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≠ ⊤)
    (vc : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Space d) :
    ∀ᵐ q ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}, cellBudget K Mb (vc z) Yf q.2 ≠ ⊤ := by
  rw [ae_all_iff]
  intro z
  have h1 : ∀ᵐ ω ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)),
      cellBudget K Mb (vc z) Yf ω ^ a < ⊤ :=
    ae_lt_top ((measurable_cellBudget K Mb _ hY).pow_const a) (hmom _)
  have h2 : ∀ᵐ ω ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)),
      cellBudget K Mb (vc z) Yf ω ≠ ⊤ := by
    filter_upwards [h1] with ω hω
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos ha] at hω
    exact lt_irrefl _ hω
  exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h2

end PositiveQMetric

#print axioms PositiveQMetric.r7SelSpec_of_select
#print axioms PositiveQMetric.r7_budget_ae_ne_top
