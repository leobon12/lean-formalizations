import PositiveQMetric.S09.BridgedCellClauses

/-!
# Proposition 9.3 for the actual sharp fields with the coarse-field clauses discharged (bridged)

`S09CellSurgery` is the block data `S09BlockAnalytic` with the coarse quantities fixed:
`G = coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K` (the coarse buffer oscillation of the
realized depth-`K` field over the box) and `X S = cellCoarseField Kn K Mb (pt S)` (the coarse field
at a chosen point of block `S`), and without the `G`/`X` clauses, which are proved
(`cell_oscillation_clauses`, `cellCoarseField_hasLaw`). `H₀` no longer appears: it is produced
internally, before all cutoffs, by `cell_oscillation_clauses`.

`network_bernstein_actual_cellSurgery`: Proposition 9.3, (9.8), for the actual sharp fields on the
paper's probability space; remaining hypothesis `S09CellSurgery` for the concrete cell blocks.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The block data with the coarse quantities `G`, `X` fixed and their clauses removed. -/
def S09CellSurgery {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {E : ι → Type}
    [∀ i, MeasurableSpace (E i)] (ν : ∀ i, Measure (E i))
    (Ys : Coord × (∀ i, E i) → ℝ) (G : Coord → ℝ) (X : ι → Coord → ℝ) (R s lam : ℝ)
    (m K L : ℕ) (Cn C aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ) (q : ℕ) : Prop :=
  ∃ (Fx : ι → CopySpace E → ℝ)
    (Pc : Fin 2 → ι → Coord × CopySpace E → ℝ) (M : Coord × CopySpace E → ℝ),
    Measurable Ys ∧
    MemLp (fun p : Coord × CopySpace E => Ys (p.1, fun i => copyZ i p.2)) 2
      (stdP.prod (copyLaw ν)) ∧
    (∀ x, Integrable (fun h => Ys (h, x)) stdP) ∧
    (∀ S, Measurable (Fx S)) ∧ (∀ ω S, 0 ≤ Fx S ω) ∧
    (∀ S, Integrable (fun ω => Fx S ω ^ (2 * q)) (copyLaw ν)) ∧
    (Fintype.card ι : ℝ) ≤ N * Real.exp (gc * K) ∧
    (∀ S, (∫ ω, Fx S ω ^ (2 * q) ∂(copyLaw ν)) ≤ Real.exp (Eexp * L)) ∧
    Integrable (fun p => M p ^ 2) (stdP.prod (copyLaw ν)) ∧
    (∫ p, M p ^ 2 ∂(stdP.prod (copyLaw ν))) ≤ (Aco * ((K : ℝ) + s + L + 1)) ^ 2 ∧
    (∀ p i S, 1 ≤ Pc i S p) ∧ (∀ p i S, Pc i S p ≤ M p) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 2 * Cn →
      ∃ (u θ : ι → Coord × CopySpace E → ℝ) (xf d : Fin 2 → ι → Coord × CopySpace E → ℝ),
        (∀ S, Measurable (u S)) ∧ (∀ S p, 0 ≤ u S p) ∧
        (∀ S h ω, u S (h, ω) ≤ (k * R * Fx S ω) *
          (Real.exp (C * G h) * min 1 ((2 : ℝ) ^ (-aT * (K : ℝ)) * Real.exp (ξ * X S h)))) ∧
        (∀ h ω, ∑ S, u S (h, ω) ≤
          k * R * (Finset.univ.sup' Finset.univ_nonempty fun T => Fx T ω) *
            Real.exp (C * G h)) ∧
        (∀ S, Measurable (θ S)) ∧ (∀ p S, 0 ≤ θ S p) ∧ (∀ p, ∑ S, θ S p ≤ Θ) ∧
        (∀ i S, Measurable (d i S)) ∧
        (∀ S ω, Integrable (fun h => d 0 S (h, ω) + d 1 S (h, ω)) stdP) ∧
        (∀ p i S, 0 ≤ xf i S p) ∧ (∀ p i S, xf i S p ≤ Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) ∧
        (∀ p i, ∑ S, xf i S p ≤ Bx) ∧ (∀ p i S, 0 ≤ d i S p) ∧
        (∀ p i S, xf i S p = 0 → d i S p = 0) ∧
        (∀ p i S, 0 < xf i S p → d i S p ≤ Cent * xf i S p *
          (Pc i S p + Real.log (Dδ * (2 : ℝ) ^ ((m : ℝ) - K) / xf i S p))) ∧
        (∀ S h ω, max (Ys (h, Function.update (fun j => copyZ j ω) S (copyZ' S ω)) -
          Ys (h, fun j => copyZ j ω)) 0 ≤
            u S (h, ω) + (R * (2 : ℝ) ^ (-carm * L)) * Real.exp (C * G h) * θ S (h, ω) +
              lam * (d 0 S (h, ω) + d 1 S (h, ω)) + Real.log (1 + ε / (2 * Cn)))

/-- The full block data from the surgery data and the coarse clauses. -/
theorem blockAnalytic_of_cellSurgery {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {E : ι → Type} [∀ i, MeasurableSpace (E i)] {ν : ∀ i, Measure (E i)}
    {Ys : Coord × (∀ i, E i) → ℝ} {G : Coord → ℝ} {X : ι → Coord → ℝ} {R s lam : ℝ}
    {m K L : ℕ} {Cn C H₀ aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {q : ℕ}
    (hG : Measurable G)
    (hX : ∀ S, HasLaw (X S) (gaussianReal 0 ((K : ℝ) * Real.log 2).toNNReal) stdP)
    (hG1 : Integrable (fun h => Real.exp (C * G h)) stdP)
    (hosc1 : (∫ h, Real.exp (C * G h) ∂stdP) ≤ H₀ * Real.exp (H₀ * Real.sqrt K))
    (hG2 : Integrable (fun h => Real.exp (2 * C * G h)) stdP)
    (hosc2 : (∫ h, Real.exp (2 * C * G h) ∂stdP) ≤ H₀ * Real.exp (H₀ * Real.sqrt K))
    (h : S09CellSurgery ν Ys G X R s lam m K L Cn C aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco q) :
    S09BlockAnalytic ν Ys R s lam m K L Cn C H₀ aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco q := by
  obtain ⟨Fx, Pc, M, hYm, hY, hsec, hrest⟩ := h
  exact ⟨G, X, Fx, Pc, M, hYm, hY, hsec, hG, hX, hG1, hosc1, hG2, hosc2, hrest⟩

/-- **Proposition 9.3, (9.8), for the actual sharp fields, with the coarse-field clauses
discharged.** The box center `x₀ m T`, the box radius `Sbox`, the buffer factor `Rosc` and the block
points `pt K S` are fixed data; `H₀` is produced internally. Remaining hypothesis: the surgery data
`S09CellSurgery` for the cell blocks. -/
theorem network_bernstein_actual_cellSurgery [NeZero d] (Kn : NoiseKernel d) (Mb : ℕ)
    {CW cI ξ α : ℝ} (hCW : 0 ≤ CW) (hcI : 0 < cI)
    (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n) (Cs : ℕ → Scale)
    (InFamily : ℕ → NetworkGeometry d → Prop)
    (hfam : ∀ m T, InFamily m T →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W Kn (k : ℝ≥0) (fun x ω => H k ω x))
    (x₀ : ℕ → NetworkGeometry d → Space d) {Sbox Rosc : ℝ} (hSbox : 0 ≤ Sbox) (hRosc : 0 ≤ Rosc)
    (pt : (K : ℕ) → CellIdx d K Mb → Space d)
    {C aT k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {qo : ℕ} (C₀ L₀ : ℕ) (hC : 0 < C)
    (haT : 0 < aT) (hξ : 0 < ξ) (hqo : 1 ≤ qo) (hN : 0 ≤ N) (hk : 0 ≤ k)
    (hqrate : gc / (qo : ℝ) ≤ gaussianTruncationRate aT ξ / 4)
    (hcarm : 0 < carm) (hΘ : 0 ≤ Θ) (hDδ : 0 < Dδ) (hBx : 0 ≤ Bx) (hAco : 1 ≤ Aco)
    (hEexp : 0 ≤ Eexp)
    (hsurg : ∀ n m T (lam : NetworkPenaltyParameter) (K L : ℕ), InFamily m T →
      m ≤ n → m + C₀ ≤ K → K ≤ n → L₀ ≤ L →
      S09CellSurgery (fun _ : CellIdx d K Mb => stdP)
        (fun p => s06_logRatioF T ξ α m n (Cs n) lam
          (cellRc Kn Mb n K (p.1, blockMerge (cellEnum d K Mb) p.2)))
        (coarseBufferOsc (cellCoarseField Kn K Mb) (x₀ m T) Sbox Rosc K)
        (fun S => cellCoarseField Kn K Mb (pt K S))
        (R n) (1 + Real.log (R n)) lam.val m K L (Cs n).val C aT ξ k N gc Eexp Θ carm
        Dδ Bx Cent Aco qo) :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (n m : ℕ) (T : NetworkGeometry d) (lam : NetworkPenaltyParameter),
        InFamily m T → m ≤ n → (m : ℝ) ≤ κ₀ * (1 + Real.log (R n)) →
        ∀ t : ℝ, 0 ≤ t →
          P {ω | t < |Real.log (s06_fieldF T ξ α (fun k => H k ω) (H n ω) m n (Cs n) lam) -
              ∫ ω', Real.log (s06_fieldF T ξ α (fun k => H k ω') (H n ω') m n (Cs n) lam) ∂P|} ≤
            ENNReal.ofReal (C * Real.exp
              (-c * t ^ 2 / (1 + Real.log (R n) + lam.val ^ 2 + t))) := by
  obtain ⟨H₀, hH₀, hosc⟩ := cell_oscillation_clauses Kn hRosc hSbox hC
  refine network_bernstein_actual_cells (C := C) (Cent := Cent) (H₀ := H₀) Kn Mb hCW hcI R hR Cs
    InFamily hfam hW H hsharp C₀ L₀ haT hξ hH₀ hqo hN hk hqrate hcarm hΘ hDδ hBx hAco hEexp ?_
  intro n m T lam K L hT hmn hK hKn hL
  obtain ⟨hGm, hG1, hb1, hG2, hb2⟩ := hosc K Mb (x₀ m T)
  exact blockAnalytic_of_cellSurgery hGm (fun S => cellCoarseField_hasLaw Kn K Mb (pt K S))
    hG1 hb1 hG2 hb2 (hsurg n m T lam K L hT hmn hK hKn hL)

end PositiveQMetric

#print axioms PositiveQMetric.blockAnalytic_of_cellSurgery
#print axioms PositiveQMetric.network_bernstein_actual_cellSurgery
