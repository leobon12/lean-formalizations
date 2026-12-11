import PositiveQMetric.S09.BridgedCellAssembly
import PositiveQMetric.S09.BridgedLogBound

/-!
# The measurability and `L²` clauses of the cell block functional (bridged, SV-09.6/09.20)

For the cell split, the block functional `Ys = log(F/Cₙ) ∘ cellRc ∘ (id × blockMerge)` is measurable
(`cell_Ys_measurable`) and, along the copy space, in `L²` (`cell_Ys_memLp`): it is the literal
`log(F/Cₙ)` of the canonical sharp fields of the split white noise, composed with a
measure-preserving map, and `memLp_two_s06_logRatioF_sharp` applies.

`S09CellCore` is `S09CellSurgery` without these two clauses; `network_bernstein_actual_cellCore` is
Proposition 9.3 for the actual sharp fields with them discharged.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped NNReal

namespace PositiveQMetric

variable {d : ℕ}

theorem cell_Ys_measurable (Kn : NoiseKernel d) (Mb n K : ℕ) (T : NetworkGeometry d) (ξ α : ℝ)
    (m : ℕ) (Cs : Scale) (lam : NetworkPenaltyParameter) :
    Measurable (fun p : Coord × (CellIdx d K Mb → Coord) => s06_logRatioF T ξ α m n Cs lam
      (cellRc Kn Mb n K (p.1, blockMerge (cellEnum d K Mb) p.2))) :=
  measurable_s06_logRatioF_comp T ξ α m n Cs lam ((measurable_splitRcG _ _ Kn n).comp
    (measurable_fst.prodMk ((measurable_blockMerge _).comp measurable_snd)))

theorem cell_Ys_memLp [NeZero d] (Kn : NoiseKernel d) (Mb n K : ℕ) (T : NetworkGeometry d)
    (ξ α : ℝ) (m : ℕ) (Cs : Scale) (lam : NetworkPenaltyParameter) :
    MemLp (fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      s06_logRatioF T ξ α m n Cs lam
        (cellRc Kn Mb n K (p.1, blockMerge (cellEnum d K Mb) (fun i => copyZ i p.2)))) 2
      (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) := by
  have hs := cellSplit_spec d K Mb
  have hF : MemLp (fun y => s06_logRatioF T ξ α m n Cs lam
      (coordRfB (cellSplitBasis d K Mb) Kn n y)) 2 stdP :=
    memLp_two_s06_logRatioF_sharp Kn (isWhiteNoise_coordLim hs.orth hs.complete)
      (H := fun k y => coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn k) y)
      (fun j => isBandVersion_of_isSharpVersion (isSharpVersion_coordField hs.orth hs.complete Kn j))
      T ξ α m n Cs lam (measurable_s06_logRatioF_comp T ξ α m n Cs lam
        (measurable_coordRfB _ Kn n)).aestronglyMeasurable
  have hΦ : MeasurePreserving
      (fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
        splitEquiv.symm (p.1, blockMerge (cellEnum d K Mb) (copyFst p.2)))
      (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) stdP :=
    (MeasurePreserving.symm splitEquiv measurePreserving_splitEquiv).comp
      ((MeasurePreserving.id stdP).prod ((measurePreserving_blockMerge (cellEnum d K Mb)).comp
        (copySpace_fst_measurePreserving (fun _ : CellIdx d K Mb => stdP))))
  exact hF.comp_measurePreserving hΦ

/-- The surgery data without the measurability and `L²` clauses of the block functional. -/
def S09CellCore {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {E : ι → Type}
    [∀ i, MeasurableSpace (E i)] (ν : ∀ i, Measure (E i))
    (Ys : Coord × (∀ i, E i) → ℝ) (G : Coord → ℝ) (X : ι → Coord → ℝ) (R s lam : ℝ)
    (m K L : ℕ) (Cn C aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ) (q : ℕ) : Prop :=
  ∃ (Fx : ι → CopySpace E → ℝ)
    (Pc : Fin 2 → ι → Coord × CopySpace E → ℝ) (M : Coord × CopySpace E → ℝ),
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

/-- The surgery data from its core and the measurability/`L²` clauses. -/
theorem cellSurgery_of_core {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {E : ι → Type} [∀ i, MeasurableSpace (E i)] {ν : ∀ i, Measure (E i)}
    {Ys : Coord × (∀ i, E i) → ℝ} {G : Coord → ℝ} {X : ι → Coord → ℝ} {R s lam : ℝ}
    {m K L : ℕ} {Cn C aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {q : ℕ}
    (hYm : Measurable Ys)
    (hY : MemLp (fun p : Coord × CopySpace E => Ys (p.1, fun i => copyZ i p.2)) 2
      (stdP.prod (copyLaw ν)))
    (h : S09CellCore ν Ys G X R s lam m K L Cn C aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco q) :
    S09CellSurgery ν Ys G X R s lam m K L Cn C aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco q := by
  obtain ⟨Fx, Pc, M, hrest⟩ := h
  exact ⟨Fx, Pc, M, hYm, hY, hrest⟩

/-- **Proposition 9.3, (9.8), for the actual sharp fields, with the coarse-field, measurability
and `L²` clauses discharged.** Remaining hypothesis: `S09CellCore` for the cell blocks (the
integrable sections, the exterior-product and penalty-coefficient clauses, and the per-ε surgery
clause). -/
theorem network_bernstein_actual_cellCore [NeZero d] (Kn : NoiseKernel d) (Mb : ℕ)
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
    (hcore : ∀ n m T (lam : NetworkPenaltyParameter) (K L : ℕ), InFamily m T →
      m ≤ n → m + C₀ ≤ K → K ≤ n → L₀ ≤ L →
      S09CellCore (fun _ : CellIdx d K Mb => stdP)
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
  refine network_bernstein_actual_cellSurgery (C := C) (Cent := Cent) Kn Mb hCW hcI R hR Cs
    InFamily hfam hW H hsharp x₀ hSbox hRosc pt C₀ L₀ hC haT hξ hqo hN hk hqrate hcarm hΘ hDδ
    hBx hAco hEexp ?_
  intro n m T lam K L hT hmn hK hKn hL
  exact cellSurgery_of_core (cell_Ys_measurable Kn Mb n K T ξ α m (Cs n) lam)
    (cell_Ys_memLp Kn Mb n K T ξ α m (Cs n) lam) (hcore n m T lam K L hT hmn hK hKn hL)

end PositiveQMetric

#print axioms PositiveQMetric.cell_Ys_memLp
#print axioms PositiveQMetric.network_bernstein_actual_cellCore
