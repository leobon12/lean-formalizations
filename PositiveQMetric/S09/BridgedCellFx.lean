import PositiveQMetric.S09.BridgedCellZ

/-!
# The exterior-product clauses with `Fx = Y_S Z_S` (bridged, SV-09.13/17)

`cellZ` is the cell inverse-crossing variable of the rescaled fine field at the block point, read on
the copy space; `cellZ_moment` bounds its `4q`-th moments uniformly (Lemma 5.2 at cell scale,
`cell_fine_inverse_crossing_moment`). With any measurable nonnegative core budget `Y_S` whose `4q`-th
moments are at most `e^{C_Y L}` (the Proposition 8.2 budget, §8), `exterior_product_clauses` gives the
`Fx` clauses for `Fx = Y_S Z_S` with `Eexp = max C_Y 0 / 2 + log (max C_Z 1) / 2`
(`cellActive_of_Y`). `network_bernstein_actual_cellY` is Proposition 9.3 for the actual sharp fields
with this remaining hypothesis: the §8 budget moment, and `S09CellBlockDataY` (penalty coefficients
and the per-ε clause at active cells).
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLQGMetric.DGZ (acrossDist measurable_acrossDist)
open scoped NNReal ENNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The cell inverse-crossing variable `Z_S` on the copy space. -/
def cellZ (Kn : NoiseKernel d) (K Mb n : ℕ) (xi p₀ : ℝ) (R : ℕ) (chiA eta : ℝ) (z : Space d)
    (ρo ρi : ℝ) (pt : CellIdx d K Mb → Space d) (S : CellIdx d K Mb)
    (ω : CopySpace (fun _ : CellIdx d K Mb => Coord)) : ℝ :=
  |crossingEnvelope (refQuantile Kn xi p₀ R) (chiA - eta) (n - K) /
    acrossDist xi (cellFineOnlyMap Kn K Mb n (pt S) (blockMerge (cellEnum d K Mb) (copyFst ω)))
      z ρo ρi|

theorem measurable_cellZ (Kn : NoiseKernel d) (K Mb n : ℕ) (xi p₀ : ℝ) (R : ℕ) (chiA eta : ℝ)
    (z : Space d) (ρo ρi : ℝ) (pt : CellIdx d K Mb → Space d) (S : CellIdx d K Mb) :
    Measurable (cellZ Kn K Mb n xi p₀ R chiA eta z ρo ρi pt S) := by
  have hcont : Measurable (fun f : Coord => cellFineOnlyMap Kn K Mb n (pt S) f) :=
    HigherDimLFPP.measurable_contField
      (H := fun y f => cellFineOnly Kn K Mb n f (pt S + (2 : ℝ) ^ (-(K : ℝ)) • y))
      (fun f => (cellFineOnlyMap Kn K Mb n (pt S) f).continuous)
      (fun y => measurable_cellFineOnly_eval Kn K Mb n _)
  have hq : Measurable (fun ω : CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      blockMerge (cellEnum d K Mb) (copyFst ω)) :=
    (measurable_blockMerge _).comp measurable_copyFst
  have hm : Measurable (fun φ : C(Space d, ℝ) => acrossDist xi φ z ρo ρi) :=
    measurable_acrossDist (fun φ => φ.continuous) (fun y => ContinuousMap.measurable_eval y)
      xi z _ _
  exact ((measurable_const.div (hm.comp (hcont.comp hq)))).abs

theorem cellZ_moment [NeZero d] (Kn : NoiseKernel d) {R_K : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → Kn.1 v = 0) {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) {theta : ℝ≥0∞} (htheta : theta ≤ 1)
    (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + R_K)⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M) (z : Space d) {ρi ρo : ℝ} (hρi : 0 ≤ ρi) (hρ : ρi < ρo)
    (hA : HigherDimLFPP.DGZ.cbox z ρo ⊆ HigherDimLFPP.DGZ.obox (0 : Space d) M) (chiA eta : ℝ)
    (q : ℕ) (hq : 1 ≤ q) :
    ∃ CZ : ℝ, ∀ (Mb : ℕ) {n K : ℕ} (_ : K ≤ n) (pt : CellIdx d K Mb → Space d)
      (S : CellIdx d K Mb),
      Integrable (fun ω => cellZ Kn K Mb n xi p₀ R chiA eta z ρo ρi pt S ω ^ (4 * q))
        (copyLaw (fun _ : CellIdx d K Mb => stdP)) ∧
      (∫ ω, cellZ Kn K Mb n xi p₀ R chiA eta z ρo ρi pt S ω ^ (4 * q)
        ∂(copyLaw (fun _ : CellIdx d K Mb => stdP))) ≤ CZ := by
  have hs : (0 : ℝ) < ((4 * q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * q)
  obtain ⟨Mmom, _, hmom⟩ := cell_fine_inverse_crossing_moment Kn hK hxi hR hp₀ hp₁ htheta hcount
    hsmall hM z hρi hρ hA chiA eta hs
  refine ⟨Mmom, fun Mb {n K} hKn pt S => ?_⟩
  obtain ⟨hi, hb⟩ := hmom Mb hKn (pt S)
  have hev : Even (4 * q) := ⟨2 * q, by ring⟩
  have e : (fun ω => cellZ Kn K Mb n xi p₀ R chiA eta z ρo ρi pt S ω ^ (4 * q)) =
      fun ω : CopySpace (fun _ : CellIdx d K Mb => Coord) =>
        (crossingEnvelope (refQuantile Kn xi p₀ R) (chiA - eta) (n - K) /
          acrossDist xi (cellFineOnlyMap Kn K Mb n (pt S)
            (blockMerge (cellEnum d K Mb) (copyFst ω))) z ρo ρi) ^ ((4 * q : ℕ) : ℝ) := by
    funext ω
    rw [cellZ, hev.pow_abs, Real.rpow_natCast]
  rw [e]
  exact ⟨hi, hb⟩

/-- The block data with `Fx = Y_S Z_S` fixed. -/
def S09CellBlockDataY (Kn : NoiseKernel d) (Mb n K : ℕ) (T : NetworkGeometry d)
    (α : ℝ) (Cs : Scale) (lamP : NetworkPenaltyParameter) (Rk : ℝ)
    (G : Coord → ℝ) (X : CellIdx d K Mb → Coord → ℝ) (R s : ℝ)
    (m L : ℕ) (C aT ξ k Θ carm Dδ Bx Cent Aco : ℝ) (_q : ℕ)
    (Yb Zb : CellIdx d K Mb → CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ) : Prop :=
  ∃ (Pc : Fin 2 → CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ)
    (M : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ),
    Integrable (fun p => M p ^ 2) (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) ∧
    (∫ p, M p ^ 2 ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP)))) ≤ (Aco * ((K : ℝ) + s + L + 1)) ^ 2 ∧
    (∀ p i S, 1 ≤ Pc i S p) ∧ (∀ p i S, Pc i S p ≤ M p) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 2 * Cs.val →
      ∀ NM : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → MarkedPolygonalNetwork T,
      (∀ p, (NM p).objective (s06_fieldDensity ξ (cellOldFields Kn Mb n K p).2)
          (fun i => s06_fieldBarrier (cellOldFields Kn Mb n K p).1 m n (T.center i) α) Cs lamP ≤
        networkF T (s06_fieldDensity ξ (cellOldFields Kn Mb n K p).2)
          (fun i => s06_fieldBarrier (cellOldFields Kn Mb n K p).1 m n (T.center i) α) Cs lamP +
            ε) →
      ∃ (u θ : CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ) (xf dd : Fin 2 → CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ),
        (∀ S, Measurable (u S)) ∧ (∀ S p, 0 ≤ u S p) ∧
        (∀ S h ω, u S (h, ω) ≤ (k * R * (Yb S ω * Zb S ω)) *
          (Real.exp (C * G h) * min 1 ((2 : ℝ) ^ (-aT * (K : ℝ)) * Real.exp (ξ * X S h)))) ∧
        (∀ h ω, ∑ S, u S (h, ω) ≤
          k * R * (Finset.univ.sup' Finset.univ_nonempty fun S' => (Yb S' ω * Zb S' ω)) *
            Real.exp (C * G h)) ∧
        (∀ S, Measurable (θ S)) ∧ (∀ p S, 0 ≤ θ S p) ∧ (∀ p, ∑ S, θ S p ≤ Θ) ∧
        (∀ i S, Measurable (dd i S)) ∧
        (∀ S ω, Integrable (fun h => dd 0 S (h, ω) + dd 1 S (h, ω)) stdP) ∧
        (∀ p i S, 0 ≤ xf i S p) ∧ (∀ p i S, xf i S p ≤ Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) ∧
        (∀ p i, ∑ S, xf i S p ≤ Bx) ∧ (∀ p i S, 0 ≤ dd i S p) ∧
        (∀ p i S, xf i S p = 0 → dd i S p = 0) ∧
        (∀ p i S, 0 < xf i S p → dd i S p ≤ Cent * xf i S p *
          (Pc i S p + Real.log (Dδ * (2 : ℝ) ^ ((m : ℝ) - K) / xf i S p))) ∧
        (∀ S h ω, (h, ω) ∈ cellActiveGood Kn K Mb →
          ¬ (NM (h, ω)).graph.trace ⊆ cellFree d K Mb Rk S →
          max (s06_logRatioF T ξ α m n Cs lamP (cellRcR Kn Mb n K
            (h, blockMerge (cellEnum d K Mb) (Function.update (fun j => copyZ j ω) S (copyZ' S ω))))
            - s06_logRatioF T ξ α m n Cs lamP (cellRcR Kn Mb n K
              (h, blockMerge (cellEnum d K Mb) (fun j => copyZ j ω)))) 0 ≤
            u S (h, ω) + (R * (2 : ℝ) ^ (-carm * L)) * Real.exp (C * G h) * θ S (h, ω) +
              lamP.val * (dd 0 S (h, ω) + dd 1 S (h, ω)) + Real.log (1 + ε / (2 * Cs.val)))

/-- **The exterior-product clauses from the §8 budget and the cell inverse-crossing variable.** -/
theorem cellActive_of_Y {Kn : NoiseKernel d} {Mb n K : ℕ} {T : NetworkGeometry d} {α : ℝ}
    {Cs : Scale} {lamP : NetworkPenaltyParameter} {Rk : ℝ} {G : Coord → ℝ}
    {X : CellIdx d K Mb → Coord → ℝ} {R s : ℝ} {m L : ℕ}
    {C aT ξ k Θ carm Dδ Bx Cent Aco : ℝ} {q : ℕ} {CY CZ : ℝ}
    {Yb Zb : CellIdx d K Mb → CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ} (hL : 1 ≤ L)
    (hYm : ∀ S, Measurable (Yb S)) (hY0 : ∀ S ω, 0 ≤ Yb S ω)
    (hY : ∀ S, Integrable (fun ω => Yb S ω ^ (4 * q)) (copyLaw (fun _ : CellIdx d K Mb => stdP)) ∧
      (∫ ω, Yb S ω ^ (4 * q) ∂(copyLaw (fun _ : CellIdx d K Mb => stdP))) ≤ Real.exp (CY * L))
    (hZm : ∀ S, Measurable (Zb S)) (hZ0 : ∀ S ω, 0 ≤ Zb S ω)
    (hZ : ∀ S, Integrable (fun ω => Zb S ω ^ (4 * q)) (copyLaw (fun _ : CellIdx d K Mb => stdP)) ∧
      (∫ ω, Zb S ω ^ (4 * q) ∂(copyLaw (fun _ : CellIdx d K Mb => stdP))) ≤ CZ)
    (h : S09CellBlockDataY Kn Mb n K T α Cs lamP Rk G X R s m L C aT ξ k Θ carm Dδ Bx Cent Aco q
      Yb Zb) :
    S09CellBlockDataActive Kn Mb n K T α Cs lamP Rk G X R s m L C aT ξ k
      (max CY 0 / 2 + Real.log (max CZ 1) / 2) Θ carm Dδ Bx Cent Aco q := by
  obtain ⟨hFm, hF0, hFi, hFmom⟩ := exterior_product_clauses
    (copyLaw (fun _ : CellIdx d K Mb => stdP)) hL hYm hZm hY0 hZ0 hY hZ
  obtain ⟨Pc, M, hrest⟩ := h
  exact ⟨fun S ω => Yb S ω * Zb S ω, Pc, M, hFm, hF0, hFi, hFmom, hrest⟩

/-- **Proposition 9.3, (9.8), for the actual sharp fields on the paper's probability space.**
Built: the full-field realization, the coarse × fine split at `2^{-K}`, the spatial cell blocks with
independent Gaussian block coordinates, the regularized realization (`cellRcR`), the coarse-field
clauses, measurability, `L²` and integrable sections. The exterior-product clauses are discharged with
`Fx = Y_S Z_S`: `Z_S` is the cell inverse-crossing variable (Lemma 5.2 at cell scale, proved) and
`Y_S` the Proposition 8.2 core budget, which enters only through its moment bound
`∫ Y_S^{4q} ≤ e^{C_Y L}` (`C_Y` fixed before all cutoffs). Remaining hypothesis: `S09CellBlockDataY`
(penalty-coefficient clauses and the per-ε surgery clause at active cells). -/
theorem network_bernstein_actual_cellY [NeZero d] (Kn : NoiseKernel d) (Mb : ℕ)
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
    (pt : (K : ℕ) → CellIdx d K Mb → Space d) {Rk : ℝ}
    (hKr : ∀ v : Space d, Rk ≤ ‖v‖ → Kn.1 v = 0)
    {xiZ : ℝ} (hxiZ : 0 < xiZ) {RZ : ℕ} (hRZ : 0 < RZ) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (RZ : ℝ) + Rk)⌉₊ + 1) ^ d))
    {MZ : ℕ} (hMZ : 1 ≤ MZ) (zZ : Space d) {ρi ρo : ℝ} (hρi : 0 ≤ ρi) (hρ : ρi < ρo)
    (hAZ : HigherDimLFPP.DGZ.cbox zZ ρo ⊆ HigherDimLFPP.DGZ.obox (0 : Space d) MZ)
    (chiA eta : ℝ) (CY : ℝ)
    {C aT k N gc Θ carm Dδ Bx Cent Aco : ℝ} {qo : ℕ} (C₀ L₀ : ℕ) (hC : 0 < C)
    (haT : 0 < aT) (hξ : 0 < ξ) (hqo : 1 ≤ qo) (hN : 0 ≤ N) (hk : 0 ≤ k)
    (hqrate : gc / (qo : ℝ) ≤ gaussianTruncationRate aT ξ / 4)
    (hcarm : 0 < carm) (hΘ : 0 ≤ Θ) (hDδ : 0 < Dδ) (hBx : 0 < Bx) (hAco : 1 ≤ Aco)
    (hCent : 0 < Cent) (hNbox : (1 + (2 * Mb + 3 : ℝ) ^ d) ≤ N)
    (hgc : (d : ℝ) * Real.log 2 ≤ gc)
    (hL₀ : 1 ≤ L₀)
    (hdata : ∀ n m T (lam : NetworkPenaltyParameter) (K L : ℕ), InFamily m T →
      m ≤ n → m + C₀ ≤ K → K ≤ n → L₀ ≤ L →
      ∃ Yb : CellIdx d K Mb → CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ,
        (∀ S, Measurable (Yb S)) ∧ (∀ S ω, 0 ≤ Yb S ω) ∧
        (∀ S, Integrable (fun ω => Yb S ω ^ (4 * qo)) (copyLaw (fun _ : CellIdx d K Mb => stdP)) ∧
          (∫ ω, Yb S ω ^ (4 * qo) ∂(copyLaw (fun _ : CellIdx d K Mb => stdP))) ≤
            Real.exp (CY * L)) ∧
        S09CellBlockDataY Kn Mb n K T α (Cs n) lam Rk
          (coarseBufferOsc (cellCoarseField Kn K Mb) (x₀ m T) Sbox Rosc K)
          (fun S => cellCoarseField Kn K Mb (pt K S))
          (R n) (1 + Real.log (R n)) m L C aT ξ k Θ carm Dδ Bx Cent Aco qo Yb
          (cellZ Kn K Mb n xiZ p₀ RZ chiA eta zZ ρo ρi (pt K))) :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (n m : ℕ) (T : NetworkGeometry d) (lam : NetworkPenaltyParameter),
        InFamily m T → m ≤ n → (m : ℝ) ≤ κ₀ * (1 + Real.log (R n)) →
        ∀ t : ℝ, 0 ≤ t →
          P {ω | t < |Real.log (s06_fieldF T ξ α (fun k => H k ω) (H n ω) m n (Cs n) lam) -
              ∫ ω', Real.log (s06_fieldF T ξ α (fun k => H k ω') (H n ω') m n (Cs n) lam) ∂P|} ≤
            ENNReal.ofReal (C * Real.exp
              (-c * t ^ 2 / (1 + Real.log (R n) + lam.val ^ 2 + t))) := by
  obtain ⟨CZ, hCZ⟩ := cellZ_moment Kn hKr hxiZ hRZ hp₀ hp₁ htheta hcount hsmall hMZ zZ hρi hρ hAZ
    chiA eta qo hqo
  have hEexp : 0 ≤ max CY 0 / 2 + Real.log (max CZ 1) / 2 := by
    have h1 := le_max_right CY 0
    have h2 : 0 ≤ Real.log (max CZ 1) := Real.log_nonneg (le_max_right _ _)
    positivity
  refine network_bernstein_actual_cellActive (C := C) (Cent := Cent)
    (Eexp := max CY 0 / 2 + Real.log (max CZ 1) / 2) Kn Mb hCW hcI R hR Cs InFamily
    hfam hW H hsharp x₀ hSbox hRosc pt hKr C₀ L₀ hC haT hξ hqo hN hk hqrate hcarm hΘ hDδ hBx hAco
    hEexp hCent hNbox hgc ?_
  intro n m T lam K L hT hmn hK hKn hL
  obtain ⟨Yb, hYm, hY0, hYmom, hrest⟩ := hdata n m T lam K L hT hmn hK hKn hL
  exact cellActive_of_Y (le_trans hL₀ hL) hYm hY0 hYmom
    (fun S => measurable_cellZ Kn K Mb n xiZ p₀ RZ chiA eta zZ ρo ρi (pt K) S)
    (fun S ω => abs_nonneg _) (fun S => hCZ Mb hKn (pt K) S) hrest

end PositiveQMetric

#print axioms PositiveQMetric.cellZ_moment
#print axioms PositiveQMetric.cellActive_of_Y
#print axioms PositiveQMetric.network_bernstein_actual_cellY
