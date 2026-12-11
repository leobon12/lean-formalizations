import PositiveQMetric.S06.SharpLemma27
import PositiveQMetric.S05.Lemma54
import PositiveQMetric.S05.PathCosts
import PositiveQMetric.S04.PathApproximation
import PositiveQMetric.S04.Erasure

/-!
# The target menus and cheap marked arms of SV-06.12 from Lemma 5.4 (§5, landed)

Bridge of the §6 inputs `S05TargetMenuInput`, `S05MenuSeparationInput` and `S05CheapArmsInput`
(`S06/Inputs.lean`) to §5's Lemma 5.4 in the source form of PR-SV-05
(`lemma54_cheap_arms_averaged_barrier`, `S05/Lemma54.lean`; for the sharp field PR-SV-05-B's
`lemma54_sharp` has the same conclusion with no input).

Geometry (proof of Proposition 6.2, text lines 1443–1447: "A fixed finite choice of slabs
contains two separated subarms"). The reference crossing is that of the wide shell
`B̄₂(0) \ B₁(0)` (coordinate cubes, `R = 1`). A crossing path `γ` (predicate `s06Crosses`)
starts in `B̄₁`, stays in `B̄₂` and ends on `∂B₂`; in some coordinate `j` it reaches `±2`, so it
crosses, in the increasing direction (after reversal for the sign `-`), the two separated slabs
`{x_j ∈ [6/5,7/5]}` and `{x_j ∈ [8/5,9/5]}` (resp. `[-9/5,-8/5]`, `[-7/5,-6/5]`). Lemma 5.4,
applied to the in-slab subpath of each slab, gives one full arm per slab at a predetermined
mesh center, with a buffered grid interval and the averaged barrier bound for every section.

The menu at depth `m` (`s06Menu`) consists of the data (direction, two mesh centers, two
coordinates, two grid offsets) turned into `NetworkGeometry`s by `s06MkGeom`: ambient region
`(-3,3)^d`, closed target cubes of half-side `12·2⁻ᵐ`, intervals of the SV-05.8 grid (spacing
`2⁻ᵐ/(100d)`); only data with centers in `[-5/2,5/2]^d`, separated by `1/10`, are kept.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal

namespace PositiveQMetric

/-- `FiniteCutoffDistanceInput` (SV-04.1) holds: landed `S04` results. -/
theorem s06_finiteCutoffDistanceInput (d : ℕ) : FiniteCutoffDistanceInput d := by
  intro xi φ U hU _ x _ y _
  rw [S04.weightedDistanceIn_eq_euclidean_weightedDistOn xi φ hU x y,
    S04.euclidean_weightedDistOn]

/-- §5's literal barrier (5.9) is §6's `s06_barrier`. -/
theorem s06_barrier_eq_S05 {d : ℕ} (α : ℝ) (m n : ℕ) (H : ℕ → Space d → ℝ) (z x : Space d) :
    barrier α m n H z x = s06_barrier H m n z α x := by
  unfold barrier s06_barrier
  congr 1
  funext j
  rw [max_comm]

theorem s06_rscale_eq {m : ℕ} : rscale m = (2 : ℝ) ^ (-(m : ℝ)) := by
  rw [rscale, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]

/-- The crossing predicate of SV-06.12: a path from the inner cube `B̄₁` to `∂B₂`, inside `B̄₂`. -/
def s06Crosses {d : ℕ} (γ : ℝ → Space d) : Prop :=
  MapsTo γ (Icc 0 1) (cbox (0 : Space d) 2) ∧ γ 0 ∈ cbox (0 : Space d) 1 ∧ γ 1 ∉ obox (0 : Space d) 2

/-- The slab of index `(j, sign, which)`: lower end. -/
def s06SlabLo : Bool → Bool → ℝ
  | true, false => 6 / 5
  | true, true => 8 / 5
  | false, false => -9 / 5
  | false, true => -7 / 5

/-- The slab upper end. -/
def s06SlabHi (s w : Bool) : ℝ := s06SlabLo s w + 1 / 5

theorem s06SlabLo_lt_hi (s w : Bool) : s06SlabLo s w < s06SlabHi s w := by
  unfold s06SlabHi; linarith

theorem s06Slab_abs_le (s w : Bool) : |s06SlabLo s w| ≤ 2 ∧ |s06SlabHi s w| ≤ 2 := by
  cases s <;> cases w <;> simp [s06SlabHi, s06SlabLo, abs_le] <;> norm_num

/-- The two slabs of one direction are separated by `1/5` (in the order of the reversed
path for the sign `-`). -/
theorem s06Slab_sep (s : Bool) :
    (s = true → s06SlabHi s false + 1 / 5 ≤ s06SlabLo s true) ∧
    (s = false → s06SlabHi s false + 1 / 5 ≤ s06SlabLo s true) := by
  cases s <;> simp [s06SlabHi, s06SlabLo] <;> norm_num

/-- The pathwise conclusion of Lemma 5.4 on its good event, for one slab `{x_{i₀} ∈ [a,b]}` of
the working cube `B̄_{RW}`, mesh `(σ, N)`, slacks `ζ, η`, at depths `m ≤ n` and sample `ω`. -/
def S05Lemma54Good {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → C(Space d, ℝ)) (H : ℕ → Space d → Ω → ℝ) (xi Qa p₀ : ℝ) (R : ℕ) (RW : ℝ)
    (i₀ : Fin d) (a b alpha L eps : ℝ) (σ : ℕ → ℝ) (N : ℕ → ℕ) (zeta eta : ℝ) (m n : ℕ)
    (ω : Ω) : Prop :=
  ∀ (Pp : ℝ → Space d) (s t : ℝ), s ≤ t → ContinuousOn Pp (Icc s t) →
    MapsTo Pp (Icc s t) (cbox (0 : Space d) RW) → Pp s i₀ ≤ a → b ≤ Pp t i₀ →
    HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (X n ω) univ) Pp s t ≤
      ENNReal.ofReal (L * crossingEnvelope (lowCrossingQuantile P X xi p₀ R)
        (1 - xi * Qa - eta) n) →
    ∃ u v : ℝ, s ≤ u ∧ u < v ∧ v ≤ t ∧
      ∃ S : FiniteExitDecomposition Pp u v (rscale m),
        ∃ k < S.count, ∃ z ∈ boxF (0 : Zd d) (N m), SlabArmDataAt S (σ m) k z ∧
          HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (X n ω) univ) Pp
              (S.time k) (S.time (k + 1)) ≤
            ENNReal.ofReal (L * crossingEnvelope (lowCrossingQuantile P X xi p₀ R)
                (1 - xi * Qa - eta) n *
              Real.exp (-(xi * Qa) * m * Real.log 2 + xi * H m (latPt (σ m) z) ω) *
              Real.exp (zeta * m)) ∧
          ∀ (j : Fin d) (g : ℤ),
            min (Pp (S.time k) j) (Pp (S.time (k + 1)) j) + rscale m / (100 * (d : ℝ)) ≤
                (g : ℝ) * (rscale m / (100 * (d : ℝ))) →
            ((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ))) ≤
                max (Pp (S.time k) j) (Pp (S.time (k + 1)) j) - rscale m / (100 * (d : ℝ)) →
            ∀ sec : ℝ → Space d, AEMeasurable sec (volume.restrict (Icc
                ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
                (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))))) →
              (∀ τ ∈ Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
                  (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))),
                sec τ ∈ Pp '' Icc (S.time k) (S.time (k + 1)) ∧ sec τ j = τ) →
              (∫ τ in Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
                  (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))),
                  barrier alpha m n (fun k x => H k x ω) (latPt (σ m) z) (sec τ)) /
                (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ))) -
                  (g : ℝ) * (rscale m / (100 * (d : ℝ)))) ≤ eps * m

/-- Lemma 5.4 in the source form of §5 (`lemma54_cheap_arms_averaged_barrier`), for one slab
`{x_{i₀} ∈ [a,b]}` of the working cube `B̄_{RW}`, cost bound `L Cₙ` and barrier tolerance `ε`.
Producer: PR-SV-05, `lemma54_cheap_arms_averaged_barrier` (with its named inputs, see
`s06_lemma54Source_of_lemma54`); for the actual sharp field with no input, PR-SV-05-B's
`lemma54_sharp` (`S05/B_SharpLemma54.lean`). -/
def S05Lemma54SourceInput {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → C(Space d, ℝ)) (H : ℕ → Space d → Ω → ℝ) (xi Qa p₀ : ℝ) (R : ℕ) (RW : ℝ)
    (i₀ : Fin d) (a b alpha L eps : ℝ) : Prop :=
  ∃ Cmesh : ℝ, 0 < Cmesh ∧ ∃ σ : ℕ → ℝ, ∃ N : ℕ → ℕ,
    (∀ m, 0 < σ m ∧ ((boxF (0 : Zd d) (N m)).card : ℝ) ≤ Cmesh * (2 : ℝ) ^ (d * m)) ∧
    ∃ delta : ℝ, 0 < delta ∧ ∃ zeta : ℝ, 0 < zeta ∧ ∃ eta0 : ℝ, 0 < eta0 ∧
    ∀ eta : ℝ, 0 < eta → eta ≤ eta0 → ∀ pe : ℝ, 0 < pe → ∃ Mm : ℕ, ∀ m : ℕ, Mm ≤ m →
      ∀ n : ℕ, m ≤ n → ∃ E : Set Ω, MeasurableSet E ∧ 1 - pe ≤ P.real E ∧
        ∀ ω ∈ E, S05Lemma54Good P X H xi Qa p₀ R RW i₀ a b alpha L eps σ N zeta eta m n ω

/-- `S05Lemma54SourceInput` from PR-SV-05's landed `lemma54_cheap_arms_averaged_barrier` in
the sharp model (`X` the chosen and the sharp model), carrying exactly its named inputs:
`FineSplitInput`, `CoarseInfimumTailInput`, `AnnularQuantileRateInput`,
`CoarseShellOscillationInput` (twice), `CellOscillationTailAllInput`; `FiniteCutoffDistanceInput`
is discharged (`s06_finiteCutoffDistanceInput`). -/
theorem s06_lemma54Source_of_lemma54 {d : ℕ} (hd : 0 < d) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : HigherDimLFPP.WN d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ n, Measurable (X n))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ)) {B : ℝ}
    (hsplit : FineSplitInput P W X G F B)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + B)⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M) (hcoarse : CoarseInfimumTailInput P X G (obox (0 : Space d) M))
    {a₁ a₂ κ : ℝ} (ha₁ : 0 ≤ a₁) (hκ : 0 < κ) (hgap : a₁ + κ < a₂ - κ)
    (hA : cbox (0 : Space d) (a₂ - κ) ⊆ obox (0 : Space d) M)
    {Qa : ℝ} (hrate : AnnularQuantileRateInput (lowCrossingQuantile P X xi p₀ R) (1 - xi * Qa))
    (H : ℕ → Space d → Ω → ℝ) (hHX : ∀ m ω x, X m ω x = H m x ω)
    (hHc : ∀ k ω, Continuous (fun x => H k x ω))
    {RW : ℝ} (hRW : 0 ≤ RW) {aT : ℝ} (Tsh : ℕ → Space d → Set (Space d))
    (hoscsh : CoarseShellOscillationInput P H G (cbox (0 : Space d) RW) aT Tsh)
    (hTsh : ∀ k, ∀ x ∈ cbox (0 : Space d) RW, Metric.ball x (3 * rscale k) ⊆ Tsh k x)
    (i₀ : Fin d) {a b : ℝ} (hab : a < b)
    (hboxsh : cbox (0 : Space d) (RW + (b - a) / 2) ⊆ obox (0 : Space d) M)
    (Tpoly : ℕ → Space d → Set (Space d))
    (hshellosc : CoarseShellOscillationInput P H G (cbox (0 : Space d) RW) a₂ Tpoly)
    {C0 : ℕ} (hcell : CellOscillationTailAllInput P H (cbox (0 : Space d) (RW + 1)) 2 C0)
    (hC0 : a₂ * rscale C0 < 1 / (100 * (d : ℝ)))
    {alpha L eps : ℝ} (halpha : 0 ≤ alpha) (hβ₀ : 0 < 1 + xi * alpha - xi * Qa)
    (hL : 0 < L) (heps : 0 < eps) :
    S05Lemma54SourceInput P X H xi Qa p₀ R RW i₀ a b alpha L eps :=
  lemma54_cheap_arms_averaged_barrier hd P hW X hX G F hsplit (s06_finiteCutoffDistanceInput d)
    hxi hR hp₀ hp₁ htheta hcount hsmall hM hcoarse ha₁ hκ hgap hA X hX G F hsplit hsmall hM
    hcoarse hrate H hHX hHc hRW Tsh hoscsh hTsh i₀ hab hboxsh Tpoly hshellosc hcell hC0 halpha
    hβ₀ hL heps

/-- One arm of Lemma 5.4 inside one slab: for a path `P` on `[0,1]` in `B̄₂` crossing the slab
`{x_j ∈ [a,b]}` increasingly, the good event gives a full arm `P([u,v])` inside the slab, at a
mesh center `c` (`P([u,v]) ⊆ B(c, 2r)`), with a buffered grid interval covered by the arm and the
averaged barrier bound for every section. -/
theorem s06_slab_arm {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → C(Space d, ℝ)} {H : ℕ → Space d → Ω → ℝ} {xi Qa p₀ : ℝ} {R : ℕ}
    {j : Fin d} {a b alpha L eps : ℝ} {σ : ℕ → ℝ} {N : ℕ → ℕ} {zeta eta : ℝ} {m n : ℕ} {ω : Ω}
    (hgood : S05Lemma54Good P X H xi Qa p₀ R 2 j a b alpha L eps σ N zeta eta m n ω)
    (hab : a < b) {Pp : ℝ → Space d} (hPc : ContinuousOn Pp (Icc 0 1))
    (hPmap : MapsTo Pp (Icc 0 1) (cbox (0 : Space d) 2)) (h0 : Pp 0 j ≤ a) (h1 : b ≤ Pp 1 j)
    (hcost : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 →
      HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (X n ω) univ) Pp s t ≤
        ENNReal.ofReal (L * crossingEnvelope (lowCrossingQuantile P X xi p₀ R)
          (1 - xi * Qa - eta) n)) :
    ∃ z ∈ boxF (0 : Zd d) (N m), ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧
      MapsTo Pp (Icc u v) (Metric.ball (latPt (σ m) z) (2 * rscale m)) ∧
      dist (Pp u) (latPt (σ m) z) ≤ rscale m / 4 ∧ Pp u j ∈ Icc a b ∧
      ∃ (j' : Fin d) (g : ℤ),
        latPt (σ m) z j' - 2 * rscale m ≤ (g : ℝ) * (rscale m / (100 * (d : ℝ))) ∧
        (g : ℝ) * (rscale m / (100 * (d : ℝ))) ≤ latPt (σ m) z j' + 2 * rscale m ∧
        (∀ y ∈ Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
            (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))), ∃ τ ∈ Icc u v, Pp τ j' = y) ∧
        ∀ sec : ℝ → Space d, AEMeasurable sec (volume.restrict (Icc
            ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
            (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))))) →
          (∀ τ ∈ Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
              (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))),
            sec τ ∈ Pp '' Icc u v ∧ sec τ j' = τ) →
          (∫ τ in Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
              (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))),
              barrier alpha m n (fun k x => H k x ω) (latPt (σ m) z) (sec τ)) /
            (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ))) -
              (g : ℝ) * (rscale m / (100 * (d : ℝ)))) ≤ eps * m := by
  obtain ⟨s, t, hs0, hst, ht1, hsa, htb, hin⟩ :=
    exists_slab_subpath zero_le_one hab hPc j h0 h1
  have hsub : Icc s t ⊆ Icc 0 1 := Icc_subset_Icc hs0 ht1
  obtain ⟨u, v, hsu, huv, hvt, S, k, hk, z, hz, harm, -, hbar⟩ :=
    hgood Pp s t hst.le (hPc.mono hsub) (hPmap.mono_left hsub) hsa.le htb.ge
      (hcost s t hs0 hst.le ht1)
  obtain ⟨hdist, hball, -, -, j', g, hg1, hg2, hcov, hw1, hw2⟩ := harm
  have hcomp := S.completed k hk
  have htk : S.time k ∈ Icc u v := S.time_mem k
  have htk1 : S.time (k + 1) ∈ Icc u v := S.time_mem (k + 1)
  refine ⟨z, hz, S.time k, S.time (k + 1), hs0.trans (hsu.trans htk.1), hcomp.1,
    (htk1.2.trans hvt).trans ht1, hball, hdist, ?_, j', g, hw1, hw2, hcov, ?_⟩
  · exact hin _ ⟨hsu.trans htk.1, htk.2.trans hvt⟩
  · exact hbar j' g hg1 hg2

/-! ### Network geometries from arm data -/

/-- The network geometry of two arm data at scale `r`, if admissible. -/
def s06MkGeom {d : ℕ} (r : ℝ) (c : Fin 2 → Space d) (j : Fin 2 → Fin d) (l rr : Fin 2 → ℝ) :
    Option (NetworkGeometry d) := by
  classical
  exact if h : 0 < r ∧ 12 * r < 1 / 2 ∧ (∀ i, c i ∈ cbox (0 : Space d) (5 / 2)) ∧
      (∀ i, l i < rr i) ∧ (∀ i, |l i - c i (j i)| ≤ 3 * r) ∧ (∀ i, |rr i - c i (j i)| ≤ 3 * r) ∧
      1 / 10 ≤ ‖c 1 - c 0‖ then
    some
      { ambient := obox (0 : Space d) 3
        ambient_open := HigherDimLFPP.DGZ.isOpen_obox 0 3
        ambient_convex := HigherDimLFPP.DGZ.convex_obox 0 3
        ambient_bounded := isBounded_obox 0 3
        center := c
        halfSide := fun _ => 12 * r
        halfSide_pos := fun _ => by linarith [h.1]
        target_subset := fun i z hz k => by
          have h1 := hz k
          have h2 := h.2.2.1 i k
          simp only [PiLp.zero_apply, sub_zero] at h1 h2 ⊢
          rw [abs_le] at h1 h2
          rw [abs_lt]
          constructor <;> linarith [h.2.1]
        coordinate := j
        left := l
        right := rr
        interval_pos := h.2.2.2.1
        left_buffer := fun i => by have := h.2.2.2.2.1 i; linarith
        right_buffer := fun i => by have := h.2.2.2.2.2.1 i; linarith }
  else none

theorem s06MkGeom_spec {d : ℕ} {r : ℝ} {c : Fin 2 → Space d} {j : Fin 2 → Fin d}
    {l rr : Fin 2 → ℝ} {T : NetworkGeometry d} (hT : s06MkGeom r c j l rr = some T) :
    T.ambient = obox (0 : Space d) 3 ∧ T.center = c ∧ (∀ i, T.halfSide i = 12 * r) ∧
      T.coordinate = j ∧ T.left = l ∧ T.right = rr ∧
      0 < r ∧ 12 * r < 1 / 2 ∧ (∀ i, c i ∈ cbox (0 : Space d) (5 / 2)) ∧
      1 / 10 ≤ ‖c 1 - c 0‖ := by
  classical
  unfold s06MkGeom at hT
  split_ifs at hT with h
  cases hT
  exact ⟨rfl, rfl, fun _ => rfl, rfl, rfl, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2⟩

theorem s06MkGeom_isSome {d : ℕ} {r : ℝ} {c : Fin 2 → Space d} {j : Fin 2 → Fin d}
    {l rr : Fin 2 → ℝ} (h : 0 < r ∧ 12 * r < 1 / 2 ∧ (∀ i, c i ∈ cbox (0 : Space d) (5 / 2)) ∧
      (∀ i, l i < rr i) ∧ (∀ i, |l i - c i (j i)| ≤ 3 * r) ∧ (∀ i, |rr i - c i (j i)| ≤ 3 * r) ∧
      1 / 10 ≤ ‖c 1 - c 0‖) :
    ∃ T, s06MkGeom r c j l rr = some T := by
  classical
  unfold s06MkGeom
  rw [dif_pos h]
  exact ⟨_, rfl⟩

/-! ### The menu -/

/-- Grid offsets kept around a center (`|g δ - c_j| ≤ 2r`, `δ = r/(100d)`). -/
def s06GridW (d : ℕ) : ℤ := 200 * d + 2

/-- The menu data: direction `(j, sign)`, two mesh centers, two coordinates, two offsets. -/
abbrev S06MenuData (d : ℕ) := (Fin d × Bool) × (Zd d × Zd d × (Fin d × Fin d) × (ℤ × ℤ))

/-- The finite data set at depth `m` for meshes `σ, N` indexed by the slabs. -/
def s06MenuDataSet {d : ℕ} (N : Fin d × Bool × Bool → ℕ → ℕ) (m : ℕ) :
    Finset (S06MenuData d) :=
  (Finset.univ : Finset (Fin d × Bool)) ×ˢ
    (boxF (0 : Zd d) ((Finset.univ : Finset (Fin d × Bool × Bool)).sup fun l => N l m) ×ˢ
      boxF (0 : Zd d) ((Finset.univ : Finset (Fin d × Bool × Bool)).sup fun l => N l m) ×ˢ
      (Finset.univ : Finset (Fin d × Fin d)) ×ˢ
      (Finset.Icc (-s06GridW d) (s06GridW d) ×ˢ Finset.Icc (-s06GridW d) (s06GridW d)))

/-- The grid spacing `δ = 2⁻ᵐ/(100d)` of SV-05.8. -/
def s06GridStep (d m : ℕ) : ℝ := rscale m / (100 * (d : ℝ))

/-- The arm center of slab `(js, w)` from the mesh index `z`. -/
def s06Center {d : ℕ} (σ : Fin d × Bool × Bool → ℕ → ℝ) (m : ℕ) (js : Fin d × Bool) (w : Bool)
    (z : Zd d) : Space d :=
  latPt (σ (js.1, js.2, w) m) z

/-- The grid index of the offset `k` around the center coordinate. -/
def s06GridIndex {d : ℕ} (m : ℕ) (c : Space d) (j : Fin d) (k : ℤ) : ℤ :=
  ⌊c j / s06GridStep d m⌋ + k

/-- The network geometry of a menu datum. -/
def s06GeomOf {d : ℕ} (σ : Fin d × Bool × Bool → ℕ → ℝ) (m : ℕ) (e : S06MenuData d) :
    Option (NetworkGeometry d) :=
  let cA := s06Center σ m e.1 false e.2.1
  let cB := s06Center σ m e.1 true e.2.2.1
  let gA := s06GridIndex m cA e.2.2.2.1.1 e.2.2.2.2.1
  let gB := s06GridIndex m cB e.2.2.2.1.2 e.2.2.2.2.2
  s06MkGeom (rscale m) ![cA, cB] ![e.2.2.2.1.1, e.2.2.2.1.2]
    ![(gA : ℝ) * s06GridStep d m, (gB : ℝ) * s06GridStep d m]
    ![((gA : ℝ) + 1) * s06GridStep d m, ((gB : ℝ) + 1) * s06GridStep d m]

/-- **The menu of SV-06.12 at depth `m`.** -/
def s06Menu {d : ℕ} (σ : Fin d × Bool × Bool → ℕ → ℝ) (N : Fin d × Bool × Bool → ℕ → ℕ)
    (m : ℕ) : Finset (NetworkGeometry d) := by
  classical
  exact (s06MenuDataSet N m).biUnion fun e => (s06GeomOf σ m e).toFinset

theorem s06Menu_spec {d : ℕ} {σ : Fin d × Bool × Bool → ℕ → ℝ} {N : Fin d × Bool × Bool → ℕ → ℕ}
    {m : ℕ} {T : NetworkGeometry d} (hT : T ∈ s06Menu σ N m) :
    T.ambient = obox (0 : Space d) 3 ∧ (∀ i, T.halfSide i = 12 * rscale m) ∧
      (∀ i, T.center i ∈ cbox (0 : Space d) (5 / 2)) ∧ 1 / 10 ≤ ‖T.center 1 - T.center 0‖ ∧
      0 < rscale m ∧ 12 * rscale m < 1 / 2 ∧
      T.right 0 - T.left 0 = s06GridStep d m ∧ T.right 1 - T.left 1 = s06GridStep d m := by
  classical
  unfold s06Menu at hT
  obtain ⟨e, -, he⟩ := Finset.mem_biUnion.mp hT
  rw [Option.mem_toFinset] at he
  obtain ⟨hamb, hc, hhalf, -, hl, hr, hr0, hr1, hcb, hsep⟩ := s06MkGeom_spec he
  refine ⟨hamb, hhalf, by rw [hc]; exact hcb, by rw [hc]; exact hsep, hr0, hr1, ?_, ?_⟩
  · rw [hl, hr]; simp; ring
  · rw [hl, hr]; simp; ring


/-- A point of the closed cube `c + [-h,h]^d` is within `d h` of `c`. -/
theorem s06_norm_sub_le_of_box {d : ℕ} {c x : Space d} {h : ℝ} (hh : 0 ≤ h)
    (hx : x ∈ HigherDimLFPP.Osc.box c h) : ‖x - c‖ ≤ d * h := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ i, ‖(x - c) i‖ ^ 2) ≤ d * h ^ 2 := by
    calc (∑ i, ‖(x - c) i‖ ^ 2) ≤ ∑ _i : Fin d, h ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
          have := hx i
          nlinarith [abs_le.mp this, sq_abs (x i - c i)]
      _ = d * h ^ 2 := by simp
  calc Real.sqrt (∑ i, ‖(x - c) i‖ ^ 2) ≤ Real.sqrt (d * h ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * h := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hh]
    _ ≤ d * h := by
        apply mul_le_mul_of_nonneg_right _ hh
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · simp [h0]
        · have h1 : (1 : ℝ) ≤ d := by exact_mod_cast h0
          calc Real.sqrt d ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = d := Real.sqrt_sq (by positivity)

/-- Monotonicity of the integer boxes `boxF 0 N`. -/
theorem s06_boxF_mono {d : ℕ} {N N' : ℕ} (h : N ≤ N') {z : Zd d}
    (hz : z ∈ boxF (0 : Zd d) N) : z ∈ boxF (0 : Zd d) N' := by
  rw [mem_boxF] at hz ⊢
  intro i
  exact (hz i).trans (by exact_mod_cast h)

/-- The menu's size bound, `card ≤ A 2^{2dm}`. -/
theorem s06Menu_card {d : ℕ} (hd : 0 < d) {σ : Fin d × Bool × Bool → ℕ → ℝ}
    {N : Fin d × Bool × Bool → ℕ → ℕ} {Cmesh : Fin d × Bool × Bool → ℝ}
    (hC : ∀ l m, ((boxF (0 : Zd d) (N l m)).card : ℝ) ≤ Cmesh l * (2 : ℝ) ^ (d * m))
    (hCpos : ∀ l, 0 < Cmesh l) (m : ℕ) :
    ((s06Menu σ N m).card : ℝ) ≤
      (2 * d * (∑ l, Cmesh l) ^ 2 * d ^ 2 * (2 * s06GridW d + 1) ^ 2 : ℝ) *
        (2 : ℝ) ^ (2 * d * m) := by
  classical
  haveI : Nonempty (Fin d × Bool × Bool) := ⟨(⟨0, hd⟩, true, true)⟩
  -- the menu is no larger than its data set
  have h1 : (s06Menu σ N m).card ≤ (s06MenuDataSet N m).card := by
    unfold s06Menu
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ e ∈ s06MenuDataSet N m, (s06GeomOf σ m e).toFinset.card
        ≤ ∑ _e ∈ s06MenuDataSet N m, 1 := Finset.sum_le_sum fun e _ => by
          cases (s06GeomOf σ m e) <;> simp
      _ = _ := by simp
  -- the mesh cardinality
  obtain ⟨lstar, -, hlstar⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin d × Bool × Bool))
    Finset.univ_nonempty (fun l => N l m)
  have hbox : ((boxF (0 : Zd d) ((Finset.univ : Finset (Fin d × Bool × Bool)).sup
      fun l => N l m)).card : ℝ) ≤ (∑ l, Cmesh l) * (2 : ℝ) ^ (d * m) := by
    rw [hlstar]
    refine (hC lstar m).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact Finset.single_le_sum (fun l _ => (hCpos l).le) (Finset.mem_univ lstar)
  have hW : (0 : ℤ) ≤ 2 * s06GridW d + 1 := by unfold s06GridW; positivity
  have hIcc : ((Finset.Icc (-s06GridW d) (s06GridW d)).card : ℝ) = 2 * s06GridW d + 1 := by
    rw [Int.card_Icc]
    have : (s06GridW d + 1 - -s06GridW d) = 2 * s06GridW d + 1 := by ring
    rw [this]
    have h := Int.toNat_of_nonneg hW
    exact_mod_cast h
  have hdata : ((s06MenuDataSet N m).card : ℝ) =
      (2 * d) * ((boxF (0 : Zd d) ((Finset.univ : Finset (Fin d × Bool × Bool)).sup
        fun l => N l m)).card : ℝ) ^ 2 * (d ^ 2 * (2 * s06GridW d + 1) ^ 2) := by
    unfold s06MenuDataSet
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    push_cast
    rw [hIcc]
    ring
  have hfin : ((s06MenuDataSet N m).card : ℝ) ≤
      (2 * d * (∑ l, Cmesh l) ^ 2 * d ^ 2 * (2 * s06GridW d + 1) ^ 2 : ℝ) *
        (2 : ℝ) ^ (2 * d * m) := by
    rw [hdata]
    have hb0 : (0 : ℝ) ≤ ((boxF (0 : Zd d) ((Finset.univ : Finset (Fin d × Bool × Bool)).sup
        fun l => N l m)).card : ℝ) := Nat.cast_nonneg _
    have hsq := pow_le_pow_left₀ hb0 hbox 2
    have hpow : ((2 : ℝ) ^ (d * m)) ^ 2 = (2 : ℝ) ^ (2 * d * m) := by
      rw [← pow_mul]; ring_nf
    have hW' : (0 : ℝ) ≤ (2 * s06GridW d + 1 : ℤ) := by exact_mod_cast hW
    calc (2 * d) * ((boxF (0 : Zd d) ((Finset.univ : Finset (Fin d × Bool × Bool)).sup
          fun l => N l m)).card : ℝ) ^ 2 * (d ^ 2 * (2 * s06GridW d + 1) ^ 2)
        ≤ (2 * d) * ((∑ l, Cmesh l) * (2 : ℝ) ^ (d * m)) ^ 2 *
            (d ^ 2 * (2 * s06GridW d + 1) ^ 2) := by
          gcongr
      _ = _ := by rw [mul_pow, hpow]; push_cast; ring
  exact (Nat.cast_le.mpr h1).trans hfin

/-- **`S05TargetMenuInput` for the menu of SV-06.12.** -/
theorem s06Menu_targetMenuInput {d : ℕ} (hd : 0 < d) {σ : Fin d × Bool × Bool → ℕ → ℝ}
    {N : Fin d × Bool × Bool → ℕ → ℕ} {Cmesh : Fin d × Bool × Bool → ℝ}
    (hC : ∀ l m, ((boxF (0 : Zd d) (N l m)).card : ℝ) ≤ Cmesh l * (2 : ℝ) ^ (d * m))
    (hCpos : ∀ l, 0 < Cmesh l) :
    S05TargetMenuInput (obox (0 : Space d) 3) (cbox (0 : Space d) (5 / 2)) (s06Menu σ N)
      (2 * d * (∑ l, Cmesh l) ^ 2 * d ^ 2 * (2 * s06GridW d + 1) ^ 2) (12 * d)
      (1 / (100 * d)) := by
  haveI : Nonempty (Fin d × Bool × Bool) := ⟨(⟨0, hd⟩, true, true)⟩
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hW : (0 : ℝ) < (2 * s06GridW d + 1 : ℤ) := by
    have : (0 : ℤ) < 2 * s06GridW d + 1 := by unfold s06GridW; positivity
    exact_mod_cast this
  have hCs : 0 < ∑ l, Cmesh l := Finset.sum_pos (fun l _ => hCpos l) Finset.univ_nonempty
  refine ⟨by push_cast at hW ⊢; positivity, fun m => ⟨s06Menu_card hd hC hCpos m, ?_⟩⟩
  intro T hT
  obtain ⟨hamb, hhalf, hcen, -, hr0, -, hw0, hw1⟩ := s06Menu_spec hT
  refine ⟨hamb, hcen, fun i x hx => ?_, fun i => ?_⟩
  · have hx' : x ∈ HigherDimLFPP.Osc.box (T.center i) (12 * rscale m) := by
      rw [← hhalf i]; exact hx
    refine (s06_norm_sub_le_of_box (by positivity) hx').trans (le_of_eq ?_)
    rw [s06_rscale_eq]; ring
  · have hstep : s06GridStep d m = 1 / (100 * d) * (2 : ℝ) ^ (-(m : ℝ)) := by
      unfold s06GridStep; rw [s06_rscale_eq]; field_simp
    fin_cases i
    · simp only [Fin.zero_eta]; rw [hw0, hstep]
    · simp only [Fin.mk_one]; rw [hw1, hstep]

/-- **`S05MenuSeparationInput` for the menu of SV-06.12.** -/
theorem s06Menu_separationInput {d : ℕ} (σ : Fin d × Bool × Bool → ℕ → ℝ)
    (N : Fin d × Bool × Bool → ℕ → ℕ) :
    S05MenuSeparationInput (obox (0 : Space d) 3) (s06Menu σ N) := by
  refine ⟨1 / 10, 1 / 2, by norm_num, by norm_num, fun m T hT => ?_⟩
  obtain ⟨-, -, hcen, hsep, -⟩ := s06Menu_spec hT
  refine ⟨hsep, fun t ht z hz k => ?_⟩
  have h0 := hcen 0 k
  have h1 := hcen 1 k
  simp only [PiLp.zero_apply, sub_zero] at h0 h1 ⊢
  have hzk : |z k - (AffineMap.lineMap (T.center 0) (T.center 1) t) k| < 1 / 2 := by
    have := HigherDimLFPP.DGZ.abs_apply_le_norm (z - AffineMap.lineMap (T.center 0) (T.center 1) t) k
    rw [PiLp.sub_apply] at this
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith
  have hp : (AffineMap.lineMap (T.center 0) (T.center 1) t) k =
      T.center 0 k + t * (T.center 1 k - T.center 0 k) := by
    rw [AffineMap.lineMap_apply_module]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hp] at hzk
  rw [abs_le] at h0 h1
  rw [abs_lt] at hzk ⊢
  obtain ⟨ht0, ht1⟩ := ht
  constructor <;> nlinarith

/-- The arm data of one mark, on the original path `γ`. -/
def S06ArmData {d : ℕ} {Ω : Type} (H : ℕ → Space d → Ω → ℝ) (alpha eps : ℝ) (m n : ℕ) (ω : Ω)
    (γ : ℝ → Space d) (c : Space d) (u u' : ℝ) (j' : Fin d) (g : ℤ) : Prop :=
  0 ≤ u ∧ u < u' ∧ u' ≤ 1 ∧ MapsTo γ (Icc u u') (Metric.ball c (2 * rscale m)) ∧
  c j' - 2 * rscale m ≤ (g : ℝ) * s06GridStep d m ∧ (g : ℝ) * s06GridStep d m ≤ c j' + 2 * rscale m ∧
  (∀ y ∈ Icc ((g : ℝ) * s06GridStep d m) (((g : ℝ) + 1) * s06GridStep d m),
    ∃ τ ∈ Icc u u', γ τ j' = y) ∧
  ∀ sec : ℝ → Space d, AEMeasurable sec (volume.restrict (Icc
      ((g : ℝ) * s06GridStep d m) (((g : ℝ) + 1) * s06GridStep d m))) →
    (∀ τ ∈ Icc ((g : ℝ) * s06GridStep d m) (((g : ℝ) + 1) * s06GridStep d m),
      sec τ ∈ γ '' Icc u u' ∧ sec τ j' = τ) →
    (∫ τ in Icc ((g : ℝ) * s06GridStep d m) (((g : ℝ) + 1) * s06GridStep d m),
        barrier alpha m n (fun k x => H k x ω) c (sec τ)) /
      (((g : ℝ) + 1) * s06GridStep d m - (g : ℝ) * s06GridStep d m) ≤ eps * m

theorem s06_rscale_le {m : ℕ} (hm : 6 ≤ m) : rscale m ≤ 1 / 64 := by
  unfold rscale
  calc (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ 6 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    _ = 1 / 64 := by norm_num

theorem s06_gridStep_pos {d m : ℕ} (hd : 0 < d) : 0 < s06GridStep d m := by
  unfold s06GridStep; have := rscale_pos m; have : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

theorem s06_gridStep_le {d m : ℕ} (hd : 0 < d) : s06GridStep d m ≤ rscale m := by
  unfold s06GridStep
  have h1 : (1 : ℝ) ≤ 100 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact div_le_self (rscale_pos m).le h1

/-- The integer offset of a grid index in the window lies in `[-W, W]`. -/
theorem s06_offset_mem {d m : ℕ} (hd : 0 < d) {c : Space d} {j' : Fin d} {g : ℤ}
    (h1 : c j' - 2 * rscale m ≤ (g : ℝ) * s06GridStep d m)
    (h2 : (g : ℝ) * s06GridStep d m ≤ c j' + 2 * rscale m) :
    g - ⌊c j' / s06GridStep d m⌋ ∈ Finset.Icc (-s06GridW d) (s06GridW d) := by
  have hδ := s06_gridStep_pos (m := m) hd
  have hrδ : 2 * rscale m / s06GridStep d m = 200 * d := by
    unfold s06GridStep
    have := rscale_pos m; have : (0 : ℝ) < d := by exact_mod_cast hd
    field_simp
    norm_num
  have hlo : c j' / s06GridStep d m - 200 * d ≤ g := by
    rw [← hrδ, ← sub_div, div_le_iff₀ hδ]; linarith
  have hhi : (g : ℝ) ≤ c j' / s06GridStep d m + 200 * d := by
    rw [← hrδ, ← add_div, le_div_iff₀ hδ]; linarith
  have hf1 := Int.floor_le (c j' / s06GridStep d m)
  have hf2 := Int.lt_floor_add_one (c j' / s06GridStep d m)
  rw [Finset.mem_Icc]
  unfold s06GridW
  constructor
  · have : ((-(200 * (d : ℤ) + 2) : ℤ) : ℝ) ≤ ((g - ⌊c j' / s06GridStep d m⌋ : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · have : ((g - ⌊c j' / s06GridStep d m⌋ : ℤ) : ℝ) ≤ ((200 * (d : ℤ) + 2 : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this

/-- **Building the menu datum.** Two arms of the original path, at mesh centers of the two slabs
of one direction, give a menu datum `T` whose marks carry the arms. -/
theorem s06_build_T {d : ℕ} (hd : 0 < d) {Ω : Type} {H : ℕ → Space d → Ω → ℝ}
    {σ : Fin d × Bool × Bool → ℕ → ℝ} {N : Fin d × Bool × Bool → ℕ → ℕ} {alpha eps : ℝ}
    {m n : ℕ} {ω : Ω} (hm6 : 6 ≤ m) {γ : ℝ → Space d} (js : Fin d × Bool)
    {z0 z1 : Zd d} (hz0 : z0 ∈ boxF (0 : Zd d) (N (js.1, js.2, false) m))
    (hz1 : z1 ∈ boxF (0 : Zd d) (N (js.1, js.2, true) m))
    (hc0 : s06Center σ m js false z0 ∈ cbox (0 : Space d) (5 / 2))
    (hc1 : s06Center σ m js true z1 ∈ cbox (0 : Space d) (5 / 2))
    (hsep : 1 / 10 ≤ ‖s06Center σ m js true z1 - s06Center σ m js false z0‖)
    {u0 u0' u1 u1' : ℝ} {j0 j1 : Fin d} {g0 g1 : ℤ}
    (h0 : S06ArmData H alpha eps m n ω γ (s06Center σ m js false z0) u0 u0' j0 g0)
    (h1 : S06ArmData H alpha eps m n ω γ (s06Center σ m js true z1) u1 u1' j1 g1) :
    ∃ T ∈ s06Menu σ N m, ∀ i : Fin 2, ∃ u u' : ℝ, 0 ≤ u ∧ u < u' ∧ u' ≤ 1 ∧
      MapsTo γ (Icc u u') (T.target i) ∧
      Icc (T.left i) (T.right i) ⊆ T.coord i '' (γ '' Icc u u') ∧
      ∀ σ' : ℝ → Space d, Measurable σ' →
        (∀ t ∈ Icc (T.left i) (T.right i), σ' t ∈ γ '' Icc u u' ∧ T.coord i (σ' t) = t) →
        (T.right i - T.left i)⁻¹ * ∫ t in Icc (T.left i) (T.right i),
          s06_barrier (fun k x => H k x ω) m n (T.center i) alpha (σ' t) ≤ eps * m := by
  classical
  set c0 := s06Center σ m js false z0 with hc0def
  set c1 := s06Center σ m js true z1 with hc1def
  set δ := s06GridStep d m with hδdef
  have hδ : 0 < δ := s06_gridStep_pos hd
  have hδr : δ ≤ rscale m := s06_gridStep_le hd
  have hr := rscale_pos m
  have hr64 := s06_rscale_le hm6
  have hw00 := h0.2.2.2.2.1
  have hw01 := h0.2.2.2.2.2.1
  have hw10 := h1.2.2.2.2.1
  have hw11 := h1.2.2.2.2.2.1
  -- the datum
  let e : S06MenuData d := (js, (z0, z1, (j0, j1),
    (g0 - ⌊c0 j0 / δ⌋, g1 - ⌊c1 j1 / δ⌋)))
  have he : e ∈ s06MenuDataSet N m := by
    unfold s06MenuDataSet
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_,
      Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨s06_offset_mem hd hw00 hw01, s06_offset_mem hd hw10 hw11⟩⟩⟩⟩⟩
    · exact s06_boxF_mono (Finset.le_sup (f := fun l => N l m) (Finset.mem_univ _)) hz0
    · exact s06_boxF_mono (Finset.le_sup (f := fun l => N l m) (Finset.mem_univ _)) hz1
  have hgeom : s06GeomOf σ m e = s06MkGeom (rscale m) ![c0, c1] ![j0, j1]
      ![(g0 : ℝ) * δ, (g1 : ℝ) * δ] ![((g0 : ℝ) + 1) * δ, ((g1 : ℝ) + 1) * δ] := by
    simp only [s06GeomOf, s06GridIndex, e, ← hc0def, ← hc1def, ← hδdef, add_sub_cancel]
  have hcond : 0 < rscale m ∧ 12 * rscale m < 1 / 2 ∧
      (∀ i, (![c0, c1] : Fin 2 → Space d) i ∈ cbox (0 : Space d) (5 / 2)) ∧
      (∀ i, (![(g0 : ℝ) * δ, (g1 : ℝ) * δ] : Fin 2 → ℝ) i <
        (![((g0 : ℝ) + 1) * δ, ((g1 : ℝ) + 1) * δ] : Fin 2 → ℝ) i) ∧
      (∀ i, |(![(g0 : ℝ) * δ, (g1 : ℝ) * δ] : Fin 2 → ℝ) i -
        (![c0, c1] : Fin 2 → Space d) i ((![j0, j1] : Fin 2 → Fin d) i)| ≤ 3 * rscale m) ∧
      (∀ i, |(![((g0 : ℝ) + 1) * δ, ((g1 : ℝ) + 1) * δ] : Fin 2 → ℝ) i -
        (![c0, c1] : Fin 2 → Space d) i ((![j0, j1] : Fin 2 → Fin d) i)| ≤ 3 * rscale m) ∧
      1 / 10 ≤ ‖(![c0, c1] : Fin 2 → Space d) 1 - (![c0, c1] : Fin 2 → Space d) 0‖ := by
    refine ⟨hr, by linarith, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, by simpa using hsep⟩
    · fin_cases i <;> simpa
    · fin_cases i <;> simp <;> linarith
    · fin_cases i <;> simp <;> rw [abs_le] <;> constructor <;> linarith
    · fin_cases i <;> simp <;> rw [abs_le] <;> constructor <;> nlinarith
  obtain ⟨T, hT⟩ := s06MkGeom_isSome hcond
  have hTmem : T ∈ s06Menu σ N m := by
    unfold s06Menu
    exact Finset.mem_biUnion.mpr ⟨e, he, by rw [Option.mem_toFinset, hgeom, hT]; rfl⟩
  obtain ⟨-, hcen, hhalf, hcoord, hleft, hright, -⟩ := s06MkGeom_spec hT
  refine ⟨T, hTmem, fun i => ?_⟩
  -- the common argument for one mark
  have key : ∀ (c : Space d) (u u' : ℝ) (j' : Fin d) (g : ℤ),
      S06ArmData H alpha eps m n ω γ c u u' j' g → T.center i = c → T.coordinate i = j' →
      T.left i = (g : ℝ) * δ → T.right i = ((g : ℝ) + 1) * δ →
      ∃ u u' : ℝ, 0 ≤ u ∧ u < u' ∧ u' ≤ 1 ∧
        MapsTo γ (Icc u u') (T.target i) ∧
        Icc (T.left i) (T.right i) ⊆ T.coord i '' (γ '' Icc u u') ∧
        ∀ σ' : ℝ → Space d, Measurable σ' →
          (∀ t ∈ Icc (T.left i) (T.right i), σ' t ∈ γ '' Icc u u' ∧ T.coord i (σ' t) = t) →
          (T.right i - T.left i)⁻¹ * ∫ t in Icc (T.left i) (T.right i),
            s06_barrier (fun k x => H k x ω) m n (T.center i) alpha (σ' t) ≤ eps * m := by
    intro c u u' j' g hdat hc hj hl hrr
    obtain ⟨hu0, huu, hu1, hball, -, -, hcov, hbar⟩ := hdat
    refine ⟨u, u', hu0, huu, hu1, fun t ht k => ?_, ?_, ?_⟩
    · have hb := hball ht
      rw [Metric.mem_ball, dist_eq_norm] at hb
      have := HigherDimLFPP.DGZ.abs_apply_le_norm (γ t - c) k
      rw [PiLp.sub_apply] at this
      change |γ t k - T.center i k| ≤ T.halfSide i
      rw [hc, hhalf i]
      linarith
    · intro y hy
      rw [hl, hrr] at hy
      obtain ⟨τ, hτ, hτy⟩ := hcov y hy
      refine ⟨γ τ, ⟨τ, hτ, rfl⟩, ?_⟩
      change γ τ (T.coordinate i) = y
      rw [hj]; exact hτy
    · intro σ' hσ' hsec
      have h := hbar σ' hσ'.aemeasurable (fun τ hτ => by
        have := hsec τ (by rw [hl, hrr]; exact hτ)
        refine ⟨this.1, ?_⟩
        have h2 := this.2
        change σ' τ (T.coordinate i) = τ at h2
        rwa [hj] at h2)
      rw [hl, hrr, hc, div_eq_inv_mul] at *
      simpa only [s06_barrier_eq_S05] using h
  fin_cases i
  · exact key c0 u0 u0' j0 g0 h0 (by rw [hcen]; rfl) (by rw [hcoord]; rfl) (by rw [hleft]; rfl)
      (by rw [hright]; rfl)
  · exact key c1 u1 u1' j1 g1 h1 (by rw [hcen]; rfl) (by rw [hcoord]; rfl) (by rw [hleft]; rfl)
      (by rw [hright]; rfl)

/-- Transfer of a slab arm of a reparametrized path `Pp` to the original path `γ`. -/
theorem s06_armData_of_slabArm {d : ℕ} {Ω : Type} {H : ℕ → Space d → Ω → ℝ} {alpha eps : ℝ}
    {m n : ℕ} {ω : Ω} {γ Pp : ℝ → Space d}
    (hrel : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      ∃ u' v' : ℝ, 0 ≤ u' ∧ u' < v' ∧ v' ≤ 1 ∧ Pp '' Icc u v = γ '' Icc u' v')
    {c : Space d} {u v : ℝ} (hu0 : 0 ≤ u) (huv : u < v) (hv1 : v ≤ 1)
    (hball : MapsTo Pp (Icc u v) (Metric.ball c (2 * rscale m)))
    {j' : Fin d} {g : ℤ}
    (hw1 : c j' - 2 * rscale m ≤ (g : ℝ) * (rscale m / (100 * (d : ℝ))))
    (hw2 : (g : ℝ) * (rscale m / (100 * (d : ℝ))) ≤ c j' + 2 * rscale m)
    (hcov : ∀ y ∈ Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
        (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))), ∃ τ ∈ Icc u v, Pp τ j' = y)
    (hbar : ∀ sec : ℝ → Space d, AEMeasurable sec (volume.restrict (Icc
        ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
        (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))))) →
      (∀ τ ∈ Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
          (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))),
        sec τ ∈ Pp '' Icc u v ∧ sec τ j' = τ) →
      (∫ τ in Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
          (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))),
          barrier alpha m n (fun k x => H k x ω) c (sec τ)) /
        (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ))) -
          (g : ℝ) * (rscale m / (100 * (d : ℝ)))) ≤ eps * m) :
    ∃ u' v' : ℝ, S06ArmData H alpha eps m n ω γ c u' v' j' g := by
  obtain ⟨u', v', hu'0, hu'v', hv'1, himg⟩ := hrel u v hu0 huv hv1
  refine ⟨u', v', hu'0, hu'v', hv'1, ?_, hw1, hw2, ?_, ?_⟩
  · intro τ hτ
    have : γ τ ∈ Pp '' Icc u v := by rw [himg]; exact ⟨τ, hτ, rfl⟩
    obtain ⟨τ0, hτ0, hτ0eq⟩ := this
    rw [← hτ0eq]; exact hball hτ0
  · intro y hy
    obtain ⟨τ, hτ, hτy⟩ := hcov y hy
    have : Pp τ ∈ γ '' Icc u' v' := by rw [← himg]; exact ⟨τ, hτ, rfl⟩
    obtain ⟨τ', hτ', hτ'eq⟩ := this
    exact ⟨τ', hτ', by rw [hτ'eq]; exact hτy⟩
  · intro sec hsec hval
    exact hbar sec hsec (fun τ hτ => by rw [himg]; exact hval τ hτ)

/-- The D-length of a path, and of its reversal, on any subinterval of `[0,1]` is at most the
LFPP cost of the path. -/
theorem s06_curveLength_le_lfpp {d : ℕ} {xi : ℝ} {φ : C(Space d, ℝ)} {γ : ℝ → Space d}
    {x y : Space d} (hγ : HigherDimLQGMetric.IsPiecewiseC1Path γ x y) (rev : Bool)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi φ univ)
        (fun τ => γ (if rev then 0 + 1 - τ else τ)) s t ≤ weightedLength xi φ γ := by
  have hγc : ContinuousOn γ (Icc 0 1) := hγ.continuousOn
  have hPc : ContinuousOn (fun τ => γ (if rev then 0 + 1 - τ else τ)) (Icc 0 1) := by
    cases rev
    · simpa using hγc
    · simp only [if_true]
      exact hγc.comp (by fun_prop) (fun τ hτ => ⟨by simp; linarith [hτ.2], by simp; linarith [hτ.1]⟩)
  rw [finiteCutoff_curveLength_eq (s06_finiteCutoffDistanceInput d) xi φ
    (hPc.mono (Icc_subset_Icc hs ht))]
  refine (HigherDimLQGMetric.weightedLength_mono_interval hs hst ht).trans ?_
  have h01 : HigherDimLQGMetric.weightedLength (fun x => Real.exp (xi * φ x))
      (fun τ => γ (if rev then 0 + 1 - τ else τ)) 0 1 =
      HigherDimLQGMetric.weightedLength (fun x => Real.exp (xi * φ x)) γ 0 1 := by
    cases rev
    · simp
    · simp only [if_true]
      exact HigherDimLQGMetric.weightedLength_comp_reflect 0 1
  rw [h01]
  exact metricWeightedLength_le_lfppLen hγ xi φ

theorem s06_center_mem {d : ℕ} {m : ℕ} (hm6 : 6 ≤ m) {p c : Space d}
    (hp : p ∈ cbox (0 : Space d) 2) (hpc : dist p c ≤ rscale m / 4) :
    c ∈ cbox (0 : Space d) (5 / 2) ∧ ∀ k, |c k - p k| ≤ rscale m / 4 := by
  have hr := s06_rscale_le hm6
  have hk : ∀ k, |c k - p k| ≤ rscale m / 4 := fun k => by
    have := HigherDimLFPP.DGZ.abs_apply_le_norm (c - p) k
    rw [PiLp.sub_apply] at this
    rw [dist_comm, dist_eq_norm] at hpc
    linarith
  refine ⟨fun k => ?_, hk⟩
  have h1 := hp k
  have h2 := hk k
  simp only [PiLp.zero_apply, sub_zero] at h1 ⊢
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

set_option maxHeartbeats 1000000 in
/-- The arms of one crossing direction `(j, s)`: the (reversed, for `s = false`) path crosses the
two slabs of the direction; Lemma 5.4 gives one arm in each; they define a menu datum. -/
theorem s06_dir_arms {d : ℕ} (hd : 0 < d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → C(Space d, ℝ)} {xi Qa p₀ alpha eps : ℝ} {R : ℕ}
    {σ : Fin d × Bool × Bool → ℕ → ℝ} {N : Fin d × Bool × Bool → ℕ → ℕ}
    {zeta : Fin d × Bool × Bool → ℝ} {eta : ℝ} {m n : ℕ} {ω : Ω} (hm6 : 6 ≤ m)
    (j : Fin d) (s : Bool)
    (hgood : ∀ w : Bool, S05Lemma54Good P X (fun k x ω => X k ω x) xi Qa p₀ R 2 j
      (s06SlabLo s w) (s06SlabHi s w) alpha (3 / 2) eps (σ (j, s, w)) (N (j, s, w))
      (zeta (j, s, w)) eta m n ω)
    {γ : ℝ → Space d} {x y : Space d} (hγpc : HigherDimLQGMetric.IsPiecewiseC1Path γ x y)
    (hγmap : MapsTo γ (Icc 0 1) (cbox (0 : Space d) 2))
    (hcost : weightedLength xi (X n ω) γ ≤
      ENNReal.ofReal (3 / 2 * crossingEnvelope (lowCrossingQuantile P X xi p₀ R)
        (1 - xi * Qa - eta) n))
    (hs0 : γ (if s then 0 else 0 + 1 - 0) j ≤ s06SlabLo s false)
    (hs1 : s06SlabHi s true ≤ γ (if s then 1 else 0 + 1 - 1) j) :
    ∃ T ∈ s06Menu σ N m, ∀ i : Fin 2, ∃ u u' : ℝ, 0 ≤ u ∧ u < u' ∧ u' ≤ 1 ∧
      MapsTo γ (Icc u u') (T.target i) ∧
      Icc (T.left i) (T.right i) ⊆ T.coord i '' (γ '' Icc u u') ∧
      ∀ σ' : ℝ → Space d, Measurable σ' →
        (∀ t ∈ Icc (T.left i) (T.right i), σ' t ∈ γ '' Icc u u' ∧ T.coord i (σ' t) = t) →
        (T.right i - T.left i)⁻¹ * ∫ t in Icc (T.left i) (T.right i),
          s06_barrier (fun k => X k ω) m n (T.center i) alpha (σ' t) ≤ eps * m := by
  have hγc : ContinuousOn γ (Icc 0 1) := hγpc.continuousOn
  have hr64 := s06_rscale_le hm6
  set Pp : ℝ → Space d := fun τ => γ (if s then τ else 0 + 1 - τ) with hPp
  have hrefl : ∀ τ ∈ Icc (0 : ℝ) 1, (if s then τ else 0 + 1 - τ) ∈ Icc (0 : ℝ) 1 := by
    intro τ hτ
    cases s
    · simp only [Bool.false_eq_true, if_false]; constructor <;> linarith [hτ.1, hτ.2]
    · simpa using hτ
  have hPc : ContinuousOn Pp (Icc 0 1) := by
    cases s
    · simp only [hPp, Bool.false_eq_true, if_false]
      exact hγc.comp (by fun_prop) fun τ hτ => by simpa using hrefl τ hτ
    · simpa [hPp] using hγc
  have hPmap : MapsTo Pp (Icc 0 1) (cbox (0 : Space d) 2) := fun τ hτ => hγmap (hrefl τ hτ)
  have hPcost : ∀ s' t', 0 ≤ s' → s' ≤ t' → t' ≤ 1 →
      HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (X n ω) univ) Pp s' t' ≤
        ENNReal.ofReal (3 / 2 * crossingEnvelope (lowCrossingQuantile P X xi p₀ R)
          (1 - xi * Qa - eta) n) := by
    intro s' t' hs' hst' ht'
    have h := s06_curveLength_le_lfpp (xi := xi) (φ := X n ω) hγpc (!s) hs' hst' ht'
    have hP' : (fun τ => γ (if (!s) = true then 0 + 1 - τ else τ)) = Pp := by
      funext τ; cases s <;> simp [hPp]
    rw [hP'] at h
    exact h.trans hcost
  have hrel : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      ∃ u' v' : ℝ, 0 ≤ u' ∧ u' < v' ∧ v' ≤ 1 ∧ Pp '' Icc u v = γ '' Icc u' v' := by
    intro u v hu huv hv
    cases s
    · refine ⟨1 - v, 1 - u, by linarith, by linarith, by linarith, ?_⟩
      simp only [hPp, Bool.false_eq_true, if_false]
      rw [show (fun τ => γ (0 + 1 - τ)) = γ ∘ (fun τ => 0 + 1 - τ) from rfl, image_comp]
      congr 1
      ext τ
      simp only [mem_image, mem_Icc]
      constructor
      · rintro ⟨τ0, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
      · rintro ⟨h1, h2⟩; exact ⟨1 - τ, ⟨by linarith, by linarith⟩, by ring⟩
    · exact ⟨u, v, hu, huv, hv, by simp [hPp]⟩
  have h0' : Pp 0 j ≤ s06SlabLo s false := by simpa [hPp] using hs0
  have h1' : s06SlabHi s true ≤ Pp 1 j := by simpa [hPp] using hs1
  -- the two arms
  have harm : ∀ w : Bool, ∃ z ∈ boxF (0 : Zd d) (N (j, s, w) m), ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧
      dist (Pp u) (latPt (σ (j, s, w) m) z) ≤ rscale m / 4 ∧
      Pp u j ∈ Icc (s06SlabLo s w) (s06SlabHi s w) ∧
      ∃ u' v' : ℝ, ∃ (j' : Fin d) (g : ℤ),
        S06ArmData (fun k x ω => X k ω x) alpha eps m n ω γ (latPt (σ (j, s, w) m) z)
          u' v' j' g := by
    intro w
    have hlo : Pp 0 j ≤ s06SlabLo s w := by
      refine h0'.trans ?_
      cases s <;> cases w <;> simp [s06SlabLo] <;> norm_num
    have hhi : s06SlabHi s w ≤ Pp 1 j := by
      refine le_trans ?_ h1'
      cases s <;> cases w <;> simp [s06SlabHi, s06SlabLo] <;> norm_num
    obtain ⟨z, hz, u, v, hu0, huv, hv1, hball, hdist, hin, j', g, hw1, hw2, hcov, hbar⟩ :=
      s06_slab_arm (hgood w) (s06SlabLo_lt_hi s w) hPc hPmap hlo hhi hPcost
    obtain ⟨u', v', hdat⟩ := s06_armData_of_slabArm (H := fun k x ω => X k ω x) (ω := ω)
      (alpha := alpha) (eps := eps) (m := m) (n := n) hrel hu0 huv hv1 hball hw1 hw2 hcov hbar
    exact ⟨z, hz, u, hu0, (huv.trans_le hv1).le, hdist, hin, u', v', j', g, hdat⟩
  obtain ⟨z0, hz0, uA, hA0, hA1, hdA, hinA, u0, u0', j0, g0, hdat0⟩ := harm false
  obtain ⟨z1, hz1, uB, hB0, hB1, hdB, hinB, u1, u1', j1, g1, hdat1⟩ := harm true
  obtain ⟨hc0, hk0⟩ := s06_center_mem hm6 (hPmap ⟨hA0, hA1⟩) hdA
  obtain ⟨hc1, hk1⟩ := s06_center_mem hm6 (hPmap ⟨hB0, hB1⟩) hdB
  have hsepj : 1 / 10 ≤ latPt (σ (j, s, true) m) z1 j - latPt (σ (j, s, false) m) z0 j := by
    have hgap : s06SlabHi s false + 1 / 5 ≤ s06SlabLo s true := by
      cases s
      · exact (s06Slab_sep false).2 rfl
      · exact (s06Slab_sep true).1 rfl
    have e0 := hk0 j
    have e1 := hk1 j
    rw [abs_le] at e0 e1
    linarith [hinA.2, hinB.1]
  have hsep : 1 / 10 ≤ ‖s06Center σ m (j, s) true z1 - s06Center σ m (j, s) false z0‖ := by
    refine hsepj.trans ?_
    have := HigherDimLFPP.DGZ.abs_apply_le_norm
      (s06Center σ m (j, s) true z1 - s06Center σ m (j, s) false z0) j
    rw [PiLp.sub_apply] at this
    exact (le_abs_self _).trans this
  exact s06_build_T hd hm6 (j, s) hz0 hz1 hc0 hc1 hsep hdat0 hdat1

set_option maxHeartbeats 1000000 in
/-- **The cheap marked arms of SV-06.12 from Lemma 5.4.** From the source-form Lemma 5.4 for the
`4d` slabs, the menu `s06Menu σ N` satisfies `S05TargetMenuInput` and `S05MenuSeparationInput`,
and, for every small envelope slack `η`, `S05CheapArmsInput` holds for the crossings
`s06Crosses` and the envelope `Cₙ = crossingEnvelope c (1-ξQa-η)`. -/
theorem s06_cheapArms_of_source {d : ℕ} (hd : 0 < d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → C(Space d, ℝ))
    {xi Qa p₀ alpha eps : ℝ} {R : ℕ}
    (hsrc : ∀ l : Fin d × Bool × Bool, S05Lemma54SourceInput P X (fun k x ω => X k ω x) xi Qa
      p₀ R 2 l.1 (s06SlabLo l.2.1 l.2.2) (s06SlabHi l.2.1 l.2.2) alpha (3 / 2) eps) :
    ∃ (σ : Fin d × Bool × Bool → ℕ → ℝ) (N : Fin d × Bool × Bool → ℕ → ℕ) (A : ℝ) (eta0 : ℝ),
      0 < eta0 ∧
      S05TargetMenuInput (obox (0 : Space d) 3) (cbox (0 : Space d) (5 / 2)) (s06Menu σ N) A
        (12 * d) (1 / (100 * d)) ∧
      S05MenuSeparationInput (obox (0 : Space d) 3) (s06Menu σ N) ∧
      ∀ eta, 0 < eta → eta ≤ eta0 →
        S05CheapArmsInput P xi alpha eps (3 / 2) X X (obox (0 : Space d) 3) s06Crosses
          (fun n => crossingEnvelope (lowCrossingQuantile P X xi p₀ R) (1 - xi * Qa - eta) n)
          (s06Menu σ N) 0 := by
  classical
  haveI : Nonempty (Fin d × Bool × Bool) := ⟨(⟨0, hd⟩, true, true)⟩
  choose Cmesh hCmesh σ N hmesh delta hdelta zeta hzeta eta0 heta0 hprob using hsrc
  refine ⟨σ, N, _, Finset.univ.inf' Finset.univ_nonempty eta0,
    (Finset.lt_inf'_iff _).mpr fun l _ => heta0 l,
    s06Menu_targetMenuInput hd (fun l m => (hmesh l m).2) hCmesh,
    s06Menu_separationInput σ N, ?_⟩
  intro eta heta hetale a ha
  have hetal : ∀ l, eta ≤ eta0 l := fun l => hetale.trans (Finset.inf'_le _ (Finset.mem_univ l))
  set κ : ℝ := (Fintype.card (Fin d × Bool × Bool) : ℝ) with hκ
  have hκpos : 0 < κ := by rw [hκ]; exact_mod_cast Fintype.card_pos
  have hpe : 0 < a / κ := div_pos ha hκpos
  choose Mm hMm using fun l => hprob l eta heta (hetal l) (a / κ) hpe
  refine ⟨max (Finset.univ.sup Mm) 6, fun m n hm hmn => ?_⟩
  have hml : ∀ l, Mm l ≤ m := fun l =>
    ((Finset.le_sup (f := Mm) (Finset.mem_univ l)).trans (le_max_left _ _)).trans hm
  have hm6 : 6 ≤ m := (le_max_right _ _).trans hm
  choose E hEm hEp hgood using fun l => hMm l m (hml l) n (by omega)
  refine ⟨⋂ l, E l, MeasurableSet.iInter hEm, ?_, ?_⟩
  · -- probability of the intersection
    have hc : (⋂ l, E l)ᶜ = ⋃ l, (E l)ᶜ := compl_iInter _
    have hle : P.real (⋂ l, E l)ᶜ ≤ ∑ l, P.real (E l)ᶜ := by
      rw [hc]
      have := measureReal_biUnion_finset_le (μ := P) (Finset.univ : Finset _) (fun l => (E l)ᶜ)
      simpa using this
    have hsum : ∑ l, P.real (E l)ᶜ ≤ κ * (a / κ) := by
      calc ∑ l, P.real (E l)ᶜ ≤ ∑ _l : Fin d × Bool × Bool, a / κ :=
            Finset.sum_le_sum fun l _ => by
              rw [probReal_compl_eq_one_sub (hEm l)]; linarith [hEp l]
        _ = κ * (a / κ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hka : κ * (a / κ) = a := by field_simp
    rw [probReal_compl_eq_one_sub (MeasurableSet.iInter hEm)] at hle
    linarith
  -- the deterministic construction on the good event
  intro ω hω γ x y hCr hγpc _hγU hcost
  have hωl : ∀ l, ω ∈ E l := mem_iInter.mp hω
  obtain ⟨hγmap, hγ0, hγ1⟩ := hCr
  have hγc : ContinuousOn γ (Icc 0 1) := hγpc.continuousOn
  have hr64 := s06_rscale_le hm6
  -- the direction of the crossing
  obtain ⟨j, hj⟩ : ∃ j : Fin d, ¬ |γ 1 j - (0 : Space d) j| < 2 := by
    by_contra hno
    push_neg at hno
    exact hγ1 hno
  simp only [PiLp.zero_apply, sub_zero, not_lt] at hj
  have hγ0j := hγ0 j
  simp only [PiLp.zero_apply, sub_zero] at hγ0j
  rw [abs_le] at hγ0j
  -- the two directions
  have hdirl : ∀ (s : Bool) (w : Bool), S05Lemma54Good P X (fun k x ω => X k ω x) xi Qa p₀ R 2
      j (s06SlabLo s w) (s06SlabHi s w) alpha (3 / 2) eps (σ (j, s, w)) (N (j, s, w))
      (zeta (j, s, w)) eta m n ω := fun s w => hgood (j, s, w) ω (hωl _)
  rcases le_or_gt 2 (γ 1 j) with hpos | hneg
  · exact s06_dir_arms hd hm6 j true (hdirl true) hγpc hγmap hcost
      (by simp [s06SlabLo]; linarith) (by simp [s06SlabHi, s06SlabLo]; norm_num; linarith)
  · have hneg' : γ 1 j ≤ -2 := by
      by_contra hc
      push_neg at hc
      have : |γ 1 j| < 2 := abs_lt.mpr ⟨hc, hneg⟩
      linarith
    exact s06_dir_arms hd hm6 j false (hdirl false) hγpc hγmap hcost
      (by simp [s06SlabLo]; norm_num; linarith) (by simp [s06SlabHi, s06SlabLo]; norm_num; linarith)

end PositiveQMetric

#print axioms PositiveQMetric.s06_finiteCutoffDistanceInput
#print axioms PositiveQMetric.s06_lemma54Source_of_lemma54
#print axioms PositiveQMetric.s06Menu_targetMenuInput
#print axioms PositiveQMetric.s06Menu_separationInput
#print axioms PositiveQMetric.s06_cheapArms_of_source
