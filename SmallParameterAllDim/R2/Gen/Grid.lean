import HigherDimLQGContinuity.Grid.Limit
import SmallParameterAllDim.R2.Inputs.Strong

/-!
# Positive-parameter grids, every `d ≥ 2`: profiles, interpolation, bad events, the limit profile

Packet RB-P37V (route R2, `blueprint/RB.md` §6 row RB-VER). Verbatim copies of the declarations of HDLC's
`Grid/Profile.lean`, `Grid/Interp.lean`, `Grid/Bad.lean`, `Grid/Borel.lean`, `Grid/InterpBound.lean` and
`Grid/Limit.lean` that depend on the canonical choice `strongAt d ξ`, with two substitutions:
* `strongAt` → `SmallParameterAllDim.R2.Inputs.strongAtAll` and `strongAt_spec` → `strongAtAll_spec`
  (`R2/Inputs/Strong.lean`, packet RB-EX: a strong assignment at each subcritical parameter for every `d ≥ 2`; equal to
  HDLC's `strongAt` for `d ≥ 3` by `strongAtAll_of_three`);
* `(hd : 3 ≤ d)` → `(hd : 2 ≤ d)`.
HDLC's `strongAt d ξ` is junk at `d = 2` (its `dite` requires `3 ≤ d`), so every definition built on it
(`gridProfile`, `interpProfile`, `posLowerBad`, `posUpperBad`, `posBad`, `posGood`, `limitProfile`, `approxProfile`) is
re-made here, together with the lemmas about it. The purely arithmetic parts (`Grid/Arithmetic`, `Grid/Asymp`, the
`posHat`/`posClip`/`posNode` lemmas of `Grid/Interp`) are used from HDLC unchanged. Inside this namespace the short names
resolve to the fork first.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.R2.Gen

open HigherDimLQGContinuity
open SmallParameterAllDim.R2.Inputs (strongAtAll strongAtAll_spec)

/-! ### Fork of `HigherDimLQGContinuity/Grid/Profile.lean` -/

section

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- The canonical log-profile, defined at every parameter; outside the subcritical set it is junk. -/
def gridProfile (d : ℕ) (ξ : ℝ) (g : DistRd d) : C(Rd d × Rd d, ℝ) :=
  logProfile (rho (strongAtAll d ξ) g).1

theorem measurable_gridProfile {d : ℕ} (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ subcritSet d) :
    Measurable (gridProfile d ξ) := by
  exact continuous_logProfile.measurable.comp
    ((measurable_subtype_coe.comp
      (measurable_rho (strongAtAll_spec hd hξ).measurable)))

theorem gridProfile_nonneg (d : ℕ) (ξ : ℝ) (g : DistRd d) :
    0 ≤ gridProfile d ξ g := logProfile_nonneg _

end

/-! ### Fork of `HigherDimLQGContinuity/Grid/Interp.lean` -/

section

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric

/-- The finite piecewise linear interpolant in `C(ℝᵈ × ℝᵈ, ℝ)`. -/
def interpProfile (d : ℕ) (lo hi : ℝ) (j : ℕ) (ξ : ℝ) (g : DistRd d) :
    C(HigherDimLFPP.Rd d × HigherDimLFPP.Rd d, ℝ) :=
  ∑ m ∈ Finset.range (2 ^ posLevel j + 1),
    posHat lo hi j m ξ • gridProfile d (posNode lo hi j m) g

theorem continuous_interpProfile (d : ℕ) (lo hi : ℝ) (j : ℕ) (g : DistRd d) :
    Continuous (fun ξ => interpProfile d lo hi j ξ g) := by
  unfold interpProfile
  apply continuous_finsetSum
  intro m _
  exact (continuous_posHat lo hi j m).smul continuous_const

theorem measurable_interpProfile (d : ℕ) (hd : 2 ≤ d)
    {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo < hi)
    (hhi : 0 < hi ∧ Real.sqrt (2 * d) < distExp d hi) (j : ℕ) :
    Measurable (Function.uncurry (interpProfile d lo hi j)) := by
  have hsub : Ioc (0 : ℝ) hi ⊆ subcritSet d :=
    (gap24 (by omega : 2 ≤ d) ⟨hhi.1, hhi.2⟩).choose_spec.2.2.2.1
  have hnode (m : ℕ) (hm : m ∈ Finset.range (2 ^ posLevel j + 1)) :
      posNode lo hi j m ∈ subcritSet d := by
    have hm' : m ≤ 2 ^ posLevel j := by
      simp only [Finset.mem_range] at hm
      omega
    have hmem := posNode_mem hlohi (j := j) (m := m) hm'
    exact hsub ⟨hlo.trans_le hmem.1, hmem.2⟩
  apply measurable_uncurry_of_continuous_of_measurable
  · exact fun g => continuous_interpProfile d lo hi j g
  · intro ξ
    unfold interpProfile
    apply Finset.measurable_sum
    intro m hm
    simpa only [Pi.smul_def] using
      (measurable_gridProfile hd (hnode m hm)).const_smul (posHat lo hi j m ξ)

theorem interpProfile_nonneg (d : ℕ) (lo hi : ℝ) (j : ℕ) (ξ : ℝ) (g : DistRd d) :
    0 ≤ interpProfile d lo hi j ξ g := by
  intro p
  change (0 : C(HigherDimLFPP.Rd d × HigherDimLFPP.Rd d, ℝ)) p ≤
    (∑ m ∈ Finset.range (2 ^ posLevel j + 1),
      posHat lo hi j m ξ • gridProfile d (posNode lo hi j m) g) p
  simp only [ContinuousMap.zero_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  apply Finset.sum_nonneg
  intro m _
  exact mul_nonneg (posHat_nonneg _ _ _ _ _) (gridProfile_nonneg d _ g p)

theorem interpProfile_clip (d : ℕ) {lo hi : ℝ} (h : lo ≤ hi)
    (j : ℕ) (ξ : ℝ) (g : DistRd d) :
    interpProfile d lo hi j (posClip lo hi ξ) g = interpProfile d lo hi j ξ g := by
  unfold interpProfile posHat
  rw [posClip_eq_self (posClip_mem h)]

/-- The interpolant agrees exactly with the chosen profile at every node of its level. -/
theorem interpProfile_node (d : ℕ) {lo hi : ℝ} (h : lo < hi) (j : ℕ)
    {m : ℕ} (hm : m ≤ 2 ^ posLevel j) (g : DistRd d) :
    interpProfile d lo hi j (posNode lo hi j m) g = gridProfile d (posNode lo hi j m) g := by
  unfold interpProfile
  have hmem : m ∈ Finset.range (2 ^ posLevel j + 1) := by
    simp only [Finset.mem_range]
    omega
  rw [Finset.sum_eq_single m]
  · rw [posHat_at_node_same h j m hm, one_smul]
  · intro n _ hnm
    rw [posHat_at_node_other h j hm hnm, zero_smul]
  · exact fun hn => (hn hmem).elim

theorem interpProfile_node_refined (d : ℕ) {lo hi : ℝ} (h : lo < hi)
    {j i m : ℕ} (hji : j ≤ i) (hm : m ≤ 2 ^ posLevel j) (g : DistRd d) :
    interpProfile d lo hi i (posNode lo hi j m) g = gridProfile d (posNode lo hi j m) g := by
  obtain ⟨n, hn, heq⟩ := exists_posNode_refine (lo := lo) (hi := hi) hji hm
  rw [← heq]
  exact interpProfile_node d h i hn g

theorem interpProfile_cell (d : ℕ) {lo hi ξ : ℝ} (h : lo < hi) (j m : ℕ)
    (hξ : ξ ∈ Icc lo hi) (hm : m < 2 ^ posLevel j)
    (hcell : ξ ∈ Icc (posNode lo hi j m) (posNode lo hi j (m + 1)))
    (g : DistRd d) :
    interpProfile d lo hi j ξ g =
      (1 - (ξ - posNode lo hi j m) / posWidth lo hi j) •
        gridProfile d (posNode lo hi j m) g +
      ((ξ - posNode lo hi j m) / posWidth lo hi j) •
        gridProfile d (posNode lo hi j (m + 1)) g := by
  let S := Finset.range (2 ^ posLevel j + 1)
  have hmS : m ∈ S := by simp only [S, Finset.mem_range]; omega
  have hm1S : m + 1 ∈ S := by simp only [S, Finset.mem_range]; omega
  have hpair : ({m, m + 1} : Finset ℕ) ⊆ S := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact hmS
    · exact hm1S
  have hzero (n : ℕ) (hn : n ∈ S) (hnot : n ∉ ({m, m + 1} : Finset ℕ)) :
      posHat lo hi j n ξ • gridProfile d (posNode lo hi j n) g = 0 := by
    have hne : n ≠ m ∧ n ≠ m + 1 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hnot
    rw [posHat_zero_outside_cell h j m n hξ hcell hne.1 hne.2, zero_smul]
  unfold interpProfile
  change (∑ n ∈ S, posHat lo hi j n ξ • gridProfile d (posNode lo hi j n) g) = _
  rw [← Finset.sum_subset hpair hzero]
  simp [Finset.sum_insert, Finset.sum_singleton]
  rw [posHat_lower_cell h j m hξ hcell, posHat_upper_cell h j m hξ hcell]

/-- Restricting an interpolant to a subinterval of one grid cell is affine. -/
theorem interpProfile_affine_on_cell (d : ℕ) {lo hi x y z a : ℝ}
    (h : lo < hi) (j m : ℕ) (hm : m < 2 ^ posLevel j)
    (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) (hz : z ∈ Icc lo hi)
    (hxc : x ∈ Icc (posNode lo hi j m) (posNode lo hi j (m + 1)))
    (hyc : y ∈ Icc (posNode lo hi j m) (posNode lo hi j (m + 1)))
    (hzc : z ∈ Icc (posNode lo hi j m) (posNode lo hi j (m + 1)))
    (hza : z = (1 - a) * x + a * y) (g : DistRd d) :
    interpProfile d lo hi j z g =
      (1 - a) • interpProfile d lo hi j x g + a • interpProfile d lo hi j y g := by
  rw [interpProfile_cell d h j m hz hm hzc g,
    interpProfile_cell d h j m hx hm hxc g,
    interpProfile_cell d h j m hy hm hyc g]
  ext p
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  have hw : posWidth lo hi j ≠ 0 := (posWidth_pos h j).ne'
  rw [hza]
  field_simp
  ring

end

/-! ### Fork of `HigherDimLQGContinuity/Grid/Bad.lean` -/

section

open MeasureTheory Filter Topology Set
open scoped ENNReal
open HigherDimLQGMetric

def posLowerBad (d : ℕ) (lo hi R : ℝ) (j : ℕ) : Set (DistRd d) :=
  ⋃ m ∈ Finset.range (2 ^ posLevel (j + 1) + 1),
    {g | ENNReal.ofReal (posDelta j) <
      supDistLU d R (gridProfile d (posNode lo hi (j + 1) m) g)
        (gridProfile d (posNode lo hi j (posBracket j m)) g)}

def posUpperBad (d : ℕ) (lo hi R : ℝ) (j : ℕ) : Set (DistRd d) :=
  ⋃ m ∈ Finset.range (2 ^ posLevel (j + 1) + 1),
    if posBracket j m < 2 ^ posLevel j then
      {g | ENNReal.ofReal (posDelta j) <
        supDistLU d R (gridProfile d (posNode lo hi (j + 1) m) g)
          (gridProfile d (posNode lo hi j (posBracket j m + 1)) g)}
    else ∅

def posBad (d : ℕ) (lo hi R : ℝ) (j : ℕ) : Set (DistRd d) :=
  posLowerBad d lo hi R j ∪ posUpperBad d lo hi R j

private theorem posNode_subcrit {d : ℕ} (hd : 2 ≤ d)
    {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo < hi)
    (hhi : 0 < hi ∧ Real.sqrt (2 * d) < distExp d hi)
    {j m : ℕ} (hm : m ≤ 2 ^ posLevel j) :
    posNode lo hi j m ∈ subcritSet d := by
  have hmem := posNode_mem hlohi hm
  exact (gap24 (by omega : 2 ≤ d) ⟨hhi.1, hhi.2⟩).choose_spec.2.2.2.1
    ⟨hlo.trans_le hmem.1, hmem.2⟩

private theorem posPair_measurable {d : ℕ} (hd : 2 ≤ d)
    {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo < hi)
    (hhi : 0 < hi ∧ Real.sqrt (2 * d) < distExp d hi)
    {i j m n : ℕ} (hm : m ≤ 2 ^ posLevel i) (hn : n ≤ 2 ^ posLevel j) (R δ : ℝ) :
    MeasurableSet {g | ENNReal.ofReal δ <
      supDistLU d R (gridProfile d (posNode lo hi i m) g)
        (gridProfile d (posNode lo hi j n) g)} := by
  have hmeas1 := measurable_gridProfile hd (posNode_subcrit hd hlo hlohi hhi hm)
  have hmeas2 := measurable_gridProfile hd (posNode_subcrit hd hlo hlohi hhi hn)
  exact measurableSet_lt measurable_const
    (endpt_measurable_supDistLU
      (fun p => (continuous_eval_const p).measurable.comp hmeas1)
      (fun p => (continuous_eval_const p).measurable.comp hmeas2) R)

theorem measurable_posBad {d : ℕ} (hd : 2 ≤ d)
    {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo < hi)
    (hhi : 0 < hi ∧ Real.sqrt (2 * d) < distExp d hi) (R : ℝ) (j : ℕ) :
    MeasurableSet (posBad d lo hi R j) := by
  have hfin (m : ℕ) (hm : m ∈ Finset.range (2 ^ posLevel (j + 1) + 1)) :
      m ≤ 2 ^ posLevel (j + 1) := by
    simp only [Finset.mem_range] at hm
    omega
  have hlow : MeasurableSet (posLowerBad d lo hi R j) := by
    unfold posLowerBad
    exact Finset.measurableSet_biUnion _ fun m hm =>
      posPair_measurable hd hlo hlohi hhi (hfin m hm) (posBracket_le (hfin m hm)) R (posDelta j)
  have hup : MeasurableSet (posUpperBad d lo hi R j) := by
    unfold posUpperBad
    apply Finset.measurableSet_biUnion
    intro m hm
    split_ifs with hb
    · exact posPair_measurable hd hlo hlohi hhi (hfin m hm) (Nat.succ_le_iff.2 hb) R (posDelta j)
    · exact MeasurableSet.empty
  exact hlow.union hup

/-- `Prop37Shape` gives the finite union bound whenever the mesh and depth satisfy
its two comparison inequalities.  The witnesses depend on the window and `R`, as they must. -/
theorem exists_posBad_bound_constants {d : ℕ} (hd : 2 ≤ d) (hP : Prop37Shape d)
    {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo < hi)
    (hhi : 0 < hi ∧ Real.sqrt (2 * d) < distExp d hi)
    {R : ℝ} (hR : 1 ≤ R) :
    ∃ B M C c : ℝ, 0 < B ∧ 0 < M ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
      ∀ j : ℕ,
        posWidth lo hi j ≤ Real.exp (-(C * lo ^ (-B) * posDelta j ^ (-B))) →
        C * posDelta j ^ (-M) * Real.log (C / posDelta j) ≤
          c * posDelta j / posWidth lo hi j →
        normLGFLaw d (posBad d lo hi R j) ≤
          ENNReal.ofReal ((2 ^ posLevel (j + 1) + 1) *
            (C * posDelta j ^ (-M) * Real.exp (-(c * posDelta j ^ M *
              (c * posDelta j / posWidth lo hi j))))) +
          ENNReal.ofReal ((2 ^ posLevel (j + 1) + 1) *
            (C * posDelta j ^ (-M) * Real.exp (-(c * posDelta j ^ M *
              (c * posDelta j / posWidth lo hi j))))) := by
  obtain ⟨ps, cseed, _hps, _hps1, _hcseed, hshape⟩ := hP hi hhi.1 hhi.2
  obtain ⟨B, M, C, c, hB, hM, hc, hc1, hC, hcmp⟩ := hshape R hR
  refine ⟨B, M, C, c, hB, hM, hc, hc1, hC, ?_⟩
  intro j hG hdepth
  let δ := posDelta j
  let n : ℝ := c * δ / posWidth lo hi j
  let b : ℝ := C * δ ^ (-M) * Real.exp (-(c * δ ^ M * n))
  have hδ : 0 < δ := posDelta_pos j
  have hδ8 : δ < 1 / 8 := posDelta_lt_eighth j
  have hw : 0 < posWidth lo hi j := posWidth_pos hlohi j
  have hn : 0 ≤ n := div_nonneg (mul_nonneg hc.le hδ.le) hw.le
  have hdrift : posWidth lo hi j * n = c * δ := by
    dsimp [n]
    field_simp
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hlow (m : ℕ) (hm : m ≤ 2 ^ posLevel (j + 1)) :
      normLGFLaw d {g | ENNReal.ofReal δ <
        supDistLU d R (gridProfile d (posNode lo hi (j + 1) m) g)
          (gridProfile d (posNode lo hi j (posBracket j m)) g)} ≤ ENNReal.ofReal b := by
    have hfine := posNode_mem hlohi hm
    have hcoarse := posNode_mem hlohi (posBracket_le hm)
    have hsf := strongAtAll_spec hd (posNode_subcrit hd hlo hlohi hhi hm)
    have hsc := strongAtAll_spec hd (posNode_subcrit hd hlo hlohi hhi (posBracket_le hm))
    have hclose : |posNode lo hi (j + 1) m - posNode lo hi j (posBracket j m)| ≤
        posWidth lo hi j := by
      rw [abs_of_nonneg (by linarith [posNode_bracket_le hlohi j m])]
      exact posNode_sub_bracket_le hlohi j m
    have hdrift' : |posNode lo hi (j + 1) m - posNode lo hi j (posBracket j m)| * n ≤ c * δ :=
      (mul_le_mul_of_nonneg_right hclose hn).trans_eq hdrift
    have hG' : |posNode lo hi (j + 1) m - posNode lo hi j (posBracket j m)| ≤
        Real.exp (-(C * lo ^ (-B) * δ ^ (-B))) := hclose.trans hG
    have h := hcmp lo ⟨hlo, hlohi.le⟩ _ hfine _ hcoarse _ _ hsf hsc δ hδ hδ8 n hdepth
      hdrift' (Or.inl hG')
    change normLGFLaw d {g | ENNReal.ofReal δ <
      supDistLU d R (gridProfile d (posNode lo hi (j + 1) m) g)
        (gridProfile d (posNode lo hi j (posBracket j m)) g)} ≤ ENNReal.ofReal b at h
    exact h
  have hupp (m : ℕ) (hm : m ≤ 2 ^ posLevel (j + 1))
      (hbr : posBracket j m < 2 ^ posLevel j) :
      normLGFLaw d {g | ENNReal.ofReal δ <
        supDistLU d R (gridProfile d (posNode lo hi (j + 1) m) g)
          (gridProfile d (posNode lo hi j (posBracket j m + 1)) g)} ≤ ENNReal.ofReal b := by
    have hfine := posNode_mem hlohi hm
    have hcoarse := posNode_upper_mem hlohi hbr
    have hsf := strongAtAll_spec hd (posNode_subcrit hd hlo hlohi hhi hm)
    have hsc := strongAtAll_spec hd
      (posNode_subcrit hd hlo hlohi hhi (Nat.succ_le_iff.2 hbr))
    have hclose := abs_posNode_sub_upper_le hlohi j m
    have hdrift' : |posNode lo hi (j + 1) m - posNode lo hi j (posBracket j m + 1)| * n ≤ c * δ :=
      (mul_le_mul_of_nonneg_right hclose hn).trans_eq hdrift
    have hG' : |posNode lo hi (j + 1) m - posNode lo hi j (posBracket j m + 1)| ≤
        Real.exp (-(C * lo ^ (-B) * δ ^ (-B))) := hclose.trans hG
    have h := hcmp lo ⟨hlo, hlohi.le⟩ _ hfine _ hcoarse _ _ hsf hsc δ hδ hδ8 n hdepth
      hdrift' (Or.inl hG')
    change normLGFLaw d {g | ENNReal.ofReal δ <
      supDistLU d R (gridProfile d (posNode lo hi (j + 1) m) g)
        (gridProfile d (posNode lo hi j (posBracket j m + 1)) g)} ≤ ENNReal.ofReal b at h
    exact h
  have hupper_event (m : ℕ) (hm : m ≤ 2 ^ posLevel (j + 1)) :
      normLGFLaw d (if posBracket j m < 2 ^ posLevel j then
        {g | ENNReal.ofReal δ <
          supDistLU d R (gridProfile d (posNode lo hi (j + 1) m) g)
            (gridProfile d (posNode lo hi j (posBracket j m + 1)) g)} else ∅) ≤ ENNReal.ofReal b := by
    split_ifs with hbr
    · exact hupp m hm hbr
    · simp only [measure_empty, zero_le]
  have hL := endpt_measure_biUnion_range_le (normLGFLaw d) (2 ^ posLevel (j + 1))
    (fun m => {g | ENNReal.ofReal δ <
      supDistLU d R (gridProfile d (posNode lo hi (j + 1) m) g)
        (gridProfile d (posNode lo hi j (posBracket j m)) g)}) hlow
  have hU := endpt_measure_biUnion_range_le (normLGFLaw d) (2 ^ posLevel (j + 1))
    (fun m => if posBracket j m < 2 ^ posLevel j then
      {g | ENNReal.ofReal δ <
        supDistLU d R (gridProfile d (posNode lo hi (j + 1) m) g)
          (gridProfile d (posNode lo hi j (posBracket j m + 1)) g)} else ∅) hupper_event
  calc
    normLGFLaw d (posBad d lo hi R j) ≤
        normLGFLaw d (posLowerBad d lo hi R j) + normLGFLaw d (posUpperBad d lo hi R j) :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal ((2 ^ posLevel (j + 1) + 1) * b) +
        ENNReal.ofReal ((2 ^ posLevel (j + 1) + 1) * b) := by
      apply add_le_add
      · simpa only [posLowerBad, δ, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hL
      · simpa only [posUpperBad, δ, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hU
    _ = _ := rfl

end

/-! ### Fork of `HigherDimLQGContinuity/Grid/Borel.lean` -/

section

open MeasureTheory Filter Topology Set
open scoped ENNReal
open HigherDimLQGMetric

theorem eventually_posBad_le {d : ℕ} (hd : 2 ≤ d) (hP : Prop37Shape d)
    {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo < hi)
    (hhi : 0 < hi ∧ Real.sqrt (2 * d) < distExp d hi)
    {R : ℝ} (hR : 1 ≤ R) :
    ∀ᶠ j : ℕ in atTop,
      normLGFLaw d (posBad d lo hi R j) ≤ ENNReal.ofReal (endA j) := by
  obtain ⟨B, M, C, c, _hB, _hM, hc, _hc1, hC, hbound⟩ :=
    exists_posBad_bound_constants hd hP hlo hlohi hhi hR
  filter_upwards [eventually_posGrid_G (B := B) (M := M) hlo hlohi (by linarith : 0 < C),
    eventually_posGrid_depth (B := B) hlohi hC hc, eventually_posGrid_fail hlohi hC hc]
      with j hG hdepth hfail
  have hb := hbound j hG hdepth
  have hA : 0 ≤ endA (j + 1) := (endA_pos _).le
  have htwo : endA (j + 1) + endA (j + 1) = endA j := by
    rw [endA_succ]
    ring
  calc
    normLGFLaw d (posBad d lo hi R j) ≤
        ENNReal.ofReal (((2 : ℝ) ^ posLevel (j + 1) + 1) *
          (C * posDelta j ^ (-M) * Real.exp (-(c * posDelta j ^ M *
            (c * posDelta j / posWidth lo hi j))))) +
        ENNReal.ofReal (((2 : ℝ) ^ posLevel (j + 1) + 1) *
          (C * posDelta j ^ (-M) * Real.exp (-(c * posDelta j ^ M *
            (c * posDelta j / posWidth lo hi j))))) := by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hb
    _ ≤ ENNReal.ofReal (endA (j + 1)) + ENNReal.ofReal (endA (j + 1)) :=
      add_le_add (ENNReal.ofReal_le_ofReal hfail) (ENNReal.ofReal_le_ofReal hfail)
    _ = ENNReal.ofReal (endA j) := by
      rw [← ENNReal.ofReal_add hA hA, htwo]

/-- The countable good event: at every integral spatial radius all sufficiently fine
comparison events are absent. -/
def posGood (d : ℕ) (lo hi : ℝ) : Set (DistRd d) :=
  ⋂ R : ℕ, ⋃ J : ℕ, ⋂ j ∈ Set.Ici J, (posBad d lo hi (R + 1) j)ᶜ

theorem measurable_posGood {d : ℕ} (hd : 2 ≤ d)
    {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo < hi)
    (hhi : 0 < hi ∧ Real.sqrt (2 * d) < distExp d hi) :
    MeasurableSet (posGood d lo hi) := by
  unfold posGood
  exact MeasurableSet.iInter fun R => MeasurableSet.iUnion fun J =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurable_posBad hd hlo hlohi hhi (R + 1) j).compl

theorem ae_posGood {d : ℕ} (hd : 2 ≤ d) (hP : Prop37Shape d)
    {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo < hi)
    (hhi : 0 < hi ∧ Real.sqrt (2 * d) < distExp d hi) :
    ∀ᵐ g ∂(normLGFLaw d), g ∈ posGood d lo hi := by
  change ∀ᵐ g ∂(normLGFLaw d), g ∈ ⋂ R : ℕ, ⋃ J : ℕ,
    ⋂ j ∈ Set.Ici J, (posBad d lo hi (R + 1) j)ᶜ
  simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_Ici]
  rw [ae_all_iff]
  intro R
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    (eventually_posBad_le hd hP hlo hlohi hhi
      (R := R + 1) (by exact_mod_cast (show 1 ≤ R + 1 by omega : 1 ≤ R + 1)))
  have hsummable : Summable fun j : ℕ => endA (j + J) := by
    unfold endA
    simp_rw [pow_add]
    exact (summable_geometric_two.mul_right _)
  have hsum : ∑' j : ℕ, normLGFLaw d (posBad d lo hi (R + 1) (j + J)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => hJ (j + J) (by omega))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (endA_pos _).le) hsummable]
    exact ENNReal.ofReal_ne_top
  have hBC := ae_eventually_notMem hsum
  filter_upwards [hBC] with g hg
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hg
  refine ⟨J + j₀, fun j hj => ?_⟩
  have h := hj₀ (j - J) (by omega : j₀ ≤ j - J)
  rwa [Nat.sub_add_cancel (by omega : J ≤ j)] at h

theorem null_posGood_compl {d : ℕ} (hd : 2 ≤ d) (hP : Prop37Shape d)
    {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo < hi)
    (hhi : 0 < hi ∧ Real.sqrt (2 * d) < distExp d hi) :
    normLGFLaw d (posGood d lo hi)ᶜ = 0 :=
  (ae_iff.1 (ae_posGood hd hP hlo hlohi hhi))

end

/-! ### Fork of `HigherDimLQGContinuity/Grid/InterpBound.lean` -/

section

open MeasureTheory Filter Topology Set
open scoped ENNReal
open HigherDimLQGMetric

theorem posBad_lower_bound {d : ℕ} {lo hi R : ℝ} {j m : ℕ}
    (hm : m ≤ 2 ^ posLevel (j + 1)) {g : DistRd d}
    (hg : g ∉ posBad d lo hi R j) :
    supDistLU d R (gridProfile d (posNode lo hi (j + 1) m) g)
      (gridProfile d (posNode lo hi j (posBracket j m)) g) ≤
        ENNReal.ofReal (posDelta j) := by
  have hnot : g ∉ posLowerBad d lo hi R j := (not_or.mp hg).1
  have hmS : m ∈ Finset.range (2 ^ posLevel (j + 1) + 1) := by
    simp only [Finset.mem_range]
    omega
  have hlocal : g ∉ {g | ENNReal.ofReal (posDelta j) <
      supDistLU d R (gridProfile d (posNode lo hi (j + 1) m) g)
        (gridProfile d (posNode lo hi j (posBracket j m)) g)} := by
    intro hmem
    apply hnot
    exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hmS, hmem⟩⟩
  exact le_of_not_gt hlocal

theorem posBad_upper_bound {d : ℕ} {lo hi R : ℝ} {j m : ℕ}
    (hm : m ≤ 2 ^ posLevel (j + 1))
    (hbr : posBracket j m < 2 ^ posLevel j) {g : DistRd d}
    (hg : g ∉ posBad d lo hi R j) :
    supDistLU d R (gridProfile d (posNode lo hi (j + 1) m) g)
      (gridProfile d (posNode lo hi j (posBracket j m + 1)) g) ≤
        ENNReal.ofReal (posDelta j) := by
  have hnot : g ∉ posUpperBad d lo hi R j := (not_or.mp hg).2
  have hmS : m ∈ Finset.range (2 ^ posLevel (j + 1) + 1) := by
    simp only [Finset.mem_range]
    omega
  have hlocal : g ∉ {g | ENNReal.ofReal (posDelta j) <
      supDistLU d R (gridProfile d (posNode lo hi (j + 1) m) g)
        (gridProfile d (posNode lo hi j (posBracket j m + 1)) g)} := by
    intro hmem
    apply hnot
    unfold posUpperBad
    refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hmS, ?_⟩⟩
    simpa [hbr] using hmem
  exact le_of_not_gt hlocal

/-- A fine grid node differs by at most `δ_j` from the previous interpolant. -/
theorem supd_interpProfile_fine_node_le (d : ℕ) {lo hi R : ℝ}
    (h : lo < hi) (j m : ℕ) (hm : m ≤ 2 ^ posLevel (j + 1))
    {g : DistRd d} (hg : g ∉ posBad d lo hi R j) :
    supDistLU d R (interpProfile d lo hi (j + 1) (posNode lo hi (j + 1) m) g)
      (interpProfile d lo hi j (posNode lo hi (j + 1) m) g) ≤
        ENNReal.ofReal (posDelta j) := by
  let n := posBracket j m
  have hn : n ≤ 2 ^ posLevel j := posBracket_le hm
  have hξ := posNode_mem h hm
  by_cases hlast : n = 2 ^ posLevel j
  · have hnode : posNode lo hi (j + 1) m = posNode lo hi j n := by
      have hlow := posNode_bracket_le h j m
      have hhi := (posNode_mem h hm).2
      change posNode lo hi j n ≤ posNode lo hi (j + 1) m at hlow
      rw [hlast, posNode_last] at hlow
      have hcoarse := posNode_last lo hi j
      rw [hlast, hcoarse]
      linarith
    rw [interpProfile_node d h (j + 1) hm g, hnode,
      interpProfile_node d h j hn g]
    simp [supDistLU]
  · have hnlt : n < 2 ^ posLevel j := Nat.lt_of_le_of_ne hn hlast
    have hcell : posNode lo hi (j + 1) m ∈
        Icc (posNode lo hi j n) (posNode lo hi j (n + 1)) := by
      constructor
      · exact posNode_bracket_le h j m
      · have hbound := posNode_sub_bracket_le h j m
        rw [posNode_step]
        linarith
    let a := (posNode lo hi (j + 1) m - posNode lo hi j n) / posWidth lo hi j
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.2 hcell.1) (posWidth_pos h j).le
    have ha1 : a ≤ 1 := by
      apply (div_le_iff₀ (posWidth_pos h j)).2
      rw [posNode_step] at hcell
      linarith [hcell.2]
    rw [interpProfile_node d h (j + 1) hm g,
      interpProfile_cell d h j n hξ hnlt hcell g]
    exact supDistLU_convex_le d (posDelta_pos j).le ha ha1
      (posBad_lower_bound hm hg) (posBad_upper_bound hm hnlt hg)

theorem supd_interpProfile_succ_le_on (d : ℕ) {lo hi R ξ : ℝ}
    (h : lo < hi) (j : ℕ) (hξ : ξ ∈ Icc lo hi)
    {g : DistRd d} (hg : g ∉ posBad d lo hi R j) :
    supDistLU d R (interpProfile d lo hi (j + 1) ξ g)
      (interpProfile d lo hi j ξ g) ≤ ENNReal.ofReal (posDelta j) := by
  obtain ⟨m, hm, hcell⟩ := exists_posNode_cell h hξ (j + 1)
  let x := posNode lo hi (j + 1) m
  let y := posNode lo hi (j + 1) (m + 1)
  let a := (ξ - x) / posWidth lo hi (j + 1)
  let n := posBracket j m
  have hm1 : m + 1 ≤ 2 ^ posLevel (j + 1) := by omega
  have hn : n < 2 ^ posLevel j := posBracket_lt_of_lt hm
  have hx : x ∈ Icc lo hi := posNode_mem h hm.le
  have hy : y ∈ Icc lo hi := posNode_mem h hm1
  have hcoarse := posFineCell_mem_coarse h j m
  have hxc : x ∈ Icc (posNode lo hi j n) (posNode lo hi j (n + 1)) := hcoarse.1
  have hyc : y ∈ Icc (posNode lo hi j n) (posNode lo hi j (n + 1)) := hcoarse.2
  have hξc : ξ ∈ Icc (posNode lo hi j n) (posNode lo hi j (n + 1)) :=
    ⟨hxc.1.trans hcell.1, hcell.2.trans hyc.2⟩
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.2 hcell.1) (posWidth_pos h (j + 1)).le
  have ha1 : a ≤ 1 := by
    apply (div_le_iff₀ (posWidth_pos h (j + 1))).2
    have hstep := posNode_step lo hi (j + 1) m
    linarith [hcell.2]
  have hza : ξ = (1 - a) * x + a * y := by
    have hstep := posNode_step lo hi (j + 1) m
    change y = x + posWidth lo hi (j + 1) at hstep
    dsimp [a]
    have hw : posWidth lo hi (j + 1) ≠ 0 := (posWidth_pos h (j + 1)).ne'
    rw [hstep]
    field_simp
    ring
  have hfine : interpProfile d lo hi (j + 1) ξ g =
      (1 - a) • interpProfile d lo hi (j + 1) x g +
        a • interpProfile d lo hi (j + 1) y g := by
    rw [interpProfile_cell d h (j + 1) m hξ hm hcell g,
      interpProfile_node d h (j + 1) hm.le g,
      interpProfile_node d h (j + 1) hm1 g]
  have hcoarseEq : interpProfile d lo hi j ξ g =
      (1 - a) • interpProfile d lo hi j x g +
        a • interpProfile d lo hi j y g :=
    interpProfile_affine_on_cell d h j n hn hx hy hξ hxc hyc hξc hza g
  rw [hfine, hcoarseEq]
  exact supDistLU_convex_pair_le d (posDelta_pos j).le ha ha1
    (supd_interpProfile_fine_node_le d h j m hm.le hg)
    (supd_interpProfile_fine_node_le d h j (m + 1) hm1 hg)

/-- On a good comparison event, the consecutive interpolants are uniformly close
over the whole parameter line and the given spatial ball. -/
theorem supd_interpProfile_succ_le (d : ℕ) {lo hi R : ℝ}
    (h : lo < hi) (j : ℕ) (ξ : ℝ)
    {g : DistRd d} (hg : g ∉ posBad d lo hi R j) :
    supDistLU d R (interpProfile d lo hi (j + 1) ξ g)
      (interpProfile d lo hi j ξ g) ≤ ENNReal.ofReal (posDelta j) := by
  let η := posClip lo hi ξ
  have hη : η ∈ Icc lo hi := posClip_mem h.le
  have h1 := interpProfile_clip d h.le (j + 1) ξ g
  have h0 := interpProfile_clip d h.le j ξ g
  change interpProfile d lo hi (j + 1) η g = _ at h1
  change interpProfile d lo hi j η g = _ at h0
  rw [← h1, ← h0]
  exact supd_interpProfile_succ_le_on d h j hη hg

end

/-! ### Fork of `HigherDimLQGContinuity/Grid/Limit.lean` -/

section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- The geometric tail estimate for the interpolants on one good spatial ball. -/
theorem supd_interpProfile_tail_le (d : ℕ) {lo hi R : ℝ} (h : lo < hi)
    {g : DistRd d} {J : ℕ}
    (hg : ∀ j ≥ J, g ∉ posBad d lo hi R j) :
    ∀ j ≥ J, ∀ i ≥ j, ∀ ξ : ℝ,
      supDistLU d R (interpProfile d lo hi i ξ g) (interpProfile d lo hi j ξ g) ≤
        ENNReal.ofReal (endA (j + 5) - endA (i + 5)) := by
  intro j hj i hij
  induction i, hij using Nat.le_induction with
  | base =>
    intro ξ
    simp [supDistLU]
  | succ i hij ih =>
    intro ξ
    have hiJ : J ≤ i := hj.trans hij
    have hstep := supd_interpProfile_succ_le d h i ξ (hg i hiJ)
    have hprev := ih ξ
    have htail : 0 ≤ endA (j + 5) - endA (i + 5) :=
      sub_nonneg.2 (endA_anti (by omega))
    have hδ : 0 ≤ posDelta i := (posDelta_pos i).le
    calc
      supDistLU d R (interpProfile d lo hi (i + 1) ξ g)
          (interpProfile d lo hi j ξ g) ≤
          supDistLU d R (interpProfile d lo hi (i + 1) ξ g)
            (interpProfile d lo hi i ξ g) +
          supDistLU d R (interpProfile d lo hi i ξ g)
            (interpProfile d lo hi j ξ g) := endpt_supDistLU_triangle
      _ ≤ ENNReal.ofReal (posDelta i) +
          ENNReal.ofReal (endA (j + 5) - endA (i + 5)) := add_le_add hstep hprev
      _ = ENNReal.ofReal (endA (j + 5) - endA (i + 1 + 5)) := by
        rw [← ENNReal.ofReal_add hδ htail]
        congr 1
        change endA (i + 6) + (endA (j + 5) - endA (i + 5)) =
          endA (j + 5) - endA (i + 1 + 5)
        rw [show i + 6 = i + 5 + 1 by omega,
          show i + 1 + 5 = i + 5 + 1 by omega, endA_succ]
        ring

theorem supd_interpProfile_tail_bound (d : ℕ) {lo hi R : ℝ} (h : lo < hi)
    {g : DistRd d} {J : ℕ}
    (hg : ∀ j ≥ J, g ∉ posBad d lo hi R j)
    {j i : ℕ} (hj : J ≤ j) (hij : j ≤ i) (ξ : ℝ) :
    supDistLU d R (interpProfile d lo hi i ξ g) (interpProfile d lo hi j ξ g) ≤
      ENNReal.ofReal (endA (j + 5)) := by
  calc
    _ ≤ ENNReal.ofReal (endA (j + 5) - endA (i + 5)) :=
      supd_interpProfile_tail_le d h hg j hj i hij ξ
    _ ≤ ENNReal.ofReal (endA (j + 5)) :=
      ENNReal.ofReal_le_ofReal (by linarith [(endA_pos (i + 5)).le])

theorem cauchySeq_interpProfile (d : ℕ) {lo hi : ℝ} (h : lo < hi)
    {g : DistRd d} (hg : g ∈ posGood d lo hi) (ξ : ℝ) :
    CauchySeq (fun j : ℕ => interpProfile d lo hi j ξ g) := by
  rw [ContinuousMap.hasBasis_compactConvergenceUniformity.cauchySeq_iff]
  intro ⟨K, V⟩ ⟨hK, hV⟩
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.mp hV
  obtain ⟨r, hKr⟩ := hK.isBounded.subset_closedBall (0 : Rd d × Rd d)
  obtain ⟨R, hR⟩ := exists_nat_ge r
  have hgoodR : ∃ J : ℕ, ∀ j ≥ J, g ∉ posBad d lo hi (R + 1) j := by
    have h := (Set.mem_iInter.mp hg) R
    rcases Set.mem_iUnion.mp h with ⟨J, hJ⟩
    refine ⟨J, fun j hj => ?_⟩
    exact Set.mem_iInter.mp (Set.mem_iInter.mp hJ j) hj
  obtain ⟨J, hJ⟩ := hgoodR
  have htail0 : Tendsto (fun j : ℕ => endA (j + 5)) atTop (𝓝 0) :=
    tendsto_endA.comp (tendsto_add_atTop_nat 5)
  obtain ⟨N, hN, hNJ⟩ :=
    ((htail0.eventually (Iio_mem_nhds hε)).and (eventually_ge_atTop J)).exists
  refine ⟨N, fun m hm n hn p hp => ?_⟩
  have hRp : p ∈ closedBall (0 : Rd d) (R + 1) ×ˢ
      closedBall (0 : Rd d) (R + 1) := by
    have hp0 := hKr hp
    have hpnorm : ‖p‖ ≤ r := by
      rwa [mem_closedBall, dist_zero_right] at hp0
    constructor
    · rw [mem_closedBall, dist_zero_right]
      have hR' : r ≤ (R : ℝ) := hR
      linarith [norm_fst_le p]
    · rw [mem_closedBall, dist_zero_right]
      have hR' : r ≤ (R : ℝ) := hR
      linarith [norm_snd_le p]
  have hbound : supDistLU d (R + 1) (interpProfile d lo hi m ξ g)
      (interpProfile d lo hi n ξ g) ≤ ENNReal.ofReal (endA (N + 5)) := by
    rcases le_total m n with hmn | hnm
    · have h1 := supd_interpProfile_tail_bound d h hJ (hNJ.trans hm) hmn ξ
      rw [endpt_supDistLU_comm]
      exact h1.trans (ENNReal.ofReal_le_ofReal (endA_anti (by omega)))
    · have h1 := supd_interpProfile_tail_bound d h hJ (hNJ.trans hn) hnm ξ
      exact h1.trans (ENNReal.ofReal_le_ofReal (endA_anti (by omega)))
  have habs := endpt_abs_sub_le_of_supDistLU_le (endA_pos _).le hbound hRp
  apply hεV
  rw [Real.dist_eq]
  exact habs.trans_lt hN

/-- The compact-open limit of logarithmic profiles on the good event. -/
def limitProfile (d : ℕ) (lo hi : ℝ) (ξ : ℝ) (g : DistRd d) : C(Rd d × Rd d, ℝ) :=
  by
    classical
    exact if g ∈ posGood d lo hi then
      limUnder atTop (fun j : ℕ => interpProfile d lo hi j ξ g)
    else 0

theorem tendsto_interpProfile_limit (d : ℕ) {lo hi : ℝ} (h : lo < hi)
    {g : DistRd d} (hg : g ∈ posGood d lo hi) (ξ : ℝ) :
    Tendsto (fun j : ℕ => interpProfile d lo hi j ξ g) atTop
      (𝓝 (limitProfile d lo hi ξ g)) := by
  simpa [limitProfile, hg] using
    (cauchySeq_interpProfile d h hg ξ).tendsto_limUnder

theorem supd_limitProfile_interp_le (d : ℕ) {lo hi R : ℝ} (h : lo < hi)
    {g : DistRd d} (hg : g ∈ posGood d lo hi) {J : ℕ}
    (hJ : ∀ j ≥ J, g ∉ posBad d lo hi R j)
    {j : ℕ} (hj : J ≤ j) (ξ : ℝ) :
    supDistLU d R (limitProfile d lo hi ξ g) (interpProfile d lo hi j ξ g) ≤
      ENNReal.ofReal (endA (j + 5)) := by
  apply endpt_supDistLU_le_iff.2
  intro p hp
  have hlim : Tendsto (fun i : ℕ => interpProfile d lo hi i ξ g p) atTop
      (𝓝 (limitProfile d lo hi ξ g p)) :=
    (continuous_eval_const p).tendsto _ |>.comp
      (tendsto_interpProfile_limit d h hg ξ)
  have habs : |limitProfile d lo hi ξ g p - interpProfile d lo hi j ξ g p| ≤
      endA (j + 5) := by
    apply le_of_tendsto (hlim.sub_const _).abs
    filter_upwards [eventually_ge_atTop j] with i hi
    exact endpt_abs_sub_le_of_supDistLU_le (endA_pos _).le
      (supd_interpProfile_tail_bound d h hJ hj hi ξ) hp
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal habs

/-- On the good event the profile limit is continuous on the whole parameter line. -/
theorem continuous_limitProfile (d : ℕ) {lo hi : ℝ} (h : lo < hi)
    {g : DistRd d} (hg : g ∈ posGood d lo hi) :
    Continuous (fun ξ => limitProfile d lo hi ξ g) := by
  apply continuous_of_uniform_approx_of_continuous
  intro U hU
  obtain ⟨K, V, hK, hV, hKU⟩ :=
    ContinuousMap.mem_compactConvergence_entourage_iff U |>.mp hU
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.mp hV
  obtain ⟨r, hKr⟩ := hK.isBounded.subset_closedBall (0 : Rd d × Rd d)
  obtain ⟨R, hR⟩ := exists_nat_ge r
  have hgoodR : ∃ J : ℕ, ∀ j ≥ J, g ∉ posBad d lo hi (R + 1) j := by
    have h := (Set.mem_iInter.mp hg) R
    rcases Set.mem_iUnion.mp h with ⟨J, hJ⟩
    exact ⟨J, fun j hj => Set.mem_iInter.mp (Set.mem_iInter.mp hJ j) hj⟩
  obtain ⟨J, hJ⟩ := hgoodR
  have htail0 : Tendsto (fun j : ℕ => endA (j + 5)) atTop (𝓝 0) :=
    tendsto_endA.comp (tendsto_add_atTop_nat 5)
  obtain ⟨N, hN, hNJ⟩ :=
    ((htail0.eventually (Iio_mem_nhds hε)).and (eventually_ge_atTop J)).exists
  refine ⟨fun ξ => interpProfile d lo hi N ξ g,
    continuous_interpProfile d lo hi N g, fun ξ => hKU ?_⟩
  intro p hp
  have hRp : p ∈ closedBall (0 : Rd d) (R + 1) ×ˢ
      closedBall (0 : Rd d) (R + 1) := by
    have hp0 := hKr hp
    have hpnorm : ‖p‖ ≤ r := by
      rwa [mem_closedBall, dist_zero_right] at hp0
    constructor
    · rw [mem_closedBall, dist_zero_right]
      have hR' : r ≤ (R : ℝ) := hR
      linarith [norm_fst_le p]
    · rw [mem_closedBall, dist_zero_right]
      have hR' : r ≤ (R : ℝ) := hR
      linarith [norm_snd_le p]
  have hbound := supd_limitProfile_interp_le d h hg hJ hNJ ξ
  have habs := endpt_abs_sub_le_of_supDistLU_le (endA_pos _).le hbound hRp
  apply hεV
  rw [Real.dist_eq]
  exact habs.trans_lt hN

theorem limitProfile_nonneg (d : ℕ) {lo hi : ℝ} (h : lo < hi)
    (ξ : ℝ) (g : DistRd d) : 0 ≤ limitProfile d lo hi ξ g := by
  classical
  by_cases hg : g ∈ posGood d lo hi
  · intro p
    have hlim : Tendsto (fun j : ℕ => interpProfile d lo hi j ξ g p) atTop
        (𝓝 (limitProfile d lo hi ξ g p)) :=
      (continuous_eval_const p).tendsto _ |>.comp
        (tendsto_interpProfile_limit d h hg ξ)
    exact ge_of_tendsto hlim (Eventually.of_forall fun j =>
      interpProfile_nonneg d lo hi j ξ g p)
  · simp [limitProfile, hg]

/-- The good-event patched approximants converge pointwise in the continuous-map space
on the full parameter-field product. -/
def approxProfile (d : ℕ) (lo hi : ℝ) (j : ℕ)
    (z : ℝ × DistRd d) : C(Rd d × Rd d, ℝ) := by
  classical
  exact if z.2 ∈ posGood d lo hi then interpProfile d lo hi j z.1 z.2 else 0

theorem measurable_approxProfile (d : ℕ) (hd : 2 ≤ d)
    {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo < hi)
    (hhi : 0 < hi ∧ Real.sqrt (2 * d) < distExp d hi) (j : ℕ) :
    Measurable (approxProfile d lo hi j) := by
  have hset : MeasurableSet {z : ℝ × DistRd d | z.2 ∈ posGood d lo hi} :=
    (measurable_posGood hd hlo hlohi hhi).preimage measurable_snd
  exact Measurable.ite hset (measurable_interpProfile d hd hlo hlohi hhi j) measurable_const

theorem measurable_limitProfile (d : ℕ) (hd : 2 ≤ d)
    {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo < hi)
    (hhi : 0 < hi ∧ Real.sqrt (2 * d) < distExp d hi) :
    Measurable (Function.uncurry (limitProfile d lo hi)) := by
  apply measurable_of_tendsto_metrizable
    (fun j => measurable_approxProfile d hd hlo hlohi hhi j)
  rw [tendsto_pi_nhds]
  intro z
  change Tendsto (fun j : ℕ => approxProfile d lo hi j z) atTop
    (𝓝 (limitProfile d lo hi z.1 z.2))
  classical
  by_cases hg : z.2 ∈ posGood d lo hi
  · simpa [approxProfile, limitProfile, hg] using
      (tendsto_interpProfile_limit d hlohi hg z.1)
  · simp [approxProfile, limitProfile, hg]

theorem limitProfile_node (d : ℕ) {lo hi : ℝ} (h : lo < hi)
    {g : DistRd d} (hg : g ∈ posGood d lo hi)
    (j : ℕ) {m : ℕ} (hm : m ≤ 2 ^ posLevel j) :
    limitProfile d lo hi (posNode lo hi j m) g =
      gridProfile d (posNode lo hi j m) g := by
  have hlim := tendsto_interpProfile_limit d h hg (posNode lo hi j m)
  have hconst : Tendsto
      (fun i : ℕ => interpProfile d lo hi i (posNode lo hi j m) g) atTop
      (𝓝 (gridProfile d (posNode lo hi j m) g)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j] with i hi
    exact (interpProfile_node_refined d h hi hm g).symm
  exact tendsto_nhds_unique hlim hconst

end

end SmallParameterAllDim.R2.Gen
