import PositiveQMetric.S09.BridgedNetFubini

/-!
# The level and oscillation of a cell net are the block data `X S` and `G` (bridged)

`s08_cell_nets` asks for a level `c` and a bound `G` with `|H_K * ρ_{2^{-n}} − c| ≤ G` on the cell's
working box. With `c = H_K(z)` (the coarse field at the cell centre, `X S h` of the block data) and
`G = coarseBufferOsc H_K x₀ S_box R_osc K` (the `G h` of `network_bernstein_conv_cellActive`), this holds
as soon as the centre is in the working box and `R_osc ≥ r₁ + η + Rρ`:

* `abs_sub_le_coarseBufferOsc` (any continuous field; boundedness of the supremum from compactness);
* `cell_coarse_osc_le`.
-/

noncomputable section

open MeasureTheory Set
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP (Osc.box)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- **Pairs in the buffer are bounded by the buffer oscillation.** -/
theorem abs_sub_le_coarseBufferOsc {Ω : Type*} (H : Space d → Ω → ℝ)
    (hH : ∀ ω, Continuous fun x => H x ω) (x₀ : Space d) {S R : ℝ} (K : ℕ) (ω : Ω)
    {p y₁ y₂ : Space d} (hp : p ∈ Osc.box x₀ S) (h₁ : y₁ ∈ Osc.box p (R * (2 : ℝ) ^ (-(K : ℝ))))
    (h₂ : y₂ ∈ Osc.box p (R * (2 : ℝ) ^ (-(K : ℝ)))) :
    |H y₁ ω - H y₂ ω| ≤ coarseBufferOsc H x₀ S R K ω := by
  set a := R * (2 : ℝ) ^ (-(K : ℝ))
  set s : Set (Space d × Space d × Space d) :=
    {q | q.1 ∈ Osc.box x₀ S ∧ q.2.1 ∈ Osc.box q.1 a ∧ q.2.2 ∈ Osc.box q.1 a} with hs
  have hclosed : IsClosed s := by
    have hb : ∀ (f g : Space d × Space d × Space d → Space d), Continuous f → Continuous g →
        IsClosed {q | f q ∈ Osc.box (g q) a} := by
      intro f g hf hg
      have : {q | f q ∈ Osc.box (g q) a} = ⋂ i, {q | |f q i - g q i| ≤ a} := by
        ext q; simp [Osc.box]
      rw [this]
      exact isClosed_iInter fun i => isClosed_le
        ((((PiLp.continuous_apply 2 _ i).comp hf).sub ((PiLp.continuous_apply 2 _ i).comp hg)).abs)
        continuous_const
    have h0 : IsClosed {q : Space d × Space d × Space d | q.1 ∈ Osc.box x₀ S} := by
      have : {q : Space d × Space d × Space d | q.1 ∈ Osc.box x₀ S} =
          ⋂ i, {q | |q.1 i - x₀ i| ≤ S} := by
        ext q; simp [Osc.box]
      rw [this]
      exact isClosed_iInter fun i => isClosed_le
        ((((PiLp.continuous_apply 2 _ i).comp continuous_fst).sub continuous_const).abs)
        continuous_const
    exact h0.inter ((hb _ _ (continuous_snd.fst) continuous_fst).inter
      (hb _ _ (continuous_snd.snd) continuous_fst))
  have hsub : s ⊆ Osc.box x₀ S ×ˢ Osc.box x₀ (S + a) ×ˢ Osc.box x₀ (S + a) := by
    rintro ⟨q0, q1, q2⟩ ⟨hq0, hq1, hq2⟩
    refine ⟨hq0, fun i => ?_, fun i => ?_⟩
    · have := abs_sub_le (q1 i) (q0 i) (x₀ i)
      have h1 := hq1 i; have h0 := hq0 i
      linarith
    · have := abs_sub_le (q2 i) (q0 i) (x₀ i)
      have h1 := hq2 i; have h0 := hq0 i
      linarith
  have hcpt : IsCompact s :=
    ((HigherDimLFPP.Osc.isCompact_box x₀ S).prod ((HigherDimLFPP.Osc.isCompact_box x₀ (S + a)).prod
      (HigherDimLFPP.Osc.isCompact_box x₀ (S + a)))).of_isClosed_subset hclosed hsub
  have hcont : Continuous fun q : Space d × Space d × Space d => |H q.2.1 ω - H q.2.2 ω| :=
    (((hH ω).comp continuous_snd.fst).sub ((hH ω).comp continuous_snd.snd)).abs
  have hbdd := hcpt.bddAbove_image hcont.continuousOn
  unfold coarseBufferOsc
  refine le_ciSup (f := fun q : {q : Space d × Space d × Space d // q.1 ∈ Osc.box x₀ S ∧
      q.2.1 ∈ Osc.box q.1 a ∧ q.2.2 ∈ Osc.box q.1 a} => |H q.1.2.1 ω - H q.1.2.2 ω|)
    ?_ ⟨(p, y₁, y₂), hp, h₁, h₂⟩
  refine hbdd.mono ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨q.1, q.2, rfl⟩

omit [NeZero d] in
/-- **The cell oscillation is bounded by the buffer oscillation.** -/
theorem cell_coarse_osc_le (Kn : NoiseKernel d) (ρ : Mollifier d) {Rρ : ℝ}
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) (hRρ : 0 ≤ Rρ) {K Mb n : ℕ} (hKn : K ≤ n)
    (x₀ : Space d) {Sbox Rosc r₁ η : ℝ} (hRosc : r₁ + η + Rρ ≤ Rosc) (hr : 0 ≤ r₁ + η)
    {z : Space d} (hz : z ∈ Osc.box x₀ Sbox) (h : Coord) :
    ∀ u ∈ cbox (0 : Space d) (r₁ + η),
      |coarseMollification ρ (n : ℝ≥0)
          (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (h, 0)))
          (z + (dyadicScale (K : ℝ≥0)).1 • u) - cellCoarseField Kn K Mb z h| ≤
        coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K h := by
  intro u hu
  have hrK : (dyadicScale (K : ℝ≥0)).1 = (2 : ℝ) ^ (-(K : ℝ)) := by
    rw [dyadicScale_natCast_val]; rfl
  have hrn : (dyadicScale (n : ℝ≥0)).1 ≤ (2 : ℝ) ^ (-(K : ℝ)) := by
    rw [dyadicScale_natCast_val]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simp [hKn])
  have hpos : 0 < (2 : ℝ) ^ (-(K : ℝ)) := Real.rpow_pos_of_pos two_pos _
  apply abs_coarseMollification_sub_le ρ hρ (n : ℝ≥0) _ _
  intro y hy
  have hcont : ∀ h' : Coord, Continuous fun x => cellCoarseField Kn K Mb x h' := fun h' =>
    (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (h', 0))).continuous
  refine abs_sub_le_coarseBufferOsc (cellCoarseField Kn K Mb) hcont x₀ K h hz ?_ ?_
  · intro i
    have h1 := hy i
    have h2 := hu i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, sub_zero] at h1 h2
    have e : y i - z i = (y i - (z i + (dyadicScale (K : ℝ≥0)).1 * u i)) +
        (dyadicScale (K : ℝ≥0)).1 * u i := by ring
    rw [e]
    calc |(y i - (z i + (dyadicScale (K : ℝ≥0)).1 * u i)) + (dyadicScale (K : ℝ≥0)).1 * u i|
        ≤ |y i - (z i + (dyadicScale (K : ℝ≥0)).1 * u i)| +
            |(dyadicScale (K : ℝ≥0)).1 * u i| := abs_add_le _ _
      _ ≤ Rρ * (dyadicScale (n : ℝ≥0)).1 + (2 : ℝ) ^ (-(K : ℝ)) * (r₁ + η) := by
          gcongr
          rw [abs_mul, abs_of_pos (dyadicScale (K : ℝ≥0)).2, hrK]
          exact mul_le_mul_of_nonneg_left h2 hpos.le
      _ ≤ Rρ * (2 : ℝ) ^ (-(K : ℝ)) + (2 : ℝ) ^ (-(K : ℝ)) * (r₁ + η) := by
          gcongr
      _ ≤ Rosc * (2 : ℝ) ^ (-(K : ℝ)) := by nlinarith
  · intro i
    simp only [sub_self, abs_zero]
    exact mul_nonneg (by linarith) hpos.le

omit [NeZero d] in
/-- **The refresh footprint of a cell lies in its inner box.** The complement of `convFree` (the closed
footprint of cell `some z`) lies in the open box of radius `ρ'` around the cell centre once
`ρ' > 2^{-K}(1/2 + Rk) + a`. -/
theorem convFree_compl_subset_obox {K Mb : ℕ} {Rk a : ℝ} (hRk : 0 ≤ Rk)
    (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}) {ρ' : ℝ}
    (hρ' : rscale K * (1 / 2 + Rk) + a < ρ') :
    (convFree d K Mb Rk a (some z))ᶜ ⊆ obox (cellCenter K z.1) ρ' := by
  have hcK : cutoffScale K = rscale K := by
    unfold cutoffScale rscale
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]
  have hsub : convFootprint d K Mb Rk a (some z) ⊆
      cbox (cellCenter K z.1) (rscale K * (1 / 2 + Rk) + a) := by
    rintro t ⟨p, ⟨⟨hp0, hp1⟩, hp2⟩, -, hpt⟩ i
    have hcell := hp2 i
    have hci : (cellCenter K z.1) i = rscale K * ((z.1 i : ℝ) + 1 / 2) := rfl
    have hti : |t i - p.2 i| ≤ ‖t - p.2‖ := by
      have := PiLp.norm_apply_le (t - p.2) i
      simpa [Real.norm_eq_abs] using this
    have hp1' : p.1 < rscale K := by rw [← hcK]; exact hp1
    have hpc : |p.2 i - (cellCenter K z.1) i| ≤ rscale K * (1 / 2) := by
      rw [hci, abs_le]
      have h1 := hcell.1
      have h2 := hcell.2
      change rscale K * (z.1 i : ℝ) ≤ p.2 i at h1
      change p.2 i < rscale K * ((z.1 i : ℝ) + 1) at h2
      constructor <;> nlinarith [rscale_pos K]
    have htri : |t i - (cellCenter K z.1) i| ≤ |t i - p.2 i| + |p.2 i - (cellCenter K z.1) i| := by
      have := abs_sub_le (t i) (p.2 i) ((cellCenter K z.1) i)
      linarith
    have hpR : p.1 * Rk ≤ rscale K * Rk := mul_le_mul_of_nonneg_right hp1'.le hRk
    linarith
  have hcl : closure (convFootprint d K Mb Rk a (some z)) ⊆
      cbox (cellCenter K z.1) (rscale K * (1 / 2 + Rk) + a) :=
    closure_minimal hsub (HigherDimLFPP.DGZ.isClosed_cbox _ _)
  intro t ht
  have ht' : t ∈ closure (convFootprint d K Mb Rk a (some z)) := by
    simpa [convFree] using ht
  intro i
  exact lt_of_le_of_lt (hcl ht' i) hρ'

end PositiveQMetric

#print axioms PositiveQMetric.abs_sub_le_coarseBufferOsc
#print axioms PositiveQMetric.cell_coarse_osc_le
#print axioms PositiveQMetric.convFree_compl_subset_obox
