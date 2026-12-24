import AlmostSureLFPP.EvnCut
import AlmostSureLFPP.SkelJ2
import AlmostSureLFPP.EvfGeo
import AlmostSureLFPP.SlfLevel
import NonposCharge.Proofs.S10LclB
import NonposCharge.Proofs.S06InsLevel

/-!
# Step B1 (noise model), part 4: the fine fields of a level are determined by the noise in its region

In the coordinates of the level `j` at `z`: `h - ofCont h_{j+l}` restricted to the shell `rgn = {5/32 < |x| < 79.5}`, and the cutoffs of `h_v - h_{j+l}` at the points of `{3/16 < |x| < 79}`, are functions of the noise in `noiseReg (1/8) 80 l z j` (Lemma 2.20 of the library).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (addFun ofCont affineComp affinePt restrictTo testAffinePull testIncl measurable_distOn_apply measurable_distOn_iff)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Evn
open Skel
variable {d : ℕ}

/-- the shell `{5/32 < |x| < 79.5}` -/
def rgn (d : ℕ) : Opens (Space d) := ⟨obox 0 (159 / 2) \ cbox 0 (5 / 32), (HigherDimLFPP.DGZ.isOpen_obox _ _).sdiff (isCompact_cbox _ _).isClosed⟩

theorem shell_sub : Evf.shell d ⊆ rgn d := fun _ hx => ⟨fun i => (hx.1 i).trans (by norm_num), fun h => hx.2 fun i => (h i).trans (by norm_num)⟩

theorem isOpen_shell : IsOpen (Evf.shell d) := (HigherDimLFPP.DGZ.isOpen_obox _ _).sdiff (isCompact_cbox _ _).isClosed

theorem coord_le (x : Space d) (i : Fin d) : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i

/-- the image of the region at the level -/
def img (r : ℝ) (z : Space d) : Set (Space d) := {y | r⁻¹ • (y - z) ∈ rgn d}

theorem mem_img {r : ℝ} (hr : r ≠ 0) (z x : Space d) : z + r • x ∈ img r z ↔ x ∈ rgn d := by
  change r⁻¹ • (z + r • x - z) ∈ rgn d ↔ _
  rw [add_sub_cancel_left, inv_smul_smul₀ hr]

theorem rad_l (j l : ℕ) : (2 : ℝ) ^ (-((j + l : ℕ) : ℝ)) = rad j * (2 : ℝ) ^ (-(l : ℝ)) := by
  change _ = (2 : ℝ) ^ (-(j : ℝ)) * _
  rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring

/-- the noise which is used lies in the region of the level -/
theorem box_sub {R : ℝ} {l : ℕ} (hl : R * (2 : ℝ) ^ (-(l : ℝ)) ≤ 1 / 32) (z : Space d) (j : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    noiseBox (img (rad j) z) (R * (2 : ℝ) ^ (-((j + l : ℕ) : ℝ))) a ((2 : ℝ) ^ (-((j + l : ℕ) : ℝ))) ⊆ noiseReg (1 / 8) 80 l z j := by
  have hr : (0 : ℝ) < rad j := (rad j).2
  rintro ⟨u, y⟩ ⟨⟨h1, h2⟩, w, hw, b, hb, hy⟩
  rw [mem_closedBall_zero_iff, rad_l] at hb
  have hb' : ‖b‖ ≤ rad j * (1 / 32) := hb.trans (by nlinarith)
  have hy' : y = w + b := hy.symm
  have e : ∀ i, (rad j : ℝ) * ((rad j : ℝ)⁻¹ • (w - z)) i = w i - z i := fun i => by
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; rw [mul_inv_cancel_left₀ hr.ne']
  refine ⟨ha.trans_lt h1, h2, fun i => ?_, fun h => hw.2 fun i => ?_⟩
  · have h3 : |((rad j : ℝ)⁻¹ • (w - z)) i - (0 : Space d) i| < 159 / 2 := hw.1 i
    rw [PiLp.zero_apply, sub_zero] at h3
    have h4 : |w i - z i| ≤ rad j * (159 / 2) := by rw [← e i, abs_mul, abs_of_pos hr]; exact mul_le_mul_of_nonneg_left h3.le hr.le
    have h5 := (coord_le b i).trans hb'
    have h6 := abs_add_le (w i - z i) (b i)
    have h7 : y i - z i = w i - z i + b i := by rw [hy', PiLp.add_apply]; ring
    change |y i - z i| ≤ _
    rw [h7]; nlinarith
  · have h3 : |y i - z i| < 1 / 8 * rad j := h i
    have h5 := (coord_le b i).trans hb'
    have h7 : w i - z i = y i - z i + -b i := by rw [hy', PiLp.add_apply]; ring
    have h6 := abs_add_le (y i - z i) (-b i)
    rw [← h7, abs_neg, ← e i, abs_mul, abs_of_pos hr] at h6
    rw [PiLp.zero_apply, sub_zero]
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hr
    linarith

section
variable [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)

/-- `h - ofCont h_{j+l}` in the coordinates of the level -/
def fineL (l : ℕ) (z : Space d) (j : ℕ) (ω : Ω) : Distribution d := affineComp (rad j) z (fineBelow (S.Hfine ω) (S.sharp (j + l : ℕ) ω))

theorem fineL_block {R : ℝ} (hR : IsKernelRadius K R) {l : ℕ} (hl : R * (2 : ℝ) ^ (-(l : ℝ)) ≤ 1 / 32) (z : Space d) (j : ℕ) :
    Measurable[noiseBlockSigma P S.W (noiseReg (1 / 8) 80 l z j)] fun ω => restrictTo (rgn d) (fineL S l z j ω) := by
  have hr : (rad j : ℝ) ≠ 0 := (rad j).2.ne'
  refine (@measurable_distOn_iff d (rgn d) Ω (noiseBlockSigma P S.W _) _).2 fun φ => ?_
  set ψ := testAffinePull (rad j : ℝ) z (testIncl (rgn d) φ) with hψ
  have h1 : Measurable[noiseBlockSigma P S.W (noiseReg (1 / 8) 80 l z j)] fun ω => fineBelow (S.Hfine ω) (S.sharp (j + l : ℕ) ω) ψ := by
    refine (measurable_noiseBlockSigma ((measurable_distOn_apply ψ).comp (measurable_fineBelow S _))
      (fineVector_supported hR (scaleOf ((j + l : ℕ) : ℝ≥0)) ψ (U := img (rad j) z) fun x hx => ?_) (fineBelow_ae_eq S _ ψ)).mono (Sys.noise_mono ?_) le_rfl
    · rw [hψ, HigherDimLQGMetric.testAffinePull_apply hr, HigherDimLQGMetric.testIncl_apply]
      exact image_eq_zero_of_notMem_tsupport fun h => hx (φ.tsupport_subset h)
    · exact box_sub hl z j le_rfl
  exact Measurable.const_mul h1 _

/-- a continuous function which is `1` on a neighbourhood of the shell of the tests and `0` off the region -/
theorem exists_chi (d : ℕ) : ∃ χ : C(Space d, ℝ), (∀ x, x ∉ rgn d → χ x = 0) ∧ ∀ x ∈ Evf.shell d, ∀ y, ‖y - x‖ ≤ 1 / 64 → χ y = 1 := by
  have hF : IsClosed (cbox (0 : Space d) (317 / 4) \ obox 0 (11 / 64)) := ((isCompact_cbox _ _).diff (HigherDimLFPP.DGZ.isOpen_obox _ _)).isClosed
  obtain ⟨χ, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed (rgn d).isOpen.isClosed_compl hF (Set.disjoint_left.2 fun x hx hx' => hx
    ⟨fun i => (hx'.1 i).trans_lt (by norm_num), fun h => hx'.2 fun i => (h i).trans_lt (by norm_num)⟩)
  refine ⟨χ, fun x hx => h0 hx, fun x hx y hy => h1 ⟨fun i => ?_, fun h => hx.2 fun i => ?_⟩⟩
  · have h2 : |x i - (0 : Space d) i| < 79 := hx.1 i
    have h3 := (coord_le (y - x) i).trans hy
    rw [PiLp.sub_apply] at h3
    have h4 := abs_add_le (y i - x i) (x i - (0 : Space d) i)
    rw [sub_add_sub_cancel] at h4
    linarith
  · have h2 : |y i - (0 : Space d) i| < 11 / 64 := h i
    have h3 := (coord_le (y - x) i).trans hy
    rw [PiLp.sub_apply, abs_sub_comm] at h3
    have h4 := abs_add_le (x i - y i) (y i - (0 : Space d) i)
    rw [sub_add_sub_cancel] at h4
    linarith

/-- the band field `H_{j+l,t}` in the coordinates of the level, cut off to the region -/
def bandL (χ : C(Space d, ℝ)) (l : ℕ) (z : Space d) (j : ℕ) (t : ℝ) (ω : Ω) : C(Space d, ℝ) := χ * (S.bandC (j + l : ℕ) t ω).comp (affinePt (rad j : ℝ) z)

theorem bandL_block {χ : C(Space d, ℝ)} (hχ : ∀ x, x ∉ rgn d → χ x = 0) {R : ℝ} (hR : IsKernelRadius K R) {l : ℕ} (hl : R * (2 : ℝ) ^ (-(l : ℝ)) ≤ 1 / 32) (z : Space d) (j : ℕ) {t : ℝ} (ht : ((j + l : ℕ) : ℝ) ≤ t) :
    Measurable[noiseBlockSigma P S.W (noiseReg (1 / 8) 80 l z j)] (bandL S χ l z j t) := by
  refine (@ContinuousMap.measurable_iff_eval (Space d) ℝ _ _ _ _ _ _ _ _ Ω (noiseBlockSigma P S.W _) _).2 fun x => ?_
  have he : (fun ω => bandL S χ l z j t ω x) = fun ω => χ x * S.H (j + l : ℕ) t (z + (rad j : ℝ) • x) ω := funext fun ω => by
    change χ x * S.bandC (j + l : ℕ) t ω ((rad j : ℝ) • x + z) = _
    rw [S.bandC_apply ht ω, add_comm z]
  rw [he]
  by_cases hx : x ∈ rgn d
  · have hx' := (mem_img (rad j).2.ne' z x).2 hx
    have h2 := (measurable_noiseBlockSigma (S.measurable_H ht _) (bandKer_supported hR hx' ((j + l : ℕ) : ℝ) t) ((S.band_le ht).ae_eq _)).mono (Sys.noise_mono (box_sub hl z j (Real.rpow_pos_of_pos two_pos _).le)) le_rfl
    exact Measurable.const_mul h2 (χ x)
  · simp only [hχ x hx, zero_mul]
    exact @measurable_const _ _ _ (_) _

/-! ### The zoomed fields -/

/-- a dense sequence of points of the shell -/
def pts [Nonempty (Evf.shell d)] (i : ℕ) : Space d := (denseSeq (Evf.shell d) i : Evf.shell d)

omit [NeZero d] in
theorem eqOn_of_pts [Nonempty (Evf.shell d)] {f g : C(Space d, ℝ)} (h : ∀ i, f (pts i) = g (pts i)) : ∀ x ∈ Evf.shell d, f x = g x := fun x hx =>
  congrFun ((f.continuous.comp continuous_subtype_val).ext_on (denseRange_denseSeq (Evf.shell d)) (g.continuous.comp continuous_subtype_val) (by rintro _ ⟨i, rfl⟩; exact h i)) ⟨x, hx⟩

/-- what is determined by the noise of the level: `h - ofCont k` on the region, `c - cutF k` on the shell -/
def obs [Nonempty (Evf.shell d)] (o : Option (Mollifier d)) (ε : Scale) (s : Distribution d × C(Space d, ℝ) × C(Space d, ℝ)) : HigherDimLQGMetric.DistOn (rgn d) × (ℕ → ℝ) :=
  (restrictTo (rgn d) (s.1 - ofCont s.2.2), fun i => (s.2.1 - cutF o ε s.2.2) (pts i))

omit [NeZero d] in
theorem measurable_obs [Nonempty (Evf.shell d)] (o : Option (Mollifier d)) (ε : Scale) : Measurable (obs (d := d) o ε) := by
  refine ((HigherDimLQGMetric.measurable_restrictTo _).comp ?_).prodMk (measurable_pi_iff.2 fun i => ?_)
  · have h1 : Measurable fun s : Distribution d × C(Space d, ℝ) × C(Space d, ℝ) => addFun s.1 (-s.2.2) :=
      HigherDimLQGMetric.Measurable.addFun measurable_fst (ContinuousMap.measurable_iff_eval.2 fun x => ((ContinuousMap.measurable_iff_eval.1 (measurable_snd.comp measurable_snd)) x).neg)
    have h2 : (fun s : Distribution d × C(Space d, ℝ) × C(Space d, ℝ) => s.1 - ofCont s.2.2) = fun s => addFun s.1 (-s.2.2) := funext fun s => fineBelow_eq_addFun s.1 s.2.2
    rw [h2]; exact h1
  · exact ((ContinuousMap.measurable_iff_eval.1 (measurable_fst.comp measurable_snd)) _).sub ((ContinuousMap.measurable_iff_eval.1 ((measurable_cutF o ε).comp (measurable_snd.comp measurable_snd))) _)

theorem cutT_dep {v : ℝ} (hv : 0 ≤ v) : (cutT (dep v).1 : ℝ) = v := by
  have h := cutT_two_rpow ⟨v, hv⟩
  change ((cutT ((2 : ℝ) ^ (-v)) : ℝ≥0) : ℝ) = v
  exact congrArg NNReal.toReal h

/-- **The fine fields are determined by the noise of the level.** `h', c', k'` are the field, its cutoff at depth `v-j` and its sharp cutoff at depth `l`, for the world in the coordinates of the level. -/
theorem obs_block [Nonempty (Evf.shell d)] (hd : 3 ≤ d) {R : ℝ} (hR : IsKernelRadius K R) {l : ℕ} (hl : R * (2 : ℝ) ^ (-(l : ℝ)) ≤ 1 / 32) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : Sp o ρ₀) {v : ℝ} {j : ℕ} (z : Space d)
    (hv : ((j + l : ℕ) : ℝ) ≤ v) (hρ : max ρ₀ 0 * (dep (v - j)).1 ≤ 1 / 64) {h' : Ω → Distribution d} {c' k' : Ω → C(Space d, ℝ)} {cs : Ω → ℝ}
    (h1 : ∀ᵐ ω ∂P, affineComp (rad j : ℝ) z (S.h ω) = HigherDimLQGMetric.addConst (h' ω) (cs ω))
    (h2 : ∀ᵐ ω ∂P, ∀ x, cutF o (dep v) (S.ht (cutT (dep v).1) ω) (z + (rad j : ℝ) • x) = c' ω x + cs ω)
    (h3 : ∀ᵐ ω ∂P, ∀ x, S.ht (j + l : ℕ) ω (z + (rad j : ℝ) • x) = k' ω x + cs ω) :
    ∃ Y : Ω → HigherDimLQGMetric.DistOn (rgn d) × (ℕ → ℝ), Measurable[noiseBlockSigma P S.W (noiseReg (1 / 8) 80 l z j)] Y ∧ ∀ᵐ ω ∂P, Y ω = obs o (dep (v - j)) (h' ω, c' ω, k' ω) := by
  obtain ⟨χ, hχ0, hχ1⟩ := exists_chi d
  have hv0 : 0 ≤ v := (Nat.cast_nonneg _).trans hv
  refine ⟨fun ω => (restrictTo (rgn d) (fineL S l z j ω), fun i => cutF o (dep (v - j)) (bandL S χ l z j v ω) (pts i)), ?_, ?_⟩
  · refine @Measurable.prodMk _ _ _ _ _ (_) _ _ (fineL_block S hR hl z j) ((@measurable_pi_iff _ _ _ (_) _ _).2 fun i => ?_)
    exact ((ContinuousMap.measurable_iff_eval.1 (measurable_cutF o (dep (v - j)))) (pts i)).comp (bandL_block S hχ0 hR hl z j hv)
  · filter_upwards [h1, h2, h3, ae_band_split hd S (cutT (dep v).1)] with ω h1 h2 h3 h4
    have e3 : (S.ht (j + l : ℕ) ω).comp (affinePt (rad j : ℝ) z) = k' ω + ContinuousMap.const _ (cs ω) := ContinuousMap.ext fun x => by
      change S.ht (j + l : ℕ) ω ((rad j : ℝ) • x + z) = _
      rw [add_comm ((rad j : ℝ) • x) z, h3]; rfl
    refine Prod.ext (congrArg (restrictTo (rgn d)) ?_) (funext fun i => ?_)
    · have e1 : S.h ω = HigherDimLQGMetric.addFun (fineBelow (S.Hfine ω) (S.sharp (j + l : ℕ) ω)) (S.ht (j + l : ℕ) ω) := by
        rw [fineBelow_eq_addFun, HigherDimLQGMetric.addFun_addFun]
        change HigherDimLQGMetric.addFun _ _ = _
        congr 1
        change S.G ω = -S.sharp (j + l : ℕ) ω + (S.sharp (j + l : ℕ) ω + S.G ω)
        rw [neg_add_cancel_left]
      rw [e1, HigherDimLQGMetric.affineComp_addFun (rad j).2, e3] at h1
      change fineL S l z j ω = h' ω - ofCont (k' ω)
      rw [← fineBelow, fineBelow_eq_addFun, fineL]
      have e2 := HigherDimLQGMetric.addFun_eq_iff.1 h1
      rw [e2, HigherDimLQGMetric.addConst, HigherDimLQGMetric.addFun_addFun]
      congr 1
      rw [neg_add]; abel
    · have e4 : c' ω + ContinuousMap.const _ (cs ω) = cutF o (dep (v - j)) ((S.ht (cutT (dep v).1) ω).comp (affinePt (rad j : ℝ) z)) := ContinuousMap.ext fun x => by
        have := h2 x
        rw [Slf.dep_level v j, cutF_zoom, ← Slf.dep_level v j] at this
        exact this.symm
      have e5 : c' ω - cutF o (dep (v - j)) (k' ω) = cutF o (dep (v - j)) ((S.ht (cutT (dep v).1) ω).comp (affinePt (rad j : ℝ) z) - (S.ht (j + l : ℕ) ω).comp (affinePt (rad j : ℝ) z)) := by
        rw [cutF_sub, ← e4, e3, cutF_add_const, add_sub_add_right_eq_sub]
      change cutF o (dep (v - j)) (bandL S χ l z j v ω) (pts i) = (c' ω - cutF o (dep (v - j)) (k' ω)) (pts i)
      rw [e5]
      refine cutF_local ho _ fun y hy => ?_
      have h5 : χ y = 1 := hχ1 _ (denseSeq (Evf.shell d) i).2 y (hy.trans hρ)
      have hk : ((j + l : ℕ) : ℝ≥0) ≤ cutT (dep v).1 := NNReal.coe_le_coe.1 (by rw [cutT_dep hv0]; exact_mod_cast hv)
      have h6 := h4 (j + l) hk ((rad j : ℝ) • y + z)
      change χ y * S.bandC (j + l : ℕ) v ω ((rad j : ℝ) • y + z) = S.ht (cutT (dep v).1) ω ((rad j : ℝ) • y + z) - S.ht (j + l : ℕ) ω ((rad j : ℝ) • y + z)
      rw [h5, one_mul, S.bandC_apply hv, Setup.ht_apply, Setup.ht_apply, h6, cutT_dep hv0]
      simp only [NNReal.coe_natCast]
      ring

end

end AlmostSureLFPP.Evn
