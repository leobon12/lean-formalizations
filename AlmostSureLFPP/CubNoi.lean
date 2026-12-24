import AlmostSureLFPP.CubMol
import AlmostSureLFPP.MnwMain
import AlmostSureLFPP.SlfMain
import NonposCharge.Proofs.S03InvLab

/-!
# Step CUb, part 8: the noise at small and at large scales

`h_v - h_m` is a function of the noise at the scales `≤ 2^{-m}` near the point, the increments of `h_m` are functions of the noise at the scales `> 2^{-m}`. The increments of `h_m` at the scale of the level are bounded with probability `≥ 1/2`, uniformly.
So an event which depends on the scales `≤ 2^{-m}` only has at most twice the probability of its intersection with this bound (`half_ind`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open AlmostSureLFPP.Skel
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Cub
variable {d : ℕ}

/-- the noise at the scales `≤ 2^{-m}` -/
def Sm (d : ℕ) (m : ℝ) : Set (ℝ × Space d) := {p | p.1 ≤ (2 : ℝ) ^ (-m)}
/-- the noise at the scales `> 2^{-m}` -/
def Lg (d : ℕ) (m : ℝ) : Set (ℝ × Space d) := {p | (2 : ℝ) ^ (-m) < p.1}

variable [NeZero d] {K : NoiseKernel d}

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem meas_fine {R : ℝ} (hR : IsKernelRadius K R) (S : Setup K P) {m v : ℝ≥0} (hmv : m ≤ v) {x : Space d} {E : Set (ℝ × Space d)}
    (hE : ∀ (u : ℝ) (y : Space d), 0 < u → u ≤ (2 : ℝ) ^ (-(m : ℝ)) → y ∈ cbox x (R * (2 : ℝ) ^ (-(m : ℝ))) → (u, y) ∈ E) : Measurable[noiseBlockSigma P S.W E] fun ω => S.ht v ω x - S.ht m ω x := by
  have h0 := S.whiteNoise.sub_ae (bandKer K 0 v x) (bandKer K 0 m x)
  have e : (fun ω => S.ht v ω x - S.ht m ω x) = fun ω => S.H 0 v x ω - S.H 0 m x ω := by ext ω; simp
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(v : ℝ)) := by positivity
  have h3 : (2 : ℝ) ^ (-(v : ℝ)) ≤ (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (by exact_mod_cast hmv))
  rw [e]
  refine measurable_noiseBlockSigma ((S.measurable_H v.2 x).sub (S.measurable_H m.2 x)) (f := bandKer K 0 v x - bandKer K 0 m x) ?_ ?_
  · filter_upwards [HigherDimLFPP.coeFn_bandVec K.2 (scaleOf v).2 ((2 : ℝ) ^ (-(0 : ℝ))) x, HigherDimLFPP.coeFn_bandVec K.2 (scaleOf m).2 ((2 : ℝ) ^ (-(0 : ℝ))) x, Lp.coeFn_sub (bandKer K 0 v x) (bandKer K 0 m x)] with p h4 h5 h6 hp
    rw [h6, Pi.sub_apply]
    refine (congrArg₂ (· - ·) h4 h5).trans ?_
    simp only [HigherDimLFPP.bandKernel, scaleOf]
    by_cases hu : p.1 ≤ (2 : ℝ) ^ (-(m : ℝ))
    · have hn : p.1 ∉ Ioo ((2 : ℝ) ^ (-(m : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ))) := fun h => absurd h.1 (not_lt.2 hu)
      rw [indicator_of_notMem hn, sub_zero]
      by_cases hv : p.1 ∈ Ioo ((2 : ℝ) ^ (-(v : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ)))
      · rw [indicator_of_mem hv]
        refine scaleKernel_eq_zero_of_notMem hR (mem_singleton x) (h2.trans hv.1) hu fun hy => hp ?_
        obtain ⟨x', hx', w, hw, hxw⟩ := hy
        rw [mem_singleton_iff] at hx'
        refine hE p.1 p.2 (h2.trans hv.1) hu fun i => ?_
        have h7 := (coord_le w i).trans (mem_closedBall_zero_iff.1 hw)
        rw [← hxw, hx']; simpa using h7
      · exact indicator_of_notMem hv _
    · have h8 : p.1 ∈ Ioo ((2 : ℝ) ^ (-(m : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ))) ↔ p.1 ∈ Ioo ((2 : ℝ) ^ (-(v : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ))) :=
        ⟨fun h => ⟨h3.trans_lt h.1, h.2⟩, fun h => ⟨not_le.1 hu, h.2⟩⟩
      by_cases hv : p.1 ∈ Ioo ((2 : ℝ) ^ (-(v : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ)))
      · rw [indicator_of_mem hv, indicator_of_mem (h8.2 hv), sub_self]
      · rw [indicator_of_notMem hv, indicator_of_notMem fun h => hv (h8.1 h), sub_self]
  · filter_upwards [h0, (S.band_le v.2).ae_eq x, (S.band_le m.2).ae_eq x] with ω h4 h5 h6
    exact (congrArg₂ (· - ·) h5 h6).trans h4.symm

theorem meas_small {R : ℝ} (hR : IsKernelRadius K R) (S : Setup K P) {m v : ℝ≥0} (hmv : m ≤ v) (x : Space d) : Measurable[noiseBlockSigma P S.W (Sm d m)] fun ω => S.ht v ω x - S.ht m ω x :=
  meas_fine hR S hmv fun _ _ _ hu _ => hu

theorem meas_large (S : Setup K P) {m : ℝ≥0} (hm : 1 ≤ m) (x x' : Space d) : Measurable[noiseBlockSigma P S.W (Lg d m)] fun ω => S.ht m ω x - S.ht m ω x' := by
  have h1 : ∀ x, Measurable[noiseBlockSigma P S.W (Lg d m)] (S.H 0 m x) := fun x => by
    refine measurable_noiseBlockSigma (S.measurable_H m.2 x) (f := bandKer K 0 m x) ?_ ((S.band_le m.2).ae_eq x)
    filter_upwards [HigherDimLFPP.coeFn_bandVec K.2 (scaleOf m).2 ((2 : ℝ) ^ (-(0 : ℝ))) x] with p hp hpn
    exact hp.trans (indicator_of_notMem (fun ht => hpn ht.1) _)
  have h2 : ∀ x, Measurable[noiseBlockSigma P S.W (Lg d m)] fun ω => S.g ω x := fun x => by
    refine measurable_noiseBlockSigma (S.coarse.measurable x) (f := coarseVector K ⟨1, zero_lt_one⟩ x) ?_ (S.coarse.ae_eq x)
    filter_upwards [coeFn_coarseVector K ⟨1, zero_lt_one⟩ x] with p hp hpn
    refine hp.trans (indicator_of_notMem (fun ht => hpn ?_) _)
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)).trans_le ht
  have e : (fun ω => S.ht m ω x - S.ht m ω x') = fun ω => S.H 0 m x ω + S.g ω x - (S.H 0 m x' ω + S.g ω x') := by ext ω; simp only [Setup.ht_apply]; ring
  rw [e]
  exact ((h1 x).add (h2 x)).sub ((h1 x').add (h2 x'))

theorem small_large (S : Setup K P) (m : ℝ) {A B : Set Ω} (hA : MeasurableSet[noiseBlockSigma P S.W (Sm d m)] A) (hB : MeasurableSet[noiseBlockSigma P S.W (Lg d m)] B) : P (A ∩ B) = P A * P B := by
  have h0 : Disjoint (Lg d m) (Sm d m) := disjoint_left.2 fun p hp hq => absurd (show p.1 ≤ (2 : ℝ) ^ (-m) from hq) (not_le.2 hp)
  have h1 := iIndep_noiseBlockSigma S.whiteNoise (fun b : Bool => if b then Sm d m else Lg d m) fun a b hab => by
    cases a <;> cases b <;> simp only [ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true] at hab
    · simpa using h0
    · simpa using h0.symm
  have h2 := h1.indep (i := true) (j := false) (by simp)
  exact (Indep_iff _ _ _).1 h2 A B hA hB

end

/-! ### The increments at the scale of the level -/

omit [NeZero d] in
theorem wgt_mono {B B' : ℝ} (h : B ≤ B') : Wgt d B ⊆ Wgt d B' := fun _ hg => ⟨fun x hx => (hg.1 x hx).trans h, fun x hx y hy => (hg.2 x hx y hy).trans (by gcongr)⟩

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem wgt_lp (S : Setup K P) {l j : ℕ} {z : Space d} {ω : Ω} {B : ℝ} (h : coarse S l z j ω ∈ Wgt d B) : S.ht (j + l : ℕ) ω ∈ Lp (cbox z (80 * rad j)) (B / rad j) := fun x hx x' hx' => by
  have hj : (0 : ℝ) < rad j := (rad j).2
  have key : ∀ x ∈ cbox z (80 * rad j), (rad j : ℝ)⁻¹ • (x - z) ∈ cbox (0 : Space d) 80 := fun x hx i => by
    have h1 := hx i
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply, sub_zero, abs_mul, abs_of_pos (inv_pos.2 hj)]
    rw [inv_mul_le_iff₀ hj]; linarith
  have h1 := h.2 _ (key x hx) _ (key x' hx')
  have e : ∀ x : Space d, coarse S l z j ω ((rad j : ℝ)⁻¹ • (x - z)) = S.ht (j + l : ℕ) ω x - S.ht (j + l : ℕ) ω z := fun x => by
    simp only [coarse, ContinuousMap.coe_mk, smul_inv_smul₀ hj.ne', add_sub_cancel]
  rw [e, e, ← smul_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, norm_smul, norm_inv, Real.norm_of_nonneg hj.le] at h1
  rwa [div_mul_eq_mul_div, ← mul_div, div_eq_inv_mul]

end

theorem half_prob (K : NoiseKernel d) (l : ℕ) : ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) (j : ℕ),
    P {ω | ¬ coarse S l z j ω ∈ Wgt d B₀} ≤ ENNReal.ofReal (1 / 2) := by
  classical
  obtain ⟨G, hGne, hG⟩ := Mnw.exists_cover d (rad l).2
  have hg1 : (1 : ℝ) ≤ G.card := by exact_mod_cast hGne.card_pos
  have hg0 : (0 : ℝ) < G.card := by linarith
  obtain ⟨ε, hε, HB⟩ := Mnw.exists_band_count K (ϑ := 1 / 2) ⟨by norm_num, by norm_num⟩ (Real.log (8 * G.card))
  obtain ⟨c, C, hc, hC, HG⟩ := Mnw.exists_coarse_grad_tail K (R := 80) (by norm_num)
  set v : ℝ := 1 + 4 * C / c
  have hv1 : 1 ≤ v := le_add_of_nonneg_right (by positivity)
  refine ⟨(2 ^ l * ε + v) * (√(d : ℝ) * 80 + 1), by positivity, fun {Ω} _ {P} S z j => ?_⟩
  have := S.isProbabilityMeasure
  have hY : ∀ w ∈ G, P {ω | ¬ Mnw.BandOK S ε (z + (rad j : ℝ) • w) (j + l) ω} ≤ ENNReal.ofReal (1 / (4 * G.card)) := fun w _ => by
    refine (measure_mono fun ω hω => ?_).trans ((HB S (j + l) 0 fun _ => z + (rad j : ℝ) • w).trans (ENNReal.ofReal_le_ofReal ?_))
    · have h1 : (Finset.range (0 + 1)).filter (fun j' => ¬ Mnw.BandOK S ε (z + (rad j : ℝ) • w) (j' + (j + l)) ω) = {0} := by
        ext a; simp only [zero_add, Finset.range_one, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, by rw [zero_add]; exact hω⟩
      rw [mem_ofPred_eq, h1]; norm_num
    · rw [Nat.cast_zero, zero_add, mul_one, Real.exp_neg, Real.exp_log (by positivity)]
      refine le_of_eq ?_; field_simp; norm_num
  have hZ : P {ω | ¬ ∀ x ∈ cbox (0 : Space d) 80, ‖fderiv ℝ (fun y => S.g ω (z + y)) x‖ ≤ v} ≤ ENNReal.ofReal (1 / 4) := by
    refine (HG S z v (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 4 * C ≤ c * v ^ 2 := by
      have h2 : c * v = c + 4 * C := by simp only [v]; field_simp
      nlinarith [mul_le_mul_of_nonneg_left hv1 (mul_nonneg hc.le (zero_le_one.trans hv1))]
    have h3 := Real.add_one_le_exp (c * v ^ 2)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | ¬ coarse S l z j ω ∈ Wgt d ((2 ^ l * ε + v) * (√(d : ℝ) * 80 + 1))} →
      ω ∈ (⋃ w ∈ G, {ω | ¬ Mnw.BandOK S ε (z + (rad j : ℝ) • w) (j + l) ω}) ∪ {ω | ¬ ∀ x ∈ cbox (0 : Space d) 80, ‖fderiv ℝ (fun y => S.g ω (z + y)) x‖ ≤ v} := by
    filter_upwards [Mnw.ae_differentiable_H S (j + l), S.ae_contDiff_g] with ω hω hgω hbad
    by_contra hn
    simp only [mem_union, not_or, mem_iUnion, not_exists, mem_ofPred_eq, not_not] at hn
    exact hbad (Mnw.coarse_mem S hε.le hG hω (hgω.differentiable (by simp)) hn.1 hn.2 (mul_le_of_le_one_left (by positivity) (Mnw.rad_le_one j)) le_rfl)
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ((add_le_add ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hY)) hZ).trans (le_of_eq ?_)))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; field_simp; norm_num

/-- **The half lemma.** -/
theorem half_ind {l : ℕ} (hl : 1 ≤ l) {B₀ B : ℝ} (hB : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) (j : ℕ) (H : P {ω | ¬ coarse S l z j ω ∈ Wgt d B₀} ≤ ENNReal.ofReal (1 / 2)) {A : Set Ω}
    (hA : MeasurableSet[noiseBlockSigma P S.W (Sm d ((j + l : ℕ) : ℝ))] A) : P A ≤ 2 * P (A ∩ {ω | S.ht (j + l : ℕ) ω ∈ Lp (cbox z (80 * rad j)) (B / rad j)}) := by
  have := S.isProbabilityMeasure
  have hj : (0 : ℝ) < rad j := (rad j).2
  set E : Set Ω := {ω | S.ht (j + l : ℕ) ω ∈ Lp (cbox z (80 * rad j)) (B / rad j)}
  have hE : MeasurableSet[noiseBlockSigma P S.W (Lg d ((j + l : ℕ) : ℝ))] E :=
    meas_Lp (m := noiseBlockSigma P S.W (Lg d ((j + l : ℕ) : ℝ))) (isCompact_cbox z _) _ fun x _ x' _ => by
      have := meas_large S (m := ((j + l : ℕ) : ℝ≥0)) (by exact_mod_cast (by omega : 1 ≤ j + l)) x x'
      have e : (((j + l : ℕ) : ℝ≥0) : ℝ) = ((j + l : ℕ) : ℝ) := NNReal.coe_natCast _
      rw [e] at this; exact this
  have h1 : ENNReal.ofReal (1 / 2) ≤ P E := by
    have h2 : P Eᶜ ≤ ENNReal.ofReal (1 / 2) := (measure_mono (show Eᶜ ⊆ {ω | ¬ coarse S l z j ω ∈ Wgt d B₀} from fun ω hω h => hω (wgt_lp S (wgt_mono hB h)))).trans H
    have h3 : 1 ≤ P E + P Eᶜ := by rw [← measure_univ (μ := P), ← union_compl_self E]; exact measure_union_le _ _
    have h4 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have h5 := h3.trans (add_le_add_right h2 _)
    rw [← h4] at h5
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h5
  rw [small_large S _ hA hE]
  calc P A = 2 * (P A * ENNReal.ofReal (1 / 2)) := by
        have h6 : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
        rw [mul_left_comm, h6, mul_one]
    _ ≤ _ := by gcongr

end AlmostSureLFPP.Cub
