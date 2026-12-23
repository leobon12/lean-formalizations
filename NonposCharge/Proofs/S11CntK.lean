import NonposCharge.Proofs.S11CntJ
import NonposCharge.Proofs.S08OccSca

/-!
# Proposition 11.17 (`prop:count`), part B6: the noise variables at the sub-labels

`noise_windows`: outside an event of probability `C 2^{-Bm}`, for every `x ∈ C_12` at most `ϑ m` of the `j ∈ [m,2m]` have a sub-label at `z_j(x)` with `|W(v_i)| > K₁` for some `i ≤ M`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Den NonposCharge.Proofs.Con

variable {d : ℕ}

/-- The function `v_z` of Step 4. -/
def vz (v : TestNoise d) (z : Space d) (j : ℕ) : WhiteNoiseIndex d := noiseSim (j : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) v.toL2

theorem norm_vz (v : TestNoise d) (z : Space d) (j : ℕ) : ‖vz v z j‖ = ‖v.toL2‖ := LinearIsometryEquiv.norm_map _ _

/-- The region of the profiles. -/
def profR (b₀ : ℕ) : Set (ℝ × Space d) := Ioo 0 ((2 : ℝ) ^ (-(b₀ : ℝ))) ×ˢ (cbox 0 7 \ obox 0 4)

theorem supp_toL2 {v : TestNoise d} {E : Set (ℝ × Space d)} (h : tsupport v.toFun ⊆ E) : v.toL2 ∈ supportedNoiseVectors E := by
  filter_upwards [(v.smooth.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) v.compact).coeFn_toLp] with p hp hpE
  exact hp.trans (image_eq_zero_of_notMem_tsupport fun h' => hpE (h h'))

theorem profR_label {b₀ : ℕ} {z : Space d} {j : ℕ} (p : ℝ × Space d) (h : ((2 : ℝ) ^ (j : ℝ) * p.1, (2 : ℝ) ^ (j : ℝ) • (p.2 - z)) ∈ profR (d := d) b₀) : p ∈ labelRegion b₀ z j := by
  have h2 : (0 : ℝ) < 2 ^ (j : ℝ) := Real.rpow_pos_of_pos two_pos _
  have e : (2 : ℝ) ^ (-(j : ℝ)) = (2 ^ (j : ℝ))⁻¹ := Real.rpow_neg two_pos.le _
  obtain ⟨⟨h3, h4⟩, h5, h6⟩ := h
  have hc : ∀ i, |((2 : ℝ) ^ (j : ℝ) • (p.2 - z)) i - (0 : Space d) i| = 2 ^ (j : ℝ) * |p.2 i - z i| := fun i => by
    rw [PiLp.zero_apply, sub_zero, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos h2, PiLp.sub_apply]
  refine ⟨⟨pos_of_mul_pos_right h3 h2.le, ?_⟩, fun i => ?_, fun h7 => h6 fun i => ?_⟩
  · rw [sub_eq_add_neg, Real.rpow_add two_pos, e, inv_mul_eq_div, le_div_iff₀ h2, mul_comm]
    exact h4.le
  · have h8 := h5 i
    rw [hc] at h8
    rw [e, ← div_eq_mul_inv, lt_div_iff₀ h2, mul_comm]
    exact lt_of_le_of_lt h8 (by norm_num)
  · have h8 := h7 i
    rw [e, ← div_eq_mul_inv, le_div_iff₀ h2, mul_comm] at h8
    rw [hc]
    exact h8.trans_lt (lt_of_lt_of_le (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)) (by norm_num))

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} {A : ScaleData d O}

/-- The noise variables at the label are large. -/
def bigN (v : ℕ → TestNoise d) (M : ℕ) (K₁ : ℝ) (z : Space d) (j : ℕ) : Set (Triple d) := {p | ∃ i ≤ M, K₁ < |p.1 (vz (v i) z j)|}

theorem exists_noise_bound (v : ℕ → TestNoise d) (M : ℕ) {p₀ : ℝ} (hp₀ : 0 < p₀) : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ {O : Type*} {K : NoiseKernel d} {A : ScaleData d O} {ω : O}, A.Field K ω → ∀ (z : Space d) (j : ℕ),
    A.law ω (bigN v M K₁ z j) ≤ ENNReal.ofReal p₀ := by
  have hη : 0 < p₀ / (M + 1) := by positivity
  have h1 : ∀ i, ∃ n : ℕ, gaussianReal 0 (‖(v i).toL2‖ ^ 2).toNNReal {x | (n : ℝ) < |x|} ≤ ENNReal.ofReal (p₀ / (M + 1)) := fun i =>
    exists_small (S := fun n : ℕ => {x : ℝ | (n : ℝ) < |x|}) (fun n => measurableSet_lt measurable_const measurable_id.abs) (Eventually.of_forall fun x => by
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact ⟨n, fun m hm h => absurd (hn.trans (Nat.cast_le.2 hm)) (not_le.2 h)⟩) hη
  choose n hn using h1
  refine ⟨∑ i ∈ Finset.range (M + 1), (n i : ℝ), by positivity, fun {O K A ω} V z j => ?_⟩
  have hsub : bigN v M (∑ i ∈ Finset.range (M + 1), (n i : ℝ)) z j ⊆ ⋃ i ∈ Finset.range (M + 1), {p | (n i : ℝ) < |p.1 (vz (v i) z j)|} := by
    rintro p ⟨i, hi, h⟩
    have hi' : i ∈ Finset.range (M + 1) := Finset.mem_range.2 (by omega)
    refine mem_iUnion₂.2 ⟨i, hi', lt_of_le_of_lt ?_ h⟩
    exact Finset.single_le_sum (f := fun i => (n i : ℝ)) (fun i _ => Nat.cast_nonneg _) hi'
  have hlaw : ∀ i, A.law ω {p | (n i : ℝ) < |p.1 (vz (v i) z j)|} ≤ ENNReal.ofReal (p₀ / (M + 1)) := fun i => by
    have h := V.1.whiteNoise.hasLaw (fun _ : Unit => vz (v i) z j) (fun _ => 1)
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, one_smul, V.2, norm_vz] at h
    have h2 := h.map_eq
    have h3 := hn i
    rw [← h2, Measure.map_apply_of_aemeasurable h.aemeasurable (show MeasurableSet {x : ℝ | (n i : ℝ) < |x|} from measurableSet_lt measurable_const measurable_id.abs)] at h3
    exact h3
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i _ => hlaw i).trans_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  push_cast
  field_simp

theorem noise_windows (hd : 3 ≤ d) (hA : IsScaleFamily K ξ A) {v : ℕ → TestNoise d} {M b₀ b : ℕ} (hv : ∀ i, tsupport (v i).toFun ⊆ profR b₀) {ϑ B p₀ K₁ : ℝ}
    (hden : DensP K b₀ ϑ B b p₀ A ξ) {ω : O} (V : A.Field K ω) (hK : ∀ (z : Space d) (j : ℕ), A.law ω (bigN v M K₁ z j) ≤ ENNReal.ofReal p₀) (b' m : ℕ) (hm : b + b₀ ≤ m) :
    V.windowLaw b' {p | ¬ ∀ x ∈ cbox (0 : Space d) 12, (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ p.2 ∈ bigN v M K₁ (centerAt j x) j} : ℝ) ≤ ϑ * m} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (12 * d) * (12 : ℕ) ^ d * 2 ^ (d * (2 * m)) * ((b + b₀ : ℕ) * (3 * (2 : ℝ) ^ (-(B * m))))) := by
  have := hA.isProbabilityMeasure ω
  have hmc : Measurable (V.coarseC b') := by
    rw [Win.coarseC_eq]; exact Win.measurable_incr _ _ _
  have := (Measure.isProbabilityMeasure_map_iff (μ := A.law ω) hmc.aemeasurable).2 inferInstance
  have h1 := union_centers (P := A.law ω) (R := 12) (m := m) (a := ϑ * m) (c := (b + b₀ : ℕ) * (3 * (2 : ℝ) ^ (-(B * m)))) (by norm_num) (q := fun j z p => p ∈ bigN v M K₁ z j) (by positivity) fun y => by
    have h2 := hden ω V b₀ m m (fun j => centerAt j y) le_rfl (fun j j' h => ?_) hm le_rfl (fun _ => False) (fun j => bigN v M K₁ (centerAt j y) j) (fun j => bigN v M K₁ (centerAt j y) j)
      (fun j hj => ⟨_, (le_sup_left.trans le_sup_left : _ ≤ sigN ξ V.1 b₀ b₀ b (centerAt j y) j) _ ?_, ae_eq_refl _⟩) (fun j hj => Eventually.of_forall fun p hp _ => hp) fun j _ _ => hK _ _
    · refine le_trans (measure_mono fun p hp => ?_) h2
      simpa only [not_false_eq_true, true_and, ← two_mul] using hp
    · have h1 := centerAt_near_centerAt (Int.ofNat_lt.2 h) y
      rwa [Int.cast_natCast] at h1
    · refine Occ.noise_sim_le (P := A.law ω) V.1.W (j : ℝ) (centerAt j y) (E := profR b₀) (fun p hp => profR_label p hp) _ ?_
      have h3 : ∀ i, Measurable[MeasurableSpace.comap (fullNoiseRestriction (fun u => V.1.W (noiseSim (j : ℝ) (centerAt j y) (LinearIsometryEquiv.refl ℝ (Space d)) u)) (profR b₀)) MeasurableSpace.pi]
          fun p : Triple d => p.1 (vz (v i) (centerAt j y) j) := fun i => by
        have h4 := (measurable_pi_apply (⟨_, supp_toL2 (hv i)⟩ : supportedNoiseVectors (profR (d := d) b₀))).comp
          (comap_measurable (fullNoiseRestriction (fun u => V.1.W (noiseSim (j : ℝ) (centerAt j y) (LinearIsometryEquiv.refl ℝ (Space d)) u)) (profR b₀)))
        convert h4 using 2 with p
        simp only [Function.comp, fullNoiseRestriction, V.2]
        rfl
      have e : bigN v M K₁ (centerAt j y) j = ⋃ (i : ℕ) (_ : i ≤ M), {p : Triple d | K₁ < |p.1 (vz (v i) (centerAt j y) j)|} := by
        ext p; simp only [bigN, mem_ofPred_eq, mem_iUnion, exists_prop]
      rw [e]
      have h5 : ∀ i, MeasurableSet[MeasurableSpace.comap (fullNoiseRestriction (fun u => V.1.W (noiseSim (j : ℝ) (centerAt j y) (LinearIsometryEquiv.refl ℝ (Space d)) u)) (profR b₀)) MeasurableSpace.pi]
          {p : Triple d | K₁ < |p.1 (vz (v i) (centerAt j y) j)|} := fun i => h3 i ((isOpen_lt continuous_const continuous_abs).measurableSet : MeasurableSet {x : ℝ | K₁ < |x|})
      exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => measurableSet_wnsComplete_iff.2
        ⟨measurableSet_lt measurable_const ((measurable_pi_apply (vz (v i) (centerAt j y) j)).comp measurable_fst).abs, _, h5 i, ae_eq_refl _⟩
  refine le_trans (le_trans (measure_mono fun p hp => ?_) (Measure.prod_prod (μ := (A.law ω).map (V.coarseC b')) (ν := A.law ω) univ
    {p | ¬ ∀ x ∈ cbox (0 : Space d) ((12 : ℕ) : ℝ), (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ p ∈ bigN v M K₁ (centerAt j x) j} : ℝ) ≤ ϑ * m}).le) ?_
  · refine ⟨trivial, fun h => hp ?_⟩
    exact_mod_cast h
  · rw [measure_univ, one_mul]; exact h1

end NonposCharge.Proofs.Cnt
