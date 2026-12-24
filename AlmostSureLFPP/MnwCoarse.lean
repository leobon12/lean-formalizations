import NonposCharge.Proofs.S09DenCon
import NonposCharge.Proofs.S02PinCoarse

/-!
# Step J7 (many good scales, noise model), part 2: the coarse field at one centre

* `exists_coarse_grad_tail`: `P(sup_{Q_R(z)} |∇g| > v) ≤ C e^{-cv²}`, uniformly in the centre `z` (translation of the noise); every `d ≥ 1`.
* `exists_band_count`: for the finite cover of `Q_80` by cubes of side `17·2^{-l}`, `exists_count_tail` with shift `0` bounds the number of levels `n = j+l`, `j ≤ m`, at which the gradient of `H_n` is large at the scale `2^{-n}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Mnw

variable {d : ℕ}

/-! ### The large-scale field `g` -/

/-- translation of the noise -/
abbrev shiftN (z : Space d) : WhiteNoiseIndex d ≃ₗᵢ[ℝ] WhiteNoiseIndex d := noiseSim 0 z (LinearIsometryEquiv.refl ℝ (Space d))

theorem coarseVector_shift (K : NoiseKernel d) (z x : Space d) :
    shiftN z (coarseVector K ⟨1, zero_lt_one⟩ x) = coarseVector K ⟨1, zero_lt_one⟩ (z + x) - coarseVector K ⟨1, zero_lt_one⟩ z := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(0 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  apply Lp.ext
  filter_upwards [HigherDimLFPP.coeFn_simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z h2 (coarseVector K ⟨1, zero_lt_one⟩ x),
    HigherDimLFPP.simFun_congr (LinearIsometryEquiv.refl ℝ (Space d)) z h2 (coeFn_coarseVector K ⟨1, zero_lt_one⟩ x),
    Lp.coeFn_sub (coarseVector K ⟨1, zero_lt_one⟩ (z + x)) (coarseVector K ⟨1, zero_lt_one⟩ z),
    coeFn_coarseVector K ⟨1, zero_lt_one⟩ (z + x), coeFn_coarseVector K ⟨1, zero_lt_one⟩ z] with p h1 h3 h4 h5 h6
  rw [show shiftN z = HigherDimLFPP.simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z h2 from rfl, h1, h3, h4, Pi.sub_apply, h5, h6]
  have e1 : x - (p.2 - z) = z + x - p.2 := by abel
  have e2 : -(p.2 - z) = z - p.2 := by abel
  simp only [HigherDimLFPP.simFun, HigherDimLFPP.simST, neg_zero, Real.rpow_zero, inv_one, one_mul, one_smul, Real.one_rpow, coarseRepresentative]
  have hr : ∀ y : Space d, (LinearIsometryEquiv.refl ℝ (Space d)).symm y = y := fun _ => rfl
  by_cases hp : p.1 ∈ Ici (1 : ℝ)
  · simp only [indicator_of_mem hp, hr, e1, e2]
    ring
  · simp only [indicator_of_notMem hp, sub_zero]

variable [NeZero d]

/-- **The gradient of `g` around any centre has a Gaussian tail**, with constants which do not depend on the centre. -/
theorem exists_coarse_grad_tail (K : NoiseKernel d) {R : ℝ} (hR : 0 ≤ R) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) (v : ℝ), 0 ≤ v →
      P {ω | ¬ ∀ x ∈ cbox (0 : Space d) R, ‖fderiv ℝ (fun y => S.g ω (z + y)) x‖ ≤ v} ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ 2)) := by
  obtain ⟨A, hA, hL, h0⟩ := exists_gradVec_bound K hR
  obtain ⟨c, C, hc, hC, h⟩ := exists_grad_tail d hA hR
  refine ⟨c, C, hc, hC, ?_⟩
  intro Ω _ P S z v hv
  have hW' : IsWhiteNoise P (fun v => S.W (shiftN z v)) := S.whiteNoise.comp_linearIsometryEquiv (shiftN z)
  have hg : IsCoarseVersion P (fun v => S.W (shiftN z v)) K fun x ω => S.g ω (z + x) - S.g ω z := by
    refine ⟨fun ω => by fun_prop, fun x => (S.coarse.measurable _).sub (S.coarse.measurable _), fun x => ?_⟩
    have h1 := S.whiteNoise.sub_ae (coarseVector K ⟨1, zero_lt_one⟩ (z + x)) (coarseVector K ⟨1, zero_lt_one⟩ z)
    rw [← coarseVector_shift] at h1
    filter_upwards [S.coarse.ae_eq (z + x), S.coarse.ae_eq z, h1] with ω h2 h3 h4
    exact (congrArg₂ _ h2 h3).trans h4.symm
  have hs : ∀ᵐ ω ∂P, Differentiable ℝ fun x => S.g ω (z + x) - S.g ω z := by
    filter_upwards [S.ae_contDiff_g] with ω hω
    exact ((hω.comp (contDiff_const.add contDiff_id)).sub contDiff_const).differentiable (by simp)
  obtain ⟨Z, hZc, hZ, hZd⟩ := exists_coarse_partials hW' K hg hs
  have h1 := h hW' (fun x ω => S.g ω (z + x) - S.g ω z) (gradVec K) Z hZc hZ hZd hL h0 v hv
  simpa only [fderiv_sub_const] using h1

/-! ### The band field -/

/-- finitely many cubes `Q_{17 s}(w)` cover `Q_80` -/
theorem exists_cover (d : ℕ) {s : ℝ} (hs : 0 < s) : ∃ G : Finset (Space d), G.Nonempty ∧ ∀ x ∈ cbox (0 : Space d) 80, ∃ w ∈ G, ∃ y ∈ cbox (0 : Space d) 17, x = w + s • y := by
  classical
  obtain ⟨G, hG⟩ := (HigherDimLFPP.Osc.isCompact_box (0 : Space d) 80).elim_finite_subcover (fun w : Space d => obox w (17 * s)) (fun w => HigherDimLFPP.DGZ.isOpen_obox _ _) fun x _ => mem_iUnion.2 ⟨x, fun i => by simpa using by positivity⟩
  refine ⟨insert 0 G, Finset.insert_nonempty _ _, fun x hx => ?_⟩
  obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 (hG hx)
  refine ⟨w, Finset.mem_insert_of_mem hw, s⁻¹ • (x - w), fun i => ?_, ?_⟩
  · have h1 : |x i - w i| < 17 * s := hxw i
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply, sub_zero, abs_mul, abs_of_pos (inv_pos.2 hs)]
    rw [inv_mul_le_iff₀ hs]; linarith
  · rw [smul_inv_smul₀ hs.ne']; abel

theorem ae_differentiable_H {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (n : ℕ) : ∀ᵐ ω ∂P, Differentiable ℝ fun x => S.H 0 n x ω := by
  have hv := S.band_le (s := 0) (t := n) (Nat.cast_nonneg n)
  filter_upwards [ae_contDiff_of_contDiff S.whiteNoise (contDiff_bandKer K 0 n) hv.continuous hv.ae_eq] with ω h
  exact h.differentiable (by simp)

/-- the gradient of `H_n` at the scale `2^{-n}` is `≤ ε` on the cube `Q_17` about `z` -/
def BandOK {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ε : ℝ) (z : Space d) (n : ℕ) (ω : Ω) : Prop := starNorm (S.coarseIncr 0 z n ω) ≤ ENNReal.ofReal ε

open Classical in
/-- **Few levels have a large band field**: for every `ϑ ∈ (0,1)` and every rate `A` there is an `ε` such that around every centre, for each point `w` of a finite set, off probability `2|G| e^{-A(m+1)}` at most `ϑ(m+1)` of the levels `j ≤ m` are bad at `z + 2^{-(j+l)}w`. -/
theorem exists_band_count (K : NoiseKernel d) {ϑ : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (A : ℝ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (l m : ℕ) (z : ℕ → Space d),
      P {ω | ϑ * (m + 1) ≤ (((Finset.range (m + 1)).filter fun j => ¬ BandOK S ε (z j) (j + l) ω).card : ℝ)} ≤ ENNReal.ofReal (2 * Real.exp (-(A * (m + 1)))) := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_count_tail K
  have h0 := hϑ.1
  set ε : ℝ := (C + |A| / c + 1) / ϑ
  have hx1 : 1 ≤ C + |A| / c + 1 := by have : 0 ≤ |A| / c := by positivity
                                       linarith
  have hε : ε * ϑ = C + |A| / c + 1 := div_mul_cancel₀ _ h0.ne'
  refine ⟨ε, by positivity, ?_⟩
  intro Ω _ P S l m z
  have h1 := H 0 1 l (m + 1) le_rfl (Nat.zero_le _) (fun i => z i) S ε (by positivity) ϑ hϑ (by
    rw [hε, pow_zero, mul_one]; have : 0 ≤ |A| / c := by positivity
    linarith)
  refine (measure_mono fun ω hω => ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
  · have h2 : (((Finset.range (m + 1)).filter fun j => ¬ BandOK S ε (z j) (j + l) ω).card) = Set.ncard {i : Fin (m + 1) | ENNReal.ofReal ε < starNorm (S.coarseIncr 0 (z i) (l + i * 1) ω)} := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Fin.val_injective]
      congr 1
      ext j
      simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq, mem_image, BandOK, not_le, mul_one]
      constructor
      · rintro ⟨h3, h4⟩; exact ⟨⟨j, h3⟩, by rw [add_comm l]; exact h4, rfl⟩
      · rintro ⟨i, h3, rfl⟩; exact ⟨i.2, by rw [add_comm _ l]; exact h3⟩
    have h3 : ϑ * (m + 1) ≤ _ := hω
    change ϑ * ((m + 1 : ℕ) : ℝ) ≤ _
    rw [← h2]; push_cast; exact h3
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le
    have h2 : A ≤ c * (ε * ϑ) ^ 2 := by
      rw [hε]
      calc A ≤ c * (|A| / c) := by rw [mul_div_cancel₀ _ hc.ne']; exact le_abs_self A
        _ ≤ c * (C + |A| / c + 1) := by gcongr; linarith
        _ ≤ _ := by gcongr; nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ m + 1)
    push_cast
    simp only [pow_zero, mul_one]
    nlinarith

end AlmostSureLFPP.Mnw
