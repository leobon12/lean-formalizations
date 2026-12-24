import AlmostSureLFPP.CubNoi

/-!
# Step CUb, part 9: the count of the levels with large increments

`win_count`: in a window of `w + 1` consecutive levels, anywhere, the increments of the coarse field are large at more than `1/8` of the chosen levels with probability `≤ C 2^{-Aw}` only (J7 at one centre after the zoom to the coarsest level of the window).
`noi_count`: the same for the truncated fields `h_{m_s} - h_{m_t}`, by the half lemma, together with events which are local in the shells.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open AlmostSureLFPP.Skel
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Cub
variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

theorem hcut_rad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (n : ℕ) (ω : Ω) : S.hcut .sphere (rad n : ℝ) ω = S.ht (n : ℕ) ω := by
  have h := S.hcut_sphere (n : ℝ≥0) ω
  rw [NNReal.coe_natCast] at h
  exact h

theorem rad_add (a b : ℕ) : (rad (a + b) : ℝ) = rad a * rad b := by
  rw [Mnw.rad_eq_inv, Mnw.rad_eq_inv, Mnw.rad_eq_inv, pow_add, mul_inv]

theorem coarse_zoom (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (hS : HasJointSharpField S) (l : ℕ) (z : Space d) (b : ℕ) :
    ∃ S' : Setup K P, ∀ᵐ ω ∂P, ∀ i, coarse S l z (b + i) ω = coarse S' l 0 i ω := by
  have := S.isProbabilityMeasure
  obtain ⟨W', hk, -, H, -⟩ := Slf.self_similar (by omega) P (World.noise hd K S hS) z (rad b)
  cases W' with
  | field h hh => exact absurd hk (by simp [World.ker])
  | noise hd' K' S' hS' =>
    have hK : K' = K := by simpa [World.ker] using hk
    subst hK
    refine ⟨S', ?_⟩
    have h1 : ∀ᵐ ω ∂P, ∀ i : ℕ, ∀ x, (World.noise hd K' S hS).cut none ⟨(rad b).1 * (rad (i + l)).1, mul_pos (rad b).2 (rad (i + l)).2⟩ ω (z + (rad b).1 • x) = (World.noise hd' K' S' hS').cut none (rad (i + l)) ω x + HigherDimLQGMetric.sphereAvg ((World.noise hd K' S hS).h ω) (rad b).1 z :=
      ae_all_iff.2 fun i => H none 0 trivial (rad (i + l)) (Or.inr ⟨Mnw.rad_le_one _, (rad_add b (i + l)).symm.trans_le (Mnw.rad_le_one _)⟩)
    filter_upwards [h1] with ω hω i
    ext x
    have e1 : ∀ y, S.ht (b + i + l : ℕ) ω y = S.hcut .sphere ((rad b).1 * (rad (i + l)).1) ω y := fun y => by
      have : (rad b).1 * (rad (i + l)).1 = (rad (b + i + l) : ℝ) := by rw [add_assoc]; exact (rad_add b (i + l)).symm
      rw [this, hcut_rad]
    have h2 : ∀ y, S.ht (b + i + l : ℕ) ω (z + (rad b).1 • y) = S'.ht (i + l : ℕ) ω y + HigherDimLQGMetric.sphereAvg ((World.noise hd K' S hS).h ω) (rad b).1 z := fun y => by
      rw [e1, ← hcut_rad S']; exact hω i y
    have h3 := h2 ((rad i : ℝ) • x)
    have h4 := h2 0
    rw [smul_zero, add_zero] at h4
    rw [smul_smul, show (rad b).1 * (rad i : ℝ) = rad (b + i) from (rad_add b i).symm] at h3
    simp only [coarse, ContinuousMap.coe_mk, zero_add]
    rw [h3, h4]; ring

open Classical in
theorem win_count (hd : 3 ≤ d) (K : NoiseKernel d) (l : ℕ) {A : ℝ} (hA : 0 ≤ A) : ∃ B₁ C₁ : ℝ, 0 < B₁ ∧ 1 ≤ C₁ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), HasJointSharpField S → ∀ (z : Space d) (b w : ℕ) (I : Finset ℕ), 1 ≤ w → (∀ i ∈ I, i ≤ w) → w ≤ 8 * I.card →
    ∀ B, B₁ ≤ B → P {ω | 1 / 8 * I.card < ((I.filter fun i => ¬ coarse S l z (b + i) ω ∈ Wgt d B).card : ℝ)} ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(A * w))) := by
  obtain ⟨p, hp, H⟩ := Mnw.centre_bound K (α := 1 / 8) (β := 11) (δ := 1 / 8) (cs := 1 / 8) (A := A) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA
  obtain ⟨B₁, C₁, hB, hC, H⟩ := H l
  refine ⟨B₁, C₁, hB, hC, fun {Ω} _ {P} S hS z b w I hw hI hc B hBB => ?_⟩
  obtain ⟨S', h'⟩ := coarse_zoom hd S hS l z b
  have hc' : (w : ℝ) ≤ 8 * I.card := by exact_mod_cast hc
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Set Ω, E = fun _ => univ := ⟨_, rfl⟩
  have h1 := H P S' w I 0 E hw hI (by linarith) fun j _ => by rw [hE]; exact ⟨⟨univ, MeasurableSet.univ, ae_eq_refl _⟩, by simp⟩
  refine (measure_mono_ae ?_).trans h1
  filter_upwards [h'] with ω hω h
  have h2 : 1 / 8 * (I.card : ℝ) < _ := h
  refine h2.trans_le (Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_))
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hi
  refine Finset.mem_filter.2 ⟨h3, fun h5 => h4 (wgt_mono hBB ?_)⟩
  rw [hω]; exact h5.2

/-- the region of the level `j` -/
abbrev nReg (l : ℕ) (y : Space d) (j : ℕ) : Set (ℝ × Space d) := noiseReg (1 / 8) 11 l y j

open Classical in
/-- few of the local events fail -/
theorem loc_count {A : ℝ} (hA : 0 ≤ A) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (l : ℕ) (y : Space d) {w : ℕ} {J : Finset ℕ} (hw : w ≤ 8 * J.card) {E : ℕ → Set Ω}
    (hE : ∀ j ∈ J, MeasurableSet[noiseBlockSigma P S.W (nReg l y j)] (E j) ∧ P (E j)ᶜ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(56 * (8 * A + 1))))) :
    P {ω | 1 / 8 * J.card < ((J.filter fun j => ω ∉ E j).card : ℝ)} ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(A * w))) := by
  refine (Mnw.evt_count S.whiteNoise (J₀ := 7) (by norm_num) (fun i j h => Mnw.disjoint_noiseReg (by norm_num) (by norm_num) l y h) J (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)) (fun j hj => ⟨⟨E j, (hE j hj).1, ae_eq_refl _⟩, (hE j hj).2⟩) _).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← Real.rpow_mul two_pos.le, ← Real.rpow_natCast, ← Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have h1 : (w : ℝ) ≤ 8 * J.card := by exact_mod_cast hw
  push_cast
  nlinarith

end AlmostSureLFPP.Cub
