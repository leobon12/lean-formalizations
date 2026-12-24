import ChargeContinuity.SepPin

/-!
# Lemma 1.2 (separated observations), in the words of the paper

An event of the window `V` for the field modulo constants is `Loc P (restrictionSigma h V) E`: it is almost surely equal to an event of the `σ`-algebra of the pairings of `h` with tests of integral zero and support in `V`.

* `lemma12_annuli`: the first arrangement, `lemma12_balls`: the second arrangement, for the whole-space field;
* `lemma12_annuli_stationary`, `lemma12_balls_stationary`: the stationary field `X` in the ball `B(0,R)`. In the first arrangement the windows lie in balls of radius `ρ(R)`;
* `frequently_good`: one good event of probability at least `1 - q > 0` at each large scale: almost surely infinitely many of them occur.

The forms with functions, other exponents and numbers of failures are in `SepEvents`, all points at once in `SepPoints`, pins in `SepPin`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open HigherDimLFPP (Rd)
open HigherDimLQGMetric
open PositiveQMetric (NoiseKernel restrictionSigma restrictionSigma_le_ambient)
open NonposCharge (Setup)

namespace ChargeContinuity.Sep

variable {d : ℕ}

theorem BlockBound.inter_univ_le {Ω ι : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ι → MeasurableSpace Ω} (h : BlockBound P m 2) (hm : ∀ i, m i ≤ mΩ) {E : ι → Set Ω} (hE : ∀ i, Loc P (m i) (E i)) :
    P.real (⋂ i, E i) ≤ ∏ i, P.real (E i) ^ (1 / 2 : ℝ) := by
  have h1 := h.inter_le hm two_pos Finset.univ fun i _ => hE i
  simpa using h1

/-- **Lemma 1.2, first arrangement**: annuli `a r_i < |x - z_i| < b r_i` with `|z_i - x| ≤ κ r_i`; the radii decrease at least by the factor `A` from level to level. -/
theorem lemma12_annuli (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ κ A₀ : ℝ, 0 < κ ∧ 1 < A₀ ∧ ∀ {ι : Type*} [Fintype ι] (A : ℝ) (x : Rd d) (z : ι → Rd d) (r : ι → ℝ) (m : ι → ℤ),
    A₀ ≤ A → (∀ i, 0 < r i) → Function.Injective m → (∀ i j, m i < m j → r j * A ^ (m j - m i) ≤ r i) → (∀ i, ‖z i - x‖ ≤ κ * r i) →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}, IsWholeSpaceLGF h P → ∀ E : ι → Set Ω, (∀ i, Loc P (restrictionSigma h (ann (z i) (a * r i) (b * r i))) (E i)) →
      P.real (⋂ i, E i) ≤ ∏ i, P.real (E i) ^ (1 / 2 : ℝ) := by
  obtain ⟨κ, A₀, hκ, hA₀, h⟩ := windowsSep_annuli hd ha hab one_lt_two
  refine ⟨κ, A₀, hκ, hA₀, fun A x z r m hA hr hm hrr hz => ?_⟩
  intro Ω _ P _ f hf E hE
  exact ((h A x z r m hA hr hm hrr hz).blockBound one_le_two hf).inter_univ_le (fun i => restrictionSigma_le_ambient hf.measurable _) hE

/-- **Lemma 1.2, second arrangement**: `N` balls of radius `r`, distances of the centers at least `A r`, `A ≥ C √N`. -/
theorem lemma12_balls (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] (r A : ℝ) (z : ι → Rd d), 0 < r → C * √(Fintype.card ι) ≤ A → (∀ i j, i ≠ j → A * r ≤ ‖z i - z j‖) →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}, IsWholeSpaceLGF h P → ∀ E : ι → Set Ω, (∀ i, Loc P (restrictionSigma h (Metric.closedBall (z i) r)) (E i)) →
      P.real (⋂ i, E i) ≤ ∏ i, P.real (E i) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := windowsSep_balls hd one_lt_two
  refine ⟨C, hC, fun r A z hr hA hz => ?_⟩
  intro Ω _ P _ f hf E hE
  exact ((h r A z hr hA hz).blockBound one_le_two hf).inter_univ_le (fun i => restrictionSigma_le_ambient hf.measurable _) hE

/-- **Lemma 1.2, first arrangement, stationary field**, radii with `b r_i ≤ ρ(R)`. -/
theorem lemma12_annuli_stationary [NeZero d] (K : NoiseKernel d) {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ κ A₀ : ℝ, 0 < κ ∧ 1 < A₀ ∧ ∀ R : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ {ι : Type*} [Fintype ι] (A : ℝ) (x : Rd d) (z : ι → Rd d) (r : ι → ℝ) (m : ι → ℤ),
    A₀ ≤ A → (∀ i, 0 < r i) → (∀ i, b * r i ≤ ρ) → (∀ i, ann (z i) (a * r i) (b * r i) ⊆ Metric.closedBall 0 R) → Function.Injective m → (∀ i j, m i < m j → r j * A ^ (m j - m i) ≤ r i) → (∀ i, ‖z i - x‖ ≤ κ * r i) →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ E : ι → Set Ω, (∀ i, Loc P (restrictionSigma S.Hfine (ann (z i) (a * r i) (b * r i))) (E i)) →
      P.real (⋂ i, E i) ≤ ∏ i, P.real (E i) ^ (1 / 2 : ℝ) := by
  obtain ⟨κ, A₀, hκ, hA₀, h⟩ := windowsSep_annuli (d := d) NeZero.one_le ha hab (K := 3 / 2) (by norm_num)
  refine ⟨κ, A₀, hκ, hA₀, fun R => ?_⟩
  obtain ⟨ρ, hρ, hst⟩ := stationary_blockBound K (p := 3 / 2) (p' := 2) (by norm_num) (by norm_num) R
  refine ⟨ρ, hρ, fun A x z r m hA hr hrρ hR hm hrr hz => ?_⟩
  intro Ω _ P S E hE
  have hP := S.isProbabilityMeasure
  refine (hst S _ z (fun i y hy => ?_) hR (h A x z r m hA hr hm hrr hz)).inter_univ_le (fun i => restrictionSigma_le_ambient S.fine.measurable _) hE
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hy.2.le.trans (hrρ i)

/-- **Lemma 1.2, second arrangement, stationary field**, for balls in `B(0,R)`; only the separation depends on `R`. -/
theorem lemma12_balls_stationary [NeZero d] (K : NoiseKernel d) (R : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] (r A : ℝ) (z : ι → Rd d), 0 < r → C * √(Fintype.card ι) ≤ A → (∀ i j, i ≠ j → A * r ≤ ‖z i - z j‖) → (∀ i, Metric.closedBall (z i) r ⊆ Metric.closedBall 0 R) →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ E : ι → Set Ω, (∀ i, Loc P (restrictionSigma S.Hfine (Metric.closedBall (z i) r)) (E i)) →
      P.real (⋂ i, E i) ≤ ∏ i, P.real (E i) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := windowsSep_balls (d := d) NeZero.one_le (K := 3 / 2) (by norm_num)
  obtain ⟨ρ, hρ, hst⟩ := stationary_blockBound K (p := 3 / 2) (p' := 2) (by norm_num) (by norm_num) R
  refine ⟨max C (2 * |R| / ρ), lt_max_of_lt_left hC, fun {ι _} r A z hr hA hz hR => ?_⟩
  intro Ω _ P S E hE
  have hP := S.isProbabilityMeasure
  rcases subsingleton_or_nontrivial ι with hι | hι
  · have h1 : ∀ i, P.real (E i) ≤ P.real (E i) ^ (1 / 2 : ℝ) := fun i => Real.self_le_rpow_of_le_one measureReal_nonneg measureReal_le_one (by norm_num)
    rcases isEmpty_or_nonempty ι with he | ⟨⟨i⟩⟩
    · simp
    · have : Unique ι := ⟨⟨i⟩, fun j => Subsingleton.elim _ _⟩
      rw [Fintype.prod_unique]; exact (measureReal_mono (iInter_subset _ _) (measure_ne_top _ _)).trans (h1 _)
  · obtain ⟨i, j, hij⟩ := hι
    have hcard : (1 : ℝ) ≤ √(Fintype.card ι) := Real.one_le_sqrt.2 (by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩)
    have hmax : 0 < max C (2 * |R| / ρ) := lt_max_of_lt_left hC
    have hA1 : 2 * |R| / ρ ≤ A := (le_max_right C _).trans ((le_mul_of_one_le_right hmax.le hcard).trans hA)
    have hA0 : 0 < A := (mul_pos hmax (by linarith)).trans_le hA
    have hzR : ∀ i, ‖z i‖ ≤ |R| := fun i => by
      have := hR i (Metric.mem_closedBall_self hr.le); rw [mem_closedBall_zero_iff] at this; exact this.trans (le_abs_self R)
    have hrρ : r ≤ ρ := by
      have h1 := (hz i j hij).trans ((norm_sub_le _ _).trans (add_le_add (hzR i) (hzR j)))
      rw [div_le_iff₀ hρ] at hA1
      exact le_of_mul_le_mul_left (by linarith) hA0
    have hsep := h r A z hr ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans hA) hz
    exact (hst S _ z (fun i => Metric.closedBall_subset_closedBall hrρ) hR hsep).inter_univ_le (fun i => restrictionSigma_le_ambient S.fine.measurable _) hE

/-- **Large scales**: `E i` is the failure at the scale `A^i`. If its probability is at most `q < 1` for every `i`, then almost surely infinitely many scales are good. -/
theorem frequently_good (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ κ A₀ : ℝ, 0 < κ ∧ 1 < A₀ ∧ ∀ (A : ℝ) (z : ℕ → Rd d), A₀ ≤ A → (∀ i, ‖z i‖ ≤ κ * A ^ i) →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}, IsWholeSpaceLGF h P → ∀ (E : ℕ → Set Ω) (q : ℝ), q < 1 → (∀ i, Loc P (restrictionSigma h (ann (z i) (a * A ^ i) (b * A ^ i))) (E i)) → (∀ i, P.real (E i) ≤ q) →
      ∀ᵐ ω ∂P, ∃ᶠ i in atTop, ω ∉ E i := by
  obtain ⟨κ, A₀, hκ, hA₀, h⟩ := lemma12_annuli hd ha hab
  refine ⟨κ, A₀, hκ, hA₀, fun A z hA hz => ?_⟩
  intro Ω _ P _ f hf E q hq1 hE hq
  have hA0 : 0 < A := by linarith
  have hq0 : 0 ≤ q := measureReal_nonneg.trans (hq 0)
  have hnull : ∀ n : ℕ, P (⋂ i ∈ Ici n, E i) = 0 := by
    intro n
    have hN : ∀ N : ℕ, P.real (⋂ i ∈ Ici n, E i) ≤ (q ^ (1 / 2 : ℝ)) ^ N := by
      intro N
      have h1 := h A 0 (fun i : Fin N => z (n + i)) (fun i => A ^ (n + (i : ℕ))) (fun i => -(i : ℕ)) hA (fun i => by positivity) (fun i j hij => Fin.ext (by simpa using hij))
        (fun i j hij => by
          have hij' : (j : ℕ) < i := by omega
          have e : A ^ (n + (i : ℕ)) = A ^ (n + (j : ℕ)) * A ^ (-((j : ℕ) : ℤ) - -((i : ℕ) : ℤ)) := by
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hA0.ne']; congr 1; push_cast; ring
          exact e.ge) (fun i => by rw [sub_zero]; exact hz _) hf (fun i => E (n + i)) fun i => hE _
      refine (measureReal_mono (s₂ := ⋂ i : Fin N, E (n + i)) (fun ω hω => mem_iInter.2 fun i => mem_iInter₂.1 hω (n + i) (Nat.le_add_right n i)) (measure_ne_top _ _)).trans (h1.trans ?_)
      calc _ ≤ ∏ _i : Fin N, q ^ (1 / 2 : ℝ) := Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg measureReal_nonneg _) fun i _ => Real.rpow_le_rpow measureReal_nonneg (hq _) (by norm_num)
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hq0 (1 / 2 : ℝ)) (Real.rpow_lt_one hq0 hq1 (by norm_num))
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm (ge_of_tendsto' ht hN) measureReal_nonneg)
  have h2 : ∀ᵐ ω ∂P, ∀ n : ℕ, ω ∉ ⋂ i ∈ Ici n, E i := ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (hnull n)
  filter_upwards [h2] with ω hω
  refine frequently_atTop.2 fun n => ?_
  have h3 := hω n
  simp only [mem_iInter, not_forall] at h3
  obtain ⟨i, hi, h4⟩ := h3
  exact ⟨i, hi, h4⟩

end ChargeContinuity.Sep
