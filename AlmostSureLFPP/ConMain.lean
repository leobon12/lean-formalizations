import AlmostSureLFPP.ConProb
import AlmostSureLFPP.ConBand

/-!
# Step B8, part 6: iteration along the bands, no gain, conclusion

`core`: for fixed `R, M` and large `n`, along any `N` of the `3N` bands with `≥ 1/5` usable levels of ratio `≤ K` the factor `C₀` becomes `itr … K C₀ N`, the sets of bands and levels may depend on `n`.
The type of the bands (`Itr.exists_same_type`) depends on `n` only, not on `R, M`: so one subsequence contradicts `NoGain`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Con
variable {d : ℕ}

theorem AllPart.mono_RM {F G : ExtMetric (Space d)} {R R' M M' C δ : ℝ} (h : AllPart F G R' M' C δ) (hR : R ≤ R') (hM : M ≤ M') : AllPart F G R M C δ :=
  fun P a b hP hl => h P a b ⟨hP.curve, hP.finite, fun _ ht i => (hP.mapsTo ht i).trans hR⟩ (hl.trans (ENNReal.ofReal_le_ofReal hM))

theorem weak_part {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F G : Ω → ExtMetric (Space d)} {R M c c' δ δ' : ℝ} {x : ℝ≥0∞} (hc : c ≤ c') (hδ : δ ≤ δ') (h : P {ω | ¬ GeoPart (F ω) (G ω) R M c δ} ≤ x) :
    P {ω | ¬ GeoPart (F ω) (G ω) R M c' δ'} ≤ x := by
  have hs : {ω | ¬ GeoPart (F ω) (G ω) R M c' δ'} ⊆ {ω | ¬ GeoPart (F ω) (G ω) R M c δ} := fun ω hω (h' : GeoPart _ _ _ _ _ _) => hω (GeoPart.mono h' hc hδ)
  exact (measure_mono hs).trans h

theorem geo_of_all {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F G : Ω → ExtMetric (Space d)} {R R' M M' c δ : ℝ} {x : ℝ≥0∞} (hR : R ≤ R') (hM : M ≤ M') (h : P {ω | ¬ AllPart (F ω) (G ω) R' M' c δ} ≤ x) :
    P {ω | ¬ GeoPart (F ω) (G ω) R M c δ} ≤ x := by
  have hs : {ω | ¬ GeoPart (F ω) (G ω) R M c δ} ⊆ {ω | ¬ AllPart (F ω) (G ω) R' M' c δ} := fun ω hω (h' : AllPart _ _ _ _ _ _) => hω (AllPart.mono_RM h' hR hM).geo
  exact (measure_mono hs).trans h

/-- One direction, one depth: `N` steps along the bands of `S`. -/
theorem iter_dir {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F G : Ω → ExtMetric (Space d)} {R M e ζ lam C₀ K E : ℝ} {er : ℕ → ℝ} {M₀ N : ℕ} {B : ℕ → Finset ℕ} {bad : Set ℕ} {κ : ℕ → ℝ} {S : Finset ℕ}
    (he : 0 ≤ e) (hζ : 0 ≤ ζ) (hK : 0 < K) (hC : 0 < C₀) (hE : 0 ≤ E) (hS : S ⊆ Finset.range M₀) (hN : S.card = N) (hJ : ∀ i ∈ S, ∃ J, Itr.Usable (B i) bad κ K J) (her : ∀ i < M₀, er i ≤ er (i + 1))
    (h0 : P {ω | ¬ GeoPart (F ω) (G ω) R M C₀ (er 0)} ≤ ENNReal.ofReal E)
    (hstep : ∀ i < M₀, ∀ J, Itr.Usable (B i) bad κ K J → ∀ c x, 0 < c → P {ω | ¬ GeoPart (F ω) (G ω) R M c (er i)} ≤ x → P {ω | ¬ GeoPart (F ω) (G ω) R M (Itr.step e ζ lam c K) (er (i + 1))} ≤ x + ENNReal.ofReal E) :
    P {ω | ¬ GeoPart (F ω) (G ω) R M (Itr.itr e ζ lam K C₀ N) (er M₀)} ≤ ENNReal.ofReal ((M₀ + 1) * E) := by
  choose! J hJ using hJ
  have hadd : ∀ i : ℕ, ENNReal.ofReal ((i + 1) * E) + ENNReal.ofReal E = ENNReal.ofReal (((i + 1 : ℕ) + 1) * E) := fun i => by
    rw [← ENNReal.ofReal_add (by positivity) hE]; congr 1; push_cast; ring
  have h := Itr.iterate_usable (P := fun i c => 0 < c ∧ P {ω | ¬ GeoPart (F ω) (G ω) R M c (er i)} ≤ ENNReal.ofReal ((i + 1) * E)) (e := e) (ζ := ζ) (lam := lam) (K := K) (C₀ := C₀) (M := M₀) (J := J) hS hN
    ⟨hC, by simpa using h0⟩ (fun i hi c hc => ⟨hc.1, ?_⟩) hJ (fun i hi J hJ n _ hc => ⟨?_, ?_⟩)
  · exact h.2
  · refine (weak_part le_rfl (her i hi) hc.2).trans ?_
    rw [← hadd]; exact le_self_add
  · exact mul_pos (by linarith) (lt_max_of_lt_right (mul_pos (by linarith) hK))
  · rw [← hadd]; exact hstep i hi J hJ _ _ hc.1 hc.2

/-- the levels with too large a probability of failure of the local match are few -/
theorem ev_bad {f : ℕ → ℕ → ℝ} {v : ℕ → ℝ} {p₁ : ℝ} (hp₁ : 0 < p₁) (hv : Tendsto v atTop atTop) (hf : ∀ n j, 0 ≤ f n j) (i : ℕ)
    (h : Tendsto (fun n => (∑ j ∈ Finset.Icc (bLo (v n) i) (bTop (v n) i), f n j) / v n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 5 * (Itr.badIn (Finset.Icc (bLo (v n) i) (bTop (v n) i)) {j | p₁ < f n j}).card ≤ (Finset.Icc (bLo (v n) i) (bTop (v n) i)).card := by
  have hb := bb_pos i
  filter_upwards [h.eventually (Iio_mem_nhds (show 0 < p₁ / 5 * (bb i / 4) by positivity)), hv.eventually (ev_band one_pos 0 i), hv.eventually (eventually_gt_atTop 0)] with n h1 h2 h3
  refine Itr.card_badIn_le _ hp₁ (fun j _ => hf n j) ?_
  have h4 := (div_lt_iff₀ h3).1 (show _ / v n < _ from h1)
  calc _ ≤ p₁ / 5 * (bb i / 4) * v n := h4.le
    _ = p₁ / 5 * (bb i / 4 * v n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2.card (by positivity)

section
variable [NeZero d]

/-- a sequence of cutoffs as in B8 -/
structure Sq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (W : World (d := d) P) (o : ℕ → Option (Mollifier d)) (ρ : ℕ → ℝ) (a : ℕ → Scale → ℝ) (v : ℕ → ℝ) (ψ : ℝ) (D : Distribution d → LSCMetric (Space d)) (Λ p₀ : ℝ) : Prop where
  lim : Tendsto v atTop atTop
  small : Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0)
  fam : ∀ n, W.Fam (o n) ψ (a n) D (ρ n) Λ p₀ (v n)

/-- eventually `v_n` is larger than any multiple of the first local depth -/
theorem ev_vk {ρ v : ℕ → ℝ} (hv : Tendsto v atTop atTop) (h : Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0)) {A : ℝ} (hA : 0 < A) : ∀ᶠ n in atTop, A * vk (ρ n) ≤ v n := by
  filter_upwards [h.eventually (Iio_mem_nhds (inv_pos.2 hA)), hv.eventually (eventually_gt_atTop 0)] with n h1 h2
  have h3 := (div_lt_iff₀ h2).1 (show _ / v n < _ from h1)
  calc A * vk (ρ n) ≤ A * (A⁻¹ * v n) := mul_le_mul_of_nonneg_left h3.le hA.le
    _ = v n := by rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]

/-- **Iteration.** The constants `B, …, p₁` (local match) and `g` (rate) are chosen before the sequence. -/
theorem core {Cd : ℝ → ℝ → Prop} (h6 : GB6b d Cd) (hd : 2 ≤ d) (k : Option (NoiseKernel d)) : ∃ p₂ : ℝ, 0 < p₂ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), Cd ψ q → IsLQGMetric ψ q D → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ (p₁ e ζ lam : ℝ) (M₀ : ℕ), 0 ≤ e → 0 ≤ ζ → StepP d k ψ q D Λ p₁ e ζ lam → ∃ B cap η ζ₀ p g : ℝ, 0 ≤ B ∧ 0 < cap ∧ 0 < η ∧ 0 < ζ₀ ∧ 0 < p ∧ 0 < g ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : ℕ → Option (Mollifier d)) (ρ : ℕ → ℝ) (a : ℕ → Scale → ℝ) (v : ℕ → ℝ), Sq W o ρ a v ψ D Λ (min p₁ p₂) →
        ∀ R M : ℝ, ∃ E : ℝ, 0 < E ∧ ∀ᶠ n in atTop, ∀ (K : ℝ) (N : ℕ) (S : Finset ℕ), 0 < K → S ⊆ Finset.range M₀ → S.card = N →
          ((∀ i ∈ S, ∃ J, Itr.Usable (Finset.Icc (bLo (v n) i) (bTop (v n) i)) {j | p < (P (W.badHyp (o n) ψ (a n) D (.lm cap η ζ₀) B (v n - j))).toReal} (kap ψ q (a n) (v n)) K J) →
            P {ω | ¬ GeoPart (W.M D ω) (W.T (o n) ψ (a n) (v n) ω) R M (Itr.itr e ζ lam K C₀ N) (era (v n) M₀)} ≤ ENNReal.ofReal (E * (2 : ℝ) ^ (-(g * v n)))) ∧
          ((∀ i ∈ S, ∃ J, Itr.Usable (Finset.Icc (bLo (v n) i) (bTop (v n) i)) {j | p < (P (W.badHyp (o n) ψ (a n) D (.lm cap η ζ₀) B (v n - j))).toReal} (fun j => (kap ψ q (a n) (v n) j)⁻¹) K J) →
            P {ω | ¬ GeoPart (W.T (o n) ψ (a n) (v n) ω) (W.M D ω) R M (Itr.itr e ζ lam K C₀ N) (era (v n) M₀)} ≤ ENNReal.ofReal (E * (2 : ℝ) ^ (-(g * v n)))) := by
  obtain ⟨p₂, hp₂, h6⟩ := h6 hd k
  refine ⟨p₂, hp₂, fun ψ q D hq hD Λ hΛ => ?_⟩
  obtain ⟨C₀, γ₆, hC₀, hγ₆, h6⟩ := h6 ψ q D hq hD Λ hΛ
  refine ⟨C₀, hC₀, fun p₁ e ζ lam M₀ he hζ hst => ?_⟩
  obtain ⟨B, cap, η, ζ₀, p, γ, v₁, hB, hcap, hη, hζ₀, hp, hγ, hv₁, hst⟩ := hst
  have hbM := bb_pos M₀
  refine ⟨B, cap, η, ζ₀, p, min γ γ₆ * bb M₀, hB, hcap, hη, hζ₀, hp, mul_pos (lt_min hγ hγ₆) hbM, ?_⟩
  intro Ω _ P _ W hW o ρ a v hs R M
  obtain ⟨C, m₁, hC, hst⟩ := hst R M
  obtain ⟨C₆, v₆, m₆, hC₆, hv₆, h6⟩ := h6 (max R 1) (max M 1) (le_max_right _ _) (lt_max_of_lt_right one_pos)
  set g := min γ γ₆ * bb M₀ with hg
  set E₁ : ℝ := C * (2 : ℝ) ^ γ + C₆ * (2 : ℝ) ^ γ₆ with hE₁
  have hE₁0 : 0 < E₁ := by positivity
  refine ⟨(M₀ + 1) * E₁, by positivity, ?_⟩
  have evb : ∀ᶠ n in atTop, ∀ i ∈ Finset.range M₀, BandOK (v n) (min η 1) m₁ i := (Finset.eventually_all _).2 fun i _ => hs.lim.eventually (ev_band (lt_min hη one_pos) m₁ i)
  filter_upwards [evb, hs.lim.eventually (eventually_ge_atTop (8 * (m₆ + 1) : ℝ)), ev_vk hs.lim hs.small (show 0 < 2 * v₁ by linarith), ev_vk hs.lim hs.small (show 0 < v₆ by linarith)] with n hb h8 hk1 hk6
  have hv0 : 0 ≤ v n := le_trans (by positivity) h8
  have hF := hs.fam n
  -- the start
  have hm8 : (⌊v n / 8⌋₊ : ℝ) ≤ v n / 8 := Nat.floor_le (by linarith)
  have hm8' : v n / 8 < (⌊v n / 8⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm6 : m₆ ≤ ⌊v n / 8⌋₊ := Nat.le_floor (by linarith)
  have h0 := h6 P W hW (o n) (ρ n) (a n) (v n) (hF.mono (by linarith) le_rfl (min_le_right _ _) le_rfl) hk6 ⌊v n / 8⌋₊ hm6 (by linarith)
  have hE : 0 ≤ E₁ * (2 : ℝ) ^ (-(g * v n)) := by positivity
  have hstart : ENNReal.ofReal (C₆ * (2 : ℝ) ^ (-(γ₆ * ⌊v n / 8⌋₊))) ≤ ENNReal.ofReal (E₁ * (2 : ℝ) ^ (-(g * v n))) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (2 : ℝ) ^ (-(γ₆ * ⌊v n / 8⌋₊)) ≤ (2 : ℝ) ^ γ₆ * (2 : ℝ) ^ (-(g * v n)) := by
      rw [← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have h2 : g ≤ γ₆ * (1 / 8) := mul_le_mul (min_le_right _ _) ((bb_le M₀).trans (by norm_num)) hbM.le hγ₆.le
      have h3 := mul_le_mul_of_nonneg_right h2 hv0
      have h4 := mul_le_mul_of_nonneg_left hm8'.le hγ₆.le
      linarith
    calc C₆ * (2 : ℝ) ^ (-(γ₆ * ⌊v n / 8⌋₊)) ≤ C₆ * ((2 : ℝ) ^ γ₆ * (2 : ℝ) ^ (-(g * v n))) := mul_le_mul_of_nonneg_left h1 hC₆.le
      _ = C₆ * (2 : ℝ) ^ γ₆ * (2 : ℝ) ^ (-(g * v n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hE₁]; linarith [show 0 ≤ C * (2 : ℝ) ^ γ by positivity]) (by positivity)
  have hrate : ∀ i < M₀, ENNReal.ofReal (C * (2 : ℝ) ^ (-(γ * bTop (v n) i))) ≤ ENNReal.ofReal (E₁ * (2 : ℝ) ^ (-(g * v n))) := fun i hi => by
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (hb i (Finset.mem_range.2 hi)).pow_le hv0 hγ.le (show g ≤ γ * bb i from mul_le_mul (min_le_left _ _) (bb_anti hi.le) hbM.le hγ.le)
    calc C * (2 : ℝ) ^ (-(γ * bTop (v n) i)) ≤ C * ((2 : ℝ) ^ γ * (2 : ℝ) ^ (-(g * v n))) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = C * (2 : ℝ) ^ γ * (2 : ℝ) ^ (-(g * v n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hE₁]; linarith [show 0 ≤ C₆ * (2 : ℝ) ^ γ₆ by positivity]) (by positivity)
  have her : ∀ i < M₀, era (v n) i ≤ era (v n) (i + 1) := fun i hi => (hb i (Finset.mem_range.2 hi)).err_mono (min_le_right _ _)
  have key : ∀ i < M₀, ∀ (κ : ℕ → ℝ) (K : ℝ) (J : Finset ℕ), Itr.Usable (Finset.Icc (bLo (v n) i) (bTop (v n) i)) {j | p < (P (W.badHyp (o n) ψ (a n) D (.lm cap η ζ₀) B (v n - j))).toReal} κ K J → ∀ (c : ℝ) (x : ℝ≥0∞), 0 < K → 0 < c → _ :=
    fun i hi κ K J hJ c x hK hc =>
      have hbi := hb i (Finset.mem_range.2 hi)
      hst P W hW (o n) (ρ n) (a n) (v n) (hF.mono (by linarith) le_rfl (min_le_left _ _) le_rfl) (bLo (v n) i) (bTop (v n) i) J hbi.top hbi.lo hbi.four (by linarith) (fun j hj => Finset.mem_Icc.1 (hJ.subset hj))
        (by have := hbi.card'; have := hJ.fifth; omega) (fun j hj => not_lt.1 (hJ.not_bad j hj)) K c (era (v n) i) x hK hc (era_nonneg _ _) (hbi.err.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (rad_pos _).le))
  intro K N S hK hS hN
  refine ⟨fun hJ => ?_, fun hJ => ?_⟩
  · rw [mul_assoc]
    exact iter_dir he hζ hK (by linarith) hE hS hN hJ her (geo_of_all (le_max_left _ _) (le_max_left _ _) (h0.1.trans hstart))
      fun i hi J hJ c x hc hx => ((key i hi _ K J hJ c x hK hc).1 hJ.ratio_le hx).trans (add_le_add le_rfl (hrate i hi))
  · rw [mul_assoc]
    exact iter_dir he hζ hK (by linarith) hE hS hN hJ her (geo_of_all (le_max_left _ _) (le_max_left _ _) (h0.2.trans hstart))
      fun i hi J hJ c x hc hx => ((key i hi _ K J hJ c x hK hc).2 hJ.ratio_le hx).trans (add_le_add le_rfl (hrate i hi))

end
end AlmostSureLFPP.Con
