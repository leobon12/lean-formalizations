import ChargeContinuity.D9Prob

/-!
# `StD9`, part 4: the data of one trial

* `trialEv_of`: from `StD7`(a), `StD8` in the field of the trial to `Skel.TrialEv` for the working field, deterministic.
* `exists_good`: `StD7`(a) and `StD8` together, with one constant for the finitely many frames.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.D9
variable {d : ℕ} [NeZero d]

theorem calEv_mono {M : ExtMetric (Space d)} {w : Space d → ℝ} {Pw E E' : ℝ} (h : CalEv M w Pw E) (hE : E ≤ E') : CalEv M w Pw E' where
  lower := (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg hE))).trans h.lower
  upper := h.upper.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hE))
  exists_opt := h.exists_opt
  width := fun γ u v h1 => (Real.exp_le_exp.2 (neg_le_neg hE)).trans (h.width γ u v h1)
  clear := fun γ u v h1 s hs => (Real.exp_le_exp.2 (neg_le_neg hE)).trans (h.clear γ u v h1 s hs)
  between := h.between

omit [NeZero d] in
theorem isCal_mono {b₁ b₁' : ℝ} {w : Space d → ℝ} {Pw p : ℝ} {η : PinDensity (Space d)} (h : IsCal b₁ w Pw p η) (hb : b₁' ≤ b₁) : IsCal b₁' w Pw p η := { h with lower := by linarith [h.lower] }

/-- the data of one trial, in the field `g` of the trial -/
def Good (D : ℝ → Distr d → LSCMetric (Space d)) (χ : ℝ → ℝ) (w : Space d → ℝ) (Pw : ℝ) (φ : PinDensity (Space d)) (δ u N : ℝ) (g : Distr d) : Prop :=
  CalEv (D u g).toExtMetric w Pw N ∧ ∀ γ p q, IsOpt (D u g).toExtMetric w Pw γ p q → ∀ z ∈ Icc p q, RegPt φ g (chg χ u) δ 0 N (γ z)

omit [NeZero d] in
/-- `unitS` in logarithms -/
theorem log_unitS (η : PinDensity (Space d)) (χ : ℝ → ℝ) (t : ℝ) (g : Distr d) (o : Space d) (k : ℕ) : Real.log (unitS η χ t g o (msh k)) = -(χ t * (k * Real.log 2)) + t * pinM η g o (msh k) := by
  have hr := msh_pos k
  rw [unitS, Real.log_mul (Real.rpow_pos_of_pos hr _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_rpow hr, msh, Real.log_pow, Real.log_inv]
  ring

/-- **One trial, deterministic.** `m` the pin, `N` the size of the data in the field of the trial, `F` the common bound. -/
theorem trialEv_of {D : ℝ → Distr d → LSCMetric (Space d)} {χ : ℝ → ℝ} {w : Space d → ℝ} {Pw : ℝ} {η φ : PinDensity (Space d)} {g : Distr d} {O : Space d ≃ₗᵢ[ℝ] Space d} {o : Space d} {k : ℕ} {u s t δ N M Λ b Q F : ℝ}
    (h : Good D χ w Pw (rotP O φ) δ u N (pinF η (rotF O g) o (msh k))) (hN : 0 ≤ N) (hm : |pinM η (rotF O g) o (msh k)| ≤ M) (hu : |u| ≤ b) (hχ : |χ u| ≤ Λ) (hQ : |chg χ u - δ| ≤ Q)
    (hs : |chg χ u - chg χ s| ≤ δ / 2) (ht : |chg χ u - chg χ t| ≤ δ / 2) (hF1 : Real.exp (Λ * k + b * M) ≤ F) (hF2 : Real.exp N ≤ F) (hF3 : k + N ≤ F) (hF4 : Q * k + M ≤ F) :
    TrialEv D χ w Pw η φ g O o (msh k) u s t (δ / 2) F := by
  have hF : 0 < F := (Real.exp_pos _).trans_le hF2
  have hFN : 1 / F ≤ Real.exp (-N) := by rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) hF2
  obtain ⟨h1, h2⟩ := h
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hU := unitS_pos η χ u (rotF O g) o (msh_pos k)
  have hlog : |Real.log (unitS η χ u (rotF O g) o (msh k))| ≤ Λ * k + b * M := by
    rw [log_unitS]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ k * Real.log 2)]
      exact mul_le_mul hχ (by nlinarith) (by positivity) ((abs_nonneg _).trans hχ)
    · rw [abs_mul]; exact mul_le_mul hu hm (abs_nonneg _) ((abs_nonneg _).trans hu)
  obtain ⟨h3, h4⟩ := abs_le.1 hlog
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, h1.exists_opt, fun γ p q hγ => ⟨hFN.trans (h1.width γ p q hγ), fun z hz => ⟨hFN.trans (h1.clear γ p q hγ z hz), ?_, ?_⟩⟩⟩
  · refine le_trans ?_ ((Real.le_log_iff_exp_le hU).1 h3)
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) hF1
  · exact ((Real.log_le_iff_le_exp hU).1 h4).trans hF1
  · exact (ENNReal.ofReal_le_ofReal hFN).trans h1.lower
  · exact h1.upper.trans (ENNReal.ofReal_le_ofReal hF2)
  · exact regPt_trial (h2 γ p q hγ z hz) hN hm hQ (by linarith [(abs_le.1 hs).2]) hF3 hF4
  · exact regPt_trial (h2 γ p q hγ z hz) hN hm hQ (by linarith [(abs_le.1 ht).2]) hF3 hF4

/-- `StD7` and `StD8` for the field pinned by `η`, with one constant for the finitely many frames -/
theorem exists_good {K : NoiseKernel d} {D : ℝ → Distr d → LSCMetric (Space d)} {χ : ℝ → ℝ} {w : Space d → ℝ} {Pw δ a b C₇ c₇ : ℝ} {η φ : PinDensity (Space d)} (hC₇ : 0 < C₇) (hc₇ : 0 < c₇)
    (h7 : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ t ∈ Icc a b, ∀ N : ℝ, 1 ≤ N → Off P (C₇ * Real.exp (-(c₇ * N))) fun ω => CalEv (D t (nf S (.pin η) ω)).toExtMetric w Pw (C₇ * N))
    (h8 : ∀ φ : PinDensity (Space d), ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ t ∈ Icc a b, ∀ N : ℝ, 1 ≤ N →
      Off P (C * Real.exp (-(c * N))) fun ω => ∀ γ u v, IsOpt (D t (nf S (.pin η) ω)).toExtMetric w Pw γ u v → ∀ s ∈ Icc u v, RegPt φ (nf S (.pin η) ω) (chg χ t) δ 0 (C * N) (γ s))
    (𝒪 : Finset (Space d ≃ₗᵢ[ℝ] Space d)) : ∃ C : ℝ, 1 ≤ C ∧ ∀ O ∈ 𝒪, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ t ∈ Icc a b, ∀ N : ℝ, 1 ≤ N →
      Off P (C * Real.exp (-(N / C))) fun ω => Good D χ w Pw (rotP O φ) δ t (C * N) (nf S (.pin η) ω) := by
  have hexp : ∀ {C C' c N : ℝ}, 0 < C → C ≤ C' → 1 / C' ≤ c → 0 ≤ N → C * Real.exp (-(c * N)) ≤ C' * Real.exp (-(N / C')) := fun {C C' c N} h0 h1 h2 h3 => by
    refine mul_le_mul h1 (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le (h0.le.trans h1)
    calc N / C' = 1 / C' * N := by ring
      _ ≤ c * N := by gcongr
  obtain ⟨C, hC, h⟩ := exists_uniform 𝒪 (Q := fun O C => 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ t ∈ Icc a b, ∀ N : ℝ, 1 ≤ N →
      Off P (C * Real.exp (-(N / C))) fun ω => Good D χ w Pw (rotP O φ) δ t (C * N) (nf S (.pin η) ω))
    (fun O C C' hCC h => ⟨h.1.trans_le hCC, fun {Ω _ P} S t ht N hN => by
      have hN0 : 0 ≤ N := by linarith
      have h1 : C * N ≤ C' * N := by gcongr
      refine ((h.2 S t ht N hN).le ?_).mono fun ω h2 => ⟨calEv_mono h2.1 h1, fun γ p q hγ z hz => (h2.2 γ p q hγ z hz).mono le_rfl le_rfl h1⟩
      have h3 := hexp (N := N) h.1 hCC (one_div_le_one_div_of_le h.1 hCC) hN0
      rwa [one_div_mul_eq_div] at h3⟩)
    fun O _ => by
      obtain ⟨C₈, c₈, hC₈, hc₈, h8⟩ := h8 (rotP O φ)
      have hx1 : 0 < 1 / c₇ := by positivity
      have hx2 : 0 < 1 / c₈ := by positivity
      refine ⟨C₇ + C₈ + 1 / c₇ + 1 / c₈, by positivity, fun {Ω _ P} S t ht N hN => ?_⟩
      have hN0 : 0 ≤ N := by linarith
      set C' := C₇ + C₈ + 1 / c₇ + 1 / c₈ with hC'
      have hC'0 : 0 < C' := by positivity
      have hc : ∀ c : ℝ, 0 < c → 1 / c ≤ C' → 1 / C' ≤ c := fun c h0 h1 => by rw [div_le_iff₀ hC'0]; rw [div_le_iff₀ h0] at h1; linarith
      have a1 : C₇ * N ≤ C' * N := by gcongr; linarith
      have a2 : C₈ * N ≤ C' * N := by gcongr; linarith
      have e0 : C' * Real.exp (-(N / C')) = (C₇ + 1 / c₇ + 1 / c₈) * Real.exp (-(N / C')) + C₈ * Real.exp (-(N / C')) := by rw [hC']; ring
      have h1 : N / C' ≤ c₇ * N := by rw [← one_div_mul_eq_div]; gcongr; exact hc _ hc₇ (by linarith)
      have h2 : N / C' ≤ c₈ * N := by rw [← one_div_mul_eq_div]; gcongr; exact hc _ hc₈ (by linarith)
      have h3 : C₇ * Real.exp (-(c₇ * N)) + C₈ * Real.exp (-(c₈ * N)) ≤ C' * Real.exp (-(N / C')) := by
        rw [e0]
        have h4 : C₇ * Real.exp (-(c₇ * N)) ≤ (C₇ + 1 / c₇ + 1 / c₈) * Real.exp (-(N / C')) := by gcongr; linarith
        have h5 : C₈ * Real.exp (-(c₈ * N)) ≤ C₈ * Real.exp (-(N / C')) := by gcongr
        exact add_le_add h4 h5
      exact (((h7 S t ht N hN).and (h8 S t ht N hN) (by positivity) (by positivity)).le h3).mono fun ω h => ⟨calEv_mono h.1 a1, fun γ p q hγ z hz => (h.2 γ p q hγ z hz).mono le_rfl le_rfl a2⟩
  exact ⟨C, hC, fun O hO => (h O hO).2⟩

end ChargeContinuity.D9
