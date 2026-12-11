import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# SV-10.12: deterministic endpoint moments at every real cutoff

Paper Theorem 11.1(3) and (11.2), text lines 2088–2092, with the real-cutoff
part of its proof (2105–2121), PDF p. 39; blueprint step SV-10.12.

For `t = n+θ` the exact split (2.10) at coarse depth `θ` bounds the actual
internal distance pointwise by `e^{ξ sup G_θ}` times the fine distance between
the `2^θ`-dilated endpoints in the dilated domain, whose law is that of `D_n`
on a dilated deterministic point geometry. Normalizing by `b_t` and using
`B_n ≤ K_b b_t` (SV-10.8 with SV-10.10), the normalized distance is at most
`K_b W Z^f` with `W = e^{ξ sup G_θ}` and `Z^f = D^f/B_n`. One Cauchy–Schwarz
step separates `W` (uniform exponential moments, Lemma 2.5) from `Z^f`, whose
moments are the integer estimates: (7.4) at order `4p` over compact families
(uniform `2p` moments in `b_t` units) and (7.7) at order `2p` for nearby
deterministic endpoints (the Hölder bound (11.2) with exponent `β/2`). No
independence and no simultaneous selected-point assertion is used; the
endpoints are deterministic throughout. The Euclidean separation of the dilated
endpoints is at most `2‖x-y‖`, which is absorbed into the constant.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PositiveQMetric

/-- Cauchy–Schwarz for a pointwise product bound, in extended form:
`E Z^p ≤ (E W^{2p})^{1/2} (E F^{2p})^{1/2}` when `Z ≤ W F`. -/
theorem s10_split_lintegral_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Z W F : Ω → ℝ≥0∞} (hW : AEMeasurable W μ) (hF : AEMeasurable F μ)
    (hZ : ∀ ω, Z ω ≤ W ω * F ω) {p : ℝ} (hp : 0 < p) :
    (∫⁻ ω, Z ω ^ p ∂μ) ≤
      (∫⁻ ω, W ω ^ (2 * p) ∂μ) ^ (1 / (2 : ℝ)) * (∫⁻ ω, F ω ^ (2 * p) ∂μ) ^ (1 / (2 : ℝ)) := by
  have hpt : ∀ ω, Z ω ^ p ≤ (W ω ^ p) * (F ω ^ p) := fun ω => by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    exact ENNReal.rpow_le_rpow (hZ ω) hp.le
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hW.pow_const p) (hF.pow_const p)
  have e1 : ∀ G : Ω → ℝ≥0∞, (fun ω => (G ω ^ p) ^ (2 : ℝ)) = fun ω => G ω ^ (2 * p) := by
    intro G; ext ω; rw [← ENNReal.rpow_mul]; ring_nf
  calc (∫⁻ ω, Z ω ^ p ∂μ) ≤ ∫⁻ ω, (fun ω => W ω ^ p) ω * (fun ω => F ω ^ p) ω ∂μ :=
        lintegral_mono hpt
    _ ≤ _ := by
        refine hH.trans (le_of_eq ?_)
        rw [e1 W, e1 F]

/-- **SV-10.12** (Theorem 11.1(3), (11.2)) at every real cutoff. Index `g`
runs over the deterministic endpoint pairs of a compact buffered family; `Z t g`
is the actual internal distance at cutoff `t` divided by `b_t`. Hypotheses:
`hsplit` — the pointwise split bound `Z_{n+θ} ≤ K_b W Z^f` ((2.10), LFPP
scaling, `B_n ≤ K_b b_{n+θ}`); `hW` — uniform exponential moments of the
bounded-depth coarse supremum (Lemma 2.5); `hmom4` — (7.4) at order `4p`;
`hbridge` — (7.7) at order `2p` for the dilated endpoints, whose separation is
`sep g`. Conclusions: uniform `2p` moments, and the Hölder bound
`E Z^p ≤ C sep^{β/2}`, for all real `t ≥ 0`. -/
theorem s10_real_endpoint_moments {Ω Γ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : ℝ → Γ → Ω → ℝ≥0∞) (W : ℕ → ℝ → Ω → ℝ≥0∞) (Zf : ℕ → ℝ → Γ → Ω → ℝ≥0∞)
    (hWm : ∀ n θ, AEMeasurable (W n θ) μ) (hZfm : ∀ n θ g, AEMeasurable (Zf n θ g) μ)
    {Kb : ℝ} (hKb : 0 ≤ Kb)
    (hsplit : ∀ (n : ℕ) (θ : ℝ) (g : Γ) (ω : Ω), 0 ≤ θ → θ < 1 →
      Z ((n : ℝ) + θ) g ω ≤ ENNReal.ofReal Kb * W n θ ω * Zf n θ g ω)
    {p Kw Kf M β : ℝ} (hp : 0 < p) (sep : Γ → ℝ)
    (hW : ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ < 1 →
      (∫⁻ ω, W n θ ω ^ (2 * p) ∂μ) ≤ ENNReal.ofReal Kw ∧
      (∫⁻ ω, W n θ ω ^ (2 * (2 * p)) ∂μ) ≤ ENNReal.ofReal Kw)
    (hmom4 : ∀ (n : ℕ) (θ : ℝ) (g : Γ), 0 ≤ θ → θ < 1 →
      (∫⁻ ω, Zf n θ g ω ^ (2 * (2 * p)) ∂μ) ≤ ENNReal.ofReal Kf)
    (hbridge : ∀ (n : ℕ) (θ : ℝ) (g : Γ), 0 ≤ θ → θ < 1 →
      (∫⁻ ω, Zf n θ g ω ^ (2 * p) ∂μ) ≤ ENNReal.ofReal (M * sep g ^ β)) :
    (∀ t : ℝ, 0 ≤ t → ∀ g : Γ, (∫⁻ ω, Z t g ω ^ (2 * p) ∂μ) ≤
      ENNReal.ofReal (Kb ^ (2 * p)) * ENNReal.ofReal Kw ^ (1 / (2 : ℝ)) *
        ENNReal.ofReal Kf ^ (1 / (2 : ℝ))) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ g : Γ, (∫⁻ ω, Z t g ω ^ p ∂μ) ≤
      ENNReal.ofReal (Kb ^ p) * ENNReal.ofReal Kw ^ (1 / (2 : ℝ)) *
        ENNReal.ofReal (M * sep g ^ β) ^ (1 / (2 : ℝ))) := by
  have key : ∀ (r : ℝ), 0 < r → ∀ t : ℝ, 0 ≤ t → ∀ g : Γ,
      (∫⁻ ω, Z t g ω ^ r ∂μ) ≤ ENNReal.ofReal (Kb ^ r) *
        ((∫⁻ ω, W ⌊t⌋₊ (t - ⌊t⌋₊) ω ^ (2 * r) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫⁻ ω, Zf ⌊t⌋₊ (t - ⌊t⌋₊) g ω ^ (2 * r) ∂μ) ^ (1 / (2 : ℝ))) := by
    intro r hr t ht g
    set n := ⌊t⌋₊
    set θ := t - n with hθ
    have hθ0 : 0 ≤ θ := by rw [hθ]; linarith [Nat.floor_le ht]
    have hθ1 : θ < 1 := by rw [hθ]; linarith [Nat.lt_floor_add_one t]
    have ht' : (n : ℝ) + θ = t := by rw [hθ]; ring
    have hpt : ∀ ω, Z t g ω ≤ W n θ ω * (ENNReal.ofReal Kb * Zf n θ g ω) := by
      intro ω
      have h := hsplit n θ g ω hθ0 hθ1
      rw [ht'] at h
      calc Z t g ω ≤ ENNReal.ofReal Kb * W n θ ω * Zf n θ g ω := h
        _ = _ := by ring
    have hcs := s10_split_lintegral_moment μ (hWm n θ) ((hZfm n θ g).const_mul _) hpt hr
    refine hcs.trans (le_of_eq ?_)
    have e : (fun ω => (ENNReal.ofReal Kb * Zf n θ g ω) ^ (2 * r)) =
        fun ω => ENNReal.ofReal (Kb ^ (2 * r)) * Zf n θ g ω ^ (2 * r) := by
      ext ω
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_nonneg hKb
        (by positivity)]
    rw [e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul hKb]
    rw [show 2 * r * (1 / 2) = r by ring]
    ring
  refine ⟨fun t ht g => ?_, fun t ht g => ?_⟩
  · have hθ0 : 0 ≤ t - ⌊t⌋₊ := by linarith [Nat.floor_le ht]
    have hθ1 : t - ⌊t⌋₊ < 1 := by linarith [Nat.lt_floor_add_one t]
    refine (key (2 * p) (by positivity) t ht g).trans ?_
    rw [mul_assoc]
    gcongr
    · exact (hW _ _ hθ0 hθ1).2
    · exact hmom4 _ _ g hθ0 hθ1
  · have hθ0 : 0 ≤ t - ⌊t⌋₊ := by linarith [Nat.floor_le ht]
    have hθ1 : t - ⌊t⌋₊ < 1 := by linarith [Nat.lt_floor_add_one t]
    refine (key p hp t ht g).trans ?_
    rw [mul_assoc]
    gcongr
    · exact (hW _ _ hθ0 hθ1).1
    · exact hbridge _ _ g hθ0 hθ1

end PositiveQMetric

#print axioms PositiveQMetric.s10_split_lintegral_moment
#print axioms PositiveQMetric.s10_real_endpoint_moments
