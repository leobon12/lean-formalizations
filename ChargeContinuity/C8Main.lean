import ChargeContinuity.C8Step
import ChargeContinuity.C8Num

/-!
# The mean of `g` is small, and the graph

`main_m : Skel.StC8m d`, `main : Skel.StC8 d`, from the statements of `StC1n`, `StC1`, `StC2`, `StC4`, `StC6a`, `StC6b`, `StC7` (explicit hypotheses).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace ChargeContinuity.C8
open Skel Skel.Sec3 NonposCharge NonposCharge.Proofs NonposCharge.Proofs.Mean

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- finitely many elements of the basis lie in one `𝓗_L` -/
theorem exists_level {b : ℕ → WhiteNoiseIndex d} (hb : ∀ i, ∃ L, BandL L (b i)) (N : ℕ) : ∃ L, ∀ i : Fin N, BandL L (fb b N i) := by
  choose l hl using hb
  exact ⟨Finset.univ.sup fun i : Fin N => l i, fun i => bandL_mono (Finset.le_sup (f := fun i : Fin N => l i) (Finset.mem_univ i)) (hl i)⟩

/-- **The inequality for an event of the noise**: `E g ≤ c + Cλ√(log(e/p)) + √(U/p)`, if `ḡ ≤ c` with probability `p > 0`. -/
theorem event_step (hN : StC1n d) (h1 : StC1 d) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ (K : NoiseKernel d) (χ pw : ℝ) (Q : Par d), 0 < Q.t → IsMetricAssignment K Q.t χ Q.D → IsBdyWeight (V3 d) Q.w pw (Pl3 d) → 1 ≤ Q.lam → 1 ≤ Q.cap →
    ∀ C₆ : ℝ, 0 < C₆ → Grad6 K Q C₆ → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ν : St d → Measure (Space d)), Measurable ν → (∀ x, ν x univ ≤ 1) → (∀ x, ν x (V3c d)ᶜ = 0) →
      (∀ᵐ x ∂(P.map (stX S)), (Q.g x < Q.cap → Q.IsLim x (ν x)) ∧ (Q.g x = Q.cap → ν x = 0)) → ∀ U : ℝ, 0 ≤ U →
      (∀ L : ℕ, ∫⁻ q : ℝ × Space d, hypInt ((tru d Q.m).prod (P.map (stX S))) (fun p => Mden K Q.t L p.1 (ν p.2) q) ≤ ENNReal.ofReal U) →
      ∀ c p : ℝ, 0 < p → ENNReal.ofReal p ≤ P {ω | Q.gbar (stX S ω) ≤ c} → ∃ p' : ℝ, p ≤ p' ∧
        ∫ ω, Q.g (stX S ω) ∂P ≤ c + C * (C₆ * Q.lam) * √(Real.log (Real.exp 1 / p')) + √(U / p') := by
  obtain ⟨C, hC, hfin⟩ := finite_step hN h1 hd
  refine ⟨C, hC, fun K χ pw Q ht hA hw hl hcap C₆ hC₆ h6 {Ω _ P} S ν hν hν1 hνV hνl U hU0 hU c p hp hpE => ?_⟩
  have := S.whiteNoise.isProbabilityMeasure
  have := isProb_stX S
  have hl0 : 0 ≤ Q.lam := zero_le_one.trans hl
  have hX := measurable_stX S
  obtain ⟨-, hm2, -⟩ := h1 hd K χ pw Q ht hA hw hl S
  have hgB : ∀ x, |Q.gbar x| ≤ Q.cap := fun x => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const Q.cap) (ae_of_all _ fun v => ?_)).trans (by simp)
    have h2 := Q.log_two_le_g hl0 (Real.log_two_lt_d9.le.trans (by linarith)) (shSt v x)
    rw [Real.norm_of_nonneg ((Real.log_pos one_lt_two).le.trans h2)]; exact Q.g_le_cap hl0 _
  have hgm : AEMeasurable Q.gbar (P.map (stX S)) := (hm2.aestronglyMeasurable.prod_swap.integral_prod_right').aemeasurable
  obtain ⟨g', hg'm, hg'B, hg'⟩ := exists_clip hgm hgB
  have hae : ∀ᵐ ω ∂P, Q.gbar (stX S ω) = g' (stX S ω) := ae_of_ae_map hX.aemeasurable hg'
  -- the low event as an event of the noise
  obtain ⟨F, hF, hEF⟩ := (hN K S).2.2.1 {x | g' x ≤ c} (measurableSet_le hg'm measurable_const)
  have hE : MeasurableSet (stX S ⁻¹' {x | g' x ≤ c}) := hX (measurableSet_le hg'm measurable_const)
  have hPF : ENNReal.ofReal p ≤ P F := by
    rw [← measure_congr hEF]
    refine hpE.trans (measure_mono_ae ?_)
    filter_upwards [hae] with ω hω h
    change g' (stX S ω) ≤ c
    rw [← hω]; exact h
  have hpp : p ≤ (P F).toReal := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hPF
  have hp0 : 0 < (P F).toReal := hp.trans_le hpp
  refine ⟨(P F).toReal, hpp, ?_⟩
  obtain ⟨b, hbo, hbs, hbL⟩ := exists_basis d
  obtain ⟨φ, hφ, hφ1, hφp, hφF⟩ := approx_event hbs S.whiteNoise hF
  have h2 := event_limit P hF.1 (hg'm.comp hX) (fun ω => hg'B _) (φ := fun N ω => φ N (xi S.W (fb b N) ω)) (fun N => (hφ N).comp (measurable_xi S.whiteNoise _)) (fun N ω => hφ1 N _) hφF
  have h3 : ∀ N, ∫ ω, Q.g (stX S ω) ∂P ≤ 1 / (P F).toReal * ∫ ω, (g' ∘ stX S) ω * φ N (xi S.W (fb b N) ω) ∂P + C * (C₆ * Q.lam) * √(Real.log (Real.exp 1 / (P F).toReal)) + √(U / (P F).toReal) := fun N => by
    obtain ⟨L, hL⟩ := exists_level hbL N
    have h4 := hfin K χ pw Q ht hA hw hl hcap C₆ hC₆ h6 S ν hν hν1 hνV hνl U hU0 hU (e := fb b N) (hbo.comp _ Fin.val_injective) hL (hφ N) (hφ1 N) (hφp N) hp0
    rwa [integral_congr_ae (hae.mono fun ω hω => show Q.gbar (stX S ω) * φ N (xi S.W (fb b N) ω) = (g' ∘ stX S) ω * φ N (xi S.W (fb b N) ω) by rw [hω]; rfl)] at h4
  refine (ge_of_tendsto' (((h2.const_mul _).add_const _).add_const _) h3).trans ?_
  have h5 : ∫ ω in F, (g' ∘ stX S) ω ∂P ≤ c * (P F).toReal := by
    rw [← setIntegral_congr_set hEF, ← measure_congr hEF]
    refine (setIntegral_mono_on (Integrable.of_bound (hg'm.comp hX).aestronglyMeasurable _ (ae_of_all _ fun ω => hg'B _)).integrableOn (integrable_const c).integrableOn hE fun ω hω => hω).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
  have h6 : 1 / (P F).toReal * ∫ ω in F, (g' ∘ stX S) ω ∂P ≤ c := by
    rw [one_div, inv_mul_le_iff₀ hp0, mul_comm]; exact h5
  linarith

/-- **`StC8`, the mean**, from the statements `StC1n` to `StC7` -/
theorem main_m (h1n : StC1n d) (h1 : StC1 d) (h2 : StC2 d) (h4 : StC4 d) (h6a : StC6a d) (h6b : StC6b d) (h7 : StC7 d) : StC8m d := by
  intro hd K
  obtain ⟨p2, hp2, h2⟩ := h2 hd K
  obtain ⟨p4, hp4, hen⟩ := SkelC.energy_of h4 h6b h7 hd K
  obtain ⟨C₆, hC₆, h6⟩ := h6a hd K
  obtain ⟨CF, hCF, hstep⟩ := event_step h1n h1 hd
  refine ⟨min p2 p4, lt_min hp2 hp4, fun Y hY hp0 hp1 => ?_⟩
  obtain ⟨C₁, C₂, hC₁, hC₂, h2⟩ := h2 Y hY (hp0.trans (min_le_left _ _)) (hp1.trans (min_le_left _ _))
  obtain ⟨CE, hCE, hen⟩ := hen Y hY (hp0.trans (min_le_right _ _)) (hp1.trans (min_le_right _ _))
  refine ⟨C₂ / 2 + 1, C₁ + CF * C₆ * √(1 + C₂) + √(2 * CE), by positivity, by positivity, fun ε hε => ?_⟩
  obtain ⟨m₀, h2⟩ := h2 ε hε
  refine ⟨max 2 m₀, le_max_left _ _, fun m hm => ⟨max 1 ((m * Real.exp ((C₂ / 2 + 1) * m)) ^ 2), le_max_left _ _, fun t ht R hR hup hSR => ?_⟩⟩
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hS1 : 1 ≤ Real.log R := (le_max_left _ _).trans hSR
  have hl : 1 ≤ Real.exp ((C₂ / 2 + 1) * m) * √(Real.log R) := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (Real.one_le_sqrt.2 hS1)
  have hlm := lam_mul_le (S := Real.log R) (m := m) ((le_max_right _ _).trans hSR)
  have hnum := fun p (hp : Real.exp (-(C₂ * m)) ≤ p) => num_bound (ε := ε) hC₁.le hC₂.le hCE.le (mul_pos hCF hC₆).le (by linarith : (1 : ℝ) ≤ m) hS1 hp
  set lam := Real.exp ((C₂ / 2 + 1) * m) * √(Real.log R) with hlam
  obtain ⟨T, hT, h2⟩ := h2 m ((le_max_right _ _).trans hm) t ht lam hl
  refine ⟨T, hT, fun {Ω _ P} S => ?_⟩
  have ht0 := hY.a_pos.trans_le ht.1
  obtain ⟨ν, hν, hν1, hνV, hνl, hU⟩ := hen t ht R hR hup m lam hm2 hl hlm T hT S
  have hcap : 1 ≤ (Y.par t lam m T).cap := by
    change 1 ≤ lam * m / 2
    nlinarith
  obtain ⟨p', hp', h⟩ := hstep K (Y.χ t) Y.pw (Y.par t lam m T) ht0 (hY.fam t ht0) hY.weight hl hcap C₆ hC₆ (fun S => h6 (Y.χ t) Y.pw (Y.par t lam m T) ht0 (hY.fam t ht0) hY.weight hl S)
    S ν hν hν1 hνV hνl (CE * (Real.log R + 1)) (by positivity) hU (lam * ε * m + C₁) (Real.exp (-(C₂ * m))) (Real.exp_pos _) (h2 S)
  refine h.trans ((le_of_eq ?_).trans (hnum p' hp'))
  change _ + CF * (C₆ * lam) * _ + _ = _
  ring

/-- **`StC8`, the graph**, from the statements `StC1n` to `StC7` -/
theorem main (h1n : StC1n d) (h1 : StC1 d) (h2 : StC2 d) (h4 : StC4 d) (h6a : StC6a d) (h6b : StC6b d) (h7 : StC7 d) : StC8 d :=
  SkelC.c8_of h1 (main_m h1n h1 h2 h4 h6a h6b h7)

end ChargeContinuity.C8
