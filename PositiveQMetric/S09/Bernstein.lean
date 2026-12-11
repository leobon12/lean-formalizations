import PositiveQMetric.S09.B_Inputs
import PositiveQMetric.S09.FineVariance
import PositiveQMetric.S09.DepthChoice
import PositiveQMetric.S09.TailAssembly
import PositiveQMetric.Lit.LSITail

/-!
# Proposition 9.3 (SV-09.20 → SV-09.23)

Blueprint steps SV-09.20–SV-09.23; paper Proposition 9.3, (9.8), (9.15),
PDF p. 36, text lines 1941–1967.

* `fineVarianceInput_of_blocks` turns the SV-09.20 theorem
  (`variance_coarseAverage_le_of_nearMin`) with the three (9.15)-shaped energy
  bounds (from SV-09.17, SV-09.18 and SV-09.12) into the named SV-09.20 export
  `S09FineVarianceInput` of `B_Inputs`.
* `ae_gaussian_tail_of_energy`, `ae_product_gaussian_tail_of_energy`: SV-09.22's
  countable Gaussian concentration with the almost-everywhere sectional
  Lipschitz bounds of the Lemma 6.1 inputs (`S06FullEnergyInput`,
  `S06CoarseEnergyInput`). The proofs are those of PR-SV-09-B's `B_22`
  (owned by that packet), restated here under new names because that module
  does not currently build; they reuse the proved `Lit` concentration.
* `network_bernstein` is (9.8) with all quantifiers: constants `C, c, κ₀` are
  fixed before `n, m, T, λ, t`; the two cutoff branches (`K ≤ n` via the coarse
  average and Chebyshev, `K > n` via the full field) and the small tails
  `0 ≤ t < 1` are covered by `exists_bernstein_constants_of_cutoff_estimates`
  (SV-09.23) after the numerical depth choice `exists_fixed_concentration_depths`
  (SV-09.21). No bound on `Rₙ` is used.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open scoped NNReal ENNReal

namespace PositiveQMetric

/-! ### SV-09.20 in the vocabulary of the named export -/

/-- **SV-09.20 → `S09FineVarianceInput`.** The coarse average on the independent
fine block coordinates satisfies the exact (9.15) export, once the three summed
squared coarse averages (core, relative arm, penalty) are bounded by the three
(9.15) terms uniformly in the near-minimizer error. -/
theorem fineVarianceInput_of_blocks
    {H Ω ι : Type*} [MeasurableSpace H] [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (μH : Measure H) [IsProbabilityMeasure μH] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z Z' : ∀ i, Ω → E i} (hZ : ∀ i, Measurable (Z i)) (hZ' : ∀ i, Measurable (Z' i))
    (hind : iIndep (LQGMetric.esCopySigma Z Z') P)
    (hlaw : ∀ i, P.map (Z' i) = P.map (Z i))
    {Y : H × (∀ i, E i) → ℝ} (hYm : Measurable Y)
    (hY : MemLp (fun q : H × Ω => Y (q.1, fun i => Z i q.2)) 2 (μH.prod P))
    (hsec : ∀ x, Integrable (fun h => Y (h, x)) μH)
    {Cn R s lam Cc Ca Cp a₁ a₂ C₁ C₂ C₃ : ℝ} {m K L : ℕ} (hCn : 0 < Cn)
    (hCc : 0 ≤ Cc) (hCa : 0 ≤ Ca) (hCp : 0 ≤ Cp)
    (hbounds : ∀ ε : ℝ, 0 < ε → ε ≤ 2 * Cn → ∃ a b c : ι → H × Ω → ℝ,
      (∀ S q, 0 ≤ a S q) ∧ (∀ S q, 0 ≤ b S q) ∧ (∀ S q, 0 ≤ c S q) ∧
      (∀ S ω, Integrable (fun h => a S (h, ω)) μH) ∧
      (∀ S ω, Integrable (fun h => b S (h, ω)) μH) ∧
      (∀ S ω, Integrable (fun h => c S (h, ω)) μH) ∧
      (∀ S h ω, max (Y (h, Function.update (fun j => Z j ω) S (Z' S ω)) -
        Y (h, fun j => Z j ω)) 0 ≤
          a S (h, ω) + b S (h, ω) + c S (h, ω) + Real.log (1 + ε / (2 * Cn))) ∧
      (∀ S, Integrable (fun ω => (∫ h, a S (h, ω) ∂μH) ^ 2) P) ∧
      (∀ S, Integrable (fun ω => (∫ h, b S (h, ω) ∂μH) ^ 2) P) ∧
      (∀ S, Integrable (fun ω => (∫ h, c S (h, ω) ∂μH) ^ 2) P) ∧
      (∑ S, ∫ ω, (∫ h, a S (h, ω) ∂μH) ^ 2 ∂P) ≤
        Cc * (R ^ 2 * Real.exp (C₁ * L - a₁ * K + C₂ * Real.sqrt K)) ∧
      (∑ S, ∫ ω, (∫ h, b S (h, ω) ∂μH) ^ 2 ∂P) ≤
        Ca * (R ^ 2 * Real.exp (-a₂ * L + C₃ * Real.sqrt K)) ∧
      (∑ S, ∫ ω, (∫ h, c S (h, ω) ∂μH) ^ 2 ∂P) ≤
        Cp * (lam ^ 2 * (2 : ℝ) ^ ((m : ℝ) - K) * ((K : ℝ) + s + L + 1) ^ 2)) :
    S09FineVarianceInput P (fun ω => coarseAverage μH Y (fun i => Z i ω))
      (∫ q, Y (q.1, fun i => Z i q.2) ∂(μH.prod P)) R s lam m K L
      (4 * (Cc + Ca + Cp)) a₁ a₂ C₁ C₂ C₃ := by
  obtain ⟨hgm, hgL, hmean, hvar⟩ := variance_coarseAverage_le_of_nearMin μH P hZ hZ' hind
    hlaw hYm hY hsec (A := Cc * (R ^ 2 * Real.exp (C₁ * L - a₁ * K + C₂ * Real.sqrt K)))
    (B := Ca * (R ^ 2 * Real.exp (-a₂ * L + C₃ * Real.sqrt K)))
    (C := Cp * (lam ^ 2 * (2 : ℝ) ^ ((m : ℝ) - K) * ((K : ℝ) + s + L + 1) ^ 2)) hCn hbounds
  refine ⟨hgm, hgL, hmean, hvar.trans ?_⟩
  set X₁ := R ^ 2 * Real.exp (C₁ * L - a₁ * K + C₂ * Real.sqrt K)
  set X₂ := R ^ 2 * Real.exp (-a₂ * L + C₃ * Real.sqrt K)
  set X₃ := lam ^ 2 * (2 : ℝ) ^ ((m : ℝ) - K) * ((K : ℝ) + s + L + 1) ^ 2
  have h₁ : 0 ≤ X₁ := by positivity
  have h₂ : 0 ≤ X₂ := by positivity
  have h₃ : 0 ≤ X₃ := by positivity
  have : Cc * X₁ + Ca * X₂ + Cp * X₃ ≤ (Cc + Ca + Cp) * (X₁ + X₂ + X₃) := by
    nlinarith [mul_nonneg hCc h₂, mul_nonneg hCc h₃, mul_nonneg hCa h₁, mul_nonneg hCa h₃,
      mul_nonneg hCp h₁, mul_nonneg hCp h₂]
  nlinarith

/-- Transport of the SV-09.20 export along a measure-preserving map. -/
theorem S09FineVarianceInput.pullback
    {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {μF : Measure F} {q : Ω → F} {g : F → ℝ}
    {mean R s lam C a₁ a₂ C₁ C₂ C₃ : ℝ} {m K L : ℕ}
    (h : S09FineVarianceInput μF g mean R s lam m K L C a₁ a₂ C₁ C₂ C₃)
    (hq : MeasurePreserving q P μF) :
    S09FineVarianceInput P (g ∘ q) mean R s lam m K L C a₁ a₂ C₁ C₂ C₃ := by
  obtain ⟨hgm, hg, hmean, hvar⟩ := h
  refine ⟨hgm.comp hq.measurable, hg.comp_measurePreserving hq, ?_, ?_⟩
  · calc
      _ = ∫ f, g f ∂Measure.map q P :=
        (integral_map_of_stronglyMeasurable hq.measurable hgm.stronglyMeasurable).symm
      _ = mean := by rw [hq.map_eq]; exact hmean
  · simpa only [Function.comp_def, hq.variance_fun_comp hgm.aemeasurable] using hvar

/-- Converse transport: the SV-09.20 export on a space carrying the fine law through a
measure-preserving map (e.g. the fine sample together with its independent copy,
`P = μF ⊗ μF`, `q = Prod.fst`) descends to the fine law itself. -/
theorem S09FineVarianceInput.of_pullback
    {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {μF : Measure F} {q : Ω → F} {g : F → ℝ}
    {mean R s lam C a₁ a₂ C₁ C₂ C₃ : ℝ} {m K L : ℕ}
    (hgm : Measurable g) (hq : MeasurePreserving q P μF)
    (h : S09FineVarianceInput P (g ∘ q) mean R s lam m K L C a₁ a₂ C₁ C₂ C₃) :
    S09FineVarianceInput μF g mean R s lam m K L C a₁ a₂ C₁ C₂ C₃ := by
  obtain ⟨_, hg, hmean, hvar⟩ := h
  refine ⟨hgm, ?_, ?_, ?_⟩
  · rw [← hq.map_eq]
    exact (memLp_map_measure_iff hgm.aestronglyMeasurable hq.measurable.aemeasurable).mpr hg
  · calc (∫ f, g f ∂μF) = ∫ f, g f ∂Measure.map q P := by rw [hq.map_eq]
      _ = ∫ ω, g (q ω) ∂P :=
        integral_map_of_stronglyMeasurable hq.measurable hgm.stronglyMeasurable
      _ = mean := hmean
  · have h := hq.variance_fun_comp hgm.aemeasurable
    simp only [Function.comp_def] at hvar
    rw [← h]
    exact hvar

/-! ### SV-09.22 with the almost-everywhere sectional energy of Lemma 6.1 -/

/-- Countable Gaussian concentration with an almost-everywhere sectional
Lipschitz constant whose square is at most `E` (enlarged first, so zero energy
is allowed). Same proof as PR-SV-09-B's `s09_gaussian_tail_of_energy`. -/
theorem ae_gaussian_tail_of_energy
    {Y : Coord → ℝ} (hYm : Measurable Y) (hYi : Integrable Y stdP)
    {L : ℝ≥0}
    (hLip : ∀ j : ℕ, ∀ᵐ y ∂stdP, LipschitzWith L
      (fun x : EuclideanSpace ℝ (Fin j) => Y (joinN j x.ofLp y)))
    {E v : ℝ} (hE : 0 < E) (henergy : (L : ℝ) ^ 2 ≤ E) (hv : 0 ≤ v) :
    stdP.real {ω | v < |Y ω - ∫ ω', Y ω' ∂stdP|} ≤
      2 * Real.exp (-v ^ 2 / (2 * E)) := by
  let L' : ℝ≥0 := ⟨Real.sqrt E, Real.sqrt_nonneg E⟩
  have hLL' : L ≤ L' := by
    change (L : ℝ) ≤ Real.sqrt E
    exact (Real.le_sqrt (NNReal.coe_nonneg L) hE.le).2 henergy
  have hLip' : ∀ j : ℕ, ∀ᵐ y ∂stdP, LipschitzWith L'
      (fun x : EuclideanSpace ℝ (Fin j) => Y (joinN j x.ofLp y)) := by
    intro j
    filter_upwards [hLip j] with y hy using hy.weaken hLL'
  have hmgf := Lit.countableGaussian_hasSubgaussianMGF hYm hYi hLip'
  have htail := Lit.measureReal_abs_ge_le_of_hasSubgaussianMGF hmgf hv
  have hL'sq : ((L' : ℝ≥0) : ℝ) ^ 2 = E := Real.sq_sqrt hE.le
  calc
    _ ≤ stdP.real {ω | v ≤ |Y ω - ∫ ω', Y ω' ∂stdP|} :=
      measureReal_mono (fun ω hω =>
        (show v < |Y ω - ∫ ω', Y ω' ∂stdP| from hω).le) (measure_ne_top _ _)
    _ ≤ _ := by simpa only [NNReal.coe_pow, hL'sq] using htail

/-- The conditional coarse version, integrated over the independent fine sample.
Same proof as PR-SV-09-B's `s09_product_gaussian_tail_of_energy`. -/
theorem ae_product_gaussian_tail_of_energy
    {F : Type*} [MeasurableSpace F] (μF : Measure F) [IsProbabilityMeasure μF]
    {Y : Coord × F → ℝ} (hYm : Measurable Y) (hYi : Integrable Y (stdP.prod μF))
    {L : ℝ≥0}
    (hLip : ∀ᵐ f ∂μF, ∀ j : ℕ, ∀ᵐ y ∂stdP, LipschitzWith L
      (fun x : EuclideanSpace ℝ (Fin j) => Y (joinN j x.ofLp y, f)))
    {E v : ℝ} (hE : 0 < E) (henergy : (L : ℝ) ^ 2 ≤ E) (hv : 0 ≤ v) :
    (stdP.prod μF) {ω | v < |Y ω - coarseAverage stdP Y ω.2|} ≤
      ENNReal.ofReal (2 * Real.exp (-v ^ 2 / (2 * E))) := by
  have hgm := measurable_coarseAverage stdP hYm
  have he : MeasurableSet {ω : Coord × F | v < |Y ω - coarseAverage stdP Y ω.2|} := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply, Function.comp_apply] using
      measurableSet_lt measurable_const ((hYm.sub (hgm.comp measurable_snd)).norm)
  rw [Measure.prod_apply_symm he]
  calc
    _ ≤ ∫⁻ _ : F, ENNReal.ofReal (2 * Real.exp (-v ^ 2 / (2 * E))) ∂μF := by
      apply lintegral_mono_ae
      filter_upwards [hLip, hYi.prod_left_ae] with f hf hfi
      have h := ae_gaussian_tail_of_energy
        (hYm.comp (measurable_id.prodMk measurable_const)) hfi hf hE henergy hv
      rw [← ENNReal.ofReal_toReal (measure_ne_top stdP _)]
      exact ENNReal.ofReal_le_ofReal h
    _ = _ := by simp

/-- The ceiling/energy comparison: `C(J+1+λ²) ≤ (C+1)(A+3)u` for `J ≤ Au+1`. -/
theorem ceil_energy_le {s lam t A C : ℝ} {J : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hC : 0 ≤ C)
    (hJ : (J : ℝ) ≤ A * (s + lam ^ 2 + t) + 1) :
    C * ((J : ℝ) + 1 + lam ^ 2) ≤ (C + 1) * (A + 3) * (s + lam ^ 2 + t) := by
  set u := s + lam ^ 2 + t
  have hu : 1 ≤ u := by nlinarith only [hs, ht, sq_nonneg lam]
  have hlamu : lam ^ 2 ≤ u := by linarith only [hs, ht]
  have hbase : (J : ℝ) + 1 + lam ^ 2 ≤ (A + 3) * u := by nlinarith only [hJ, hu, hlamu]
  have hpos : 0 ≤ (A + 3) * u := by nlinarith only [hJ, hu, hlamu, Nat.cast_nonneg (α := ℝ) J]
  calc
    _ ≤ C * ((A + 3) * u) := mul_le_mul_of_nonneg_left hbase hC
    _ ≤ (C + 1) * ((A + 3) * u) := mul_le_mul_of_nonneg_right (by linarith) hpos
    _ = _ := by ring

/-! ### Proposition 9.3 -/

/-- **Proposition 9.3, (9.8).** For the log network functional `Y n m T λ` on the
white-noise coordinates, with its independent coarse/fine realizations `split`
(SV-09.1), the Lemma 6.1 energies and the SV-09.20 export, there are `C, c, κ₀ > 0`
with `P(|Y − EY| > t) ≤ C exp(−c t²/(1 + log Rₙ + λ² + t))` for every `n ≥ m`,
`m ≤ κ₀(1 + log Rₙ)`, `λ ≥ 1`, target in the family and `t ≥ 0`. -/
theorem network_bernstein
    {F Target : Type*} [MeasurableSpace F]
    (μF : Measure F) [IsProbabilityMeasure μF]
    (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n)
    (InFamily : ℕ → Target → Prop)
    (Y : ℕ → ℕ → Target → ℝ → Coord → ℝ)
    (splitY : ℕ → ℕ → Target → ℝ → ℕ → Coord × F → ℝ)
    (split : ℕ → ℕ → Target → ℝ → ℕ → Coord → Coord × F)
    (Lfull : ℕ → ℕ → Target → ℝ → ℝ≥0)
    (Lcoarse : ℕ → ℕ → Target → ℝ → ℕ → ℝ≥0)
    {Cv a₁ a₂ C₁ C₂ C₃ CE : ℝ}
    (hCv : 0 ≤ Cv) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hCE : 0 ≤ CE)
    (C₀ L₀ : ℕ)
    (hYm : ∀ n m T lam, InFamily m T → 1 ≤ lam → m ≤ n → Measurable (Y n m T lam))
    (hYi : ∀ n m T lam, InFamily m T → 1 ≤ lam → m ≤ n → Integrable (Y n m T lam) stdP)
    (hsm : ∀ n m T lam K, InFamily m T → 1 ≤ lam → m ≤ n → m ≤ K → K ≤ n →
      Measurable (splitY n m T lam K))
    (hsi : ∀ n m T lam K, InFamily m T → 1 ≤ lam → m ≤ n → m ≤ K → K ≤ n →
      Integrable (splitY n m T lam K) (stdP.prod μF))
    (hsp : ∀ n m T lam K, InFamily m T → 1 ≤ lam → m ≤ n → m ≤ K → K ≤ n →
      MeasurePreserving (split n m T lam K) stdP (stdP.prod μF))
    (hrealize : ∀ n m T lam K, InFamily m T → 1 ≤ lam → m ≤ n → m ≤ K → K ≤ n →
      Y n m T lam =ᵐ[stdP] fun ω => splitY n m T lam K (split n m T lam K ω))
    (hfull : ∀ n m T lam, InFamily m T → 1 ≤ lam → m ≤ n →
      S06FullEnergyInput (Y n m T lam) (Lfull n m T lam) n lam CE)
    (hcoarse : ∀ n m T lam K, InFamily m T → 1 ≤ lam → m ≤ n → m ≤ K → K ≤ n →
      S06CoarseEnergyInput μF (splitY n m T lam K) (Lcoarse n m T lam K) K lam CE)
    (hvariance : ∀ n m T lam K L, InFamily m T → 1 ≤ lam → m ≤ n →
      m + C₀ ≤ K → K ≤ n → L₀ ≤ L →
      S09FineVarianceInput μF (coarseAverage stdP (splitY n m T lam K))
        (∫ ω, Y n m T lam ω ∂stdP) (R n) (1 + Real.log (R n)) lam m K L
        Cv a₁ a₂ C₁ C₂ C₃) :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (n m : ℕ) (T : Target) (lam : ℝ),
        InFamily m T → 1 ≤ lam → m ≤ n →
        (m : ℝ) ≤ κ₀ * (1 + Real.log (R n)) →
        ∀ t : ℝ, 0 ≤ t →
          stdP {ω | t < |Y n m T lam ω - ∫ ω', Y n m T lam ω' ∂stdP|} ≤
            ENNReal.ofReal (C * Real.exp
              (-c * t ^ 2 / (1 + Real.log (R n) + lam ^ 2 + t))) := by
  obtain ⟨A, B, Cv', cv, κ₀, hA, hB, hCv', hcv, hκ, hκhalf,
      _, _, _, hAC₀, _, hdepth⟩ :=
    exists_fixed_concentration_depths ha₁ ha₂ hC₁ hC₂ hC₃ hCv C₀ L₀
  set Cg : ℝ := 8 * (CE + 1) * (A + 3) with hCgdef
  have hCg : 0 < Cg := by positivity
  obtain ⟨C, b, hC, hb, hmain⟩ :=
    exists_bernstein_constants_of_cutoff_estimates (μ := stdP) hCg hCv'.le hcv
  refine ⟨C, b, κ₀, hC, hb, hκ, ?_⟩
  intro n m T lam hT hlam hmn hm t ht
  set s : ℝ := 1 + Real.log (R n) with hsdef
  have hs : 1 ≤ s := by have := Real.log_nonneg (hR n); linarith
  have key := hmain s lam A n (Y n m T lam) (hYi n m T lam hT hlam hmn) hA hs hlam
    ?_ ?_ t ht
  · simpa only [hsdef, add_assoc] using key
  · -- coarse branch: the pulled-back coarse average
    intro t ht₁ hKn
    set u : ℝ := s + lam ^ 2 + t with hu
    set K : ℕ := ⌈A * u⌉₊ with hK
    set L : ℕ := ⌈B * u⌉₊ with hL
    obtain ⟨hL₀, hKC₀, hdecay⟩ := hdepth s lam t n m hs hlam ht₁ hm
    have hmK : m ≤ K := le_trans (Nat.le_add_right m C₀) hKC₀
    have hq : MeasurePreserving (fun ω => (split n m T lam K ω).2) stdP μF :=
      measurePreserving_snd.comp (hsp n m T lam K hT hlam hmn hmK hKn)
    obtain ⟨hgm, hg, hmean, hvar⟩ :=
      (hvariance n m T lam K L hT hlam hmn hKC₀ hKn hL₀).pullback hq
    refine ⟨_, hg, hmean, ?_, ?_⟩
    · have hRexp : (R n) ^ 2 = Real.exp (2 * (s - 1)) := by
        have hRp : 0 < R n := lt_of_lt_of_le (by norm_num) (hR n)
        rw [hsdef, add_sub_cancel_left,
          show 2 * Real.log (R n) = Real.log (R n) + Real.log (R n) by ring,
          Real.exp_add, Real.exp_log hRp]
        ring
      rw [hRexp] at hvar
      exact hdecay _ hKn hvar
    · -- the conditional Gaussian tail, pulled back along `split`
      have hsp' := hsp n m T lam K hT hlam hmn hmK hKn
      have hupos : 0 < u := by nlinarith only [hs, ht₁, sq_nonneg lam]
      have hKle : (K : ℝ) ≤ A * u + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hE : 0 < (CE + 1) * (A + 3) * u := by positivity
      have hin := hcoarse n m T lam K hT hlam hmn hmK hKn
      have henergy := hin.2.trans (ceil_energy_le hs ht₁ hCE hKle)
      have htail := ae_product_gaussian_tail_of_energy μF (hsm n m T lam K hT hlam hmn hmK hKn)
        (hsi n m T lam K hT hlam hmn hmK hKn) hin.1 hE henergy (show 0 ≤ t / 2 by linarith)
      have hexponent : -(t / 2) ^ 2 / (2 * ((CE + 1) * (A + 3) * u)) =
          -(t ^ 2) / (Cg * u) := by rw [hCgdef]; field_simp; ring
      rw [hexponent] at htail
      have hgm' := measurable_coarseAverage stdP (hsm n m T lam K hT hlam hmn hmK hKn)
      have hset : MeasurableSet {z : Coord × F |
          t / 2 < |splitY n m T lam K z - coarseAverage stdP (splitY n m T lam K) z.2|} :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp
          ((hsm n m T lam K hT hlam hmn hmK hKn).sub (hgm'.comp measurable_snd)))
      have hpre : stdP {ω | t / 2 < |Y n m T lam ω -
            ((coarseAverage stdP (splitY n m T lam K)) ∘
              fun ω => (split n m T lam K ω).2) ω|} =
          (stdP.prod μF) {z | t / 2 <
            |splitY n m T lam K z - coarseAverage stdP (splitY n m T lam K) z.2|} := by
        rw [← hsp'.measure_preimage hset.nullMeasurableSet]
        apply measure_congr
        filter_upwards [hrealize n m T lam K hT hlam hmn hmK hKn] with ω hω
        change (t / 2 < |Y n m T lam ω - _|) = (t / 2 < |_ - _|)
        rw [hω]
        rfl
      have hreal := congrArg ENNReal.toReal hpre
      change stdP.real _ = (stdP.prod μF).real _ at hreal
      rw [hreal]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) htail
  · -- full branch
    intro t ht₁ hnK
    set u : ℝ := s + lam ^ 2 + t with hu
    have hupos : 0 < u := by nlinarith only [hs, ht₁, sq_nonneg lam]
    have hceil : (⌈A * u⌉₊ : ℝ) ≤ A * u + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hn : (n : ℝ) ≤ A * u + 1 :=
      (show (n : ℝ) ≤ (⌈A * u⌉₊ : ℝ) by exact_mod_cast hnK.le).trans hceil
    have hE : 0 < (CE + 1) * (A + 3) * u := by positivity
    have hin := hfull n m T lam hT hlam hmn
    have henergy := hin.2.trans (ceil_energy_le hs ht₁ hCE hn)
    have htail := ae_gaussian_tail_of_energy (hYm n m T lam hT hlam hmn)
      (hYi n m T lam hT hlam hmn) hin.1 hE henergy (show 0 ≤ t / 2 by linarith)
    have hexponent : -(t / 2) ^ 2 / (2 * ((CE + 1) * (A + 3) * u)) =
        -(t ^ 2) / (Cg * u) := by rw [hCgdef]; field_simp; ring
    rw [hexponent] at htail
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) htail
    intro ω hω
    change t / 2 < |Y n m T lam ω - ∫ ω', Y n m T lam ω' ∂stdP|
    change t < |Y n m T lam ω - ∫ ω', Y n m T lam ω' ∂stdP| at hω
    linarith

end PositiveQMetric

#print axioms PositiveQMetric.fineVarianceInput_of_blocks
#print axioms PositiveQMetric.S09FineVarianceInput.pullback
#print axioms PositiveQMetric.S09FineVarianceInput.of_pullback
#print axioms PositiveQMetric.ae_gaussian_tail_of_energy
#print axioms PositiveQMetric.ae_product_gaussian_tail_of_energy
#print axioms PositiveQMetric.network_bernstein
