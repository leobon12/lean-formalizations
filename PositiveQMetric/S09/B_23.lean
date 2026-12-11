import PositiveQMetric.S09.B_Inputs
import PositiveQMetric.S09.B_22
import PositiveQMetric.S09.DepthChoice
import Mathlib.Tactic

/-!
# SV-09.23: Bernstein assembly, including both cutoff branches and small tails

Proposition 9.3, (9.8), paper pp. 35–36, text lines 1877–1885 and
1957–1967. This backward provider is conditional on the explicitly named
earlier inputs in `B_Inputs`. It does not assert an unconditional source
theorem before the network and Gaussian-energy providers have been connected.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open scoped NNReal

namespace PositiveQMetric

/-- Numerical comparison used in SV-09.23. The exponential variance error
decays faster than the Bernstein exponential because `t²/u ≤ u`. -/
theorem s09_split_tail_numeric {t u Cg Cv cv c V : ℝ}
    (ht : 1 ≤ t) (htu : t ≤ u) (hCg : 0 < Cg) (hCv : 0 ≤ Cv)
    (hc : 0 < c) (hccv : c ≤ cv) (hcg : c ≤ 1 / Cg)
    (hV : V ≤ Cv * Real.exp (-cv * u)) :
    2 * Real.exp (-t ^ 2 / (Cg * u)) + V / (t / 2) ^ 2 ≤
      (2 + 4 * Cv) * Real.exp (-c * t ^ 2 / u) := by
  have hu : 0 < u := by linarith
  have ht₀ : 0 ≤ t := by linarith
  have hratio : t ^ 2 / u ≤ u := by
    apply (div_le_iff₀ hu).2
    nlinarith
  have hcCg : c * Cg ≤ 1 := (le_div_iff₀ hCg).1 hcg
  have hgauss : -t ^ 2 / (Cg * u) ≤ -c * t ^ 2 / u := by
    apply (div_le_div_iff₀ (mul_pos hCg hu) hu).2
    nlinarith only [mul_le_mul_of_nonneg_right hcCg
      (mul_nonneg (sq_nonneg t) hu.le)]
  have hvar : -cv * u ≤ -c * t ^ 2 / u := by
    have h₁ := mul_le_mul_of_nonneg_left hratio hc.le
    have h₂ := mul_le_mul_of_nonneg_right hccv hu.le
    calc
      -cv * u ≤ -(c * u) := by linarith
      _ ≤ -(c * (t ^ 2 / u)) := neg_le_neg h₁
      _ = -c * t ^ 2 / u := by ring
  have hden : 0 < (t / 2) ^ 2 := sq_pos_of_pos (by linarith)
  have hden₁ : 1 ≤ 4 * (t / 2) ^ 2 := by nlinarith
  have hcheb : V / (t / 2) ^ 2 ≤ 4 * Cv * Real.exp (-cv * u) := by
    apply (div_le_iff₀ hden).2
    have hnonneg : 0 ≤ Cv * Real.exp (-cv * u) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hden₁ hnonneg]
  calc
    _ ≤ 2 * Real.exp (-c * t ^ 2 / u) +
        4 * Cv * Real.exp (-c * t ^ 2 / u) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hgauss) (by norm_num))
        (hcheb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hvar) (by positivity)))
    _ = _ := by ring

/-- Gaussian control of `Y-g` and a variance bound for the actual coarse
average imply the large-tail part of (9.8). No independence of the two errors
is required. -/
theorem s09_bernstein_split {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y g : Ω → ℝ}
    (hg : MemLp g 2 P) (hmean : (∫ ω, g ω ∂P) = ∫ ω, Y ω ∂P)
    {t u Cg Cv cv c : ℝ} (ht : 1 ≤ t) (htu : t ≤ u)
    (hCg : 0 < Cg) (hCv : 0 ≤ Cv) (hc : 0 < c)
    (hccv : c ≤ cv) (hcg : c ≤ 1 / Cg)
    (hvar : variance g P ≤ Cv * Real.exp (-cv * u))
    (hgauss : P {ω | t / 2 < |Y ω - g ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (Cg * u)))) :
    P {ω | t < |Y ω - ∫ ω', Y ω' ∂P|} ≤
      ENNReal.ofReal ((2 + 4 * Cv) * Real.exp (-c * t ^ 2 / u)) := by
  have hcheb := meas_ge_le_variance_div_sq hg (show 0 < t / 2 by linarith)
  have hsubset : {ω | t < |Y ω - ∫ ω', Y ω' ∂P|} ⊆
      {ω | t / 2 < |Y ω - g ω|} ∪
        {ω | t / 2 ≤ |g ω - ∫ ω', g ω' ∂P|} := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hn
    have htriangle := abs_sub_le (Y ω) (g ω) (∫ ω', Y ω' ∂P)
    rw [hmean] at hn
    change t < |Y ω - ∫ ω', Y ω' ∂P| at hω
    linarith
  calc
    _ ≤ P ({ω | t / 2 < |Y ω - g ω|} ∪
        {ω | t / 2 ≤ |g ω - ∫ ω', g ω' ∂P|}) := measure_mono hsubset
    _ ≤ P {ω | t / 2 < |Y ω - g ω|} +
        P {ω | t / 2 ≤ |g ω - ∫ ω', g ω' ∂P|} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (Cg * u))) +
        ENNReal.ofReal (variance g P / (t / 2) ^ 2) := add_le_add hgauss hcheb
    _ = ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (Cg * u)) +
        variance g P / (t / 2) ^ 2) := by
      rw [ENNReal.ofReal_add (by positivity) (div_nonneg (variance_nonneg g P)
        (sq_nonneg _))]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (s09_split_tail_numeric ht htu hCg hCv hc hccv hcg hvar)

/-- SV-09.23 with the complete uniform quantifiers of (9.8), conditional on
SV-09.20 and SV-09.22. `Target` is the existing deterministic target-data
carrier, `InFamily m T` its fixed-family predicate, and `Y n m T lam` the
actual `log Fₙ,ₘ,λ`. They are parameters here because no parallel definitions
of source vocabulary are introduced by the backward packet.

The single constants `C,c,κ₀` precede every cutoff, target, penalty and tail
parameter. The numerical depth choice SV-09.21 is proved and reused, rather
than assumed. No boundedness of `Rₙ` is used. -/
theorem network_bernstein_of_inputs
    {Ω Target : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n)
    (InFamily : ℕ → Target → Prop)
    (Y : ℕ → ℕ → Target → ℝ → Ω → ℝ)
    (g : ℕ → ℕ → Target → ℝ → ℕ → Ω → ℝ)
    {Cv a₁ a₂ C₁ C₂ C₃ : ℝ}
    (hCv : 0 ≤ Cv) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (C₀ L₀ : ℕ)
    (hvariance : ∀ (n m : ℕ) (T : Target) (lam : ℝ) (K L : ℕ),
      InFamily m T → 1 ≤ lam → m ≤ n → m + C₀ ≤ K → K ≤ n → L₀ ≤ L →
      S09FineVarianceInput P (g n m T lam K)
        (∫ ω, Y n m T lam ω ∂P) (R n) (1 + Real.log (R n)) lam m K L
        Cv a₁ a₂ C₁ C₂ C₃)
    (hgaussian : ∀ A : ℝ, 0 < A → (C₀ : ℝ) + 2 ≤ A →
      ∃ Cg : ℝ, 0 < Cg ∧ ∀ (n m : ℕ) (T : Target) (lam : ℝ),
        InFamily m T → 1 ≤ lam → m ≤ n →
        (m : ℝ) ≤ (1 + Real.log (R n)) / 2 →
        S09GaussianSplitInput P (Y n m T lam) (g n m T lam)
          n (1 + Real.log (R n)) lam A Cg) :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (n m : ℕ) (T : Target) (lam : ℝ),
        InFamily m T → 1 ≤ lam → m ≤ n →
        (m : ℝ) ≤ κ₀ * (1 + Real.log (R n)) →
        ∀ t : ℝ, 0 ≤ t →
          P {ω | t < |Y n m T lam ω - ∫ ω', Y n m T lam ω' ∂P|} ≤
            ENNReal.ofReal (C * Real.exp
              (-c * t ^ 2 / (1 + Real.log (R n) + lam ^ 2 + t))) := by
  obtain ⟨A, B, Cv', cv, κ₀, hA, hB, hCv', hcv, hκ, hκhalf,
      hp₁, hp₂, hp₃, hAC₀, hBL₀, hdepth⟩ :=
    exists_fixed_concentration_depths ha₁ ha₂ hC₁ hC₂ hC₃ hCv C₀ L₀
  obtain ⟨Cg, hCg, hgauss⟩ := hgaussian A hA hAC₀
  let c : ℝ := min cv (1 / Cg)
  have hc : 0 < c := lt_min hcv (one_div_pos.mpr hCg)
  have hccv : c ≤ cv := min_le_left _ _
  have hcg : c ≤ 1 / Cg := min_le_right _ _
  let C : ℝ := 2 + 4 * Cv' + Real.exp c
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, c, κ₀, hC, hc, hκ, ?_⟩
  intro n m T lam hT hlam hmn hm t ht
  let s : ℝ := 1 + Real.log (R n)
  let u : ℝ := s + lam ^ 2 + t
  have hs : 1 ≤ s := by
    have := Real.log_nonneg (hR n)
    dsimp [s]
    linarith
  have hu : 1 ≤ u := by dsimp [u]; nlinarith only [hs, ht, sq_nonneg lam]
  have hu₀ : 0 < u := by linarith
  have htu : t ≤ u := by dsimp [u]; nlinarith only [hs, sq_nonneg lam]
  have hmhalf : (m : ℝ) ≤ (1 + Real.log (R n)) / 2 := by
    have := mul_le_mul_of_nonneg_right hκhalf (show 0 ≤ s by linarith)
    change (m : ℝ) ≤ κ₀ * s at hm
    change (m : ℝ) ≤ s / 2
    linarith
  by_cases ht₁ : 1 ≤ t
  · let K : ℕ := ⌈A * u⌉₊
    let L : ℕ := ⌈B * u⌉₊
    obtain ⟨hL, hK, hdecay⟩ := hdepth s lam t n m hs hlam ht₁ hm
    have htails := hgauss n m T lam hT hlam hmn hmhalf t ht₁
    change (K ≤ n → _) ∧ (n < K → _) at htails
    have hmain : P {ω | t < |Y n m T lam ω - ∫ ω', Y n m T lam ω' ∂P|} ≤
        ENNReal.ofReal ((2 + 4 * Cv') * Real.exp (-c * t ^ 2 / u)) := by
      by_cases hKn : K ≤ n
      · obtain ⟨hgm, hg, hmean, hvar⟩ :=
          hvariance n m T lam K L hT hlam hmn hK hKn hL
        have hRexp : (R n) ^ 2 = Real.exp (2 * (s - 1)) := by
          have hRp : 0 < R n := lt_of_lt_of_le (by norm_num) (hR n)
          simp only [s, add_sub_cancel_left]
          rw [show 2 * Real.log (R n) = Real.log (R n) + Real.log (R n) by ring,
            Real.exp_add, Real.exp_log hRp]
          ring
        rw [hRexp] at hvar
        have hdecay' := hdecay (variance (g n m T lam K) P) hKn hvar
        exact s09_bernstein_split hg hmean ht₁ htu hCg hCv'.le hc hccv hcg
          hdecay' (htails.1 hKn)
      · have htail := htails.2 (Nat.lt_of_not_ge hKn)
        have hexp : -t ^ 2 / (Cg * u) ≤ -c * t ^ 2 / u := by
          apply (div_le_div_iff₀ (mul_pos hCg hu₀) hu₀).2
          have hcCg := (le_div_iff₀ hCg).1 hcg
          nlinarith only [mul_le_mul_of_nonneg_right hcCg
            (mul_nonneg (sq_nonneg t) hu₀.le)]
        exact htail.trans (ENNReal.ofReal_le_ofReal (by
          have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
            (show (0 : ℝ) ≤ 2 by norm_num)
          nlinarith only [this, mul_nonneg hCv'.le (Real.exp_nonneg (-c * t ^ 2 / u))]))
    exact hmain.trans (ENNReal.ofReal_le_ofReal (by
      change (2 + 4 * Cv') * Real.exp (-c * t ^ 2 / u) ≤
        C * Real.exp (-c * t ^ 2 / u)
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      dsimp [C]
      linarith [Real.exp_pos c]))
  · have htlt : t < 1 := lt_of_not_ge ht₁
    have hratio : t ^ 2 / u ≤ 1 := by
      apply (div_le_iff₀ hu₀).2
      nlinarith
    have hexp : 1 ≤ Real.exp c * Real.exp (-c * t ^ 2 / u) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have := mul_le_mul_of_nonneg_left hratio hc.le
      calc
        0 ≤ c - c * (t ^ 2 / u) := by linarith only [this]
        _ = c + -c * t ^ 2 / u := by ring
    have hbound : 1 ≤ C * Real.exp (-c * t ^ 2 / u) := by
      apply hexp.trans
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      dsimp [C]
      linarith
    calc
      _ ≤ 1 := prob_le_one
      _ ≤ _ := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hbound

/-- Transport the exact SV-09.20 conclusion from fine noise to its original
product realization. Variance and the mean are preserved by the same map. -/
theorem S09FineVarianceInput.comp_measurePreserving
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

/-- SV-09.23 with SV-09.22 discharged by its proved energy provider.
The only unproved analytic inputs are the named SV-09.20 variance estimate
and Lemma 6.1's two named energy estimates. Measurability, integrability and
the independent coordinate realization are explicit data for the actual
network functional, as required by SV-09.6 and SV-09.1.

The conclusion has the same uniform constants and full range as (9.8).
The fine-variance input is on `μF` itself; its transfer to the original
Gaussian realization is proved above, not assumed. -/
theorem network_bernstein_of_energy_inputs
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
    (hYm : ∀ n m T lam, InFamily m T → 1 ≤ lam → m ≤ n →
      Measurable (Y n m T lam))
    (hYi : ∀ n m T lam, InFamily m T → 1 ≤ lam → m ≤ n →
      Integrable (Y n m T lam) stdP)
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
  apply network_bernstein_of_inputs stdP R hR InFamily Y
    (fun n m T lam K ω => coarseAverage stdP (splitY n m T lam K)
      (split n m T lam K ω).2) hCv ha₁ ha₂ hC₁ hC₂ hC₃ C₀ L₀
  · intro n m T lam K L hT hlam hmn hK hKn hL
    have hinput := hvariance n m T lam K L hT hlam hmn hK hKn hL
    have hmK : m ≤ K := by omega
    have hq : MeasurePreserving (fun ω => (split n m T lam K ω).2) stdP μF :=
      measurePreserving_snd.comp (hsp n m T lam K hT hlam hmn hmK hKn)
    exact hinput.comp_measurePreserving hq
  · intro A hA hAC₀
    refine ⟨8 * (CE + 1) * (A + 3), by positivity, ?_⟩
    intro n m T lam hT hlam hmn hm
    have hs : 1 ≤ 1 + Real.log (R n) := by linarith [Real.log_nonneg (hR n)]
    have hA₂ : 2 ≤ A := by have : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg _; linarith
    exact network_gaussian_split_of_energy μF (hYm n m T lam hT hlam hmn)
      (hYi n m T lam hT hlam hmn) (splitY n m T lam) (split n m T lam)
      hs hm hA hA₂ hCE (hfull n m T lam hT hlam hmn)
      (fun K hmK hKn => hsm n m T lam K hT hlam hmn hmK hKn)
      (fun K hmK hKn => hsi n m T lam K hT hlam hmn hmK hKn)
      (fun K hmK hKn => hsp n m T lam K hT hlam hmn hmK hKn)
      (fun K hmK hKn => hrealize n m T lam K hT hlam hmn hmK hKn)
      (fun K hmK hKn => hcoarse n m T lam K hT hlam hmn hmK hKn)

end PositiveQMetric

#print axioms PositiveQMetric.s09_split_tail_numeric
#print axioms PositiveQMetric.s09_bernstein_split
#print axioms PositiveQMetric.network_bernstein_of_inputs
#print axioms PositiveQMetric.S09FineVarianceInput.comp_measurePreserving
#print axioms PositiveQMetric.network_bernstein_of_energy_inputs
