import PositiveQMetric.S09.B_Inputs
import PositiveQMetric.S09.CoarseAverage
import PositiveQMetric.Lit.LSITail
import Mathlib.Tactic

/-!
# SV-09.22: conditional coarse Gaussian tail and the full-cutoff branch

Proposition 9.3, paper p. 36, text lines 1960–1966. Concentration itself
is reused from the proved countable-Gaussian Lemma 2.4. Only the network's
unfinished Lemma 6.1 energy estimates are named inputs. The conditional mean
is the literal integral `coarseAverage`, and the full branch uses the full
energy at depth `n`; no negative-depth fine field is formed.
-/

noncomputable section

open MeasureTheory ProbabilityTheory GaussianLQG GaussianLQG.GaussLp
open scoped NNReal

namespace PositiveQMetric

/-- Countable-Gaussian concentration with an upper bound on the squared
Lipschitz constant. Enlarging the constant before using concentration also
handles the case of zero original energy. -/
theorem s09_gaussian_tail_of_energy
    {Y : Coord → ℝ} (hYm : Measurable Y) (hYi : Integrable Y stdP)
    {L : ℝ≥0}
    (hLip : ∀ j : ℕ, ∀ᵐ y ∂stdP, LipschitzWith L
      (fun x : EuclideanSpace ℝ (Fin j) => Y (joinN j x.ofLp y)))
    {E v : ℝ} (hE : 0 < E) (henergy : (L : ℝ) ^ 2 ≤ E) (hv : 0 ≤ v) :
    stdP {ω | v < |Y ω - ∫ ω', Y ω' ∂stdP|} ≤
      ENNReal.ofReal (2 * Real.exp (-v ^ 2 / (2 * E))) := by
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
  have hreal : stdP.real {ω | v < |Y ω - ∫ ω', Y ω' ∂stdP|} ≤
      2 * Real.exp (-v ^ 2 / (2 * E)) := by
    calc
      _ ≤ stdP.real {ω | v ≤ |Y ω - ∫ ω', Y ω' ∂stdP|} :=
        measureReal_mono (fun ω hω =>
          (show v < |Y ω - ∫ ω', Y ω' ∂stdP| from hω).le) (measure_ne_top _ _)
      _ ≤ _ := by simpa only [NNReal.coe_pow, hL'sq] using htail
  rw [← ENNReal.ofReal_toReal (measure_ne_top stdP _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Integrate the conditional bound with the fine sample fixed. The center
is the actual coarse integral and not an arbitrary conditional representative. -/
theorem s09_product_gaussian_tail_of_energy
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
      exact s09_gaussian_tail_of_energy
        (hYm.comp (measurable_id.prodMk measurable_const)) hfi hf hE henergy hv
    _ = _ := by simp

/-- The deterministic ceiling/energy comparison common to both branches. -/
theorem s09_cutoff_energy_le {s lam t A C : ℝ} {J : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (_hA : 0 < A) (hC : 0 ≤ C)
    (hJ : (J : ℝ) ≤ A * (s + lam ^ 2 + t) + 1) :
    C * ((J : ℝ) + 1 + lam ^ 2) ≤
      (C + 1) * (A + 3) * (s + lam ^ 2 + t) := by
  let u := s + lam ^ 2 + t
  have hu : 1 ≤ u := by dsimp [u]; nlinarith only [hs, ht, sq_nonneg lam]
  have hlamu : lam ^ 2 ≤ u := by dsimp [u]; linarith only [hs, ht]
  have hbase : (J : ℝ) + 1 + lam ^ 2 ≤ (A + 3) * u := by
    change (J : ℝ) ≤ A * u + 1 at hJ
    nlinarith only [hJ, hu, hlamu]
  calc
    _ ≤ C * ((A + 3) * u) := mul_le_mul_of_nonneg_left hbase hC
    _ ≤ _ := by change C * ((A + 3) * u) ≤ (C + 1) * (A + 3) * u; nlinarith

/-- SV-09.22, conditional branch. The constant
`Cg = 8(C+1)(A+3)` is independent of `n,m,λ,t` and the deterministic centers.
`Y` is the actual log-network functional on the independent coarse/fine
product realization; only its Lemma 6.1 energy is an unfinished input. -/
theorem network_coarse_gaussian_tail_of_energy
    {F : Type*} [MeasurableSpace F] (μF : Measure F) [IsProbabilityMeasure μF]
    {Y : Coord × F → ℝ} (hYm : Measurable Y) (hYi : Integrable Y (stdP.prod μF))
    {L : ℝ≥0} {s lam t A C : ℝ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hA : 0 < A) (hC : 0 ≤ C)
    (hinput : S06CoarseEnergyInput μF Y L ⌈A * (s + lam ^ 2 + t)⌉₊ lam C) :
    (stdP.prod μF) {ω | t / 2 < |Y ω - coarseAverage stdP Y ω.2|} ≤
      ENNReal.ofReal (2 * Real.exp
        (-t ^ 2 / ((8 * (C + 1) * (A + 3)) * (s + lam ^ 2 + t)))) := by
  let u := s + lam ^ 2 + t
  have hu : 0 < u := by dsimp [u]; nlinarith only [hs, ht, sq_nonneg lam]
  have hK : (⌈A * u⌉₊ : ℝ) ≤ A * u + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hE : 0 < (C + 1) * (A + 3) * u := by positivity
  have henergy := hinput.2.trans (s09_cutoff_energy_le hs ht hA hC hK)
  have htail := s09_product_gaussian_tail_of_energy μF hYm hYi hinput.1 hE henergy
    (show 0 ≤ t / 2 by linarith)
  have hexponent : -(t / 2) ^ 2 / (2 * ((C + 1) * (A + 3) * u)) =
      -t ^ 2 / ((8 * (C + 1) * (A + 3)) * u) := by field_simp; ring
  rw [hexponent] at htail
  exact htail

/-- SV-09.22, `K>n` branch. The full-field Lipschitz energy is used directly
at depth `n`. This branch neither defines `n-K` nor invokes a fine core. -/
theorem network_full_gaussian_tail_of_energy
    {Y : Coord → ℝ} (hYm : Measurable Y) (hYi : Integrable Y stdP)
    {L : ℝ≥0} {n : ℕ} {s lam t A C : ℝ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hA : 0 < A) (hC : 0 ≤ C)
    (hnK : n < ⌈A * (s + lam ^ 2 + t)⌉₊)
    (hinput : S06FullEnergyInput Y L n lam C) :
    stdP {ω | t < |Y ω - ∫ ω', Y ω' ∂stdP|} ≤
      ENNReal.ofReal (2 * Real.exp
        (-t ^ 2 / ((8 * (C + 1) * (A + 3)) * (s + lam ^ 2 + t)))) := by
  let u := s + lam ^ 2 + t
  have hu : 0 < u := by dsimp [u]; nlinarith only [hs, ht, sq_nonneg lam]
  have hceil : (⌈A * u⌉₊ : ℝ) ≤ A * u + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hn : (n : ℝ) ≤ A * u + 1 :=
    (show (n : ℝ) ≤ (⌈A * u⌉₊ : ℝ) by exact_mod_cast hnK.le).trans hceil
  have hE : 0 < (C + 1) * (A + 3) * u := by positivity
  have henergy := hinput.2.trans (s09_cutoff_energy_le hs ht hA hC hn)
  have htail := s09_gaussian_tail_of_energy hYm hYi hinput.1 hE henergy
    (show 0 ≤ t / 2 by linarith)
  have hlarge : stdP {ω | t < |Y ω - ∫ ω', Y ω' ∂stdP|} ≤
      stdP {ω | t / 2 < |Y ω - ∫ ω', Y ω' ∂stdP|} := by
    apply measure_mono
    intro ω hω
    change t / 2 < |Y ω - ∫ ω', Y ω' ∂stdP|
    change t < |Y ω - ∫ ω', Y ω' ∂stdP| at hω
    linarith
  apply hlarge.trans
  have hexponent : -(t / 2) ^ 2 / (2 * ((C + 1) * (A + 3) * u)) =
      -t ^ 2 / ((8 * (C + 1) * (A + 3)) * u) := by field_simp; ring
  rw [hexponent] at htail
  exact htail

/-- The proved provider for the named SV-09.22 input consumed by `B_23`.
The maps `split` are the actual independent coarse/fine realizations from
SV-09.1; `hrealize` identifies the same network functional in those
coordinates. Only depths `m≤K≤n` are required to have such a realization.
The coarse average in the conclusion is its literal pullback. -/
theorem network_gaussian_split_of_energy
    {F : Type*} [MeasurableSpace F] (μF : Measure F) [IsProbabilityMeasure μF]
    {Y : Coord → ℝ} (hYm : Measurable Y) (hYi : Integrable Y stdP)
    (splitY : ℕ → Coord × F → ℝ) (split : ℕ → Coord → Coord × F)
    {m n : ℕ} {s lam A C : ℝ} (hs : 1 ≤ s) (hm : (m : ℝ) ≤ s / 2)
    (hA : 0 < A) (hA₂ : 2 ≤ A) (hC : 0 ≤ C)
    {Lfull : ℝ≥0} {Lcoarse : ℕ → ℝ≥0}
    (hfull : S06FullEnergyInput Y Lfull n lam C)
    (hsm : ∀ K, m ≤ K → K ≤ n → Measurable (splitY K))
    (hsi : ∀ K, m ≤ K → K ≤ n → Integrable (splitY K) (stdP.prod μF))
    (hsp : ∀ K, m ≤ K → K ≤ n → MeasurePreserving (split K) stdP (stdP.prod μF))
    (hrealize : ∀ K, m ≤ K → K ≤ n → Y =ᵐ[stdP] fun ω => splitY K (split K ω))
    (hcoarse : ∀ K, m ≤ K → K ≤ n →
      S06CoarseEnergyInput μF (splitY K) (Lcoarse K) K lam C) :
    S09GaussianSplitInput stdP Y
      (fun K ω => coarseAverage stdP (splitY K) (split K ω).2)
      n s lam A (8 * (C + 1) * (A + 3)) := by
  intro t ht
  let K : ℕ := ⌈A * (s + lam ^ 2 + t)⌉₊
  have hu : 0 ≤ s + lam ^ 2 + t := by nlinarith only [hs, ht, sq_nonneg lam]
  have hmu : (m : ℝ) ≤ s + lam ^ 2 + t := by nlinarith only [hm, hs, ht, sq_nonneg lam]
  have hmK : m ≤ K := by
    have hAu : s + lam ^ 2 + t ≤ A * (s + lam ^ 2 + t) := by
      nlinarith only [mul_nonneg (show 0 ≤ A - 1 by linarith) hu]
    exact_mod_cast (hmu.trans hAu).trans (Nat.le_ceil (A * (s + lam ^ 2 + t)))
  constructor
  · intro hKn
    have htail := network_coarse_gaussian_tail_of_energy μF (hsm K hmK hKn) (hsi K hmK hKn)
      hs ht hA hC (hcoarse K hmK hKn)
    let E : Set (Coord × F) :=
      {ω | t / 2 < |splitY K ω - coarseAverage stdP (splitY K) ω.2|}
    have hgm := measurable_coarseAverage stdP (hsm K hmK hKn)
    have hEm : MeasurableSet E := by
      simpa only [E, Real.norm_eq_abs, Pi.sub_apply, Function.comp_apply] using
        measurableSet_lt measurable_const (((hsm K hmK hKn).sub (hgm.comp measurable_snd)).norm)
    have heq : {ω | t / 2 < |Y ω - coarseAverage stdP (splitY K) (split K ω).2|}
        =ᵐ[stdP] split K ⁻¹' E := by
      filter_upwards [hrealize K hmK hKn] with ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, hω]
    calc
      _ = stdP (split K ⁻¹' E) := measure_congr heq
      _ = (stdP.prod μF) E := by
        rw [← (hsp K hmK hKn).map_eq, Measure.map_apply (hsp K hmK hKn).measurable hEm]
      _ ≤ _ := htail
  · intro hnK
    exact network_full_gaussian_tail_of_energy hYm hYi hs ht hA hC hnK hfull

end PositiveQMetric

#print axioms PositiveQMetric.s09_gaussian_tail_of_energy
#print axioms PositiveQMetric.s09_product_gaussian_tail_of_energy
#print axioms PositiveQMetric.s09_cutoff_energy_le
#print axioms PositiveQMetric.network_coarse_gaussian_tail_of_energy
#print axioms PositiveQMetric.network_full_gaussian_tail_of_energy
#print axioms PositiveQMetric.network_gaussian_split_of_energy
