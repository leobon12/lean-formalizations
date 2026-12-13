import CriticalCase.MK.Crit.Lemma81

/-!
# L81, part 2: every common side, the Weyl factor and the conditional headline (packet P-MK-L81)

Source: MK §8, l. 966–1062 (`source/minkowski-content-2026-11-24.txt`); blueprint `blueprint/MK-B.md` §3.9, Steps 5–6;
graph nodes `MK:lem8.1#side-le-one`, `#side-gt-one`, `#larger-offsets` (general corners) and `MK:lem8.1`.

* `pairL D a a' s R ε`: the law form of `E[min(K_ε(cube a s), K_ε(cube a' s))^R]` (Borel versions `excB`), the same on
  every probability space carrying a white noise (`lintegral_pair_eq_pairL`).
* Side `s ≤ 1` (`pairL_le_of_le_one`): scale transfer `t = −log s` to a unit pair at offset `w = (a' − a)/s`
  (`lintegral_pair_le`), part 1's `unit_core`, and the moments of the coarse multiplier.
* Side `s > 1` (`pairL_le_of_one_lt`): one subdivision into `n = ⌈s⌉` children per side (child side `s/n ≤ 1`), the child
  recursion of part 1, the separation `≥ s/n` of every child pair, and the skeleton diameters (finite `q`-th moments
  for a finite union of faces, MC's `Boundary.lintegral_diamIn_union_rpow_lt_top`).
* Exponents `R ∈ (1, R₀]` by Lyapunov (`lintegral_rpow_le_of_le`); disjoint interiors give an axis separation
  (`exists_le_abs_sub_of_disjoint`); the Weyl factor from `Scale.cubeExcess_addFun_le`.
* `CriticalCase.MK.Crit.lemma81_crit_of`: the L81 headline under TT-2's headline (plan rule D-6); PAR is used outright.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit.L81

open MinkowskiContent HigherDimLQGMetric
open MinkowskiContent.Endgame (cube openCube tripleCube internalCoverNum)
open MinkowskiContent.Scale (cubeExcess cubeCount gen subCorner skeleton)

variable {d : ℕ}

/-! ## Generic inequalities -/

/-- **Lyapunov**: for a probability measure, `E f^R ≤ (E f^{R₀})^{R/R₀}` when `0 < R ≤ R₀`. -/
theorem lintegral_rpow_le_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) {R R₀ : ℝ} (hR : 0 < R) (hRR : R ≤ R₀) :
    ∫⁻ x, f x ^ R ∂μ ≤ (∫⁻ x, f x ^ R₀ ∂μ) ^ (R / R₀) := by
  have h := eLpNorm'_le_eLpNorm'_of_exponent_le hR hRR μ hf.aestronglyMeasurable
  simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self] at h
  have h2 := ENNReal.rpow_le_rpow h hR.le
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hR.ne', ENNReal.rpow_one,
    one_div_mul_eq_div] at h2

theorem min_rpow_eq (x y : ℝ≥0∞) {θ : ℝ} (hθ : 0 ≤ θ) : min x y ^ θ = min (x ^ θ) (y ^ θ) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (ENNReal.rpow_le_rpow h hθ)]
  · rw [min_eq_right h, min_eq_right (ENNReal.rpow_le_rpow h hθ)]

/-- `(C wE_{a,b}(ε))^θ = C^θ wE_{aθ,bθ}(ε)`. -/
theorem ofReal_mul_wE_rpow {C a b ε θ : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hθ : 0 ≤ θ) :
    (ENNReal.ofReal C * wE a b ε) ^ θ = ENNReal.ofReal (C ^ θ) * wE (a * θ) (b * θ) ε := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ, ENNReal.ofReal_rpow_of_nonneg hC hθ]
  congr 1
  unfold wE
  rw [min_rpow_eq _ _ hθ, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hε.le _) hθ,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hε.le _) hθ, ← Real.rpow_mul hε.le, ← Real.rpow_mul hε.le,
    neg_mul, neg_mul]

theorem rpow_add_add_le (α β S : ℝ≥0∞) {R : ℝ} (hR : 1 ≤ R) :
    (α + β + S) ^ R ≤ 2 ^ (R - 1) * (2 ^ (R - 1) * (α ^ R + β ^ R) + S ^ R) := by
  calc (α + β + S) ^ R ≤ 2 ^ (R - 1) * ((α + β) ^ R + S ^ R) := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hR
    _ ≤ _ := by gcongr; exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hR

/-- **Markov for an indicator**: `P(L > ε/2) ≤ max(1, 2^q C) min(ε^{-a}, ε^{-b})` from `E L^q ≤ C`, `a, b ≤ q`. -/
theorem lintegral_ind_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Lv : Ω → ℝ≥0∞) {q Csk : ℝ} (hq : 0 < q) (hsk : ∫⁻ ω, Lv ω ^ q ∂P ≤ ENNReal.ofReal Csk)
    {a' b' ε : ℝ} (hε : 0 < ε) (ha' : 0 ≤ a') (hb' : 0 ≤ b') (haq : a' ≤ q) (hbq : b' ≤ q) :
    ∫⁻ ω, (if ENNReal.ofReal (ε / 2) < Lv ω then 1 else 0) ∂P ≤
      max 1 (ENNReal.ofReal (2 ^ q) * ENNReal.ofReal Csk) * wE a' b' ε := by
  have hε2 : 0 < ε / 2 := by positivity
  have hc : ENNReal.ofReal ((ε / 2) ^ (-q)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpt : ∀ ω, (if ENNReal.ofReal (ε / 2) < Lv ω then (1 : ℝ≥0∞) else 0) ≤
      min 1 (ENNReal.ofReal ((ε / 2) ^ (-q)) * Lv ω ^ q) := by
    intro ω
    split_ifs with h
    · refine le_min le_rfl ?_
      have h1 : ENNReal.ofReal ((ε / 2) ^ q) ≤ Lv ω ^ q := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hε2.le hq.le]
        exact ENNReal.rpow_le_rpow h.le hq.le
      calc (1 : ℝ≥0∞) = ENNReal.ofReal ((ε / 2) ^ (-q)) * ENNReal.ofReal ((ε / 2) ^ q) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hε2.le _), ← Real.rpow_add hε2]; simp
        _ ≤ _ := by gcongr
    · exact zero_le
  calc ∫⁻ ω, (if ENNReal.ofReal (ε / 2) < Lv ω then 1 else 0) ∂P
      ≤ min (∫⁻ _ω, (1 : ℝ≥0∞) ∂P) (∫⁻ ω, ENNReal.ofReal ((ε / 2) ^ (-q)) * Lv ω ^ q ∂P) :=
        le_min (lintegral_mono fun ω => (hpt ω).trans (min_le_left _ _))
          (lintegral_mono fun ω => (hpt ω).trans (min_le_right _ _))
    _ ≤ min 1 (ENNReal.ofReal ((ε / 2) ^ (-q)) * ENNReal.ofReal Csk) := by
        rw [lintegral_const_mul' _ _ hc]
        simp only [lintegral_const, measure_univ, mul_one]
        gcongr
    _ = min 1 (ENNReal.ofReal (ε ^ (-q)) * (ENNReal.ofReal (2 ^ q) * ENNReal.ofReal Csk)) := by
        rw [ofReal_div_rpow_neg hε (by norm_num : (0 : ℝ) < 2) q, mul_assoc]
    _ ≤ max 1 (ENNReal.ofReal (2 ^ q) * ENNReal.ofReal Csk) * min 1 (ENNReal.ofReal (ε ^ (-q))) :=
        min_one_mul_le _ _
    _ ≤ _ := by gcongr; exact min_one_le_wE hε ha' hb' haq hbq

/-- **Disjoint interiors give an axis separation** (MK l. 966, "congruent cubes with disjoint interiors"):
`int(cube a s) ∩ int(cube a' s) = ∅` forces `|a'_i − a_i| ≥ s` for some `i`. -/
theorem exists_le_abs_sub_of_disjoint {a a' : Fin d → ℝ} {s : ℝ}
    (h : Disjoint (interior (cube a s)) (interior (cube a' s))) : ∃ i, s ≤ |a' i - a i| := by
  by_contra hne
  push Not at hne
  rw [Positivity.interior_cube, Positivity.interior_cube] at h
  have hx : ∀ b b' : Fin d → ℝ, (∀ i, |b' i - b i| < s) →
      Scale.cornerPt (fun i => (b i + b' i + s) / 2) ∈ openCube b s := by
    intro b b' hb i
    have := abs_lt.1 (hb i)
    show b i < (b i + b' i + s) / 2 ∧ (b i + b' i + s) / 2 < b i + s
    constructor <;> linarith [this.1, this.2]
  refine Set.disjoint_left.1 h (hx a a' hne) ?_
  have e : (fun i => (a i + a' i + s) / 2) = fun i => (a' i + a i + s) / 2 := by funext i; ring
  rw [e]
  exact hx a' a fun i => by rw [abs_sub_comm]; exact hne i

/-! ## The general pair functional in law form -/

/-- `E[min(K_ε(cube a s), K_ε(cube a' s))^R]` under the law of `X` (Borel versions). -/
def pairL [NeZero d] (D : DistRd d → ContMetric d) (a a' : Fin d → ℝ) (s R ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ h, min (excB a s (D h, ε)) (excB a' s (D h, ε)) ^ R ∂(Field.fieldXLaw d)

/-- The skeleton indicator `1{L_A > ε/2}` of `A = cube y s` for the `n`-adic skeleton. -/
def skelIndS (D₀ : ContMetric d) (y : Fin d → ℝ) (s : ℝ) (n : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  if ENNReal.ofReal (ε / 2) < diamIn D₀ (tripleCube y s) (skeleton n y s) then 1 else 0

theorem skelIndS_rpow {D₀ : ContMetric d} {y : Fin d → ℝ} {s : ℝ} {n : ℕ} {ε R : ℝ} (hR : 0 < R) :
    skelIndS D₀ y s n ε ^ R = skelIndS D₀ y s n ε := by
  unfold skelIndS
  split_ifs
  · exact ENNReal.one_rpow R
  · exact ENNReal.zero_rpow_of_pos hR

/-- **The child split of a pair, raised to the power `R`** (MK l. 996–1009 with `M = ∞`, one subdivision). -/
theorem pair_rpow_le_children [NeZero d] (D₀ : ContMetric d) (x x' : Fin d → ℝ) {s : ℝ} (hs : 0 < s) {n : ℕ}
    (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) {R : ℝ} (hR : 1 ≤ R) :
    min (cubeExcess D₀ ε x s) (cubeExcess D₀ ε x' s) ^ R ≤
      2 ^ (R - 1) * (2 ^ (R - 1) * (((n : ℝ≥0∞) ^ d) ^ R * skelIndS D₀ x s n ε +
        ((n : ℝ≥0∞) ^ d) ^ R * skelIndS D₀ x' s n ε) +
        2 ^ R * (((gen d n 1 ×ˢ gen d n 1).card : ℝ≥0∞) ^ (R - 1) * ∑ kj ∈ gen d n 1 ×ˢ gen d n 1,
          min (cubeExcess D₀ (ε / 4) (subCorner x s n 1 kj.1) (s / (n : ℝ) ^ 1))
            (cubeExcess D₀ (ε / 4) (subCorner x' s n 1 kj.2) (s / (n : ℝ) ^ 1)) ^ R)) := by
  have hR0 : 0 < R := by linarith
  have hA : cubeExcess D₀ ε x s ≤ (n : ℝ≥0∞) ^ d * skelIndS D₀ x s n ε +
      2 * ∑ k ∈ gen d n 1, cubeExcess D₀ (ε / 4) (subCorner x s n 1 k) (s / (n : ℝ) ^ 1) :=
    cubeExcess_le_children D₀ x hs hn hε
  have hB : cubeExcess D₀ ε x' s ≤ (n : ℝ≥0∞) ^ d * skelIndS D₀ x' s n ε +
      2 * ∑ k ∈ gen d n 1, cubeExcess D₀ (ε / 4) (subCorner x' s n 1 k) (s / (n : ℝ) ^ 1) :=
    cubeExcess_le_children D₀ x' hs hn hε
  have h := min_min_le_of_le (gen d n 1) (gen d n 1) _ _ hA hB (M := ⊤)
  simp only [min_top_right] at h
  rw [← Finset.sum_product' (f := fun i j => min (cubeExcess D₀ (ε / 4) (subCorner x s n 1 i) (s / (n : ℝ) ^ 1))
      (cubeExcess D₀ (ε / 4) (subCorner x' s n 1 j) (s / (n : ℝ) ^ 1)))] at h
  refine (ENNReal.rpow_le_rpow h hR0.le).trans ((rpow_add_add_le _ _ _ hR).trans ?_)
  have hα : ((n : ℝ≥0∞) ^ d * skelIndS D₀ x s n ε) ^ R = ((n : ℝ≥0∞) ^ d) ^ R * skelIndS D₀ x s n ε := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hR0.le, skelIndS_rpow hR0]
  have hβ : ((n : ℝ≥0∞) ^ d * skelIndS D₀ x' s n ε) ^ R = ((n : ℝ≥0∞) ^ d) ^ R * skelIndS D₀ x' s n ε := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hR0.le, skelIndS_rpow hR0]
  rw [hα, hβ]
  gcongr
  exact two_mul_sum_rpow_le _ _ hR

section Law

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

omit [NeZero d] in
theorem measurable_pairL_integrand (hD : IsStrongExpMetric d ξ Q D) (a a' : Fin d → ℝ) (s ε : ℝ) :
    Measurable fun h : DistRd d => min (excB a s (D h, ε)) (excB a' s (D h, ε)) :=
  ((measurable_excB a s).comp (hD.measurable.prodMk measurable_const)).min
    ((measurable_excB a' s).comp (hD.measurable.prodMk measurable_const))

/-- The pair functional is the same on every white-noise space. -/
theorem lintegral_pair_eq_pairL (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (a a' : Fin d → ℝ)
    {s : ℝ} (hs : 0 < s) (R ε : ℝ) :
    ∫⁻ ω, min (cubeExcess (D (Field.fieldX P W ω)) ε a s) (cubeExcess (D (Field.fieldX P W ω)) ε a' s) ^ R ∂P =
      pairL D a a' s R ε := by
  rw [pairL, lintegral_law_eq (Φ := fun h => min (excB a s (D h, ε)) (excB a' s (D h, ε)) ^ R) hW
    ((measurable_pairL_integrand hD a a' s ε).pow_const R)]
  refine lintegral_congr_ae ?_
  filter_upwards [Field.ae_isLength_fieldX hD hW] with ω hω
  rw [cubeExcess_eq_excB hω a hs, cubeExcess_eq_excB hω a' hs]

/-- **TT-2's moments in law form** (`a = 0`, `ℓ = 1`, `g = 0` on the canonical space). -/
theorem hmom_of_tt2 (hD : IsStrongExpMetric d ξ Q D) {Δ rb : ℝ}
    (h : ∀ r p : ℝ, Δ < r → r < rb → 0 < p → p < Δ / r →
      ∀ (a : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube a ℓ, |g x| ≤ L) → ∀ ε : ℝ, 0 < ε →
          ∫⁻ ω, cubeExcess (D (addFun (Field.fieldX P W ω) g)) ε a ℓ ^ p ∂P ≤
            ENNReal.ofReal (C * Real.exp (C * L) * min (ε ^ (-(p * Δ))) (ε ^ (-(p * r))))) :
    ∀ r p : ℝ, Δ < r → r < rb → 0 < p → p < Δ / r → ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ →
      ∫⁻ h, excB 0 1 (D h, ρ) ^ p ∂(Field.fieldXLaw d) ≤
        ENNReal.ofReal (C * min (ρ ^ (-(p * Δ))) (ρ ^ (-(p * r)))) := by
  intro r p hr hr' hp hp'
  obtain ⟨C, hC, hb⟩ := h r p hr hr' hp hp' 0 1 one_pos
  refine ⟨C, hC, fun ρ hρ => ?_⟩
  have hW₀ := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  have h1 := hb _ _ hW₀ 0 0 le_rfl (fun x _ => by simp) ρ hρ
  simp only [addFun_zero, mul_zero, Real.exp_zero, mul_one] at h1
  have hm : Measurable fun h : DistRd d => excB 0 1 (D h, ρ) ^ p :=
    ((measurable_excB 0 1).comp (hD.measurable.prodMk measurable_const)).pow_const p
  rw [lintegral_law_eq hW₀ hm]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h1
  filter_upwards [Field.ae_isLength_fieldX hD hW₀] with ω hω
  rw [cubeExcess_eq_excB hω 0 one_pos]

/-- **Side `s ≤ 1`** (node `MK:lem8.1#side-le-one`): scale transfer to a unit pair at offset `(a' − a)/s`. -/
theorem pairL_le_of_le_one (hD : IsStrongExpMetric d ξ Q D) (hξ : 0 < ξ) {R a b C₀ : ℝ} (hR : 0 ≤ R)
    (hC₀ : 0 ≤ C₀)
    (hcore : ∀ w : Fin d → ℝ, (∃ i, 1 ≤ |w i|) → ∀ ρ : ℝ, 0 < ρ →
      pairF D w ⊤ R ρ ≤ ENNReal.ofReal C₀ * wE a b ρ)
    {x x' : Fin d → ℝ} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hsep : ∃ i, s ≤ |x' i - x i|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → pairL D x x' s R ε ≤ ENNReal.ofReal C * wE a b ε := by
  have hW₀ := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  obtain ⟨t, ht, hexp⟩ : ∃ t : ℝ, 0 ≤ t ∧ Real.exp (-t) = s :=
    ⟨-Real.log s, neg_nonneg.2 (Real.log_nonpos hs.le hs1), by rw [neg_neg, Real.exp_log hs]⟩
  set w : Fin d → ℝ := fun i => (x' i - x i) / s with hw
  set c : ℝ := ∑ i, |w i| with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hwc : ∀ i, |w i| ≤ c := fun i =>
    Finset.single_le_sum (f := fun i => |w i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have hK := isCompact_boxK (d := d) c
  have hKne := boxK_nonempty (d := d) hc0
  have hK0 := tripleCube_zero_subset_boxK (d := d) hc0
  have hKw : tripleCube (fun i => (x' i - x i) / Real.exp (-t)) 1 ⊆ boxK c := by
    rw [hexp]; exact tripleCube_subset_boxK hwc
  have hw1 : ∃ i, 1 ≤ |w i| := by
    obtain ⟨i, hi⟩ := hsep
    refine ⟨i, ?_⟩
    show 1 ≤ |(x' i - x i) / s|
    rw [abs_div, abs_of_pos hs, le_div_iff₀ hs, one_mul]
    exact hi
  obtain ⟨Ca, hCa, hma⟩ := exists_lintegral_coarseMult_rpow_le hW₀ hK hKne ξ Q a
  obtain ⟨Cb, hCb, hmb⟩ := exists_lintegral_coarseMult_rpow_le hW₀ hK hKne ξ Q b
  refine ⟨C₀ * (Ca * Real.exp (-(t * Coarse.chi ξ Q a)) + Cb * Real.exp (-(t * Coarse.chi ξ Q b))),
    by positivity, fun ε hε => ?_⟩
  have h := lintegral_pair_le hD hξ hW₀ ht x x' hK hK0 hKw ⊤ hR ε
  simp only [min_top_right, hexp] at h
  rw [← lintegral_pair_eq_pairL hD hW₀ x x' hs R ε]
  set A := coarseMult ξ Q LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) (boxK c) t
    (Scale.cornerPt x) with hA
  have hApos : ∀ ω, 0 < A ω := fun ω => coarseMult_pos _ _ _ _ _ ω
  calc _ ≤ _ := h
    _ ≤ ∫⁻ ω, ENNReal.ofReal C₀ * wE a b (ε / A ω) ∂LQGDimension.ExistAsm.stdP :=
        lintegral_mono fun ω => hcore w hw1 _ (div_pos hε (hApos ω))
    _ = ENNReal.ofReal C₀ * ∫⁻ ω, wE a b (ε / A ω) ∂LQGDimension.ExistAsm.stdP :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C₀ * (((∫⁻ ω, ENNReal.ofReal (A ω ^ a) ∂LQGDimension.ExistAsm.stdP) +
          ∫⁻ ω, ENNReal.ofReal (A ω ^ b) ∂LQGDimension.ExistAsm.stdP) * wE a b ε) := by
        gcongr; exact lintegral_wE_div_le hApos a b hε
    _ ≤ ENNReal.ofReal C₀ * ((ENNReal.ofReal (Ca * Real.exp (-(t * Coarse.chi ξ Q a))) +
          ENNReal.ofReal (Cb * Real.exp (-(t * Coarse.chi ξ Q b)))) * wE a b ε) := by
        gcongr
        · exact hma t ht _
        · exact hmb t ht _
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul hC₀]

/-- **Side `s > 1`** (node `MK:lem8.1#side-gt-one`): one subdivision into children of side `s/⌈s⌉ ≤ 1`. -/
theorem pairL_le_of_one_lt (hd : 2 ≤ d) (hD : IsStrongExpMetric d ξ Q D) (hξ : 0 < ξ) {R a b q : ℝ} (hR : 1 ≤ R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haq : a ≤ q) (hbq : b ≤ q) (hq : 0 < q) (hq' : q < 2 * Q / ξ)
    (hχ : (d : ℝ) - 1 < Coarse.chi ξ Q q)
    (hsmall : ∀ x x' : Fin d → ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 → (∃ i, s ≤ |x' i - x i|) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → pairL D x x' s R ε ≤ ENNReal.ofReal C * wE a b ε)
    {x x' : Fin d → ℝ} {s : ℝ} (hs : 1 < s) (hsep : ∃ i, s ≤ |x' i - x i|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → pairL D x x' s R ε ≤ ENNReal.ofReal C * wE a b ε := by
  have hW₀ := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  have hP₀ := hW₀.isProbabilityMeasure
  have hs0 : 0 < s := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨n, hn0, hsn⟩ : ∃ n : ℕ, 0 < n ∧ s ≤ n := ⟨⌈s⌉₊, Nat.ceil_pos.2 hs0, Nat.le_ceil s⟩
  have hn1 : 1 ≤ n := hn0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hσ0 : 0 < s / (n : ℝ) ^ 1 := by positivity
  have hσ1 : s / (n : ℝ) ^ 1 ≤ 1 := by rw [pow_one, div_le_one hn']; exact hsn
  have hσn : s / (n : ℝ) ^ 1 * n = s := by rw [pow_one]; field_simp
  set S := gen d n 1 ×ˢ gen d n 1 with hS
  -- every child pair is separated by the child side
  have hsepc : ∀ kj ∈ S, ∃ i, s / (n : ℝ) ^ 1 ≤ |subCorner x' s n 1 kj.2 i - subCorner x s n 1 kj.1 i| := by
    intro kj hkj
    obtain ⟨hk, hj⟩ := Finset.mem_product.1 hkj
    obtain ⟨i, hi⟩ := hsep
    refine ⟨i, ?_⟩
    have hk' := Scale.mem_gen.1 hk i
    have hj' := Scale.mem_gen.1 hj i
    rw [pow_one] at hk' hj'
    have hk'' : (kj.1 i : ℝ) + 1 ≤ n := by exact_mod_cast hk'
    have hj'' : (kj.2 i : ℝ) + 1 ≤ n := by exact_mod_cast hj'
    have h0 : (0 : ℝ) ≤ kj.1 i := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ kj.2 i := Nat.cast_nonneg _
    have hv : |s / (n : ℝ) ^ 1 * ((kj.2 i : ℝ) - kj.1 i)| ≤ s - s / (n : ℝ) ^ 1 := by
      rw [abs_mul, abs_of_pos hσ0]
      have h1 : |(kj.2 i : ℝ) - kj.1 i| ≤ n - 1 := abs_le.2 ⟨by linarith, by linarith⟩
      calc s / (n : ℝ) ^ 1 * |(kj.2 i : ℝ) - kj.1 i| ≤ s / (n : ℝ) ^ 1 * (n - 1) :=
            mul_le_mul_of_nonneg_left h1 hσ0.le
        _ = s - s / (n : ℝ) ^ 1 := by rw [mul_sub, hσn, mul_one]
    have e : subCorner x' s n 1 kj.2 i - subCorner x s n 1 kj.1 i =
        (x' i - x i) + s / (n : ℝ) ^ 1 * ((kj.2 i : ℝ) - kj.1 i) := by
      simp only [subCorner]; ring
    rw [e]
    have h2 := abs_add_le (x' i - x i + s / (n : ℝ) ^ 1 * ((kj.2 i : ℝ) - kj.1 i))
      (-(s / (n : ℝ) ^ 1 * ((kj.2 i : ℝ) - kj.1 i)))
    rw [add_neg_cancel_right, abs_neg] at h2
    linarith
  have hch : ∀ kj ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      pairL D (subCorner x s n 1 kj.1) (subCorner x' s n 1 kj.2) (s / (n : ℝ) ^ 1) R ε ≤
        ENNReal.ofReal C * wE a b ε :=
    fun kj hkj => hsmall _ _ _ hσ0 hσ1 (hsepc kj hkj)
  choose! Cf hCf0 hCf using hch
  -- the skeleton diameters have a finite `q`-th moment
  have hskel : ∀ y : Fin d → ℝ, ∃ Csk : ℝ, ∫⁻ ω, diamIn (D (Field.fieldX LQGDimension.ExistAsm.stdP
      (ConformalDimension.Field.stdWN d) ω)) (tripleCube y s) (skeleton n y s) ^ q ∂LQGDimension.ExistAsm.stdP ≤
        ENNReal.ofReal Csk := by
    intro y
    have hSU : Boundary.skeleton y s n ⊆ tripleCube y s := by
      refine iUnion₂_subset fun p hp => ?_
      refine (Boundary.box_subset_nbhd _ _ hs0).trans ?_
      refine (Boundary.skelFace_nbhd_subset y hs0.le hn1 (Boundary.mem_skelIdx.1 hp) s).trans ?_
      rw [Boundary.nbhd_cube_eq_tripleCube]
    have hfin : ∫⁻ ω, diamIn (D (Field.fieldX LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) ω))
        (tripleCube y s) (Boundary.skeleton y s n) ^ q ∂LQGDimension.ExistAsm.stdP < ⊤ :=
      Boundary.lintegral_diamIn_union_rpow_lt_top hd hξ hD hW₀ (Boundary.skelIdx d n) (Boundary.skelCorner y s n)
        (Boundary.skelSide s) (fun p _ => Boundary.skelSide_nonneg hs0.le p)
        (Boundary.isPreconnected_skeleton hd y hs0.le hn1) hq hq' (fun p _ => Boundary.boxDim_skelSide_lt hd hχ s p)
        (Scale.isOpen_tripleCube y s) hSU
    refine ⟨(∫⁻ ω, diamIn (D (Field.fieldX LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) ω))
        (tripleCube y s) (Boundary.skeleton y s n) ^ q ∂LQGDimension.ExistAsm.stdP).toReal, ?_⟩
    rw [ENNReal.ofReal_toReal hfin.ne]
    exact lintegral_mono fun ω => ENNReal.rpow_le_rpow
      (Scale.diamIn_mono_set _ _ (Boundary.iUnion_frontier_children_subset_skeleton y hs0.le hn1)) hq.le
  obtain ⟨Csx, hCsx⟩ := hskel x
  obtain ⟨Csx', hCsx'⟩ := hskel x'
  -- constants
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h2a : (2 : ℝ≥0∞) ^ (R - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) h2
  have h2b : (2 : ℝ≥0∞) ^ R ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) h2
  have hnd : ((n : ℝ≥0∞) ^ d) ^ R ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))
  have hNR : ((S.card : ℕ) : ℝ≥0∞) ^ (R - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
  set Kx : ℝ≥0∞ := max 1 (ENNReal.ofReal (2 ^ q) * ENNReal.ofReal Csx) with hKx
  set Kx' : ℝ≥0∞ := max 1 (ENNReal.ofReal (2 ^ q) * ENNReal.ofReal Csx') with hKx'
  set F4 : ℝ≥0∞ := ENNReal.ofReal (4 ^ a) + ENNReal.ofReal (4 ^ b) with hF4
  have hKxt : Kx ≠ ⊤ := (max_lt ENNReal.one_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ENNReal.ofReal_lt_top)).ne
  have hKxt' : Kx' ≠ ⊤ := (max_lt ENNReal.one_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ENNReal.ofReal_lt_top)).ne
  have hF4t : F4 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  set Ktot : ℝ≥0∞ := 2 ^ (R - 1) * (2 ^ (R - 1) * (((n : ℝ≥0∞) ^ d) ^ R * Kx + ((n : ℝ≥0∞) ^ d) ^ R * Kx') +
      2 ^ R * (((S.card : ℕ) : ℝ≥0∞) ^ (R - 1) * ∑ kj ∈ S, ENNReal.ofReal (Cf kj) * F4)) with hKtot
  have hKtot_ne : Ktot ≠ ⊤ := by
    refine ENNReal.mul_ne_top h2a (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top h2a (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top hnd hKxt, ENNReal.mul_ne_top hnd hKxt'⟩), ENNReal.mul_ne_top h2b
      (ENNReal.mul_ne_top hNR ?_)⟩)
    exact ENNReal.sum_ne_top.2 fun kj _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF4t
  refine ⟨Ktot.toReal, ENNReal.toReal_nonneg, fun ε hε => ?_⟩
  rw [ENNReal.ofReal_toReal hKtot_ne, ← lintegral_pair_eq_pairL hD hW₀ x x' hs0 R ε]
  -- measurability
  set X := Field.fieldX LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) with hX
  have hGm : AEMeasurable (fun ω => D (X ω)) LQGDimension.ExistAsm.stdP :=
    (hD.measurable.comp (Field.measurable_fieldX hW₀)).aemeasurable
  have hGL := Field.ae_isLength_fieldX hD hW₀
  have hI : ∀ y : Fin d → ℝ, AEMeasurable (fun ω => skelIndS (D (X ω)) y s n ε) LQGDimension.ExistAsm.stdP :=
    fun y => (Measurable.ite measurableSet_Ioi measurable_const measurable_const).comp_aemeasurable
      (Boundary.aemeasurable_diamIn_fieldX hD hW₀ (Scale.isOpen_tripleCube y s)
        ((Scale.skeleton_subset_cube hs0.le).trans (Scale.cube_subset_tripleCube hs0)))
  have hY : ∀ kj : (Fin d → ℕ) × (Fin d → ℕ), AEMeasurable (fun ω =>
      min (cubeExcess (D (X ω)) (ε / 4) (subCorner x s n 1 kj.1) (s / (n : ℝ) ^ 1))
        (cubeExcess (D (X ω)) (ε / 4) (subCorner x' s n 1 kj.2) (s / (n : ℝ) ^ 1)) ^ R)
      LQGDimension.ExistAsm.stdP :=
    fun kj => ((Scale.aemeasurable_cubeExcess hGm hGL (ε / 4) _ hσ0).min
      (Scale.aemeasurable_cubeExcess hGm hGL (ε / 4) _ hσ0)).pow_const R
  have hIx : AEMeasurable (fun ω => ((n : ℝ≥0∞) ^ d) ^ R * skelIndS (D (X ω)) x s n ε)
      LQGDimension.ExistAsm.stdP := aemeasurable_const.mul (hI x)
  have hAm : AEMeasurable (fun ω => (2 : ℝ≥0∞) ^ (R - 1) * (((n : ℝ≥0∞) ^ d) ^ R * skelIndS (D (X ω)) x s n ε +
      ((n : ℝ≥0∞) ^ d) ^ R * skelIndS (D (X ω)) x' s n ε)) LQGDimension.ExistAsm.stdP :=
    aemeasurable_const.mul (hIx.add (aemeasurable_const.mul (hI x')))
  -- the three bounds
  have hbx : ∫⁻ ω, skelIndS (D (X ω)) x s n ε ∂LQGDimension.ExistAsm.stdP ≤ Kx * wE a b ε :=
    lintegral_ind_le (fun ω => diamIn (D (X ω)) (tripleCube x s) (skeleton n x s)) hq hCsx hε ha hb haq hbq
  have hbx' : ∫⁻ ω, skelIndS (D (X ω)) x' s n ε ∂LQGDimension.ExistAsm.stdP ≤ Kx' * wE a b ε :=
    lintegral_ind_le (fun ω => diamIn (D (X ω)) (tripleCube x' s) (skeleton n x' s)) hq hCsx' hε ha hb haq hbq
  have hbY : ∀ kj ∈ S, ∫⁻ ω, min (cubeExcess (D (X ω)) (ε / 4) (subCorner x s n 1 kj.1) (s / (n : ℝ) ^ 1))
      (cubeExcess (D (X ω)) (ε / 4) (subCorner x' s n 1 kj.2) (s / (n : ℝ) ^ 1)) ^ R ∂LQGDimension.ExistAsm.stdP ≤
        ENNReal.ofReal (Cf kj) * (F4 * wE a b ε) := by
    intro kj hkj
    rw [lintegral_pair_eq_pairL hD hW₀ _ _ hσ0 R (ε / 4)]
    calc _ ≤ ENNReal.ofReal (Cf kj) * wE a b (ε / 4) := hCf kj hkj (ε / 4) (by positivity)
      _ ≤ _ := by gcongr; exact wE_div_le hε (by norm_num : (0 : ℝ) < 4)
  calc ∫⁻ ω, min (cubeExcess (D (X ω)) ε x s) (cubeExcess (D (X ω)) ε x' s) ^ R ∂LQGDimension.ExistAsm.stdP
      ≤ ∫⁻ ω, (2 ^ (R - 1) * (2 ^ (R - 1) * (((n : ℝ≥0∞) ^ d) ^ R * skelIndS (D (X ω)) x s n ε +
          ((n : ℝ≥0∞) ^ d) ^ R * skelIndS (D (X ω)) x' s n ε) +
          2 ^ R * (((S.card : ℕ) : ℝ≥0∞) ^ (R - 1) * ∑ kj ∈ S,
            min (cubeExcess (D (X ω)) (ε / 4) (subCorner x s n 1 kj.1) (s / (n : ℝ) ^ 1))
              (cubeExcess (D (X ω)) (ε / 4) (subCorner x' s n 1 kj.2) (s / (n : ℝ) ^ 1)) ^ R)))
          ∂LQGDimension.ExistAsm.stdP :=
        lintegral_mono fun ω => pair_rpow_le_children (D (X ω)) x x' hs0 hn0 hε.le hR
    _ = 2 ^ (R - 1) * (2 ^ (R - 1) * (((n : ℝ≥0∞) ^ d) ^ R *
          ∫⁻ ω, skelIndS (D (X ω)) x s n ε ∂LQGDimension.ExistAsm.stdP +
          ((n : ℝ≥0∞) ^ d) ^ R * ∫⁻ ω, skelIndS (D (X ω)) x' s n ε ∂LQGDimension.ExistAsm.stdP) +
          2 ^ R * (((S.card : ℕ) : ℝ≥0∞) ^ (R - 1) * ∑ kj ∈ S,
            ∫⁻ ω, min (cubeExcess (D (X ω)) (ε / 4) (subCorner x s n 1 kj.1) (s / (n : ℝ) ^ 1))
              (cubeExcess (D (X ω)) (ε / 4) (subCorner x' s n 1 kj.2) (s / (n : ℝ) ^ 1)) ^ R
                ∂LQGDimension.ExistAsm.stdP)) := by
        rw [lintegral_const_mul' _ _ h2a, lintegral_add_left' hAm]
        simp only [lintegral_const_mul' _ _ h2a, lintegral_const_mul' _ _ h2b, lintegral_const_mul' _ _ hnd,
          lintegral_const_mul' _ _ hNR, lintegral_add_left' hIx, lintegral_finsetSum' _ fun kj _ => hY kj]
    _ ≤ 2 ^ (R - 1) * (2 ^ (R - 1) * (((n : ℝ≥0∞) ^ d) ^ R * (Kx * wE a b ε) +
          ((n : ℝ≥0∞) ^ d) ^ R * (Kx' * wE a b ε)) +
          2 ^ R * (((S.card : ℕ) : ℝ≥0∞) ^ (R - 1) * ∑ kj ∈ S, ENNReal.ofReal (Cf kj) * (F4 * wE a b ε))) := by
        gcongr with kj hkj
        exact hbY kj hkj
    _ = Ktot * wE a b ε := by
        have e : ∑ kj ∈ S, ENNReal.ofReal (Cf kj) * (F4 * wE a b ε) =
            (∑ kj ∈ S, ENNReal.ofReal (Cf kj) * F4) * wE a b ε := by
          rw [Finset.sum_mul]; simp only [mul_assoc]
        rw [e, hKtot]
        ring

end Law

/-! ## All sides and all exponents `R ∈ (1, R₀]` -/

/-- **The pair bound for congruent separated cubes**, law form (nodes `MK:lem8.1#side-le-one`, `#side-gt-one`). -/
theorem side_bound [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) {q : ℝ} (hq : γ / ξ < q)
    (hq2 : q < 2 * γ / ξ) (hqχ : (d : ℝ) - 1 < Coarse.chi ξ γ q) {rb : ℝ} (hrb : γ / ξ < rb)
    (hmom : ∀ r p : ℝ, γ / ξ < r → r < rb → 0 < p → p < (γ / ξ) / r → ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ →
      ∫⁻ h, excB 0 1 (D h, ρ) ^ p ∂(Field.fieldXLaw d) ≤
        ENNReal.ofReal (C * min (ρ ^ (-(p * (γ / ξ)))) (ρ ^ (-(p * r))))) :
    ∃ R₀ lam : ℝ, 1 < R₀ ∧ γ / ξ < lam ∧ ∀ R : ℝ, 1 < R → R ≤ R₀ → ∀ x x' : Fin d → ℝ, ∀ s : ℝ, 0 < s →
      (∃ i, s ≤ |x' i - x i|) → ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
        pairL D x x' s R ε ≤ ENNReal.ofReal C * wE (R * (γ / ξ)) (R * lam) ε := by
  obtain ⟨R₀, lam, hR₀, hlam, hRq, C₀, hC₀, hcore⟩ := unit_core hd hγ hγd hξ hD hq hq2 hqχ hrb hmom
  have hΔ : 1 < γ / ξ := one_lt_gamma_div_xi_crit hd hγ hγd hξ hD
  have hR₀0 : 0 < R₀ := by linarith
  have hlam0 : 0 < lam := by linarith
  have ha : 0 ≤ R₀ * (γ / ξ) := mul_nonneg hR₀0.le (by linarith)
  have hb : 0 ≤ R₀ * lam := mul_nonneg hR₀0.le hlam0.le
  have haq : R₀ * (γ / ξ) ≤ q := (mul_le_mul_of_nonneg_left hlam.le hR₀0.le).trans hRq.le
  have hq0 : 0 < q := by linarith
  have hsmall : ∀ x x' : Fin d → ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 → (∃ i, s ≤ |x' i - x i|) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → pairL D x x' s R₀ ε ≤ ENNReal.ofReal C * wE (R₀ * (γ / ξ)) (R₀ * lam) ε :=
    fun x x' s hs hs1 hsep => pairL_le_of_le_one hD hξ hR₀0.le hC₀ hcore hs hs1 hsep
  have hall : ∀ x x' : Fin d → ℝ, ∀ s : ℝ, 0 < s → (∃ i, s ≤ |x' i - x i|) → ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      pairL D x x' s R₀ ε ≤ ENNReal.ofReal C * wE (R₀ * (γ / ξ)) (R₀ * lam) ε := by
    intro x x' s hs hsep
    rcases le_or_gt s 1 with hs1 | hs1
    · exact hsmall x x' s hs hs1 hsep
    · exact pairL_le_of_one_lt hd hD hξ hR₀.le ha hb haq hRq.le hq0 hq2 hqχ hsmall hs1 hsep
  refine ⟨R₀, lam, hR₀, hlam, fun R hR hRR₀ x x' s hs hsep => ?_⟩
  obtain ⟨C, hC, hbd⟩ := hall x x' s hs hsep
  refine ⟨C ^ (R / R₀), Real.rpow_nonneg hC _, fun ε hε => ?_⟩
  have hθ : 0 ≤ R / R₀ := div_nonneg (by linarith) hR₀0.le
  have e1 : R₀ * (γ / ξ) * (R / R₀) = R * (γ / ξ) := by field_simp
  have e2 : R₀ * lam * (R / R₀) = R * lam := by field_simp
  calc pairL D x x' s R ε ≤ (pairL D x x' s R₀ ε) ^ (R / R₀) :=
        lintegral_rpow_le_of_le (measurable_pairL_integrand hD x x' s ε).aemeasurable (by linarith) hRR₀
    _ ≤ (ENNReal.ofReal C * wE (R₀ * (γ / ξ)) (R₀ * lam) ε) ^ (R / R₀) := ENNReal.rpow_le_rpow (hbd ε hε) hθ
    _ = _ := by rw [ofReal_mul_wE_rpow hC hε hθ, e1, e2]

end CriticalCase.MK.Crit.L81

/-! ## The conditional headline -/

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric
open MinkowskiContent.Endgame (cube tripleCube HasContent HasOpenContent IsDyadicUnion)
open MinkowskiContent.Field (fieldX couplingF wnScale)
open MinkowskiContent.Coarse (chi)

variable {d : ℕ}

set_option linter.unusedVariables false in
/-- **L81, conditional** (plan rule D-6): Lemma 8.1 at `δ = 0` for congruent cubes of every common side, with the Weyl
factor, given TT-2's plan headline `lintegral_cubeExcess_rpow_le_frac` (binder `hTT2`, verbatim). PAR
(`exists_boundary_params_crit`) is used outright. The headline `lemma81_crit` is
`lemma81_crit_of lintegral_cubeExcess_rpow_le_frac hd hγ hγd hξ hD` once TT-2 lands. -/
theorem lemma81_crit_of
    (hTT2 : ∀ [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
      (hξ : 0 < ξ) {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D),
      ∃ rb : ℝ, γ / ξ < rb ∧ ∀ r p : ℝ, γ / ξ < r → r < rb → 0 < p → p < (γ / ξ) / r →
        ∀ (a : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
          ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube a ℓ, |g x| ≤ L) → ∀ ε : ℝ, 0 < ε →
            ∫⁻ ω, Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε a ℓ ^ p ∂P ≤
              ENNReal.ofReal (C * Real.exp (C * L) * min (ε ^ (-(p * (γ / ξ)))) (ε ^ (-(p * r)))))
    [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) :
    ∃ R₀ lam : ℝ, 1 < R₀ ∧ γ / ξ < lam ∧ ∀ R : ℝ, 1 < R → R ≤ R₀ → ∀ (a a' : Fin d → ℝ) (s : ℝ), 0 < s →
      Disjoint (interior (cube a s)) (interior (cube a' s)) → ∃ C : ℝ, 0 ≤ C ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube a s ∪ tripleCube a' s, |g x| ≤ L) → ∀ ε : ℝ, 0 < ε →
          ∫⁻ ω, min (Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε a s)
              (Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε a' s) ^ R ∂P ≤
            ENNReal.ofReal (C * Real.exp (C * L) * min (ε ^ (-(R * (γ / ξ)))) (ε ^ (-(R * lam)))) := by
  have hΔ : 1 < γ / ξ := one_lt_gamma_div_xi_crit hd hγ hγd hξ hD
  obtain ⟨q, -, -, hq, hq2, hqd, -⟩ := exists_boundary_params_crit hd hγ hγd hξ hΔ
  have hΔ0 : 0 < γ / ξ := by linarith
  have hqχ : (d : ℝ) - 1 < chi ξ γ q := by
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    refine lt_of_le_of_lt ?_ hqd
    rw [le_div_iff₀ hΔ0]
    exact mul_le_mul_of_nonneg_left hq.le hd1
  obtain ⟨rb, hrb, hTT⟩ := hTT2 hd hγ hγd hξ hD
  have hmom := L81.hmom_of_tt2 hD hTT
  obtain ⟨R₀, lam, hR₀, hlam, hside⟩ := L81.side_bound hd hγ hγd hξ hD hq hq2 hqχ hrb hmom
  refine ⟨R₀, lam, hR₀, hlam, fun R hR hRR₀ a a' s hs hdisj => ?_⟩
  obtain ⟨C, hC, hbd⟩ := hside R hR hRR₀ a a' s hs (L81.exists_le_abs_sub_of_disjoint hdisj)
  have hR0 : 0 < R := by linarith
  have hlam0 : 0 < lam := by linarith
  set K : ℝ := ξ * R * (γ / ξ + lam) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max (2 * C) K, le_max_of_le_left (by positivity), ?_⟩
  intro Ω _ P W hW g L hL hg ε hε
  have hP := hW.isProbabilityMeasure
  have hga : ∀ x ∈ tripleCube a s, ξ * g x ≤ ξ * L := fun x hx =>
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hg x (Or.inl hx))) hξ.le
  have hga' : ∀ x ∈ tripleCube a' s, ξ * g x ≤ ξ * L := fun x hx =>
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hg x (Or.inr hx))) hξ.le
  have hexpb := Real.exp_pos (ξ * L)
  have hε' : 0 < ε / Real.exp (ξ * L) := div_pos hε hexpb
  have hE1 : Real.exp (ξ * L) ^ (R * (γ / ξ)) ≤ Real.exp (K * L) := by
    rw [← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ ξ * R * lam * L := mul_nonneg (mul_nonneg (mul_nonneg hξ.le hR0.le) hlam0.le) hL
    rw [hK]; nlinarith
  have hE2 : Real.exp (ξ * L) ^ (R * lam) ≤ Real.exp (K * L) := by
    rw [← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ ξ * R * (γ / ξ) * L := mul_nonneg (mul_nonneg (mul_nonneg hξ.le hR0.le) hΔ0.le) hL
    rw [hK]; nlinarith
  have hmin0 : 0 ≤ min (ε ^ (-(R * (γ / ξ)))) (ε ^ (-(R * lam))) :=
    le_min (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hε.le _)
  calc ∫⁻ ω, min (Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε a s)
        (Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε a' s) ^ R ∂P
      ≤ ∫⁻ ω, min (Scale.cubeExcess (D (fieldX P W ω)) (ε / Real.exp (ξ * L)) a s)
          (Scale.cubeExcess (D (fieldX P W ω)) (ε / Real.exp (ξ * L)) a' s) ^ R ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [Scale.cubeExcess_addFun_le hD hW] with ω hω
        exact ENNReal.rpow_le_rpow (min_le_min (hω g _ a s hs hga ε) (hω g _ a' s hs hga' ε)) hR0.le
    _ = L81.pairL D a a' s R (ε / Real.exp (ξ * L)) := L81.lintegral_pair_eq_pairL hD hW a a' hs R _
    _ ≤ ENNReal.ofReal C * L81.wE (R * (γ / ξ)) (R * lam) (ε / Real.exp (ξ * L)) := hbd _ hε'
    _ ≤ ENNReal.ofReal C * ((ENNReal.ofReal (Real.exp (ξ * L) ^ (R * (γ / ξ))) +
          ENNReal.ofReal (Real.exp (ξ * L) ^ (R * lam))) * L81.wE (R * (γ / ξ)) (R * lam) ε) := by
        gcongr; exact L81.wE_div_le hε hexpb
    _ ≤ ENNReal.ofReal C * ((ENNReal.ofReal (Real.exp (K * L)) + ENNReal.ofReal (Real.exp (K * L))) *
          L81.wE (R * (γ / ξ)) (R * lam) ε) := by
        gcongr
    _ = ENNReal.ofReal (2 * C * Real.exp (K * L) * min (ε ^ (-(R * (γ / ξ)))) (ε ^ (-(R * lam)))) := by
        rw [L81.wE, ← ENNReal.ofReal_min, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le), ← ENNReal.ofReal_mul hC]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (max (2 * C) K * Real.exp (max (2 * C) K * L) *
          min (ε ^ (-(R * (γ / ξ)))) (ε ^ (-(R * lam)))) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hL)) (Real.exp_pos _).le
          (le_max_of_le_left (by positivity))) hmin0)

end CriticalCase.MK.Crit
