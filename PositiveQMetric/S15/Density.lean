import PositiveQMetric.S15.Queue
import PositiveQMetric.Field.AnnularBlock
import PositiveQMetric.S15.Inputs

/-!
# Exponential estimates for capped span envelopes

SV-15.15, Lemma 13.14, paper text lines 3453–3463. The estimates below
apply the full nonnegative functional block inequality to measurable local
functions. Marginal moments alone are never used as a substitute for that
inequality. All finite-start and finite-grid prefactors remain explicit.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S15

theorem ofReal_exp_rpow (x t : ℝ) :
    (ENNReal.ofReal (Real.exp x)) ^ t = ENNReal.ofReal (Real.exp (x * t)) := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]

theorem prod_ofReal_exp {ι : Type*} (I : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ I, ENNReal.ofReal (Real.exp (f i))) =
      ENNReal.ofReal (Real.exp (∑ i ∈ I, f i)) := by
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos (f i)).le),
    Real.exp_sum]

theorem ofReal_exp_add (x y : ℝ) :
    ENNReal.ofReal (Real.exp (x + y)) =
      ENNReal.ofReal (Real.exp x) * ENNReal.ofReal (Real.exp y) := by
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Carrier adapter for the proved nonnegative-real block inequality.
Zero moments force a zero product; an infinite moment makes the bound
trivial unless another moment is zero; otherwise all variables have
finite values almost surely and their real representatives suffice. -/
theorem block_real_to_ennreal {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Countable ι] (localSigma : ι → MeasurableSpace Ω)
    (hSigma : ∀ i, localSigma i ≤ ‹MeasurableSpace Ω›) (I : Finset ι)
    {p : ℝ} (hp : 0 < p)
    (hreal : ∀ F : ι → Ω → ℝ,
      (∀ i ∈ I, Measurable[localSigma i] (F i)) →
      (∀ i ∈ I, ∀ ω, 0 ≤ F i ω) →
      (∫⁻ ω, ENNReal.ofReal (∏ i ∈ I, F i ω) ∂μ) ≤
        ∏ i ∈ I, (∫⁻ ω, ENNReal.ofReal (F i ω) ^ p ∂μ) ^ (1 / p))
    (F : ι → Ω → ℝ≥0∞) (hF : ∀ i ∈ I, Measurable[localSigma i] (F i)) :
    (∫⁻ ω, ∏ i ∈ I, F i ω ∂μ) ≤
      ∏ i ∈ I, (∫⁻ ω, F i ω ^ p ∂μ) ^ (1 / p) := by
  classical
  have hFm (i : ι) (hi : i ∈ I) : Measurable (F i) := (hF i hi).mono (hSigma i) le_rfl
  by_cases hz : ∃ i ∈ I, (∫⁻ ω, F i ω ^ p ∂μ) = 0
  · obtain ⟨i, hi, hzero⟩ := hz
    have hae := (lintegral_eq_zero_iff ((hFm i hi).pow_const p)).mp hzero
    have hprod : (fun ω => ∏ j ∈ I, F j ω) =ᵐ[μ] 0 := by
      filter_upwards [hae] with ω hω
      have hFi : F i ω = 0 := (ENNReal.rpow_eq_zero_iff_of_pos hp).mp hω
      exact Finset.prod_eq_zero hi hFi
    rw [lintegral_congr_ae hprod]
    simp
  · have hnonzero (i : ι) (hi : i ∈ I) : (∫⁻ ω, F i ω ^ p ∂μ) ≠ 0 := by
      intro h0
      exact hz ⟨i, hi, h0⟩
    by_cases ht : ∃ i ∈ I, (∫⁻ ω, F i ω ^ p ∂μ) = ∞
    · obtain ⟨i, hi, htop⟩ := ht
      have hroot (j : ι) (hj : j ∈ I) :
          (∫⁻ ω, F j ω ^ p ∂μ) ^ (1 / p) ≠ 0 := by
        intro h0
        exact hnonzero j hj ((ENNReal.rpow_eq_zero_iff_of_pos (by positivity)).mp h0)
      have hprod : (∏ j ∈ I, (∫⁻ ω, F j ω ^ p ∂μ) ^ (1 / p)) = ∞ := by
        rw [← Finset.prod_erase_mul _ _ hi, htop, ENNReal.top_rpow_of_pos (by positivity)]
        exact ENNReal.mul_top (Finset.prod_ne_zero_iff.mpr
          (fun j hj => hroot j (Finset.mem_erase.mp hj).2))
      rw [hprod]
      exact le_top
    · have hfinite (i : ι) (hi : i ∈ I) : ∀ᵐ ω ∂μ, F i ω ≠ ∞ := by
        have hmoment : (∫⁻ ω, F i ω ^ p ∂μ) ≠ ∞ := by
          intro ht0
          exact ht ⟨i, hi, ht0⟩
        have hae := ae_lt_top' ((hFm i hi).pow_const p).aemeasurable hmoment
        filter_upwards [hae] with ω hω
        exact ((ENNReal.rpow_lt_top_iff_of_pos hp).mp hω).ne
      have hall : ∀ᵐ ω ∂μ, ∀ i ∈ I, F i ω ≠ ∞ := by
        apply ae_all_iff.mpr
        intro i
        by_cases hi : i ∈ I
        · exact (hfinite i hi).mono (fun ω hω _ => hω)
        · exact ae_of_all μ (fun ω h => False.elim (hi h))
      have hb := hreal (fun i ω => (F i ω).toReal)
        (fun i hi => (hF i hi).ennreal_toReal) (fun i hi ω => ENNReal.toReal_nonneg)
      have hleft : (∫⁻ ω, ENNReal.ofReal (∏ i ∈ I, (F i ω).toReal) ∂μ) =
          ∫⁻ ω, ∏ i ∈ I, F i ω ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hall] with ω hω
        rw [ENNReal.ofReal_prod_of_nonneg (fun i hi => ENNReal.toReal_nonneg)]
        exact Finset.prod_congr rfl (fun i hi => ENNReal.ofReal_toReal (hω i hi))
      have hright (i : ι) (hi : i ∈ I) :
          (∫⁻ ω, ENNReal.ofReal (F i ω).toReal ^ p ∂μ) = ∫⁻ ω, F i ω ^ p ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hfinite i hi] with ω hω
        rw [ENNReal.ofReal_toReal hω]
      rw [hleft] at hb
      apply hb.trans_eq
      apply Finset.prod_congr rfl
      intro i hi
      rw [hright i hi]

/-- SV-15.15: specialize the nonnegative annular block inequality to local
exponentials. The full local functional inequality, rather than its
indicator or `[0,1]` special case, is the premise. -/
theorem block_exponential_sum_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (localSigma : ℕ → MeasurableSpace Ω) (I : Finset ℕ)
    {p t κ : ℝ} (hp : 0 < p)
    (hblock : ∀ F : ℕ → Ω → ℝ≥0∞,
      (∀ i ∈ I, Measurable[localSigma i] (F i)) →
      (∫⁻ ω, ∏ i ∈ I, F i ω ∂μ) ≤
        ∏ i ∈ I, (∫⁻ ω, (F i ω) ^ p ∂μ) ^ (1 / p))
    (X : ℕ → Ω → ℝ) (hlocal : ∀ i ∈ I, Measurable[localSigma i] (X i))
    (hmargin : ∀ i ∈ I,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (p * t * X i ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (p * κ))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ i ∈ I, X i ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (κ * I.card)) := by
  have hbound := hblock (fun i ω => ENNReal.ofReal (Real.exp (t * X i ω)))
    (fun i hi => ENNReal.measurable_ofReal.comp ((hlocal i hi).const_mul t).exp)
  have hpow (i : ℕ) (ω : Ω) :
      (ENNReal.ofReal (Real.exp (t * X i ω))) ^ p =
        ENNReal.ofReal (Real.exp (p * t * X i ω)) := by
    rw [ofReal_exp_rpow]
    congr 2
    ring
  simp_rw [hpow] at hbound
  calc
    (∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ i ∈ I, X i ω)) ∂μ) =
        ∫⁻ ω, ∏ i ∈ I, ENNReal.ofReal (Real.exp (t * X i ω)) ∂μ := by
      congr 1
      funext ω
      rw [prod_ofReal_exp, Finset.mul_sum]
    _ ≤ ∏ i ∈ I,
        (∫⁻ ω, ENNReal.ofReal (Real.exp (p * t * X i ω)) ∂μ) ^ (1 / p) := hbound
    _ ≤ ∏ _i ∈ I, (ENNReal.ofReal (Real.exp (p * κ))) ^ (1 / p) :=
      Finset.prod_le_prod (fun i hi => ENNReal.rpow_le_rpow (hmargin i hi) (by positivity))
    _ = _ := by
      have heq : p * κ * (1 / p) = κ := by field_simp
      rw [ofReal_exp_rpow, heq, Finset.prod_const,
        ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2
      ring

/-- SV-15.15: direct specialization of the proved Lemma 2.3 provider to
exponentials on the actual shifted annular restriction sigma fields. The
physical template, displacement allowance and separation precede all
choices of envelope drift and cap. -/
theorem annular_exponential_sum_bound {d : ℕ} (hd : 1 ≤ d)
    {inner outer p : ℝ} (hinner : 0 < inner) (houter : inner < outer) (hp : 1 < p) :
    ∃ centerAllowance : ℝ, 0 < centerAllowance ∧ ∃ L : ℕ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (h : Ω → HigherDimLQGMetric.DistRd d), HigherDimLQGMetric.IsWholeSpaceLGF h μ →
      ∀ (x : Space d) (z : ℕ → Space d) (r : ℕ → ℝ), (∀ i, 0 < r i) →
      (∀ i, r (i + 1) ≤ (1 / 2 : ℝ) ^ L * r i) →
      (∀ i, ‖z i - x‖ ≤ centerAllowance * r i) →
      ∀ (n : ℕ) (U : Fin n → Set (Space d)) (X : Fin n → Ω → ℝ) (t κ : ℝ),
      (∀ i, U i ⊆ HigherDimLQGMetric.ann (z i) (inner * r i) (outer * r i)) →
      (∀ i, Measurable[restrictionSigma h (U i)] (X i)) →
      (∀ i, ∫⁻ ω, ENNReal.ofReal (Real.exp (p * t * X i ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (p * κ))) →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ i, X i ω)) ∂μ) ≤
        ENNReal.ofReal (Real.exp (κ * n)) := by
  obtain ⟨κgeom, hκgeom, L, hblock⟩ := annular_gaussian_block hd hinner houter hp
  refine ⟨κgeom, hκgeom, L, ?_⟩
  intro Ω _ μ _ h hh x z r hr hscale hz n U X t κ hU hXm hmargin
  have h := hblock μ h hh x z r hr hscale hz n U
    (fun i ω => Real.exp (t * X i ω)) hU
    (fun i => ((hXm i).const_mul t).exp) (fun i ω => (Real.exp_pos _).le)
  have hpow (i : Fin n) (ω : Ω) :
      ENNReal.ofReal (Real.exp (t * X i ω)) ^ p =
        ENNReal.ofReal (Real.exp (p * t * X i ω)) := by
    rw [ofReal_exp_rpow]
    congr 2
    ring
  simp_rw [hpow] at h
  have hleft (ω : Ω) : ENNReal.ofReal (∏ i, Real.exp (t * X i ω)) =
      ENNReal.ofReal (Real.exp (t * ∑ i, X i ω)) := by
    rw [← Real.exp_sum, Finset.mul_sum]
  simp_rw [hleft] at h
  apply h.trans
  calc
    (∏ i : Fin n, (∫⁻ ω, ENNReal.ofReal (Real.exp (p * t * X i ω)) ∂μ) ^ p⁻¹) ≤
        ∏ _i : Fin n, (ENNReal.ofReal (Real.exp (p * κ))) ^ p⁻¹ :=
      Finset.prod_le_prod (fun i _ => ENNReal.rpow_le_rpow (hmargin i) (by positivity))
    _ = _ := by
      have heq : p * κ * p⁻¹ = κ := by field_simp
      rw [ofReal_exp_rpow, heq]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2
      ring

/-- Full extended-nonnegative form of the actual shifted annular block
provider. This supplies the exact carrier used by the queue density
calculation, so no literature inequality is assumed there. -/
theorem annular_ennreal_block {d : ℕ} (hd : 1 ≤ d)
    {inner outer p : ℝ} (hinner : 0 < inner) (houter : inner < outer) (hp : 1 < p) :
    ∃ centerAllowance : ℝ, 0 < centerAllowance ∧ ∃ L : ℕ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (h : Ω → HigherDimLQGMetric.DistRd d), HigherDimLQGMetric.IsWholeSpaceLGF h μ →
      ∀ (x : Space d) (z : ℕ → Space d) (r : ℕ → ℝ), (∀ i, 0 < r i) →
      (∀ i, r (i + 1) ≤ (1 / 2 : ℝ) ^ L * r i) →
      (∀ i, ‖z i - x‖ ≤ centerAllowance * r i) →
      ∀ (n : ℕ) (U : Fin n → Set (Space d)) (F : Fin n → Ω → ℝ≥0∞),
      (∀ i, U i ⊆ HigherDimLQGMetric.ann (z i) (inner * r i) (outer * r i)) →
      (∀ i, Measurable[restrictionSigma h (U i)] (F i)) →
      (∫⁻ ω, ∏ i, F i ω ∂μ) ≤
        ∏ i, (∫⁻ ω, F i ω ^ p ∂μ) ^ (1 / p) := by
  obtain ⟨κgeom, hκgeom, L, hblock⟩ := annular_gaussian_block hd hinner houter hp
  refine ⟨κgeom, hκgeom, L, ?_⟩
  intro Ω _ μ _ h hh x z r hr hscale hz n U F hU hFm
  refine block_real_to_ennreal (fun i => restrictionSigma h (U i))
    (fun i => restrictionSigma_le_ambient hh.measurable (U i)) Finset.univ (by linarith)
    ?_ F (fun i _ => hFm i)
  intro G hGm hG0
  simpa only [one_div] using hblock μ h hh x z r hr hscale hz n U G hU
    (fun i => hGm i (Finset.mem_univ i)) (fun i ω => hG0 i (Finset.mem_univ i) ω)

/-- Residue coloring is an actual finite reindexing; its bound is uniform
over the chosen finite block. -/
theorem prod_residue_color {M : Type*} [CommMonoid M] (I : Finset ℕ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (c : Fin ℓ) (f : ℕ → M) :
    (∏ j : Fin (I.sup id + 1),
      if (c : ℕ) + ℓ * (j : ℕ) ∈ I then f ((c : ℕ) + ℓ * (j : ℕ)) else 1) =
      ∏ i ∈ I.filter (fun i => i % ℓ = (c : ℕ)), f i := by
  classical
  rw [← Finset.prod_filter]
  apply Finset.prod_bij (fun (j : Fin (I.sup id + 1)) _ => (c : ℕ) + ℓ * (j : ℕ))
  · intro j hj
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, ?_⟩
    simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt c.isLt]
  · intro j hj k hk heq
    apply Fin.ext
    have hmul : ℓ * (j : ℕ) = ℓ * (k : ℕ) := Nat.add_left_cancel heq
    exact Nat.eq_of_mul_eq_mul_left hℓ hmul
  · intro i hi
    have hiI := (Finset.mem_filter.mp hi).1
    have hiMod := (Finset.mem_filter.mp hi).2
    have hiN : i / ℓ < I.sup id + 1 :=
      (Nat.div_le_self i ℓ).trans_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hiI))
    let j : Fin (I.sup id + 1) := ⟨i / ℓ, hiN⟩
    have heq : (c : ℕ) + ℓ * (j : ℕ) = i := by
      dsimp [j]
      rw [← hiMod]
      exact Nat.mod_add_div i ℓ
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
    simpa only [heq] using hiI
  · intro j hj
    rfl

/-- SV-15.15: the actual separated annular provider gives the full
functional bound for every finite block in a residue color. The number of
colors and physical template are fixed before the envelope contraction.
The hypotheses are concrete radii and common-center conditions. -/
theorem annular_residue_block {d : ℕ} (hd : 1 ≤ d)
    {inner outer p : ℝ} (hinner : 0 < inner) (houter : inner < outer) (hp : 1 < p) :
    ∃ centerAllowance : ℝ, 0 < centerAllowance ∧ ∃ L : ℕ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (h : Ω → HigherDimLQGMetric.DistRd d), HigherDimLQGMetric.IsWholeSpaceLGF h μ →
      ∀ (x : Space d) (z : ℕ → Space d) (r : ℕ → ℝ), (∀ i, 0 < r i) →
      ∀ (ℓ : ℕ), 0 < ℓ →
      (∀ (c : Fin ℓ) i, r ((c : ℕ) + ℓ * (i + 1)) ≤
        (1 / 2 : ℝ) ^ L * r ((c : ℕ) + ℓ * i)) →
      (∀ i, ‖z i - x‖ ≤ centerAllowance * r i) →
      ∀ (U : ℕ → Set (Space d)),
      (∀ i, U i ⊆ HigherDimLQGMetric.ann (z i) (inner * r i) (outer * r i)) →
      ∀ (I : Finset ℕ) (c : Fin ℓ) (F : ℕ → Ω → ℝ≥0∞),
      (∀ i ∈ I.filter (fun i => i % ℓ = (c : ℕ)),
        Measurable[restrictionSigma h (U i)] (F i)) →
      (∫⁻ ω, ∏ i ∈ I.filter (fun i => i % ℓ = (c : ℕ)), F i ω ∂μ) ≤
        ∏ i ∈ I.filter (fun i => i % ℓ = (c : ℕ)),
          (∫⁻ ω, F i ω ^ p ∂μ) ^ (1 / p) := by
  obtain ⟨κ, hκ, L, hblock⟩ := annular_ennreal_block hd hinner houter hp
  refine ⟨κ, hκ, L, ?_⟩
  intro Ω _ μ _ h hh x z r hr ℓ hℓ hsep hz U hU I c F hFm
  let f (j : Fin (I.sup id + 1)) (ω : Ω) :=
    if (c : ℕ) + ℓ * (j : ℕ) ∈ I then F ((c : ℕ) + ℓ * (j : ℕ)) ω else 1
  have hlocal (j : Fin (I.sup id + 1)) :
      Measurable[restrictionSigma h (U ((c : ℕ) + ℓ * (j : ℕ)))] (f j) := by
    dsimp [f]
    split_ifs with hj
    · apply hFm
      refine Finset.mem_filter.mpr ⟨hj, ?_⟩
      simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt c.isLt]
    · exact measurable_const
  have hb := hblock μ h hh x (fun i => z ((c : ℕ) + ℓ * i))
    (fun i => r ((c : ℕ) + ℓ * i)) (fun i => hr _) (hsep c)
    (fun i => hz _) (I.sup id + 1)
    (fun i => U ((c : ℕ) + ℓ * (i : ℕ))) f (fun i => hU _) hlocal
  have hleft (ω : Ω) : (∏ j, f j ω) =
      ∏ i ∈ I.filter (fun i => i % ℓ = (c : ℕ)), F i ω :=
    prod_residue_color I hℓ c (fun i => F i ω)
  have hright : (∏ j : Fin (I.sup id + 1), (∫⁻ ω, f j ω ^ p ∂μ) ^ (1 / p)) =
      ∏ i ∈ I.filter (fun i => i % ℓ = (c : ℕ)),
        (∫⁻ ω, F i ω ^ p ∂μ) ^ (1 / p) := by
    have heq (j : Fin (I.sup id + 1)) : (∫⁻ ω, f j ω ^ p ∂μ) ^ (1 / p) =
        if (c : ℕ) + ℓ * (j : ℕ) ∈ I then
          (∫⁻ ω, F ((c : ℕ) + ℓ * (j : ℕ)) ω ^ p ∂μ) ^ (1 / p) else 1 := by
      by_cases hj : (c : ℕ) + ℓ * (j : ℕ) ∈ I <;> simp [f, hj]
    simp_rw [heq]
    exact prod_residue_color I hℓ c (fun i => (∫⁻ ω, F i ω ^ p ∂μ) ^ (1 / p))
  simpa only [hleft, hright] using hb

/-- One higher exponential moment gives a uniform tail estimate for the
positive part. This is the quantitative truncation in SV-15.15. -/
theorem exp_posPart_tail_le {W t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) :
    Real.exp (t * max (W - b) 0) ≤
      1 + Real.exp (-b) * Real.exp ((t + 1) * W) := by
  by_cases h : W ≤ b
  · rw [max_eq_right (by linarith)]
    simp only [mul_zero, Real.exp_zero]
    exact le_add_of_nonneg_right (by positivity)
  · rw [max_eq_left (by linarith)]
    have hexp : Real.exp (t * (W - b)) ≤
        Real.exp (-b) * Real.exp ((t + 1) * W) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg ht hb]
    linarith

/-- SV-15.15: integrating the preceding bound preserves the explicit
uniform prefactor. This lemma has no independence premise. -/
theorem posPart_tail_exponential_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ℝ}
    (hW : Measurable W) {t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) {M : ℝ≥0∞}
    (hM : ∫⁻ ω, ENNReal.ofReal (Real.exp ((t + 1) * W ω)) ∂μ ≤ M) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * max (W ω - b) 0)) ∂μ ≤
      1 + ENNReal.ofReal (Real.exp (-b)) * M := by
  calc
    (∫⁻ ω, ENNReal.ofReal (Real.exp (t * max (W ω - b) 0)) ∂μ) ≤
        ∫⁻ ω, 1 + ENNReal.ofReal (Real.exp (-b)) *
          ENNReal.ofReal (Real.exp ((t + 1) * W ω)) ∂μ := by
      apply lintegral_mono
      intro ω
      dsimp only
      have h := ENNReal.ofReal_le_ofReal (exp_posPart_tail_le (W := W ω) ht hb)
      rw [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity),
        ENNReal.ofReal_one, ENNReal.ofReal_mul (Real.exp_pos (-b)).le] at h
      exact h
    _ = 1 + ENNReal.ofReal (Real.exp (-b)) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp ((t + 1) * W ω)) ∂μ := by
      rw [lintegral_add_left measurable_const,
        lintegral_const_mul _ (by fun_prop)]
      simp
    _ ≤ _ := by gcongr

/-- SV-15.15: the normalized core moment at order `u` controls the
exponential moment of `W = log(2(1+Y))`. This makes the use of all core
moments explicit and does not assert local measurability. -/
theorem log_core_exponential_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : AEMeasurable Y μ) (hY0 : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    {u : ℝ} (hu : 1 ≤ u) {M : ℝ≥0∞}
    (hM : ∫⁻ ω, (ENNReal.ofReal |Y ω|) ^ u ∂μ ≤ M) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (u * Real.log (2 * (1 + Y ω)))) ∂μ ≤
      (2 : ℝ≥0∞) ^ u * (2 : ℝ≥0∞) ^ (u - 1) * (1 + M) := by
  have hpoint : ∀ᵐ ω ∂μ,
      ENNReal.ofReal (Real.exp (u * Real.log (2 * (1 + Y ω)))) ≤
        (2 : ℝ≥0∞) ^ u * (2 : ℝ≥0∞) ^ (u - 1) *
          (1 + (ENNReal.ofReal |Y ω|) ^ u) := by
    filter_upwards [hY0] with ω hω
    have hpos : 0 < 2 * (1 + Y ω) := by positivity
    have heq : ENNReal.ofReal (Real.exp (u * Real.log (2 * (1 + Y ω)))) =
        (2 * (1 + ENNReal.ofReal (Y ω))) ^ u := by
      rw [mul_comm u, Real.exp_mul, Real.exp_log hpos,
        ← ENNReal.ofReal_rpow_of_pos hpos,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_add (by norm_num) hω, ENNReal.ofReal_one]
    rw [heq, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), abs_of_nonneg hω]
    calc
      (2 : ℝ≥0∞) ^ u * (1 + ENNReal.ofReal (Y ω)) ^ u ≤
          (2 : ℝ≥0∞) ^ u * ((2 : ℝ≥0∞) ^ (u - 1) *
            ((1 : ℝ≥0∞) ^ u + (ENNReal.ofReal (Y ω)) ^ u)) :=
        mul_le_mul_right (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hu) _
      _ = _ := by simp only [ENNReal.one_rpow, mul_assoc]
  calc
    (∫⁻ ω, ENNReal.ofReal (Real.exp (u * Real.log (2 * (1 + Y ω)))) ∂μ) ≤
        ∫⁻ ω, (2 : ℝ≥0∞) ^ u * (2 : ℝ≥0∞) ^ (u - 1) *
          (1 + (ENNReal.ofReal |Y ω|) ^ u) ∂μ := lintegral_mono_ae hpoint
    _ = (2 : ℝ≥0∞) ^ u * (2 : ℝ≥0∞) ^ (u - 1) *
        (1 + ∫⁻ ω, (ENNReal.ofReal |Y ω|) ^ u ∂μ) := by
      rw [lintegral_const_mul'' _ (by fun_prop), lintegral_add_left measurable_const]
      simp
    _ ≤ _ := by gcongr

/-- Choose the queue cap after fixing the moment order and its (possibly
large) finite core-moment constant. -/
theorem exists_exponential_tail_cap {M K : ℝ} (hM : 0 ≤ M) (hK : 0 < K) :
    ∃ b : ℝ, 0 ≤ b ∧ 1 + Real.exp (-b) * M ≤ Real.exp K := by
  by_cases hM0 : M = 0
  · refine ⟨0, le_rfl, ?_⟩
    simp only [hM0, mul_zero, add_zero]
    exact (Real.one_lt_exp_iff.mpr hK).le
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    have hden : 0 < Real.exp K - 1 := by linarith [Real.one_lt_exp_iff.mpr hK]
    let b := max 0 (Real.log (M / (Real.exp K - 1)))
    refine ⟨b, le_max_left _ _, ?_⟩
    have hb : Real.log (M / (Real.exp K - 1)) ≤ b := le_max_right _ _
    have he : Real.exp (-b) ≤ (M / (Real.exp K - 1))⁻¹ := by
      calc
        Real.exp (-b) ≤ Real.exp (-Real.log (M / (Real.exp K - 1))) :=
          Real.exp_le_exp.mpr (neg_le_neg hb)
        _ = _ := by rw [Real.exp_neg, Real.exp_log (div_pos hMpos hden)]
    have hm := mul_le_mul_of_nonneg_right he hM
    have heq : (M / (Real.exp K - 1))⁻¹ * M = Real.exp K - 1 := by field_simp
    rw [heq] at hm
    linarith

/-- SV-15.15: all normalized core moments imply uniformly small local
tail exponential moments after the cap is chosen. The order of choices
does not require core-moment constants uniform in the core coefficient. -/
theorem exists_log_core_tail_cap {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hY : ∀ k, Measurable (Y k)) (hY0 : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ Y k ω)
    (hmom : ∀ (u : ℝ), 1 ≤ u → ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ k,
      ∫⁻ ω, (ENNReal.ofReal |Y k ω|) ^ u ∂μ ≤ M)
    {t K : ℝ} (ht : 0 ≤ t) (hK : 0 < K) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ k,
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (t * max (Real.log (2 * (1 + Y k ω)) - b) 0)) ∂μ ≤
          ENNReal.ofReal (Real.exp K) := by
  obtain ⟨M, hMf, hM⟩ := hmom (t + 1) (by linarith)
  let Mexp : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (t + 1) * (2 : ℝ≥0∞) ^ t * (1 + M)
  have hMexp : Mexp ≠ ∞ := by dsimp [Mexp]; finiteness
  obtain ⟨b, hb, hcap⟩ := exists_exponential_tail_cap ENNReal.toReal_nonneg hK
    (M := Mexp.toReal)
  refine ⟨b, hb, fun k => ?_⟩
  have hcore : ∫⁻ ω, ENNReal.ofReal (Real.exp
      ((t + 1) * Real.log (2 * (1 + Y k ω)))) ∂μ ≤ Mexp := by
    simpa only [add_sub_cancel_right] using
      log_core_exponential_moment (hY k).aemeasurable (hY0 k) (by linarith) (hM k)
  apply (posPart_tail_exponential_moment (by fun_prop) ht hb hcore).trans
  have hcap' := ENNReal.ofReal_le_ofReal hcap
  rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hMexp] at hcap'
  exact hcap'

/-- SV-15.15: ordinary finite Hölder combines a fixed coloring with the
annular block inequality. Its exponent is `p * number_of_colors`, so every
required marginal moment is explicitly paid for. -/
theorem colored_block_exponential_sum_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (localSigma : ℕ → MeasurableSpace Ω)
    (hSigma : ∀ i, localSigma i ≤ ‹MeasurableSpace Ω›)
    (I : Finset ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) (color : ℕ → Fin ℓ)
    {p t κ : ℝ} (hp : 0 < p)
    (hblock : ∀ c : Fin ℓ, ∀ F : ℕ → Ω → ℝ≥0∞,
      (∀ i ∈ I.filter (fun i => color i = c), Measurable[localSigma i] (F i)) →
      (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = c), F i ω ∂μ) ≤
        ∏ i ∈ I.filter (fun i => color i = c),
          (∫⁻ ω, (F i ω) ^ p ∂μ) ^ (1 / p))
    (X : ℕ → Ω → ℝ) (hlocal : ∀ i ∈ I, Measurable[localSigma i] (X i))
    (hmargin : ∀ i ∈ I,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (p * (ℓ : ℝ) * t * X i ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (p * (ℓ : ℝ) * κ))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ i ∈ I, X i ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (κ * I.card)) := by
  classical
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  let Ic (c : Fin ℓ) := I.filter (fun i => color i = c)
  let F (c : Fin ℓ) (ω : Ω) :=
    ENNReal.ofReal (Real.exp ((ℓ : ℝ) * t * ∑ i ∈ Ic c, X i ω))
  have hsum (f : ℕ → ℝ) : (∑ c : Fin ℓ, ∑ i ∈ Ic c, f i) = ∑ i ∈ I, f i := by
    exact Finset.sum_fiberwise_of_maps_to (fun i (_ : i ∈ I) => Finset.mem_univ (color i)) f
  have hcard : (∑ c : Fin ℓ, ((Ic c).card : ℝ)) = I.card := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hsum (fun _ => (1 : ℝ))
  have hFm (c : Fin ℓ) : Measurable (F c) := by
    dsimp [F]
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.exp
    apply Measurable.const_mul
    exact Finset.measurable_sum _ (fun i hi =>
      (hlocal i (Finset.mem_filter.mp hi).1).mono (hSigma i) le_rfl)
  have hcolor (c : Fin ℓ) :
      ∫⁻ ω, F c ω ∂μ ≤ ENNReal.ofReal (Real.exp ((ℓ : ℝ) * κ * (Ic c).card)) := by
    apply block_exponential_sum_bound localSigma (Ic c) hp (hblock c) X
      (fun i hi => hlocal i (Finset.mem_filter.mp hi).1)
    intro i hi
    convert hmargin i (Finset.mem_filter.mp hi).1 using 1 <;> congr 2 <;> ring
  have hholder := ENNReal.lintegral_prod_norm_pow_le (μ := μ)
    (Finset.univ : Finset (Fin ℓ)) (fun c _ => (hFm c).aemeasurable)
    (p := fun _ => (1 : ℝ) / ℓ) (by simp; field_simp) (fun _ _ => by positivity)
  have hleft (ω : Ω) :
      (∏ c : Fin ℓ, (F c ω) ^ ((1 : ℝ) / ℓ)) =
        ENNReal.ofReal (Real.exp (t * ∑ i ∈ I, X i ω)) := by
    simp only [F, ofReal_exp_rpow]
    rw [prod_ofReal_exp]
    have hcancel (c : Fin ℓ) :
        ((ℓ : ℝ) * t * ∑ i ∈ Ic c, X i ω) * (1 / ℓ) =
          t * ∑ i ∈ Ic c, X i ω := by field_simp
    simp_rw [hcancel]
    rw [← Finset.mul_sum, hsum]
  simp_rw [hleft] at hholder
  apply hholder.trans
  calc
    (∏ c : Fin ℓ, (∫⁻ ω, F c ω ∂μ) ^ ((1 : ℝ) / ℓ)) ≤
        ∏ c : Fin ℓ,
          (ENNReal.ofReal (Real.exp ((ℓ : ℝ) * κ * (Ic c).card))) ^ ((1 : ℝ) / ℓ) :=
      Finset.prod_le_prod (fun c _ => ENNReal.rpow_le_rpow (hcolor c) (by positivity))
    _ = _ := by
      simp only [ofReal_exp_rpow]
      rw [prod_ofReal_exp]
      have hcancel (c : Fin ℓ) :
          ((ℓ : ℝ) * κ * (Ic c).card) * (1 / ℓ) = κ * (Ic c).card := by field_simp
      simp_rw [hcancel]
      rw [← Finset.mul_sum, hcard]

/-- SV-15.15: Hölder over the initial state, Gaussian increments, and core
tails is valid even when all three are dependent. -/
theorem triple_exponential_holder {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y Z : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω + Y ω + Z ω)) ∂μ) ≤
      (∫⁻ ω, ENNReal.ofReal (Real.exp (3 * X ω)) ∂μ) ^ ((1 : ℝ) / 3) *
      (∫⁻ ω, ENNReal.ofReal (Real.exp (3 * Y ω)) ∂μ) ^ ((1 : ℝ) / 3) *
      (∫⁻ ω, ENNReal.ofReal (Real.exp (3 * Z ω)) ∂μ) ^ ((1 : ℝ) / 3) := by
  let F : Fin 3 → Ω → ℝ≥0∞ :=
    ![fun ω => ENNReal.ofReal (Real.exp (3 * X ω)),
      fun ω => ENNReal.ofReal (Real.exp (3 * Y ω)),
      fun ω => ENNReal.ofReal (Real.exp (3 * Z ω))]
  have hFm (i : Fin 3) : Measurable (F i) := by
    fin_cases i <;> dsimp [F] <;> fun_prop
  have hh := ENNReal.lintegral_prod_norm_pow_le (μ := μ)
    (Finset.univ : Finset (Fin 3)) (fun i _ => (hFm i).aemeasurable)
    (p := fun _ => (1 : ℝ) / 3) (by norm_num) (fun _ _ => by norm_num)
  have hleft (ω : Ω) : (∏ i : Fin 3, F i ω ^ ((1 : ℝ) / 3)) =
      ENNReal.ofReal (Real.exp (X ω + Y ω + Z ω)) := by
    have heq (x : ℝ) : (3 * x) * ((1 : ℝ) / 3) = x := by ring
    simp only [F, Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.coe_ofNat_eq_mod, ofReal_exp_rpow, heq, ofReal_exp_add]
    simp [mul_assoc]
  simp_rw [hleft] at hh
  simpa [F, Fin.prod_univ_succ, mul_assoc] using hh

/-- The deterministic queue plus exponential Markov, kept separate from
the local block calculation. The next assembly supplies its moment bound
from that calculation, not from marginal moments alone. -/
theorem queue_density_tail_of_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (B Z : ℕ → Ω → ℝ) {a b δ : ℝ} (ha : 0 < a)
    (hrec : ∀ ω k, max (B (k + 1) ω - b) 0 ≤
      Z (k + 1) ω + max (max (B k ω - b) 0 - a) 0)
    (n : ℕ)
    (hX : Measurable (fun ω => max (B 0 ω - b) 0 +
      ∑ k ∈ Finset.range n, Z (k + 1) ω))
    {M : ℝ≥0∞}
    (hM : ∫⁻ ω, ENNReal.ofReal (Real.exp (max (B 0 ω - b) 0 +
      ∑ k ∈ Finset.range n, Z (k + 1) ω)) ∂μ ≤ M) :
    μ {ω | δ * n <
      (((Finset.range n).filter (fun k => b + a < B (k + 1) ω)).card : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(a * (δ * n - 1)))) * M := by
  classical
  let X (ω : Ω) := max (B 0 ω - b) 0 + ∑ k ∈ Finset.range n, Z (k + 1) ω
  have hsub : {ω | δ * n <
      (((Finset.range n).filter (fun k => b + a < B (k + 1) ω)).card : ℝ)} ⊆
      {ω | ENNReal.ofReal (Real.exp (a * (δ * n - 1))) ≤
        ENNReal.ofReal (Real.exp (X ω))} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    have hcount := logarithmic_high_count ha (B := fun k => B k ω)
      (Z := fun k => Z k ω) (hrec ω) n
    have hx : a * (δ * n - 1) ≤ X ω := by
      have hq : δ * n - 1 ≤ X ω / a := by dsimp [X]; linarith
      simpa only [mul_comm] using (le_div_iff₀ ha).mp hq
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx)
  have hmark := meas_ge_le_lintegral_div (μ := μ)
    (ε := ENNReal.ofReal (Real.exp (a * (δ * n - 1))))
    ((ENNReal.measurable_ofReal.comp hX.exp).aemeasurable)
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
  calc
    μ _ ≤ μ _ := measure_mono hsub
    _ ≤ (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω)) ∂μ) /
        ENNReal.ofReal (Real.exp (a * (δ * n - 1))) := hmark
    _ ≤ M / ENNReal.ofReal (Real.exp (a * (δ * n - 1))) :=
      ENNReal.div_le_div_right hM _
    _ = _ := by
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
      exact mul_comm _ _

/-- SV-15.15: the exact three-term Hölder/Markov bound, including the
initial-envelope moment and the one-index-shift factor `exp a`. -/
theorem queue_density_tail_three {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (B V W : ℕ → Ω → ℝ) {a b δ κV κW : ℝ}
    (ha : 0 < a) (hB : ∀ k, Measurable (B k))
    (hV : ∀ k, Measurable (V k)) (hW : ∀ k, Measurable (W k))
    (hrec : ∀ ω k, max (B (k + 1) ω - b) 0 ≤
      (V (k + 1) ω + W (k + 1) ω) + max (max (B k ω - b) 0 - a) 0)
    (n : ℕ) {Cinit : ℝ≥0∞}
    (hinit : ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * max (B 0 ω - b) 0)) ∂μ ≤ Cinit)
    (hVm : ∫⁻ ω, ENNReal.ofReal
      (Real.exp (3 * ∑ k ∈ Finset.range n, V (k + 1) ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (κV * n)))
    (hWm : ∫⁻ ω, ENNReal.ofReal
      (Real.exp (3 * ∑ k ∈ Finset.range n, W (k + 1) ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (κW * n))) :
    μ {ω | δ * n <
      (((Finset.range n).filter (fun k => b + a < B (k + 1) ω)).card : ℝ)} ≤
      Cinit ^ ((1 : ℝ) / 3) * ENNReal.ofReal (Real.exp a) *
        ENNReal.ofReal (Real.exp (-(a * δ - (κV + κW) / 3) * n)) := by
  have hC : Measurable (fun ω => max (B 0 ω - b) 0) := by fun_prop
  have hSV : Measurable (fun ω => ∑ k ∈ Finset.range n, V (k + 1) ω) := by fun_prop
  have hSW : Measurable (fun ω => ∑ k ∈ Finset.range n, W (k + 1) ω) := by fun_prop
  have hholder := triple_exponential_holder (μ := μ) hC hSV hSW
  have hmoment : ∫⁻ ω, ENNReal.ofReal (Real.exp
      (max (B 0 ω - b) 0 + ∑ k ∈ Finset.range n, (V (k + 1) ω + W (k + 1) ω))) ∂μ ≤
      Cinit ^ ((1 : ℝ) / 3) *
        ENNReal.ofReal (Real.exp (κV * n)) ^ ((1 : ℝ) / 3) *
        ENNReal.ofReal (Real.exp (κW * n)) ^ ((1 : ℝ) / 3) := by
    rw [show (fun ω => ENNReal.ofReal (Real.exp
        (max (B 0 ω - b) 0 + ∑ k ∈ Finset.range n, (V (k + 1) ω + W (k + 1) ω)))) =
        (fun ω => ENNReal.ofReal (Real.exp
          (max (B 0 ω - b) 0 + (∑ k ∈ Finset.range n, V (k + 1) ω) +
            ∑ k ∈ Finset.range n, W (k + 1) ω))) by
      funext ω; rw [Finset.sum_add_distrib]; congr 2; ring]
    exact hholder.trans (mul_le_mul
      (mul_le_mul (ENNReal.rpow_le_rpow hinit (by norm_num))
        (ENNReal.rpow_le_rpow hVm (by norm_num)) (by positivity) (by positivity))
      (ENNReal.rpow_le_rpow hWm (by norm_num)) (by positivity) (by positivity))
  have htail := queue_density_tail_of_moment B (fun k ω => V k ω + W k ω) (δ := δ) ha
    hrec n (by fun_prop) hmoment
  apply htail.trans_eq
  rw [ofReal_exp_rpow, ofReal_exp_rpow]
  calc
    _ = Cinit ^ ((1 : ℝ) / 3) *
        (ENNReal.ofReal (Real.exp (-(a * (δ * n - 1)))) *
          ENNReal.ofReal (Real.exp ((κV * n) * ((1 : ℝ) / 3))) *
          ENNReal.ofReal (Real.exp ((κW * n) * ((1 : ℝ) / 3)))) := by ring
    _ = Cinit ^ ((1 : ℝ) / 3) * ENNReal.ofReal
        (Real.exp (-(a * (δ * n - 1)) + (κV * n) * ((1 : ℝ) / 3) +
          (κW * n) * ((1 : ℝ) / 3))) := by rw [ofReal_exp_add, ofReal_exp_add]
    _ = _ := by
      have he : -(a * (δ * (n : ℝ) - 1)) + (κV * n) * ((1 : ℝ) / 3) +
          (κW * n) * ((1 : ℝ) / 3) = a + -(a * δ - (κV + κW) / 3) * n := by ring
      rw [he, ofReal_exp_add, mul_assoc]

/-- SV-15.15, the chain estimate assembled from the normalized affine
recurrence, local core moments, Gaussian unit-ratio marginal moments, and
the full annular block inequality in each fixed color. The cap is chosen
after the contraction. Its constants may depend on that contraction. -/
theorem capped_envelope_chain_density {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (localSigma : ℕ → MeasurableSpace Ω)
    (hSigma : ∀ i, localSigma i ≤ ‹MeasurableSpace Ω›)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (color : ℕ → Fin ℓ)
    {p a δ κV : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hblock : ∀ (I : Finset ℕ) (c : Fin ℓ) (F : ℕ → Ω → ℝ≥0∞),
      (∀ i ∈ I.filter (fun i => color i = c), Measurable[localSigma i] (F i)) →
      (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = c), F i ω ∂μ) ≤
        ∏ i ∈ I.filter (fun i => color i = c),
          (∫⁻ ω, (F i ω) ^ p ∂μ) ^ (1 / p))
    (A Y R : ℕ → Ω → ℝ)
    (hA : ∀ k, Measurable (A k)) (hY : ∀ k, Measurable (Y k))
    (hR : ∀ k, Measurable (R k))
    (hA0 : ∀ k ω, 0 ≤ A k ω) (hY0 : ∀ k ω, 0 ≤ Y k ω)
    (hR0 : ∀ k ω, 0 < R k ω)
    (hrec : ∀ ω k, A (k + 1) ω ≤
      Y (k + 1) ω + Real.exp (-a) * R (k + 1) ω * A k ω)
    (hYlocal : ∀ k, Measurable[localSigma k] (Y (k + 1)))
    (hVlocal : ∀ k, Measurable[localSigma k]
      (fun ω => Real.log (R (k + 1) ω) + Real.log 2))
    (hcore : ∀ (u : ℝ), 1 ≤ u → ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ k,
      ∫⁻ ω, (ENNReal.ofReal |Y k ω|) ^ u ∂μ ≤ M)
    (hgauss : ∀ k,
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (p * (ℓ : ℝ) * 3 * max (Real.log (R (k + 1) ω) + Real.log 2) 0)) ∂μ ≤
          ENNReal.ofReal (Real.exp (p * (ℓ : ℝ) * κV)))
    {Cinit : ℝ≥0∞}
    (hinit : ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * Real.log (1 + A 0 ω))) ∂μ ≤ Cinit) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ n : ℕ,
      μ {ω | δ * n < (((Finset.range n).filter
        (fun k => Real.exp (b + a) - 1 < A (k + 1) ω)).card : ℝ)} ≤
        Cinit ^ ((1 : ℝ) / 3) * ENNReal.ofReal (Real.exp a) *
          ENNReal.ofReal (Real.exp (-(a * δ - (κV + 1) / 3) * n)) := by
  classical
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  obtain ⟨b, hb, hcap⟩ := exists_log_core_tail_cap hY
    (fun k => ae_of_all μ (hY0 k)) hcore
    (t := p * (ℓ : ℝ) * 3) (by positivity) (K := p * (ℓ : ℝ)) (by positivity)
  let B (k : ℕ) (ω : Ω) := Real.log (1 + A k ω)
  let V (k : ℕ) (ω : Ω) := max (Real.log (R k ω) + Real.log 2) 0
  let W (k : ℕ) (ω : Ω) := max (Real.log (2 * (1 + Y k ω)) - b) 0
  have hBm (k : ℕ) : Measurable (B k) := by dsimp [B]; fun_prop
  have hVm (k : ℕ) : Measurable (V k) := by dsimp [V]; fun_prop
  have hWm (k : ℕ) : Measurable (W k) := by dsimp [W]; fun_prop
  have hqueue (ω : Ω) (k : ℕ) : max (B (k + 1) ω - b) 0 ≤
      V (k + 1) ω + W (k + 1) ω + max (max (B k ω - b) 0 - a) 0 := by
    simpa only [B, V, W, add_comm] using
      log_envelope_queue (hA0 (k + 1) ω) (hA0 k ω) (hY0 (k + 1) ω)
        (hR0 (k + 1) ω) hb (hrec ω k)
  have hinitial : ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * max (B 0 ω - b) 0)) ∂μ ≤ Cinit := by
    apply le_trans (lintegral_mono _) hinit
    intro ω
    have hBpos : 0 ≤ B 0 ω := Real.log_nonneg (by linarith [hA0 0 ω])
    have hBmax : max (B 0 ω - b) 0 ≤ B 0 ω := max_le (by linarith) hBpos
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by dsimp [B] at *; linarith))
  refine ⟨b, hb, fun n => ?_⟩
  have hVsum : ∫⁻ ω, ENNReal.ofReal
      (Real.exp (3 * ∑ k ∈ Finset.range n, V (k + 1) ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (κV * n)) := by
    simpa only [Finset.card_range] using
      colored_block_exponential_sum_bound localSigma hSigma (Finset.range n) hℓ color hp
        (hblock (Finset.range n)) (fun k => V (k + 1))
        (fun k _ => (hVlocal k).max measurable_const) (fun k _ => hgauss k)
  have hWsum : ∫⁻ ω, ENNReal.ofReal
      (Real.exp (3 * ∑ k ∈ Finset.range n, W (k + 1) ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (1 * n)) := by
    simpa only [Finset.card_range, mul_one] using
      colored_block_exponential_sum_bound localSigma hSigma (Finset.range n) hℓ color hp
        (hblock (Finset.range n)) (fun k => W (k + 1))
        (fun k _ => by dsimp [W]; fun_prop)
        (fun k _ => by simpa only [W, mul_one] using hcap (k + 1))
  have htail := queue_density_tail_three B V W (δ := δ) ha hBm hVm hWm hqueue n hinitial hVsum hWsum
  have heq : (fun ω => ((Finset.range n).filter
      (fun k => b + a < B (k + 1) ω)).card) =
      (fun ω => ((Finset.range n).filter
        (fun k => Real.exp (b + a) - 1 < A (k + 1) ω)).card) := by
    funext ω
    congr 1
    apply Finset.filter_congr
    intro k hk
    dsimp [B]
    rw [Real.lt_log_iff_exp_lt (by linarith [hA0 (k + 1) ω])]
    constructor <;> intro h <;> linarith
  have heq' (ω : Ω) := congrFun heq ω
  simp_rw [heq'] at htail
  exact htail

/-- Complementary good/bad counts on the finite block, with no rounding
loss in the strict density failure event. -/
theorem good_density_iff_bad_density (A : ℕ → ℝ) (cap θ : ℝ) (n : ℕ) :
    (((Finset.range n).filter (fun k => A (k + 1) ≤ cap)).card : ℝ) < θ * n ↔
      (1 - θ) * n < (((Finset.range n).filter (fun k => cap < A (k + 1))).card : ℝ) := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range n)
    (fun k => A (k + 1) ≤ cap)
  simp only [not_le, Finset.card_range] at h
  have hR : (((Finset.range n).filter (fun k => A (k + 1) ≤ cap)).card : ℝ) +
      (((Finset.range n).filter (fun k => cap < A (k + 1))).card : ℝ) = n := by
    exact_mod_cast h
  constructor <;> intro h <;> nlinarith

/-- SV-15.15: finite-grid union bound with explicit entropy. A chain rate
larger by the grid entropy exponent pays for every finest-grid chain. -/
theorem finite_grid_density_failure {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (J : Finset ι) (bad : ι → Set Ω)
    {C Cgrid regionFactor entropy B : ℝ} (hC : 0 ≤ C)
    (hG : 0 ≤ Cgrid * regionFactor) (n : ℕ)
    (hchain : ∀ i ∈ J, μ (bad i) ≤
      ENNReal.ofReal (C * Real.exp (-(B + entropy) * n)))
    (hcard : (J.card : ℝ) ≤ Cgrid * regionFactor * Real.exp (entropy * n)) :
    μ {ω | ∃ i ∈ J, ω ∈ bad i} ≤
      ENNReal.ofReal (Cgrid * C * regionFactor * Real.exp (-B * n)) := by
  classical
  have hset : {ω | ∃ i ∈ J, ω ∈ bad i} = ⋃ i ∈ J, bad i := by ext ω; simp
  rw [hset]
  calc
    μ (⋃ i ∈ J, bad i) ≤ ∑ i ∈ J, μ (bad i) := measure_biUnion_finset_le J bad
    _ ≤ ∑ _i ∈ J, ENNReal.ofReal (C * Real.exp (-(B + entropy) * n)) :=
      Finset.sum_le_sum hchain
    _ = ENNReal.ofReal ((J.card : ℝ) * (C * Real.exp (-(B + entropy) * n))) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((Cgrid * regionFactor * Real.exp (entropy * n)) *
        (C * Real.exp (-(B + entropy) * n))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ = _ := by
      congr 1
      calc
        _ = (Cgrid * C * regionFactor) *
            (Real.exp (entropy * n) * Real.exp (-(B + entropy) * n)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- SV-15.15: the contraction can be chosen before the cap to pay for any
prescribed failure rate, grid entropy, and envelope moment order. -/
theorem exists_density_drift {δ D κV failure entropy : ℝ}
    (hδ : 0 < δ) (hD : 0 ≤ D) :
    ∃ a : ℝ, 0 < a ∧ Real.exp (-a) * D < 1 ∧
      failure + entropy + 1 < a * δ - (κV + 1) / 3 := by
  obtain ⟨a, ha⟩ := exists_gt (max (max 0 (Real.log (max D 1)))
    ((failure + entropy + 1 + (κV + 1) / 3) / δ))
  have ha0 : 0 < a := (le_max_left 0 (Real.log (max D 1))).trans_lt
    ((le_max_left _ _).trans_lt ha)
  refine ⟨a, ha0, ?_, ?_⟩
  · have hlog : Real.log (max D 1) < a := (le_max_right _ _).trans_lt
      ((le_max_left _ _).trans_lt ha)
    have hmax : 0 < max D 1 := lt_of_lt_of_le zero_lt_one (le_max_right D 1)
    calc
      Real.exp (-a) * D ≤ Real.exp (-a) * max D 1 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le
      _ = Real.exp (-a + Real.log (max D 1)) := by
        rw [Real.exp_add, Real.exp_log hmax]
      _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  · have hq := (le_max_right (max 0 (Real.log (max D 1)))
      ((failure + entropy + 1 + (κV + 1) / 3) / δ)).trans_lt ha
    have hm := (div_lt_iff₀ hδ).mp hq
    nlinarith

/-- SV-15.15, the final Borel--Cantelli passage after the finite-grid
union bound. No independence or measurability of the failure events is
needed. -/
theorem ae_eventually_of_exponential_failure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (bad : ℕ → Set Ω) {C B : ℝ} (hB : 0 < B)
    (hbound : ∀ n, μ (bad n) ≤ ENNReal.ofReal (C * Real.exp (-B * n))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop, ω ∉ bad n := by
  have hgeom : Summable (fun n : ℕ => Real.exp (-B) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))
  have hsum : Summable (fun n : ℕ => C * Real.exp (-B * n)) := by
    simpa only [Real.exp_nat_mul, mul_comm (-B)] using hgeom.mul_left C
  apply ae_eventually_notMem
  exact (lt_of_le_of_lt (ENNReal.tsum_le_tsum hbound) hsum.tsum_ofReal_lt_top).ne

/-- A finite family of grid chains with an exponential entropy bound has
eventually no density failures, provided its individual rate pays for that
entropy. This is the simultaneous, spatial Borel--Cantelli statement in
SV-15.15. -/
theorem ae_eventually_all_grid_chains {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (J : ℕ → Finset ι) (bad : ℕ → ι → Set Ω)
    {C Cgrid regionFactor entropy B : ℝ} (hC : 0 ≤ C)
    (hG : 0 ≤ Cgrid * regionFactor) (hB : 0 < B)
    (hchain : ∀ n i, i ∈ J n → μ (bad n i) ≤
      ENNReal.ofReal (C * Real.exp (-(B + entropy) * n)))
    (hcard : ∀ n, ((J n).card : ℝ) ≤
      Cgrid * regionFactor * Real.exp (entropy * n)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop, ∀ i ∈ J n, ω ∉ bad n i := by
  have h := ae_eventually_of_exponential_failure
    (fun n => {ω | ∃ i ∈ J n, ω ∈ bad n i}) hB
    (fun n => finite_grid_density_failure (J n) (bad n) hC hG n
      (hchain n) (hcard n))
  filter_upwards [h] with ω hω
  exact hω.mono (by simp)

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.block_exponential_sum_bound
#print axioms PositiveQMetric.S15.posPart_tail_exponential_moment
#print axioms PositiveQMetric.S15.annular_exponential_sum_bound
#print axioms PositiveQMetric.S15.colored_block_exponential_sum_bound
#print axioms PositiveQMetric.S15.capped_envelope_chain_density
#print axioms PositiveQMetric.S15.finite_grid_density_failure
#print axioms PositiveQMetric.S15.exists_density_drift
#print axioms PositiveQMetric.S15.block_real_to_ennreal
#print axioms PositiveQMetric.S15.annular_ennreal_block
#print axioms PositiveQMetric.S15.ae_eventually_all_grid_chains
