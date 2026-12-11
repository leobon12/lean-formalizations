import PositiveQMetric.S15.Density
import PositiveQMetric.S18.CappedDensity
import HigherDimLFPP.Field.OscBlock

/-!
# E-24: all-point label concentration on dense level sets (Lemma 2.3 route)

§13, consequence 4 (paper text lines 2773–2778): "Local annular tests of sufficiently
high probability occur at any prescribed density below one, simultaneously at all points
of a compact set in every sufficiently large logarithmic block. … After field
determination it applies to arbitrary normalized local tests by the Gaussian annular
block inequality." This file proves that statement for events which are (a.e.) measurable
for the field restricted to an annulus modulo additive constants, using the landed
Lemma 2.3 (`S15.annular_residue_block`), a residue colouring of the levels, and a grid
union bound. No white-noise coupling and no fine/coarse decomposition is used, so the
statement applies to any pair of field-determined metrics (INDEP-1's finding F9 does not
arise).

* `e24_color_intersection_bound`: Lemma 2.3 for one residue colour of levels `64^j` at a
  common centre: `P(⋂_{j∈T} bad j) ≤ q^{|T|/(2ℓ)}`.
* `e24_center_failure_bound`: at one centre, at least half of the levels of `J` bad has
  probability `≤ 2^{|J|} q^{|J|/(4ℓ)}`.
* `e24_dense_label_concentration`: the all-point statement on the annulus
  `cappedConstraint 0 R`, for level sets `J` of density `> 1/4` in the window
  `Win(ε,R)`, with failure `≤ C e^{-|J|}` once the marginal failure is `≤ q₀`.

The density restriction is necessary (see the report, finding F1 of this round): a short
level set `J` near the top of a long window cannot give a bound decaying in `|J|`, because
the number of independent cells grows with the window while `|J|` stays fixed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

/-- The product of indicators is the indicator of the intersection. -/
theorem e24_prod_indicator_one {Ω ι : Type*} (s : Finset ι) (E : ι → Set Ω) (ω : Ω) :
    ∏ i ∈ s, (E i).indicator (1 : Ω → ℝ≥0∞) ω = (⋂ i ∈ s, E i).indicator 1 ω := by
  classical
  by_cases hω : ω ∈ ⋂ i ∈ s, E i
  · rw [indicator_of_mem hω]
    refine Finset.prod_eq_one fun i hi => ?_
    rw [indicator_of_mem ((mem_iInter₂.1 hω) i hi)]
    rfl
  · rw [indicator_of_notMem hω]
    simp only [mem_iInter₂, not_forall] at hω
    obtain ⟨i, hi, hiE⟩ := hω
    exact Finset.prod_eq_zero hi (indicator_of_notMem hiE _)

/-- The square of a `0/1` indicator is itself. -/
theorem e24_indicator_one_rpow_two {Ω : Type*} (E : Set Ω) (ω : Ω) :
    (E.indicator (1 : Ω → ℝ≥0∞) ω) ^ (2 : ℝ) = E.indicator 1 ω := by
  by_cases hω : ω ∈ E
  · simp [indicator_of_mem hω]
  · simp [indicator_of_notMem hω]

/-- **Lemma 2.3 for one residue colour of the levels `64^j` at a common centre.** If the
bad event at level `j` is a.e. measurable for the field restricted to the annulus
`ann g (a 64^j) (b 64^j)` modulo constants, and has probability `≤ q ≤ 1` at every level
`j ≤ jtop`, then every finite set `T` of such levels satisfies
`P(⋂_{j ∈ T} bad j) ≤ q^{|T|/(2ℓ)}`, with `ℓ` depending only on `d, a, b`. -/
theorem e24_color_intersection_bound {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ (g : Space d) (jtop : ℤ) (bad : ℤ → Set Ω),
      (∀ j, ∃ E : Set Ω,
        MeasurableSet[restrictionSigma h (ann g (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j))] E ∧
          bad j =ᵐ[P] E) →
      ∀ q : ℝ≥0∞, q ≤ 1 → ∀ T : Finset ℤ, (∀ j ∈ T, j ≤ jtop) →
      (∀ j ∈ T, P (bad j) ≤ q) →
        P (⋂ j ∈ T, bad j) ≤ q ^ ((T.card : ℝ) / (2 * ℓ)) := by
  classical
  obtain ⟨κ, hκ, L, hblock⟩ := S15.annular_residue_block hd ha hab (p := 2) (by norm_num)
  refine ⟨L + 1, Nat.succ_pos L, ?_⟩
  intro Ω _ P _ h hh g jtop bad hloc q hq1 T hT hq
  choose E hEm hbadE using hloc
  have hℓ : 0 < L + 1 := Nat.succ_pos L
  let r : ℕ → ℝ := fun i => (64 : ℝ) ^ (jtop - (i : ℤ))
  have hr : ∀ i, 0 < r i := fun i => zpow_pos (by norm_num) _
  have hsep : ∀ (c : Fin (L + 1)) (i : ℕ),
      r ((c : ℕ) + (L + 1) * (i + 1)) ≤ (1 / 2 : ℝ) ^ L * r ((c : ℕ) + (L + 1) * i) := by
    intro c i
    have e : r ((c : ℕ) + (L + 1) * (i + 1)) =
        (64 : ℝ) ^ (-((L + 1 : ℕ) : ℤ)) * r ((c : ℕ) + (L + 1) * i) := by
      simp only [r]
      rw [← zpow_add₀ (by norm_num : (64 : ℝ) ≠ 0)]
      congr 1
      push_cast
      ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (hr _).le
    rw [zpow_neg, zpow_natCast, ← inv_pow, show ((64 : ℝ))⁻¹ = (1 / 2) ^ 6 by norm_num,
      ← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  let idx : ℤ → ℕ := fun j => (jtop - j).toNat
  let I : Finset ℕ := T.image idx
  have hjidx : ∀ j ∈ T, jtop - ((idx j : ℕ) : ℤ) = j := by
    intro j hj
    simp only [idx]
    rw [Int.toNat_of_nonneg (by linarith [hT j hj])]
    ring
  have hIcard : I.card = T.card := by
    apply Finset.card_image_of_injOn
    intro j hj k hk hjk
    have h1 := hjidx j hj
    have h2 := hjidx k hk
    have : ((idx j : ℕ) : ℤ) = ((idx k : ℕ) : ℤ) := by exact_mod_cast hjk
    linarith
  -- a colour class carrying at least `1/ℓ` of the levels
  obtain ⟨c, -, hc⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := I) (t := (Finset.univ : Finset (Fin (L + 1))))
    (f := fun i => (⟨i % (L + 1), Nat.mod_lt _ hℓ⟩ : Fin (L + 1)))
    (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty (b := (I.card : ℝ) / (L + 1 : ℕ))
    (by
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : ((L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      rfl)
  let Ic : Finset ℕ := I.filter (fun i => i % (L + 1) = (c : ℕ))
  have hIc_eq : I.filter (fun i => (⟨i % (L + 1), Nat.mod_lt _ hℓ⟩ : Fin (L + 1)) = c) = Ic := by
    apply Finset.filter_congr
    intro i _
    exact Fin.ext_iff
  rw [hIc_eq] at hc
  -- the block bound on the colour class
  let F : ℕ → Ω → ℝ≥0∞ := fun i => (E (jtop - (i : ℤ))).indicator 1
  have hFm : ∀ i ∈ Ic, Measurable[restrictionSigma h (ann g (a * r i) (b * r i))] (F i) :=
    fun i _ => Measurable.indicator measurable_const (hEm _)
  have hb := hblock P h hh g (fun _ => g) r hr (L + 1) hℓ hsep
    (fun i => by simp only [sub_self, norm_zero]; exact (mul_pos hκ (hr i)).le)
    (fun i => ann g (a * r i) (b * r i)) (fun i => subset_rfl) I c F hFm
  have hEamb : ∀ j, MeasurableSet (E j) := fun j =>
    restrictionSigma_le_ambient hh.measurable _ _ (hEm j)
  have hlhs : ∫⁻ ω, ∏ i ∈ Ic, F i ω ∂P = P (⋂ i ∈ Ic, E (jtop - (i : ℤ))) := by
    simp_rw [F, e24_prod_indicator_one]
    exact lintegral_indicator_one (Finset.measurableSet_biInter _ fun i _ => hEamb _)
  have hrhs : ∏ i ∈ Ic, (∫⁻ ω, F i ω ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) ≤
      q ^ ((Ic.card : ℝ) / 2) := by
    have hterm : ∀ i ∈ Ic, (∫⁻ ω, F i ω ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) ≤ q ^ (1 / (2 : ℝ)) := by
      intro i hi
      simp_rw [F, e24_indicator_one_rpow_two]
      rw [lintegral_indicator_one (hEamb _)]
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hi).1
      rw [← measure_congr (hbadE (jtop - ((idx j : ℕ) : ℤ))), hjidx j hj]
      exact hq j hj
    calc ∏ i ∈ Ic, (∫⁻ ω, F i ω ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ))
        ≤ ∏ _i ∈ Ic, q ^ (1 / (2 : ℝ)) := Finset.prod_le_prod hterm
      _ = q ^ ((Ic.card : ℝ) / 2) := by
        rw [Finset.prod_const, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1
        ring
  -- the colour class inside the original family
  have hsub : (⋂ j ∈ T, bad j) ⊆ ⋂ i ∈ Ic, bad (jtop - (i : ℤ)) := by
    intro ω hω
    simp only [mem_iInter₂] at hω ⊢
    intro i hi
    have hiI : i ∈ I := (Finset.mem_filter.1 hi).1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hiI
    rw [hjidx j hj]
    exact hω j hj
  have hae : ∀ᵐ ω ∂P, ∀ i : ℕ, (ω ∈ bad (jtop - (i : ℤ)) ↔ ω ∈ E (jtop - (i : ℤ))) := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [hbadE (jtop - (i : ℤ))] with ω hω
    exact Iff.of_eq (congrArg (fun s : Prop => s) hω)
  have hcongr : P (⋂ i ∈ Ic, bad (jtop - (i : ℤ))) ≤ P (⋂ i ∈ Ic, E (jtop - (i : ℤ))) := by
    apply measure_mono_ae
    filter_upwards [hae] with ω hω hmem
    simp only [mem_iInter₂] at hmem ⊢
    exact fun i hi => (hω i).1 (hmem i hi)
  have hexp : (T.card : ℝ) / (2 * ((L + 1 : ℕ) : ℝ)) ≤ (Ic.card : ℝ) / 2 := by
    rw [hIcard] at hc
    have hL0 : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := (div_le_iff₀ hL0).1 hc
    nlinarith
  calc P (⋂ j ∈ T, bad j) ≤ P (⋂ i ∈ Ic, bad (jtop - (i : ℤ))) := measure_mono hsub
    _ ≤ P (⋂ i ∈ Ic, E (jtop - (i : ℤ))) := hcongr
    _ ≤ q ^ ((Ic.card : ℝ) / 2) := by rw [← hlhs]; exact hb.trans hrhs
    _ ≤ q ^ ((T.card : ℝ) / (2 * ((L + 1 : ℕ) : ℝ))) :=
        ENNReal.rpow_le_rpow_of_exponent_ge hq1 hexp

open Classical in
/-- **At one centre**: at least half of the levels of `J` bad has probability at most
`2^{|J|} q^{|J|/(4ℓ)}`, given the colour intersection bound for subsets of `J`. -/
theorem e24_center_failure_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {ℓ : ℕ}
    (hℓ : 0 < ℓ) (bad : ℤ → Set Ω) {q : ℝ≥0∞} (hq1 : q ≤ 1) (J : Finset ℤ)
    (hint : ∀ T ⊆ J, P (⋂ j ∈ T, bad j) ≤ q ^ ((T.card : ℝ) / (2 * ℓ))) :
    P {ω | ¬ (J.card ≤ 2 * (J.filter (fun j => ω ∉ bad j)).card)} ≤
      2 ^ J.card * q ^ ((J.card : ℝ) / (4 * ℓ)) := by
  classical
  let M : Finset (Finset ℤ) := J.powerset.filter (fun T => J.card < 2 * T.card)
  have hcover : {ω | ¬ (J.card ≤ 2 * (J.filter (fun j => ω ∉ bad j)).card)} ⊆
      ⋃ T ∈ M, ⋂ j ∈ T, bad j := by
    intro ω hω
    simp only [mem_ofPred_eq, not_le] at hω
    have hsplit := Finset.card_filter_add_card_filter_not (s := J) (fun j => ω ∈ bad j)
    refine mem_iUnion₂.2 ⟨J.filter (fun j => ω ∈ bad j), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩
      omega
    · simp only [mem_iInter₂]
      exact fun j hj => (Finset.mem_filter.1 hj).2
  have hterm : ∀ T ∈ M, P (⋂ j ∈ T, bad j) ≤ q ^ ((J.card : ℝ) / (4 * ℓ)) := by
    intro T hT
    obtain ⟨hTJ, hlt⟩ := Finset.mem_filter.1 hT
    refine (hint T (Finset.mem_powerset.1 hTJ)).trans
      (ENNReal.rpow_le_rpow_of_exponent_ge hq1 ?_)
    have hlt' : (J.card : ℝ) < 2 * T.card := by exact_mod_cast hlt
    have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hMcard : M.card ≤ 2 ^ J.card :=
    (Finset.card_filter_le _ _).trans (Finset.card_powerset J).le
  calc P {ω | ¬ (J.card ≤ 2 * (J.filter (fun j => ω ∉ bad j)).card)}
      ≤ P (⋃ T ∈ M, ⋂ j ∈ T, bad j) := measure_mono hcover
    _ ≤ ∑ T ∈ M, P (⋂ j ∈ T, bad j) := measure_biUnion_finset_le M _
    _ ≤ ∑ _T ∈ M, q ^ ((J.card : ℝ) / (4 * ℓ)) := Finset.sum_le_sum hterm
    _ = M.card * q ^ ((J.card : ℝ) / (4 * ℓ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ J.card * q ^ ((J.card : ℝ) / (4 * ℓ)) := by
        gcongr
        exact_mod_cast hMcard

/-- The real bookkeeping of the grid union bound: `(16/ε²+1)^d (2θ)^n ≤ C e^{-n}` once the
window length `W` satisfies `log₆₄ ε⁻¹ - 1 ≤ W < 4n`, with `θ = e^{-1}/(2·64^{8d})`. -/
theorem e24_grid_union_real {d n : ℕ} {ε W : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hW : Real.logb 64 ε⁻¹ - 1 ≤ W) (hWn : (1 / 4 : ℝ) * W < n) :
    (16 / ε ^ 2 + 1) ^ d * (2 * (Real.exp (-1) / (2 * (64 : ℝ) ^ (8 * d)))) ^ n ≤
      (17 * 64 ^ 2) ^ d * Real.exp (-(n : ℝ)) := by
  have hlog : Real.logb 64 ε⁻¹ < ((4 * n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hεinv : ε⁻¹ < (64 : ℝ) ^ (4 * n + 1) := by
    have := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 64) (inv_pos.2 hε)).1 hlog
    rwa [Real.rpow_natCast] at this
  have hεinv1 : 1 ≤ ε⁻¹ := by rw [one_le_inv₀ hε]; exact hε1.le
  have h1 : 16 / ε ^ 2 + 1 ≤ 17 * (64 : ℝ) ^ (8 * n + 2) := by
    have e : 16 / ε ^ 2 = 16 * ε⁻¹ ^ 2 := by rw [inv_pow, div_eq_mul_inv]
    have hsq : ε⁻¹ ^ 2 ≤ ((64 : ℝ) ^ (4 * n + 1)) ^ 2 :=
      pow_le_pow_left₀ (inv_pos.2 hε).le hεinv.le 2
    rw [← pow_mul] at hsq
    have h2 : (4 * n + 1) * 2 = 8 * n + 2 := by ring
    rw [h2] at hsq
    have hge : 1 ≤ ε⁻¹ ^ 2 := one_le_pow₀ hεinv1
    rw [e]
    nlinarith
  have hbase : 0 ≤ 16 / ε ^ 2 + 1 := by positivity
  have h2 : (16 / ε ^ 2 + 1) ^ d ≤ (17 * 64 ^ 2) ^ d * ((64 : ℝ) ^ (8 * d)) ^ n := by
    calc (16 / ε ^ 2 + 1) ^ d ≤ (17 * (64 : ℝ) ^ (8 * n + 2)) ^ d :=
          pow_le_pow_left₀ hbase h1 d
      _ = (17 * 64 ^ 2) ^ d * ((64 : ℝ) ^ (8 * d)) ^ n := by
          have e1 : (17 : ℝ) * 64 ^ (8 * n + 2) = (17 * 64 ^ 2) * 64 ^ (8 * n) := by
            rw [pow_add]; ring
          rw [e1, mul_pow, ← pow_mul, ← pow_mul, show 8 * n * d = 8 * d * n by ring]
  have hK : (0 : ℝ) < (64 : ℝ) ^ (8 * d) := by positivity
  have h3 : ((64 : ℝ) ^ (8 * d)) ^ n * (2 * (Real.exp (-1) / (2 * (64 : ℝ) ^ (8 * d)))) ^ n =
      Real.exp (-(n : ℝ)) := by
    rw [← mul_pow]
    have : (64 : ℝ) ^ (8 * d) * (2 * (Real.exp (-1) / (2 * (64 : ℝ) ^ (8 * d)))) =
        Real.exp (-1) := by field_simp
    rw [this, ← Real.exp_nat_mul]
    ring_nf
  calc (16 / ε ^ 2 + 1) ^ d * (2 * (Real.exp (-1) / (2 * (64 : ℝ) ^ (8 * d)))) ^ n
      ≤ (17 * 64 ^ 2) ^ d * ((64 : ℝ) ^ (8 * d)) ^ n *
          (2 * (Real.exp (-1) / (2 * (64 : ℝ) ^ (8 * d)))) ^ n :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (17 * 64 ^ 2) ^ d * Real.exp (-(n : ℝ)) := by rw [mul_assoc, h3]

open Classical in
/-- **§13 consequence 4 (Lemma 2.9's all-point form) after field determination, for dense
level sets.** For events `bad z j` (site `z`, level `64^j`) that are a.e. measurable for the
field restricted to `ann z (a 64^j) (b 64^j)` modulo constants: if every marginal failure
at the levels of `J` is `≤ q₀`, and `J` has more than a quarter of the levels of the window
`Win(ε,R)`, then outside probability `≤ C e^{-|J|}` every point of the annulus
`cappedConstraint 0 R` has, at least at half of the levels of `J`, a site within
`64^j/2` (in the cubical norm) whose event fails. The constants `q₀, C` depend only on
`d, a, b`. -/
theorem e24_dense_label_concentration {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧ ∃ Cc : ℝ, 0 < Cc ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ bad : Space d → ℤ → Set Ω,
      (∀ z j, ∃ E : Set Ω,
        MeasurableSet[restrictionSigma h (ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j))] E ∧
          bad z j =ᵐ[P] E) →
      ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ε < 1 / 64 → ∀ J : Set ℤ,
      J ⊆ scaleWin ε R →
      (1 / 4 : ℝ) * ((scaleWin ε R).ncard : ℝ) < (J.ncard : ℝ) →
      (∀ z, ∀ j ∈ J, P (bad z j) ≤ ENNReal.ofReal q₀) →
      P {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) R,
        J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          ω ∉ bad z j}.ncard} ≤ ENNReal.ofReal (Cc * Real.exp (-(J.ncard : ℝ))) := by
  obtain ⟨ℓ, hℓ, hcol⟩ := e24_color_intersection_bound hd ha hab
  set θ : ℝ := Real.exp (-1) / (2 * (64 : ℝ) ^ (8 * d)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    have h1 := Real.exp_le_one_iff.2 (by norm_num : (-1 : ℝ) ≤ 0)
    have h2 : (1 : ℝ) ≤ (64 : ℝ) ^ (8 * d) := one_le_pow₀ (by norm_num)
    nlinarith
  have hq0 : θ ^ (4 * ℓ) ≤ 1 := pow_le_one₀ hθ0.le hθ1
  refine ⟨θ ^ (4 * ℓ), by positivity, hq0, (17 * 64 ^ 2) ^ d, by positivity, ?_⟩
  intro Ω _ P _ h hh bad hloc R hR ε hε hε64 J hJW hJcard hmarg
  have hWfin := s4c_scaleWin_finite hε hR
  have hJfin : J.Finite := hWfin.subset hJW
  set Jf := hJfin.toFinset with hJf
  have hJncard : J.ncard = Jf.card := Set.ncard_eq_toFinset_card J hJfin
  set jtop : ℤ := ⌊Real.logb 64 (ε * R)⌋ with hjtop
  have hJtop : ∀ j ∈ Jf, j ≤ jtop := by
    intro j hj
    have hjW := hJW (hJfin.mem_toFinset.1 hj)
    rw [s4c_scaleWin_eq_Icc hε hR] at hjW
    exact hjW.2
  set τ : ℝ := ε ^ 2 * R / 2 with hτ
  have hτ0 : 0 < τ := by positivity
  set G := HigherDimLFPP.Osc.grid (0 : Space d) (4 * R) τ with hG
  let Fail : Space d → Set Ω := fun g =>
    {ω | ¬ (Jf.card ≤ 2 * (Jf.filter (fun j => ω ∉ bad g j)).card)}
  have hcover : {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) R,
      J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        ω ∉ bad z j}.ncard} ⊆ ⋃ g ∈ G, Fail g := by
    intro ω hω
    by_contra hnot
    apply hω
    intro x hx
    simp only [mem_iUnion₂, not_exists] at hnot
    have hxbox : x ∈ HigherDimLFPP.Osc.box (0 : Space d) (4 * R) := by
      intro i
      have h1 : ‖(fun k : Fin d => (x - 0) k) i‖ ≤ cubicalRadius (x - 0) :=
        norm_le_pi_norm (fun k : Fin d => (x - 0) k) i
      have h2 := hx.2
      simp only [Real.norm_eq_abs] at h1
      simpa using h1.trans h2
    set g := HigherDimLFPP.Osc.gridOf (0 : Space d) (4 * R) τ x with hg
    have hgG : g ∈ G := HigherDimLFPP.Osc.gridOf_mem_grid _ hτ0 hxbox
    have hgood := hnot g hgG
    simp only [Fail, mem_ofPred_eq, not_not] at hgood
    have hclose : cubicalRadius (x - g) < τ := by
      unfold cubicalRadius
      rw [pi_norm_lt_iff hτ0]
      intro i
      obtain ⟨h1, h2⟩ := HigherDimLFPP.Osc.gridOf_coord _ hτ0 hxbox i
      rw [Real.norm_eq_abs, abs_lt]
      have e : (x - g) i = x i - g i := rfl
      constructor <;> linarith
    have hsubset : ((Jf.filter (fun j => ω ∉ bad g j) : Finset ℤ) : Set ℤ) ⊆
        {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧ ω ∉ bad z j} := by
      intro j hj
      rw [Finset.coe_filter] at hj
      obtain ⟨hjJ, hjb⟩ := hj
      have hjJ' := hJfin.mem_toFinset.1 hjJ
      refine ⟨hjJ', g, ?_, hjb⟩
      have hlow := (hJW hjJ').1
      linarith
    have hfin : {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        ω ∉ bad z j}.Finite := hJfin.subset fun j hj => hj.1
    have hle := Set.ncard_le_ncard hsubset hfin
    rw [Set.ncard_coe_finset] at hle
    rw [hJncard]
    omega
  have hq1 : ENNReal.ofReal (θ ^ (4 * ℓ)) ≤ 1 := ENNReal.ofReal_le_one.2 hq0
  have hcenter : ∀ g, P (Fail g) ≤
      2 ^ Jf.card * (ENNReal.ofReal (θ ^ (4 * ℓ))) ^ ((Jf.card : ℝ) / (4 * ℓ)) := by
    intro g
    apply e24_center_failure_bound P hℓ (bad g) hq1 Jf
    intro T hT
    exact hcol P h hh g jtop (bad g) (hloc g) _ hq1 T (fun j hj => hJtop j (hT hj))
      (fun j hj => hmarg g j (hJfin.mem_toFinset.1 (hT hj)))
  have hpow : (ENNReal.ofReal (θ ^ (4 * ℓ))) ^ ((Jf.card : ℝ) / (4 * ℓ)) =
      ENNReal.ofReal θ ^ Jf.card := by
    rw [ENNReal.ofReal_pow hθ0.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_natCast]
    congr 1
    have : ((ℓ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
    push_cast
    field_simp
  have hGcard : (G.card : ℝ) ≤ (16 / ε ^ 2 + 1) ^ d := by
    have hc := HigherDimLFPP.Osc.card_grid_le (0 : Space d) (by positivity : (0 : ℝ) ≤ 4 * R)
      hτ0
    have e : 2 * (4 * R) / τ = 16 / ε ^ 2 := by
      rw [hτ]
      field_simp
      ring
    rwa [e] at hc
  have hreal := e24_grid_union_real (d := d) (n := Jf.card) hε (by linarith)
    (s4c_scaleWin_count hε hε64 hR) (by rw [← hJncard]; exact hJcard)
  calc P {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) R,
        J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          ω ∉ bad z j}.ncard}
      ≤ P (⋃ g ∈ G, Fail g) := measure_mono hcover
    _ ≤ ∑ g ∈ G, P (Fail g) := measure_biUnion_finset_le G _
    _ ≤ ∑ _g ∈ G, 2 ^ Jf.card * ENNReal.ofReal θ ^ Jf.card :=
        Finset.sum_le_sum fun g _ => (hcenter g).trans_eq (by rw [hpow])
    _ = ENNReal.ofReal (G.card * (2 * θ) ^ Jf.card) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_pow, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow hθ0.le, ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal ((17 * 64 ^ 2) ^ d * Real.exp (-(J.ncard : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hJncard]
        exact (mul_le_mul_of_nonneg_right hGcard (by positivity)).trans hreal

end PositiveQMetric
