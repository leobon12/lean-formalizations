import PositiveQMetric.S20.S20cModuliLocal
import PositiveQMetric.S11.NoiseKeepingSource

/-!
# S20c-Moduli (2/4): clauses (i) and (ii) of the moduli event on a local event

Clauses (i) and (ii) of `S20cModuliSample`: positive crossing bounds of the sphere pairs
`(3, 2)` and `(2, 3/2)`, and the inverse Hölder bound on `{1 ≤ |x|_∞ ≤ 4}`, with deterministic
constants, on a `restrictionSigma` event of the fixed annulus `ann 0 (1/4) (8d)` of probability
`≥ 1 - ε`.

* The two crossings are positive (`S13.cross_pos`) and measurable (`S13.measurable_cross_rule`),
  so they have positive lower quantiles (`s20_exists_lower_quantile`).
* For (ii): Lemma 13.2's second inverse moments (`S13.lemma13_2_base_moments`, in the unit
  `r^{ξQ} e^{ξ h_r(z)}`) give the first unnormalized inverse moment
  (`S14.canonical_inverse_crossing_firstMoment`); Markov and the union bound over the grid give a
  failure `≤ B 33^d 4^{-n}` at depth `n` (the computation of `S13.ae_dyadic_crossing_lower`), and a
  deterministic depth `N` leaves total failure `≤ ε/3`; `s20mod_invHolder_det` turns the event
  into the bound with constant `16(√d+1)2^N` and exponent `α = (ξQ + 1 + ξ² + d + 2)⁻¹`.
* Locality: all crossings are of closed shells inside `{1/2 ≤ |x|_∞ ≤ 5}`, so the event is
  constant across good fields with the same internal metric on the annulus
  (`s20mod_cross_eq_good`), and `s20mod_localVersion` gives its `restrictionSigma` version.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox cbox latPt)
open HigherDimLQGMetric.DGZ (lsph linfDist)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

variable {d : ℕ}

/-- A closed cubical shell about the origin with radii in `[1/2, 5]` lies in the annulus. -/
theorem s20mod_shell0_sub_V (hd : 1 ≤ d) {a b : ℝ} (ha0 : 0 < a) (ha : 1 / 2 ≤ a)
    (hb : b ≤ 5) : cbox (0 : Space d) b \ obox (0 : Space d) a ⊆ (s20modV d : Set (Space d)) := by
  rintro x ⟨hx1, hx2⟩
  have hd0 : 0 < d := by omega
  have hb0 : 0 ≤ b := by
    have h1 : ∀ i, |x i - (0 : Space d) i| ≤ b := hx1
    exact (abs_nonneg _).trans (h1 ⟨0, hd0⟩)
  have h1 := (s20_mem_cbox_iff hb0).mp hx1
  have h2 : ¬ s20Rad (x - 0) < a := fun h => hx2 ((s20_mem_obox_iff ha0).mpr h)
  rw [sub_zero] at h1 h2
  exact s20mod_mem_V hd (by linarith) (by linarith)

/-- The grid crossing at a near-shell site of depth `n ≥ 4` is local. -/
theorem s20mod_site_sub_V (hd : 1 ≤ d) {n : ℕ} (hn : 4 ≤ n) {v : Fin d → ℤ}
    (hv : S20modSite d n v) :
    cbox (latPt ((2 : ℝ)⁻¹ ^ n / 4) v) (2 * (2 : ℝ)⁻¹ ^ n) \
      obox (latPt ((2 : ℝ)⁻¹ ^ n / 4) v) ((2 : ℝ)⁻¹ ^ n) ⊆ (s20modV d : Set (Space d)) := by
  have hr : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hr0 : 0 ≤ (2 : ℝ)⁻¹ ^ n := by positivity
  have h1 := hv.2.1
  have h2 := hv.2.2
  refine s20mod_shell_sub_V hd (by positivity) ?_ ?_
  · norm_num at hr ⊢; linarith
  · norm_num at hr ⊢; linarith

/-- **Clauses (i) and (ii) on a local event.** For a strong rule and `ε > 0` there are positive
crossing bounds `c₁, c₂`, a deterministic constant `M` and an exponent `β > 0` (with `α = β⁻¹`),
and an event in `restrictionSigma` of `ann 0 (1/4) (8d)` of failure `≤ ε`, on which almost surely
the crossing bounds and the inverse Hölder bound hold. -/
theorem s20mod_crossEvent (p : Parameters) {E : Rule p} (hE : Strong p E) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ c₁ c₂ M β : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < β ∧ ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (ann 0 (1 / 4) (8 * p.d))] F ∧
      normLGFLaw p.d Fᶜ ≤ ENNReal.ofReal ε ∧
      ∀ᵐ h ∂normLGFLaw p.d, h ∈ F →
        (∀ x y, s20Rad x = 3 → s20Rad y = 2 → ENNReal.ofReal c₁ ≤ (E h).toExtMetric (x, y)) ∧
        (∀ x y, s20Rad x = 2 → s20Rad y = 3 / 2 →
          ENNReal.ofReal c₂ ≤ (E h).toExtMetric (x, y)) ∧
        (∀ x ∈ s20cShell p.d 1 4, ∀ y ∈ s20cShell p.d 1 4,
          ENNReal.ofReal ‖x - y‖ ≤ ENNReal.ofReal M * (E h).toExtMetric (x, y) ^ β⁻¹) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have hd1 : 1 ≤ p.d := le_trans (by norm_num) p.dimension
  have : IsProbabilityMeasure (normLGFLaw p.d) := (normLGFLaw_spec_holds p.d hd2).1
  have hbase : IsNormalizedLGF id (normLGFLaw p.d) := (normLGFLaw_spec_holds p.d hd2).2.1
  set μ := normLGFLaw p.d with hμ
  set ξ := p.ξ.1 with hξdef
  have hξ : 0 < ξ := p.ξ.2
  have hQ : 0 < Q p := hE.1
  have hε3 : 0 < ε / 3 := by positivity
  -- crossing measurability
  have hmeas : ∀ (z : Space p.d) (a b : ℝ), Measurable fun h => S13.cross (E h).toExtMetric z a b :=
    fun z a b => S13.measurable_cross_rule p E hE.2.1.borel z a b
  -- Lemma 13.2's second inverse moment and the first unnormalized moment
  obtain ⟨Cm, hCm, hmom⟩ := S13.lemma13_2_base_moments p E hE.2.1 hE.1 hE.2.2
    (S11.srcKernel p.d) (a := 1) (b := 2) one_pos one_lt_two μ id hbase 2 two_pos
  have hprofile : ∀ s r : ℝ, 0 < s → s ≤ r →
      (1 : ℝ)⁻¹ * (s / r) ^ (ξ * Q p + 1) ≤ s ^ (ξ * Q p) / r ^ (ξ * Q p) := by
    intro s r hs hsr
    have hr : 0 < r := hs.trans_le hsr
    rw [inv_one, one_mul, ← Real.div_rpow hs.le hr.le]
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos hs hr) ((div_le_one hr).mpr hsr)
      (by linarith)
  obtain ⟨B, hB, hfirst⟩ := S14.canonical_inverse_crossing_firstMoment hd2 μ
    (fun g => (E g).toExtMetric) id hbase ξ (Q p) hξ (fun r => r ^ (ξ * Q p))
    (fun r hr => Real.rpow_pos_of_pos hr _) one_pos hprofile
    (fun r z => (hmeas z _ _).aemeasurable) hCm
    (fun r _ z => by
      have h := hmom r z
      simp only [one_mul, id] at h
      exact h)
    (Real.sqrt p.d * 4)
  set t : ℝ := (ξ * Q p + 1) + ξ ^ 2 with ht
  set β : ℝ := t + p.d + 2 with hβdef
  have hβ : 0 < β := by rw [hβdef, ht]; positivity
  -- the failure at depth `n`
  let Bad : ℕ → Set (Distribution p.d) := fun n => ⋃ v ∈ S13.dyadicGrid p.d 4 n,
    {h | S13.cross (E h).toExtMetric (latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
      ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n) < ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ β)}
  set K : ℝ := B.toReal * (8 * ((4 : ℕ) : ℝ) + 1) ^ p.d with hK
  have hK0 : 0 ≤ K := by positivity
  have hBad : ∀ n, μ (Bad n) ≤ ENNReal.ofReal (K * ((1 : ℝ) / 4) ^ n) := by
    intro n
    have hr : 0 < (2 : ℝ)⁻¹ ^ n := by positivity
    have hsite (v) (hv : v ∈ S13.dyadicGrid p.d 4 n) :
        μ {h | S13.cross (E h).toExtMetric (latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
          ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n) < ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ β)} ≤
          B * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (p.d + 2 : ℕ)) := by
      calc
        _ ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ β) *
            ∫⁻ h, (S13.cross (E h).toExtMetric (latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
              ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n))⁻¹ ∂μ :=
          S13.measure_lt_le_inverseMoment μ (hmeas _ _ _).aemeasurable
            (Real.rpow_pos_of_pos hr _)
        _ ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ β) *
            (B * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (-t))) :=
          mul_le_mul' le_rfl (hfirst ⟨(2 : ℝ)⁻¹ ^ n, hr⟩ (pow_le_one₀ (by norm_num) (by norm_num))
            _ (S13.dyadicGrid_norm_le hv))
        _ = _ := by
          rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr]
          have he : β + -t = ((p.d + 2 : ℕ) : ℝ) := by rw [hβdef]; push_cast; ring
          rw [he, Real.rpow_natCast]
    calc
      μ (Bad n) ≤ ∑ v ∈ S13.dyadicGrid p.d 4 n, μ {h | S13.cross (E h).toExtMetric
          (latPt ((2 : ℝ)⁻¹ ^ n / 4) v) ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n) <
            ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ β)} :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ S13.dyadicGrid p.d 4 n,
          B * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (p.d + 2 : ℕ)) :=
        Finset.sum_le_sum hsite
      _ = B * ENNReal.ofReal ((S13.dyadicGrid p.d 4 n).card *
          ((2 : ℝ)⁻¹ ^ n) ^ (p.d + 2 : ℕ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
        ring
      _ ≤ B * ENNReal.ofReal ((((8 * ((4 : ℕ) : ℝ) + 1) * 2 ^ n) ^ p.d) *
          ((2 : ℝ)⁻¹ ^ n) ^ (p.d + 2 : ℕ)) := by
        gcongr
        exact S13.dyadicGrid_card_le p.d 4 n
      _ = B * ENNReal.ofReal ((8 * ((4 : ℕ) : ℝ) + 1) ^ p.d * ((1 : ℝ) / 4) ^ n) := by
        congr 2
        rw [mul_pow, pow_add]
        have hcancel : ((2 : ℝ) ^ n) ^ p.d * (((2 : ℝ)⁻¹ ^ n) ^ p.d) = 1 := by
          rw [← mul_pow, ← mul_pow]
          norm_num
        have hsquare : (((2 : ℝ)⁻¹ ^ n) ^ 2) = ((1 : ℝ) / 4) ^ n := by
          rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
          norm_num
        calc
          _ = (8 * ((4 : ℕ) : ℝ) + 1) ^ p.d *
              (((2 : ℝ) ^ n) ^ p.d * (((2 : ℝ)⁻¹ ^ n) ^ p.d)) *
                (((2 : ℝ)⁻¹ ^ n) ^ 2) := by ring
          _ = _ := by rw [hcancel, hsquare, mul_one]
      _ = ENNReal.ofReal (K * ((1 : ℝ) / 4) ^ n) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hB.ne]
        rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, hK, mul_assoc]
  -- the deterministic depth
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one
    (show 0 < ε / 3 / ((K + 1) * (4 / 3)) by positivity) (show (1 : ℝ) / 4 < 1 by norm_num)
  set N : ℕ := max n₁ 4 with hN
  have hN4 : 4 ≤ N := le_max_right _ _
  have hNsmall : K * ((1 : ℝ) / 4) ^ N * (4 / 3) ≤ ε / 3 := by
    have h1 : ((1 : ℝ) / 4) ^ N ≤ ((1 : ℝ) / 4) ^ n₁ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
    have h2 : ((1 : ℝ) / 4) ^ N < ε / 3 / ((K + 1) * (4 / 3)) := h1.trans_lt hn₁
    rw [lt_div_iff₀ (by positivity)] at h2
    have h3 : 0 ≤ ((1 : ℝ) / 4) ^ N := by positivity
    nlinarith
  have htail : μ (⋃ n, Bad (n + N)) ≤ ENNReal.ofReal (ε / 3) := by
    have hsum : Summable fun n : ℕ => K * ((1 : ℝ) / 4) ^ N * ((1 : ℝ) / 4) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    calc μ (⋃ n, Bad (n + N)) ≤ ∑' n, μ (Bad (n + N)) := measure_iUnion_le _
      _ ≤ ∑' n, ENNReal.ofReal (K * ((1 : ℝ) / 4) ^ N * ((1 : ℝ) / 4) ^ n) :=
          ENNReal.tsum_le_tsum fun n => (hBad (n + N)).trans (le_of_eq (by
            rw [pow_add]; ring_nf))
      _ = ENNReal.ofReal (∑' n, K * ((1 : ℝ) / 4) ^ N * ((1 : ℝ) / 4) ^ n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum).symm
      _ = ENNReal.ofReal (K * ((1 : ℝ) / 4) ^ N * (1 - 1 / 4)⁻¹) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ ≤ ENNReal.ofReal (ε / 3) := by
          apply ENNReal.ofReal_le_ofReal
          have : ((1 : ℝ) - 1 / 4)⁻¹ = 4 / 3 := by norm_num
          rw [this]
          exact hNsmall
  -- the two crossing quantiles
  have hpos : ∀ (a b : ℝ), a < b → ∀ᵐ h ∂μ, 0 < S13.cross (E h).toExtMetric 0 a b :=
    fun a b hab => Eventually.of_forall fun h => S13.cross_pos (E h) 0 hab
  obtain ⟨c₁, hc₁, hc₁fail⟩ := s20_exists_lower_quantile (hmeas 0 2 3).aemeasurable
    (hpos 2 3 (by norm_num)) hε3
  obtain ⟨c₂, hc₂, hc₂fail⟩ := s20_exists_lower_quantile (hmeas 0 (3 / 2) 2).aemeasurable
    (hpos (3 / 2) 2 (by norm_num)) hε3
  -- the event
  let Ev : Set (Distribution p.d) := {h |
    ENNReal.ofReal c₁ ≤ S13.cross (E h).toExtMetric 0 2 3 ∧
    ENNReal.ofReal c₂ ≤ S13.cross (E h).toExtMetric 0 (3 / 2) 2 ∧
    ∀ n : ℕ, N ≤ n → ∀ v : Fin p.d → ℤ, S20modSite p.d n v →
      ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ β) ≤
        S13.cross (E h).toExtMetric (latPt ((2 : ℝ)⁻¹ ^ n / 4) v) ((2 : ℝ)⁻¹ ^ n)
          (2 * (2 : ℝ)⁻¹ ^ n)}
  have hEvm : MeasurableSet Ev := by
    have e : Ev = {h | ENNReal.ofReal c₁ ≤ S13.cross (E h).toExtMetric 0 2 3} ∩
        ({h | ENNReal.ofReal c₂ ≤ S13.cross (E h).toExtMetric 0 (3 / 2) 2} ∩
          ⋂ n ∈ {n : ℕ | N ≤ n}, ⋂ v ∈ {v : Fin p.d → ℤ | S20modSite p.d n v},
            {h | ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ β) ≤
              S13.cross (E h).toExtMetric (latPt ((2 : ℝ)⁻¹ ^ n / 4) v) ((2 : ℝ)⁻¹ ^ n)
                (2 * (2 : ℝ)⁻¹ ^ n)}) := by
      ext h
      simp only [Ev, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    rw [e]
    refine (measurableSet_le measurable_const (hmeas _ _ _)).inter
      ((measurableSet_le measurable_const (hmeas _ _ _)).inter ?_)
    exact MeasurableSet.biInter (Set.to_countable _) fun n _ =>
      MeasurableSet.biInter (Set.to_countable _) fun v _ =>
        measurableSet_le measurable_const (hmeas _ _ _)
  have hEvc : μ Evᶜ ≤ ENNReal.ofReal ε := by
    have hsub : Evᶜ ⊆ {h | S13.cross (E h).toExtMetric 0 2 3 ≤ ENNReal.ofReal c₁} ∪
        ({h | S13.cross (E h).toExtMetric 0 (3 / 2) 2 ≤ ENNReal.ofReal c₂} ∪
          ⋃ n, Bad (n + N)) := by
      intro h hh
      simp only [Ev, mem_compl_iff, mem_ofPred_eq, not_and_or, not_forall, not_le] at hh
      rcases hh with h1 | h2 | ⟨n, hn, v, hv, hlt⟩
      · exact Or.inl h1.le
      · exact Or.inr (Or.inl h2.le)
      · refine Or.inr (Or.inr (mem_iUnion.mpr ⟨n - N, ?_⟩))
        have hnN : n - N + N = n := Nat.sub_add_cancel hn
        rw [hnN]
        exact mem_biUnion hv.1 hlt
    calc μ Evᶜ ≤ μ {h | S13.cross (E h).toExtMetric 0 2 3 ≤ ENNReal.ofReal c₁} +
          (μ {h | S13.cross (E h).toExtMetric 0 (3 / 2) 2 ≤ ENNReal.ofReal c₂} +
            μ (⋃ n, Bad (n + N))) :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_union_le _ _)))
      _ ≤ ENNReal.ofReal (ε / 3) + (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) :=
          add_le_add hc₁fail.le (add_le_add hc₂fail.le htail)
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add hε3.le (by positivity)]
          congr 1
          ring
  -- locality and the version
  obtain ⟨FE, hgood⟩ := s20mod_ae_good p hE
  obtain ⟨F, hFm, hEvF⟩ := s20mod_localVersion p hgood Ev hEvm.nullMeasurableSet
    (by
      intro h h' hg hg' hS
      have e1 := s20mod_cross_eq_good hg hg' hS 0 (by norm_num : (2 : ℝ) < 3)
        (s20mod_shell0_sub_V hd1 (by norm_num) (by norm_num) (by norm_num))
      have e2 := s20mod_cross_eq_good hg hg' hS 0 (by norm_num : (3 / 2 : ℝ) < 2)
        (s20mod_shell0_sub_V hd1 (by norm_num) (by norm_num) (by norm_num))
      have e3 : ∀ n : ℕ, N ≤ n → ∀ v : Fin p.d → ℤ, S20modSite p.d n v →
          S13.cross (E h).toExtMetric (latPt ((2 : ℝ)⁻¹ ^ n / 4) v) ((2 : ℝ)⁻¹ ^ n)
              (2 * (2 : ℝ)⁻¹ ^ n) =
            S13.cross (E h').toExtMetric (latPt ((2 : ℝ)⁻¹ ^ n / 4) v) ((2 : ℝ)⁻¹ ^ n)
              (2 * (2 : ℝ)⁻¹ ^ n) := fun n hn v hv =>
        s20mod_cross_eq_good hg hg' hS _
          (by linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ n by positivity])
          (s20mod_site_sub_V hd1 (hN4.trans hn) hv)
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨e1 ▸ h1, e2 ▸ h2, fun n hn v hv => (e3 n hn v hv) ▸ h3 n hn v hv⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨e1 ▸ h1, e2 ▸ h2, fun n hn v hv => (e3 n hn v hv).symm ▸ h3 n hn v hv⟩)
  refine ⟨c₁, c₂, 16 * (Real.sqrt p.d + 1) * 2 ^ N, β, hc₁, hc₂, hβ, F, hFm, ?_, ?_⟩
  · rw [← measure_congr hEvF.compl]
    exact hEvc
  · filter_upwards [hEvF.mem_iff, hgood] with h hiff hg hF
    obtain ⟨h1, h2, h3⟩ := hiff.mpr hF
    refine ⟨fun x y hx hy => ?_, fun x y hx hy => ?_, ?_⟩
    · exact h1.trans (s20mod_le_of_cross (by norm_num) (by norm_num) hx hy)
    · exact h2.trans (s20mod_le_of_cross (by norm_num) (by norm_num) hx hy)
    · exact s20mod_invHolder_det (E h) hg.2.2.1 (fun hP hl => hg.2.2.2 _ 0 1 hP hl) hβ h3

end PositiveQMetric
