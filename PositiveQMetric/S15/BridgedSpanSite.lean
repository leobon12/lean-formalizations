import PositiveQMetric.S15.BridgedSpanFinal

/-!
# PR-SV-15 round 4: Lemma 13.14 per chain, with the site units directly

`PerChainEnvelopeInput` asks for units `v` that lie below the site units `s_{ρ/4}(z)` at **every**
sample and every nearby site. Such `v` are infima of sphere averages over a neighbourhood of the
centre, which are not functions of the field on an annulus, so their ratios cannot feed Lemma 2.3.
This file restates the per-chain input with the site units in the good event itself.

* `PerChainSpanInput`: on every 64-adic chain, outside probability `C e^{-κ n}` at most `n/64` of
  the first `n` levels fail `span(cbox x ρ_{k+1}) ≤ AH s_{ρ_{k+1}/4}(z)` for some admissible
  constrained geodesic and some site `z` with `|z - x|_∞ < ρ_{k+1}/4`; `κ ≥ 2d log 64 + 1`. The
  chain top is comparable to `ρm Rr` (between `ρm Rr/128` and `ρm Rr/2`, up to `√d + 1`), and the
  centre has clearance `ρm Rr/2` from the complement of the constraint, so every box of the chain
  lies inside it. Centres without clearance are never visited by the clear geodesics the consumer
  tests, so their levels are good for nonnegative units.
* `perChainSpan_of_perChainEnvelope`: the old input implies the new one (so the new one is weaker).
* `chainGoodLevel_of_siteChain`, **`chainSpanDensity_of_perChainSpan`**,
  **`s18CappedSpanEnvelope_of_perChainSpan`**, **`i11_cappedSpanEnvelope_of_perChainSpan`**.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

variable {d : ℕ}

open Classical in
/-- **Lemma 13.14 on 64-adic chains with site units** (constants fixed before the radius, the
centre and the chain). The admissible geodesics are the constrained unit-speed geodesics with
span at most `Lcap s_R(0)` in the top box and endpoints outside every box of the chain. -/
def PerChainSpanInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (AH : ℝ) : Prop :=
  ∀ Lcap ρm : ℝ, 0 < ρm → ∃ C κ : ℝ, 0 ≤ C ∧ 2 * d * Real.log 64 + 1 ≤ κ ∧
    ∀ Rr : ℝ, 0 < Rr → ∀ (x : Space d) (ρ : ℕ → ℝ) (jtop : ℤ),
      (∀ k : ℕ, ρ k = 4 * (64 : ℝ) ^ (jtop - (k : ℤ))) →
      Real.sqrt d * ρ 0 + ρ 0 ≤ ρm * Rr / 2 → ρm * Rr / 128 < Real.sqrt d * ρ 0 + ρ 0 →
      (∀ y ∉ cappedConstraint (0 : Space d) Rr, ρm * Rr / 2 ≤ dist x y) →
      ∀ n : ℕ, P {ω | (1 / 64 : ℝ) * n < (((Finset.range n).filter
          (fun k => ¬ ∀ (Q : ℝ → Space d) (L : ℝ),
            ChainAdmissible (A ω) (cappedConstraint (0 : Space d) Rr) x ρ (Lcap * s Rr 0 ω) Q L →
            ∀ z : Space d, cubicalRadius (z - x) < ρ (k + 1) / 4 →
              visitSpan Q L (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) ≤
                AH * s (ρ (k + 1) / 4) z ω)).card : ℝ)} ≤
        ENNReal.ofReal (C * Real.exp (-κ * n))

/-- Admissibility is monotone in the top bound. -/
theorem ChainAdmissible.mono_top {A : ExtMetric (Space d)} {Kg : Set (Space d)} {x : Space d}
    {ρ : ℕ → ℝ} {top top' : ℝ} {P : ℝ → Space d} {L : ℝ} (h : ChainAdmissible A Kg x ρ top P L)
    (htop : top ≤ top') : ChainAdmissible A Kg x ρ top' P L :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.trans htop, h.2.2.2.2.2.2⟩

open Classical in
/-- The old per-chain input (units below the site units) implies the new one. -/
theorem perChainSpan_of_perChainEnvelope {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (AH : ℝ)
    (h : PerChainEnvelopeInput P A s AH) : PerChainSpanInput P A s AH := by
  intro Lcap ρm hρm
  obtain ⟨a, b, κV, Cinit, ha, hb, hCinit, hAH, hrate, hchain⟩ := h Lcap ρm hρm
  have hCfin : Cinit ^ ((1 : ℝ) / 3) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hCinit.ne).ne
  refine ⟨(Cinit ^ ((1 : ℝ) / 3)).toReal * Real.exp a, a * (1 / 64) - (κV + 1) / 3,
    by positivity, hrate, fun Rr hRr x ρ jtop hρ hmarg _ _ n => ?_⟩
  obtain ⟨v, A₀, hv0, htop, hvs, hbound⟩ := hchain Rr hRr x ρ jtop hρ hmarg
  have hAH0 : 0 ≤ AH := by
    rw [hAH]; have := Real.add_one_le_exp (b + a); linarith
  refine (measure_mono ?_).trans ((hbound n).trans_eq ?_)
  · intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    refine lt_of_lt_of_le hω (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro k
    simp only [Finset.mem_filter]
    rintro ⟨hkn, hk⟩
    refine ⟨hkn, fun hgood => hk ?_⟩
    intro Q L hadm z hz
    have h1 := hgood Q L (hadm.mono_top (htop ω))
    rw [hAH]
    calc _ ≤ v (k + 1) ω * (Real.exp (b + a) - 1) := h1
      _ ≤ s (ρ (k + 1) / 4) z ω * (Real.exp (b + a) - 1) :=
          mul_le_mul_of_nonneg_right (hvs k ω z hz) (by
            have := Real.add_one_le_exp (b + a); linarith)
      _ = _ := mul_comm _ _
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hCfin]

/-- Points of a closed cubical box are within `√d r` of its centre. -/
theorem dist_le_of_mem_cbox {x z : Space d} {r : ℝ} (hr : 0 ≤ r)
    (hz : z ∈ HigherDimLFPP.DGZ.cbox x r) : dist z x ≤ Real.sqrt d * r := by
  have h1 : cubicalRadius (z - x) ≤ r := by
    unfold cubicalRadius
    rw [pi_norm_le_iff_of_nonneg hr]
    intro i
    have := hz i
    simpa [Real.norm_eq_abs] using this
  rw [dist_eq_norm]
  have h2 := norm_le_sqrt_mul_cubicalRadius (z - x)
  nlinarith [Real.sqrt_nonneg (d : ℝ)]

/-- **A good site-unit chain level gives a good window level.** -/
theorem chainGoodLevel_of_siteChain {A : ExtMetric (Space d)} (hval : Continuous A.val)
    {s : ℝ → Space d → ℝ} {AH Lcap ρ R sR : ℝ} {x' : Space d} {ρc : ℕ → ℝ}
    {j : ℤ} {k : ℕ} (hρc : ρc (k + 1) = 4 * (64 : ℝ) ^ j) (hρcpos : ∀ m, 0 < ρc m)
    (hρcR : ∀ m, Real.sqrt d * ρc m + ρc m ≤ ρ * R / 2)
    (hchain : ∀ (P : ℝ → Space d) (L : ℝ),
      ChainAdmissible A (cappedConstraint (0 : Space d) R) x' ρc (Lcap * sR) P L →
      ∀ z : Space d, cubicalRadius (z - x') < ρc (k + 1) / 4 →
        visitSpan P L (HigherDimLFPP.DGZ.cbox x' (ρc (k + 1))) ≤ AH * s (ρc (k + 1) / 4) z) :
    ChainGoodLevel A s AH Lcap ρ R sR x' j := by
  intro L Q hgeo hunit hL hclear hsep0 hsepL z hz
  have hL0 : 0 ≤ L := hgeo.1.1
  have hend : ∀ m, (Q 0 : Space d) ∉ HigherDimLFPP.DGZ.obox x' (ρc m) ∧
      (Q L : Space d) ∉ HigherDimLFPP.DGZ.obox x' (ρc m) := by
    intro m
    refine ⟨fun hin => ?_, fun hin => ?_⟩
    · have := dist_lt_of_mem_obox (hρcpos m) hin
      linarith [hρcR m]
    · have := dist_lt_of_mem_obox (hρcpos m) hin
      linarith [hρcR m]
  have hadm : ChainAdmissible A (cappedConstraint (0 : Space d) R) x' ρc (Lcap * sR)
      (fun t => (Q t : Space d)) L :=
    ⟨hgeo.1, hval.comp_continuousOn hgeo.1.2,
      fun u v hu huv hv => len_eq_of_hasUnitSpeedOn hunit hu huv hv,
      constrainedTimeGeodesic_of_constrained hgeo hunit, hend,
      (visitSpan_le _ hL0 _).trans hL, fun t _ => (Q t).2⟩
  have hq : ρc (k + 1) / 4 = (64 : ℝ) ^ j := by rw [hρc]; ring
  have h := hchain _ L hadm z (by rw [hq]; exact hz)
  rw [hq, hρc] at h
  exact h

open Classical in
theorem chainSpanDensity_of_perChainSpan {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (AH : ℝ)
    (hval : ∀ᵐ ω ∂P, Continuous (A ω).val) (hAH0 : 0 ≤ AH)
    (hs0 : ∀ r : ℝ, 0 < r → ∀ z ω, 0 ≤ s r z ω) (h : PerChainSpanInput P A s AH) :
    ChainSpanDensityInput P A s AH := by
  intro Lcap ρm hρm
  obtain ⟨C, κ, hC, hκ, hchain⟩ := h Lcap ρm hρm
  set B₀ : ℝ := 2 * d * Real.log 64 + 1 with hB₀
  have hlog64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have hB₀pos : 0 < B₀ := by positivity
  set c₁ : ℝ := ρm / (8 * (Real.sqrt d + 1)) with hc₁
  have hc₁pos : 0 < c₁ := by positivity
  set L₀ : ℝ := max 0 ((Real.logb 64 c₁ + 5) / 2) with hL₀
  set ε₁ : ℝ := min (c₁ / 64) ((64 : ℝ) ^ (-L₀)) with hε₁
  have hε₁pos : 0 < ε₁ := lt_min (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)
  set N₀ : ℝ := Real.logb 64 ε₁⁻¹ + 1 with hN₀
  set Cg : ℝ := C with hCg
  refine ⟨max Cg (Real.exp (B₀ * N₀)), fun R hR ε hε hε64 x' => ?_⟩
  set W := HigherDimLQGMetric.scaleWin ε R with hW
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hε hR
  have hWcount := HigherDimLQGMetric.s4c_scaleWin_count hε hε64 hR
  by_cases hsmall : ε < ε₁
  · -- the 64-adic chain at `x'`
    obtain ⟨jtop, hj1, hj2⟩ := exists_mem_Ico_zpow (mul_pos hc₁pos hR) (by norm_num : (1 : ℝ) < 64)
    obtain ⟨m, hm1, hm2⟩ := exists_mem_Ico_zpow (mul_pos (pow_pos hε 2) hR)
      (by norm_num : (1 : ℝ) < 64)
    set ρc : ℕ → ℝ := fun k => 4 * (64 : ℝ) ^ (jtop - (k : ℤ)) with hρcdef
    have h64 : (1 : ℝ) < 64 := by norm_num
    have hρanti : ∀ k, ρc (k + 1) ≤ ρc k := fun k => by
      simp only [ρc]
      gcongr
      · norm_num
      · linarith
    have hρpos : ∀ k, 0 < ρc k := fun k => by simp only [ρc]; positivity
    have hρ0 : Real.sqrt d * ρc 0 + ρc 0 ≤ ρm * R / 2 := by
      have h0 : ρc 0 = 4 * (64 : ℝ) ^ jtop := by simp [ρc]
      rw [h0]
      have hs := Real.sqrt_nonneg (d : ℝ)
      calc Real.sqrt d * (4 * (64 : ℝ) ^ jtop) + 4 * (64 : ℝ) ^ jtop
          = (Real.sqrt d + 1) * 4 * (64 : ℝ) ^ jtop := by ring
        _ ≤ (Real.sqrt d + 1) * 4 * (c₁ * R) :=
            mul_le_mul_of_nonneg_left hj1 (by positivity)
        _ = ρm * R / 2 := by rw [hc₁]; field_simp; ring
    have hρ0low : ρm * R / 128 < Real.sqrt d * ρc 0 + ρc 0 := by
      have h0 : ρc 0 = 4 * (64 : ℝ) ^ jtop := by simp [ρc]
      rw [h0]
      have hj2' : c₁ * R / 64 < (64 : ℝ) ^ jtop := by
        have := hj2
        rw [zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)] at this
        linarith
      have hs := Real.sqrt_nonneg (d : ℝ)
      have hne : Real.sqrt (d : ℝ) + 1 ≠ 0 := by positivity
      have hc : ρm * R / 128 = (Real.sqrt d + 1) * 4 * (c₁ * R / 64) := by
        rw [hc₁]; field_simp; ring
      rw [hc]
      have := mul_lt_mul_of_pos_left hj2' (show (0 : ℝ) < (Real.sqrt d + 1) * 4 by positivity)
      linarith
    -- window levels are chain levels
    have hεc : ε * R < (64 : ℝ) ^ jtop := by
      have h1 : ε ≤ c₁ / 64 := (hsmall.le.trans (min_le_left _ _))
      rw [zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)] at hj2
      nlinarith
    have hjW : ∀ j ∈ W, m ≤ j ∧ j < jtop := by
      intro j hj
      refine ⟨(zpow_le_zpow_iff_right₀ h64).mp (hm1.trans hj.1),
        (zpow_lt_zpow_iff_right₀ h64).mp (hj.2.trans_lt hεc)⟩
    -- a centre without clearance: no admissible geodesic visits its boxes
    rcases Classical.em (∃ y ∉ cappedConstraint (0 : Space d) R, dist x' y < ρm * R / 2) with
      ⟨y₀, hy₀K, hy₀⟩ | hclear'
    · have hgood : ∀ ω, ∀ j ∈ W,
          ChainGoodLevel (A ω) (fun r z => s r z ω) AH Lcap ρm R (s R 0 ω) x' j := by
        intro ω j hj L Q hgeo hunit hL hcl hsep0 hsepL z hz
        have hj64 : (64 : ℝ) ^ j ≤ (64 : ℝ) ^ jtop :=
          zpow_le_zpow_right₀ (by norm_num) (hjW j hj).2.le
        have h0 : ρc 0 = 4 * (64 : ℝ) ^ jtop := by simp [ρc]
        have hpos : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
        have hnot : ¬ (visitTimes (fun τ => (Q τ : Space d)) L
            (HigherDimLFPP.DGZ.cbox x' (4 * (64 : ℝ) ^ j))).Nonempty := by
          rintro ⟨t, ht, hQt⟩
          have h1 := hcl t ht y₀ hy₀K
          have h2 := dist_le_of_mem_cbox (by positivity) hQt
          have h3 := dist_triangle (Q t : Space d) x' y₀
          have hs := Real.sqrt_nonneg (d : ℝ)
          have h4 : Real.sqrt d * (4 * (64 : ℝ) ^ j) ≤ Real.sqrt d * ρc 0 := by
            rw [h0]; gcongr
          have h5 := hρpos 0
          linarith
        have hzero : S15.visitSpan (fun τ => (Q τ : Space d)) L
            (HigherDimLFPP.DGZ.cbox x' (4 * (64 : ℝ) ^ j)) = 0 := by
          unfold S15.visitSpan
          simp only [hnot, if_false]
        rw [hzero]
        exact mul_nonneg hAH0 (hs0 _ hpos z ω)
      have hempty : {ω | ¬ 16 * {j ∈ W | ¬ ChainGoodLevel (A ω) (fun r z => s r z ω) AH Lcap ρm R
          (s R 0 ω) x' j}.ncard ≤ W.ncard} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
        have he : {j ∈ W | ¬ ChainGoodLevel (A ω) (fun r z => s r z ω) AH Lcap ρm R
            (s R 0 ω) x' j} = ∅ := by
          ext j
          constructor
          · rintro ⟨hjW', hbad⟩
            exact (hbad (hgood ω j hjW')).elim
          · intro hj
            exact hj.elim
        rw [he, Set.ncard_empty]
        omega
      rw [hempty, measure_empty]
      exact bot_le
    have hclear : ∀ y ∉ cappedConstraint (0 : Space d) R, ρm * R / 2 ≤ dist x' y :=
      fun y hy => le_of_not_gt fun hlt => hclear' ⟨y, hy, hlt⟩
    have hbound := hchain R hR x' ρc jtop (fun _ => rfl) hρ0 hρ0low hclear
    set kOf : ℤ → ℕ := fun j => (jtop - 1 - j).toNat with hkOf
    have hkOfeq : ∀ j ∈ W, ((kOf j : ℕ) : ℤ) = jtop - 1 - j := fun j hj =>
      Int.toNat_of_nonneg (by linarith [(hjW j hj).2])
    have hρk : ∀ j ∈ W, ρc (kOf j + 1) = 4 * (64 : ℝ) ^ j := by
      intro j hj
      simp only [ρc]
      congr 2
      push_cast
      rw [hkOfeq j hj]
      ring
    set n : ℕ := (jtop - m).toNat with hn
    have hnZ : (n : ℤ) = jtop - m := Int.toNat_of_nonneg (by
      obtain ⟨jw, hjw⟩ := (scaleWin_nonempty hε hε64 hR (R := R))
      linarith [(hjW jw hjw).1, (hjW jw hjw).2])
    have hkn : ∀ j ∈ W, kOf j < n := by
      intro j hj
      have := hkOfeq j hj
      have h2 := (hjW j hj).1
      omega
    have hinj : Set.InjOn kOf W := by
      intro j₁ hj₁ j₂ hj₂ heq
      have e1 := hkOfeq j₁ hj₁
      have e2 := hkOfeq j₂ hj₂
      rw [heq] at e1
      omega
    have hWn : (W.ncard : ℝ) ≤ n := by
      have : W.ncard ≤ (Finset.range n).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard_of_injOn kOf (fun j hj => by simpa using hkn j hj) hinj
          (Finset.finite_toSet _)
      rw [Finset.card_range] at this
      exact_mod_cast this
    -- `n ≤ 4 |W|` for small `ε`
    have hn4 : 16 * (1 / 64 : ℝ) * n ≤ (W.ncard : ℝ) := by
      have hℓ : L₀ < Real.logb 64 ε⁻¹ := by
        rw [Real.lt_logb_iff_rpow_lt h64 (inv_pos.mpr hε)]
        have h1 : ε < (64 : ℝ) ^ (-L₀) := hsmall.trans_le (min_le_right _ _)
        rw [Real.rpow_neg (by norm_num)] at h1
        rw [lt_inv_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) hε]
        exact h1
      have hjm : ((jtop - m - 1 : ℤ) : ℝ) < Real.logb 64 (c₁ / ε ^ 2) := by
        rw [Real.lt_logb_iff_rpow_lt h64 (by positivity), Real.rpow_intCast]
        have hpos : (0 : ℝ) < (64 : ℝ) ^ (m + 1) := zpow_pos (by norm_num) _
        have he : (64 : ℝ) ^ (jtop - m - 1) = (64 : ℝ) ^ jtop / (64 : ℝ) ^ (m + 1) := by
          rw [← zpow_sub₀ (by norm_num : (64 : ℝ) ≠ 0)]; congr 1; ring
        rw [he, div_lt_iff₀ hpos]
        calc (64 : ℝ) ^ jtop ≤ c₁ * R := hj1
          _ = c₁ / ε ^ 2 * (ε ^ 2 * R) := by field_simp
          _ < c₁ / ε ^ 2 * (64 : ℝ) ^ (m + 1) :=
              mul_lt_mul_of_pos_left hm2 (by positivity)
      have hlogc : Real.logb 64 (c₁ / ε ^ 2) = Real.logb 64 c₁ + 2 * Real.logb 64 ε⁻¹ := by
        rw [Real.logb_div hc₁pos.ne' (by positivity), Real.logb_pow, Real.logb_inv]
        push_cast; ring
      have hL₀ge : (Real.logb 64 c₁ + 5) / 2 ≤ L₀ := le_max_right _ _
      have hnR : (n : ℝ) = ((jtop - m : ℤ) : ℝ) := by exact_mod_cast hnZ
      have hcast : ((jtop - m - 1 : ℤ) : ℝ) = ((jtop - m : ℤ) : ℝ) - 1 := by push_cast; ring
      rw [hcast, hlogc] at hjm
      rw [hnR]
      linarith
    -- the window event lies in the chain event, off the discontinuity set
    have hsub : {ω | ¬ 16 * {j ∈ W | ¬ ChainGoodLevel (A ω) (fun r z => s r z ω) AH Lcap ρm R
          (s R 0 ω) x' j}.ncard ≤ W.ncard} ⊆
        {ω | (1 / 64 : ℝ) * n < (((Finset.range n).filter
            (fun k => ¬ ∀ (Q : ℝ → Space d) (L : ℝ),
              ChainAdmissible (A ω) (cappedConstraint (0 : Space d) R) x' ρc (Lcap * s R 0 ω) Q L →
              ∀ z : Space d, cubicalRadius (z - x') < ρc (k + 1) / 4 →
                visitSpan Q L (HigherDimLFPP.DGZ.cbox x' (ρc (k + 1))) ≤
                  AH * s (ρc (k + 1) / 4) z ω)).card : ℝ)} ∪
          {ω | ¬ Continuous (A ω).val} := by
      intro ω hω
      by_cases hc : Continuous (A ω).val
      · left
        refine window_bad_subset_chain_bad (Ω := Ω)
          (good := fun ω j => Continuous (A ω).val →
            ChainGoodLevel (A ω) (fun r z => s r z ω) AH Lcap ρm R (s R 0 ω) x' j)
          (chainGood := fun ω k => ∀ (Q : ℝ → Space d) (L : ℝ),
            ChainAdmissible (A ω) (cappedConstraint (0 : Space d) R) x' ρc (Lcap * s R 0 ω) Q L →
            ∀ z : Space d, cubicalRadius (z - x') < ρc (k + 1) / 4 →
              visitSpan Q L (HigherDimLFPP.DGZ.cbox x' (ρc (k + 1))) ≤
                AH * s (ρc (k + 1) / 4) z ω)
          kOf hinj n hkn (fun ω j hj hcg hcont => ?_) hn4 ?_
        · refine chainGoodLevel_of_siteChain hcont (hρk j hj) hρpos (fun k => (?_ : _)) hcg
          · exact (le_trans (by
              have := hρanti
              have hmono : ρc k ≤ ρc 0 := by
                induction k with
                | zero => exact le_rfl
                | succ k ih => exact (hρanti k).trans ih
              nlinarith [Real.sqrt_nonneg (d : ℝ), hρpos k]) hρ0)
        · simp only [mem_ofPred_eq] at hω ⊢
          convert hω using 4
          ext j
          simp only [mem_ofPred_eq]
          constructor
          · rintro ⟨hjW', hng⟩; exact ⟨hjW', fun hg => hng fun _ => hg⟩
          · rintro ⟨hjW', hng⟩; exact ⟨hjW', fun hg => hng (hg hc)⟩
      · exact Or.inr hc
    have hnull : P {ω | ¬ Continuous (A ω).val} = 0 := ae_iff.mp hval
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ + _ := measure_union_le _ _
      _ = _ := by rw [hnull, add_zero]
      _ ≤ _ := hbound n
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul (le_max_left _ _) _ (Real.exp_pos _).le
            (le_trans hC (le_max_left _ _))
          apply Real.exp_le_exp.mpr
          have h1 : B₀ * (W.ncard : ℝ) ≤ κ * n :=
            mul_le_mul hκ hWn (Nat.cast_nonneg _) (by linarith)
          linarith
  · -- large `ε`: the window is short and the bound is trivial
    push Not at hsmall
    have hWle : (W.ncard : ℝ) ≤ N₀ := by
      have h1 := ncard_scaleWin_le hε (by linarith) hR
      have h2 : Real.logb 64 ε⁻¹ ≤ Real.logb 64 ε₁⁻¹ :=
        Real.logb_le_logb_of_le (by norm_num) (inv_pos.mpr hε)
          ((inv_le_inv₀ hε hε₁pos).mpr hsmall)
      rw [hN₀]; linarith
    calc P _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal (Real.exp (B₀ * N₀) * Real.exp (-B₀ * W.ncard) *
            Real.exp (B₀ * (W.ncard - N₀))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf
          simp
      _ ≤ ENNReal.ofReal (max Cg (Real.exp (B₀ * N₀)) * Real.exp (-B₀ * W.ncard)) := by
          apply ENNReal.ofReal_le_ofReal
          have h3 : Real.exp (B₀ * (W.ncard - N₀)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hB₀pos.le (by linarith))
          have h4 : 0 ≤ Real.exp (B₀ * N₀) * Real.exp (-B₀ * W.ncard) := by positivity
          calc Real.exp (B₀ * N₀) * Real.exp (-B₀ * W.ncard) * Real.exp (B₀ * (W.ncard - N₀))
              ≤ Real.exp (B₀ * N₀) * Real.exp (-B₀ * W.ncard) * 1 :=
                mul_le_mul_of_nonneg_left h3 h4
            _ ≤ _ := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le


/-- **Lemma 13.14 in the form SV-18.5 uses, from the site-unit per-chain statement.** -/
theorem s18CappedSpanEnvelope_of_perChainSpan {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (AH : ℝ)
    (hval : ∀ᵐ ω ∂P, Continuous (A ω).val) (hAH0 : 0 ≤ AH)
    (hs0 : ∀ r : ℝ, 0 < r → ∀ z ω, 0 ≤ s r z ω) (h : PerChainSpanInput P A s AH) :
    S18CappedSpanEnvelopeInput P A s AH :=
  s18CappedSpanEnvelope_of_chainDensity P A s AH
    (chainSpanDensity_of_perChainSpan P A s AH hval hAH0 hs0 h)

/-- **Lemma 13.14 in SV-18.5's capped form for a canonical rule**, from XFER-1 and the site-unit
per-chain statement. -/
theorem i11_cappedSpanEnvelope_of_perChainSpan {p : Assembly.Parameters}
    (H : Interfaces.XferS11Inputs p)
    {D : Assembly.Rule p} (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    {c : ℝ → ℝ} (hc0 : ∀ r, 0 < r → 0 ≤ c r) {AH : ℝ} (hAH0 : 0 ≤ AH)
    (h : PerChainSpanInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
      (Interfaces.i11RawUnit p c) AH) :
    S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
      (Interfaces.i11RawUnit p c) AH :=
  s18CappedSpanEnvelope_of_perChainSpan _ _ _ _
    ((Interfaces.i11_unitSpeedGeodesic_of_xfer H hD hDpre).mono fun _ hh => hh.1) hAH0
    (fun r hr _ _ => mul_nonneg (hc0 r hr) (Real.exp_pos _).le) h

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.perChainSpan_of_perChainEnvelope
#print axioms PositiveQMetric.S15.chainGoodLevel_of_siteChain
#print axioms PositiveQMetric.S15.chainSpanDensity_of_perChainSpan
#print axioms PositiveQMetric.S15.s18CappedSpanEnvelope_of_perChainSpan
#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_of_perChainSpan
