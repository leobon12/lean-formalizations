import PositiveQMetric.S15.BridgedSpanLink

/-!
# Lemma 13.14 in SV-18.5's capped form from the per-chain statement

* `PerChainEnvelopeInput`: the per-chain Lemma 13.14 on constrained geodesics, uniform over chains.
  This is exactly what `constrained_lemma_13_14_chain_of_cap` proves for one chain from
  SV-15.15's data, with the cap `b` uniform:
  * the chains are 64-adic, `ρ_k = 4·64^{j₀-k}` (degenerate chains would make it false);
  * the constants `a, b, κV, Cinit` are fixed before the radius, centre and chain;
  * the rate is `a/64 - (κV+1)/3 ≥ 2d log 64 + 1`;
  * the units `v` lie below the site units `s_{ρ_{k+1}/4}(z)`;
  * the initial envelope dominates the cap, `Lcap s_R(0) ≤ v_0 A_0`.
* `ncard_scaleWin_le`: `|Win(ε,R)| ≤ log₆₄ ε⁻¹ + 1`.
* **`chainSpanDensity_of_perChain`**: `PerChainEnvelopeInput` gives `ChainSpanDensityInput`. At each
  centre it uses the 64-adic chain `ρ_k = 4·64^{j₀-k}` with `64^{j₀} ≤ c₁ R`; window levels `j` are
  the chain levels `k + 1 = j₀ - j`. For large `ε` the window is short and the bound is trivial.
* **`s18CappedSpanEnvelope_of_perChain`**: hence `S18CappedSpanEnvelopeInput`, the span input in the
  form SV-18.5 uses (`capped_density_of_buffered_capped`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

variable {d : ℕ}

/-- `|Win(ε,R)| ≤ log₆₄ ε⁻¹ + 1`. -/
theorem ncard_scaleWin_le {ε R : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hR : 0 < R) :
    ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) ≤ Real.logb 64 ε⁻¹ + 1 := by
  rw [HigherDimLQGMetric.s4c_scaleWin_eq_Icc hε hR, ← Finset.coe_Icc, Set.ncard_coe_finset,
    Int.card_Icc]
  set x := Real.logb 64 (ε ^ 2 * R)
  set y := Real.logb 64 (ε * R)
  have hdiff : y - x = Real.logb 64 ε⁻¹ := by
    have hε0 : ε ≠ 0 := hε.ne'
    have hR0 : R ≠ 0 := hR.ne'
    simp only [x, y]
    rw [Real.logb_mul hε0 hR0, Real.logb_mul (pow_ne_zero 2 hε0) hR0, Real.logb_pow,
      Real.logb_inv]
    push_cast
    ring
  have h1 : ((⌊y⌋ + 1 - ⌈x⌉ : ℤ) : ℝ) ≤ y + 1 - x := by
    push_cast
    linarith [Int.floor_le y, Int.le_ceil x]
  rcases le_or_gt 0 (⌊y⌋ + 1 - ⌈x⌉) with h | h
  · rw [show ((⌊y⌋ + 1 - ⌈x⌉).toNat : ℝ) = ((⌊y⌋ + 1 - ⌈x⌉ : ℤ) : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg h]
    linarith
  · rw [Int.toNat_eq_zero.mpr h.le]
    have : (0 : ℝ) ≤ Real.logb 64 ε⁻¹ + 1 := by
      have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 64) (one_le_inv₀ hε |>.mpr hε1)
      linarith
    simpa using this

open Classical in
/-- **The per-chain Lemma 13.14, uniform over 64-adic chains** (the conclusion of
`constrained_lemma_13_14_chain_of_cap` with SV-15.15's data, constants fixed first). The chains are
the 64-adic ones `ρ_k = 4·64^{j₀-k}`: for degenerate chains (e.g. constant `ρ`) the statement
would force an almost sure span bound and fail. -/
def PerChainEnvelopeInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (AH : ℝ) : Prop :=
  ∀ Lcap ρm : ℝ, 0 < ρm → ∃ (a b κV : ℝ) (Cinit : ℝ≥0∞), 0 < a ∧ 0 ≤ b ∧ Cinit < ∞ ∧
    AH = Real.exp (b + a) - 1 ∧ 2 * d * Real.log 64 + 1 ≤ a * (1 / 64) - (κV + 1) / 3 ∧
    ∀ Rr : ℝ, 0 < Rr → ∀ (x : Space d) (ρ : ℕ → ℝ) (jtop : ℤ),
      (∀ k : ℕ, ρ k = 4 * (64 : ℝ) ^ (jtop - (k : ℤ))) →
      Real.sqrt d * ρ 0 + ρ 0 ≤ ρm * Rr / 2 →
      ∃ (v : ℕ → Ω → ℝ) (A₀ : Ω → ℝ), (∀ k ω, 0 ≤ v k ω) ∧
        (∀ ω, Lcap * s Rr 0 ω ≤ v 0 ω * A₀ ω) ∧
        (∀ k ω (z : Space d), cubicalRadius (z - x) < ρ (k + 1) / 4 →
          v (k + 1) ω ≤ s (ρ (k + 1) / 4) z ω) ∧
        ∀ n : ℕ, P {ω | (1 / 64 : ℝ) * n < (((Finset.range n).filter
            (fun k => ¬ ∀ (Q : ℝ → Space d) (L : ℝ),
              ChainAdmissible (A ω) (cappedConstraint (0 : Space d) Rr) x ρ (v 0 ω * A₀ ω) Q L →
              visitSpan Q L (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) ≤
                v (k + 1) ω * (Real.exp (b + a) - 1))).card : ℝ)} ≤
          Cinit ^ ((1 : ℝ) / 3) * ENNReal.ofReal (Real.exp a) *
            ENNReal.ofReal (Real.exp (-(a * (1 / 64) - (κV + 1) / 3) * n))

open Classical in
/-- **Per-chain Lemma 13.14 gives the per-centre window statement.** -/
theorem chainSpanDensity_of_perChain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (AH : ℝ)
    (hval : ∀ᵐ ω ∂P, Continuous (A ω).val) (h : PerChainEnvelopeInput P A s AH) :
    ChainSpanDensityInput P A s AH := by
  intro Lcap ρm hρm
  obtain ⟨a, b, κV, Cinit, ha, hb, hCinit, hAH, hrate, hchain⟩ := h Lcap ρm hρm
  set B₀ : ℝ := 2 * d * Real.log 64 + 1 with hB₀
  have hlog64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have hB₀pos : 0 < B₀ := by positivity
  set c₁ : ℝ := ρm / (8 * (Real.sqrt d + 1)) with hc₁
  have hc₁pos : 0 < c₁ := by positivity
  set L₀ : ℝ := max 0 ((Real.logb 64 c₁ + 5) / 2) with hL₀
  set ε₁ : ℝ := min (c₁ / 64) ((64 : ℝ) ^ (-L₀)) with hε₁
  have hε₁pos : 0 < ε₁ := lt_min (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)
  set N₀ : ℝ := Real.logb 64 ε₁⁻¹ + 1 with hN₀
  set Cg : ℝ := (Cinit ^ ((1 : ℝ) / 3)).toReal * Real.exp a with hCg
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
    obtain ⟨v, A₀, hv0, htop, hvs, hbound⟩ := hchain R hR x' ρc jtop (fun _ => rfl) hρ0
    -- window levels are chain levels
    have hεc : ε * R < (64 : ℝ) ^ jtop := by
      have h1 : ε ≤ c₁ / 64 := (hsmall.le.trans (min_le_left _ _))
      rw [zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)] at hj2
      nlinarith
    have hjW : ∀ j ∈ W, m ≤ j ∧ j < jtop := by
      intro j hj
      refine ⟨(zpow_le_zpow_iff_right₀ h64).mp (hm1.trans hj.1),
        (zpow_lt_zpow_iff_right₀ h64).mp (hj.2.trans_lt hεc)⟩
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
              ChainAdmissible (A ω) (cappedConstraint (0 : Space d) R) x' ρc (v 0 ω * A₀ ω) Q L →
              visitSpan Q L (HigherDimLFPP.DGZ.cbox x' (ρc (k + 1))) ≤
                v (k + 1) ω * (Real.exp (b + a) - 1))).card : ℝ)} ∪
          {ω | ¬ Continuous (A ω).val} := by
      intro ω hω
      by_cases hc : Continuous (A ω).val
      · left
        refine window_bad_subset_chain_bad (Ω := Ω)
          (good := fun ω j => Continuous (A ω).val →
            ChainGoodLevel (A ω) (fun r z => s r z ω) AH Lcap ρm R (s R 0 ω) x' j)
          (chainGood := fun ω k => ∀ (Q : ℝ → Space d) (L : ℝ),
            ChainAdmissible (A ω) (cappedConstraint (0 : Space d) R) x' ρc (v 0 ω * A₀ ω) Q L →
            visitSpan Q L (HigherDimLFPP.DGZ.cbox x' (ρc (k + 1))) ≤
              v (k + 1) ω * (Real.exp (b + a) - 1))
          kOf hinj n hkn (fun ω j hj hcg hcont => ?_) hn4 ?_
        · refine chainGoodLevel_of_chain hcont (hρk j hj) hρpos (fun k => (?_ : _)) (htop ω)
            (fun z hz => ?_) hcg
          · exact (le_trans (by
              have := hρanti
              have hmono : ρc k ≤ ρc 0 := by
                induction k with
                | zero => exact le_rfl
                | succ k ih => exact (hρanti k).trans ih
              nlinarith [Real.sqrt_nonneg (d : ℝ), hρpos k]) hρ0)
          · have he : 0 ≤ Real.exp (b + a) - 1 := by
              have := Real.add_one_le_exp (b + a); linarith
            have hz' : cubicalRadius (z - x') < ρc (kOf j + 1) / 4 := by
              rw [hρk j hj]; linarith
            have hv := hvs (kOf j) ω z hz'
            rw [hρk j hj, show 4 * (64 : ℝ) ^ j / 4 = (64 : ℝ) ^ j by ring] at hv
            rw [hAH]
            nlinarith
        · simp only [mem_ofPred_eq] at hω ⊢
          convert hω using 4
          ext j
          simp only [mem_ofPred_eq]
          constructor
          · rintro ⟨hjW', hng⟩; exact ⟨hjW', fun hg => hng fun _ => hg⟩
          · rintro ⟨hjW', hng⟩; exact ⟨hjW', fun hg => hng (hg hc)⟩
      · exact Or.inr hc
    have hnull : P {ω | ¬ Continuous (A ω).val} = 0 := ae_iff.mp hval
    have hCfin : Cinit ^ ((1 : ℝ) / 3) ≠ ∞ :=
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hCinit.ne).ne
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ + _ := measure_union_le _ _
      _ = _ := by rw [hnull, add_zero]
      _ ≤ _ := hbound n
      _ = ENNReal.ofReal (Cg * Real.exp (-(a * (1 / 64) - (κV + 1) / 3) * n)) := by
          rw [hCg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hCfin]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hCg0 : 0 ≤ Cg := by rw [hCg]; positivity
          apply mul_le_mul (le_max_left _ _) _ (Real.exp_pos _).le
            (le_trans hCg0 (le_max_left _ _))
          apply Real.exp_le_exp.mpr
          have h1 : B₀ * (W.ncard : ℝ) ≤ (a * (1 / 64) - (κV + 1) / 3) * n :=
            mul_le_mul hrate hWn (Nat.cast_nonneg _) (by linarith)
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

/-- **Lemma 13.14 in the form SV-18.5 uses, from the per-chain statement.** -/
theorem s18CappedSpanEnvelope_of_perChain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (AH : ℝ)
    (hval : ∀ᵐ ω ∂P, Continuous (A ω).val) (h : PerChainEnvelopeInput P A s AH) :
    S18CappedSpanEnvelopeInput P A s AH :=
  s18CappedSpanEnvelope_of_chainDensity P A s AH (chainSpanDensity_of_perChain P A s AH hval h)

/-- **Lemma 13.14 in SV-18.5's capped form for a canonical rule**, from XFER-1 (continuity of the
metric points, Prop. 12.7) and the per-chain statement. -/
theorem i11_cappedSpanEnvelope_of_perChain {p : Assembly.Parameters} (H : Interfaces.XferS11Inputs p)
    {D : Assembly.Rule p} (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    {c : ℝ → ℝ} {AH : ℝ}
    (h : PerChainEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
      (Interfaces.i11RawUnit p c) AH) :
    S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
      (Interfaces.i11RawUnit p c) AH :=
  s18CappedSpanEnvelope_of_perChain _ _ _ _
    ((Interfaces.i11_unitSpeedGeodesic_of_xfer H hD hDpre).mono fun _ hh => hh.1) h

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.ncard_scaleWin_le
#print axioms PositiveQMetric.S15.chainSpanDensity_of_perChain
#print axioms PositiveQMetric.S15.s18CappedSpanEnvelope_of_perChain
#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_of_perChain
