import PositiveQMetric.S15.BridgedCentreMoments

/-!
# PR-SV-15 round 4: every dimension, with the dense unit comparison as the only extra input

For `d = 3` the dense comparison of the chain centre's unit with the units at the points of the
site cell is proved (annular covers, Lemma 2.3). For `d ≥ 4` it is not annular, and the paper gives
no argument for it (report, "Flaws"). This file isolates it as one statement about the field:

* `AnnularDenseDataInput γ`: `AnnularCoverDataInput` with the dense count itself in place of the
  per-level annular covers (as in `AnnularChainDataInput`, cell `γ ρ_{k+1}/4`);
* **`perChainSpanG_of_denseData`**: per-chain spans from it (the proof of
  `perChainSpanG_of_coverData`, with the dense count taken as given);
* `CentreDenseFieldInput γ ξ0`: the dense unit comparison for the field: for some `Ku, Cu`, at every
  centre and 64-adic chain, more than `n/128` of the first `n` levels have a point `z` of the cell
  with `Ku e^{ξ h_{ρ_{k+1}/4}(z)} < e^{ξ h_{ρ_{k+1}}(x)}` with probability `≤ Cu e^{-(2d log 64 + 1)n}`;
* **`annularDenseData_of_centreUnit`**: `CentreUnitDataInput` and `CentreDenseFieldInput` give
  `AnnularDenseDataInput` (any `d ≥ 2`);
* **`i11_cappedSpanEnvelope_of_denseField`** (every `d`): the capped span envelope from XFER-1,
  S21's sublevel locality, the annulus-box core moments, (13.2) and `CentreDenseFieldInput`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

variable {d : ℕ}

open Classical in
/-- **SV-15.15's data with small site cells and the dense unit comparison** (cell
`γ ρ_{k+1}/4`): `AnnularCoverDataInput` with the dense count in place of the covers. -/
def AnnularDenseDataInput (γ : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → HigherDimLQGMetric.DistRd d) (A : Ω → ExtMetric (Space d))
    (s : ℝ → Space d → Ω → ℝ) {S : Type*} [MeasurableSpace S]
    (ev : S → Space d → Space d → ℝ≥0∞) : Prop :=
  ∃ Ku Cu : ℝ, 0 < Ku ∧ 0 ≤ Cu ∧
  ∀ ℓ : ℕ, 0 < ℓ → ∃ κV : ℝ, ∀ a : ℝ, 0 < a →
  ∃ ε : ℝ, 0 ≤ ε ∧ ε / (1 + ε) ≤ Real.exp (-a) ∧
  ∃ M₁ Mt : ℝ≥0∞, M₁ < ∞ ∧ Mt < ∞ ∧
  ∀ Lcap ρm : ℝ, 0 < ρm → ∃ Cinit : ℝ≥0∞, Cinit < ∞ ∧
  ∀ Rr : ℝ, 0 < Rr → ∀ (x : Space d) (ρ : ℕ → ℝ) (jtop : ℤ),
    (∀ k : ℕ, ρ k = 4 * (64 : ℝ) ^ (jtop - (k : ℤ))) →
    Real.sqrt d * ρ 0 + ρ 0 ≤ ρm * Rr / 2 → ρm * Rr / 128 < Real.sqrt d * ρ 0 + ρ 0 →
    (∀ y ∉ cappedConstraint (0 : Space d) Rr, ρm * Rr / 2 ≤ dist x y) →
    ∃ (ξ : ℝ) (avg : ℕ → Ω → ℝ) (c : ℕ → ℝ) (U W : ℕ → Set (Space d)) (F : ℕ → Ω → S)
      (Yret : ℕ → Ω → ℝ≥0∞) (R : ℕ → Ω → ℝ) (A₀ : Ω → ℝ) (v : ℕ → Ω → ℝ),
      -- buffers: the metric buffer inside the constraint (the centre has clearance, so every
      -- annulus of the chain lies in the constraint), the σ-field buffer annular
      (∀ k, U k ⊆ cappedConstraint (0 : Space d) Rr) ∧
      (∀ k, annulusBox x (ρ (k + 1)) (ρ k) ⊆ U k) ∧
      (∀ k, W k ⊆ HigherDimLQGMetric.ann x ((1 / 128 : ℝ) * ρ k)
        ((2 * (Real.sqrt d + 1)) * ρ k)) ∧
      -- §12: the local Borel rule
      (∀ k, Measurable[restrictionSigma h (W k)] (F k)) ∧
      (∀ k, ∀ᵐ ω ∂P, ∀ y ∈ annulusBox x (ρ (k + 1)) (ρ k),
        ∀ z ∈ annulusBox x (ρ (k + 1)) (ρ k),
          ev (F k ω) y z = ENNReal.ofReal (Real.exp (-ξ * avg k ω)) *
            localRho (A ω) (U k) y z) ∧
      -- §10 / (13.1): retained cores and their moments
      (∀ k, 0 < c k) ∧ (∀ k, AEMeasurable (Yret k) P) ∧
      (∀ k, ∀ᵐ ω ∂P, localCoreExcess (localRho (A ω) (U k))
        (annulusBox x (ρ (k + 1)) (ρ k))
        (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) (HigherDimLFPP.DGZ.obox x (ρ k)) ε
        (c k * Real.exp (ξ * avg k ω)) ≤ Yret k ω) ∧
      (∀ k, ∫⁻ ω, Yret k ω ^ (1 : ℝ) ∂P ≤ M₁) ∧
      (∀ k, ∫⁻ ω, Yret k ω ^ ((2 : ℝ) * (ℓ : ℝ) * 3 + 1) ∂P ≤ Mt) ∧
      -- §2: Gaussian ratios of the centre units, annular
      (∀ k, Measurable (R k)) ∧ (∀ k ω, 0 < R k ω) ∧
      (∀ k, Measurable[restrictionSigma h (W k)]
        (fun ω => Real.log (R (k + 1) ω) + Real.log 2)) ∧
      (∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp ((2 : ℝ) * (ℓ : ℝ) * 3 *
          max (Real.log (R (k + 1) ω) + Real.log 2) 0)) ∂P ≤
        ENNReal.ofReal (Real.exp ((2 : ℝ) * (ℓ : ℝ) * κV))) ∧
      -- the centre units and the initial envelope
      (∀ k ω, 0 ≤ v k ω) ∧ (∀ k ω, c k * Real.exp (ξ * avg k ω) ≤ v (k + 1) ω) ∧
      (∀ k ω, v k ω ≤ v (k + 1) ω * R (k + 1) ω) ∧
      Measurable A₀ ∧ (∀ ω, 0 ≤ A₀ ω) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (3 * Real.log (1 + A₀ ω))) ∂P ≤ Cinit) ∧
      (∀ ω, Lcap * s Rr 0 ω ≤ v 0 ω * A₀ ω) ∧
      -- §2 / Lemma 2.3: centre units below `Ku` site units (cell `γ ρ_{k+1}/4`), densely
      (∀ n : ℕ, P {ω | (1 / 128 : ℝ) * n < (((Finset.range n).filter (fun k => ¬ ∀ z : Space d,
          cubicalRadius (z - x) < γ * (ρ (k + 1) / 4) →
            v (k + 1) ω ≤ Ku * s (ρ (k + 1) / 4) z ω)).card : ℝ)} ≤
        ENNReal.ofReal (Cu * Real.exp (-(2 * d * Real.log 64 + 1) * n)))

open Classical in
/-- **Lemma 13.14 per 64-adic chain from the dense data** (the proof of
`perChainSpanG_of_coverData` with the dense count as given). -/
theorem perChainSpanG_of_denseData {γ : ℝ}
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hd : 1 ≤ d) (h : Ω → HigherDimLQGMetric.DistRd d)
    (hh : HigherDimLQGMetric.IsWholeSpaceLGF h P)
    (A : Ω → ExtMetric (Space d)) (hval : ∀ᵐ ω ∂P, Continuous (A ω).val)
    (s : ℝ → Space d → Ω → ℝ)
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space d → Space d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space d × Space d) => ev q.1 q.2.1 q.2.2))
    (hdata : AnnularDenseDataInput γ P h A s ev) :
    ∃ AH₀ : ℝ, 0 ≤ AH₀ ∧ ∀ AH : ℝ, AH₀ ≤ AH → PerChainSpanInputG γ P A s AH := by
  obtain ⟨Ku, Cu, hKu, hCu, hdata⟩ := hdata
  have hinner : (0 : ℝ) < 1 / 128 := by norm_num
  have hs0 : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have houter : (1 / 128 : ℝ) < 2 * (Real.sqrt d + 1) := by linarith
  obtain ⟨κc, hκc, Lb, hblk⟩ := annular_residue_block hd hinner houter
    (by norm_num : (1 : ℝ) < 2)
  set ℓ : ℕ := Lb + 1 with hℓdef
  have hℓ : 0 < ℓ := Nat.succ_pos _
  obtain ⟨κV, hdata⟩ := hdata ℓ hℓ
  set B₀ : ℝ := 2 * d * Real.log 64 + 1 with hB₀
  have hlog64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have hB₀pos : 0 < B₀ := by positivity
  set a : ℝ := max 1 (128 * (B₀ + (κV + 1) / 3)) with ha_def
  have ha : 0 < a := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hrate : B₀ ≤ a * (1 / 128) - (κV + 1) / 3 := by
    have := le_max_right 1 (128 * (B₀ + (κV + 1) / 3))
    rw [← ha_def] at this
    linarith
  obtain ⟨ε, hε, hqa, M₁, Mt, hM₁, hMt, hdata⟩ := hdata a ha
  obtain ⟨b₀, hb₀, hcap⟩ := exists_uniform_log_core_cap (t := 2 * (ℓ : ℝ) * 3)
    (K := 2 * (ℓ : ℝ)) (by positivity) (by positivity) hMt
  have hexp1 : 1 ≤ Real.exp (b₀ + a) := Real.one_le_exp (by linarith)
  refine ⟨Ku * (Real.exp (b₀ + a) - 1), mul_nonneg hKu.le (by linarith), fun AH hAH => ?_⟩
  have hAHKu : Real.exp (b₀ + a) - 1 ≤ AH / Ku := by
    rw [le_div_iff₀ hKu]; linarith [mul_comm Ku (Real.exp (b₀ + a) - 1)]
  have h1AH : 0 < 1 + AH / Ku := by linarith
  set b : ℝ := Real.log (1 + AH / Ku) - a with hb_def
  have hbb₀ : b₀ ≤ b := by
    have : b₀ + a ≤ Real.log (1 + AH / Ku) := by
      rw [Real.le_log_iff_exp_le h1AH]; linarith
    linarith
  have hb : 0 ≤ b := hb₀.trans hbb₀
  have hAHeq : AH = Ku * (Real.exp (b + a) - 1) := by
    rw [hb_def, sub_add_cancel, Real.exp_log h1AH]
    field_simp
    ring
  have hbcap : ∀ Z : Ω → ℝ, Measurable Z → (∀ ω, 0 ≤ Z ω) →
      ∫⁻ ω, (ENNReal.ofReal |Z ω|) ^ ((2 : ℝ) * (ℓ : ℝ) * 3 + 1) ∂P ≤ Mt →
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        ((2 : ℝ) * (ℓ : ℝ) * 3 * max (Real.log (2 * (1 + Z ω)) - b) 0)) ∂P ≤
          ENNReal.ofReal (Real.exp ((2 : ℝ) * (ℓ : ℝ))) := by
    intro Z hZ hZ0 hZM
    refine le_trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (by positivity))))
      (hcap P Z hZ hZ0 hZM)
  intro Lcap ρm hρm
  obtain ⟨Cinit, hCinit, hdata⟩ := hdata Lcap ρm hρm
  have hCfin : Cinit ^ ((1 : ℝ) / 3) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hCinit.ne).ne
  set Cg : ℝ := (Cinit ^ ((1 : ℝ) / 3)).toReal * Real.exp a with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  refine ⟨Cg + Cu, B₀, add_nonneg hCg0 hCu, le_rfl, fun Rr hRr x ρ jtop hρ hmarg hlow hcl n => ?_⟩
  obtain ⟨ξ, avg, c, U, W, F, Yret, R, A₀, v, hUK, hKU, hWann, hF, hloc, hc, hYretm, hdom,
    hret1, hretM, hR, hR0, hVlocal, hgauss, hv0, hvu, hvR, hA₀, hA₀0, hinit, htop, hdense⟩ :=
    hdata Rr hRr x ρ jtop hρ hmarg hlow hcl
  have hρpos : ∀ k, 0 < ρ k := fun k => by rw [hρ]; positivity
  have hunit := hdense
  -- with clearance, every annulus of the chain lies in the constraint
  have hKeq : ∀ k, annulusBox x (ρ (k + 1)) (ρ k) ∩ cappedConstraint (0 : Space d) Rr =
      annulusBox x (ρ (k + 1)) (ρ k) := by
    intro k
    refine inter_eq_left.mpr fun y hy => ?_
    by_contra hyK
    have h1 := hcl y hyK
    have h2 := dist_le_of_mem_cbox (hρpos k).le hy.1
    have h3 : ρ k ≤ ρ 0 := by
      rw [hρ k, hρ 0]
      exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega))
        (by norm_num)
    rw [dist_comm] at h2
    have hs := Real.sqrt_nonneg (d : ℝ)
    have h4 : Real.sqrt d * ρ k ≤ Real.sqrt d * ρ 0 := mul_le_mul_of_nonneg_left h3 hs
    have h5 := hρpos 0
    linarith
  have hKU' : ∀ k, annulusBox x (ρ (k + 1)) (ρ k) ∩ cappedConstraint (0 : Space d) Rr ⊆ U k :=
    fun k => inter_subset_left.trans (hKU k)
  have hρanti : ∀ k, ρ (k + 1) ≤ ρ k := fun k => by
    rw [hρ, hρ]
    gcongr
    · norm_num
    · linarith
  -- Lemma 2.3 on the annular σ-field buffers, colours `k mod ℓ`
  let color : ℕ → Fin ℓ := fun i => ⟨i % ℓ, Nat.mod_lt _ hℓ⟩
  have hblock : ∀ (I : Finset ℕ) (c : Fin ℓ) (G : ℕ → Ω → ℝ≥0∞),
      (∀ i ∈ I.filter (fun i => color i = c), Measurable[restrictionSigma h (W i)] (G i)) →
      (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = c), G i ω ∂P) ≤
        ∏ i ∈ I.filter (fun i => color i = c),
          (∫⁻ ω, (G i ω) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := by
    intro I c G hG
    have hfeq : I.filter (fun i => color i = c) = I.filter (fun i => i % ℓ = (c : ℕ)) :=
      Finset.filter_congr (fun i _ => by simp [color, Fin.ext_iff])
    rw [hfeq] at hG ⊢
    exact hblk P h hh x (fun _ => x) ρ hρpos ℓ hℓ
      (fun c i => chain64_sep hρ (Nat.le_succ Lb) c i)
      (fun i => by rw [sub_self, norm_zero]; exact mul_nonneg hκc.le (hρpos i).le) W hWann I c G hG
  have hchain := constrained_lemma_13_14_chain_of_cap (p := 2) (a := a) (δ := 1 / 128)
    (κV := κV) (Mt := Mt) (b := b) (Cinit := Cinit) (fun k => restrictionSigma h (W k))
    (fun k => restrictionSigma_le_ambient hh.measurable (W k)) hℓ color (by norm_num) ha hblock
    ev hev A hval ξ ε hε hqa avg c hc x ρ hρanti (cappedConstraint (0 : Space d) Rr)
    (isCompact_cappedConstraint Rr).isClosed U hUK hKU' F hF (fun k => by rw [hKeq k]; exact hloc k)
    Yret hYretm (fun k => by rw [hKeq k]; exact hdom k)
    ⟨M₁, hM₁, hret1⟩ hretM hb hbcap R hR hR0 hVlocal hgauss A₀ hA₀ hA₀0 hinit v hv0 hvu hvR n
  -- the failure counts add
  set S1 : Set Ω := {ω | (1 / 128 : ℝ) * n < (((Finset.range n).filter
      (fun k => ¬ ∀ (Q : ℝ → Space d) (L : ℝ),
        ChainAdmissible (A ω) (cappedConstraint (0 : Space d) Rr) x ρ (v 0 ω * A₀ ω) Q L →
        visitSpan Q L (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) ≤
          v (k + 1) ω * (Real.exp (b + a) - 1))).card : ℝ)} with hS1
  set S2 : Set Ω := {ω | (1 / 128 : ℝ) * n < (((Finset.range n).filter (fun k => ¬ ∀ z : Space d,
      cubicalRadius (z - x) < γ * (ρ (k + 1) / 4) →
        v (k + 1) ω ≤ Ku * s (ρ (k + 1) / 4) z ω)).card : ℝ)} with hS2
  have he : 0 ≤ Real.exp (b + a) - 1 := by
    have := Real.add_one_le_exp (b + a); linarith
  refine le_trans (measure_mono (t := S1 ∪ S2) ?_) ?_
  · intro ω hω
    simp only [mem_ofPred_eq] at hω
    have hcard : (((Finset.range n).filter (fun k => ¬ ∀ (Q : ℝ → Space d) (L : ℝ),
            ChainAdmissible (A ω) (cappedConstraint (0 : Space d) Rr) x ρ (Lcap * s Rr 0 ω) Q L →
            ∀ z : Space d, cubicalRadius (z - x) < γ * (ρ (k + 1) / 4) →
              visitSpan Q L (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) ≤
                AH * s (ρ (k + 1) / 4) z ω)).card : ℝ) ≤
        (((Finset.range n).filter (fun k => ¬ ∀ (Q : ℝ → Space d) (L : ℝ),
          ChainAdmissible (A ω) (cappedConstraint (0 : Space d) Rr) x ρ (v 0 ω * A₀ ω) Q L →
          visitSpan Q L (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) ≤
            v (k + 1) ω * (Real.exp (b + a) - 1))).card : ℝ) +
        (((Finset.range n).filter (fun k => ¬ ∀ z : Space d,
          cubicalRadius (z - x) < γ * (ρ (k + 1) / 4) →
            v (k + 1) ω ≤ Ku * s (ρ (k + 1) / 4) z ω)).card : ℝ) := by
      rw [← Nat.cast_add]
      refine Nat.cast_le.mpr ((Finset.card_le_card ?_).trans (Finset.card_union_le _ _))
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_union] at hk ⊢
      obtain ⟨hkn, hk⟩ := hk
      by_cases hcg : ∀ (Q : ℝ → Space d) (L : ℝ),
          ChainAdmissible (A ω) (cappedConstraint (0 : Space d) Rr) x ρ (v 0 ω * A₀ ω) Q L →
          visitSpan Q L (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) ≤
            v (k + 1) ω * (Real.exp (b + a) - 1)
      · by_cases hug : ∀ z : Space d, cubicalRadius (z - x) < γ * (ρ (k + 1) / 4) →
            v (k + 1) ω ≤ Ku * s (ρ (k + 1) / 4) z ω
        · exfalso
          apply hk
          intro Q L hadm z hz
          have h1 := hcg Q L (hadm.mono_top (htop ω))
          have h2 := hug z hz
          rw [hAHeq]
          calc _ ≤ v (k + 1) ω * (Real.exp (b + a) - 1) := h1
            _ ≤ Ku * s (ρ (k + 1) / 4) z ω * (Real.exp (b + a) - 1) :=
                mul_le_mul_of_nonneg_right h2 he
            _ = _ := by ring
        · exact Or.inr ⟨hkn, hug⟩
      · exact Or.inl ⟨hkn, hcg⟩
    rcases lt_or_ge ((1 / 128 : ℝ) * n) (((Finset.range n).filter
        (fun k => ¬ ∀ (Q : ℝ → Space d) (L : ℝ),
          ChainAdmissible (A ω) (cappedConstraint (0 : Space d) Rr) x ρ (v 0 ω * A₀ ω) Q L →
          visitSpan Q L (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) ≤
            v (k + 1) ω * (Real.exp (b + a) - 1))).card : ℝ) with h1 | h1
    · exact Or.inl h1
    rcases lt_or_ge ((1 / 128 : ℝ) * n) (((Finset.range n).filter (fun k => ¬ ∀ z : Space d,
        cubicalRadius (z - x) < γ * (ρ (k + 1) / 4) →
          v (k + 1) ω ≤ Ku * s (ρ (k + 1) / 4) z ω)).card : ℝ) with h2 | h2
    · exact Or.inr h2
    exfalso
    linarith
  · calc P (S1 ∪ S2) ≤ P S1 + P S2 := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Cg * Real.exp (-B₀ * n)) +
          ENNReal.ofReal (Cu * Real.exp (-B₀ * n)) := by
          refine add_le_add (hchain.trans ?_) (hunit n)
          rw [hCg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hCfin]
          have hle : -(a * (1 / 128) - (κV + 1) / 3) * (n : ℝ) ≤ -B₀ * n := by
            have := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
            linarith
          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle))
            bot_le
      _ = ENNReal.ofReal ((Cg + Cu) * Real.exp (-B₀ * n)) := by
          rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hCu (Real.exp_pos _).le), add_mul]

open Classical in
/-- **The dense unit comparison for the field** (cell `γ ρ_{k+1}/4`): for some `Ku, Cu`, at every
centre `x` and 64-adic chain, the probability that more than `n/128` of the first `n` levels have a
point `z` of the cell with `Ku e^{ξ h_{ρ_{k+1}/4}(z)} < e^{ξ h_{ρ_{k+1}}(x)}` is at most
`Cu e^{-(2d log 64 + 1) n}`. Proved for `d = 3` along the way (annular covers); for `d ≥ 4` not
annular, and not in the paper. -/
def CentreDenseFieldInput (γ ξ0 : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → HigherDimLQGMetric.DistRd d) : Prop :=
  ∃ Ku Cu : ℝ, 0 < Ku ∧ 0 ≤ Cu ∧ ∀ (x : Space d) (ρ : ℕ → ℝ) (jtop : ℤ),
    (∀ k : ℕ, ρ k = 4 * (64 : ℝ) ^ (jtop - (k : ℤ))) → ∀ n : ℕ,
    P {ω | (1 / 128 : ℝ) * n < (((Finset.range n).filter (fun k => ∃ z : Space d,
        cubicalRadius (z - x) < γ * (ρ (k + 1) / 4) ∧
        Ku * Real.exp (ξ0 * HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1) / 4) z) <
          Real.exp (ξ0 * HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1)) x))).card : ℝ)} ≤
      ENNReal.ofReal (Cu * Real.exp (-(2 * d * Real.log 64 + 1) * n))

open Classical in
/-- **The dense data from the centre units and the field's dense comparison** (any `d`). -/
theorem annularDenseData_of_centreUnit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → HigherDimLQGMetric.DistRd d) (A : Ω → ExtMetric (Space d))
    {S : Type*} [MeasurableSpace S] (ev : S → Space d → Space d → ℝ≥0∞) {γ ξ0 : ℝ}
    {cp : ℝ → ℝ} (hcp : ∀ r, 0 < r → 0 ≤ cp r)
    (hdense : CentreDenseFieldInput γ ξ0 P h)
    (hdata : CentreUnitDataInput ξ0 cp P h A
      (fun r z ω => cp r * Real.exp (ξ0 * HigherDimLQGMetric.sphereAvg (h ω) r z)) ev) :
    AnnularDenseDataInput γ P h A
      (fun r z ω => cp r * Real.exp (ξ0 * HigherDimLQGMetric.sphereAvg (h ω) r z)) ev := by
  obtain ⟨Ku, Cu, hKu, hCu, hdense⟩ := hdense
  obtain ⟨Kc, Kv, hKc, hKv, hdata⟩ := hdata
  refine ⟨Kv * Kc * Ku, Cu, by positivity, hCu, fun ℓ hℓ => ?_⟩
  obtain ⟨κV, hdata⟩ := hdata ℓ hℓ
  refine ⟨κV, fun a ha => ?_⟩
  obtain ⟨ε, hε, hqa, M₁, Mt, hM₁, hMt, hdata⟩ := hdata a ha
  refine ⟨ε, hε, hqa, M₁, Mt, hM₁, hMt, fun Lcap ρm hρm => ?_⟩
  obtain ⟨Cinit, hCinit, hdata⟩ := hdata Lcap ρm hρm
  refine ⟨Cinit, hCinit, fun Rr hRr x ρ jtop hρ hmarg hlow hcl => ?_⟩
  obtain ⟨ξ, avg, c, U, W, F, Yret, R, A₀, v, hUK, hKU, hWann, hF, hloc, hc, hYretm, hdom,
    hret1, hretM, hR, hR0, hVlocal, hgauss, hv0, hvu, hvR, hA₀, hA₀0, hinit, htop,
    hξ, hcK, havg, hvK⟩ := hdata Rr hRr x ρ jtop hρ hmarg hlow hcl
  refine ⟨ξ, avg, c, U, W, F, Yret, R, A₀, v, hUK, hKU, hWann, hF, hloc, hc, hYretm, hdom,
    hret1, hretM, hR, hR0, hVlocal, hgauss, hv0, hvu, hvR, hA₀, hA₀0, hinit, htop, fun n => ?_⟩
  have hρpos : ∀ k, 0 < ρ k := fun k => by rw [hρ]; positivity
  have hall : ∀ᵐ ω ∂P, ∀ k, avg k ω = HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1)) x :=
    ae_all_iff.mpr havg
  refine le_trans (measure_mono_ae ?_) (hdense x ρ jtop hρ n)
  filter_upwards [hall] with ω hω
  intro hbad
  change (1 / 128 : ℝ) * n < _ at hbad
  change (1 / 128 : ℝ) * n < _
  refine lt_of_lt_of_le hbad (Nat.cast_le.mpr (Finset.card_le_card
    (Finset.monotone_filter_right _ ?_)))
  intro k _ hk
  by_contra hno
  apply hk
  intro z hz
  have hle : Real.exp (ξ0 * HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1)) x) ≤
      Ku * Real.exp (ξ0 * HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1) / 4) z) :=
    not_lt.mp fun hlt => hno ⟨z, hz, hlt⟩
  have hv := hvK k ω
  rw [hξ, hω k] at hv
  have hcp4 := hcp _ (by have := hρpos (k + 1); positivity : (0 : ℝ) < ρ (k + 1) / 4)
  have hE := Real.exp_pos (ξ0 * HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1)) x)
  show v (k + 1) ω ≤ Kv * Kc * Ku * (cp (ρ (k + 1) / 4) *
    Real.exp (ξ0 * HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1) / 4) z))
  calc v (k + 1) ω
      ≤ Kv * (c k * Real.exp (ξ0 * HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1)) x)) := hv
    _ ≤ Kv * (Kc * cp (ρ (k + 1) / 4) *
          Real.exp (ξ0 * HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1)) x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcK k) hE.le) hKv.le
    _ ≤ Kv * (Kc * cp (ρ (k + 1) / 4) *
          (Ku * Real.exp (ξ0 * HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1) / 4) z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (mul_nonneg hKc.le hcp4))
          hKv.le
    _ = Kv * Kc * Ku * (cp (ρ (k + 1) / 4) *
          Real.exp (ξ0 * HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1) / 4) z)) := by ring

/-- **Lemma 13.14 in SV-18.5's capped form for a canonical rule, in every dimension**, from
XFER-1, S21's sublevel locality (PR-SV-21), the annulus-box core moments ((13.1), §10/SV-13.2),
(13.2), and the field's dense unit comparison `CentreDenseFieldInput` (site cell `γ ρ_{k+1}/4`,
`1/2 < γ ≤ 1`). For `d = 3` use `i11_cappedSpanEnvelope_of_annulusMoments`, where the last input is
proved. -/
theorem i11_cappedSpanEnvelope_of_denseField {p : Assembly.Parameters} {γ : ℝ}
    (hγ1 : 1 / 2 < γ) (hγ2 : γ ≤ 1) (H : Interfaces.XferS11Inputs p)
    {D : Assembly.Rule p} (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    {cp : ℝ → ℝ} (hc0 : ∀ r, 0 < r → 0 ≤ cp r) {ξ Q : ℝ} (hraw : RawProfileRatioInput cp ξ Q)
    (hsub : S21LocalSublevelInput p D) {κ : ℝ} (hκ : 0 < κ)
    (hm : AnnulusCoreMomentsInput p.ξ.1 cp κ (Interfaces.i11Law p) id
      (Interfaces.i11Metric D))
    (hdense : CentreDenseFieldInput γ p.ξ.1 (Interfaces.i11Law p) id) :
    ∃ AH₀ : ℝ, ∀ AH : ℝ, AH₀ ≤ AH →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
        (Interfaces.i11RawUnit p cp) AH := by
  have h2 : 2 ≤ p.d := by have := p.dimension; omega
  have hh : HigherDimLQGMetric.IsWholeSpaceLGF (id : HigherDimLQGMetric.DistRd p.d → _)
      (Interfaces.i11Law p) := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d h2).2.1.1
  have hval : ∀ᵐ ω ∂(Interfaces.i11Law p), Continuous (Interfaces.i11Metric D ω).val :=
    (Interfaces.i11_unitSpeedGeodesic_of_xfer H hD hDpre).mono fun _ hh => hh.1
  have hcore := coreInputs_of_annulusMoments hκ hm
  have hunit := centreUnitData_of_centreCore (Interfaces.i11Law p) h2 id hh _ _ _ p.ξ.1 cp
    (centreCoreData_of_centreField (Interfaces.i11Law p) h2 id hh _ _ p.ξ.1 cp hc0
      (centreFieldData_of_centreProfile (Interfaces.i11Law p) id (Interfaces.i11Metric D) _
        p.ξ.1 cp hraw hc0
        (centreProfileData_of_localRule (Interfaces.i11Law p) id (Interfaces.i11Metric D) _
          p.ξ.1 cp _ hcore.1 (centreLocalRule_of_sublevel hsub hcore.2))))
  obtain ⟨AH₀, hAH₀0, hAH₀⟩ := perChainSpanG_of_denseData (Interfaces.i11Law p) (by omega) id hh
    (Interfaces.i11Metric D) hval (Interfaces.i11RawUnit p cp)
    (fun s x y => s21LscEval s (x, y)) (s21_lscCode_ev_lsc p.d)
    (annularDenseData_of_centreUnit (Interfaces.i11Law p) id (Interfaces.i11Metric D) _ hc0
      hdense hunit)
  exact ⟨AH₀, fun AH hAH => s18CappedSpanEnvelope_of_perChainSpanG hγ1 hγ2
    _ _ _ _ hval
    (hAH₀0.trans hAH) (fun r hr _ _ => mul_nonneg (hc0 r hr) (Real.exp_pos _).le) (hAH₀ AH hAH)⟩

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.perChainSpanG_of_denseData
#print axioms PositiveQMetric.S15.annularDenseData_of_centreUnit
#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_of_denseField
