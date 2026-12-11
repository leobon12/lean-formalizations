import PositiveQMetric.S10.StoppedGeometry
import PositiveQMetric.S10.StoppedPaths
import LQGMetric.Papers.DDDF.FieldOscExp

/-!
# SV-10.2: stop, localize, and add the coarse field (convolution model)

Paper, proof of Lemma 10.1, text lines 1974–1988 (PDF pp. 36–37); blueprint step
SV-10.2. For every `0 < δ ≤ 1` and every shell radius `R ≥ ℓ = 2^{k₀}` there are
`L'_δ > 0`, `a'_δ > 0` with, for every `n ≥ k₀`,
`P[D_n(B_{δ/8}(0), B_{δ/8}(e₁); B₂) < L'_δ c_{n-k₀}] ≥ a'_δ`.

Proof (all steps checked):
* the lower-quantile event `{cross_{n-k₀} ≤ c_{n-k₀}}` has probability `≥ p₀`;
* on it, `s10_shell_cover` (stopping at the first Euclidean displacement `ℓ`,
  finitely many start/direction patches, similarity transport) puts the
  pulled-back field `X_{n-k₀}(a + ℓ O_v⁻¹ ·)` in one of the patch events;
* `s10_pigeonhole_cover`: one patch pair carries probability `≥ p₀/N`;
* law: `X_{n-k₀}(a + ℓ O_v⁻¹ ·)` has the law of `X_{n-k₀}(ℓ ·)` by Euclidean
  invariance (`ConvolutionSymmetryInput`), which has the law of the fine part
  `F_{k₀,n}` by (2.10) (`ConvolutionDecompositionInput`, `r = 2^{-k₀} = ℓ^{-1}`);
  the cube-to-cube set distance is a Borel functional of the continuous field
  (`measurable_lfppSetDist_continuousMap`);
* coarse addition: `X_n = G + F_{k₀,n}` a.s., `|G| ≤ 3 sup_{cbox(0,2+R_ρ)} |H_{k₀}|`
  on `B₂` (positive unit-mass mollifier of compact support), and the supremum of
  the fixed-depth field `H_{k₀}` exceeds its `1 - p₀/(2N)` quantile with
  probability `≤ p₀/(2N)`, uniformly in `n`; then
  `D_n ≤ e^{3ξM} D^{fine}` (`lfppDistOn_le_exp_mul`).
No independence of the selected path from its field, no conditional Markov step
and no supremum at a fine cutoff are used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

open S07

variable {d : ℕ}

/-- A pointwise distance comparison passes to set distances. -/
theorem s10_lfppSetDist_le_mul {ξ : ℝ} {φ ψ : Rd d → ℝ} {V A B : Set (Rd d)} {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ x y, lfppDistOn ξ φ V x y ≤ K * lfppDistOn ξ ψ V x y)
    (hne : (A ×ˢ B).Nonempty) :
    lfppSetDist ξ φ V A B ≤ K * lfppSetDist ξ ψ V A B := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hne' : ((fun p : Rd d × Rd d => lfppDistOn ξ ψ V p.1 p.2) '' (A ×ˢ B)).Nonempty :=
    hne.image _
  have hs : lfppSetDist ξ ψ V A B =
      sInf ((fun p : Rd d × Rd d => lfppDistOn ξ ψ V p.1 p.2) '' (A ×ˢ B)) := rfl
  have hε' : 0 < ε / (K + 1) := by positivity
  obtain ⟨_, ⟨p, hp, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne'
    (show sInf ((fun p : Rd d × Rd d => lfppDistOn ξ ψ V p.1 p.2) '' (A ×ˢ B)) <
      lfppSetDist ξ ψ V A B + ε / (K + 1) by rw [← hs]; linarith)
  have hKε : K * (ε / (K + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  calc lfppSetDist ξ φ V A B ≤ lfppDistOn ξ φ V p.1 p.2 :=
        csInf_le (bddBelow_lfppSetDist _ _ _ _ _) ⟨p, hp, rfl⟩
    _ ≤ K * lfppDistOn ξ ψ V p.1 p.2 := h _ _
    _ ≤ K * (lfppSetDist ξ ψ V A B + ε / (K + 1)) := mul_le_mul_of_nonneg_left hlt.le hK
    _ < K * lfppSetDist ξ ψ V A B + ε := by rw [mul_add]; linarith

/-- **SV-10.2** (convolution model). -/
theorem s10_stop_localize {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 0 < d) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F) (hsym : ConvolutionSymmetryInput P X)
    {Rρ : ℝ} (hRρ : 0 < Rρ) (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (hHm : ∀ n : ℕ, ∀ x, Measurable (fun ω => H n ω x))
    {ξ : ℝ} (hξ : 0 < ξ) {p₀ : ℝ≥0∞} (hp0 : 0 < p₀) (hp1 : p₀ < 1)
    (k₀ : ℕ) {R : ℝ} (hR : (2 : ℝ) ^ k₀ ≤ R) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℝ, 0 < L ∧ ∃ a : ℝ≥0∞, 0 < a ∧ ∀ n : ℕ, k₀ ≤ n →
      a ≤ P {ω | lfppSetDist ξ (X n ω) (obox 0 2) (obox 0 (δ / 8)) (obox (e₁ d) (δ / 8)) <
        L * LQGMetric.lowerQuantile
          (P.map (fun ω => shellCrossing ξ R (X ((n - k₀ : ℕ) : ℝ≥0) ω))) p₀} := by
  classical
  set ℓ : ℝ := (2 : ℝ) ^ k₀ with hℓdef
  have hℓ : 0 < ℓ := by positivity
  have hRpos : 0 < R := hℓ.trans_le hR
  -- the finite patch covers
  have hlsphc : IsCompact (lsph (0 : Rd d) R) :=
    (isCompact_cbox 0 R).of_isClosed_subset (isClosed_lsph 0 R) (lsph_subset_cbox 0 R)
  obtain ⟨tA, -, htAf, htA⟩ := hlsphc.finite_cover_balls (show 0 < ℓ * δ / 16 by positivity)
  obtain ⟨tV, htVs, htVf, htV⟩ :=
    (isCompact_sphere (0 : Rd d) 1).finite_cover_balls (show 0 < δ / 16 by positivity)
  set A := htAf.toFinset with hAdef
  set Vs := htVf.toFinset with hVsdef
  have hA : lsph (0 : Rd d) R ⊆ ⋃ a ∈ A, ball a (ℓ * δ / 16) := by
    simpa only [hAdef, Set.Finite.mem_toFinset] using htA
  have hV : sphere (0 : Rd d) 1 ⊆ ⋃ v ∈ Vs, ball v (δ / 16) := by
    simpa only [hVsdef, Set.Finite.mem_toFinset] using htV
  have hrot : ∀ v : Rd d, ∃ O : Rd d ≃ₗᵢ[ℝ] Rd d, ‖v‖ = 1 → O v = e₁ d := fun v => by
    by_cases hv : ‖v‖ = 1
    · obtain ⟨O, hO⟩ := s10_exists_rotation hd v hv
      exact ⟨O, fun _ => hO⟩
    · exact ⟨LinearIsometryEquiv.refl ℝ _, fun h => absurd h hv⟩
  choose O hO using hrot
  have hOV : ∀ v ∈ Vs, O v v = e₁ d := fun v hv => hO v (by
    have := htVs (by simpa only [hVsdef, Set.Finite.mem_toFinset] using hv)
    simpa only [mem_sphere_zero_iff_norm] using this)
  have hAne : A.Nonempty := by
    obtain ⟨y, hy⟩ := lsph_nonempty hd (0 : Rd d) hRpos.le
    obtain ⟨a, ha, -⟩ : ∃ a ∈ A, y ∈ ball a (ℓ * δ / 16) := by
      simpa only [mem_iUnion, exists_prop] using hA hy
    exact ⟨a, ha⟩
  have hVne : Vs.Nonempty := by
    have he : e₁ d ∈ sphere (0 : Rd d) 1 := by
      rw [mem_sphere_zero_iff_norm]; exact HigherDimLFPP.Lower.norm_e₁ hd
    obtain ⟨v, hv, -⟩ : ∃ v ∈ Vs, e₁ d ∈ ball v (δ / 16) := by
      simpa only [mem_iUnion, exists_prop] using hV he
    exact ⟨v, hv⟩
  set patches := A ×ˢ Vs with hpatches
  have hpne : patches.Nonempty := hAne.product hVne
  set N : ℕ := patches.card with hN
  have hNpos : 0 < N := hpne.card_pos
  have hNne : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hNpos.ne'
  -- the coarse supremum at the fixed depth `k₀`, and its quantile
  set T : Set (Space d) := cbox (0 : Space d) (2 + Rρ) with hT
  have hTc : IsCompact T := isCompact_cbox _ _
  have hTne : T.Nonempty := ⟨0, fun i => by simp only [PiLp.zero_apply, sub_zero, abs_zero]; positivity⟩
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  have : Nonempty T := hTne.to_subtype
  set Sup : Ω → ℝ := fun ω => ⨆ x : T, |H k₀ ω x| with hSup
  have hSupm : Measurable Sup := LQGMetric.DDDF.measurable_iSup_of_continuous
    (X := fun (x : T) ω => |H k₀ ω x|)
    (fun ω => ((H k₀ ω).continuous.comp continuous_subtype_val).abs) (fun x => (hHm k₀ x).abs)
  have hSupbd : ∀ ω, ∀ x ∈ T, |H k₀ ω x| ≤ Sup ω := by
    intro ω x hx
    have hbdd : BddAbove (Set.range fun y : T => |H k₀ ω y|) :=
      (isCompact_range ((H k₀ ω).continuous.comp continuous_subtype_val).abs).bddAbove
    exact le_ciSup hbdd ⟨x, hx⟩
  set β : ℝ≥0∞ := p₀ / N / 2 with hβ
  have hβpos : 0 < β := by
    rw [hβ]
    exact ENNReal.div_pos (ENNReal.div_pos hp0.ne' (ENNReal.natCast_ne_top N)).ne' (by norm_num)
  have hβlt : β < 1 := by
    have h1 : p₀ / N ≤ p₀ := ENNReal.div_le_of_le_mul (by
      calc p₀ = p₀ * 1 := (mul_one _).symm
        _ ≤ p₀ * N := by gcongr; exact_mod_cast hNpos)
    calc β ≤ p₀ / N := ENNReal.half_le_self
      _ ≤ p₀ := h1
      _ < 1 := hp1
  have hq0 : 0 < 1 - β := tsub_pos_of_lt hβlt
  have hq1 : 1 - β < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hβpos.ne'
  set M := LQGMetric.lowerQuantile (P.map Sup) (1 - β) with hM
  have hSupT : P {ω | M < Sup ω} ≤ β := by
    have h := (LQGMetric.le_measure_Iic_iff_lowerQuantile_le (μ := P.map Sup) hq0 hq1).2 le_rfl
    rw [Measure.map_apply hSupm measurableSet_Iic] at h
    have hcompl : {ω | M < Sup ω} = (Sup ⁻¹' Iic M)ᶜ := by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, mem_Iic, not_le]
    rw [hcompl, prob_compl_eq_one_sub (hSupm measurableSet_Iic)]
    calc 1 - P (Sup ⁻¹' Iic M) ≤ 1 - (1 - β) := tsub_le_tsub_left h 1
      _ = β := ENNReal.sub_sub_cancel ENNReal.one_ne_top hβlt.le
  set M' := max M 0 with hM'
  set L := Real.exp (ξ * (3 * M')) * 2 / ℓ with hL
  refine ⟨L, by positivity, β, hβpos, ?_⟩
  -- notation for the residual cutoff and its quantile
  set tN : ℕ → ℝ≥0 := fun n => ((n - k₀ : ℕ) : ℝ≥0) with htN
  set c : ℕ → ℝ := fun n => LQGMetric.lowerQuantile
    (P.map (fun ω => shellCrossing ξ R (X (tN n) ω))) p₀ with hcdef
  have hcm : ∀ n, Measurable (fun ω => shellCrossing ξ R (X (tN n) ω)) := fun n =>
    measurable_acrossDist (fun ω => (X (tN n) ω).continuous) (hXm (n - k₀)) ξ 0 (2*R) R
  have hcpos : ∀ n, 0 < c n := fun n => HigherDimLFPP.Conc.lowerQuantile_map_pos
    (hcm n).aemeasurable
    (ae_of_all _ fun ω => acrossDist_pos hd (X (tN n) ω).continuous hRpos.le (by linarith))
    hp0 hp1
  -- the cube-to-cube functional and its measurability
  set Φ : C(Space d, ℝ) → ℝ := fun g =>
    lfppSetDist ξ (⇑g) (obox 0 2) (obox 0 (δ / 8)) (obox (e₁ d) (δ / 8)) with hΦ
  have he₁ : ∀ i, |e₁ d i| ≤ 1 := fun i => by
    have := HigherDimLFPP.DGZ.abs_apply_le_norm (e₁ d) i
    rwa [HigherDimLFPP.Lower.norm_e₁ hd] at this
  have hsub0 : obox (0 : Rd d) (δ / 8) ⊆ obox 0 2 := fun z hz i => by
    have := hz i; linarith
  have hsub1 : obox (e₁ d) (δ / 8) ⊆ obox 0 2 := fun z hz i => by
    have h1 := hz i
    have h2 := he₁ i
    simp only [PiLp.zero_apply, sub_zero]
    have h3 : |z i| ≤ |z i - e₁ d i| + |e₁ d i| := by
      have := abs_add_le (z i - e₁ d i) (e₁ d i); simpa using this
    linarith
  have hΦm : Measurable Φ :=
    measurable_lfppSetDist_continuousMap (HigherDimLFPP.DGZ.isOpen_obox 0 2)
      (HigherDimLFPP.DGZ.convex_obox 0 2).isPreconnected hsub0 hsub1 ξ
  have hpair : (obox (0 : Rd d) (δ / 8) ×ˢ obox (e₁ d) (δ / 8)).Nonempty :=
    ⟨(0, e₁ d), fun i => by simp only [sub_self, abs_zero]; positivity,
      fun i => by simp only [sub_self, abs_zero]; positivity⟩
  -- the split null sets
  set Null : ℕ → Set Ω := fun n => if h : k₀ ≤ n then
    {ω | ¬ (X (natCutoffs k₀ n h).1.2 ω = coarseConvolution ρ (fun t => H t ω)
      (natCutoffs k₀ n h).1.1 (natCutoffs k₀ n h).1.2 + F (natCutoffs k₀ n h) ω)} else ∅
    with hNull
  have hNull0 : ∀ n, k₀ ≤ n → P (Null n) = 0 := by
    intro n hn
    simp only [hNull, dif_pos hn]
    exact ae_iff.mp (h210 (natCutoffs k₀ n hn)).1
  set Fine : ℕ → Set Ω := fun n => if h : k₀ ≤ n then
    {ω | Φ (F (natCutoffs k₀ n h) ω) < 2 * c n / ℓ} else univ with hFine
  have key := s10_stopped_patch_event (μ := P) k₀ hp0
    (fun n => {ω | shellCrossing ξ R (X (tN n) ω) ≤ c n})
    (fun n _ => by
      have h := (LQGMetric.le_measure_Iic_iff_lowerQuantile_le
        (μ := P.map fun ω => shellCrossing ξ R (X (tN n) ω)) hp0 hp1).2 le_rfl
      rwa [Measure.map_apply (hcm n) measurableSet_Iic] at h)
    patches hpne
    (fun n i => {ω | Φ ((X (tN n) ω).comp
      ⟨fun w => i.1 + ℓ • (O i.2).symm w, by fun_prop⟩) < 2 * c n / ℓ})
    (fun n _ ω hω => by
      obtain ⟨a, ha, v, hv, hlt⟩ := s10_shell_cover hd (X (tN n) ω).continuous hℓ hR hδ hδ1
        (hcpos n) A hA Vs hV O hOV hω
      exact mem_iUnion₂.mpr ⟨(a, v), Finset.mem_product.mpr ⟨ha, hv⟩, hlt⟩)
    Fine
    (fun n i hn _ => by
      obtain ⟨a, v⟩ := i
      set p := natCutoffs k₀ n hn with hp
      set Sc : C(Space d, Space d) := ⟨fun w => ℓ • w, by fun_prop⟩
        with hSc
      set Sa : C(Space d, Space d) := ⟨fun w => a + ℓ • (O v).symm w, by fun_prop⟩ with hSa
      have hprec : Measurable fun g : C(Space d, ℝ) => g.comp Sc :=
        (ContinuousMap.continuous_precomp Sc).measurable
      have hid1 := (hsym (tN n) a (O v).symm).comp hprec
      have hid2 := ((h210 p).2.2 0).comp hprec
      have e1 : ((fun g : C(Space d, ℝ) => g.comp Sc) ∘ fun ω => (X (tN n) ω).comp
          ⟨fun x => a + (O v).symm x, continuous_const.add (O v).symm.continuous⟩) =
          fun ω => (X (tN n) ω).comp Sa := by
        funext ω; ext w
        simp only [Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hSc, hSa,
          LinearIsometryEquiv.map_smul]
      have hr : (dyadicScale (k₀ : ℝ≥0)).1 * ℓ = 1 := by
        rw [dyadicScale_nat, rscale, hℓdef, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
      have e2 : ((fun g : C(Space d, ℝ) => g.comp Sc) ∘
          fun ω => fieldPullback (dyadicScale p.1.1).1 0 (F p ω)) = F p := by
        funext ω; ext w
        simp only [Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hSc,
          fieldPullback, zero_add, smul_smul, hp, natCutoffs]
        rw [hr, one_smul]
      have e3 : p.1.2 - p.1.1 = tN n := by
        simp only [hp, natCutoffs, htN]
        rw [Nat.cast_tsub]
      rw [e1] at hid1
      rw [e2, e3] at hid2
      have hid := hid1.trans hid2.symm
      have hset : MeasurableSet {g : C(Space d, ℝ) | Φ g < 2 * c n / ℓ} :=
        measurableSet_lt hΦm measurable_const
      have heq := hid.measure_mem_eq hset
      simp only [hFine, dif_pos hn]
      exact le_of_eq heq)
    (fun n => {ω | M < Sup ω} ∪ Null n)
    (fun n hn => by
      calc P ({ω | M < Sup ω} ∪ Null n) ≤ P {ω | M < Sup ω} + P (Null n) := measure_union_le _ _
        _ ≤ β + 0 := add_le_add hSupT (hNull0 n hn).le
        _ = p₀ / patches.card / 2 := by rw [add_zero])
    (fun n => {ω | Φ (X n ω) < L * c n})
    (fun n hn ω hω => by
      obtain ⟨hF, hB⟩ := hω
      simp only [hFine, dif_pos hn, mem_ofPred_eq] at hF
      have hSω : Sup ω ≤ M := le_of_not_gt (fun h => hB (Or.inl h))
      set p := natCutoffs k₀ n hn
      have hsplit : X p.1.2 ω = coarseConvolution ρ (fun t => H t ω) p.1.1 p.1.2 + F p ω := by
        by_contra h
        exact hB (Or.inr (by simp only [hNull, dif_pos hn, mem_ofPred_eq]; exact h))
      simp only [mem_ofPred_eq]
      -- the coarse field is bounded by `3 M'` on `B₂`
      have hco : ∀ z ∈ obox (0 : Rd d) 2, |X n ω z - F p ω z| ≤ 3 * M' := by
        intro z hz
        have hzT : z ∈ T := fun i => by have := hz i; linarith
        have hHz : |H k₀ ω z| ≤ M' := (hSupbd ω z hzT).trans (hSω.trans (le_max_left _ _))
        have hdev := mollified_ofCont_deviation_le ρ (dyadicScale (n : ℝ≥0)) (H k₀ ω) z
          (b := 2 * M') (fun y hy => by
            have hdist := norm_sub_lt_of_mollifierTest_ne_zero ρ (dyadicScale (n : ℝ≥0))
              hSupport hy
            have hscale : (dyadicScale (n : ℝ≥0)).1 ≤ 1 := by
              rw [dyadicScale_nat]; exact pow_le_one₀ (by norm_num) (by norm_num)
            have hd' : ‖z - y‖ ≤ Rρ := hdist.le.trans (mul_le_of_le_one_right hRρ.le hscale)
            have hyT : y ∈ T := by
              intro i
              have hi := HigherDimLFPP.DGZ.abs_apply_le_norm (z - y) i
              rw [PiLp.sub_apply] at hi
              have hzi := hz i
              simp only [PiLp.zero_apply, sub_zero] at hzi ⊢
              have := abs_sub_abs_le_abs_sub (y i) (z i)
              rw [abs_sub_comm] at hi
              linarith
            have hHy : |H k₀ ω y| ≤ M' :=
              (hSupbd ω y hyT).trans (hSω.trans (le_max_left _ _))
            calc |H k₀ ω y - H k₀ ω z| ≤ |H k₀ ω y| + |H k₀ ω z| := abs_sub _ _
              _ ≤ 2 * M' := by linarith)
        have hX : X n ω z = coarseConvolution ρ (fun t => H t ω) (k₀ : ℝ≥0) (n : ℝ≥0) z +
            F p ω z := by
          have := congrArg (fun f : C(Space d, ℝ) => f z) hsplit
          simpa only [p, natCutoffs, ContinuousMap.add_apply] using this
        rw [hX, add_sub_cancel_right]
        have hc : coarseConvolution ρ (fun t => H t ω) (k₀ : ℝ≥0) (n : ℝ≥0) z =
            mollifiedField ρ (dyadicScale (n : ℝ≥0)) (HigherDimLQGMetric.ofCont (H k₀ ω)) z := rfl
        rw [hc]
        have := abs_sub_abs_le_abs_sub
          (mollifiedField ρ (dyadicScale (n : ℝ≥0)) (HigherDimLQGMetric.ofCont (H k₀ ω)) z)
          (H k₀ ω z)
        linarith
      have hcmp : Φ (X n ω) ≤ Real.exp (ξ * (3 * M')) * Φ (F p ω) := by
        apply s10_lfppSetDist_le_mul (Real.exp_pos _).le _ hpair
        intro x y
        have h := lfppDistOn_le_exp_mul (ζ := ξ) (V := obox (0 : Rd d) 2) (x := x) (y := y)
          (X n ω).continuous (F p ω).continuous hco
        rwa [abs_of_pos hξ] at h
      calc Φ (X n ω) ≤ Real.exp (ξ * (3 * M')) * Φ (F p ω) := hcmp
        _ < Real.exp (ξ * (3 * M')) * (2 * c n / ℓ) :=
          mul_lt_mul_of_pos_left hF (Real.exp_pos _)
        _ = L * c n := by rw [hL]; ring)
  intro n hn
  exact key n hn

end PositiveQMetric

#print axioms PositiveQMetric.s10_lfppSetDist_le_mul
#print axioms PositiveQMetric.s10_stop_localize
