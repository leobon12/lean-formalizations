import PositiveQMetric.S21.F3TailData

/-!
# F3-Tail (3/6): the insertion clause from its gain/fresh core

`f3t_insertionInput_of_core`: `F3TailInsertionCore p → F3TailInsertionInput p`. Of the seven
conjuncts of `T21R5cSubsetRest'` for the provider's step data `f3tData`, five are proved here from
the bin data `T21R5SaBinDataM`, the labels' certificates `T21R5LabelCertF` and the step data:

* continuity of the competitor's metric (a.s., Lemma 13.1, `s21_continuous_val_ae`);
* closed endpoint sets (`s21EndpointSet_isCompact_of_compact` on the compact bands,
  `t2att_band_isCompact`);
* finite `∅`-distance: `L_∅ = D[K](K₁,K₂)` (`f3t_discountedDist_empty`) and the bin data's cap
  `D[K](K₁,K₂) ≤ A_H·S`;
* positivity of every `L_Z`, `Z ⊆ I`: the weight is `≥ exp(−ξ|Z|M)` (`M` bounds the family,
  `t21r5r4f_family_bounded`), so `L_Z ≥ exp(−ξ|Z|M)·D[K](K₁,K₂)` (`f3t_discountedDist_ge`), and
  the bin data's geodesic length is `≥ ℓ₀ S > 0`;
* the thin-shell contracts at `sf`: each `j ∈ I` is a working label of the bin
  (`T21R5LabelCertF`'s clause (b) at `s_j = s21Unit p (64^{b.2}) j g`), and `sf j g = s_j` because
  the bin index `n ≥ 1` gives `s_j < 2·2^{-n}·S` (`f3t_unit_lt_of_bin`).

The remaining two conjuncts (the multi-label gain SV-21.10 and the fresh contacts SV-21.11) are
the core `F3TailGainFresh`, proved in `F3TailGain` and `F3TailFresh`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric LQGMetric.MetricGeometry

/-! ### Deterministic lemmas -/

/-- A weight bounded below by `m > 0` bounds the weighted distance below by `m` times the internal
distance (any points; `weightedDistOn_bounds` is stated for points of `U`). -/
theorem f3t_weightedDistOn_ge {α : Type*} (D : ExtMetric α) (w : α → ℝ) (U : Set α) {m : ℝ}
    (hm : 0 < m) (hw : ∀ x, m ≤ w x) (x y : α) :
    ENNReal.ofReal m * internalEDist (D.pt '' U) (D.pt x) (D.pt y) ≤
      D.weightedDistOn w U (x, y) := by
  have hc0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  unfold ExtMetric.weightedDistOn weylDistOn
  rw [← internalWith_edist]
  unfold internalWith
  simp only [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
  refine iInf_mono fun P => iInf_mono fun _ => iInf_mono fun _ =>
    iInf_mono fun _ => iInf_mono fun _ => ?_
  rw [curveLengthWith_edist]
  exact ofReal_mul_curveLength_le_weightedLength zero_le_one fun s _ => hw _

/-- The empty discount is no discount: `L_∅ = D[K](K₁,K₂)`. -/
theorem f3t_discountedDist_empty {X ι : Type*} (D : ExtMetric X) (ξ : ℝ) (f : ι → X → ℝ)
    (K K₁ K₂ : Set X) :
    s21DiscountedDist D ξ f K K₁ K₂ ∅ = s21SetDist D K K₁ K₂ := by
  unfold s21DiscountedDist s21SetDist
  refine iInf_congr fun x => iInf_congr fun _ => iInf_congr fun y => iInf_congr fun _ => ?_
  rw [D.weightedDistOn_congr_weight K (v := fun _ => (1 : ℝ)) (fun z _ => by
    simp [s21DiscountWeight]), weightedDistOn_one_eq_internalEDist]

/-- A uniform lower bound `m` of the weight gives `L_Z ≥ m·D[K](K₁,K₂)`. -/
theorem f3t_discountedDist_ge {X ι : Type*} (D : ExtMetric X) (ξ : ℝ) (f : ι → X → ℝ)
    (K K₁ K₂ : Set X) (Z : Finset ι) {m : ℝ} (hm : 0 < m)
    (hw : ∀ x, m ≤ s21DiscountWeight ξ f Z x) :
    ENNReal.ofReal m * s21SetDist D K K₁ K₂ ≤ s21DiscountedDist D ξ f K K₁ K₂ Z := by
  unfold s21DiscountedDist
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
  refine (mul_le_mul_right ?_ _).trans (f3t_weightedDistOn_ge D _ K hm hw x y)
  exact (iInf₂_le x hx).trans (iInf₂_le y hy)

/-- **The bin class bounds the unit from above**: `⌈log₂ (s/S)⁻¹⌉₊ = n ≥ 1` with `s, S > 0`
gives `s < 2·2^{-n}·S`. -/
theorem f3t_unit_lt_of_bin {s S : ℝ} {n : ℕ} (hs : 0 < s) (hS : 0 < S) (hn1 : 1 ≤ n)
    (hn : ⌈Real.logb 2 (s / S)⁻¹⌉₊ = n) : s < 2 * (2 : ℝ)⁻¹ ^ n * S := by
  have hx : 0 < s / S := div_pos hs hS
  have h1 : ((n - 1 : ℕ) : ℝ) < Real.logb 2 (s / S)⁻¹ :=
    Nat.lt_ceil.mp (by rw [hn]; omega)
  rw [Real.logb_inv, Nat.cast_sub hn1, Nat.cast_one] at h1
  have h2 : Real.logb 2 (s / S) < 1 - n := by linarith
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) hx, div_lt_iff₀ hS] at h2
  have h3 : (2 : ℝ) ^ (1 - (n : ℝ)) = 2 * (2 : ℝ)⁻¹ ^ n := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  rw [h3] at h2
  exact h2

/-- The bins' threshold exponent is positive. -/
theorem f3tθ₀_pos {C κ lam : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hlam : 1 < lam) :
    0 < f3tθ₀ C κ lam := by
  unfold f3tθ₀
  have hden : 0 < C - C / 2 + κ := by linarith
  have hlt : κ / (C - C / 2 + κ) < 1 := (div_lt_one hden).mpr (by linarith)
  have hpos : 0 < κ / (C - C / 2 + κ) := div_pos hκ hden
  have hlog : 0 < Real.log (κ / (C - C / 2 + κ))⁻¹ := by
    rw [Real.log_inv]; linarith [Real.log_neg hpos hlt]
  have hl : 0 < Real.log lam := Real.log_pos hlam
  positivity

/-- Every bin of `s21Bins` at a scale `0 < ε < 1` has dyadic index `n ≥ 1`. -/
theorem f3t_bin_index_pos {B₀ θ₀ ε : ℝ} (hθ : 0 < θ₀) (hε : 0 < ε) (hε1 : ε < 1)
    {b : ℕ × ℤ} (hb : b ∈ s21Bins B₀ θ₀ ε) : 1 ≤ b.1 := by
  have hb1 : b.1 ∈ s21DyadicBins B₀ θ₀ ε := (Finset.mem_product.mp hb).1
  have hle : (2 : ℝ)⁻¹ ^ b.1 ≤ ε ^ θ₀ := (Finset.mem_filter.mp hb1).2
  have hlt : ε ^ θ₀ < 1 := Real.rpow_lt_one hε.le hε1 hθ
  by_contra h
  have h0 : b.1 = 0 := by omega
  rw [h0, pow_zero] at hle
  linarith

/-- **`T21R5cSubsetRest'` from its five proved conjuncts and the gain/fresh core.** -/
theorem f3t_subsetRest'_of {d : ℕ} {X : T21R5cFieldData d} {q cR εA qR Hr ε₀ c₁ b₀ : ℝ}
    {Rsh : Space d → ℕ → ℝ} {g : DistRd d} {I : Finset (Space d)}
    (hcont : Continuous (X.Dm g).val) (hK₁ : IsClosed (X.K₁f g)) (hK₂ : IsClosed (X.K₂f g))
    (hfin : s21DiscountedDist (X.Dm g) X.ξ X.f X.K (X.K₁f g) (X.K₂f g) ∅ < ⊤)
    (hpos : ∀ Z ⊆ I, 0 < (s21DiscountedDist (X.Dm g) X.ξ X.f X.K (X.K₁f g) (X.K₂f g) Z).toReal)
    (hshell : ∀ j ∈ I, S21BShellContract (X.Dm g) (X.Em g) j (Rsh j) εA (X.sf j g) qR Hr)
    (hcore : F3TailGainFresh X q ε₀ c₁ b₀ g I) :
    T21R5cSubsetRest' X q cR εA qR Hr ε₀ c₁ b₀ Rsh g I :=
  ⟨hcont, fun hw => ⟨hK₁, hK₂, hfin, (hcore hw).1, hpos, hshell, (hcore hw).2⟩⟩

/-! ### The bridge -/

/-- **The insertion clause from its gain/fresh core** (SV-21.10 + SV-21.11): the five other conjuncts
of `T21R5cSubsetRest'` hold for the provider's step data. -/
theorem f3t_insertionInput_of_core (p : Parameters) (hcore : F3TailInsertionCore p) :
    F3TailInsertionInput p := by
  intro Ecan Dcomp hCan hE hNorm hD C hopt β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ κ lam nF Fam Wc
    ρS ρX gain aX εA cR Hr c₁ b₀ ε₀ AH ℓ₀ ρm r₁ r₂ ε Rsh Work Jf e b
    hβ₁ hβ₁' hβ₁b hb₁γ hγ hγa hβ₂ hβ₂' hβ₂'' ha₁ ha₁β hβ₂b hb₂ hκ hlam hAH haX hεA hcR hcRC hHr
    hc₁ hc₁C hb₀ hgain hCgain hε₀ hε₀C hRsh hRsh' hFamρ hρSR hρSX hρX hcert
    hℓ₀ hρm hr₁ hr₁₂ hr₂ hε hε64 hz₁ hz₂ hε2 hbin
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have hC : 0 < C := hcR.trans hcRC
  have hξ : 0 ≤ p.ξ.1 := p.ξ.2.le
  have hn1 : 1 ≤ b.1.1 := f3t_bin_index_pos (f3tθ₀_pos hC hκ hlam) hε (by linarith) hbin
  obtain ⟨M, hM0, hM⟩ := t21r5r4f_family_bounded Fam
  -- the bands are compact
  have hV₁c : IsCompact (t2attBand p.d β₁ β₁') := t2att_band_isCompact (by linarith) (by linarith)
  have hV₂c : IsCompact (t2attBand p.d β₂ β₂') := t2att_band_isCompact (by linarith) (by linarith)
  have hU₁c : IsCompact (t2attBand p.d a₁ b₁) := t2att_band_isCompact ha₁ (by linarith)
  have hU₂c : IsCompact (t2attBand p.d a₂ b₂) := t2att_band_isCompact (by linarith) hb₂
  -- the step profiles are nonnegative and bounded by `M`
  have hf0 : ∀ i x, 0 ≤ f3tF p Fam γ₁ γ₂ b i x := by
    intro i x; unfold f3tF; split_ifs
    · exact (Fam b.2).nonneg _
    · exact le_rfl
  have hfM : ∀ i x, f3tF p Fam γ₁ γ₂ b i x ≤ M := by
    intro i x; unfold f3tF; split_ifs
    · exact hM _ _
    · exact hM0
  filter_upwards [hcore Ecan Dcomp hCan hE hNorm hD C hopt β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ κ lam
      Fam Wc ρS ρX gain aX εA cR Hr c₁ b₀ ε₀ AH ℓ₀ ρm r₁ r₂ ε Rsh Work Jf e b
      hβ₁ hβ₁' hβ₁b hb₁γ hγ hγa hβ₂ hβ₂' hβ₂'' ha₁ ha₁β hβ₂b hb₂ hκ hlam hAH haX hεA hcR hcRC hHr
      hc₁ hc₁C hb₀ hgain hCgain hε₀ hε₀C hRsh hRsh' hFamρ hρSR hρSX hρX hcert
      hℓ₀ hρm hr₁ hr₁₂ hr₂ hε hε64 hz₁ hz₂ hε2 hbin,
    s21_continuous_val_ae p Dcomp hD (normLGFLaw p.d) id hnorm] with g hg hcont
  intro V V' hVU hV'V hbd hmem I hIV' hIne hcol
  have hS : 0 < s21Unit p 1 0 g := s21Unit_pos p one_pos 0 g
  have hbd2 := hbd
  obtain ⟨-, hcap, -, L, Qp, hLlow, -, hLeq, -, -, -, -, -, F, hF, -, -, hVeq⟩ := hbd2
  -- the set distance is finite and positive
  have hfinSet : s21SetDist (Dcomp g).toExtMetric (cappedConstraint 0 1)
      (s21EndpointSet (Ecan g).toExtMetric (t2attBand p.d β₁ β₁') (t2attBand p.d a₁ b₁)
        (HigherDimLFPP.ratPt e.1) (ε ^ (f3tB₀ p + 1) / 16 * s21Unit p 1 0 g))
      (s21EndpointSet (Ecan g).toExtMetric (t2attBand p.d β₂ β₂') (t2attBand p.d a₂ b₂)
        (HigherDimLFPP.ratPt e.2) (ε ^ (f3tB₀ p + 1) / 16 * s21Unit p 1 0 g)) < ⊤ :=
    hcap.trans_lt ENNReal.ofReal_lt_top
  have hposSet : 0 < s21SetDist (Dcomp g).toExtMetric (cappedConstraint 0 1)
      (s21EndpointSet (Ecan g).toExtMetric (t2attBand p.d β₁ β₁') (t2attBand p.d a₁ b₁)
        (HigherDimLFPP.ratPt e.1) (ε ^ (f3tB₀ p + 1) / 16 * s21Unit p 1 0 g))
      (s21EndpointSet (Ecan g).toExtMetric (t2attBand p.d β₂ β₂') (t2attBand p.d a₂ b₂)
        (HigherDimLFPP.ratPt e.2) (ε ^ (f3tB₀ p + 1) / 16 * s21Unit p 1 0 g)) := by
    have hL : 0 < L := lt_of_lt_of_le (mul_pos hℓ₀ hS) hLlow
    rw [hLeq] at hL
    exact (ENNReal.toReal_pos_iff.mp hL).1
  refine f3t_subsetRest'_of hcont ?_ ?_ ?_ ?_ ?_ (hg V V' hVU hV'V hbd hmem I hIV' hIne hcol)
  · exact (s21EndpointSet_isCompact_of_compact (Ecan g) hV₁c hU₁c _ _).isClosed
  · exact (s21EndpointSet_isCompact_of_compact (Ecan g) hV₂c hU₂c _ _).isClosed
  · show s21DiscountedDist _ _ _ _ _ _ ∅ < ⊤
    rw [f3t_discountedDist_empty]
    exact hfinSet
  · intro Z _
    show 0 < (s21DiscountedDist _ _ _ _ _ _ Z).toReal
    have hm : 0 < Real.exp (-(p.ξ.1 * (Z.card * M))) := Real.exp_pos _
    have hw : ∀ x, Real.exp (-(p.ξ.1 * (Z.card * M))) ≤
        s21DiscountWeight p.ξ.1 (f3tF p Fam γ₁ γ₂ b) Z x := by
      intro x
      unfold s21DiscountWeight
      apply Real.exp_le_exp.mpr
      have hsum : ∑ i ∈ Z, f3tF p Fam γ₁ γ₂ b i x ≤ Z.card * M := by
        calc ∑ i ∈ Z, f3tF p Fam γ₁ γ₂ b i x ≤ ∑ _i ∈ Z, M := Finset.sum_le_sum fun i _ => hfM i x
          _ = Z.card * M := by rw [Finset.sum_const, nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_left hsum hξ
      linarith
    have hlo := f3t_discountedDist_ge (Dcomp g).toExtMetric p.ξ.1 (f3tF p Fam γ₁ γ₂ b)
      (cappedConstraint 0 1)
      (s21EndpointSet (Ecan g).toExtMetric (t2attBand p.d β₁ β₁') (t2attBand p.d a₁ b₁)
        (HigherDimLFPP.ratPt e.1) (ε ^ (f3tB₀ p + 1) / 16 * s21Unit p 1 0 g))
      (s21EndpointSet (Ecan g).toExtMetric (t2attBand p.d β₂ β₂') (t2attBand p.d a₂ b₂)
        (HigherDimLFPP.ratPt e.2) (ε ^ (f3tB₀ p + 1) / 16 * s21Unit p 1 0 g)) Z hm hw
    have hup := s21_discountedDist_anti (Dcomp g).toExtMetric hξ hf0 (cappedConstraint 0 1)
      (s21EndpointSet (Ecan g).toExtMetric (t2attBand p.d β₁ β₁') (t2attBand p.d a₁ b₁)
        (HigherDimLFPP.ratPt e.1) (ε ^ (f3tB₀ p + 1) / 16 * s21Unit p 1 0 g))
      (s21EndpointSet (Ecan g).toExtMetric (t2attBand p.d β₂ β₂') (t2attBand p.d a₂ b₂)
        (HigherDimLFPP.ratPt e.2) (ε ^ (f3tB₀ p + 1) / 16 * s21Unit p 1 0 g))
      (Finset.empty_subset Z)
    rw [f3t_discountedDist_empty] at hup
    refine ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le ?_ hlo)) (hup.trans_lt hfinSet).ne
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm).ne' hposSet.ne'
  · intro j hj
    have hjV : j ∈ V := hV'V (hIV' hj)
    rw [hVeq, Finset.mem_image] at hjV
    obtain ⟨i, hiF, rfl⟩ := hjV
    rw [Finset.mem_filter] at hiF
    obtain ⟨hiF, hbi⟩ := hiF
    have hi1 : i.1 = b.1.2 := (congrArg Prod.snd hbi).trans rfl
    have hin : ⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g / s21Unit p 1 0 g)⁻¹⌉₊ = b.1.1 :=
      congrArg Prod.fst hbi
    have hwork : Work g i.2 b.1.2 := hi1 ▸ (hF i hiF).2
    have hsh := (hcert g i.2 b.1.2 hwork).2.1
    have hsj : 0 < s21Unit p ((64 : ℝ) ^ b.1.2) i.2 g := s21Unit_pos p (by positivity) _ g
    rw [hi1] at hin
    have hlt := f3t_unit_lt_of_bin hsj hS hn1 hin
    show S21BShellContract _ _ i.2 (fun k => (64 : ℝ) ^ b.1.2 * Rsh k) εA
      (min (s21Unit p ((64 : ℝ) ^ b.1.2) i.2 g) (2 * (2 : ℝ)⁻¹ ^ b.1.1 * s21Unit p 1 0 g))
      (εA / (cR + εA)) Hr
    rw [min_eq_left hlt.le]
    exact hsh

end PositiveQMetric

#print axioms PositiveQMetric.f3t_insertionInput_of_core
