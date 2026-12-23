import NonposCharge.Defs.S16
import NonposCharge.Proofs.S12Con

/-!
# Lemma 16.4 (`lem:link`), link property

`link_property` is the statement of the text.
(a) The bound of `Clo12.join_paths₂` is finite for any two paths of finite length, and the radius `2^{-2J}` does not depend on their lengths. So certified labels at all large scales give the link property (`link_of_labels`).
The passage to `D_∞(W)` is that of Lemma 12.6(a), written here for any property which follows from such labels (`ae_of_labels`, `Dinf_of_labels`).
(b) `D` and `w · D` have the same paths of finite length, and both are length metrics.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

namespace S16Lnk
open S10Lim S10Can S10Loc S10Scl

/-- For all large `J`, at every `x ∈ C_J` at most a quarter of the labels `(z_j(x),j)`, `J ≤ j ≤ 2J`, is not `L`-certified for `(D,D)`. -/
def GoodLabels (ξ q : ℝ) (L : ℕ) (κ : ℕ → PosReal) (f : ℕ → Space d → ℝ) (D : ExtMetric (Space d)) : Prop :=
  ∀ᶠ J : ℕ in atTop, ∀ x ∈ cbox (0 : Space d) J,
    (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelCertified ξ q κ κ f D D L ⊤ (centerAt j x) j} : ℝ) ≤ 1 / 4 * J

/-- The link property from certified labels at all large scales. -/
theorem link_of_labels (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L : ℕ) {κ : ℕ → PosReal} {f : ℕ → Space d → ℝ} (hf : ∀ l, Continuous (f l))
    {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (h : GoodLabels ξ q L κ f D) : HasLinkProperty D := by
  obtain ⟨Kc, -, hjoin⟩ := Clo12.join_paths₂ hd hξ q L
  intro x r hr
  obtain ⟨R, -, hxR⟩ := Con12.exists_cbox_of_compact (isCompact_singleton (x := x))
  have hpow : Tendsto (fun J : ℕ => 9 * (2 : ℝ) ^ (-(J : ℝ))) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul 9
    rw [mul_zero] at h1
    refine h1.congr fun J => ?_
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  obtain ⟨J, h1, h2, h3, h4⟩ := (h.and ((eventually_ge_atTop 2).and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop R).and
    (hpow.eventually (gt_mem_nhds hr))))).exists
  have hs : (2 : ℝ) ^ (-(2 * J : ℝ)) < r := by
    have k1 : (2 : ℝ) ^ (-(2 * J : ℝ)) ≤ (2 : ℝ) ^ (-(J : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])
    have k2 : (0 : ℝ) < (2 : ℝ) ^ (-(J : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  refine ⟨_, ⟨Real.rpow_pos_of_pos (by norm_num) _, hs⟩, fun P P' a b a' b' hP hP' hl hl' hm hm' ho ho' => ?_⟩
  have near : ∀ {P : ℝ → Space d} {a b : ℝ}, (P '' Icc a b ∩ cbox x ((2 : ℝ) ^ (-(2 * J : ℝ)))).Nonempty → ∃ t ∈ Icc a b, P t ∈ cbox x ((2 : ℝ) ^ (-(2 * J : ℝ))) := by
    rintro P a b ⟨_, ⟨t, ht, rfl⟩, h⟩
    exact ⟨t, ht, h⟩
  have far : ∀ {P : ℝ → Space d} {a b : ℝ}, ¬ P '' Icc a b ⊆ cbox x r → ∃ t ∈ Icc a b, P t ∉ obox x r := by
    intro P a b h
    obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := not_subset.1 h
    exact ⟨t, ht, fun h' => h fun i => (h' i).le⟩
  obtain ⟨t, ht, t', ht', hle⟩ := hjoin J h2 κ κ f D D hf hD hD (fun j _ _ => by rw [div_self (κ j).2.ne']; norm_num) x
    (h1 x fun i => (hxR rfl i).trans h3) r h4.le P P' a b a' b' hP hl.ne hP' hl'.ne (near hm) (far ho) (near hm') (far ho')
  have hfin : D (P t, P' t') < ∞ :=
    ((Con12.dist_le_intDist D _ _ _).trans hle).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hl, hl'⟩))
  rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩
  exact (D.triangle _ (P t) _).trans_lt (ENNReal.add_lt_top.2 ⟨(Con12.dist_le_len hP hu ht).trans_lt hl,
    (D.triangle _ (P' t') _).trans_lt (ENNReal.add_lt_top.2 ⟨hfin, (Con12.dist_le_len hP' ht' hu').trans_lt hl'⟩)⟩)

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- A property which follows from `GoodLabels` holds under the law `P_ω`, if `κ(ω) = κ'(ω)`. -/
theorem ae_of_labels {Pr : ExtMetric (Space d) → Prop}
    (hPr : ∀ (L : ℕ) (κ : ℕ → PosReal) (f : ℕ → Space d → ℝ) (D : ExtMetric (Space d)), (∀ l, Continuous (f l)) → IsLocallyRegular D →
      GoodLabels ξ (charge K ξ) L κ f D → Pr D)
    (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ω : S.limitSet ξ)
    (hκ : ((S.canon ξ).kD · ω) = ((S.canon ξ).kE · ω)) : ∀ᵐ p ∂(S.canon ξ).law ω, Pr p.2.1 := by
  have hA := (canonical_scaleFamily hd hξ hq S).1
  obtain ⟨V⟩ := hA.nonempty_field ω
  obtain ⟨L, Js, C, h⟩ := certified_labels_scaleFamily hd hξ hq (S.canon ξ) hA (1 / 4) ⟨by norm_num, by norm_num⟩ 1
  have hsum : Summable fun J : ℕ => C * (J : ℝ) ^ d * (2 : ℝ) ^ (-(1 * J : ℝ)) := by
    refine ((summable_pow_mul_geometric_of_norm_lt_one d (r := (1 / 2 : ℝ)) (by norm_num)).mul_left C).congr fun J => ?_
    rw [one_mul, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow, mul_assoc]
  let B : ℕ → Set (Triple d) := fun J => {p | ¬ ∀ x ∈ cbox (0 : Space d) ((2 : ℝ) ^ (-((0 : ℕ) : ℝ)) * J), (Set.ncard {j : ℕ | 0 + J ≤ j ∧ j ≤ 0 + 2 * J ∧
    ¬ LabelCertified ξ (charge K ξ) ((S.canon ξ).kD · ω) ((S.canon ξ).kE · ω) (V.1.levels p) p.2.1 p.2.2 L ⊤ (centerAt j x) j} : ℝ) ≤ 1 / 4 * J}
  have hB : ∑' J, (S.canon ξ).law ω (B (J + (Js + 1))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ((summable_nat_add_iff (Js + 1)).2 hsum).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun J => ?_)
    exact h ω V 0 (J + (Js + 1)) (J + (Js + 1)) (by omega) (by omega)
  filter_upwards [ae_eventually_notMem hB, canon_regular hd hξ hq S ω, all_limits_agree hd hξ hq S ω] with p h1 h2 h3
  refine hPr L ((S.canon ξ).kD · ω) (V.1.levels p) _ (continuous_levels V.1 p) h2.1 ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  filter_upwards [eventually_ge_atTop (N + (Js + 1))] with J hJ x hx
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show Js + 1 ≤ J by omega)
  have h4 := not_not.1 (hN i (by omega)) x (by simpa using hx)
  rw [← h3, ← hκ] at h4
  simpa only [zero_add] using h4

/-- A property which follows from `GoodLabels` holds for `D_∞(W)` almost surely. It need not be measurable. -/
theorem Dinf_of_labels {Pr : ExtMetric (Space d) → Prop}
    (hPr : ∀ (L : ℕ) (κ : ℕ → PosReal) (f : ℕ → Space d → ℝ) (D : ExtMetric (Space d)), (∀ l, Continuous (f l)) → IsLocallyRegular D →
      GoodLabels ξ (charge K ξ) L κ f D → Pr D)
    (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Dinf : Noise d → ExtMetric (Space d)} (hDinf : IsLocalLimitMetric K ξ Dinf)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) : ∀ᵐ ω ∂P, Pr (Dinf fun v => S.W v ω) := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  have := S10Can.std (d := d)
  have : Nonempty (FamLSC d) := ⟨(pathMet 1 0).fam⟩
  have ht : Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨φ, hφ, e, he, hlim⟩ := (limitSet_compact hd hξ hq S).2.2.2.2.2 _ _ ht ht
  have hκ : e.1 = e.2.1 := tendsto_nhds_unique ((continuous_fst.tendsto e).comp hlim) (((continuous_fst.comp continuous_snd).tendsto e).comp hlim)
  have h1 := ae_of_ae_map (aemeasurable_canon hd hξ hq S he) (ae_of_labels hPr hd hξ hq S ⟨e, he⟩ hκ)
  have h2 : Tendsto (fun n => S.lawWith fun ω => ((S.dMet ξ (φ n : ℝ≥0) ω).fam, (S.dMet ξ (φ n : ℝ≥0) ω).fam)) atTop (𝓝 (e.2.2 0)) := by
    have h3 := (((continuous_apply 0).comp (continuous_snd.comp continuous_snd)).tendsto e).comp hlim
    simpa only [Setup.env, Function.comp_def, Nat.cast_zero, tsub_zero] using h3
  have hm := fun n => measurable_dMet_fam S hξ.le (φ n : ℝ≥0)
  have h3 : Tendsto (fun n => S.lawWith fun ω => (S.dMet ξ (φ n : ℝ≥0) ω).fam) atTop (𝓝 ⟨(e.2.2 0).toMeasure.map (Prod.map id Prod.fst)⟩) :=
    (S10Loc.tendsto_map h2 continuous_fst measurable_fst).congr fun n => S10Scl.lawWith_map S ((hm n).prodMk (hm n)) measurable_fst
  have h4 := hDinf.eq_limit S _ _ (ht.comp hφ.tendsto_atTop) h3
  have h5 : ∀ᵐ p ∂(e.2.2 0).toMeasure, famMet p.2.1 = Dinf p.1 := ae_of_ae_map (measurable_id.prodMap measurable_fst).aemeasurable h4
  have hmem := snd_mem_of_mem_limitSet S hξ.le he 0
  have := isProbabilityMeasure_of_mem hmem
  have h6 : ∀ᵐ p ∂(e.2.2 0).toMeasure, Pr (Dinf p.1) := by
    filter_upwards [h1, h5] with p hp hp'
    exact hp' ▸ hp
  have h7 : ∀ᵐ w ∂(e.2.2 0).toMeasure.map Prod.fst, Pr (Dinf w) := Con12.ae_fst h6
  rw [show (e.2.2 0).toMeasure.map Prod.fst = noiseLaw S from hmem] at h7
  exact ae_of_ae_map (measurable_noise S).aemeasurable h7

omit [NeZero d] in
/-- **Lemma 16.4(b)**. -/
theorem weyl_link (hd : 3 ≤ d) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hl : HasLinkProperty D) {w : Space d → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) : HasLinkProperty (weylMet D w) := by
  obtain ⟨-, -, hpath, -, -⟩ := (locallyRegular_paths hd hD).2.2.2 w hw hpos
  intro x r hr
  obtain ⟨s, hs, h⟩ := hl x r hr
  refine ⟨s, hs, fun P P' a b a' b' hP hP' hL hL' hm hm' ho ho' y hy y' hy' => ?_⟩
  obtain ⟨hC, hLC⟩ := (hpath P a b).1 ⟨hP, hL.ne⟩
  obtain ⟨hC', hLC'⟩ := (hpath P' a' b').1 ⟨hP', hL'.ne⟩
  obtain ⟨Q, α, β, hQ, rfl, rfl, hQl⟩ := exists_isCurve_len_lt hD.isLength (h P P' a b a' b' hC hC' hLC.lt_top hLC'.lt_top hm hm' ho ho' y hy y' hy')
  obtain ⟨hQw, hQL⟩ := (hpath Q α β).2 ⟨hQ, hQl.ne⟩
  exact (Con12.dist_le_len hQw (left_mem_Icc.2 hQw.1) (right_mem_Icc.2 hQw.1)).trans_lt hQL.lt_top

end S16Lnk

/-- **Lemma 16.4** (`lem:link`), link property. -/
theorem link_property [NeZero d] (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    (∀ Dinf : Noise d → ExtMetric (Space d), IsLocalLimitMetric K ξ Dinf → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      ∀ᵐ ω ∂P, HasLinkProperty (Dinf fun v => S.W v ω)) ∧
    ∀ D : ExtMetric (Space d), IsLocallyRegular D → HasLinkProperty D → ∀ w : Space d → ℝ, Continuous w → (∀ x, 0 < w x) →
      HasLinkProperty (weylMet D w) :=
  ⟨fun _ h _ _ _ S => S16Lnk.Dinf_of_labels (fun L _ _ _ hf hD hg => S16Lnk.link_of_labels hd hξ _ L hf hD hg) hd hξ hq h S,
    fun _ hD hl _ hw hpos => S16Lnk.weyl_link hd hD hl hw hpos⟩

end NonposCharge.Proofs
