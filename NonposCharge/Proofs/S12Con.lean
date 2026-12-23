import NonposCharge.Proofs.S12ConA
import NonposCharge.Proofs.S12LocC

/-!
# Lemma 12.6 (`lem:contactprop`), contact property and semicontinuity

`contact_property` is the statement of the text. The parts (b), (c) are in `S12ConA`.
Part (a): take a limit `ω` of `ω^{t_n,t_n}`. Then `κ = κ'`, and `D = E` almost surely under `P_ω` by Proposition 12.3. By Corollary 10.3 with `R = J` and the Borel-Cantelli lemma most labels at all `x ∈ C_J` are certified for all
large `J`, and `join_paths₂` (Step 3 of Lemma 12.2) gives the contact property (`contact_of_labels`). The set of metrics with the contact property is not known to be measurable; `ae_fst` passes from the law of `(W,d)` to the
law of `W` by disintegration.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

namespace Con12
open S10Lim S10Can S10Loc S10Scl

omit [NeZero d] in
/-- The contact property from certified labels at all large scales. -/
theorem contact_of_labels (hd : 3 ≤ d) (hξ : 0 < ξ) (q : ℝ) (L : ℕ) {κ : ℕ → PosReal} {f : ℕ → Space d → ℝ} (hf : ∀ l, Continuous (f l)) {D : ExtMetric (Space d)}
    (hD : IsLocallyRegular D) (h : ∀ᶠ J : ℕ in atTop, ∀ x ∈ cbox (0 : Space d) J,
      (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelCertified ξ q κ κ f D D L ⊤ (centerAt j x) j} : ℝ) ≤ 1 / 4 * J) : HasContactProperty D := by
  obtain ⟨Kc, hK, hjoin⟩ := Clo12.join_paths₂ hd hξ q L
  intro V hV ε hε A
  obtain ⟨R, -, hVR⟩ := exists_cbox_of_compact hV
  have hpow : Tendsto (fun J : ℕ => 9 * (2 : ℝ) ^ (-(J : ℝ))) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul 9
    rw [mul_zero] at h1
    refine h1.congr fun J => ?_
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have hsmall : Tendsto (fun J : ℕ => Kc * (12 / (J : ℝ)) * (max A 0 + max A 0)) atTop (𝓝 0) := by
    have h1 := ((tendsto_const_div_atTop_nhds_zero_nat (12 : ℝ)).const_mul Kc).mul_const (max A 0 + max A 0)
    simpa using h1
  obtain ⟨J, h1, h2, h3, h4, h5⟩ := (h.and ((eventually_ge_atTop 2).and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop R).and
    ((hpow.eventually (gt_mem_nhds hε.1)).and (hsmall.eventually (gt_mem_nhds hε.1)))))).exists
  have hϱ : (2 : ℝ) ^ (-(2 * J : ℝ)) < ε := by
    have k1 : (2 : ℝ) ^ (-(2 * J : ℝ)) ≤ (2 : ℝ) ^ (-(J : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])
    have k2 : (0 : ℝ) < (2 : ℝ) ^ (-(J : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  refine ⟨_, ⟨Real.rpow_pos_of_pos (by norm_num) _, hϱ⟩, fun x hx P P' a b a' b' hP hP' hl hl' hm hm' ho ho' => ?_⟩
  have near : ∀ {P : ℝ → Space d} {a b : ℝ}, (P '' Icc a b ∩ cbox x ((2 : ℝ) ^ (-(2 * J : ℝ)))).Nonempty → ∃ t ∈ Icc a b, P t ∈ cbox x ((2 : ℝ) ^ (-(2 * J : ℝ))) := by
    rintro P a b ⟨_, ⟨t, ht, rfl⟩, h⟩
    exact ⟨t, ht, h⟩
  have far : ∀ {P : ℝ → Space d} {a b : ℝ}, ¬ P '' Icc a b ⊆ cbox x ε → ∃ t ∈ Icc a b, P t ∉ obox x ε := by
    intro P a b h
    obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := not_subset.1 h
    exact ⟨t, ht, fun h' => h fun i => (h' i).le⟩
  obtain ⟨t, ht, t', ht', hle⟩ := hjoin J h2 κ κ f D D hf hD hD (fun j _ _ => by rw [div_self (κ j).2.ne']; norm_num) x
    (h1 x fun i => (hVR hx i).trans h3) ε h4.le P P' a b a' b' hP (hl.trans_lt ENNReal.ofReal_lt_top).ne hP' (hl'.trans_lt ENNReal.ofReal_lt_top).ne
    (near hm) (far ho) (near hm') (far ho')
  have hle' : intDist D (cbox x ε) (P t) (P' t') ≤ ENNReal.ofReal ε := by
    refine hle.trans ?_
    have hA : ENNReal.ofReal A ≤ ENNReal.ofReal (max A 0) := ENNReal.ofReal_le_ofReal (le_max_left _ _)
    refine (mul_le_mul' le_rfl (add_le_add (hl.trans hA) (hl'.trans hA))).trans ?_
    rw [← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h5.le
  obtain ⟨h6, h7⟩ := Sys.mem_of_intDist_lt (hle'.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨P t, ⟨⟨t, ht, rfl⟩, h6⟩, P' t', ⟨⟨t', ht', rfl⟩, h7⟩, (dist_le_intDist D _ _ _).trans hle'⟩

/-- A property of the first coordinate, which need not be measurable. -/
theorem ae_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {ν : Measure (X × Y)} [IsFiniteMeasure ν] {p : X → Prop}
    (h : ∀ᵐ z ∂ν, p z.1) : ∀ᵐ x ∂ν.map Prod.fst, p x := by
  have h1 : ∀ᵐ z ∂(ν.fst ⊗ₘ ν.condKernel), p z.1 := by rwa [ν.disintegrate ν.condKernel]
  change ∀ᵐ x ∂ν.fst, p x
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with x hx
  exact hx.exists.choose_spec

/-- The contact property under the law `P_ω`, if `κ(ω) = κ'(ω)`. -/
theorem ae_contact (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ω : S.limitSet ξ)
    (hκ : ((S.canon ξ).kD · ω) = ((S.canon ξ).kE · ω)) : ∀ᵐ p ∂(S.canon ξ).law ω, HasContactProperty p.2.1 := by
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
  refine contact_of_labels hd hξ (charge K ξ) L (κ := ((S.canon ξ).kD · ω)) (f := V.1.levels p) (continuous_levels V.1 p) h2.1 ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  filter_upwards [eventually_ge_atTop (N + (Js + 1))] with J hJ x hx
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show Js + 1 ≤ J by omega)
  have h4 := not_not.1 (hN i (by omega)) x (by simpa using hx)
  rw [← h3, ← hκ] at h4
  simpa only [zero_add] using h4

/-- **Lemma 12.6(a)**. -/
theorem contact_Dinf (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Dinf : Noise d → ExtMetric (Space d)} (hDinf : IsLocalLimitMetric K ξ Dinf)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) : ∀ᵐ ω ∂P, HasContactProperty (Dinf fun v => S.W v ω) := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  have := S10Can.std (d := d)
  have : Nonempty (FamLSC d) := ⟨(pathMet 1 0).fam⟩
  have ht : Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨φ, hφ, e, he, hlim⟩ := (limitSet_compact hd hξ hq S).2.2.2.2.2 _ _ ht ht
  have hκ : e.1 = e.2.1 := tendsto_nhds_unique ((continuous_fst.tendsto e).comp hlim) (((continuous_fst.comp continuous_snd).tendsto e).comp hlim)
  have h1 := ae_of_ae_map (aemeasurable_canon hd hξ hq S he) (ae_contact hd hξ hq S ⟨e, he⟩ hκ)
  have h2 : Tendsto (fun n => S.lawWith fun ω => ((S.dMet ξ (φ n : ℝ≥0) ω).fam, (S.dMet ξ (φ n : ℝ≥0) ω).fam)) atTop (𝓝 (e.2.2 0)) := by
    have h3 := (((continuous_apply 0).comp (continuous_snd.comp continuous_snd)).tendsto e).comp hlim
    simpa only [Setup.env, Function.comp_def, Nat.cast_zero, tsub_zero] using h3
  have hm := fun n => measurable_dMet_fam S hξ.le (φ n : ℝ≥0)
  -- the law of `(W,d)` for the first component
  have h3 : Tendsto (fun n => S.lawWith fun ω => (S.dMet ξ (φ n : ℝ≥0) ω).fam) atTop (𝓝 ⟨(e.2.2 0).toMeasure.map (Prod.map id Prod.fst)⟩) :=
    (S10Loc.tendsto_map h2 continuous_fst measurable_fst).congr fun n => S10Scl.lawWith_map S ((hm n).prodMk (hm n)) measurable_fst
  have h4 := hDinf.eq_limit S _ _ (ht.comp hφ.tendsto_atTop) h3
  have h5 : ∀ᵐ p ∂(e.2.2 0).toMeasure, famMet p.2.1 = Dinf p.1 := ae_of_ae_map (measurable_id.prodMap measurable_fst).aemeasurable h4
  have hmem := snd_mem_of_mem_limitSet S hξ.le he 0
  have := isProbabilityMeasure_of_mem hmem
  have h6 : ∀ᵐ p ∂(e.2.2 0).toMeasure, HasContactProperty (Dinf p.1) := by
    filter_upwards [h1, h5] with p hp hp'
    exact hp' ▸ hp
  have h7 : ∀ᵐ w ∂(e.2.2 0).toMeasure.map Prod.fst, HasContactProperty (Dinf w) := ae_fst h6
  rw [show (e.2.2 0).toMeasure.map Prod.fst = noiseLaw S from hmem] at h7
  exact ae_of_ae_map (measurable_noise S).aemeasurable h7

end Con12

/-- **Lemma 12.6** (`lem:contactprop`), contact property and semicontinuity. -/
theorem contact_property (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    (∀ Dinf : Noise d → ExtMetric (Space d), IsLocalLimitMetric K ξ Dinf → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      ∀ᵐ ω ∂P, HasContactProperty (Dinf fun v => S.W v ω)) ∧
    (∀ D : ExtMetric (Space d), IsLocallyRegular D → HasContactProperty D → ∀ w : Space d → ℝ, Continuous w → (∀ x, 0 < w x) →
      HasContactProperty (weylMet D w)) ∧
    ∀ D : ExtMetric (Space d), IsLocallyRegular D → HasContactProperty D → LowerSemicontinuous fun p : Space d × Space d => D p :=
  ⟨fun _ h _ _ _ S => Con12.contact_Dinf hd hξ hq h S, fun _ hD hc _ hw hpos => Con12.weyl_contact hd hD hc hw hpos, fun _ hD hc => Con12.lsc_of_contact hD hc⟩

end NonposCharge.Proofs
