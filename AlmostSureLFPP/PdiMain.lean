import AlmostSureLFPP.PdiHigh
import AlmostSureLFPP.PdiMeso
import AlmostSureLFPP.PdiWin
import AlmostSureLFPP.PdiUpper
import AlmostSureLFPP.PdhTwo
import AlmostSureLFPP.DirMain
import AlmostSureLFPP.SqcMain

/-!
# Step D3, part 6: the assembly

`main_of : … → Skel.StD3 d` from `StB1F 2`, `StB3 2`, `StB6 2`, `StB6r 2` (only used for `d = 2`).
* `lower`: `D(0,e₁;B_u) ≤ liminf T_n(0,e₁;B₂)` for `u > 2` (J19b); with `Pdh.ae_cont_two` also for `u = 2`.
* `prob_upper`: `P(T_n(0,e₁;B₂) > D(0,e₁;B₂) + η) → 0`, from `upper` and J16.
* `conv_of`: the two bounds give almost sure convergence along a subsequence.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP (e₁)
open HigherDimLQGMetric (IsNormalizedLGF)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Pdi

/-! ### One realization: the lower bound -/

theorem lower {ψ : ℝ} {f : ℕ → C(Space 2, ℝ)} {D : LSCMetric (Space 2)} {φ : ℕ → C(Space 2, ℝ)} (h : Lim ψ 1 f D φ) {u : ℝ} (hu : 2 < u) :
    Pdh.G D.toExtMetric u (e₁ 2) ≤ liminf (fun n => Pdh.G (pathMet ψ (φ n)) 2 (e₁ 2)) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  obtain ⟨s, hs, hsc⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hc)
  choose P a b hP h0 h1 hU hl using fun n => Jon.exists_curve (hsc n)
  have hS : obox (0 : Space 2) 2 ⊆ cbox 0 2 := fun x hx => (NonposCharge.Proofs.mem_cbox_zero_iff two_pos.le).2 ((Pdh.mem_obox two_pos).1 hx).le
  have hS' : cbox (0 : Space 2) 2 ⊆ obox 0 u := fun x hx => (Pdh.mem_obox (by linarith)).2 (((NonposCharge.Proofs.mem_cbox_zero_iff two_pos.le).1 hx).trans_lt hu)
  obtain ⟨t, Q, a', b', -, hQ, hQl, ha, hb, -⟩ := Loc.main_b 2 le_rfl ψ 1 f D (fun n => φ (s n)) (Lcz.sub h hs.tendsto_atTop) (cbox 0 2) (HigherDimLQGMetric.DGZ.isCompact_cbox 0 2) P a b (fun _ => c.toReal) c.toReal tendsto_const_nhds
    fun n => ⟨⟨hP n, ((hl n).trans_le le_top).ne, fun x hx => hS (hU n (mem_image_of_mem _ hx))⟩, by rw [ENNReal.ofReal_toReal hc']; exact (hl n).le⟩
  rw [one_mul, ENNReal.ofReal_toReal hc'] at hQl
  simp only [h0] at ha
  simp only [h1] at hb
  have e0 : Q a' = 0 := tendsto_nhds_unique ha tendsto_const_nhds
  have e1 : Q b' = e₁ 2 := tendsto_nhds_unique hb tendsto_const_nhds
  have h2 := NonposCharge.Proofs.intDist_le_len hQ.curve (hQ.mapsTo.mono_right hS')
  rw [e0, e1] at h2
  exact h2.trans hQl

/-! ### Convergence from the two bounds -/

theorem conv_of {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞} (hlow : ∀ᵐ ω ∂P, Z ω ≤ liminf (fun n => Y n ω) atTop)
    (hup : ∀ η ζ : ℝ, 0 < η → 0 < ζ → ∀ᶠ n in atTop, P {ω | Z ω + ENNReal.ofReal η < Y n ω} ≤ ENNReal.ofReal ζ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂P, Tendsto (fun n => Y (s n) ω) atTop (𝓝 (Z ω)) := by
  have hp : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ k := fun k => by positivity
  obtain ⟨s, hs, hsP⟩ := extraction_forall_of_eventually fun k => hup ((1 / 2) ^ k) ((1 / 2) ^ k) (hp k) (hp k)
  refine ⟨s, hs, ?_⟩
  have hsum : ∑' k, P {ω | Z ω + ENNReal.ofReal ((1 / 2) ^ k) < Y (s k) ω} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hsP)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (hp k).le) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  filter_upwards [hlow, ae_eventually_notMem hsum] with ω h1 h2
  refine tendsto_of_le_liminf_of_limsup_le (h1.trans ?_) ?_
  · exact liminf_le_liminf_of_le (f := map s atTop) (g := atTop) (u := fun n => Y n ω) hs.tendsto_atTop
  · have h3 : Tendsto (fun k : ℕ => Z ω + ENNReal.ofReal ((1 / 2) ^ k)) atTop (𝓝 (Z ω + 0)) := by
      refine tendsto_const_nhds.add ?_
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [add_zero] at h3
    refine (limsup_le_limsup ?_).trans h3.limsup_eq.le
    filter_upwards [h2] with k hk
    exact not_lt.1 hk

/-! ### The probability of the upper bound -/

section
variable {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution 2} {ϱ : Mollifier 2} {m : Scale → ℝ}

theorem G_eq (hψ : 0 < ψ) (hm : ∀ ε, 0 < m ε) (ε : Scale) (g : Distribution 2) :
    ENNReal.ofReal (m ε)⁻¹ * pointPair (weightedDistanceIn ψ (mollifiedField ϱ ε g)) = Pdh.G (TT ψ ϱ m ε g) 2 (e₁ 2) := by
  obtain ⟨h1, h2⟩ := Pdh.mem_box one_lt_two
  have h3 : Real.exp (ψ * -(Real.log (m ε) / ψ)) = (m ε)⁻¹ := by rw [mul_neg, mul_div_cancel₀ _ hψ.ne', Real.exp_neg, Real.exp_log (hm ε)]
  have h4 := PositiveQMetric.Bridges.weightedDistanceIn_add_const ψ (mollifiedField ϱ ε g).continuous (-(Real.log (m ε) / ψ)) (obox 0 2) 0 (e₁ 2)
  rw [h3] at h4
  refine h4.symm.trans ?_
  exact (S04.weightedDistanceIn_eq_euclidean_weightedDistOn ψ (nfld ψ (m ε) (mollifiedField ϱ ε g)) (Nzr.isOpen_obox 0 2) 0 (e₁ 2)).trans (NonposCharge.Proofs.intDist_pathMet ψ _ h1 h2).symm

omit [IsProbabilityMeasure P] in
theorem measurable_G (hψ : 0 < ψ) (hq0 : 0 < q) (hm : ∀ ε, 0 < m ε) (hh : IsNormalizedLGF h P) (ε : Scale) : Measurable fun ω => Pdh.G (TT ψ ϱ m ε (h ω)) 2 (e₁ 2) := by
  simp only [← G_eq (ϱ := ϱ) hψ hm]
  have hN : IsNormalizer (d := 2) q pointPair := .point hq0
  exact (((Nzr.measurable_normalizer hN ψ).comp (measurable_mollifiedField ϱ ε)).comp hh.1.measurable).const_mul _

theorem rpow_dpt (ε : Scale) : ε.1 ^ (1 / 500 : ℝ) = (2 : ℝ) ^ (-(dpt ε / 500)) := by
  conv_lhs => rw [← Real.rpow_logb two_pos (by norm_num) ε.2]
  rw [← Real.rpow_mul two_pos.le, dpt]
  congr 1; ring

theorem Ev.mono {T F : ExtMetric (Space 2)} {C C₀ v : ℝ} {m₀ J J' : ℕ} (H : Ev T F C C₀ m₀ J' v) (hJ : J ≤ J') : Ev T F C C₀ m₀ J v :=
  ⟨H.win, H.part, fun z hz => (H.meso z hz).trans (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (by have : (J : ℝ) ≤ J' := Nat.cast_le.2 hJ; linarith)))⟩

/-- the good events have probability near one -/
theorem good (h1 : StB1F 2) (h3 : StB3 2) (h6 : StB6 2) (h6r : StB6r 2) (hψ : ψ ∈ Ioi (0 : ℝ)) (hq : SupercriticalLQGUniqueness.IsLFPPExponent ⟨ψ, hψ⟩ q) (hq0 : 0 < q) (hD : IsLQGMetric ψ q D) (hh : IsNormalizedLGF h P)
    (hm : ∀ ε, 0 < m ε) (H : ConvP P ψ m (fun ε ω => mollifiedField ϱ ε (h ω)) (fun ω => D (h ω))) :
    ∃ C C₀ : ℝ, 0 ≤ C ∧ 0 ≤ C₀ ∧ ∀ ζ : ℝ, 0 < ζ → ∃ m₀ : ℕ, ∀ J : ℕ, ∀ᶠ ε in Assembly.smallScales, P {ω | ¬ Ev (TT ψ ϱ m ε (h ω)) (D (h ω)).toExtMetric C C₀ m₀ J (dpt ε)} ≤ ENNReal.ofReal ζ := by
  obtain ⟨C, C₀, hC, hC₀, h4⟩ := events h1 h3 h6 h6r hψ hD hh ϱ hm H
  refine ⟨C, C₀, hC, hC₀, fun ζ hζ => ?_⟩
  have hζ3 : 0 < ζ / 3 := by positivity
  obtain ⟨m₀, h5⟩ := h4 (ζ / 3) hζ3
  refine ⟨m₀, fun J => ?_⟩
  have hw : (1 / 2 : ℝ) • e₁ 2 ∈ obox (0 : Space 2) 1 := (Pdh.mem_obox one_pos).2 (by rw [Pdh.nrm_smul (by norm_num), Pdh.nrm_e1]; norm_num)
  have hw0 : (1 / 2 : ℝ) • e₁ 2 ≠ 0 := smul_ne_zero (by norm_num) (HigherDimLFPP.e₁_ne_zero (by norm_num))
  have h6 := fun z => meso hψ hq hq0 hD hh ϱ hm H (β := 1 / 500) (by norm_num) (by norm_num) hw hw0 z (η := 1 / ((J : ℝ) + 1)) (by positivity) hζ3
  filter_upwards [h5, h6 0, h6 (e₁ 2)] with ε e1 e2 e3
  rw [rpow_dpt] at e2 e3
  refine (measure_mono (t := _ ∪ (_ ∪ _)) fun ω hω => ?_).trans ((measure_union_le _ _).trans ((add_le_add e1 ((measure_union_le _ _).trans (add_le_add e2 e3))).trans ?_))
  · by_contra hno
    simp only [mem_union, not_or] at hno
    obtain ⟨n1, n2, n3⟩ := hno
    have n1' := not_not.1 n1
    refine hω ⟨n1'.1, n1'.2, ?_⟩
    rintro z (rfl | rfl)
    · exact not_lt.1 n2
    · exact not_lt.1 n3
  · rw [← ENNReal.ofReal_add hζ3.le hζ3.le, ← ENNReal.ofReal_add hζ3.le (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

theorem prob_upper (h1 : StB1F 2) (h3 : StB3 2) (h6 : StB6 2) (h6r : StB6r 2) (hψ : ψ ∈ Ioi (0 : ℝ)) (hq : SupercriticalLQGUniqueness.IsLFPPExponent ⟨ψ, hψ⟩ q) (hq0 : 0 < q) (hD : IsLQGMetric ψ q D) (hh : IsNormalizedLGF h P)
    (hm : ∀ ε, 0 < m ε) (H : ConvP P ψ m (fun ε ω => mollifiedField ϱ ε (h ω)) (fun ω => D (h ω))) {ε : ℕ → Scale} (hε : Tendsto ε atTop Assembly.smallScales) {f : ℕ → C(Space 2, ℝ)}
    (hL : ∀ᵐ ω ∂P, Lim ψ 1 f (D (h ω)) fun n => nfld ψ (m (ε n)) (mollifiedField ϱ (ε n) (h ω))) (hZ : ∀ᵐ ω ∂P, Pdh.G (D (h ω)).toExtMetric 2 (e₁ 2) ≠ ∞) (hZm : AEMeasurable (fun ω => Pdh.G (D (h ω)).toExtMetric 2 (e₁ 2)) P)
    (η ζ : ℝ) (hη : 0 < η) (hζ : 0 < ζ) : ∀ᶠ n in atTop, P {ω | Pdh.G (D (h ω)).toExtMetric 2 (e₁ 2) + ENNReal.ofReal η < Pdh.G (TT ψ ϱ m (ε n) (h ω)) 2 (e₁ 2)} ≤ ENNReal.ofReal ζ := by
  by_contra hcon
  obtain ⟨t, ht, hS⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  set S : ℕ → Set Ω := fun n => {ω | Pdh.G (D (h ω)).toExtMetric 2 (e₁ 2) + ENNReal.ofReal η < Pdh.G (TT ψ ϱ m (ε n) (h ω)) 2 (e₁ 2)} with hSd
  have hS' : ∀ n, ENNReal.ofReal ζ < P (S (t n)) := fun n => not_le.1 (hS n)
  have hSm : ∀ n, NullMeasurableSet (S n) P := fun n => nullMeasurableSet_lt (hZm.add_const _) (measurable_G hψ hq0 hm hh (ε n)).aemeasurable
  obtain ⟨C, C₀, hC, hC₀, h4⟩ := good h1 h3 h6 h6r hψ hq hq0 hD hh hm H
  obtain ⟨m₀, h5⟩ := h4 (ζ / 2) (half_pos hζ)
  have hεt := hε.comp ht.tendsto_atTop
  let A : ℕ → ℕ → Set Ω := fun n J => S (t n) ∩ {ω | Ev (TT ψ ϱ m (ε (t n)) (h ω)) (D (h ω)).toExtMetric C C₀ m₀ J (dpt (ε (t n)))}
  have hζ1 : ENNReal.ofReal ζ ≤ 1 := (hS' 0).le.trans prob_le_one
  have hr : 1 - ENNReal.ofReal ζ + ENNReal.ofReal (ζ / 2) < 1 := by
    refine (ENNReal.add_lt_add_left (ENNReal.sub_ne_top ENNReal.one_ne_top) ((ENNReal.ofReal_lt_ofReal_iff hζ).2 (half_lt_self hζ))).trans_eq ?_
    exact tsub_add_cancel_of_le hζ1
  have h7 := Fat0.main P A (1 - ENNReal.ofReal ζ + ENNReal.ofReal (ζ / 2)) (fun n J J' hJ ω hω => ⟨hω.1, hω.2.mono hJ⟩) fun J => by
    filter_upwards [hεt.eventually (h5 J)] with n hn
    refine (measure_mono (t := (S (t n))ᶜ ∪ _) fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add ?_ hn))
    · by_cases hs : ω ∈ S (t n)
      · exact Or.inr fun he => hω ⟨hs, he⟩
      · exact Or.inl hs
    · rw [prob_compl_eq_one_sub₀ (hSm _)]
      exact tsub_le_tsub_left (hS' n).le _
  have h8 : ∃ ω, ω ∈ {ω | ∀ J : ℕ, ∃ᶠ n in atTop, ω ∈ A n J} ∧ (Lim ψ 1 f (D (h ω)) fun n => nfld ψ (m (ε n)) (mollifiedField ϱ (ε n) (h ω))) ∧ Pdh.G (D (h ω)).toExtMetric 2 (e₁ 2) ≠ ∞ := by
    by_contra hno
    push Not at hno
    have h9 : (univ : Set Ω) ⊆ {ω | ¬ ((Lim ψ 1 f (D (h ω)) fun n => nfld ψ (m (ε n)) (mollifiedField ϱ (ε n) (h ω))) ∧ Pdh.G (D (h ω)).toExtMetric 2 (e₁ 2) ≠ ∞)} ∪ {ω | ∀ J : ℕ, ∃ᶠ n in atTop, ω ∈ A n J}ᶜ := fun ω _ => by
      by_cases hω : ω ∈ {ω | ∀ J : ℕ, ∃ᶠ n in atTop, ω ∈ A n J}
      · exact Or.inl fun hx => hx.2 (hno ω hω hx.1)
      · exact Or.inr hω
    have h10 := (measure_mono (μ := P) h9).trans (measure_union_le _ _)
    rw [measure_univ, ae_iff.1 (hL.and hZ), zero_add] at h10
    exact (h10.trans (h7)).not_gt hr
  obtain ⟨ω, k1, k2, k3⟩ := h8
  obtain ⟨J, hJ⟩ := upper (Lcz.sub k2 ht.tendsto_atTop) k3 hC hC₀ m₀ (tendsto_dpt.comp hεt) hη
  obtain ⟨n, hn, hn'⟩ := ((k1 J).and_eventually hJ).exists
  exact (hn' hn.2).not_gt hn.1

/-- **D3 for `d = 2`** -/
theorem plane (h1 : StB1F 2) (h3 : StB3 2) (h6 : StB6 2) (h6r : StB6r 2) (hψ : ψ ∈ Ioi (0 : ℝ)) (hq : SupercriticalLQGUniqueness.IsLFPPExponent ⟨ψ, hψ⟩ q) (hq0 : 0 < q) (hD : IsLQGMetric ψ q D) (hh : IsNormalizedLGF h P)
    (hm : ∀ ε, 0 < m ε) (H : ConvP P ψ m (fun ε ω => mollifiedField ϱ ε (h ω)) (fun ω => D (h ω))) : NConv P ψ m (fun ε ω => mollifiedField ϱ ε (h ω)) (fun ω => D (h ω)) pointPair := by
  intro ε hε
  obtain ⟨f, hf⟩ := Dir.main_g 2 le_rfl none
  obtain ⟨ρ₀, hρ₀⟩ := AlmostSureLFPP.Skel.exists_support ϱ
  obtain ⟨s, hs, H₁⟩ := (Dir.main 2 le_rfl none f hf ψ q D hD P (.field h hh) rfl (some ϱ) ρ₀ hρ₀ m hm).1 H ε hε
  have hL := Sqc.ae_lim hD hf.dir P h hh (φ := fun n ω => nfld ψ (m (ε (s n))) (mollifiedField ϱ (ε (s n)) (h ω))) H₁
  have hG : (∀ᵐ ω ∂P, Pdh.G (D (h ω)).toExtMetric 2 (e₁ 2) ≠ ∞) ∧ AEMeasurable (fun ω => Pdh.G (D (h ω)).toExtMetric 2 (e₁ 2)) P ∧ ∀ᵐ ω ∂P, Pdh.upB (D (h ω)).toExtMetric 2 (e₁ 2) ≤ Pdh.loA (D (h ω)).toExtMetric 2 (e₁ 2) := by
    cases hD with
    | higher _ hd _ => omega
    | @plane hψ' E hE => exact ⟨(Pdh.ae_G_lt_top hq hE one_lt_two hh).mono fun ω hω => hω.ne, Pdh.aemeas_G hE one_lt_two hh, Pdh.ae_cont_two hq hE hh⟩
  have hεs := hε.comp hs.tendsto_atTop
  obtain ⟨v, hv, H₂⟩ := conv_of (P := P) (Y := fun n ω => Pdh.G (TT ψ ϱ m (ε (s n)) (h ω)) 2 (e₁ 2)) (Z := fun ω => Pdh.G (D (h ω)).toExtMetric 2 (e₁ 2))
    (by
      filter_upwards [hL, hG.2.2] with ω k1 k2
      exact ((le_iInf₂ fun r hr => Pdh.G_anti _ _ hr.1 hr.2.le).trans k2).trans (iSup₂_le fun u hu => lower k1 hu))
    (prob_upper h1 h3 h6 h6r hψ hq hq0 hD hh hm H hεs hL hG.1 hG.2.1)
  refine ⟨s ∘ v, hs.comp hv, H₂.mono fun ω hω => ?_⟩
  simp only [G_eq hψ hm]
  exact hω

end

/-- **Step D3, compact convolution, every `d ≥ 2`**, from B1 (field model), B3, B6, B6r (used for `d = 2` only) -/
theorem main_of (d : ℕ) (h1 : Skel.StB1F 2) (h3 : Skel.StB3 2) (h6 : Skel.StB6 2) (h6r : Skel.StB6r 2) : Skel.StD3 d := by
  intro hd ψ q D hch hq hD Ω _ P _ h hh ϱ m hm H
  rcases hd.eq_or_lt with rfl | hd3
  · rcases hch with ⟨h0, -⟩ | ⟨-, hψ, hqe⟩
    · omega
    · exact plane h1 h3 h6 h6r hψ hqe hq hD hh hm H
  · exact high hd3 hch hq hD P h hh ϱ m hm H

end AlmostSureLFPP.Pdi
