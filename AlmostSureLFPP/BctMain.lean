import AlmostSureLFPP.BctGood
import AlmostSureLFPP.SkelC2
import AlmostSureLFPP.SkelChB
import AlmostSureLFPP.DirWeyl

/-!
# Step B2: contact in the limit

* `core`: B2 for one metric `D` whose contact constant is finite in probability (`Ctc D`); `C₁ = 8 A C_E²`, `A` the constant of `D` at probability `p'/4`; it does not depend on `δ`.
* `main_two : StB2 2`, for every real `q`. `main_c : StB2c d`, every `d ≥ 2`, `q` the charge.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge
open HigherDimLQGMetric (IsNormalizedLGF addConst normLGFLaw)
open StrongConfluence.Tkt
open scoped ENNReal

namespace AlmostSureLFPP.Bct
open AlmostSureLFPP.Skel
variable {d : ℕ}

theorem isClosed_KComp (C : ℝ) : IsClosed (KComp d C) := by
  have h : KComp d C = KLow d C ∩ KUp d C := by ext p; exact ⟨fun h => ⟨fun i x => (h i x).1, fun i x => (h i x).2⟩, fun h i x => ⟨h.1 i x, h.2 i x⟩⟩
  rw [h]; exact (isClosed_KLow C).inter (isClosed_KUp C)

/-- A sequence which comes near a closed set `K` of a compact metrizable space along shrinking neighbourhoods has a limit point in `K`. -/
theorem exists_nbhds {X : Type*} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] {K : Set X} (hK : IsClosed K) :
    ∃ U : ℕ → Set X, (∀ J, IsOpen (U J)) ∧ (∀ J, K ⊆ U J) ∧ Antitone U ∧ ∀ x : ℕ → X, (∀ k, x k ∈ U k) → ∃ (t : ℕ → ℕ) (y : X), StrictMono t ∧ y ∈ K ∧ Tendsto (fun n => x (t n)) atTop (𝓝 y) := by
  let _ : MetricSpace X := metrizableSpaceMetric X
  refine ⟨fun J => Metric.thickening (1 / ((J : ℝ) + 1)) K, fun J => Metric.isOpen_thickening, fun J => Metric.self_subset_thickening (by positivity) K, fun J J' h => Metric.thickening_mono (one_div_le_one_div_of_le (by positivity) (by simpa using h)) K, fun x hx => ?_⟩
  choose z hz hxz using fun k => Metric.mem_thickening_iff.1 (hx k)
  obtain ⟨y, -, t, ht, hy⟩ := isCompact_univ.tendsto_subseq (x := x) fun _ => mem_univ _
  refine ⟨t, y, ht, hK.mem_of_tendsto (b := atTop) (f := fun n => z (t n)) ?_ (Eventually.of_forall fun n => hz _), hy⟩
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_triangle_left (z (t n)) y (x (t n))).trans (add_le_add (hxz _).le le_rfl)) ?_)
  have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ht.tendsto_atTop
  simpa using h1.add (tendsto_iff_dist_tendsto_zero.1 hy)

/-- one realization: near `KComp` along a subsequence gives the setting `Lim` of J19 along a further one -/
theorem exists_lim {ψ C : ℝ} (hψ : 0 < ψ) (hC : 1 ≤ C) {f : ℕ → C(Space d, ℝ)} (hf : IsDir f) {D : LSCMetric (Space d)} (hl : D.toExtMetric.IsLength) (hc : EucCont D.toExtMetric) (hs : ∀ i, LowerSemicontinuous (expWeight ψ (f i) D))
    {φ : ℕ → C(Space d, ℝ)} {t : ℕ → ℕ} {y : ℕ → LSC d × LSC d} (hy : y ∈ KComp d C) (ht : Tendsto (fun n i => (ewLSC ψ (f i) D, pLSC ψ (φ (t n) + f i))) atTop (𝓝 y)) : Lim ψ C f D fun n => φ (t n) := by
  have : T2Space (LSC d) := by
    have := (Appendix.epigraph_topology (Space d × Space d)).2.1
    infer_instance
  refine ⟨hψ, hC, hf, hl, hc, fun i => (y i).2, fun i => ?_, fun i p => ?_⟩
  · exact (continuous_snd.tendsto _).comp ((tendsto_pi_nhds.1 ht) i)
  · have h1 : Tendsto (fun _ : ℕ => ewLSC ψ (f i) D) atTop (𝓝 (y i).1) := (continuous_fst.tendsto _).comp ((tendsto_pi_nhds.1 ht) i)
    have h2 : (y i).1 = ewLSC ψ (f i) D := tendsto_nhds_unique h1 tendsto_const_nhds
    have h3 : (y i).1 p = expWeight ψ (f i) D p := by
      have he : ewLSC ψ (f i) D = ⟨expWeight ψ (f i) D, hs i⟩ := dite_eq_left (hs i)
      rw [h2, he]
    rw [← h3]; exact hy i p

/-- **B2 for one metric.** -/
theorem core (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (hct : Ctc D) {f : ℕ → C(Space d, ℝ)} (hf : IsDir f) {CE p' : ℝ} (hCE : 1 ≤ CE) (hp' : 0 < p') :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ δ : ℝ, 0 < δ → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ φ : ℕ → Ω → C(Space d, ℝ), Near P ψ CE f (fun ω => D (h ω)) φ →
      ∀ᶠ n in atTop, P {ω | ¬ NearPkg (D (h ω)).toExtMetric (pathMet ψ (φ n ω)) C₁ δ} ≤ ENNReal.ofReal p' := by
  set p : ℝ := min p' 1 with hpd
  have hp : 0 < p := lt_min hp' one_pos
  have hp1 : p ≤ 1 := min_le_right _ _
  obtain ⟨A, hA, hgd⟩ := exists_gd hd hD hct (p := p / 4) (by linarith)
  have hCA : A ≤ 8 * A * CE ^ 2 := by nlinarith [one_le_pow₀ hCE (n := 2)]
  refine ⟨8 * A * CE ^ 2, hA.trans hCA, fun δ hδ Ω _ P _ h hh φ hN => ?_⟩
  obtain ⟨W, hW⟩ := exists_cover (d := d) hδ
  let T : ℕ → Set Ω := fun n => {ω | TPart (D (h ω)).toExtMetric (pathMet ψ (φ n ω)) (8 * A * CE ^ 2) δ W}
  suffices hT : ∀ᶠ n in atTop, P (T n)ᶜ ≤ ENNReal.ofReal (p / 2) by
    filter_upwards [hT] with n hn
    have hs : {ω | ¬ NearPkg (D (h ω)).toExtMetric (pathMet ψ (φ n ω)) (8 * A * CE ^ 2) δ} ⊆ {ω | ¬ Gd (D (h ω)).toExtMetric A} ∪ (T n)ᶜ := fun ω hω => by
      by_contra hcon
      simp only [mem_union, mem_ofPred_eq, mem_compl_iff, not_or, not_not] at hcon
      exact hω (nearPkg_of (by linarith) hCA hcon.1.half hcon.2 hW)
    refine (measure_mono hs).trans ((measure_union_le _ _).trans ((add_le_add (hgd P h hh) hn).trans ?_))
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith [min_le_left p' 1])
  by_contra hcon
  have hfr : ∃ᶠ n in atTop, ENNReal.ofReal (p / 2) < P (T n)ᶜ := by simpa only [Filter.Frequently, not_lt] using hcon
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  obtain ⟨U, hUo, hUK, hUa, hU⟩ := exists_nbhds (isClosed_KComp (d := d) CE)
  let pr : ℕ → Ω → ℕ → LSC d × LSC d := fun n ω i => (ewLSC ψ (f i) (D (h ω)), pLSC ψ (φ n ω + f i))
  let B : ℕ → ℕ → Set Ω := fun n J => (T n)ᶜ ∩ {ω | pr n ω ∈ U J}
  have hBa : ∀ n, Antitone (B n) := fun n J J' hJ ω hω => ⟨hω.1, hUa hJ hω.2⟩
  have hcv := Nzr.ae_continuous_val P h hD hh
  have hRD := ae_reg hD P h hh
  have hbad : ∀ J, ∃ᶠ n in atTop, P (B n J)ᶜ ≤ ENNReal.ofReal (1 - 3 * p / 8) := fun J => by
    have h1 := (hN.near (U J) (hUo J) (hUK J)).eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 (show 0 < p / 8 by linarith)))
    refine (hfr.and_eventually (h1.and hN.meas)).mono fun n ⟨h2, h3, h4⟩ => ?_
    have hm : NullMeasurableSet (T n) P := nullMeasurable_tpart (M := fun ω => D (h ω)) (N := fun ω => pM ψ (φ n ω)) ((measurable_metric hD).comp_aemeasurable hh.1.measurable.aemeasurable) ((measurable_pM ψ).comp_aemeasurable h4) hRD
      (Eventually.of_forall fun ω => NonposCharge.Proofs.pathMet_isLocallyRegular ψ (φ n ω)) _ δ W
    have h5 : P (T n) ≤ ENNReal.ofReal (1 - p / 2) := by
      have h6 := prob_compl_eq_one_sub₀ hm.compl
      rw [compl_compl] at h6
      rw [h6, ENNReal.ofReal_sub _ (by linarith), ENNReal.ofReal_one]
      exact tsub_le_tsub_left h2.le 1
    have hs : (B n J)ᶜ ⊆ T n ∪ {ω | pr n ω ∉ U J} := fun ω hω => by
      by_contra hc
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
      exact hω ⟨hc.1, hc.2⟩
    refine (measure_mono hs).trans ((measure_union_le _ _).trans ((add_le_add h5 h3).trans ?_))
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hF := Fat0.compl_le P B _ hBa hbad
  obtain ⟨ω, hω, hG, hl, hc, hw, hfin⟩ : ∃ ω, (∀ J, ∃ᶠ n in atTop, ω ∈ B n J) ∧ Gd (D (h ω)).toExtMetric A ∧ (D (h ω)).toExtMetric.IsLength ∧ Continuous (D (h ω)).toExtMetric.val ∧
      (∀ (g : C(Space d, ℝ)) (x : Space d × Space d), D (HigherDimLQGMetric.addFun (h ω) g) x = expWeight ψ g (D (h ω)) x) ∧ Fin2 (D (h ω)).toExtMetric := by
    by_contra hno
    have hN0 := (((ST.ae_isLength hD P h hh).and hcv).and ((Dir.ae_weyl hD hh).and (ae_fin hd hD P h hh)))
    obtain ⟨Z', hZ1, hZ2⟩ := hN0.exists_mem
    have hs : (univ : Set Ω) ⊆ ({ω | ∀ J, ∃ᶠ n in atTop, ω ∈ B n J}ᶜ ∪ {ω | ¬ Gd (D (h ω)).toExtMetric A}) ∪ Z'ᶜ := fun ω _ => by
      by_contra hc
      rw [mem_union, mem_union, not_or, not_or] at hc
      have h1 := hZ2 ω (not_not.1 hc.2)
      exact hno ⟨ω, not_not.1 hc.1.1, not_not.1 hc.1.2, h1.1.1, h1.1.2, h1.2.1, h1.2.2⟩
    have h1 := (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add hF (hgd P h hh))) (mem_ae_iff.1 hZ1).le))
    rw [measure_univ, add_zero, ← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by linarith)] at h1
    linarith
  obtain ⟨s, hs, hsB⟩ := Fat0.exists_subseq hBa hω
  obtain ⟨t, y, ht, hy, hlim⟩ := hU (fun k => pr (s k) ω) fun k => (hsB k k le_rfl).2
  have hL : Lim ψ CE f (D (h ω)) fun n => φ (s (t n)) ω := exists_lim (φ := fun n => φ n ω) (t := fun n => s (t n)) (psi_pos hD) hCE hf hl (eucCont_of hc)
    (fun i => by rw [← funext (hw (f i))]; exact (D _).2.2) hy hlim
  obtain ⟨n, hn⟩ := (tpart_ev hd hL hA hG hfin.fin' hδ W).exists
  exact (hsB (t n) 0 (Nat.zero_le _)).1 hn

/-! ### The theorem -/

theorem ctc_plane {ψ : ℝ} (hψ : 0 < ψ) {q : ℝ} {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : SupercriticalLQGUniqueness.IsStrongLQGMetric ⟨ψ, hψ⟩ q D) : Ctc (ofPlane D) := by
  obtain ⟨ρ⟩ := StrongConfluence.Pin.nonempty_pin 2
  have H := HigherDimLQGMetric.normLGFLaw_spec 2 le_rfl
  have := H.1
  have hh : IsNormalizedLGF (fun g : Distribution 2 => g) (normLGFLaw 2) := H.2.1
  have hE := StrongConfluence.Plane.isExponentialMetric_carry StrongConfluence.Plane.measurePreserving_toSpace (Shl.exp_plane hD (StrongConfluence.Plane.pushPin StrongConfluence.Plane.measurePreserving_toSpace_symm ρ))
  rw [← Shl.ofPlane_eq_carry] at hE
  refine ctc_of_exp le_rfl hψ hE ?_
  filter_upwards [StrongConfluence.Plane.ae_const hD (normLGFLaw 2) (ST.isGFFPlusCont_toPlane hh)] with g hω c x y
  have h1 := hω c (planeIso.symm x) (planeIso.symm y)
  rw [← Slf.toPlane_addConst] at h1
  exact h1

theorem ctc_higher (hd : 3 ≤ d) (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hD : AllChargeCovariance.IsStrongMetric ψ (AllChargeCovariance.setCharge K ψ) D) : Ctc D := by
  obtain ⟨ρ⟩ := StrongConfluence.Pin.nonempty_pin d
  have H := HigherDimLQGMetric.normLGFLaw_spec d (by omega)
  have := H.1
  have hh : IsNormalizedLGF (fun g : Distribution d => g) (normLGFLaw d) := H.2.1
  exact ctc_of_exp (by omega) hψ (StrongConfluence.Can.isExponentialMetric hd K hψ hD ρ) (hD.strong.addConst (normLGFLaw d) (fun g => g) (ST.isLGFPlusCont_of_normalized hh))

/-- **B2 for `d = 2`**, every real `q`. -/
theorem main_two : Skel.StB2 2 := by
  intro hd ψ q D hD f hf CE p' hCE hp'
  refine core hd hD ?_ hf hCE hp'
  cases hD with
  | higher _ h3 => omega
  | plane hψ hD => exact ctc_plane hψ hD

/-- **B2 at the charge**, every `d ≥ 2`, every sign. -/
theorem main_c (d : ℕ) : Skel.StB2c d := by
  intro hd ψ q D hc hD f hf CE p' hCE hp'
  rcases hc with ⟨h3, hc⟩ | ⟨rfl, -⟩
  · refine core hd hD ?_ hf hCE hp'
    obtain ⟨K⟩ := Nzr.nonempty_noiseKernel (d := d) (by omega)
    cases hD with
    | plane _ _ => omega
    | higher hψ _ hD => exact ctc_higher h3 K hψ (hc K ▸ hD)
  · exact main_two hd ψ q D hD f hf CE p' hCE hp'

end AlmostSureLFPP.Bct
