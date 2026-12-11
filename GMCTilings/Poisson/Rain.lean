import GMCTilings.Poisson.Kernel

/-!
# Poisson rain, Poisson processes given a random intensity, pair counts

* `rainSlice m W`: the points of height in `[0, m]` of a configuration on `X × ℝ`, projected to `X`. If `W` is Poisson with intensity
  `M ⊗ Leb`, then `rainSlice m W` is Poisson with intensity `m M`, and the slices are increasing in `m` (T7 Lemma 7.9, first sentence).
* `isCoxGiven_compProd`, `isCoxGiven_rain`: `IsCoxGiven` on the product space `Ω × Config`, with the base law as marginal. The second one
  gives one family of processes for all intensities at once, as the non-vacuity statement `exists_isCoxGiven` of ARCHITECTURE §3.3 asks.
* `IsCoxGiven.ae_of_forall`: an event of full probability for every intensity has full probability.
* `IsPoissonLaw.measure_pair_le`: the pair count of T7's Lemma 7.9(a), by the two-point Mecke formula and Markov's inequality.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace GMCTilings.Poisson

variable {X : Type*} [MeasurableSpace X]

/-! ### The rain -/

/-- The intensity `M ⊗ Leb` of the rain. -/
noncomputable def rainIntensity (M : Measure X) : Measure (X × ℝ) := M.prod volume

/-- The points of height in `[0, m]`, projected to `X`. -/
noncomputable def rainSlice (m : ℝ) (W : Config (X × ℝ)) : Config X := (W.restrict (univ ×ˢ Icc 0 m)).map Prod.fst

lemma measurableSet_rainStrip (m : ℝ) : MeasurableSet (univ ×ˢ Icc 0 m : Set (X × ℝ)) :=
  MeasurableSet.univ.prod measurableSet_Icc

lemma measurable_rainSlice (m : ℝ) : Measurable (rainSlice (X := X) m) :=
  (measurable_config_map measurable_fst).comp (measurable_config_restrict (measurableSet_rainStrip m))

lemma rainSlice_apply (m : ℝ) (W : Config (X × ℝ)) {A : Set X} (hA : MeasurableSet A) :
    rainSlice m W A = W (A ×ˢ Icc 0 m) := by
  rw [rainSlice, Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]
  congr 1
  ext p
  simp

/-- The slices are increasing. -/
lemma rainSlice_mono {m m' : ℝ} (h : m ≤ m') (W : Config (X × ℝ)) : rainSlice m W ≤ rainSlice m' W := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [rainSlice_apply m W hA, rainSlice_apply m' W hA]
  exact measure_mono (prod_mono subset_rfl (Icc_subset_Icc_right h))

lemma rainIntensity_slice (M : Measure X) [SFinite M] (m : ℝ) :
    ((rainIntensity M).restrict (univ ×ˢ Icc 0 m)).map Prod.fst = ENNReal.ofReal m • M := by
  rw [rainIntensity, ← Measure.prod_restrict, Measure.restrict_univ, Measure.map_fst_prod]
  simp

/-- **The slices of the rain are Poisson.** -/
theorem _root_.GMCTilings.IsPoissonLaw.rainSlice {M : Measure X} [SFinite M] {L : Measure (Config (X × ℝ))}
    (h : IsPoissonLaw (rainIntensity M) L) (m : ℝ) :
    IsPoissonLaw (ENNReal.ofReal m • M) (L.map (rainSlice m)) := by
  have h1 := (h.restrict (measurableSet_rainStrip (X := X) m)).map (measurable_fst (α := X) (β := ℝ))
  rw [rainIntensity_slice, Measure.map_map (measurable_config_map measurable_fst)
    (measurable_config_restrict (measurableSet_rainStrip m))] at h1
  exact h1

lemma sigmaFinite_ofReal_smul (M : Measure X) [SigmaFinite M] (m : ℝ) : SigmaFinite (ENNReal.ofReal m • M) := by
  have : ENNReal.ofReal m • M = (Real.toNNReal m) • M := by
    ext s _
    rfl
  rw [this]
  infer_instance

instance sigmaFinite_rainIntensity (M : Measure X) [SigmaFinite M] : SigmaFinite (rainIntensity M) := by
  unfold rainIntensity
  infer_instance

/-- The Poisson law of a slice of the rain, through `pppLaw`. -/
theorem map_rainSlice_pppLaw (M : Measure X) [SigmaFinite M] (m : ℝ) :
    (pppLaw (rainIntensity M)).map (rainSlice m) = pppLaw (ENNReal.ofReal m • M) := by
  have := sigmaFinite_ofReal_smul M m
  exact ((isPoissonLaw_pppLaw (rainIntensity M)).rainSlice m).unique (isPoissonLaw_pppLaw _)

/-! ### Poisson processes given a random intensity -/

section Cox

variable {F : Type*} [MeasurableSpace F] {I : F → Measure X}

/-- An event of full probability for every intensity has full probability under a Cox process. -/
theorem _root_.GMCTilings.IsCoxGiven.ae_of_forall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → F} {N : Ω → Config X}
    (hC : IsCoxGiven h N I P) {B : Set (Config X)} (hB : MeasurableSet B) (hnull : ∀ f, pppLaw (I f) Bᶜ = 0) :
    ∀ᵐ ω ∂P, N ω ∈ B := by
  have h1 := hC.joint univ Bᶜ MeasurableSet.univ hB.compl
  simp only [hnull, lintegral_zero, preimage_univ, univ_inter] at h1
  have h2 : ∀ᵐ ω ∂P, ω ∉ N ⁻¹' Bᶜ := measure_eq_zero_iff_ae_notMem.1 h1
  filter_upwards [h2] with ω hω
  simpa using hω

/-- Cox processes on the product space. -/
theorem isCoxGiven_compProd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] {h : Ω → F} (hh : Measurable h)
    (hI : Measurable I) (hσ : ∀ f, SigmaFinite (I f)) :
    IsCoxGiven (h ∘ Prod.fst) Prod.snd I (P ⊗ₘ (pppKernel hI hσ).comap h hh) where
  measurable := measurable_snd
  joint := fun A B hA hB => by
    have hset : (h ∘ Prod.fst) ⁻¹' A ∩ Prod.snd ⁻¹' B = (h ⁻¹' A) ×ˢ B := by
      ext ω
      simp
    rw [hset, Measure.compProd_apply_prod (hh hA) hB]
    have hfst : (P ⊗ₘ (pppKernel hI hσ).comap h hh).map Prod.fst = P := Measure.fst_compProd _ _
    have hg : Measurable fun ω : Ω => pppLaw (I (h ω)) B := (measurable_pppLaw_apply hB hI hσ).comp hh
    have hset₂ : ((h ∘ Prod.fst) ⁻¹' A : Set (Ω × Config X)) = Prod.fst ⁻¹' (h ⁻¹' A) := rfl
    have h3 := setLIntegral_map (μ := P ⊗ₘ (pppKernel hI hσ).comap h hh) (hh hA) hg measurable_fst
    rw [hfst] at h3
    rw [hset₂]
    exact h3

/-- The rain intensity is measurable in the intensity. -/
lemma measurable_rainIntensity (hI : Measurable I) : Measurable fun f => rainIntensity (I f) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [rainIntensity, Measure.prod_apply hs]
  exact (Measure.measurable_lintegral (measurable_measure_prodMk_left hs)).comp hI

/-- **One Poisson rain given a random intensity, all heights at once.** On `Ω × Config (X × ℝ)`, the slice at height `m` is a Cox process with
intensity `m • I`, for every `m`. -/
theorem isCoxGiven_rain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] {h : Ω → F} (hh : Measurable h)
    (hI : Measurable I) (hσ : ∀ f, SigmaFinite (I f)) (m : ℝ) :
    IsCoxGiven (h ∘ Prod.fst) (fun ω : Ω × Config (X × ℝ) => rainSlice m ω.2) (fun f => ENNReal.ofReal m • I f)
      (P ⊗ₘ (pppKernel (measurable_rainIntensity hI) fun f => (have := hσ f; sigmaFinite_rainIntensity (I f))).comap h hh) := by
  have hσ' : ∀ f, SigmaFinite (rainIntensity (I f)) := fun f => (have := hσ f; sigmaFinite_rainIntensity (I f))
  have hC := isCoxGiven_compProd P hh (measurable_rainIntensity hI) hσ'
  refine ⟨(measurable_rainSlice m).comp measurable_snd, fun A B hA hB => ?_⟩
  have h1 := hC.joint A (rainSlice m ⁻¹' B) hA (measurable_rainSlice m hB)
  have hset : (h ∘ Prod.fst) ⁻¹' A ∩ (fun ω : Ω × Config (X × ℝ) => rainSlice m ω.2) ⁻¹' B =
      (h ∘ Prod.fst) ⁻¹' A ∩ Prod.snd ⁻¹' (rainSlice m ⁻¹' B) := rfl
  rw [hset, h1]
  refine lintegral_congr fun ω => ?_
  have := hσ (h ω.1)
  show pppLaw (rainIntensity (I (h ω.1))) (rainSlice m ⁻¹' B) = pppLaw (ENNReal.ofReal m • I (h ω.1)) B
  rw [← map_rainSlice_pppLaw (I (h ω.1)) m, Measure.map_apply (measurable_rainSlice m) hB]

end Cox

/-! ### Pair counts -/

/-- **Pair counts** (T7's two-point bound): the probability that a set of finite mass has two distinct atoms in a measurable relation is at most
the `M ⊗ M` mass of the relation off the diagonal. -/
theorem _root_.GMCTilings.IsPoissonLaw.measure_pair_le [MeasurableSpace.CountablyGenerated X] [MeasurableSpace.SeparatesPoints X]
    {M : Measure X} {L : Measure (Config X)} (h : IsPoissonLaw M L) {A : Set X} (hA : MeasurableSet A) (hfin : M A ≠ ⊤)
    (hD : MeasurableSet (diagonal X)) {R : Set (X × X)} (hR : MeasurableSet R) :
    L {N | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ (x, y) ∈ R ∧ N {x} ≠ 0 ∧ N {y} ≠ 0} ≤
      ∫⁻ x in A, ∫⁻ y in A, (R \ diagonal X).indicator 1 (x, y) ∂M ∂M := by
  have hF : IsFiniteMeasure (M.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have hlaw := (h.restrict hA).eq_finiteLaw
  have hs : ∀ x : X, MeasurableSet ({x} : Set X) := fun x => by
    have : Prod.mk x ⁻¹' diagonal X = {x} := by
      ext y
      simp [eq_comm]
    rw [← this]
    exact measurable_prodMk_left hD
  have hT : MeasurableSet (R \ diagonal X) := hR.diff hD
  let g : X × X → ℝ≥0∞ := (R \ diagonal X).indicator 1
  have hg : Measurable g := measurable_one.indicator hT
  let F : X → X → Config X → ℝ≥0∞ := fun x y _ => g (x, y)
  have hFm : Measurable fun p : X × X × Config X => F p.1 p.2.1 p.2.2 :=
    hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hFd : ∀ x N, F x x N = 0 := fun x N => indicator_of_notMem (fun hm => hm.2 rfl) _
  have hmecke := lintegral_mecke_two (M.restrict A) hFm hFd
  simp only [F, lintegral_const, measure_univ, mul_one] at hmecke
  -- the double integral of the restricted configuration, as a measurable function
  let G : Config X → ℝ≥0∞ := fun N => ∫⁻ x, ∫⁻ y, g (x, y) ∂finPart N ∂finPart N
  have hGin : Measurable fun p : X × Config X => ∫⁻ y, g (p.1, y) ∂finPart p.2 :=
    measurable_lintegral_finPart_param (F := fun x y _ => g (x, y)) hFm
  have hG : Measurable G := measurable_lintegral_finPart hGin
  have hGint : ∫⁻ N, G N ∂finiteLaw (M.restrict A) = ∫⁻ x in A, ∫⁻ y in A, g (x, y) ∂M ∂M := by
    rw [← hmecke]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_finiteLaw_univ_ne_top (M.restrict A)] with N hN
    simp only [G, finPart_of_ne_top hN]
  have hmeasure : L ((fun N => (N.restrict A : Config X)) ⁻¹' {N | 1 ≤ G N}) ≤ ∫⁻ x in A, ∫⁻ y in A, g (x, y) ∂M ∂M := by
    have hmr := measurable_config_restrict (X := X) hA
    rw [← Measure.map_apply hmr (show MeasurableSet {N | 1 ≤ G N} from hG measurableSet_Ici), hlaw, ← hGint]
    have := mul_meas_ge_le_lintegral (μ := finiteLaw (M.restrict A)) hG 1
    simpa using this
  have hgood := h.ae_restrict_isPointMeasure hA hfin
  have hsub : ∀ᵐ N ∂L, (∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ (x, y) ∈ R ∧ N {x} ≠ 0 ∧ N {y} ≠ 0) → 1 ≤ G (N.restrict A) := by
    filter_upwards [hgood] with N hN
    rintro ⟨x, hxA, y, hyA, hxy, hR', hxN, hyN⟩
    obtain ⟨n, z, hz⟩ := hN
    have hfinN : (N.restrict A : Config X) univ ≠ ⊤ := by
      rw [hz]
      simp [Measure.finsetSum_apply]
    have hatom : ∀ a ∈ A, N {a} ≠ 0 → ∃ i, z i = a := by
      intro a haA ha
      by_contra hcon
      push Not at hcon
      apply ha
      have hres : (N.restrict A : Config X) {a} = N {a} := by
        rw [Measure.restrict_apply (hs a), inter_eq_left.2 (singleton_subset_iff.2 haA)]
      rw [← hres, hz, Measure.finsetSum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Measure.dirac_apply' _ (hs a)]
      simp [hcon i]
    obtain ⟨i, rfl⟩ := hatom x hxA hxN
    obtain ⟨j, rfl⟩ := hatom y hyA hyN
    simp only [G, finPart_of_ne_top hfinN]
    rw [hz, lintegral_finsetSum_measure]
    have hgm : ∀ x : X, Measurable fun y => g (x, y) := fun x => hg.comp measurable_prodMk_left
    have hin : Measurable fun x => ∫⁻ y, g (x, y) ∂(∑ k, Measure.dirac (z k) : Config X) := by
      simp_rw [lintegral_finsetSum_measure]
      exact Finset.measurable_sum _ fun k _ => by
        simp_rw [lintegral_dirac' _ (hgm _)]
        exact hg.comp (measurable_id.prodMk measurable_const)
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
    rw [lintegral_dirac' _ hin, lintegral_finsetSum_measure]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
    rw [lintegral_dirac' _ (hgm _)]
    have hmem : (z i, z j) ∈ R \ diagonal X := ⟨hR', hxy⟩
    simp [g, hmem]
  refine le_trans ?_ hmeasure
  refine measure_mono_ae ?_
  filter_upwards [hsub] with N hN hmem
  exact hN hmem

end GMCTilings.Poisson
