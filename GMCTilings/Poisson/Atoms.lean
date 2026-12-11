import GMCTilings.Poisson.Exists

/-!
# The Poisson process is almost surely a point measure; no ties for a diffuse intensity

`Config X` is the space of all measures, so "`N` is a sum of Dirac masses" must be reached through a measurable event. On a countably
generated, point-separating `X`, the event that `N` has finite integer mass and integer mass on the countably many cylinder sets `cyl w`
is measurable (`measurableSet_natGood`), it carries the finite Poisson law, and on it `N` is a finite sum of Dirac masses
(`exists_eq_sum_dirac_of_natGood`): a decreasing chain of cylinders of positive mass isolates an atom of mass at least one.

* `ae_finiteLaw_isPointMeasure`, `IsPoissonLaw.ae_restrict_isPointMeasure`: point measures;
* `ae_finiteLaw_singleton_le_one`, `IsPoissonLaw.ae_singleton_le_one`: **ties have probability zero** for a diffuse intensity (T1 P5).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace GMCTilings.Poisson

variable {X : Type*} [MeasurableSpace X]

/-- A finite sum of Dirac masses. -/
def IsPointMeasure (N : Config X) : Prop := ∃ (n : ℕ) (x : Fin n → X), N = ∑ i, Measure.dirac (x i)

section Cylinders

variable [MeasurableSpace.CountablyGenerated X]

/-- The cylinder of a finite word in the generating sequence of `X`. -/
def cyl : List Bool → Set X
  | [] => univ
  | b :: w => cyl w ∩ (if b then MeasurableSpace.natGeneratingSequence X w.length
      else (MeasurableSpace.natGeneratingSequence X w.length)ᶜ)

lemma measurableSet_cyl : ∀ w : List Bool, MeasurableSet (cyl (X := X) w)
  | [] => MeasurableSet.univ
  | b :: w => by
    refine (measurableSet_cyl w).inter ?_
    cases b
    · simpa using (MeasurableSpace.measurableSet_natGeneratingSequence w.length).compl
    · simpa using MeasurableSpace.measurableSet_natGeneratingSequence w.length

/-- The measurable event of `N` with integer masses. -/
def NatGood (N : Config X) : Prop := (∃ k : ℕ, N univ = (k : ℝ≥0∞)) ∧ ∀ w, ∃ k : ℕ, N (cyl w) = (k : ℝ≥0∞)

lemma measurableSet_natGood : MeasurableSet {N : Config X | NatGood N} := by
  have hset : {N : Config X | NatGood N} = (fun N : Config X => N univ) ⁻¹' (range fun k : ℕ => (k : ℝ≥0∞)) ∩
      ⋂ w, (fun N : Config X => N (cyl w)) ⁻¹' (range fun k : ℕ => (k : ℝ≥0∞)) := by
    ext N
    simp [NatGood, eq_comm]
  rw [hset]
  exact (Measure.measurable_coe MeasurableSet.univ measurableSet_range_natCast).inter
    (MeasurableSet.iInter fun w => Measure.measurable_coe (measurableSet_cyl w) measurableSet_range_natCast)

variable [MeasurableSpace.SeparatesPoints X]

/-- A chain of cylinders of positive mass isolates an atom of mass at least `1`. -/
lemma exists_atom_of_natGood {N : Config X} [IsFiniteMeasure N] (hw : ∀ w, ∃ k : ℕ, N (cyl w) = (k : ℝ≥0∞)) (hpos : N univ ≠ 0) :
    ∃ x : X, 1 ≤ N {x} := by
  classical
  have hnext : ∀ w : List Bool, N (cyl w) ≠ 0 → ∃ b : Bool, N (cyl (b :: w)) ≠ 0 := by
    intro w hne
    by_contra hcon
    push Not at hcon
    apply hne
    have h1 := hcon true
    have h2 := hcon false
    simp only [cyl, ite_true, Bool.false_eq_true, ite_false] at h1 h2
    rw [← measure_inter_add_sdiff (cyl w) (MeasurableSpace.measurableSet_natGeneratingSequence (α := X) w.length),
      sdiff_eq, h1, h2, add_zero]
  -- the chain of words
  let step : {w : List Bool // N (cyl w) ≠ 0} → {w : List Bool // N (cyl w) ≠ 0} := fun w =>
    ⟨(hnext w.1 w.2).choose :: w.1, (hnext w.1 w.2).choose_spec⟩
  let chain : ℕ → {w : List Bool // N (cyl w) ≠ 0} := fun k => step^[k] ⟨[], by simpa [cyl] using hpos⟩
  have hsucc : ∀ k, (chain (k + 1)).1 = (hnext (chain k).1 (chain k).2).choose :: (chain k).1 := fun k => by
    simp only [chain, Function.iterate_succ_apply']
    rfl
  have hlen : ∀ k, (chain k).1.length = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hsucc, List.length_cons, ih]
  have hanti : Antitone fun k => cyl (X := X) (chain k).1 := antitone_nat_of_succ_le fun k => by
    rw [hsucc]
    exact inter_subset_left
  have hone : ∀ k, 1 ≤ N (cyl (chain k).1) := fun k => by
    obtain ⟨m, hm⟩ := hw (chain k).1
    have hne := (chain k).2
    rw [hm] at hne ⊢
    have : m ≠ 0 := fun h => hne (by simp [h])
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  set C : Set X := ⋂ k, cyl (chain k).1 with hC
  have hlim : Tendsto (fun k => N (cyl (X := X) (chain k).1)) atTop (𝓝 (N C)) :=
    tendsto_measure_iInter_atTop (fun k => (measurableSet_cyl _).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hCone : 1 ≤ N C := ge_of_tendsto' hlim hone
  have hCne : C.Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty.1 hcon, measure_empty] at hCone
    simp at hCone
  obtain ⟨x, hx⟩ := hCne
  refine ⟨x, hCone.trans (measure_mono fun y hy => ?_)⟩
  -- a point of the chain is determined by its memberships
  refine MeasurableSpace.injective_mapNatBool X ?_
  funext n
  have hxk := mem_iInter.1 hx (n + 1)
  have hyk := mem_iInter.1 hy (n + 1)
  rw [hsucc] at hxk hyk
  have hb := hxk.2
  have hb' := hyk.2
  rw [hlen] at hb hb'
  simp only [MeasurableSpace.mapNatBool]
  cases hbool : (hnext (chain n).1 (chain n).2).choose
  · rw [hbool] at hb hb'
    simp only [Bool.false_eq_true, ite_false, mem_compl_iff] at hb hb'
    simp [hb, hb']
  · rw [hbool] at hb hb'
    simp only [ite_true] at hb hb'
    simp [hb, hb']

/-- **Integer masses make a finite sum of Dirac masses.** -/
theorem exists_eq_sum_dirac_of_natGood (n : ℕ) {N : Config X} (hn : N univ = (n : ℝ≥0∞))
    (hw : ∀ w, ∃ k : ℕ, N (cyl w) = (k : ℝ≥0∞)) : ∃ x : Fin n → X, N = ∑ i, Measure.dirac (x i) := by
  induction n generalizing N with
  | zero =>
    have : N = 0 := Measure.measure_univ_eq_zero.1 (by simpa using hn)
    exact ⟨Fin.elim0, by simp [this]⟩
  | succ n ih =>
    have hfin : IsFiniteMeasure N := ⟨by rw [hn]; exact ENNReal.natCast_lt_top _⟩
    obtain ⟨x, hx⟩ := exists_atom_of_natGood hw (by rw [hn]; simp)
    have hle : Measure.dirac x ≤ N := by
      refine Measure.le_iff.2 fun s hs => ?_
      rw [Measure.dirac_apply' _ hs]
      by_cases hxs : x ∈ s
      · simpa [hxs] using hx.trans (measure_mono (singleton_subset_iff.2 hxs))
      · simp [hxs]
    set N' : Config X := N - Measure.dirac x with hN'
    have hadd : N' + Measure.dirac x = N := Measure.sub_add_cancel_of_le hle
    have hsub : ∀ s, MeasurableSet s → N' s = N s - Measure.dirac x s := fun s hs => Measure.sub_apply hs hle
    have hu : N' univ = (n : ℝ≥0∞) := by
      rw [hsub _ MeasurableSet.univ, hn]
      simp
    have hw' : ∀ w, ∃ k : ℕ, N' (cyl w) = (k : ℝ≥0∞) := fun w => by
      obtain ⟨k, hk⟩ := hw w
      rw [hsub _ (measurableSet_cyl w), hk, Measure.dirac_apply' _ (measurableSet_cyl w)]
      by_cases hxw : x ∈ cyl w
      · exact ⟨k - 1, by simp [hxw]⟩
      · exact ⟨k, by simp [hxw]⟩
    obtain ⟨y, hy⟩ := ih hu hw'
    refine ⟨Fin.cons x y, ?_⟩
    rw [Fin.sum_univ_succ, ← hadd, hy, add_comm]
    simp

lemma isPointMeasure_of_natGood {N : Config X} (h : NatGood N) : IsPointMeasure N := by
  obtain ⟨⟨n, hn⟩, hw⟩ := h
  obtain ⟨x, hx⟩ := exists_eq_sum_dirac_of_natGood n hn hw
  exact ⟨n, x, hx⟩

omit [MeasurableSpace.SeparatesPoints X] in
/-- **The finite Poisson law is carried by point measures.** -/
theorem ae_finiteLaw_natGood (M : Measure X) [IsFiniteMeasure M] : ∀ᵐ N ∂finiteLaw M, NatGood (N : Config X) := by
  refine ae_all_iff.2 (fun w => ae_finiteLaw_natCast M (measurableSet_cyl w)) |>.and
    (ae_finiteLaw_natCast M MeasurableSet.univ) |>.mono fun N hN => ⟨hN.2, hN.1⟩

theorem ae_finiteLaw_isPointMeasure (M : Measure X) [IsFiniteMeasure M] : ∀ᵐ N ∂finiteLaw M, IsPointMeasure (N : Config X) :=
  (ae_finiteLaw_natGood M).mono fun _ h => isPointMeasure_of_natGood h

/-- **Restrictions of a Poisson process to sets of finite mass are point measures.** -/
theorem _root_.GMCTilings.IsPoissonLaw.ae_restrict_isPointMeasure {M : Measure X} {L : Measure (Config X)} (h : IsPoissonLaw M L)
    {A : Set X} (hA : MeasurableSet A) (hfin : M A ≠ ⊤) : ∀ᵐ N ∂L, IsPointMeasure (N.restrict A : Config X) := by
  have hF : IsFiniteMeasure (M.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have hlaw := (h.restrict hA).eq_finiteLaw
  have hm := measurable_config_restrict (X := X) hA
  have hg := ae_finiteLaw_natGood (M.restrict A)
  rw [← hlaw] at hg
  exact (ae_of_ae_map hm.aemeasurable hg).mono fun _ hN => isPointMeasure_of_natGood hN

end Cylinders

section Ties

/-- The mass of a singleton as a jointly measurable function. -/
lemma measurable_finPart_singleton (hD : MeasurableSet (diagonal X)) :
    Measurable fun p : X × Config X => finPart p.2 {p.1} := by
  have hsec : ∀ x : X, Prod.mk x ⁻¹' diagonal X = {x} := fun x => by
    ext y
    simp [eq_comm]
  have hs : ∀ x : X, MeasurableSet ({x} : Set X) := fun x => by
    rw [← hsec x]
    exact measurable_prodMk_left hD
  have hF : Measurable fun p : X × X × Config X => (diagonal X).indicator (1 : X × X → ℝ≥0∞) (p.1, p.2.1) :=
    (measurable_one.indicator hD).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hG := measurable_lintegral_finPart_param (Y := X) (F := fun x y _ => (diagonal X).indicator (1 : X × X → ℝ≥0∞) (x, y)) hF
  convert hG using 2 with p
  have : (fun y => (diagonal X).indicator (1 : X × X → ℝ≥0∞) (p.1, y)) = ({p.1} : Set X).indicator 1 := by
    funext y
    by_cases hy : y = p.1
    · subst hy
      simp
    · have hne : (p.1, y) ∉ diagonal X := fun h => hy (Eq.symm h)
      rw [indicator_of_notMem hne, indicator_of_notMem (by simpa using hy)]
  rw [this, lintegral_indicator_one (hs p.1)]

/-- **Ties have probability zero** for a diffuse finite intensity. -/
theorem ae_finiteLaw_singleton_le_one [MeasurableSpace.CountablyGenerated X] [MeasurableSpace.SeparatesPoints X]
    (hD : MeasurableSet (diagonal X)) (M : Measure X) [IsFiniteMeasure M] (hdiff : ∀ x, M {x} = 0) :
    ∀ᵐ N ∂finiteLaw M, ∀ x, (N : Config X) {x} ≤ 1 := by
  have hsec : ∀ x : X, Prod.mk x ⁻¹' diagonal X = {x} := fun x => by
    ext y
    simp [eq_comm]
  have hs : ∀ x : X, MeasurableSet ({x} : Set X) := fun x => by
    rw [← hsec x]
    exact measurable_prodMk_left hD
  have hsing := measurable_finPart_singleton hD
  -- the first moment of the number of multiple points
  let bad : Set (X × Config X) := (fun p : X × Config X => finPart p.2 {p.1}) ⁻¹' Ici 2
  have hbad : MeasurableSet bad := hsing measurableSet_Ici
  have hF : Measurable fun p : X × Config X => bad.indicator (1 : X × Config X → ℝ≥0∞) p := measurable_one.indicator hbad
  have hmecke := lintegral_mecke M (F := fun x N => bad.indicator (1 : X × Config X → ℝ≥0∞) (x, N)) hF
  have hzero : ∀ x : X, ∫⁻ N, bad.indicator (1 : X × Config X → ℝ≥0∞) (x, N + Measure.dirac x) ∂finiteLaw M = 0 := by
    intro x
    have hm : Measurable fun N : Config X => bad.indicator (1 : X × Config X → ℝ≥0∞) (x, N + Measure.dirac x) :=
      hF.comp (measurable_const.prodMk (measurable_add_dirac_left x))
    rw [lintegral_eq_zero_iff hm]
    have hnull : ∀ᵐ N ∂finiteLaw M, N {x} = 0 := ae_finiteLaw_eq_zero M (hs x) (hdiff x)
    filter_upwards [hnull, ae_finiteLaw_univ_ne_top M] with N hN hNfin
    have hnotin : (x, N + Measure.dirac x) ∉ bad := by
      simp only [bad, mem_preimage, mem_Ici, not_le]
      rw [finPart_of_ne_top (add_dirac_univ_ne_top hNfin x), Measure.add_apply, hN, zero_add,
        Measure.dirac_apply' _ (hs x)]
      simp
    simp [hnotin]
  simp_rw [hzero] at hmecke
  simp only [lintegral_zero] at hmecke
  have hmeas : Measurable fun N : Config X => ∫⁻ x, bad.indicator (1 : X × Config X → ℝ≥0∞) (x, N) ∂finPart N :=
    measurable_lintegral_finPart hF
  have hzero₂ : ∫⁻ N, ∫⁻ x, bad.indicator (1 : X × Config X → ℝ≥0∞) (x, N) ∂finPart N ∂finiteLaw M = 0 := by
    rw [← hmecke]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_finiteLaw_univ_ne_top M] with N hN
    rw [finPart_of_ne_top hN]
  have hae := (lintegral_eq_zero_iff hmeas).1 hzero₂
  filter_upwards [hae, ae_finiteLaw_isPointMeasure M, ae_finiteLaw_univ_ne_top M] with N hN hpt hNfin x
  simp only [Pi.zero_apply] at hN
  rw [finPart_of_ne_top hNfin] at hN
  obtain ⟨n, y, rfl⟩ := hpt
  by_contra hgt
  rw [not_le] at hgt
  -- `x` is an atom, one of the `y i`
  have hex : ∃ i, y i = x := by
    by_contra hcon
    push Not at hcon
    have : (∑ i, Measure.dirac (y i) : Config X) {x} = 0 := by
      rw [Measure.finsetSum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Measure.dirac_apply' _ (hs x)]
      simp [hcon i]
    rw [this] at hgt
    simp at hgt
  obtain ⟨i, rfl⟩ := hex
  have hge : 2 ≤ (∑ j, Measure.dirac (y j) : Config X) {y i} := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (∑ j, Measure.dirac (y j) : Config X) {y i} = (k : ℝ≥0∞) := by
      classical
      refine ⟨∑ j, if y j = y i then 1 else 0, ?_⟩
      rw [Measure.finsetSum_apply]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Measure.dirac_apply' _ (hs _)]
      by_cases hj : y j = y i <;> simp [hj]
    rw [hk] at hgt ⊢
    have h1 : 1 < k := by exact_mod_cast hgt
    exact_mod_cast h1
  have hindic : ∫⁻ z, bad.indicator (1 : X × Config X → ℝ≥0∞) (z, ∑ j, Measure.dirac (y j)) ∂(∑ j, Measure.dirac (y j) : Config X) = 0 := hN
  rw [lintegral_finsetSum_measure] at hindic
  have hterm := (Finset.sum_eq_zero_iff.1 hindic) i (Finset.mem_univ i)
  have hmz : Measurable fun z : X => bad.indicator (1 : X × Config X → ℝ≥0∞) (z, ∑ j, Measure.dirac (y j)) :=
    hF.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_dirac' _ hmz] at hterm
  have hmem : (y i, (∑ j, Measure.dirac (y j) : Config X)) ∈ bad := by
    simp only [bad, mem_preimage, mem_Ici]
    rwa [finPart_of_ne_top hNfin]
  simp [hmem] at hterm

/-- **Ties have probability zero**: on a set of finite mass, for a diffuse intensity. -/
theorem _root_.GMCTilings.IsPoissonLaw.ae_restrict_singleton_le_one [MeasurableSpace.CountablyGenerated X]
    [MeasurableSpace.SeparatesPoints X] (hD : MeasurableSet (diagonal X)) {M : Measure X} {L : Measure (Config X)}
    (h : IsPoissonLaw M L) {A : Set X} (hA : MeasurableSet A) (hfin : M A ≠ ⊤) (hdiff : ∀ x, M {x} = 0) :
    ∀ᵐ N ∂L, ∀ x, ((N.restrict A : Config X)) {x} ≤ 1 := by
  have hF : IsFiniteMeasure (M.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have hsec : ∀ x : X, Prod.mk x ⁻¹' diagonal X = {x} := fun x => by
    ext y
    simp [eq_comm]
  have hs : ∀ x : X, MeasurableSet ({x} : Set X) := fun x => by
    rw [← hsec x]
    exact measurable_prodMk_left hD
  have hdiff' : ∀ x, M.restrict A {x} = 0 := fun x =>
    le_antisymm (by rw [Measure.restrict_apply (hs x)]; exact (measure_mono inter_subset_left).trans (hdiff x).le) bot_le
  have hlaw := (h.restrict hA).eq_finiteLaw
  have hg := ae_finiteLaw_natGood (M.restrict A)
  have hg' := ae_finiteLaw_singleton_le_one hD (M.restrict A) hdiff'
  have hboth : ∀ᵐ N ∂finiteLaw (M.restrict A), NatGood (N : Config X) ∧ ∀ x, (N : Config X) {x} ≤ 1 := hg.and hg'
  -- the event `∀ x, N {x} ≤ 1` is reached through a measurable event `E` of full measure
  obtain ⟨E, hE, hEm, hEnull⟩ : ∃ E : Set (Config X), (∀ N ∈ E, ∀ x, (N : Config X) {x} ≤ 1) ∧ MeasurableSet E ∧
      finiteLaw (M.restrict A) Eᶜ = 0 := by
    have hae := measure_eq_zero_iff_ae_notMem.2 (hboth.mono fun N hN => (not_notMem.2 hN : ¬ (N ∉ {N : Config X | NatGood N ∧ ∀ x, N {x} ≤ 1})))
    obtain ⟨T, hT, hTm, hT0⟩ := exists_measurable_superset_of_null hae
    refine ⟨Tᶜ, fun N hN => (not_not.1 fun hcon => hN (hT hcon)).2, hTm.compl, by rwa [compl_compl]⟩
  have hm := measurable_config_restrict (X := X) hA
  have hmem : ∀ᵐ N ∂finiteLaw (M.restrict A), N ∈ E := by
    have := compl_mem_ae_iff.2 hEnull
    rwa [compl_compl] at this
  rw [← hlaw] at hmem
  exact (ae_of_ae_map hm.aemeasurable hmem).mono fun N hN => hE _ hN

end Ties

end GMCTilings.Poisson
