import ParameterizedWalk.NonVacuity.LebesguePCAF

/-!
# Non-vacuity: measures with bounded densities are admissible, with PCAF `∫_0^{t ∧ τ_D} b(B_s) ds`

Blueprint W1 Def 1.3, ruling W17; the Lebesgue case is `ParameterizedWalk/NonVacuity/LebesguePCAF.lean`. For `D` open and
`b : Euc d → ℝ≥0` measurable with `0 < b ≤ C` on `D`, the measure `μ = b · λ|_D` (`densityMeasure`) is admissible, with the
explicit functional `A_t(f) = ∫_0^{t ∧ τ_D(f)} b(f s) ds` (`densityPCAF`):

* `pathIntegral_add`: `∫_0^{s+σ} g(f) = ∫_0^s g(f) + ∫_0^σ g(θ_s f)`;
* `valueUpTo_densityPCAF`: `a(σ) = ∫_0^σ b(f s) ds` for `a = A(f)` and `σ ≤ τ_D(f)`;
* `isRevuzPCAF_densityPCAF`, `hasFullSupport_densityPCAF`, `decayCondition_densityMeasure`,
  **`isAdmissible_densityMeasure`**;
* `isAdmissible_densityMeasure_of_continuousOn`: the case of `b` continuous and positive on `D̄`, `D` bounded;
* `densityMeasure_ne_smul_volume`: `μ` is no multiple of Lebesgue measure if `b` takes two separated values on sets of
  positive measure.

Everything except `ω 0 = 0` is deterministic. A positive lower bound for `b` is not needed: `b > 0` on `D` suffices.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- The times `t ∈ [0, σ)`, as real numbers. -/
def timesBefore (σ : ℝ≥0∞) : Set ℝ := {t | 0 ≤ t ∧ (t.toNNReal : ℝ≥0∞) < σ}

lemma measurableSet_timesBefore (σ : ℝ≥0∞) : MeasurableSet (timesBefore σ) :=
  measurableSet_Ici.inter (measurableSet_lt measurable_real_toNNReal.coe_nnreal_ennreal measurable_const)

lemma timesBefore_mono {σ σ' : ℝ≥0∞} (h : σ ≤ σ') : timesBefore σ ⊆ timesBefore σ' :=
  fun _ ht => ⟨ht.1, ht.2.trans_le h⟩

/-- `[0, σ)` has length `σ`. -/
lemma volume_timesBefore (σ : ℝ≥0∞) : volume (timesBefore σ) = σ := by
  by_cases htop : σ = ⊤
  · have hset : timesBefore σ = Ici 0 := by
      ext t
      simp [timesBefore, htop]
    rw [hset, Real.volume_Ici, htop]
  · have hset : timesBefore σ = Ico 0 σ.toReal := by
      ext t
      simp only [timesBefore, mem_ofPred_eq, mem_Ico]
      refine and_congr_right fun h0 => ?_
      constructor
      · intro h1
        have h3 := (ENNReal.lt_ofReal_iff_toReal_lt (ENNReal.coe_ne_top (r := t.toNNReal))).mp
          (by rw [ENNReal.ofReal_toReal htop]; exact h1)
        simpa [Real.coe_toNNReal t h0] using h3
      · intro h2
        have h3 : ENNReal.ofReal t < ENNReal.ofReal σ.toReal :=
          (ENNReal.ofReal_lt_ofReal_iff (h0.trans_lt h2)).mpr h2
        rwa [ENNReal.ofReal_toReal htop] at h3
    rw [hset, Real.volume_Ico, sub_zero, ENNReal.ofReal_toReal htop]

/-- `∫_0^σ g(f s) ds`. -/
noncomputable def pathIntegral (g : Euc d → ℝ≥0∞) (f : BrownianPath d) (σ : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in timesBefore σ, g (f t.toNNReal)

/-- The frozen occupation integral is `∫_0^{τ_W} g(f s) ds`. -/
lemma occupationIntegral_eq_pathIntegral (W : Set (Euc d)) (g : Euc d → ℝ≥0∞) (f : BrownianPath d) :
    occupationIntegral W g f = pathIntegral g f (pathExitTime W f) := by
  unfold occupationIntegral pathIntegral
  have hm : MeasurableSet {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime W f} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [setLIntegral_indicator hm, Measure.restrict_congr_set
    (ae_eq_set_inter (Filter.EventuallyEq.refl _ _) Ioi_ae_eq_Ici)]
  congr 2
  ext t
  simp only [timesBefore, mem_inter_iff, mem_ofPred_eq, mem_Ici]
  exact and_comm

lemma pathIntegral_mono (g : Euc d → ℝ≥0∞) (f : BrownianPath d) {σ σ' : ℝ≥0∞} (h : σ ≤ σ') :
    pathIntegral g f σ ≤ pathIntegral g f σ' :=
  lintegral_mono_set (timesBefore_mono h)

/-- `∫_0^σ g(f) ≤ K σ` if `g(f t) ≤ K` for `t < σ`. -/
lemma pathIntegral_le {g : Euc d → ℝ≥0∞} {f : BrownianPath d} {σ K : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ → g (f t) ≤ K) : pathIntegral g f σ ≤ K * σ := by
  calc pathIntegral g f σ ≤ ∫⁻ _ in timesBefore σ, K :=
        setLIntegral_mono' (measurableSet_timesBefore σ) fun t ht => h _ ht.2
    _ = K * σ := by rw [setLIntegral_const, volume_timesBefore]

lemma toNNReal_add_coe {t : ℝ} (h0 : 0 ≤ t) (s : ℝ≥0) : (t + (s : ℝ)).toNNReal = s + t.toNNReal := by
  rw [Real.toNNReal_add h0 s.coe_nonneg, Real.toNNReal_coe, add_comm]

/-- Additivity of the path integral under the shift: `∫_0^{s+σ} g(f) = ∫_0^s g(f) + ∫_0^σ g(θ_s f)`. -/
lemma pathIntegral_add (g : Euc d → ℝ≥0∞) (f : BrownianPath d) (s : ℝ≥0) (σ : ℝ≥0∞) :
    pathIntegral g f (s + σ) = pathIntegral g f s + pathIntegral g (shiftPath s f) σ := by
  set B : Set ℝ := {t | (s : ℝ) ≤ t ∧ (t.toNNReal : ℝ≥0∞) < s + σ} with hB
  have hBm : MeasurableSet B :=
    measurableSet_Ici.inter (measurableSet_lt measurable_real_toNNReal.coe_nnreal_ennreal measurable_const)
  have hunion : timesBefore (s + σ) = timesBefore s ∪ B := by
    ext t
    simp only [timesBefore, hB, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨h0, h1⟩
      by_cases hts : t < s
      · refine Or.inl ⟨h0, ?_⟩
        exact_mod_cast Real.toNNReal_lt_iff_lt_coe h0 |>.mpr hts
      · exact Or.inr ⟨not_lt.mp hts, h1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact ⟨h0, h1.trans_le le_self_add⟩
      · exact ⟨s.2.trans h0, h1⟩
  have hdisj : Disjoint (timesBefore s) B := by
    refine Set.disjoint_left.mpr fun t ht ht' => ?_
    have h1 : t.toNNReal < s := by exact_mod_cast ht.2
    have h2 : (t : ℝ) < s := (Real.toNNReal_lt_iff_lt_coe ht.1).mp h1
    exact absurd ht'.1 (not_le.mpr h2)
  have hpre : (fun t : ℝ => t + (s : ℝ)) ⁻¹' B = timesBefore σ := by
    ext t
    simp only [hB, timesBefore, mem_preimage, mem_ofPred_eq, le_add_iff_nonneg_left]
    refine and_congr_right fun h0 => ?_
    rw [toNNReal_add_coe h0, ENNReal.coe_add]
    exact ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top
  unfold pathIntegral
  rw [hunion, lintegral_union hBm hdisj, ← hpre,
    ← (measurePreserving_add_right volume (s : ℝ)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight (s : ℝ)) (fun t => g (f t.toNNReal)) B, hpre]
  congr 1
  refine setLIntegral_congr_fun (measurableSet_timesBefore σ) fun t ht => ?_
  simp [shiftPath, toNNReal_add_coe ht.1]

/-- The density measure `b · λ|_D`. -/
noncomputable def densityMeasure (D : Set (Euc d)) (b : Euc d → ℝ≥0) : Measure (Euc d) :=
  (volume.restrict D).withDensity fun x => (b x : ℝ≥0∞)

/-- The explicit functional `A_t(f) = ∫_0^{t ∧ τ_D(f)} b(f s) ds`. -/
noncomputable def densityPCAF (D : Set (Euc d)) (b : Euc d → ℝ≥0) (f : BrownianPath d) (t : ℝ≥0) : ℝ≥0 :=
  (pathIntegral (fun x => (b x : ℝ≥0∞)) f (lebesguePCAF D f t)).toNNReal

section Pathwise

variable {D : Set (Euc d)} {b : Euc d → ℝ≥0} {C : ℝ≥0}

/-- A time before `t ∧ τ_D` is a time before `τ_D`. -/
lemma lt_pathExitTime_of_lt_lebesguePCAF {f : BrownianPath d} {t u : ℝ≥0} (hu : (u : ℝ≥0∞) < lebesguePCAF D f t) :
    (u : ℝ≥0∞) < pathExitTime D f := by
  rw [coe_lebesguePCAF] at hu
  exact hu.trans_le (min_le_right _ _)

/-- Before the exit time the path is in `D`. -/
lemma mem_of_coe_lt_pathExitTime {f : BrownianPath d} {u : ℝ≥0} (hu : (u : ℝ≥0∞) < pathExitTime D f) : f u ∈ D := by
  by_contra hout
  exact absurd (pathExitTime_le_of_notMem hout) (not_le.mpr hu)

lemma lebesguePCAF_le (D : Set (Euc d)) (f : BrownianPath d) (t : ℝ≥0) : lebesguePCAF D f t ≤ t := by
  rw [← ENNReal.coe_le_coe, coe_lebesguePCAF]
  exact min_le_left _ _

/-- `A_t ≤ C (t ∧ τ_D)`. -/
lemma pathIntegral_lebesguePCAF_le (hC : ∀ x ∈ D, b x ≤ C) (f : BrownianPath d) (t : ℝ≥0) :
    pathIntegral (fun x => (b x : ℝ≥0∞)) f (lebesguePCAF D f t) ≤ C * lebesguePCAF D f t :=
  pathIntegral_le fun _ hu =>
    ENNReal.coe_le_coe.mpr (hC _ (mem_of_coe_lt_pathExitTime (lt_pathExitTime_of_lt_lebesguePCAF hu)))

lemma pathIntegral_lebesguePCAF_ne_top (hC : ∀ x ∈ D, b x ≤ C) (f : BrownianPath d) (t : ℝ≥0) :
    pathIntegral (fun x => (b x : ℝ≥0∞)) f (lebesguePCAF D f t) ≠ ⊤ :=
  ((pathIntegral_lebesguePCAF_le hC f t).trans_lt (by finiteness)).ne

/-- The value of `A` in `ℝ≥0∞`. -/
lemma coe_densityPCAF (hC : ∀ x ∈ D, b x ≤ C) (f : BrownianPath d) (t : ℝ≥0) :
    (densityPCAF D b f t : ℝ≥0∞) = pathIntegral (fun x => (b x : ℝ≥0∞)) f (lebesguePCAF D f t) :=
  ENNReal.coe_toNNReal (pathIntegral_lebesguePCAF_ne_top hC f t)

/-- `A` is `C`-Lipschitz along each path, in one-sided form. -/
lemma densityPCAF_le_add (hC : ∀ x ∈ D, b x ≤ C) (f : BrownianPath d) {s t : ℝ≥0} (hst : s ≤ t) :
    densityPCAF D b f t ≤ densityPCAF D b f s + C * (t - s) := by
  have hL : lebesguePCAF D f t ≤ lebesguePCAF D f s + (t - s) := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_add, coe_lebesguePCAF, coe_lebesguePCAF]
    by_cases hτ : pathExitTime D f ≤ s
    · rw [min_eq_right hτ, min_eq_right (hτ.trans (ENNReal.coe_le_coe.mpr hst))]
      exact le_self_add
    · rw [min_eq_left (not_le.mp hτ).le, ← ENNReal.coe_add, add_tsub_cancel_of_le hst]
      exact min_le_left _ _
  have hLm := (lebesguePCAF_pathwise D f).2.1 hst
  obtain ⟨r, hr⟩ := exists_add_of_le hLm
  have hrle : r ≤ t - s := by
    rw [hr] at hL
    exact le_of_add_le_add_left hL
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add, ENNReal.coe_mul, coe_densityPCAF hC, coe_densityPCAF hC, hr,
    ENNReal.coe_add, pathIntegral_add]
  gcongr
  refine (pathIntegral_le (K := C) fun u hu => ?_).trans ?_
  · refine ENNReal.coe_le_coe.mpr (hC _ ?_)
    have hlt : ((lebesguePCAF D f s + u : ℝ≥0) : ℝ≥0∞) < lebesguePCAF D f t := by
      rw [hr, ENNReal.coe_add, ENNReal.coe_add]
      exact ENNReal.add_lt_add_left ENNReal.coe_ne_top hu
    exact mem_of_coe_lt_pathExitTime (f := f) (lt_pathExitTime_of_lt_lebesguePCAF hlt)
  · gcongr

/-- `a(σ) = ∫_0^σ b(f s) ds` for `a = A(f)` and `σ ≤ τ_D(f)`. -/
lemma valueUpTo_densityPCAF (hC : ∀ x ∈ D, b x ≤ C) {f : BrownianPath d} {σ : ℝ≥0∞}
    (hσ : σ ≤ pathExitTime D f) :
    valueUpTo (densityPCAF D b f) σ = pathIntegral (fun x => (b x : ℝ≥0∞)) f σ := by
  apply le_antisymm
  · refine iSup_le fun r => ?_
    split_ifs with h
    · rw [coe_densityPCAF hC]
      refine pathIntegral_mono _ _ ?_
      rw [coe_lebesguePCAF]
      exact (min_le_left _ _).trans h
    · exact bot_le
  · let ι := {q : ℚ // (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < σ}
    let r : ι → ℝ≥0 := fun q => (q.1 : ℝ).toNNReal
    have hU : timesBefore σ = ⋃ q : ι, timesBefore (r q) := by
      ext t
      simp only [mem_iUnion]
      constructor
      · intro ht
        obtain ⟨q, _, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp ht.2
        exact ⟨⟨q, h2⟩, ht.1, h1⟩
      · rintro ⟨q, ht⟩
        exact timesBefore_mono q.2.le ht
    have hdir : Directed (· ⊆ ·) fun q : ι => timesBefore (r q) :=
      Monotone.directed_le fun a b hab => timesBefore_mono
        (ENNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal (by exact_mod_cast hab)))
    unfold pathIntegral
    rw [hU, setLIntegral_iUnion_of_directed _ hdir]
    refine iSup_le fun q => ?_
    refine le_iSup_of_le (r q) ?_
    have hq : ((r q : ℝ≥0) : ℝ≥0∞) ≤ σ := q.2.le
    have hL : lebesguePCAF D f (r q) = r q := by
      rw [← ENNReal.coe_inj, coe_lebesguePCAF, min_eq_left (hq.trans hσ)]
    simp only [hq, ↓reduceIte]
    rw [coe_densityPCAF hC, hL]
    rfl

/-- The path properties of `densityPCAF` (they hold for every path). -/
lemma densityPCAF_pathwise (hC : ∀ x ∈ D, b x ≤ C) (f : BrownianPath d) :
    densityPCAF D b f 0 = 0 ∧ Monotone (densityPCAF D b f) ∧ Continuous (densityPCAF D b f) ∧
    (∀ t : ℝ≥0, pathExitTime D f ≤ t →
      (densityPCAF D b f t : ℝ≥0∞) = valueUpTo (densityPCAF D b f) (pathExitTime D f)) ∧
    ∀ s t : ℝ≥0, (s : ℝ≥0∞) < pathExitTime D f →
      densityPCAF D b f (s + t) = densityPCAF D b f s + densityPCAF D b (shiftPath s f) t := by
  have hmono : Monotone (densityPCAF D b f) := by
    intro s t hst
    rw [← ENNReal.coe_le_coe, coe_densityPCAF hC, coe_densityPCAF hC]
    exact pathIntegral_mono _ _ (ENNReal.coe_le_coe.mpr ((lebesguePCAF_pathwise D f).2.1 hst))
  have hdist : ∀ {s t : ℝ≥0}, s ≤ t →
      dist (densityPCAF D b f s) (densityPCAF D b f t) ≤ C * dist s t := by
    intro s t hst
    have h1 := NNReal.coe_le_coe.mpr (densityPCAF_le_add hC f hst)
    have h2 : (densityPCAF D b f s : ℝ) ≤ densityPCAF D b f t := NNReal.coe_le_coe.mpr (hmono hst)
    have h3 : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
    push_cast [NNReal.coe_sub hst] at h1
    rw [NNReal.dist_eq, NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr h3)]
    linarith
  refine ⟨?_, hmono, ?_, ?_, ?_⟩
  · simp [densityPCAF, (lebesguePCAF_pathwise D f).1, pathIntegral, timesBefore]
  · refine (LipschitzWith.of_dist_le_mul (K := C) fun s t => ?_).continuous
    rcases le_total s t with hst | hts
    · exact hdist hst
    · rw [dist_comm, dist_comm s]
      exact hdist hts
  · intro t ht
    rw [coe_densityPCAF hC, valueUpTo_densityPCAF hC le_rfl, coe_lebesguePCAF, min_eq_right ht]
  · intro s t hs
    have hLs : lebesguePCAF D f s = s := by
      rw [← ENNReal.coe_inj, coe_lebesguePCAF, min_eq_left hs.le]
    rw [← ENNReal.coe_inj, ENNReal.coe_add, coe_densityPCAF hC, coe_densityPCAF hC, coe_densityPCAF hC,
      (lebesguePCAF_pathwise D f).2.2.2.2 s t hs, hLs, ENNReal.coe_add, pathIntegral_add]

/-- `densityPCAF` only depends on the path up to the current time. -/
lemma densityPCAF_adapted (D : Set (Euc d)) (b : Euc d → ℝ≥0) (t : ℝ≥0) (f g : BrownianPath d)
    (hfg : ∀ s ≤ t, f s = g s) : densityPCAF D b f t = densityPCAF D b g t := by
  unfold densityPCAF pathIntegral
  rw [lebesguePCAF_adapted D t f g hfg]
  congr 1
  refine setLIntegral_congr_fun (measurableSet_timesBefore _) fun u hu => ?_
  have hu' : u.toNNReal ≤ t := by
    have h1 : u.toNNReal < lebesguePCAF D g t := by exact_mod_cast hu.2
    exact h1.le.trans (lebesguePCAF_le D g t)
  simp only [hfg _ hu']

/-- `f ↦ A_t(f)` is Borel. -/
lemma measurable_densityPCAF (hD : IsOpen D) (hb : Measurable b) (t : ℝ≥0) :
    Measurable fun f : BrownianPath d => densityPCAF D b f t := by
  refine Measurable.ennreal_toNNReal ?_
  have hL : Measurable fun f : BrownianPath d => (lebesguePCAF D f t : ℝ≥0∞) :=
    ((isRevuzPCAF_lebesguePCAF hD).measurable t).coe_nnreal_ennreal
  have hset : MeasurableSet {p : BrownianPath d × ℝ | p.2 ∈ timesBefore (lebesguePCAF D p.1 t)} :=
    (measurable_snd measurableSet_Ici).inter
      (measurableSet_lt (measurable_real_toNNReal.comp measurable_snd).coe_nnreal_ennreal (hL.comp measurable_fst))
  have heval : Measurable fun p : ℝ≥0 × BrownianPath d => p.2 p.1 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ≥0) (f : BrownianPath d) => f t)
      (fun f => f.continuous) (fun t => (continuous_eval_const t).measurable)
  have hev : Measurable fun p : BrownianPath d × ℝ => (b (p.1 p.2.toNNReal) : ℝ≥0∞) :=
    hb.coe_nnreal_ennreal.comp (heval.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst))
  have hint := (hev.indicator hset).lintegral_prod_right' (ν := (volume : Measure ℝ))
  convert hint using 2 with f
  unfold pathIntegral
  rw [← lintegral_indicator (measurableSet_timesBefore _)]
  rfl

/-- **`densityPCAF` is a PCAF with Revuz measure `b · λ|_D`** (blueprint W1 Def 1.3(b); ruling W17). -/
theorem isRevuzPCAF_densityPCAF (hD : IsOpen D) (hb : Measurable b) (hC : ∀ x ∈ D, b x ≤ C) :
    IsRevuzPCAF D (densityMeasure D b) (densityPCAF D b) where
  measurable := measurable_densityPCAF hD hb
  adapted t f g hfg := densityPCAF_adapted D b t f g hfg
  pathwise x _ := Filter.Eventually.of_forall fun ω => densityPCAF_pathwise hC (startAt x ω)
  revuz W hW hWD G hG x hx := by
    have h1 : (fun f => valueUpTo (densityPCAF D b f) (pathExitTime W f)) =
        occupationIntegral W (fun y => (b y : ℝ≥0∞)) := by
      funext f
      rw [occupationIntegral_eq_pathIntegral, valueUpTo_densityPCAF hC (pathExitTime_mono hWD f)]
    rw [h1, (hG x hx).2 _ hb.coe_nnreal_ennreal, densityMeasure, restrict_withDensity hW.measurableSet,
      Measure.restrict_restrict hW.measurableSet, inter_eq_left.mpr hWD,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ hb.coe_nnreal_ennreal
        (Filter.Eventually.of_forall fun _ => ENNReal.coe_lt_top)]
    simp [mul_comm]

/-- **Full support of `densityPCAF`** (blueprint W1 Def 1.3(b)): `A_t > 0` for `t > 0`, since `b > 0` along the path before
`τ_D` and `t ∧ τ_D > 0`. -/
theorem hasFullSupport_densityPCAF (hD : IsOpen D) (hb : Measurable b) (hpos : ∀ x ∈ D, 0 < b x)
    (hC : ∀ x ∈ D, b x ≤ C) : HasFullSupport D (densityPCAF D b) := by
  intro x hx
  filter_upwards [hasFullSupport_lebesguePCAF hD x hx] with ω hω t ht
  set f := startAt x ω
  have hL : 0 < lebesguePCAF D f t := hω t ht
  have hm : Measurable fun u : ℝ => (b (f u.toNNReal) : ℝ≥0∞) :=
    hb.coe_nnreal_ennreal.comp (f.continuous.measurable.comp measurable_real_toNNReal)
  have hint : 0 < pathIntegral (fun y => (b y : ℝ≥0∞)) f (lebesguePCAF D f t) := by
    unfold pathIntegral
    rw [setLIntegral_pos_iff hm]
    have hsub : timesBefore (lebesguePCAF D f t) ⊆
        Function.support (fun u : ℝ => (b (f u.toNNReal) : ℝ≥0∞)) ∩ timesBefore (lebesguePCAF D f t) := by
      refine fun u hu => ⟨?_, hu⟩
      have hu' := mem_of_coe_lt_pathExitTime (lt_pathExitTime_of_lt_lebesguePCAF hu.2)
      simpa using (hpos _ hu').ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [volume_timesBefore]
    exact ENNReal.coe_pos.mpr hL
  rw [← ENNReal.coe_lt_coe, ENNReal.coe_zero, coe_densityPCAF hC]
  exact hint

end Pathwise

section Measure

variable {D : Set (Euc d)} {b : Euc d → ℝ≥0}

lemma densityMeasure_apply_of_subset {E : Set (Euc d)} (hE : MeasurableSet E) (hED : E ⊆ D) :
    densityMeasure D b E = ∫⁻ x in E, b x := by
  rw [densityMeasure, withDensity_apply _ hE, Measure.restrict_restrict hE, inter_eq_left.mpr hED]

/-- `b · λ|_D` lives on `D`. -/
lemma densityMeasure_compl (hD : IsOpen D) (b : Euc d → ℝ≥0) : densityMeasure D b Dᶜ = 0 := by
  rw [densityMeasure, withDensity_apply _ hD.measurableSet.compl, Measure.restrict_restrict hD.measurableSet.compl]
  simp

/-- The decay condition (1.14) for a bounded density, with `δ = 0`. -/
theorem decayCondition_densityMeasure (hD : IsOpen D) {C : ℝ≥0} (hC : ∀ x ∈ D, b x ≤ C) :
    DecayCondition D (densityMeasure D b) 0 ((C + 1) * (volume (Metric.ball (0 : Euc d) 1)).toReal) := by
  obtain ⟨-, -, hω, hv⟩ := decayCondition_volume_restrict D
  refine ⟨le_rfl, one_pos, by positivity, fun z hz r hr hr1 => ?_⟩
  have hm : MeasurableSet (Metric.ball z r ∩ D) := measurableSet_ball.inter hD.measurableSet
  have hle : densityMeasure D b (Metric.ball z r) ≤ C * volume (Metric.ball z r ∩ D) := by
    rw [densityMeasure, withDensity_apply _ measurableSet_ball, Measure.restrict_restrict measurableSet_ball]
    calc ∫⁻ x in Metric.ball z r ∩ D, (b x : ℝ≥0∞) ≤ ∫⁻ _ in Metric.ball z r ∩ D, (C : ℝ≥0∞) :=
          setLIntegral_mono' hm fun x hx => ENNReal.coe_le_coe.mpr (hC x hx.2)
      _ = _ := setLIntegral_const _ _
  have hv' : volume (Metric.ball z r ∩ D) ≤
      ENNReal.ofReal ((volume (Metric.ball (0 : Euc d) 1)).toReal * r ^ ((d : ℝ) - 0)) := by
    have := hv z hz r hr hr1
    rwa [Measure.restrict_apply measurableSet_ball] at this
  refine hle.trans ((mul_le_mul_right hv' _).trans ?_)
  rw [mul_assoc, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ C + 1)]
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by simp)

/-- **Measures with bounded positive densities are admissible** (blueprint W1 Def 1.3; ruling W17). -/
theorem isAdmissible_densityMeasure (hD : IsOpen D) (hb : Measurable b) (hpos : ∀ x ∈ D, 0 < b x) {C : ℝ≥0}
    (hC : ∀ x ∈ D, b x ≤ C) : IsAdmissible D (densityMeasure D b) :=
  ⟨densityMeasure_compl hD b, ⟨_, _, decayCondition_densityMeasure hD hC⟩, densityPCAF D b,
    isRevuzPCAF_densityPCAF hD hb hC, hasFullSupport_densityPCAF hD hb hpos hC⟩

/-- A continuous function on the closure of a bounded set is bounded. -/
lemma exists_bound_of_continuousOn_closure (hDb : Bornology.IsBounded D) (hc : ContinuousOn b (closure D)) :
    ∃ C : ℝ≥0, ∀ x ∈ D, b x ≤ C := by
  obtain ⟨C, hC⟩ := (hDb.isCompact_closure.image_of_continuousOn hc).bddAbove
  exact ⟨C, fun x hx => hC (mem_image_of_mem _ (subset_closure hx))⟩

/-- The case of a density that is continuous on `D̄` and positive on `D` (`D` bounded). -/
theorem isAdmissible_densityMeasure_of_continuousOn (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hb : Measurable b)
    (hc : ContinuousOn b (closure D)) (hpos : ∀ x ∈ D, 0 < b x) : IsAdmissible D (densityMeasure D b) :=
  have ⟨_, hC⟩ := exists_bound_of_continuousOn_closure hDb hc
  isAdmissible_densityMeasure hD hb hpos hC

/-- `b · λ|_D` is no multiple of Lebesgue measure if `b ≤ a₁ < a₂ ≤ b` on two sets of positive finite measure in `D`. -/
theorem densityMeasure_ne_smul_volume {E₁ E₂ : Set (Euc d)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hE₁D : E₁ ⊆ D) (hE₂D : E₂ ⊆ D) (h₁0 : volume E₁ ≠ 0) (h₁t : volume E₁ ≠ ⊤) (h₂0 : volume E₂ ≠ 0)
    (h₂t : volume E₂ ≠ ⊤) {a₁ a₂ : ℝ≥0} (ha : a₁ < a₂) (hb₁ : ∀ x ∈ E₁, b x ≤ a₁) (hb₂ : ∀ x ∈ E₂, a₂ ≤ b x)
    (k : ℝ≥0∞) : densityMeasure D b ≠ k • volume.restrict D := by
  intro h
  have hk : ∀ {E : Set (Euc d)}, MeasurableSet E → E ⊆ D → ∫⁻ x in E, (b x : ℝ≥0∞) = k * volume E := by
    intro E hE hED
    rw [← densityMeasure_apply_of_subset hE hED, h, Measure.smul_apply, Measure.restrict_apply hE,
      inter_eq_left.mpr hED, smul_eq_mul]
  have h1 : k * volume E₁ ≤ a₁ * volume E₁ := by
    rw [← hk hE₁ hE₁D, ← setLIntegral_const]
    exact setLIntegral_mono' hE₁ fun x hx => ENNReal.coe_le_coe.mpr (hb₁ x hx)
  have h2 : a₂ * volume E₂ ≤ k * volume E₂ := by
    rw [← hk hE₂ hE₂D, ← setLIntegral_const]
    exact setLIntegral_mono' hE₂ fun x hx => ENNReal.coe_le_coe.mpr (hb₂ x hx)
  have h1' : k ≤ a₁ := (ENNReal.mul_le_mul_iff_left h₁0 h₁t).mp h1
  have h2' : (a₂ : ℝ≥0∞) ≤ k := (ENNReal.mul_le_mul_iff_left h₂0 h₂t).mp h2
  exact absurd (ENNReal.coe_le_coe.mp (h2'.trans h1')) (not_le.mpr ha)

end Measure

end ParameterizedWalk
