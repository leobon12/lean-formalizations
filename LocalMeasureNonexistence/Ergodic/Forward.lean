import LocalMeasureNonexistence.Ergodic.Skew
import LocalMeasureNonexistence.Ergodic.ChoquetDeny
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Packet ERG-FWD: future-measurable invariant sets are null or conull

Source: `source/higher-dimensional-local-measure-nonexistence.txt` l. 599–607 (Appendix A, end of the proof of Lemma 3.1).
Blueprint node A20; graph node `LM:lem3.1#appA-trivial` (contract `lm.lem3.1#appA-trivial` v1), with the route of GCR B4:
the source's harmonic-indicator argument (martingale convergence, forward conservativity, "each `P(y, ·)` is equivalent
to `η`") is replaced by the Gaussian Choquet–Deny theorem (ERG-CD, node `LM:lem3.1#choquet-deny`).

Write `P = μ^{⊗ℤ}`, `ν = P ⊗ dc`, and let `A = π⁻¹ B` be future-measurable (`π(ω, c) = ((ω_k)_{k ≥ 0}, c)`) and
a.e. `T`-invariant. Set `h(c) = P(π(ω, c) ∈ B)`.
* Iterating the invariance, `A =ᵐ T^{-n} A`, and `π(Tⁿ(ω, c)) = ((ω_{k+n})_{k ≥ 0}, c + S_n(ω))` with
  `S_n = ∑_{k<n} Z(ω_k)`. The first `n` marks and the future after `n` are independent under `P`
  (`iIndepFun_infinitePi`), and the future after `n` has the law of the future (shift invariance of `P`, ERG-CONS). Hence,
  for every measurable `S` of the first `n` marks and every measurable `I ⊆ ℝ`,
  `ν(A ∩ ({ω|_{[0,n)} ∈ S} × I)) = ∫_S ∫_I h(c + s_n(a)) dc dP_n(a)` (`scaleNu_inter_cyl`).
* With `S` everything, this gives `∫_I h = ∫_I ∫ h(c + y) dN(0,n)(y) dc` for every `I` (the law of `S_n` is `N(0,n)`,
  `Walk.map_sum_range`), so `h` is a.e. Gaussian harmonic and, by Choquet–Deny, a.e. equal to a constant `q`.
* Then `ν(A ∩ R) = q ν(R)` for every cylinder rectangle `R`. By the π-λ theorem on the strip `|c| ≤ 1`,
  `ν(A ∩ K) = q ν(A ∩ K)` and `ν(A ∩ K) = q ν(K)`, so `q ∈ {0, 1}`; then `ν(A ∩ K_M) = 0` for every strip, or
  `ν(Aᶜ ∩ K_M) = 0` for every strip.

No martingale convergence and no conservativity are needed (only `T` measure preserving, from ERG-CONS).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace LocalMeasureNonexistence.Ergodic

namespace Forward

variable {E : Type*} [MeasurableSpace E]

/-! ### Local notation: future path, first marks, future after `n` -/

/-- The future path `(ω_k)_{k ≥ 0}`. -/
def fut (ω : ℤ → E) : ℕ → E := fun k => ω k

/-- The projection `π(ω, c) = ((ω_k)_{k ≥ 0}, c)` generating `futureSigma`. -/
def futProj (x : (ℤ → E) × ℝ) : (ℕ → E) × ℝ := ((fun n : ℕ => x.1 n), x.2)

/-- The first `n` marks `(ω_k)_{k < n}`. -/
def headN (n : ℕ) (ω : ℤ → E) : (Finset.range n) → E := (Finset.range n).restrict (fut ω)

/-- The future after time `n`, `(ω_{k+n})_{k ≥ 0}`. -/
def tailN (n : ℕ) (ω : ℤ → E) : ℕ → E := fun k => ω ((k : ℤ) + n)

/-- The walk increment `∑_{k<n} Z(ω_k)` as a function of the first `n` marks. -/
def headSum (Z : E → ℝ) (n : ℕ) (a : (Finset.range n) → E) : ℝ := ∑ i, Z (a i)

theorem measurable_fut : Measurable (fut : (ℤ → E) → ℕ → E) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem measurable_futProj : Measurable (futProj : (ℤ → E) × ℝ → (ℕ → E) × ℝ) :=
  (measurable_fut.comp measurable_fst).prodMk measurable_snd

theorem measurable_headN (n : ℕ) : Measurable (headN n : (ℤ → E) → (Finset.range n) → E) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem measurable_tailN (n : ℕ) : Measurable (tailN n : (ℤ → E) → ℕ → E) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem measurable_headSum {Z : E → ℝ} (hZ : Measurable Z) (n : ℕ) : Measurable (headSum Z n) :=
  Finset.measurable_sum _ fun i _ => hZ.comp (measurable_pi_apply i)

omit [MeasurableSpace E] in
theorem iterate_shiftZ_apply (n : ℕ) (ω : ℤ → E) : shiftZ^[n] ω = fun m => ω (m + n) := by
  induction n generalizing ω with
  | zero => funext m; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    funext m
    simp only [shiftZ]
    congr 1
    push_cast
    ring

omit [MeasurableSpace E] in
theorem tailN_eq (n : ℕ) : (tailN n : (ℤ → E) → ℕ → E) = fut ∘ shiftZ^[n] := by
  funext ω k
  simp [tailN, fut, iterate_shiftZ_apply]

/-! ### Laws: the future after `n`, independence, the walk increment -/

/-- The future after `n` has the law of the future (shift invariance of `μ^{⊗ℤ}`, ERG-CONS). -/
theorem map_tailN (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi fun _ : ℤ => μ).map (tailN n) = (Measure.infinitePi fun _ : ℤ => μ).map fut := by
  rw [tailN_eq, ← Measure.map_map measurable_fut ((measurePreserving_shiftZ μ).iterate n).measurable,
    ((measurePreserving_shiftZ μ).iterate n).map_eq]

/-- The first `n` marks and the future after `n` are independent under `μ^{⊗ℤ}`. -/
theorem indepFun_headN_tailN (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    IndepFun (headN n) (tailN n) (Measure.infinitePi fun _ : ℤ => μ) := by
  have hind : iIndepFun (fun (i : ℤ) (ω : ℤ → E) => ω i) (Measure.infinitePi fun _ : ℤ => μ) :=
    iIndepFun_infinitePi (P := fun _ : ℤ => μ) (X := fun _ : ℤ => id) fun _ => measurable_id
  rw [iIndepFun_iff_iIndep] at hind
  have hdisj : Disjoint {k : ℤ | 0 ≤ k ∧ k < n} {k : ℤ | (n : ℤ) ≤ k} := by
    rw [Set.disjoint_left]
    intro k hk hk'
    exact absurd hk' (not_le.2 hk.2)
  have h := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hind hdisj
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h ?_) ?_
  · refine Measurable.comap_le ?_
    refine @Measurable.of_eval _ _ _ (_) _ _ fun a => ?_
    have hmem : ((a : ℕ) : ℤ) ∈ {k : ℤ | 0 ≤ k ∧ k < n} :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast Finset.mem_range.1 a.2⟩
    exact Measurable.of_comap_le (le_iSup₂_of_le ((a : ℕ) : ℤ) hmem le_rfl)
  · refine Measurable.comap_le ?_
    refine @Measurable.of_eval _ _ _ (_) _ _ fun k => ?_
    have hmem : ((k : ℤ) + n) ∈ {k : ℤ | (n : ℤ) ≤ k} := by simp
    exact Measurable.of_comap_le (le_iSup₂_of_le ((k : ℤ) + n) hmem le_rfl)

/-- The walk increment `∑_{k<n} Z(ω_k)` has law `N(0, n)` (ERG-WALK's `Walk.map_sum_range`). -/
theorem map_headSum (μ : Measure E) [IsProbabilityMeasure μ] {Z : E → ℝ} (hZ : Measurable Z)
    (hZlaw : μ.map Z = gaussianReal 0 1) (n : ℕ) :
    ((Measure.infinitePi fun _ : ℤ => μ).map (headN n)).map (headSum Z n) = gaussianReal 0 n := by
  obtain ⟨hm, hi, hl⟩ := iid_marks μ hZ hZlaw (g := fun k : ℕ => (k : ℤ)) Nat.cast_injective
  rw [Measure.map_map (measurable_headSum hZ n) (measurable_headN n)]
  have hfun : headSum Z n ∘ headN n = fun ω : ℤ → E => ∑ k ∈ Finset.range n, Z (ω k) := by
    funext ω
    simp only [Function.comp_apply, headSum, headN, Finset.restrict, fut]
    exact Finset.sum_coe_sort (Finset.range n) (fun k => Z (ω k))
  rw [hfun]
  exact Walk.map_sum_range hm hi hl n

/-- `ν` pushed forward by the future projection is `(law of the future) ⊗ dc`. -/
theorem map_futProj (μ : Measure E) [IsProbabilityMeasure μ] :
    (scaleNu μ).map futProj = ((Measure.infinitePi fun _ : ℤ => μ).map fut).prod volume := by
  have h := Measure.map_prod_map (Measure.infinitePi fun _ : ℤ => μ) (volume : Measure ℝ) measurable_fut
    measurable_id
  rw [Measure.map_id] at h
  rw [h]
  rfl

/-! ### The slice probability `h(c) = P(π(ω, c) ∈ B)` -/

/-- `h(c) = P(((ω_k)_{k ≥ 0}, c) ∈ B)`. -/
def sliceProb (μ : Measure E) [IsProbabilityMeasure μ] (B : Set ((ℕ → E) × ℝ)) (c : ℝ) : ℝ≥0∞ :=
  ((Measure.infinitePi fun _ : ℤ => μ).map fut) ((fun η => (η, c)) ⁻¹' B)

theorem measurable_sliceProb (μ : Measure E) [IsProbabilityMeasure μ] {B : Set ((ℕ → E) × ℝ)}
    (hB : MeasurableSet B) : Measurable (sliceProb μ B) :=
  measurable_measure_prodMk_right hB

theorem sliceProb_le_one (μ : Measure E) [IsProbabilityMeasure μ] (B : Set ((ℕ → E) × ℝ)) (c : ℝ) :
    sliceProb μ B c ≤ 1 :=
  prob_le_one

/-- `ν(A ∩ ((ℤ → E) × I)) = ∫_I h`. -/
theorem scaleNu_futProj_preimage_inter (μ : Measure E) [IsProbabilityMeasure μ] {B : Set ((ℕ → E) × ℝ)}
    (hB : MeasurableSet B) {I : Set ℝ} (hI : MeasurableSet I) :
    scaleNu μ (futProj ⁻¹' B ∩ (univ : Set (ℤ → E)) ×ˢ I) = ∫⁻ c in I, sliceProb μ B c := by
  have hBI : MeasurableSet (B ∩ (univ : Set (ℕ → E)) ×ˢ I) := hB.inter (MeasurableSet.univ.prod hI)
  have hset : futProj ⁻¹' B ∩ (univ : Set (ℤ → E)) ×ˢ I = futProj ⁻¹' (B ∩ (univ : Set (ℕ → E)) ×ˢ I) := by
    ext x
    simp [futProj]
  rw [hset, ← Measure.map_apply measurable_futProj hBI, map_futProj, Measure.prod_apply_symm hBI,
    ← lintegral_indicator hI]
  refine lintegral_congr fun c => ?_
  by_cases hc : c ∈ I
  · rw [indicator_of_mem hc, sliceProb]
    congr 1
    ext η
    simp [hc]
  · rw [indicator_of_notMem hc]
    have : (fun η => (η, c)) ⁻¹' (B ∩ (univ : Set (ℕ → E)) ×ˢ I) = ∅ := by
      ext η
      simp [hc]
    rw [this, measure_empty]

/-! ### The key identity: conditioning on the first `n` marks -/

/-- `ν(T^{-n} A ∩ ({ω|_{[0,n)} ∈ S} × I)) = ∫_S ∫_I h(c + s_n(a)) dc dP_n(a)`. -/
theorem scaleNu_preimage_iterate_inter (μ : Measure E) [IsProbabilityMeasure μ] {Z : E → ℝ}
    (hZ : Measurable Z) {B : Set ((ℕ → E) × ℝ)} (hB : MeasurableSet B) (n : ℕ)
    {S : Set ((Finset.range n) → E)} (hS : MeasurableSet S) {I : Set ℝ} (hI : MeasurableSet I) :
    scaleNu μ ((skewT Z)^[n] ⁻¹' (futProj ⁻¹' B) ∩ (headN n ⁻¹' S) ×ˢ I) =
      ∫⁻ a in S, (∫⁻ c in I, sliceProb μ B (c + headSum Z n a))
        ∂((Measure.infinitePi fun _ : ℤ => μ).map (headN n)) := by
  set P := Measure.infinitePi fun _ : ℤ => μ with hP
  let Ψ : (ℤ → E) × ℝ → ((Finset.range n) → E) × ((ℕ → E) × ℝ) :=
    fun x => (headN n x.1, (tailN n x.1, x.2))
  have hΨ : Measurable Ψ := ((measurable_headN n).comp measurable_fst).prodMk
    (((measurable_tailN n).comp measurable_fst).prodMk measurable_snd)
  let G : Set (((Finset.range n) → E) × ((ℕ → E) × ℝ)) :=
    {y | y.1 ∈ S ∧ y.2.2 ∈ I ∧ (y.2.1, y.2.2 + headSum Z n y.1) ∈ B}
  have hG : MeasurableSet G := by
    refine (measurable_fst hS).inter ((measurable_snd.snd hI).inter (hB.preimage ?_))
    exact measurable_snd.fst.prodMk (measurable_snd.snd.add ((measurable_headSum hZ n).comp measurable_fst))
  have hset : (skewT Z)^[n] ⁻¹' (futProj ⁻¹' B) ∩ (headN n ⁻¹' S) ×ˢ I = Ψ ⁻¹' G := by
    ext x
    have h1 : futProj ((skewT Z)^[n] x) = (tailN n x.1, x.2 + headSum Z n (headN n x.1)) := by
      rw [iterate_skewT]
      simp only [futProj, headSum, headN, Finset.restrict, fut]
      congr 1
      exact congrArg _ (Finset.sum_coe_sort (Finset.range n) (fun k => Z (x.1 k))).symm
    simp only [mem_inter_iff, mem_preimage, mem_prod, G, Ψ, mem_ofPred_eq, h1]
    tauto
  have hmap : (scaleNu μ).map Ψ = (P.map (headN n)).prod ((P.map fut).prod volume) := by
    have h1 := Measure.map_prod_map P (volume : Measure ℝ) ((measurable_headN n).prodMk (measurable_tailN n))
      measurable_id
    rw [Measure.map_id, (indepFun_iff_map_prod_eq_prod_map_map (measurable_headN n).aemeasurable
      (measurable_tailN n).aemeasurable).1 (indepFun_headN_tailN μ n), map_tailN] at h1
    have h2 := (measurePreserving_prodAssoc (P.map (headN n)) (P.map fut) (volume : Measure ℝ)).map_eq
    rw [h1, Measure.map_map MeasurableEquiv.prodAssoc.measurable
      (((measurable_headN n).prodMk (measurable_tailN n)).prodMap measurable_id)] at h2
    rw [← h2]
    rfl
  rw [hset, ← Measure.map_apply hΨ hG, hmap, Measure.prod_apply hG, ← lintegral_indicator hS]
  refine lintegral_congr fun a => ?_
  by_cases ha : a ∈ S
  · rw [indicator_of_mem ha, Measure.prod_apply_symm (measurable_prodMk_left hG), ← lintegral_indicator hI]
    refine lintegral_congr fun c => ?_
    by_cases hc : c ∈ I
    · rw [indicator_of_mem hc, sliceProb]
      congr 1
      ext η
      simp [G, ha, hc]
    · rw [indicator_of_notMem hc]
      have : (fun η => (η, c)) ⁻¹' (Prod.mk a ⁻¹' G) = ∅ := by
        ext η
        simp [G, hc]
      rw [this, measure_empty]
  · rw [indicator_of_notMem ha]
    have : Prod.mk a ⁻¹' G = ∅ := by
      ext y
      simp [G, ha]
    rw [this, measure_empty]

/-- The same identity for `A` itself (`A =ᵐ T^{-n} A`). -/
theorem scaleNu_inter_cyl (μ : Measure E) [IsProbabilityMeasure μ] {Z : E → ℝ} (hZ : Measurable Z)
    {B : Set ((ℕ → E) × ℝ)} (hB : MeasurableSet B)
    (hinv : skewT Z ⁻¹' (futProj ⁻¹' B) =ᵐ[scaleNu μ] futProj ⁻¹' B) (n : ℕ)
    {S : Set ((Finset.range n) → E)} (hS : MeasurableSet S) {I : Set ℝ} (hI : MeasurableSet I) :
    scaleNu μ (futProj ⁻¹' B ∩ (headN n ⁻¹' S) ×ˢ I) =
      ∫⁻ a in S, (∫⁻ c in I, sliceProb μ B (c + headSum Z n a))
        ∂((Measure.infinitePi fun _ : ℤ => μ).map (headN n)) := by
  have h := (measurePreserving_skewT μ hZ).quasiMeasurePreserving.preimage_iterate_ae_eq n hinv
  rw [← scaleNu_preimage_iterate_inter μ hZ hB n hS hI]
  exact measure_congr ((EventuallyEqSet.inter h (EventuallyEqSet.refl _ _)).symm)

/-! ### `h` is Gaussian harmonic, hence a.e. constant -/

theorem sliceProb_ae_eq_conv (μ : Measure E) [IsProbabilityMeasure μ] {Z : E → ℝ} (hZ : Measurable Z)
    (hZlaw : μ.map Z = gaussianReal 0 1) {B : Set ((ℕ → E) × ℝ)} (hB : MeasurableSet B)
    (hinv : skewT Z ⁻¹' (futProj ⁻¹' B) =ᵐ[scaleNu μ] futProj ⁻¹' B) (n : ℕ) :
    sliceProb μ B =ᵐ[volume] fun v => ∫⁻ y, sliceProb μ B (v + y) ∂(gaussianReal 0 n) := by
  have hm := measurable_sliceProb μ hB
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm ?_ fun I hI _ => ?_
  · exact (hm.comp measurable_add).lintegral_prod_right'
  · have h1 := scaleNu_inter_cyl μ hZ hB hinv n MeasurableSet.univ hI
    rw [preimage_univ, Measure.restrict_univ] at h1
    rw [← scaleNu_futProj_preimage_inter μ hB hI, h1,
      lintegral_lintegral_swap (Measurable.aemeasurable ?_), ← map_headSum μ hZ hZlaw n]
    · refine lintegral_congr fun c => ?_
      exact (lintegral_map (f := fun y => sliceProb μ B (c + y)) (hm.comp (measurable_const_add c))
        (measurable_headSum hZ n)).symm
    · exact hm.comp (measurable_snd.add ((measurable_headSum hZ n).comp measurable_fst))

theorem sliceProb_ae_eq_const (μ : Measure E) [IsProbabilityMeasure μ] {Z : E → ℝ} (hZ : Measurable Z)
    (hZlaw : μ.map Z = gaussianReal 0 1) {B : Set ((ℕ → E) × ℝ)} (hB : MeasurableSet B)
    (hinv : skewT Z ⁻¹' (futProj ⁻¹' B) =ᵐ[scaleNu μ] futProj ⁻¹' B) :
    ∃ q : ℝ, sliceProb μ B =ᵐ[volume] fun _ => ENNReal.ofReal q := by
  have hm := measurable_sliceProb μ hB
  have hlt : ∀ c, sliceProb μ B c < ∞ := fun c => (sliceProb_le_one μ B c).trans_lt ENNReal.one_lt_top
  set p : ℝ → ℝ := fun c => (sliceProb μ B c).toReal with hp_def
  have hp : Measurable p := hm.ennreal_toReal
  have hp01 : ∀ v, p v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (sliceProb_le_one μ B v)⟩
  have hharm : ∀ n : ℕ, 1 ≤ n → p =ᵐ[volume] fun v => ∫ y, p (v + y) ∂(gaussianReal 0 n) := by
    intro n _
    filter_upwards [sliceProb_ae_eq_conv μ hZ hZlaw hB hinv n] with v hv
    simp only [hp_def]
    rw [hv]
    exact (integral_toReal (f := fun y => sliceProb μ B (v + y)) (hm.comp (measurable_const_add v)).aemeasurable
      (ae_of_all _ fun y => hlt _)).symm
  obtain ⟨q, hq⟩ := ae_const_of_gaussian_harmonic hp hp01 hharm
  refine ⟨q, ?_⟩
  filter_upwards [hq] with v hv
  rw [← hv, hp_def, ENNReal.ofReal_toReal (hlt v).ne]

/-! ### Cylinder rectangles and the π-λ step -/

theorem scaleNu_inter_cyl_eq (μ : Measure E) [IsProbabilityMeasure μ] {Z : E → ℝ} (hZ : Measurable Z)
    {B : Set ((ℕ → E) × ℝ)} (hB : MeasurableSet B)
    (hinv : skewT Z ⁻¹' (futProj ⁻¹' B) =ᵐ[scaleNu μ] futProj ⁻¹' B) {q : ℝ}
    (hq : sliceProb μ B =ᵐ[volume] fun _ => ENNReal.ofReal q) (n : ℕ)
    {S : Set ((Finset.range n) → E)} (hS : MeasurableSet S) {I : Set ℝ} (hI : MeasurableSet I) :
    scaleNu μ (futProj ⁻¹' B ∩ (headN n ⁻¹' S) ×ˢ I) =
      ENNReal.ofReal q * scaleNu μ ((headN n ⁻¹' S) ×ˢ I) := by
  rw [scaleNu_inter_cyl μ hZ hB hinv n hS hI]
  have hin : ∀ a, ∫⁻ c in I, sliceProb μ B (c + headSum Z n a) = ENNReal.ofReal q * volume I := by
    intro a
    rw [← setLIntegral_const]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    exact (measurePreserving_add_right volume (headSum Z n a)).quasiMeasurePreserving.ae_eq_comp hq
  simp_rw [hin]
  rw [setLIntegral_const, scaleNu, Measure.prod_prod,
    Measure.map_apply (measurable_headN n) hS]
  ring

/-- `ν⁺(B ∩ (C × J)) = q ν⁺(C × J)` for every measurable cylinder `C` and measurable `J`, `ν⁺ = ν ∘ π⁻¹`. -/
theorem nuPlus_inter_eq (μ : Measure E) [IsProbabilityMeasure μ] {Z : E → ℝ} (hZ : Measurable Z)
    {B : Set ((ℕ → E) × ℝ)} (hB : MeasurableSet B)
    (hinv : skewT Z ⁻¹' (futProj ⁻¹' B) =ᵐ[scaleNu μ] futProj ⁻¹' B) {q : ℝ}
    (hq : sliceProb μ B =ᵐ[volume] fun _ => ENNReal.ofReal q) {C : Set (ℕ → E)}
    (hC : C ∈ measurableCylinders fun _ : ℕ => E) {J : Set ℝ} (hJ : MeasurableSet J) :
    (((Measure.infinitePi fun _ : ℤ => μ).map fut).prod volume) (B ∩ C ×ˢ J) =
      ENNReal.ofReal q * (((Measure.infinitePi fun _ : ℤ => μ).map fut).prod volume) (C ×ˢ J) := by
  have hCm : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders _).1 hC
  have hsub := Finset.subset_range_sup_succ s
  have hS' : MeasurableSet (Finset.restrict₂ (π := fun _ : ℕ => E) hsub ⁻¹' S) :=
    (Finset.measurable_restrict₂ hsub) hS
  have hpre1 : futProj ⁻¹' (B ∩ cylinder s S ×ˢ J) =
      futProj ⁻¹' B ∩ (headN (s.sup id).succ ⁻¹' (Finset.restrict₂ (π := fun _ : ℕ => E) hsub ⁻¹' S)) ×ˢ J :=
    rfl
  have hpre2 : futProj ⁻¹' (cylinder s S ×ˢ J) =
      (headN (s.sup id).succ ⁻¹' (Finset.restrict₂ (π := fun _ : ℕ => E) hsub ⁻¹' S)) ×ˢ J := rfl
  rw [← map_futProj, Measure.map_apply measurable_futProj (hB.inter (hCm.prod hJ)),
    Measure.map_apply measurable_futProj (hCm.prod hJ), hpre1, hpre2]
  exact scaleNu_inter_cyl_eq μ hZ hB hinv hq _ hS' hJ

omit [MeasurableSpace E] in
theorem iUnion_futStrip : (⋃ j : ℕ, (univ : Set (ℕ → E)) ×ˢ Icc (-(j : ℝ)) j) = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
  obtain ⟨j, hj⟩ := exists_nat_ge |x.2|
  exact ⟨j, mem_univ _, (abs_le.1 hj).1, (abs_le.1 hj).2⟩

/-- The heart of the packet in terms of `B`: `ν(π⁻¹ B) = 0` or `ν(π⁻¹ Bᶜ) = 0`. -/
theorem trivial_aux (μ : Measure E) [IsProbabilityMeasure μ] {Z : E → ℝ} (hZ : Measurable Z)
    (hZlaw : μ.map Z = gaussianReal 0 1) {B : Set ((ℕ → E) × ℝ)} (hB : MeasurableSet B)
    (hinv : skewT Z ⁻¹' (futProj ⁻¹' B) =ᵐ[scaleNu μ] futProj ⁻¹' B) :
    scaleNu μ (futProj ⁻¹' B) = 0 ∨ scaleNu μ (futProj ⁻¹' B)ᶜ = 0 := by
  obtain ⟨q, hq⟩ := sliceProb_ae_eq_const μ hZ hZlaw hB hinv
  set ν' := ((Measure.infinitePi fun _ : ℤ => μ).map fut).prod (volume : Measure ℝ) with hν'
  set r := ENNReal.ofReal q with hr_def
  have hcyl : ∀ C ∈ measurableCylinders (fun _ : ℕ => E), ∀ J : Set ℝ, MeasurableSet J →
      ν' (B ∩ C ×ˢ J) = r * ν' (C ×ˢ J) := fun C hC J hJ => nuPlus_inter_eq μ hZ hB hinv hq hC hJ
  have hstripν : ∀ M : ℝ, ν' ((univ : Set (ℕ → E)) ×ˢ Icc (-M) M) = ENNReal.ofReal (2 * M) := by
    intro M
    rw [hν', Measure.prod_prod, measure_univ, one_mul, Real.volume_Icc]
    congr 1
    ring
  have hstrip : ∀ M : ℝ, ν' (B ∩ (univ : Set (ℕ → E)) ×ˢ Icc (-M) M) = r * ENNReal.ofReal (2 * M) := by
    intro M
    rw [hcyl univ (univ_mem_measurableCylinders _) _ measurableSet_Icc, hstripν]
  -- the π-λ step on the strip `|c| ≤ 1` gives `r ∈ {0, 1}`
  have hr : r = 0 ∨ r = 1 := by
    set K := (univ : Set (ℕ → E)) ×ˢ Icc (-1 : ℝ) 1 with hK_def
    have hK : MeasurableSet K := MeasurableSet.univ.prod measurableSet_Icc
    have hKfin : ν' K ≠ ∞ := by
      rw [hK_def, hstripν]
      exact ENNReal.ofReal_ne_top
    have : IsFiniteMeasure (ν'.restrict K) := isFiniteMeasure_restrict.2 hKfin
    have : IsFiniteMeasure (ν'.restrict (B ∩ K)) :=
      isFiniteMeasure_restrict.2 (measure_ne_top_of_subset inter_subset_right hKfin)
    have hspan : IsCountablySpanning (measurableCylinders fun _ : ℕ => E) :=
      ⟨fun _ => univ, fun _ => univ_mem_measurableCylinders _, iUnion_const _⟩
    have heq : ν'.restrict (B ∩ K) = r • ν'.restrict K := by
      refine ext_of_generate_finite (image2 (· ×ˢ ·) (measurableCylinders fun _ : ℕ => E)
        {s : Set ℝ | MeasurableSet s}) ?_ ?_ ?_ ?_
      · exact (generateFrom_eq_prod generateFrom_measurableCylinders
          MeasurableSpace.generateFrom_measurableSet hspan isCountablySpanning_measurableSet).symm
      · exact isPiSystem_measurableCylinders.prod MeasurableSpace.isPiSystem_measurableSet
      · rintro _ ⟨C, hC, J, hJ, rfl⟩
        have hJ : MeasurableSet J := hJ
        have hCJ : MeasurableSet (C ×ˢ J) := (MeasurableSet.of_mem_measurableCylinders hC).prod hJ
        rw [Measure.restrict_apply hCJ, Measure.smul_apply, Measure.restrict_apply hCJ, smul_eq_mul]
        have e1 : C ×ˢ J ∩ (B ∩ K) = B ∩ C ×ˢ (J ∩ Icc (-1) 1) := by
          ext x
          simp only [hK_def, mem_inter_iff, mem_prod, mem_univ, true_and]
          tauto
        have e2 : C ×ˢ J ∩ K = C ×ˢ (J ∩ Icc (-1) 1) := by
          ext x
          simp only [hK_def, mem_inter_iff, mem_prod, mem_univ, true_and]
          tauto
        rw [e1, e2]
        exact hcyl C hC _ (hJ.inter measurableSet_Icc)
      · rw [Measure.restrict_apply_univ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
        exact hcyl univ (univ_mem_measurableCylinders _) _ measurableSet_Icc
    have h1 : ν' (B ∩ K) = r * ν' (B ∩ K) := by
      have := congrArg (fun m : Measure ((ℕ → E) × ℝ) => m B) heq
      simp only [Measure.restrict_apply hB, Measure.smul_apply, smul_eq_mul] at this
      rwa [← inter_assoc, inter_self] at this
    have h2 := hstrip 1
    rw [← hK_def] at h2
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    · right
      have hL0 : ENNReal.ofReal (2 * 1) ≠ 0 := by simp
      have hrL0 : r * ENNReal.ofReal (2 * 1) ≠ 0 := mul_ne_zero hr0 hL0
      have hrLtop : r * ENNReal.ofReal (2 * 1) ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      rw [h2] at h1
      have h3 : r * ENNReal.ofReal (2 * 1) * 1 = r * ENNReal.ofReal (2 * 1) * r := by
        rw [mul_one]
        calc r * ENNReal.ofReal (2 * 1) = r * (r * ENNReal.ofReal (2 * 1)) := h1
          _ = r * ENNReal.ofReal (2 * 1) * r := by ring
      exact ((ENNReal.mul_right_inj hrL0 hrLtop).1 h3).symm
  rcases hr with hr0 | hr1
  · -- `ν(A) = 0`
    left
    rw [← Measure.map_apply measurable_futProj hB, map_futProj, ← hν']
    have hcover : B = ⋃ j : ℕ, B ∩ (univ : Set (ℕ → E)) ×ˢ Icc (-(j : ℝ)) j := by
      rw [← inter_iUnion, iUnion_futStrip, inter_univ]
    rw [hcover]
    refine measure_iUnion_null fun j => ?_
    rw [hstrip, hr0, zero_mul]
  · -- `ν(Aᶜ) = 0`
    right
    rw [← preimage_compl, ← Measure.map_apply measurable_futProj hB.compl, map_futProj, ← hν']
    have hcover : Bᶜ = ⋃ j : ℕ, (univ : Set (ℕ → E)) ×ˢ Icc (-(j : ℝ)) j \ B := by
      rw [← iUnion_sdiff, iUnion_futStrip, compl_eq_univ_sdiff]
    rw [hcover]
    refine measure_iUnion_null fun j => ?_
    have hKj : MeasurableSet ((univ : Set (ℕ → E)) ×ˢ Icc (-(j : ℝ)) j) :=
      MeasurableSet.univ.prod measurableSet_Icc
    have hfin : ν' ((univ : Set (ℕ → E)) ×ˢ Icc (-(j : ℝ)) j) ≠ ∞ := by
      rw [hstripν]
      exact ENNReal.ofReal_ne_top
    rw [← sdiff_inter_self_eq_sdiff, measure_sdiff inter_subset_right (hB.inter hKj).nullMeasurableSet
      (measure_ne_top_of_subset inter_subset_right hfin), hstrip, hstripν, hr1, one_mul, tsub_self]

end Forward

/-- ERG-FWD (A20, `LM:lem3.1#appA-trivial`): future-measurable a.e.-invariant sets are null or conull.

Graph node `LM:lem3.1#appA-trivial` (contract `lm.lem3.1#appA-trivial` v1; source l. 599–607), by the route of GCR B4
(Gaussian Choquet–Deny, `ae_const_of_gaussian_harmonic`, in place of the harmonic-indicator argument). -/
theorem trivial_of_future_invariant {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (Z : E → ℝ) (hZ : Measurable Z) (hZlaw : μ.map Z = gaussianReal 0 1) {A : Set ((ℤ → E) × ℝ)}
    (hA : MeasurableSet[futureSigma E] A) (hinv : skewT Z ⁻¹' A =ᵐ[scaleNu μ] A) :
    scaleNu μ A = 0 ∨ scaleNu μ Aᶜ = 0 := by
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hA
  exact Forward.trivial_aux μ hZ hZlaw hB hinv

end LocalMeasureNonexistence.Ergodic
