import LQGMetric.Prob.EfronSteinCopy
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory MeasurableSpace

set_option maxHeartbeats 800000

namespace PositiveQMetric.Lit

private theorem es_infinite_pair
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {E : ℕ → Type*} [mE : ∀ i, MeasurableSpace (E i)]
    {Y : ∀ i, Ω → E i} {k : ℕ} {V : Ω → E k}
    (hY : ∀ j, Measurable (Y j)) (hV : Measurable V)
    (hYi : iIndep (fun j => (mE j).comap (Y j)) P)
    (hYV : Indep (⨆ j, (mE j).comap (Y j)) ((mE k).comap V) P) :
    P.map (fun ω => ((fun j => Y j ω), V ω)) =
      (Measure.infinitePi fun j => P.map (Y j)).prod (P.map V) := by
  have hvec : Measurable fun ω j => Y j ω := measurable_pi_iff.mpr hY
  have h1 : IndepFun (fun ω j => Y j ω) V P := by
    rw [IndepFun_iff_Indep, comap_process_pi]
    exact hYV
  rw [(indepFun_iff_map_prod_eq_prod_map_map hvec.aemeasurable hV.aemeasurable).mp h1,
    (iIndepFun_iff_map_fun_eq_infinitePi_map hY).mp
      ((iIndepFun_iff_iIndep _ _ _).mpr hYi)]

private theorem es_infinite_swap
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {E : ℕ → Type*} [mE : ∀ i, MeasurableSpace (E i)]
    {Z Z' : ∀ i, Ω → E i}
    (hZ : ∀ i, Measurable (Z i)) (hZ' : ∀ i, Measurable (Z' i))
    (hind : iIndep (LQGMetric.esCopySigma Z Z') P)
    (hlaw : ∀ i, P.map (Z' i) = P.map (Z i)) (i : ℕ) :
    P.map (fun ω => ((fun j => Z j ω), Z' i ω)) =
      P.map (fun ω => (Function.update (fun j => Z j ω) i (Z' i ω), Z i ω)) := by
  have hle := LQGMetric.es_le_sigma hZ hZ'
  have hL := es_infinite_pair (Y := Z) (V := Z' i) hZ (hZ' i)
    (hind.precomp Sum.inl_injective) (by
      have hh := indep_iSup_of_disjoint hle hind (S := Set.range Sum.inl) (T := {Sum.inr i})
        (by simp [Set.disjoint_left])
      simpa only [iSup_range, Set.mem_singleton_iff, iSup_iSup_eq_left,
        LQGMetric.esCopySigma, Sum.elim_inl, Sum.elim_inr] using hh)
  have hY : ∀ j, Measurable (Function.update Z i (Z' i) j) := by
    intro j
    by_cases h : j = i
    · subst h; simpa using hZ' j
    · simpa [Function.update_of_ne h] using hZ j
  have hfam : (fun j => (mE j).comap (Function.update Z i (Z' i) j)) =
      LQGMetric.esCopySigma Z Z' ∘ LQGMetric.esSwapIdx i :=
    funext (LQGMetric.es_comap_update Z Z' i)
  have hR := es_infinite_pair (Y := Function.update Z i (Z' i)) (V := Z i) hY (hZ i)
    (by rw [hfam]; exact hind.precomp (LQGMetric.esSwapIdx_injective i)) (by
      have hh := indep_iSup_of_disjoint hle hind (S := Set.range (LQGMetric.esSwapIdx i))
        (T := {Sum.inl i}) (by
          rw [Set.disjoint_singleton_right]
          rintro ⟨j, hj⟩
          unfold LQGMetric.esSwapIdx at hj
          by_cases h : j = i <;> simp_all)
      simpa only [LQGMetric.es_comap_update, iSup_range,
        Set.mem_singleton_iff, iSup_iSup_eq_left, LQGMetric.esCopySigma,
        Sum.elim_inl, Sum.elim_inr] using hh)
  have hv : ∀ ω, (fun j => Function.update Z i (Z' i) j ω) =
      Function.update (fun j => Z j ω) i (Z' i ω) :=
    fun ω => congrFun (LQGMetric.es_update_vec Z Z' i) ω
  simp only [hv] at hR
  rw [hL, hR, hlaw i]
  congr 2
  funext j
  by_cases h : j = i
  · subst h; simp [hlaw]
  · simp [Function.update_of_ne h]

/-- For countably many independent coordinates, the leave-one-out variance
is exactly the expectation of the new-minus-old squared positive part. -/
theorem efronStein_countable_term
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {E : ℕ → Type*} [mE : ∀ i, MeasurableSpace (E i)]
    {Z Z' : ∀ i, Ω → E i}
    (hZ : ∀ i, Measurable (Z i)) (hZ' : ∀ i, Measurable (Z' i))
    (hind : iIndep (LQGMetric.esCopySigma Z Z') P)
    (hlaw : ∀ i, P.map (Z' i) = P.map (Z i))
    {f : (∀ i, E i) → ℝ} (hf : Measurable f)
    (hF : MemLp (fun ω => f (fun i => Z i ω)) 2 P) (i : ℕ) :
    (∫ ω, (f (fun j => Z j ω) -
      P[fun ω => f (fun j => Z j ω) | ⨆ j : {j // j ≠ i}, (mE j.val).comap (Z j.val)] ω) ^ 2 ∂P) =
      ∫ ω, max (f (Function.update (fun j => Z j ω) i (Z' i ω)) -
        f (fun j => Z j ω)) 0 ^ 2 ∂P := by
  classical
  let F := fun ω => f (fun j => Z j ω)
  let F' := fun ω => f (Function.update (fun j => Z j ω) i (Z' i ω))
  have hW : Measurable[m₀] (fun ω => ((fun j => Z j ω), Z' i ω)) :=
    (measurable_pi_iff.mpr hZ).prodMk (hZ' i)
  have hW' : Measurable[m₀] (fun ω => (Function.update (fun j => Z j ω) i (Z' i ω), Z i ω)) :=
    (measurable_update'.comp hW).prodMk (hZ i)
  have hswap := es_infinite_swap hZ hZ' hind hlaw i
  have hint : ∀ φ : (∀ j, E j) × E i → ℝ, Measurable φ →
      (∫ ω, φ (Function.update (fun j => Z j ω) i (Z' i ω), Z i ω) ∂P) =
        ∫ ω, φ ((fun j => Z j ω), Z' i ω) ∂P := by
    intro φ hφ
    rw [← integral_map hW.aemeasurable hφ.aestronglyMeasurable, hswap,
      integral_map hW'.aemeasurable hφ.aestronglyMeasurable]
  have hg : Measurable (fun q : (∀ j, E j) × E i => f q.1) := hf.comp measurable_fst
  have hF' : MemLp F' 2 P := by
    have hh := (memLp_map_measure_iff hg.aestronglyMeasurable hW.aemeasurable).mpr hF
    rw [hswap] at hh
    exact (memLp_map_measure_iff hg.aestronglyMeasurable hW'.aemeasurable).mp hh
  let R := fun z : ∀ j, E j => fun j : {j // j ≠ i} => z j.val
  have hrest : Measurable R := by
    fun_prop
  let A := ⨆ j : {j // j ≠ i}, (mE j.val).comap (Z j.val)
  have hA : A ≤ m₀ := iSup_le fun j => (hZ j).comap_le
  have hset : ∀ s, MeasurableSet[A] s → ∫ ω in s, F' ω ∂P = ∫ ω in s, F ω ∂P := by
    intro s hs
    have hAc : A = MeasurableSpace.comap (fun ω (j : {j // j ≠ i}) => Z j.val ω)
        MeasurableSpace.pi := (comap_process_pi _).symm
    rw [hAc] at hs
    obtain ⟨t, ht, rfl⟩ := measurableSet_comap.mp hs
    rw [← integral_indicator (hA _ (hAc.symm ▸ measurableSet_comap.mpr ⟨t, ht, rfl⟩))]
    rw [← integral_indicator (hA _ (hAc.symm ▸ measurableSet_comap.mpr ⟨t, ht, rfl⟩))]
    have hh := hint (fun q => (R ⁻¹' t).indicator (fun z => f z) q.1)
      ((hf.indicator (hrest ht)).comp measurable_fst)
    have hupdate : ∀ ω, (fun j : {j // j ≠ i} =>
        Function.update (fun k => Z k ω) i (Z' i ω) j.val) =
        fun j : {j // j ≠ i} => Z j.val ω := by
      intro ω
      funext j
      exact Function.update_of_ne j.property _ _
    convert hh using 1 <;> apply integral_congr_ae <;> filter_upwards [] with ω
    · change (if (fun j : {j // j ≠ i} => Z j.val ω) ∈ t then F' ω else 0) =
        (if R (Function.update (fun j => Z j ω) i (Z' i ω)) ∈ t then F' ω else 0)
      rw [show R (Function.update (fun j => Z j ω) i (Z' i ω)) =
        (fun j : {j // j ≠ i} => Z j.val ω) from hupdate ω]
    · rfl
  have hFm : StronglyMeasurable[A ⊔ (mE i).comap (Z i)] F := by
    apply (hf.comp (LQGMetric.es_measurable_vec (Y := Z) ?_)).stronglyMeasurable
    intro j
    by_cases h : j = i
    · subst h; exact le_sup_right
    · exact (le_iSup (fun j : {j // j ≠ i} => (mE j.val).comap (Z j.val)) ⟨j,h⟩).trans le_sup_left
  have hF'm : StronglyMeasurable[A ⊔ (mE i).comap (Z' i)] F' := by
    have hv : Measurable[A ⊔ (mE i).comap (Z' i)]
        (fun ω j => Function.update Z i (Z' i) j ω) := by
      apply LQGMetric.es_measurable_vec
      intro j
      rw [LQGMetric.es_comap_update]
      unfold LQGMetric.esSwapIdx
      split_ifs with h
      · subst h; exact le_sup_right
      · exact (le_iSup (fun j : {j // j ≠ i} => (mE j.val).comap (Z j.val)) ⟨j,h⟩).trans
          le_sup_left
    rw [LQGMetric.es_update_vec] at hv
    exact (hf.comp hv).stronglyMeasurable
  have hind' : Indep ((mE i).comap (Z' i)) (A ⊔ (mE i).comap (Z i)) P := by
    have hh := indep_iSup_of_disjoint (LQGMetric.es_le_sigma hZ hZ') hind
      (S := {Sum.inr i}) (T := Set.range Sum.inl) (by simp)
    simp only [iSup_range, Set.mem_singleton_iff, iSup_iSup_eq_left] at hh
    apply indep_of_indep_of_le_right hh
    exact sup_le (iSup_le fun j => le_iSup (fun j => LQGMetric.esCopySigma Z Z' (Sum.inl j)) j.val)
      (le_iSup (fun j => LQGMetric.esCopySigma Z Z' (Sum.inl j)) i)
  have hidentity := LQGMetric.es_resample_identity hA (hZ i).comap_le (hZ' i).comap_le
    hind' hFm hF'm hF hF' (hint _ (hg.pow_const 2)) hset
  have hsymm := hint (fun q => max (f (Function.update q.1 i q.2) - f q.1) 0 ^ 2)
    (((hf.comp measurable_update').sub hg).max measurable_const |>.pow_const 2)
  have hback : ∀ ω, Function.update (Function.update (fun j => Z j ω) i (Z' i ω)) i (Z i ω) =
      fun j => Z j ω := fun ω => by rw [Function.update_idem]; exact Function.update_eq_self i _
  simp only [hback] at hsymm
  exact hidentity.trans (LQGMetric.es_half_sq_eq_posPart_sq hF hF' hsymm.symm)

end PositiveQMetric.Lit
