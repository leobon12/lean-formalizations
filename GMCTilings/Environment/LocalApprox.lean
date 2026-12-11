import GMCTilings.Environment.GoodScale
import GMCTilings.Environment.Ergodicity

/-!
# Step 1 of T5 Theorem 6.5: local approximation (Definition 6.M and Lévy's upward theorem)

* `regPair_of_mem_goodPair`, `simPair_zero_mem_goodPair`: good environments are regular, and stay good under dilations about `0`;
* `locs k p = (𝐋_0(0), …, 𝐋_k(0))`, the local data up to rank `k`, and the filtration `locFiltration` they generate;
* `nfb`: a version of the normal form which is measurable for `⨆_k σ(locs k)` and equals `nf` on regular environments;
* `exists_locs_approx`: a bounded measurable invariant `F` is `L¹`-approximated, under any law carried by good environments, by
  `g ∘ locs k` with `g` bounded by the same constant and `k ≥ 2` (T5 Theorem 6.5, Step 1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi BouRabeeGwynne HigherDimLQGMetric

variable {d : ℕ}

/-! ### Good environments -/

lemma denseSphere_nonempty (hd : 1 ≤ d) : (denseSphere d).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hs : (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) ∈ sphere (0 : Euc d) 1 := by simp
  have := denseSphere_dense hs
  rw [h, closure_empty] at this
  exact this

lemma measure_univ_eq_top_of_mem_goodSet (hd : 1 ≤ d) {N : Config (Euc d)} (h : N ∈ goodSet d) : N univ = ⊤ := by
  obtain ⟨q, hq⟩ := denseSphere_nonempty hd
  exact top_le_iff.1 ((h.2.1 q hq 0).symm.le.trans (measure_mono (subset_univ _)))

lemma regPair_of_mem_goodPair (hd : 1 ≤ d) {p : EnvPair d} (hp : p ∈ goodPair d) : RegPair p :=
  ⟨hp.2, fun R => measure_closedBall_ne_top_of_mem hp.1 R, singleton_le_one_of_mem_goodSet hp.1,
    measure_univ_eq_top_of_mem_goodSet hd hp.1⟩

lemma simPair_zero_mem_goodPair (hd : 1 ≤ d) {p : EnvPair d} (hp : p ∈ goodPair d) {r : ℝ} (hr : 0 < r) :
    simPair 0 r p ∈ goodPair d :=
  ⟨map_simPt_zero_mem_goodSet hd hp.1 hr, LocFinite.simMeasure (N := p.1) hp.2 hr⟩

lemma nf_mem_goodPair (hd : 1 ≤ d) {p : EnvPair d} (hp : p ∈ goodPair d) : nf p ∈ goodPair d := by
  rw [nf_eq (regPair_of_mem_goodPair hd hp)]
  exact simPair_zero_mem_goodPair hd hp (nfScale_pos (regPair_of_mem_goodPair hd hp))

/-- An invariant function is unchanged by the normal form, on good environments. -/
lemma IsInvariantEnv.apply_nf {F : EnvPair d → ℝ} (hF : IsInvariantEnv F) (hd : 1 ≤ d) {p : EnvPair d} (hp : p ∈ goodPair d) :
    F (nf p) = F p := by
  have hreg := regPair_of_mem_goodPair hd hp
  rw [GMCTilings.Environment.nf_eq hreg]
  exact hF p hp 0 _ (nfScale_pos hreg) (simPair_zero_mem_goodPair hd hp (nfScale_pos hreg))

/-! ### The local data up to rank `k` and their filtration -/

/-- `(𝐋_0(0), …, 𝐋_k(0))`. -/
noncomputable def locs (k : ℕ) (p : EnvPair d) : Fin (k + 1) → EnvPair d := fun j => loc j p

lemma measurable_locs (k : ℕ) : Measurable (locs (d := d) k) :=
  measurable_pi_iff.2 fun j => measurable_loc (j : ℕ)

lemma locs_simPair_zero {p : EnvPair d} (hp : RegPair p) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    locs k (simPair 0 r p) = locs k p := by
  funext j
  exact loc_simPair_zero hp hr j

/-- The truncation `(x_0, …, x_k) ↦ (x_0, …, x_j)`. -/
def truncLocs {j k : ℕ} (hjk : j ≤ k) (x : Fin (k + 1) → EnvPair d) : Fin (j + 1) → EnvPair d :=
  fun i => x (Fin.castLE (by omega) i)

lemma measurable_truncLocs {j k : ℕ} (hjk : j ≤ k) : Measurable (truncLocs (d := d) hjk) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

lemma truncLocs_locs {j k : ℕ} (hjk : j ≤ k) (p : EnvPair d) : truncLocs hjk (locs k p) = locs j p := rfl

/-- The filtration of the local data. -/
noncomputable def locFiltration (d : ℕ) : MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace (EnvPair d)) where
  seq k := MeasurableSpace.comap (locs (d := d) k) inferInstance
  mono' j k hjk := by
    show MeasurableSpace.comap (locs j) inferInstance ≤ MeasurableSpace.comap (locs k) inferInstance
    rw [show (locs (d := d) j) = truncLocs hjk ∘ locs k from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_truncLocs hjk).comap_le
  le' k := (measurable_locs k).comap_le

lemma measurable_locs_filtration (k : ℕ) : Measurable[locFiltration d k] (locs (d := d) k) :=
  comap_measurable _

/-! ### A version of the normal form measurable for the local data -/

/-- The normal form, restricted to the union of the balls of the local data. -/
noncomputable def nfb (p : EnvPair d) : EnvPair d :=
  ((nf p).1.restrict (⋃ k : ℕ, eball 0 (locRad k p)), (nf p).2.restrict (⋃ k : ℕ, closedEBall 0 (locRad k p)))

lemma locRad_mono (p : EnvPair d) : Monotone fun k : ℕ => locRad k p := fun _ _ hjk => kRadE_mono hjk _ _

lemma nfb_fst_apply (p : EnvPair d) {A : Set (Euc d)} (hA : MeasurableSet A) :
    (nfb p).1 A = ⨆ k : ℕ, (loc k p).1 A := by
  simp only [nfb, loc]
  rw [Measure.restrict_apply hA, inter_iUnion]
  refine (Monotone.measure_iUnion ?_).trans ?_
  · intro j k hjk
    exact inter_subset_inter_right _ (Metric.eball_subset_eball (locRad_mono p hjk))
  · simp_rw [Measure.restrict_apply hA]

lemma nfb_snd_apply (p : EnvPair d) {A : Set (Euc d)} (hA : MeasurableSet A) :
    (nfb p).2 A = ⨆ k : ℕ, (loc k p).2 A := by
  simp only [nfb, loc]
  rw [Measure.restrict_apply hA, inter_iUnion]
  refine (Monotone.measure_iUnion ?_).trans ?_
  · intro j k hjk
    exact inter_subset_inter_right _ (Metric.closedEBall_subset_closedEBall (locRad_mono p hjk))
  · simp_rw [Measure.restrict_apply hA]

lemma measurable_nfb_iSup : Measurable[⨆ k, locFiltration d k] (nfb (d := d)) := by
  have hev : ∀ k (A : Set (Euc d)), MeasurableSet A →
      Measurable[⨆ k, locFiltration d k] (fun p : EnvPair d => (loc k p).1 A) ∧
      Measurable[⨆ k, locFiltration d k] (fun p : EnvPair d => (loc k p).2 A) := by
    intro k A hA
    have hk : Measurable[⨆ k, locFiltration d k] (locs (d := d) k) :=
      (measurable_locs_filtration k).mono (le_iSup (fun k => locFiltration d k) k) le_rfl
    have h1 : Measurable fun x : Fin (k + 1) → EnvPair d => (x ⟨k, by omega⟩).1 A :=
      (Measure.measurable_coe hA).comp (measurable_fst.comp (measurable_pi_apply _))
    have h2 : Measurable fun x : Fin (k + 1) → EnvPair d => (x ⟨k, by omega⟩).2 A :=
      (Measure.measurable_coe hA).comp (measurable_snd.comp (measurable_pi_apply _))
    exact ⟨h1.comp hk, h2.comp hk⟩
  refine Measurable.prodMk ?_ ?_
  · refine @Measure.measurable_of_measurable_coe _ _ _ (⨆ k, locFiltration d k) _ fun A hA => ?_
    have e : (fun p : EnvPair d => (nfb p).1 A) = fun p => ⨆ k : ℕ, (loc k p).1 A := funext fun p => nfb_fst_apply p hA
    show Measurable[⨆ k, locFiltration d k] fun p : EnvPair d => (nfb p).1 A
    rw [e]
    exact Measurable.iSup fun k => (hev k A hA).1
  · refine @Measure.measurable_of_measurable_coe _ _ _ (⨆ k, locFiltration d k) _ fun A hA => ?_
    have e : (fun p : EnvPair d => (nfb p).2 A) = fun p => ⨆ k : ℕ, (loc k p).2 A := funext fun p => nfb_snd_apply p hA
    show Measurable[⨆ k, locFiltration d k] fun p : EnvPair d => (nfb p).2 A
    rw [e]
    exact Measurable.iSup fun k => (hev k A hA).2

lemma iSup_locRad {p : EnvPair d} (hp : RegPair p) : ⨆ k : ℕ, locRad k p = ⊤ := by
  have hnf := hp.simPair 0 (nfScale_pos hp)
  rw [← nf_eq hp] at hnf
  exact iSup_kRadE hnf.2.1 0

lemma nfb_eq {p : EnvPair d} (hp : RegPair p) : nfb p = nf p := by
  have hU : ∀ x : Euc d, ∃ k : ℕ, edist x 0 < locRad k p := by
    intro x
    have : edist x 0 < ⨆ k : ℕ, locRad k p := by rw [iSup_locRad hp]; exact edist_lt_top x 0
    exact lt_iSup_iff.1 this
  have h1 : (⋃ k : ℕ, eball (0 : Euc d) (locRad k p)) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨k, hk⟩ := hU x
    exact ⟨k, hk⟩
  have h2 : (⋃ k : ℕ, closedEBall (0 : Euc d) (locRad k p)) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨k, hk⟩ := hU x
    exact ⟨k, hk.le⟩
  simp only [nfb, h1, h2, Measure.restrict_univ]

/-! ### Step 1: the approximation -/

/-- **T5 Theorem 6.5, Step 1.** Under a law carried by good environments, a bounded measurable invariant `F` is approximated in `L¹`
by `g ∘ locs k`, with `k ≥ 2` and `g` measurable and bounded by the same constant. -/
theorem exists_locs_approx (hd : 1 ≤ d) {μ : Measure (EnvPair d)} [IsProbabilityMeasure μ] (hgood : ∀ᵐ p ∂μ, p ∈ goodPair d)
    {F : EnvPair d → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C) (hinv : IsInvariantEnv F) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ g : (Fin (k + 1) → EnvPair d) → ℝ, Measurable g ∧ (∀ x, |g x| ≤ C) ∧
      ∫⁻ p, ‖F p - g (locs k p)‖ₑ ∂μ < η := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (0, 0))
  set g₀ : EnvPair d → ℝ := F ∘ nfb with hg₀
  have hg₀m' : Measurable[⨆ k, locFiltration d k] g₀ := hF.comp measurable_nfb_iSup
  have hg₀m : Measurable g₀ := hg₀m'.mono (iSup_le fun k => (locFiltration d).le k) le_rfl
  have hg₀b : ∀ p, |g₀ p| ≤ C := fun p => hC _
  have hg₀i : Integrable g₀ μ :=
    Integrable.of_bound hg₀m.aestronglyMeasurable C (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hg₀b p)
  have hFg₀ : ∀ᵐ p ∂μ, F p = g₀ p := by
    filter_upwards [hgood] with p hp
    simp only [hg₀, Function.comp, nfb_eq (regPair_of_mem_goodPair hd hp), hinv.apply_nf hd hp]
  have hlev := hg₀i.tendsto_eLpNorm_condExp (ℱ := locFiltration d) hg₀m'.stronglyMeasurable
  obtain ⟨k, hk, hk2⟩ := ((hlev.eventually (gt_mem_nhds hη)).and (eventually_ge_atTop 2)).exists
  have hsm : StronglyMeasurable[MeasurableSpace.comap (locs (d := d) k) inferInstance] (μ[g₀ | locFiltration d k]) :=
    stronglyMeasurable_condExp
  obtain ⟨g', hg'sm, hg'⟩ := hsm.exists_eq_measurable_comp
  have hg'm : Measurable g' := hg'sm.measurable
  refine ⟨k, hk2, fun x => max (-C) (min C (g' x)), (measurable_const.max (measurable_const.min hg'm)), fun x => ?_, ?_⟩
  · rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · have hbdd : ∀ᵐ p ∂μ, |(μ[g₀ | locFiltration d k]) p| ≤ C :=
      ae_bdd_abs_condExp_of_ae_bdd_abs (Eventually.of_forall hg₀b)
    have hae : ∀ᵐ p ∂μ, ‖F p - max (-C) (min C (g' (locs k p)))‖ₑ = ‖(μ[g₀ | locFiltration d k] - g₀) p‖ₑ := by
      filter_upwards [hbdd, hFg₀] with p hp hFp
      rw [abs_le] at hp
      have e : (μ[g₀ | locFiltration d k]) p = g' (locs k p) := by rw [hg']; rfl
      rw [e] at hp
      rw [min_eq_right hp.2, max_eq_right hp.1, hFp, Pi.sub_apply, e, ← enorm_neg, neg_sub]
    rw [lintegral_congr_ae hae, ← eLpNorm_one_eq_lintegral_enorm]
    exact hk

end GMCTilings.Environment
