import PositiveQMetric.S20.Inputs
import PositiveQMetric.Metric.LowerSemicontinuous
import PositiveQMetric.S11.CompactSeparation
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic

/-!
# Convergence of nonsingular window anchors

SV-20.1, Lemma 13.38, paper p. 89, text lines 4699–4710.
All internal distances are V-0's actual length distances. The sole external
input is the bounded-path conclusion of Lemma 13.12, named in `Inputs`.
One may first shorten the parameter window; its speed bound then controls
the retained stub without any continuity assumption on the inverse modulus
away from zero.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

/-- The length estimate used on retained subwindows. -/
theorem s20_len_le_of_lipschitz {X : Type*} (E : ExtMetric X)
    {P : ℝ → X} {a b : ℝ} {L : ℝ≥0}
    (hP : LipschitzOnWith L (E.pt ∘ P) (Icc a b)) :
    E.len P a b ≤ ENNReal.ofReal ((L : ℝ) * (b - a)) := by
  have h := hP.comp_eVariationOn_le (g := id) (s := Icc a b) (fun _ ht => ht)
  rw [Function.comp_id, eVariationOn_id_Icc] at h
  change eVariationOn (E.pt ∘ P) (Icc a b) ≤ _
  rw [ENNReal.ofReal_mul (show 0 ≤ (L : ℝ) from L.property), ENNReal.ofReal_coe_nnreal]
  exact h

/-- Lower semicontinuity retains a fixed speed bound at a pointwise limit. -/
theorem s20_limit_speed_bound {X : Type*} [TopologicalSpace X] (E : LSCMetric X)
    {Pn : ℕ → ℝ → X} {P : ℝ → X} {J : Set ℝ} {L : ℝ≥0}
    (hlim : ∀ t ∈ J, Tendsto (fun n => Pn n t) atTop (𝓝 (P t)))
    (hLip : ∀ n, LipschitzOnWith L (E.toExtMetric.pt ∘ Pn n) J)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    E (P s, P t) ≤ ENNReal.ofReal ((L : ℝ) * dist s t) := by
  have hpair := (hlim s hs).prodMk_nhds (hlim t ht)
  have hgraph := hpair.prodMk_nhds
    (tendsto_const_nhds (x := ENNReal.ofReal ((L : ℝ) * dist s t)))
  apply E.lowerSemicontinuous.isClosed_epigraph.mem_of_tendsto hgraph
  apply Eventually.of_forall
  intro n
  have h := hLip n hs ht
  have hed : edist ((E.toExtMetric.pt ∘ Pn n) s) ((E.toExtMetric.pt ∘ Pn n) t) =
      E (Pn n s, Pn n t) := rfl
  rw [hed, edist_dist] at h
  change E (Pn n s, Pn n t) ≤ ENNReal.ofReal ((L : ℝ) * dist s t)
  rw [ENNReal.ofReal_mul (show 0 ≤ (L : ℝ) from L.property), ENNReal.ofReal_coe_nnreal]
  exact h

/-- An inverse modulus vanishing at zero forces every pointwise limit to be
injective, without passing it through discontinuities at positive radii. -/
theorem s20_limit_injective {X : Type*} [MetricSpace X]
    {Pn : ℕ → ℝ → X} {P : ℝ → X} {J : Set ℝ}
    {ω : ℝ≥0 → ℝ≥0} (hω : Tendsto ω (𝓝 0) (𝓝 0))
    (hlim : ∀ t ∈ J, Tendsto (fun n => Pn n t) atTop (𝓝 (P t)))
    (hinv : ∀ n, ∀ s ∈ J, ∀ t ∈ J, nndist s t ≤ ω (nndist (Pn n s) (Pn n t))) :
    InjOn P J := by
  intro s hs t ht hst
  have hd : Tendsto (fun n => nndist (Pn n s) (Pn n t)) atTop (𝓝 0) := by
    simpa only [hst, nndist_self] using (hlim s hs).nndist (hlim t ht)
  have hle : nndist s t ≤ 0 := ge_of_tendsto (hω.comp hd)
    (Eventually.of_forall fun n => hinv n s hs t ht)
  exact nndist_eq_zero.mp (le_antisymm hle bot_le)

/-- Internal access along a Lipschitz subwindow, in either direction. -/
theorem s20_internal_le_of_lipschitz {X : Type*} (E : ExtMetric X)
    {P : ℝ → X} {U : Set X} {I : Set ℝ} {L : ℝ≥0}
    (hLip : LipschitzOnWith L (E.pt ∘ P) I) (hU : MapsTo P I U)
    {s t : ℝ} (hst : Icc (min s t) (max s t) ⊆ I) :
    internalEDist (E.pt '' U) (E.pt (P s)) (E.pt (P t)) ≤
      ENNReal.ofReal ((L : ℝ) * dist s t) := by
  have hforward : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ I →
      internalEDist (E.pt '' U) (E.pt (P a)) (E.pt (P b)) ≤
        ENNReal.ofReal ((L : ℝ) * (b - a)) := by
    intro a b hab hsub
    exact (internalEDist_le_curveLength (Y := E.pt '' U) hab (hLip.mono hsub).continuousOn
      (fun u hu => ⟨P u, hU (hsub hu), rfl⟩)).trans
        (s20_len_le_of_lipschitz E (hLip.mono hsub))
  rcases le_total s t with h | h
  · have h' := hforward s t h (by simpa [min_eq_left h, max_eq_right h] using hst)
    simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h), neg_sub] using h'
  · rw [internalEDist_comm]
    have h' := hforward t s h (by simpa [min_eq_right h, max_eq_left h] using hst)
    simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)] using h'

#print axioms s20_len_le_of_lipschitz
#print axioms s20_limit_speed_bound
#print axioms s20_limit_injective
#print axioms s20_internal_le_of_lipschitz

/-- Lemma 13.38 (SV-20.1), with precisely the bounded-path germ conclusion
of Lemma 13.12 exposed as its external input. The modulus is nondecreasing
and tends to zero on the nonnegative radius carrier. -/
theorem window_anchor_converges {d : ℕ} (E : LSCMetric (Space d))
    (haccess : BoundedPathGermAccessInput E.toExtMetric)
    {O K : Set (Space d)} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {h : ℝ} (hh : 0 < h) (L : ℝ≥0)
    (ω : ℝ≥0 → ℝ≥0) (_hωmono : Monotone ω) (hωzero : Tendsto ω (𝓝 0) (𝓝 0))
    (Pn : ℕ → ℝ → Space d) (P : ℝ → Space d)
    (hPK : ∀ n, MapsTo (Pn n) (Icc (-h) h) K)
    (hunif : TendstoUniformlyOn Pn P atTop (Icc (-h) h))
    (hLip : ∀ n, LipschitzOnWith L (E.toExtMetric.pt ∘ Pn n) (Icc (-h) h))
    (hinv : ∀ n, ∀ s ∈ Icc (-h) h, ∀ t ∈ Icc (-h) h,
      nndist s t ≤ ω (nndist (Pn n s) (Pn n t))) :
    Tendsto (fun n => internalEDist (E.toExtMetric.pt '' O)
      (E.toExtMetric.pt (Pn n 0)) (E.toExtMetric.pt (P 0))) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) ∈ Icc (-h) h := ⟨by linarith, hh.le⟩
  have hlim : ∀ t ∈ Icc (-h) h, Tendsto (fun n => Pn n t) atTop (𝓝 (P t)) :=
    fun t ht => hunif.tendsto_at ht
  have hinj := s20_limit_injective hωzero hlim hinv
  have hxK : P 0 ∈ K := hK.isClosed.mem_of_tendsto (hlim 0 h0)
    (Eventually.of_forall fun n => hPK n h0)
  have hxO : P 0 ∈ O := hKO hxK
  have haccess' := germAccessInput_of_boundedPathGermAccess E.toExtMetric haccess
  suffices hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      internalEDist (E.toExtMetric.pt '' O)
        (E.toExtMetric.pt (Pn n 0)) (E.toExtMetric.pt (P 0)) ≤ ENNReal.ofReal ε by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    exact (hsmall r hrR).mono fun n hn => hn.trans (by
      simpa only [ENNReal.ofReal_coe_nnreal] using hrε.le)
  intro ε hε
  let τ := min (h / 2) (ε / (4 * ((L : ℝ) + 1)))
  have hL1 : 0 < (L : ℝ) + 1 := by positivity
  have hτ : 0 < τ := lt_min (by positivity) (div_pos hε (by positivity))
  have hτh : τ ≤ h := (min_le_left _ _).trans (by linarith)
  have hτI : τ ∈ Icc (-h) h := ⟨by linarith, hτh⟩
  have hsub : Icc (0 : ℝ) τ ⊆ Icc (-h) h := Icc_subset_Icc (by linarith) hτh
  have hcost : (L : ℝ) * τ ≤ ε / 4 := by
    have ht := (le_div_iff₀ (show 0 < 4 * ((L : ℝ) + 1) by positivity)).mp
      (min_le_right (h / 2) (ε / (4 * ((L : ℝ) + 1))))
    change τ * (4 * ((L : ℝ) + 1)) ≤ ε at ht
    nlinarith
  have hyx : P τ ≠ P 0 := fun he => hτ.ne' (hinj hτI h0 he)
  have hns : E.toExtMetric.Nonsingular (P 0) := by
    refine ⟨P τ, hyx, ?_⟩
    exact (s20_limit_speed_bound E hlim hLip h0 hτI).trans_lt ENNReal.ofReal_lt_top
  let O' := O \ {P τ}
  have hO' : IsOpen O' := hO.sdiff isClosed_singleton
  have hxO' : P 0 ∈ O' := ⟨hxO, fun he => hyx (mem_singleton_iff.mp he).symm⟩
  obtain ⟨ρ, R, hρ, _, _, hRO', hgate⟩ :=
    haccess' (P 0) hns O' hO' hxO' ((L : ℝ) * τ) (ε / 2) (by positivity)
  have hyR : P τ ∉ closure (obox (P 0) R) := by
    intro hy
    exact (hRO' hy).2 (mem_singleton _)
  have hentry : ∀ᶠ n in atTop, Pn n 0 ∈ obox (P 0) ρ :=
    (hlim 0 h0).eventually ((HigherDimLFPP.DGZ.isOpen_obox _ _).mem_nhds
      (HigherDimLFPP.DGZ.mem_obox_self _ hρ))
  have hexit : ∀ᶠ n in atTop, Pn n τ ∉ closure (obox (P 0) R) :=
    (hlim τ hτI).eventually (isClosed_closure.isOpen_compl.mem_nhds hyR)
  filter_upwards [hentry, hexit] with n hnentry hnexit
  have hPL : LipschitzOnWith L (E.toExtMetric.pt ∘ Pn n) (Icc 0 τ) :=
    (hLip n).mono hsub
  have hcurve : E.toExtMetric.IsCurve (Pn n) 0 τ := ⟨hτ.le, hPL.continuousOn⟩
  have hlen : E.toExtMetric.len (Pn n) 0 τ ≤ ENNReal.ofReal ((L : ℝ) * τ) := by
    simpa only [sub_zero] using s20_len_le_of_lipschitz E.toExtMetric hPL
  obtain ⟨t, ht, hPt, hacc⟩ := hgate (Pn n) 0 τ hcurve
    (E.continuousOn_curve_of_compact_range hK hcurve (fun u hu => hPK n (hsub hu)))
    hlen ⟨0, ⟨le_rfl, hτ.le⟩, hnentry⟩
    ⟨τ, ⟨hτ.le, le_rfl⟩, fun he => hnexit (subset_closure he)⟩
  have hstub : internalEDist (E.toExtMetric.pt '' O)
      (E.toExtMetric.pt (Pn n 0)) (E.toExtMetric.pt (Pn n t)) ≤
        ENNReal.ofReal (ε / 4) := by
    have hstub' := s20_internal_le_of_lipschitz E.toExtMetric hPL
      (fun u hu => hKO (hPK n (hsub hu)))
      (s := 0) (t := t) (by simpa [min_eq_left ht.1, max_eq_right ht.1] using
        (Icc_subset_Icc le_rfl ht.2 : Icc (0 : ℝ) t ⊆ Icc 0 τ))
    apply hstub'.trans
    apply ENNReal.ofReal_le_ofReal
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left ht.2 L.property).trans hcost
  have haccO : internalEDist (E.toExtMetric.pt '' O)
      (E.toExtMetric.pt (Pn n t)) (E.toExtMetric.pt (P 0)) ≤ ENNReal.ofReal (ε / 2) :=
    (internalEDist_anti (image_mono (show O' ⊆ O from sdiff_subset)) _ _).trans hacc.le
  calc
    internalEDist (E.toExtMetric.pt '' O)
        (E.toExtMetric.pt (Pn n 0)) (E.toExtMetric.pt (P 0))
      ≤ internalEDist (E.toExtMetric.pt '' O)
          (E.toExtMetric.pt (Pn n 0)) (E.toExtMetric.pt (Pn n t)) +
        internalEDist (E.toExtMetric.pt '' O)
          (E.toExtMetric.pt (Pn n t)) (E.toExtMetric.pt (P 0)) := internalEDist_triangle _ _ _ _
    _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 2) := add_le_add hstub haccO
    _ = ENNReal.ofReal (ε / 4 + ε / 2) :=
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)

#print axioms window_anchor_converges

end PositiveQMetric
