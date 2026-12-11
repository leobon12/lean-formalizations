import GMCTilings.Limit.Annealed
import GMCTilings.Limit.Bridge5

/-!
# Clause (d) of Theorem 1.1: the step paths (T7, completion of the proof, (7.11.a); ruling G12)

GST-J1's transfer lemmas reduce clause (d) to `d_lu(S^ε, X^ε) → 0` in conditional probability. If `X^ε` stays in `B(0, R)` up to time `T + 1` and no edge from `B(0, R)` has length at least `a`, then `S^ε` and `X^ε` are within `a` on `[0, T + 1]`. The first event is controlled through
(1.4) and the tightness of the LBM law. The second has probability `0` along the rain for large intensities: the mesh of the retained tilings tends to `0`, and the walk moves along edges.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric Limit CadlagPath

variable {d : ℕ}

/-- The walk moves along edges. -/
theorem IsWalkLaw.ae_jumpProb_ne_zero {S : Set (Euc d)} {o : Euc d} {L : Measure (ℕ → Euc d)} (hL : IsWalkLaw S o L) (hS : S.Countable) (ho : o ∈ S)
    (hπ : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤) : ∀ᵐ x ∂L, ∀ j, jumpProb S (x j) (x (j + 1)) ≠ 0 := by
  classical
  have : Countable S := hS.to_subtype
  refine ae_all_iff.2 fun j => ?_
  let ext : (Fin (j + 2) → S) → ℕ → Euc d := fun u i => if h : i < j + 2 then (u ⟨i, h⟩ : Euc d) else o
  let N : (Fin (j + 2) → S) → Set (ℕ → Euc d) := fun u =>
    if jumpProb S (ext u j) (ext u (j + 1)) = 0 then walkCyl (j + 1) (ext u) else ∅
  have hN : ∀ u, L (N u) = 0 := by
    intro u
    by_cases hz : jumpProb S (ext u j) (ext u (j + 1)) = 0
    · simp only [N, hz, ite_true]
      have h1 := hL.cylinder (j + 1) (ext u)
      change L (walkCyl (j + 1) (ext u)) = _ at h1
      rw [h1, Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_self j)) hz, mul_zero]
    · simp [N, hz]
  have hNall : ∀ᵐ x ∂L, ∀ u, x ∉ N u := ae_all_iff.2 fun u => measure_eq_zero_iff_ae_notMem.1 (hN u)
  filter_upwards [hL.ae_mem hS ho hπ, hNall] with x hx hxN hz
  let u : Fin (j + 2) → S := fun i => ⟨x i, hx i⟩
  have he : ∀ i, i < j + 2 → ext u i = x i := fun i hi => by simp [ext, u, hi]
  refine hxN u ?_
  have hz' : jumpProb S (ext u j) (ext u (j + 1)) = 0 := by
    rw [he j (by omega), he (j + 1) (by omega)]
    exact hz
  simp only [N, hz', ite_true]
  intro i hi
  exact (he i (by omega)).symm

/-- A jump of length at least `a` from the ball of radius `R`. -/
def longEdge (d : ℕ) (R a : ℝ) : Set (ℕ → Euc d) := {x | ∃ j, ‖x j‖ < R ∧ a ≤ ‖x (j + 1) - x j‖}

lemma measurableSet_longEdge (R a : ℝ) : MeasurableSet (longEdge d R a) := by
  have : longEdge d R a = ⋃ j, {x | ‖x j‖ < R} ∩ {x | a ≤ ‖x (j + 1) - x j‖} := by
    ext x; simp [longEdge]
  rw [this]
  refine MeasurableSet.iUnion fun j => ?_
  have h1 : Measurable fun x : ℕ → Euc d => ‖x j‖ := (measurable_pi_apply j).norm
  have h2 : Measurable fun x : ℕ → Euc d => ‖x (j + 1) - x j‖ := ((measurable_pi_apply (j + 1)).sub (measurable_pi_apply j)).norm
  exact (measurableSet_lt h1 measurable_const).inter (measurableSet_le measurable_const h2)

/-- The interpolation at the times of the steps. -/
lemma interpPath_at_step {t₀ : ℝ≥0} (ht₀ : 0 < t₀) (x : ℕ → Euc d) (j : ℕ) : (interpPath t₀ x).path ((j : ℝ≥0) * t₀) = x j := by
  have h1 : ((j : ℝ≥0) * t₀) / t₀ = j := by field_simp
  change polyLine x (((j : ℝ≥0) * t₀) / t₀) = x j
  rw [h1, polyLine]
  simp

/-- **`d_lu(S, X)` is small unless `X` reaches norm `R` or the walk makes a long jump from `B(0,R)`.** -/
lemma stepFar_subset {t₀ : ℝ≥0} (ht₀ : 0 < t₀) {T : ℕ} (R : ℝ) {a a' : ℝ} (hlt : ENNReal.ofReal a' + 2⁻¹ ^ (T + 1) < ENNReal.ofReal a) :
    {x : ℕ → Euc d | ENNReal.ofReal a ≤ luDist (stepPath t₀ x) (toCadlag (interpPath t₀ x))} ⊆
      interpPath t₀ ⁻¹' reachEvent d (T + 1 : ℕ) R ∪ longEdge d R a' := by
  intro x hx
  by_contra hcon
  simp only [mem_union, mem_preimage, not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hstep : ∀ j : ℕ, (j : ℝ≥0) * t₀ ≤ (T + 1 : ℕ) → edist (x (j + 1)) (x j) ≤ ENNReal.ofReal a' := by
    intro j hj
    have hRj : ‖x j‖ < R := by
      by_contra hc
      refine h1 ⟨(j : ℝ≥0) * t₀, hj, ?_⟩
      rw [interpPath_at_step ht₀]
      exact not_lt.1 hc
    have hshort : ‖x (j + 1) - x j‖ < a' := by
      by_contra hc
      exact h2 ⟨j, hRj, not_lt.1 hc⟩
    rw [edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal hshort.le
  have hle := luDist_stepPath_interpPath_le ht₀ x hstep
  exact absurd ((show ENNReal.ofReal a ≤ _ from hx).trans hle) (not_le.2 hlt)

section Cone

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} {G : Set (Config (Euc d))}

namespace ConeData

variable (D : ConeData d γ P h G)

include D

/-- **T7 Lemma 7.9(c), along the rain:** eventually the walk makes no long jump from a fixed ball. -/
lemma tendsto_longEdge_rain (R a : ℝ) (ha : 0 < a) {ν : Measure (Euc d)} {f : DistRd d} {S : ℕ → Config (Euc d)} (hS : IsRainPath G ν S) :
    Tendsto (fun n => trajKer d γ G (f, S n) (longEdge d R a)) atTop (𝓝 0) := by
  classical
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge (max R 1)
  have hR₀1 : 1 ≤ R₀ := by
    have : (1 : ℝ) ≤ R₀ := (le_max_right _ _).trans hR₀
    exact_mod_cast this
  have hRR₀ : R ≤ R₀ := (le_max_left _ _).trans hR₀
  obtain ⟨n₀, T, hT, hfin, -, hpatch⟩ := hS.retained R₀ hR₀1
  refine (tendsto_add_atTop_iff_nat n₀).1 ?_
  refine tendsto_const_nhds.congr' ?_
  have hmesh := hT.mesh.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (half_pos ha)))
  filter_upwards [hmesh] with n hn
  have hmem := (hS.good (n + n₀)).1
  have hchain := (hS.good (n + n₀)).2
  rw [D.trajKer_of_mem hmem]
  have hpatchn : IsCompletePatch (nuclei (S (n + n₀))) (T n) (ball 0 R₀) (ball 0 (R₀ + 1)) := by
    have := hpatch n
    rwa [add_comm] at this
  set N := S (n + n₀) with hN
  have hgood := hchain.good
  have hae := hchain.walk.ae_jumpProb_ne_zero hgood.countable hgood.root_mem.1 hchain.pi
  have hmemS := hchain.walk.ae_mem hgood.countable hgood.root_mem.1 hchain.pi
  symm
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hae, hmemS] with x hx hxS hlong
  obtain ⟨j, hjR, hja⟩ := hlong
  set v := x j with hv
  set w := x (j + 1) with hw
  have hvS : v ∈ nuclei N := hxS j
  have hwS : w ∈ nuclei N := hxS (j + 1)
  have hne : w ≠ v := by
    intro he
    apply hx j
    simp [jumpProb, ← hv, ← hw, he]
  have hcond : voronoiCond (nuclei N) v w ≠ 0 := by
    intro h0
    apply hx j
    simp [jumpProb, ← hv, ← hw, hvS, hwS, hne, h0]
  have hvU : v ∈ ball (0 : Euc d) R₀ := by
    rw [mem_ball_zero_iff]
    exact hjR.trans_le hRR₀
  have hvcell : v ∈ voronoiCell (nuclei N) v := fun u _ => by simp
  obtain ⟨i, hi⟩ := hpatchn.vertex_of_meets v hvS ⟨v, hvcell, hvU⟩
  have hcarrier : ((T n).cell i).carrier = voronoiCell (nuclei N) v := by
    rw [hpatchn.patch.cell_eq i, hi]
  obtain ⟨j', hj'⟩ := hpatchn.vertex_of_neighbor i (by rw [hcarrier]; exact ⟨v, hvcell, hvU⟩) w hwS (by rwa [hi]) (by rwa [hi])
  have hcarrier' : ((T n).cell j').carrier = voronoiCell (nuclei N) w := by
    rw [hpatchn.patch.cell_eq j', hj']
  -- the common facet is nonempty, so the jump is short
  have hnonempty : (voronoiCell (nuclei N) v ∩ voronoiCell (nuclei N) w).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    apply hcond
    simp [voronoiCond, hemp]
  obtain ⟨z, hz1, hz2⟩ := hnonempty
  have hdiam : ∀ (l : (T n).V) (y : Euc d), y ∈ ((T n).cell l).carrier → ‖(T n).pos l - y‖ < a / 2 := by
    intro l y hy
    have hposm : (T n).pos l ∈ ((T n).cell l).carrier := interior_subset ((T n).toTilingData.pos_mem_interior l)
    have h1 : dist ((T n).pos l) y ≤ Metric.diam ((T n).cell l).carrier :=
      Metric.dist_le_diam_of_mem ((T n).cell l).compact.isBounded hposm hy
    have h2 : ENNReal.ofReal (Metric.diam ((T n).cell l).carrier) ≤ (T n).mesh :=
      le_iSup (fun l : (T n).V => ((T n).cell l).diamENN) l
    have h3 := h2.trans_lt hn
    rw [ENNReal.ofReal_lt_ofReal_iff (half_pos ha)] at h3
    rw [← dist_eq_norm]
    exact h1.trans_lt h3
  have h1 := hdiam i z (by rw [hcarrier]; exact hz1)
  have h2 := hdiam j' z (by rw [hcarrier']; exact hz2)
  rw [hi] at h1
  rw [hj'] at h2
  have htri : ‖w - v‖ ≤ ‖w - z‖ + ‖v - z‖ := by
    have e : w - v = (w - z) - (v - z) := by abel
    rw [e]
    exact norm_sub_le _ _
  linarith

/-- `‖x_{j+1} - x_j‖ ≥ a` from `B(0, R)` has vanishing probability under the joint law. -/
theorem tendstoZeroInProb_longEdge {pts : ℝ → Ω → Config (Euc d)} (hcox : ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P) (R a : ℝ) (ha : 0 < a) :
    TendstoZeroInProb P fun ε ω => trajKer d γ G (h ω, pts ε ω) (longEdge d R a) := by
  have hΦ : Measurable fun q : DistRd d × Config (Euc d) => trajKer d γ G q (longEdge d R a) :=
    (Measure.measurable_coe (measurableSet_longEdge R a)).comp D.measurable_trajKer
  exact D.tendstoZeroInProb_of_rain hΦ (ae_of_all _ fun ω S hS => D.tendsto_longEdge_rain R a ha hS) hcox

/-- The measurable event that dominates `d_lu(S, X) ≥ a`. -/
def stepBad (d : ℕ) (t₀ : ℝ≥0) (T : ℕ) (R a' : ℝ) : Set (ℕ → Euc d) :=
  interpPath t₀ ⁻¹' reachEvent d (T + 1 : ℕ) R ∪ longEdge d R a'

omit D in
lemma measurableSet_stepBad (t₀ : ℝ≥0) (T : ℕ) (R a' : ℝ) : MeasurableSet (stepBad d t₀ T R a') :=
  (measurable_interpPath t₀ (isClosed_reachEvent _ _).measurableSet).union (measurableSet_longEdge R a')

/-- **The annealed probability of the dominating event is small**, for a suitable radius. -/
theorem exists_radius_stepBad {pts : ℝ → Ω → Config (Euc d)} (hcox : ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P) (T : ℕ) {a' : ℝ} (ha' : 0 < a')
    {c : ℝ} (hc : 0 < c) : ∃ R : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫⁻ ω, trajKer d γ G (h ω, pts ε ω) (stepBad d (stepTime d γ (normalizer d γ (P.map h)) ε) T R a') ∂P ≤ ENNReal.ofReal c := by
  classical
  obtain ⟨L₁, hL₁m, hL₁f, hL₁⟩ := D.exists_lbmVersion
  set c₀ := c / 6 with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  set θ := ENNReal.ofReal c₀ with hθ
  have hθpos : 0 < θ := ENNReal.ofReal_pos.2 hc₀pos
  -- the radius
  let Ak : ℕ → Set Ω := fun k => {ω | θ ≤ L₁ (h ω) (reachEvent d (T + 1 : ℕ) (k : ℝ))}
  have hAkm : ∀ k, MeasurableSet (Ak k) := fun k =>
    measurableSet_le measurable_const ((Measure.measurable_coe (isClosed_reachEvent _ _).measurableSet).comp (hL₁m.comp D.cone.measurable))
  have hAk : Tendsto (fun k => P (Ak k)) atTop (𝓝 0) := by
    refine tendsto_measure_of_ae_eventually hAkm (ae_of_all _ fun ω => ?_)
    have := hL₁f (h ω)
    have hanti : Antitone fun k : ℕ => reachEvent d (T + 1 : ℕ) (k : ℝ) := by
      intro j k hjk f hf
      obtain ⟨t, ht, hR⟩ := hf
      exact ⟨t, ht, le_trans (by exact_mod_cast hjk) hR⟩
    have hinter : ⋂ k : ℕ, reachEvent d (T + 1 : ℕ) (k : ℝ) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun f hf => ?_
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := ((T + 1 : ℕ) : ℝ≥0))).exists_bound_of_continuousOn
        f.path.continuous.continuousOn
      obtain ⟨k, hk⟩ := exists_nat_gt C
      obtain ⟨t, ht, hR⟩ := mem_iInter.1 hf k
      exact absurd (hC t ⟨zero_le, ht⟩) (not_le.2 (lt_of_lt_of_le hk hR))
    have hlim := tendsto_measure_iInter_atTop (μ := L₁ (h ω))
      (fun k : ℕ => (isClosed_reachEvent ((T + 1 : ℕ) : ℝ≥0) (k : ℝ)).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hinter, measure_empty] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds hθpos)] with k hk hmem
    exact absurd hmem (not_le.2 hk)
  obtain ⟨k, hk⟩ := (hAk.eventually (gt_mem_nhds hθpos)).exists
  set R : ℝ := (k : ℝ) + 1 with hR
  refine ⟨R, ?_⟩
  -- the closeness of the laws
  have hsmallpos : 0 < (2⁻¹ : ℝ≥0∞) ^ (T + 1) := ENNReal.pow_pos (by simp) _
  have hsmalltop : (2⁻¹ : ℝ≥0∞) ^ (T + 1) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  set δ := min c₀ ((2⁻¹ : ℝ≥0∞) ^ (T + 1)).toReal with hδ
  have hδpos : 0 < δ := lt_min hc₀pos (ENNReal.toReal_pos hsmallpos.ne' hsmalltop)
  have hδsmall : ENNReal.ofReal δ ≤ 2⁻¹ ^ (T + 1) := by
    rw [← ENNReal.ofReal_toReal hsmalltop]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  have hδc : ENNReal.ofReal δ ≤ θ := ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hd₁ := D.tendstoZeroInProb_interp hcox δ hδpos
  have hlong := D.tendstoZeroInProb_longEdge hcox R a' ha' c₀ hc₀pos
  filter_upwards [hd₁.eventually (gt_mem_nhds hθpos), hlong.eventually (gt_mem_nhds hθpos), self_mem_nhdsWithin] with ε h1 h2 hε
  have hε' : 0 < ε := hε
  set t₀ := stepTime d γ (normalizer d γ (P.map h)) ε with ht₀
  set bad : Set Ω := Ak k ∪ {ω | ENNReal.ofReal δ ≤ levyProkhorovEDist (interpWalkLaw (nuclei (pts ε ω)) t₀) (lbmLaw (gmc (alpha d γ) (h ω)))} ∪
    {ω | θ ≤ trajKer d γ G (h ω, pts ε ω) (longEdge d R a')} with hbad
  have hbadP : P bad ≤ θ + θ + θ :=
    (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add hk.le h1.le)) h2.le)
  set hull := toMeasurable P bad with hhull
  have hhullm : MeasurableSet hull := measurableSet_toMeasurable _ _
  have hhullP : P hull ≤ θ + θ + θ := by rw [hhull, measure_toMeasurable]; exact hbadP
  have hbound : ∀ᵐ ω ∂P, trajKer d γ G (h ω, pts ε ω) (stepBad d t₀ T R a') ≤ (θ + θ + θ) + hull.indicator 1 ω := by
    filter_upwards [D.ae_pts_mem hε' (hcox ε hε'), hL₁] with ω hG hL₁ω
    have hprob := (D.isWalkLaw hG).prob
    rw [D.trajKer_of_mem hG] at *
    by_cases hω : ω ∈ hull
    · simp only [hω, indicator_of_mem, Pi.one_apply]
      exact prob_le_one.trans le_add_self
    · have hnb : ω ∉ bad := fun hb => hω (subset_toMeasurable P bad hb)
      simp only [hbad, mem_union, not_or, mem_ofPred_eq, not_le] at hnb
      obtain ⟨⟨hnA, hnd⟩, hnl⟩ := hnb
      rw [D.trajKer_of_mem hG] at hnl
      simp only [Ak, mem_ofPred_eq, not_le, hL₁ω] at hnA
      refine le_trans ?_ le_self_add
      have hfirst : walkTrajLaw (nuclei (pts ε ω)) (interpPath t₀ ⁻¹' reachEvent d (T + 1 : ℕ) R) ≤ θ + θ := by
        have hmeasR : MeasurableSet (reachEvent d (T + 1 : ℕ) R) := (isClosed_reachEvent _ _).measurableSet
        have hmap : walkTrajLaw (nuclei (pts ε ω)) (interpPath t₀ ⁻¹' reachEvent d (T + 1 : ℕ) R) =
            interpWalkLaw (nuclei (pts ε ω)) t₀ (reachEvent d (T + 1 : ℕ) R) :=
          (Measure.map_apply (measurable_interpPath t₀) hmeasR).symm
        rw [hmap]
        have hstep := left_measure_le_of_levyProkhorovEDist_lt hnd hmeasR
        rw [ENNReal.toReal_ofReal hδpos.le] at hstep
        refine hstep.trans (add_le_add ?_ hδc)
        have hsubR : thickening δ (reachEvent d (T + 1 : ℕ) R) ⊆ reachEvent d (T + 1 : ℕ) (k : ℝ) := by
          intro g hg
          rw [mem_thickening_iff_infEDist_lt, infEDist_lt_iff] at hg
          obtain ⟨f, hf, hgf⟩ := hg
          have := reach_of_close hf (hgf.trans_le hδsmall)
          have hRk : R - 1 = k := by rw [hR]; ring
          rwa [hRk] at this
        exact (measure_mono hsubR).trans hnA.le
      refine (measure_union_le _ _).trans ?_
      exact add_le_add hfirst hnl.le
  calc ∫⁻ ω, trajKer d γ G (h ω, pts ε ω) (stepBad d t₀ T R a') ∂P
      ≤ ∫⁻ ω, (θ + θ + θ) + hull.indicator 1 ω ∂P := lintegral_mono_ae hbound
    _ = (θ + θ + θ) + P hull := by
        rw [lintegral_add_right _ (measurable_one.indicator hhullm), lintegral_const, measure_univ, mul_one, lintegral_indicator_one hhullm]
    _ ≤ (θ + θ + θ) + (θ + θ + θ) := by gcongr
    _ = ENNReal.ofReal c := by
        have : c = c₀ + c₀ + c₀ + (c₀ + c₀ + c₀) := by rw [hc₀]; ring
        rw [this, hθ]
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add hc₀pos.le hc₀pos.le]

omit D in
/-- The two levels of `d_lu(S, X)`, by the choice of the time horizon. -/
lemma exists_horizon {a : ℝ} (ha : 0 < a) : ∃ (T : ℕ) (a' : ℝ), 0 < a' ∧ ENNReal.ofReal a' + 2⁻¹ ^ (T + 1) < ENNReal.ofReal a := by
  have hpos : 0 < ENNReal.ofReal (a / 2) := ENNReal.ofReal_pos.2 (half_pos ha)
  obtain ⟨T, hT⟩ : ∃ T : ℕ, (2⁻¹ : ℝ≥0∞) ^ (T + 1) < ENNReal.ofReal (a / 2) := by
    have h0 := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ≥0∞)) (by simp [ENNReal.inv_lt_one])
    exact (((tendsto_add_atTop_iff_nat 1).2 h0).eventually (gt_mem_nhds hpos)).exists
  refine ⟨T, a / 2, half_pos ha, ?_⟩
  have hsum : ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2) = ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_add (half_pos ha).le (half_pos ha).le, add_halves]
  rw [← hsum]
  exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hT

/-- **`d_lu(S^ε, X^ε) → 0` in the conditional probability given `(h, P^ε)`.** -/
theorem tendstoZeroInProb_stepFar {pts : ℝ → Ω → Config (Euc d)} (hcox : ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P) {a : ℝ} (ha : 0 < a) :
    TendstoZeroInProb P fun ε ω => walkTrajLaw (nuclei (pts ε ω))
      {x | ENNReal.ofReal a ≤ luDist (stepPath (stepTime d γ (normalizer d γ (P.map h)) ε) x) (toCadlag (interpPath (stepTime d γ (normalizer d γ (P.map h)) ε) x))} := by
  intro θ hθ
  obtain ⟨T, a', ha', hlt⟩ := exists_horizon ha
  refine ENNReal.tendsto_nhds_zero.2 fun τ hτ => ?_
  by_cases hτtop : τ = ⊤
  · simp [hτtop]
  have hτr : 0 < τ.toReal := ENNReal.toReal_pos hτ.ne' hτtop
  obtain ⟨R, hR⟩ := D.exists_radius_stepBad hcox T ha' (c := θ * τ.toReal) (by positivity)
  filter_upwards [hR, self_mem_nhdsWithin] with ε hY hε
  have hε' : 0 < ε := hε
  obtain ⟨ht₀, -⟩ := D.stepTime_spec hε'
  set t₀ := stepTime d γ (normalizer d γ (P.map h)) ε with ht₀def
  have hxpos : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.2 hθ).ne'
  have hm : Measurable fun ω => trajKer d γ G (h ω, pts ε ω) (stepBad d t₀ T R a') :=
    (Measure.measurable_coe (measurableSet_stepBad t₀ T R a')).comp (D.measurable_trajKer.comp (D.cone.measurable.prodMk (hcox ε hε').measurable))
  have hMarkov := meas_ge_le_lintegral_div (μ := P) hm.aemeasurable hxpos ENNReal.ofReal_ne_top
  have hsub : {ω | ENNReal.ofReal θ ≤ walkTrajLaw (nuclei (pts ε ω)) {x | ENNReal.ofReal a ≤ luDist (stepPath t₀ x) (toCadlag (interpPath t₀ x))}} ≤ᵐ[P]
      {ω | ENNReal.ofReal θ ≤ trajKer d γ G (h ω, pts ε ω) (stepBad d t₀ T R a')} := by
    filter_upwards [D.ae_pts_mem hε' (hcox ε hε')] with ω hG hmem
    rw [D.trajKer_of_mem hG]
    exact (show ENNReal.ofReal θ ≤ _ from hmem).trans (measure_mono (stepFar_subset ht₀ R hlt))
  refine (measure_mono_ae hsub).trans (hMarkov.trans ?_)
  calc _ ≤ ENNReal.ofReal (θ * τ.toReal) / ENNReal.ofReal θ := ENNReal.div_le_div_right hY _
    _ = τ := by
        rw [ENNReal.ofReal_mul hθ.le, ENNReal.ofReal_toReal hτtop, mul_comm, mul_div_assoc,
          ENNReal.div_self hxpos ENNReal.ofReal_ne_top, mul_one]

/-- A.e. measurability of the walk law in the configuration, T1 Lemma 1.S(a). -/
lemma ae_aemeasurable_walkTrajLaw {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, AEMeasurable (fun N => walkTrajLaw (nuclei N)) (pppLaw (poissonIntensity γ ε (h ω))) := by
  filter_upwards [D.good_full] with ω h1
  have hGN : ∀ᵐ N ∂pppLaw (poissonIntensity γ ε (h ω)), N ∈ G :=
    measure_eq_zero_iff_ae_notMem.1 (h1 ε⁻¹ (inv_pos.2 hε)) |>.mono fun _ hN => not_not.1 hN
  have hm : Measurable fun N : Config (Euc d) => trajKer d γ G (h ω, N) := D.measurable_trajKer.comp measurable_prodMk_left
  refine hm.aemeasurable.congr ?_
  filter_upwards [hGN] with N hN
  exact D.trajKer_of_mem hN _

/-- **`d_lu(S^ε, X^ε) → 0` in the conditional probability given `h`.** -/
theorem tendstoZeroInProb_stepFar_annealed {pts : ℝ → Ω → Config (Euc d)} (hcox : ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P) {a : ℝ} (ha : 0 < a) :
    TendstoZeroInProb P fun ε ω => annealedTrajLaw (poissonIntensity γ ε (h ω))
      {x | ENNReal.ofReal a ≤ luDist (stepPath (stepTime d γ (normalizer d γ (P.map h)) ε) x) (toCadlag (interpPath (stepTime d γ (normalizer d γ (P.map h)) ε) x))} := by
  intro θ hθ
  obtain ⟨T, a', ha', hlt⟩ := exists_horizon ha
  refine ENNReal.tendsto_nhds_zero.2 fun τ hτ => ?_
  by_cases hτtop : τ = ⊤
  · simp [hτtop]
  have hτr : 0 < τ.toReal := ENNReal.toReal_pos hτ.ne' hτtop
  obtain ⟨R, hR⟩ := D.exists_radius_stepBad hcox T ha' (c := θ * τ.toReal) (by positivity)
  filter_upwards [hR, self_mem_nhdsWithin] with ε hY hε
  have hε' : 0 < ε := hε
  obtain ⟨ht₀, -⟩ := D.stepTime_spec hε'
  set t₀ := stepTime d γ (normalizer d γ (P.map h)) ε with ht₀def
  have hxpos : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.2 hθ).ne'
  have hE := measurableSet_stepBad (d := d) t₀ T R a'
  have hk : Measurable fun f : DistRd d => pppLaw (poissonIntensity γ ε f) := D.measurable_pppLaw_smul _ ENNReal.ofReal_ne_top γ
  have hp : ∀ f : DistRd d, IsProbabilityMeasure (pppLaw (poissonIntensity γ ε f)) := fun f => D.pppLaw_prob _ ENNReal.ofReal_ne_top f γ
  have hg : Measurable fun q : DistRd d × Config (Euc d) => trajKer d γ G q (stepBad d t₀ T R a') :=
    (Measure.measurable_coe hE).comp D.measurable_trajKer
  let κ : Kernel (DistRd d) (Config (Euc d)) := ⟨fun f => pppLaw (poissonIntensity γ ε f), hk⟩
  have : IsMarkovKernel κ := ⟨hp⟩
  have hinner : Measurable fun f : DistRd d => ∫⁻ N, trajKer d γ G (f, N) (stepBad d t₀ T R a') ∂κ f :=
    Measurable.lintegral_kernel_prod_right' (κ := κ) hg
  set F : Ω → ℝ≥0∞ := fun ω => ∫⁻ N, trajKer d γ G (h ω, N) (stepBad d t₀ T R a') ∂pppLaw (poissonIntensity γ ε (h ω)) with hF
  have hFm : Measurable F := hinner.comp D.cone.measurable
  have hFint : ∫⁻ ω, F ω ∂P = ∫⁻ ω, trajKer d γ G (h ω, pts ε ω) (stepBad d t₀ T R a') ∂P :=
    ((hcox ε hε').lintegral_eq D.cone.measurable hk hp hg).symm
  have hMarkov := meas_ge_le_lintegral_div (μ := P) hFm.aemeasurable hxpos ENNReal.ofReal_ne_top
  have hsub : {ω | ENNReal.ofReal θ ≤ annealedTrajLaw (poissonIntensity γ ε (h ω)) {x | ENNReal.ofReal a ≤ luDist (stepPath t₀ x) (toCadlag (interpPath t₀ x))}} ≤ᵐ[P]
      {ω | ENNReal.ofReal θ ≤ F ω} := by
    filter_upwards [D.ae_aemeasurable_walkTrajLaw hε', D.good_full] with ω hae hfull hmem
    have hle : annealedTrajLaw (poissonIntensity γ ε (h ω)) (stepBad d t₀ T R a') = F ω := by
      rw [annealedTrajLaw, Measure.bind_apply hE hae]
      refine lintegral_congr_ae ?_
      have hGN : ∀ᵐ N ∂pppLaw (poissonIntensity γ ε (h ω)), N ∈ G :=
        measure_eq_zero_iff_ae_notMem.1 (hfull ε⁻¹ (inv_pos.2 hε')) |>.mono fun _ hN => not_not.1 hN
      filter_upwards [hGN] with N hN
      rw [D.trajKer_of_mem hN]
    change ENNReal.ofReal θ ≤ F ω
    rw [← hle]
    exact (show ENNReal.ofReal θ ≤ _ from hmem).trans (measure_mono (stepFar_subset ht₀ R hlt))
  refine (measure_mono_ae hsub).trans (hMarkov.trans ?_)
  rw [hFint]
  calc _ ≤ ENNReal.ofReal (θ * τ.toReal) / ENNReal.ofReal θ := ENNReal.div_le_div_right hY _
    _ = τ := by
        rw [ENNReal.ofReal_mul hθ.le, ENNReal.ofReal_toReal hτtop, mul_comm, mul_div_assoc,
          ENNReal.div_self hxpos ENNReal.ofReal_ne_top, mul_one]

/-- **Clause (d), quenched.** -/
theorem tendstoZeroInProb_step {pts : ℝ → Ω → Config (Euc d)} (hcox : ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P) :
    TendstoZeroInProb P fun ε ω => levyProkhorovEDist (stepWalkLaw (nuclei (pts ε ω)) (stepTime d γ (normalizer d γ (P.map h)) ε))
      ((lbmLaw (gmc (alpha d γ) (h ω))).map toCadlag) :=
  tendstoInProb_stepWalkLaw (fun ε ω => nuclei (pts ε ω)) (fun ε => stepTime d γ (normalizer d γ (P.map h)) ε)
    (fun _ ω => lbmLaw (gmc (alpha d γ) (h ω))) (D.tendstoZeroInProb_interp hcox) fun _ ha => D.tendstoZeroInProb_stepFar hcox ha

/-- **Clause (d), annealed.** -/
theorem tendstoZeroInProb_stepAnnealed {pts : ℝ → Ω → Config (Euc d)} (hcox : ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P) :
    TendstoZeroInProb P fun ε ω => levyProkhorovEDist (annealedStepLaw (poissonIntensity γ ε (h ω)) (stepTime d γ (normalizer d γ (P.map h)) ε))
      ((lbmLaw (gmc (alpha d γ) (h ω))).map toCadlag) := by
  have hmeas : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ ω ∂P, AEMeasurable (fun N => walkTrajLaw (nuclei N)) (pppLaw (poissonIntensity γ ε (h ω))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact D.ae_aemeasurable_walkTrajLaw hε
  exact tendstoInProb_annealedStepLaw (fun ε ω => poissonIntensity γ ε (h ω)) (fun ε => stepTime d γ (normalizer d γ (P.map h)) ε)
    (fun _ ω => lbmLaw (gmc (alpha d γ) (h ω))) hmeas (D.tendstoZeroInProb_annealed hcox) fun _ ha => D.tendstoZeroInProb_stepFar_annealed hcox ha

end ConeData

end Cone

end GMCTilings
