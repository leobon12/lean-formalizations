import GMCTilings.Limit.Levy
import ParameterizedWalk.Path.PathSpaceTopology
import ParameterizedWalk.Frozen.StoppedPath
import GMCTilings.Prototype.Walk

/-!
# Bridge 5 of ruling G9: from stopped laws to `C([0,∞), ℝ^d)` (T7 Lemma 7.10.A, T6 Remark 7.7.b(5))

If the laws stopped at the exit from every ball converge in `d^Pr` to the same stopping of a probability law `X`, then the laws converge to `X`. No conservativity hypothesis is needed
beyond `X` being a law on `C([0,∞), ℝ^d)`: paths are bounded on `[0, T]`. The direct `d^Pr` form replaces T7's `d_BL` inequality.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings.Limit

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- The path stopped at the exit from the ball of radius `R` about the origin. -/
noncomputable def stopBall (R : ℝ) (f : PathSpace d) : PathSpace d := stoppedPath (ball 0 R) f.path

/-- The paths reaching norm `R` by time `T`. -/
def reachEvent (d : ℕ) (T : ℝ≥0) (R : ℝ) : Set (PathSpace d) := {f | ∃ t ≤ T, R ≤ ‖f.path t‖}

lemma isClosed_reachEvent (T : ℝ≥0) (R : ℝ) : IsClosed (reachEvent d T R) := by
  have hcomp : CompactSpace (Icc (0 : ℝ≥0) T) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hset : reachEvent d T R =
      Prod.snd '' {p : Icc (0 : ℝ≥0) T × PathSpace d | R ≤ ‖p.2.path p.1‖} := by
    ext f
    constructor
    · rintro ⟨t, ht, hR⟩
      exact ⟨(⟨t, zero_le, ht⟩, f), hR, rfl⟩
    · rintro ⟨⟨t, g⟩, hR, rfl⟩
      exact ⟨t, t.2.2, hR⟩
  rw [hset]
  refine isClosedMap_snd_of_compactSpace _ (isClosed_le continuous_const ?_)
  have h1 : Continuous fun p : Icc (0 : ℝ≥0) T × PathSpace d => p.2.path :=
    PathSpace.continuous_path.comp continuous_snd
  have h2 : Continuous fun p : Icc (0 : ℝ≥0) T × PathSpace d => (p.1 : ℝ≥0) :=
    continuous_subtype_val.comp continuous_fst
  exact (h1.eval h2).norm

lemma measurable_stopBall {R : ℝ} : Measurable (stopBall (d := d) R) :=
  (measurable_stoppedPath isOpen_ball).comp PathSpace.measurable_path

/-- The stopped path takes values of the path at earlier times. -/
lemma stopBall_apply_exists (R : ℝ) (f : PathSpace d) (t : ℝ≥0) : ∃ s ≤ t, (stopBall R f).path t = f.path s := by
  have h : (stopBall R f).path t = stopAt f.path (pathExitTime (ball 0 R) f.path) t := rfl
  rw [h, stopAt_apply]
  split_ifs
  · exact ⟨t, le_rfl, rfl⟩
  · exact ⟨_, min_le_left _ _, rfl⟩

/-- Before leaving the ball the stopped path is the path. -/
lemma stopBall_apply_of_forall {R : ℝ} {f : PathSpace d} {T : ℝ≥0} (h : ∀ s ≤ T, ‖f.path s‖ < R) {t : ℝ≥0} (ht : t ≤ T) :
    (stopBall R f).path t = f.path t := by
  refine stopAt_apply_of_le f.path (le_iInf fun s => ?_)
  have hs : ¬ ‖f.path s.1‖ < R := by simpa using s.2
  have hTs : T < s.1 := by
    by_contra hcon
    exact hs (h _ (not_lt.1 hcon))
  exact_mod_cast (ht.trans hTs.le)

/-- If the path reaches norm `R` by time `T`, so does the stopped path. -/
lemma reach_stopBall {R : ℝ} {f : PathSpace d} {T : ℝ≥0} (h : f ∈ reachEvent d T R) : stopBall R f ∈ reachEvent d T R := by
  classical
  obtain ⟨t₀, ht₀, hR⟩ := h
  set τ := pathExitTime (ball (0 : Euc d) R) f.path with hτ
  have hτle : τ ≤ t₀ := iInf_le_of_le ⟨t₀, by simpa using hR⟩ le_rfl
  have htop : τ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hτle
  set a := τ.toNNReal with ha
  have hτa : τ = a := (ENNReal.coe_toNNReal htop).symm
  have hle : a ≤ t₀ := by exact_mod_cast hτa ▸ hτle
  have hbefore : ∀ s < a, ‖f.path s‖ < R := by
    intro s hs
    by_contra hcon
    have : τ ≤ s := iInf_le_of_le ⟨s, by simpa using not_lt.1 hcon⟩ le_rfl
    rw [hτa] at this
    exact absurd (ENNReal.coe_le_coe.1 this) (not_le.2 hs)
  have hat : R ≤ ‖f.path a‖ := by
    by_contra hcon
    rw [not_le] at hcon
    have hcont : Continuous fun s => ‖f.path s‖ := f.path.continuous.norm
    have hev : ∀ᶠ s in 𝓝 a, ‖f.path s‖ < R := hcont.continuousAt.eventually_lt continuousAt_const hcon
    obtain ⟨b, hb, hbs⟩ := (eventually_nhds_iff_ball.1 hev : ∃ b, _) |>.imp fun b h => h
    have hbpos : (0 : ℝ) < b := hb
    let e : ℝ≥0 := Real.toNNReal (b / 2)
    have hepos : 0 < e := Real.toNNReal_pos.2 (by positivity)
    have hecoe : (e : ℝ) = b / 2 := Real.coe_toNNReal _ (by positivity)
    let c : ℝ≥0 := a + e
    have hcball : ∀ s ≤ c, s ∈ ball a b ∨ s < a := by
      intro s hs
      by_cases hsa : s < a
      · exact Or.inr hsa
      · refine Or.inl ?_
        rw [not_lt] at hsa
        have h1 : (s : ℝ) ≤ a + b / 2 := by
          rw [← hecoe]
          exact_mod_cast hs
        have h2 : (a : ℝ) ≤ s := by exact_mod_cast hsa
        rw [mem_ball, NNReal.dist_eq, abs_of_nonneg (by linarith)]
        linarith
    have hall : ∀ s ≤ c, ‖f.path s‖ < R := fun s hs => (hcball s hs).elim (hbs s) (hbefore s)
    have hle' : (c : ℝ≥0∞) ≤ τ := by
      refine le_iInf fun s => ?_
      have hs : ¬ ‖f.path s.1‖ < R := by simpa using s.2
      have : c < s.1 := by
        by_contra hcon
        exact hs (hall _ (not_lt.1 hcon))
      exact_mod_cast this.le
    rw [hτa] at hle'
    have hac : a < c := lt_add_of_pos_right _ hepos
    exact absurd (ENNReal.coe_le_coe.1 hle') (not_le.2 hac)
  refine ⟨t₀, ht₀, ?_⟩
  have hval : (stopBall R f).path t₀ = f.path a := by
    change stopAt f.path τ t₀ = _
    rw [hτa, stopAt_coe_apply, min_eq_right hle]
  rwa [hval]

/-- `ρ(f, g) < 2^{-T}` forces `sup_{t ≤ T} |f t - g t| ≤ 1`. -/
lemma edist_apply_lt_one {T : ℕ} {f g : PathSpace d} (h : edist f g < 2⁻¹ ^ (T + 1)) {t : ℝ≥0} (ht : t ≤ (T + 1 : ℕ)) :
    edist (f.path t) (g.path t) < 1 := by
  by_contra hcon
  rw [not_lt] at hcon
  have hw : PathSpace.windowDist (T + 1) f g = 1 := by
    refine le_antisymm (PathSpace.windowDist_le_one _ _ _) ?_
    refine le_min le_rfl (hcon.trans ?_)
    exact le_iSup₂_of_le t ht le_rfl
  have := PathSpace.mul_windowDist_le_edist T f g
  rw [hw, mul_one] at this
  exact absurd h (not_lt.2 this)

/-- A path close to a path reaching norm `R` reaches norm `R - 1`. -/
lemma reach_of_close {T : ℕ} {R : ℝ} {f g : PathSpace d} (hf : f ∈ reachEvent d (T + 1 : ℕ) R) (h : edist g f < 2⁻¹ ^ (T + 1)) :
    g ∈ reachEvent d (T + 1 : ℕ) (R - 1) := by
  obtain ⟨t, ht, hR⟩ := hf
  refine ⟨t, ht, ?_⟩
  have h1 := edist_apply_lt_one h ht
  rw [edist_dist, ENNReal.ofReal_lt_one, dist_eq_norm] at h1
  have := norm_le_norm_add_norm_sub' (f.path t) (g.path t)
  rw [norm_sub_rev] at this
  linarith

lemma stopBall_mem_reach_imp {T : ℝ≥0} {R R' : ℝ} {f : PathSpace d} (h : stopBall R f ∈ reachEvent d T R') : f ∈ reachEvent d T R' := by
  obtain ⟨t, ht, hR⟩ := h
  obtain ⟨s, hs, hval⟩ := stopBall_apply_exists R f t
  exact ⟨s, hs.trans ht, by rwa [← hval]⟩

/-- On paths not reaching norm `R` by time `T + 1`, stopping moves at most `2^{-(T+1)}`. -/
lemma edist_stopBall_le {T : ℕ} {R : ℝ} {f : PathSpace d} (hf : f ∉ reachEvent d (T + 1 : ℕ) R) :
    edist (stopBall R f) f ≤ 2⁻¹ ^ (T + 1) := by
  have hlt : ∀ s ≤ ((T + 1 : ℕ) : ℝ≥0), ‖f.path s‖ < R := fun s hs => by
    by_contra hcon
    exact hf ⟨s, hs, not_lt.1 hcon⟩
  have := PathSpace.edist_le_of_forall_le (f := stopBall R f) (g := f) (N := T + 1) (δ := 0) fun t ht => by
    rw [stopBall_apply_of_forall hlt ht, edist_self]
  simpa using this

/-- One half of the comparison: the mass of `μ` on `B` against the mass of `ν` near `B`, through the stopped laws. -/
lemma half_of_stopped {μ ν : Measure (PathSpace d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {T : ℕ} {R : ℝ} {δ' ρ₁ : ℝ}
    (hδ' : 0 < δ') (hρ₁ : (2⁻¹ : ℝ≥0∞) ^ (T + 1) < ENNReal.ofReal ρ₁) (hρ₁pos : 0 < ρ₁)
    (hd : levyProkhorovEDist (μ.map (stopBall R)) (ν.map (stopBall R)) < ENNReal.ofReal δ') (B : Set (PathSpace d)) :
    μ B ≤ ν (thickening (2 * ρ₁ + δ') B) + ENNReal.ofReal δ' + ν (reachEvent d (T + 1 : ℕ) R) + μ (reachEvent d (T + 1 : ℕ) R) := by
  set F := reachEvent d (T + 1 : ℕ) R with hF
  have hm := measurable_stopBall (d := d) (R := R)
  have hT₁ : MeasurableSet (thickening ρ₁ B) := isOpen_thickening.measurableSet
  have hsub1 : B ⊆ (stopBall R ⁻¹' thickening ρ₁ B) ∪ F := by
    intro f hf
    by_cases hfF : f ∈ F
    · exact Or.inr hfF
    · refine Or.inl ?_
      change stopBall R f ∈ thickening ρ₁ B
      rw [mem_thickening_iff_infEDist_lt]
      exact (infEDist_le_edist_of_mem hf).trans_lt ((edist_stopBall_le hfF).trans_lt hρ₁)
  have hsub2 : stopBall R ⁻¹' thickening (δ' + ρ₁) B ⊆ thickening (2 * ρ₁ + δ') B ∪ F := by
    intro f hf
    by_cases hfF : f ∈ F
    · exact Or.inr hfF
    · refine Or.inl ?_
      have hf' : stopBall R f ∈ thickening (δ' + ρ₁) B := hf
      rw [mem_thickening_iff_infEDist_lt] at hf' ⊢
      have htri := infEDist_le_infEDist_add_edist (x := f) (y := stopBall R f) (s := B)
      rw [edist_comm] at htri
      refine htri.trans_lt ?_
      have hsum : ENNReal.ofReal (2 * ρ₁ + δ') = ENNReal.ofReal (δ' + ρ₁) + ENNReal.ofReal ρ₁ := by
        rw [← ENNReal.ofReal_add (by positivity) hρ₁pos.le]
        congr 1
        ring
      rw [hsum]
      exact ENNReal.add_lt_add hf' ((edist_stopBall_le hfF).trans_lt hρ₁)
  have hδtoReal : (ENNReal.ofReal δ').toReal = δ' := ENNReal.toReal_ofReal hδ'.le
  have hstep := left_measure_le_of_levyProkhorovEDist_lt hd hT₁
  rw [hδtoReal, Measure.map_apply hm hT₁] at hstep
  have hthick : thickening δ' (thickening ρ₁ B) ⊆ thickening (δ' + ρ₁) B := thickening_thickening_subset _ _ _
  have hO : MeasurableSet (thickening (δ' + ρ₁) B) := isOpen_thickening.measurableSet
  have hmono : (ν.map (stopBall R)) (thickening δ' (thickening ρ₁ B)) ≤ ν (thickening (2 * ρ₁ + δ') B) + ν F := by
    refine (measure_mono hthick).trans ?_
    rw [Measure.map_apply hm hO]
    exact (measure_mono hsub2).trans (measure_union_le _ _)
  calc μ B ≤ μ (stopBall R ⁻¹' thickening ρ₁ B) + μ F := (measure_mono hsub1).trans (measure_union_le _ _)
    _ ≤ ((ν.map (stopBall R)) (thickening δ' (thickening ρ₁ B)) + ENNReal.ofReal δ') + μ F := by gcongr
    _ ≤ ((ν (thickening (2 * ρ₁ + δ') B) + ν F) + ENNReal.ofReal δ') + μ F := by gcongr
    _ = _ := by ring

/-- **Bridge 5 of ruling G9.** If the laws stopped at the exit from every ball of integer radius converge, then the laws converge. -/
theorem tendsto_levyProkhorov_of_stopped {L : ℕ → Measure (PathSpace d)} {X : Measure (PathSpace d)}
    [∀ n, IsProbabilityMeasure (L n)] [IsProbabilityMeasure X]
    (hstop : ∀ R : ℕ, 1 ≤ R → Tendsto (fun n => levyProkhorovEDist ((L n).map (stopBall R)) (X.map (stopBall R))) atTop (𝓝 0)) :
    Tendsto (fun n => levyProkhorovEDist (L n) X) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  by_cases hεtop : ε = ⊤
  · simp [hεtop]
  obtain ⟨δ, hδ0, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε :=
    ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hεtop, by rw [ENNReal.ofReal_toReal hεtop]⟩
  set κ := ENNReal.ofReal (δ / 8) with hκ
  have hκpos : 0 < κ := ENNReal.ofReal_pos.2 (by positivity)
  -- the time horizon
  obtain ⟨T, hT⟩ : ∃ T : ℕ, (2⁻¹ : ℝ≥0∞) ^ (T + 1) < κ := by
    have h0 := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ≥0∞)) (by simp [ENNReal.inv_lt_one])
    obtain ⟨T, hT⟩ := ((tendsto_add_atTop_iff_nat 1).2 h0).eventually (gt_mem_nhds hκpos) |>.exists
    exact ⟨T, hT⟩
  -- the radius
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
  have hlim := tendsto_measure_iInter_atTop (μ := X)
    (fun k : ℕ => (isClosed_reachEvent ((T + 1 : ℕ) : ℝ≥0) (k : ℝ)).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hκpos)).exists
  have hk' : X (reachEvent d (T + 1 : ℕ) (k : ℝ)) < κ := hk
  set R : ℕ := k + 1 with hR
  -- the closeness of the stopped laws
  set δ' : ℝ := min (δ / 8) ((1 / 2 : ℝ) ^ (T + 1)) with hδ'
  have hδ'pos : 0 < δ' := lt_min (by positivity) (by positivity)
  have hδ'κ : ENNReal.ofReal δ' ≤ κ := ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hδ'T : ENNReal.ofReal δ' ≤ (2⁻¹ : ℝ≥0∞) ^ (T + 1) := by
    refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_pow (by norm_num)]
    congr 1
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  filter_upwards [(hstop R (by rw [hR]; omega)).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ'pos))] with n hn
  set F := reachEvent d (T + 1 : ℕ) ((R : ℕ) : ℝ) with hF
  have hFm : MeasurableSet F := (isClosed_reachEvent _ _).measurableSet
  have hm := measurable_stopBall (d := d) (R := ((R : ℕ) : ℝ))
  have hRk : ((R : ℕ) : ℝ) - 1 = k := by rw [hR]; push_cast; ring
  have hXF : X F ≤ κ := by
    refine (measure_mono fun f hf => ?_).trans hk'.le
    obtain ⟨t, ht, hRt⟩ := hf
    exact ⟨t, ht, le_trans (by rw [hR]; push_cast; linarith) hRt⟩
  have hnear : stopBall ((R : ℕ) : ℝ) ⁻¹' thickening δ' F ⊆ reachEvent d (T + 1 : ℕ) (k : ℝ) := by
    intro f hf
    have hf' : stopBall ((R : ℕ) : ℝ) f ∈ thickening δ' F := hf
    rw [mem_thickening_iff_infEDist_lt, infEDist_lt_iff] at hf'
    obtain ⟨g, hg, hgf⟩ := hf'
    have := reach_of_close hg (hgf.trans_le hδ'T)
    rw [hRk] at this
    exact stopBall_mem_reach_imp this
  have hLF : L n F ≤ κ + κ := by
    have h1 : L n F ≤ (L n).map (stopBall ((R : ℕ) : ℝ)) F := by
      rw [Measure.map_apply hm hFm]
      exact measure_mono fun f hf => reach_stopBall hf
    have h2 := left_measure_le_of_levyProkhorovEDist_lt hn hFm
    rw [ENNReal.toReal_ofReal hδ'pos.le] at h2
    have hO : MeasurableSet (thickening δ' F) := isOpen_thickening.measurableSet
    rw [Measure.map_apply hm hO] at h2
    exact h1.trans (h2.trans (add_le_add ((measure_mono hnear).trans hk'.le) hδ'κ))
  have hρ : (2⁻¹ : ℝ≥0∞) ^ (T + 1) < ENNReal.ofReal (δ / 8) := hT
  have hsum : κ + κ + κ + κ = ENNReal.ofReal (δ / 2) := by
    have : δ / 2 = δ / 8 + δ / 8 + δ / 8 + δ / 8 := by ring
    rw [this, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (levyProkhorovEDist_le_of_forall _ _ (ENNReal.ofReal δ) fun ε' B hε' hε'top _ => ?_) hδε
  have hrad : 2 * (δ / 8) + δ' ≤ ε'.toReal := by
    have h1 : δ < ε'.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hδ0.le hε'top.ne).1 hε'
    have h2 : δ' ≤ δ / 8 := min_le_left _ _
    linarith
  have hsumle : κ + κ + κ + κ ≤ ε' := by
    rw [hsum]
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hε'.le
  have hA := half_of_stopped (μ := L n) (ν := X) hδ'pos hρ (by positivity) hn B
  have hn' : levyProkhorovEDist (X.map (stopBall ((R : ℕ) : ℝ))) ((L n).map (stopBall ((R : ℕ) : ℝ))) < ENNReal.ofReal δ' := by
    rwa [levyProkhorovEDist_comm]
  have hB' := half_of_stopped (μ := X) (ν := L n) hδ'pos hρ (by positivity) hn' B
  constructor
  · refine hA.trans ?_
    calc _ ≤ X (thickening ε'.toReal B) + κ + κ + (κ + κ) := by gcongr
      _ = X (thickening ε'.toReal B) + (κ + κ + κ + κ) := by ring
      _ ≤ _ := by gcongr
  · refine hB'.trans ?_
    calc _ ≤ L n (thickening ε'.toReal B) + κ + (κ + κ) + κ := by gcongr
      _ = L n (thickening ε'.toReal B) + (κ + κ + κ + κ) := by ring
      _ ≤ _ := by gcongr

/-- **Bridge 5, in the form of `Prototype/Bridges.lean`.** The compact containment hypothesis of the prototype is not needed: paths are bounded on bounded time intervals. -/
theorem tendsto_prokhorovDist_of_stopped {L : ℕ → Measure (PathSpace d)} {X : Measure (PathSpace d)}
    [∀ n, IsProbabilityMeasure (L n)] [IsProbabilityMeasure X]
    (hstop : ∀ R : ℝ, 0 < R → Tendsto (fun n => PathSpace.prokhorovDist
      ((L n).map fun f => stoppedPath (ball 0 R) f.path) (X.map fun f => stoppedPath (ball 0 R) f.path)) atTop (𝓝 0)) :
    Tendsto (fun n => PathSpace.prokhorovDist (L n) X) atTop (𝓝 0) :=
  tendsto_levyProkhorov_of_stopped fun R hR => hstop R (by exact_mod_cast hR)

end GMCTilings.Limit
