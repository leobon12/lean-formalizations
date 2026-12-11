import GMCTilings.Limit.Bridge4
import GMCTilings.Limit.Bridge5
import ParameterizedWalk.NonVacuity.LipschitzBall
import ParameterizedWalk.Tiling.SingularSet

/-!
# Quenched convergence of the natural-clock walk along a retained tiling sequence (T7 Remark 7.10.B, Step 2')

Fix a speed measure `ν` with the bounds of Lemma 3.1 and the clock inputs, and sets of nuclei `S_n` whose cells around every ball form a retained tiling sequence (bridges 1 and 2). Then the
natural-clock laws on `S_n` converge to the LBM law in `d^Pr`. This is the route of ruling G9: PW's Theorem 1.8 at each ball, then bridge 4 to identify the walk, bridge 3 for the target, and bridge 5
to remove the stopping.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk Limit

variable {d : ℕ}

lemma standingDomains_ball_nat (hd : 2 ≤ d) (R : ℕ) (hR : 1 ≤ R) :
    StandingDomains d (ball (0 : Euc d) R) (ball (0 : Euc d) (R + 1)) where
  two_le := hd
  lipschitz := isLipschitzDomain_ball (by omega) 0 (by exact_mod_cast hR)
  bounded := isBounded_ball
  isOpen_D := isOpen_ball
  bounded_D := isBounded_ball
  closure_subset := by
    have hne : (R : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ R := by exact_mod_cast hR
      linarith
    rw [closure_ball _ hne]
    exact closedBall_subset_ball (by linarith)

/-- The decay condition (1.14) from the bounds of Lemma 3.1. -/
lemma IsMassBounded.decayCondition {M ν : Measure (Euc d)} (h : IsMassBounded M ν) (R : ℝ) :
    ∃ C, DecayCondition (ball (0 : Euc d) R) (ν.restrict (ball 0 R)) (3 / 4) C := by
  obtain ⟨C, c, hC, -, hb⟩ := h.bounds R
  refine ⟨C, by norm_num, by norm_num, hC, fun z hz r hr0 hr1 => ?_⟩
  rcases hr0.eq_or_lt with rfl | hrpos
  · simp
  · have hz' : z ∈ closedBall (0 : Euc d) R := ball_subset_closedBall hz
    exact (Measure.restrict_apply_le _ _).trans (le_add_self.trans (hb z hz' r hrpos hr1.le).1)

/-- On a good set of nuclei, with the bounds of Lemma 3.1, a cell has positive finite speed mass. -/
lemma IsMassBounded.cell_mass {M ν : Measure (Euc d)} (h : IsMassBounded M ν) {S : Set (Euc d)} (hS : IsGoodNuclei S) {v : Euc d} (hv : v ∈ S) :
    ν (voronoiCell S v) ≠ 0 ∧ ν (voronoiCell S v) ≠ ⊤ := by
  have := h.locallyFinite_right
  refine ⟨?_, (hS.bounded_cell v hv).measure_lt_top.ne⟩
  set F : Set (Euc d) := (S ∩ closedBall 0 (‖v‖ + 2)) \ {v} with hF
  have hFfin : F.Finite := (hS.locallyFinite _).subset sdiff_subset
  have hvF : v ∉ F := fun h => h.2 rfl
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.1 hFfin.isClosed.isOpen_compl v hvF
  set ρ := min ρ₀ 1 with hρ
  have hρpos : 0 < ρ := lt_min hρ₀ one_pos
  have hsep : ∀ w ∈ S, w ≠ v → ρ ≤ ‖w - v‖ := by
    intro w hw hne
    by_contra hcon
    rw [not_le] at hcon
    have hw1 : ‖w - v‖ < 1 := hcon.trans_le (min_le_right _ _)
    have hw2 : ‖w - v‖ < ρ₀ := hcon.trans_le (min_le_left _ _)
    have hwb : ‖w‖ ≤ ‖v‖ + 2 := by
      have := norm_le_norm_add_norm_sub' w v
      linarith
    have hwF : w ∈ F := ⟨⟨hw, by simpa using hwb⟩, hne⟩
    exact hball (by simpa [dist_eq_norm] using hw2) hwF
  have hsub : ball v (ρ / 2) ⊆ voronoiCell S v := by
    intro x hx w hw
    by_cases hwv : w = v
    · rw [hwv]
    · have h1 := hsep w hw hwv
      have h2 : ‖x - v‖ < ρ / 2 := by simpa [dist_eq_norm] using hx
      have h3 : ‖w - v‖ ≤ ‖x - w‖ + ‖x - v‖ := by
        have : w - v = (x - v) - (x - w) := by abel
        rw [this]
        have := norm_sub_le (x - v) (x - w)
        linarith
      linarith
  set r := min (ρ / 2) 1 with hr
  have hrpos : 0 < r := lt_min (by positivity) one_pos
  obtain ⟨C, c, -, hc, hb⟩ := h.bounds ‖v‖
  have hlow := (hb v (by simp) r hrpos (min_le_right _ _)).2.2
  intro h0
  have h1 : ν (ball v r) = 0 := measure_mono_null ((ball_subset_ball (min_le_left _ _)).trans hsub) h0
  rw [h1] at hlow
  have hpos : 0 < c * r ^ (2 * d + 1) := by positivity
  exact absurd hlow (not_le.2 (ENNReal.ofReal_pos.2 hpos))

/-- The clock inputs at one speed measure: bridge 3 of ruling G9. -/
structure ClockAt (ν : Measure (Euc d)) : Prop where
  aemeasurable : AEMeasurable (lbmPath ν) (euclideanWienerLaw d)
  full_support : ∀ D : Set (Euc d), IsOpen D → Bornology.IsBounded D →
    HasFullSupport D (measurePCAF ((2 : ℝ≥0∞) • ν.restrict D) D)
  target_eq : ∀ U D : Set (Euc d), StandingDomains d U D → (0 : Euc d) ∈ D → ∀ᵐ w ∂euclideanWienerLaw d,
    targetPath U D (measurePCAF ((2 : ℝ≥0∞) • ν.restrict D) D) 0 w = stoppedPath U (lbmPath ν w).path

/-- The natural-clock chain on a set of nuclei. -/
structure GoodChain (ν : Measure (Euc d)) (S : Set (Euc d)) : Prop where
  good : IsGoodNuclei S
  walk : IsWalkLaw S (rootNucleus S) (walkTrajLaw S)
  nonexplosive : ∀ᵐ p ∂(walkTrajLaw S).prod expIid, GoodTimes (jumpTimes fun j => holdScale ν S (p.1 j) * p.2 j)

lemma GoodChain.pi {ν : Measure (Euc d)} {S : Set (Euc d)} (h : GoodChain ν S) : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤ :=
  fun v hv => ⟨h.good.pi_ne_zero v hv, h.good.pi_ne_top v hv⟩

lemma GoodChain.isProbabilityMeasure {ν : Measure (Euc d)} {S : Set (Euc d)} (h : GoodChain ν S) :
    IsProbabilityMeasure (natWalkLaw ν S) :=
  h.walk.isProbabilityMeasure_natLaw ν h.good.root_mem.1 h.good.countable h.pi

/-- The target of PW is the stopped LBM. -/
lemma ClockAt.targetLaw_eq {ν : Measure (Euc d)} (hc : ClockAt ν) {U D : Set (Euc d)} (hU : IsOpen U) (hUD : StandingDomains d U D) (h0 : (0 : Euc d) ∈ D) :
    targetLaw U D (measurePCAF ((2 : ℝ≥0∞) • ν.restrict D) D) 0 = (lbmLaw ν).map fun f => stoppedPath U f.path := by
  have hstop : Measurable fun f : PathSpace d => stoppedPath U f.path := (measurable_stoppedPath hU).comp PathSpace.measurable_path
  rw [lbmLaw, AEMeasurable.map_map_of_aemeasurable hstop.aemeasurable hc.aemeasurable, targetLaw]
  exact Measure.map_congr (hc.target_eq U D hUD h0)

/-- **T7 Remark 7.10.B, Step 2'.** Along a retained tiling sequence, the natural-clock laws converge to the LBM law. -/
theorem tendsto_natWalkLaw (hd : 2 ≤ d) {M ν : Measure (Euc d)} (hmb : IsMassBounded M ν) (hc : ClockAt ν)
    {S : ℕ → Set (Euc d)} (hS : ∀ n, GoodChain ν (S n))
    (hret : ∀ R₀ : ℕ, 1 ≤ R₀ → ∃ (n₀ : ℕ) (G : ℕ → OrthogonalTiling d),
      IsTilingSequenceFor G (ball 0 (R₀ + 1)) ∧ (∀ n, Finite (G n).V) ∧ ShapeCondition G ∧
      ∀ n, IsCompletePatch (S (n₀ + n)) (G n) (ball 0 R₀) (ball 0 (R₀ + 1))) :
    Tendsto (fun n => levyProkhorovEDist (natWalkLaw ν (S n)) (lbmLaw ν)) atTop (𝓝 0) := by
  classical
  have : ∀ n, IsProbabilityMeasure (natWalkLaw ν (S n)) := fun n => (hS n).isProbabilityMeasure
  have : IsProbabilityMeasure (lbmLaw ν) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  refine tendsto_levyProkhorov_of_stopped fun R hR => ?_
  obtain ⟨n₀, G, hG, hfin, hshape, hpatch⟩ := hret R hR
  set U : Set (Euc d) := ball 0 R with hUdef
  set D : Set (Euc d) := ball 0 (R + 1) with hDdef
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have h0U : (0 : Euc d) ∈ U := mem_ball_self hRpos
  have h0D : (0 : Euc d) ∈ D := mem_ball_self (by linarith)
  have hUD : StandingDomains d U D := standingDomains_ball_nat hd R hR
  have hUsub : U ⊆ D := ball_subset_ball (by linarith)
  have hUo : IsOpen U := isOpen_ball
  have hUc : IsConnected U := ⟨⟨0, h0U⟩, (convex_ball _ _).isPreconnected⟩
  have hDo : IsOpen D := isOpen_ball
  have hνD : (ν.restrict D) Dᶜ = 0 := by
    rw [Measure.restrict_apply hDo.measurableSet.compl, compl_inter_self, measure_empty]
  obtain ⟨C, hdec⟩ := hmb.decayCondition ((R : ℝ) + 1)
  have hfull := hc.full_support D isOpen_ball isBounded_ball
  -- covering and the vertices used as starts
  have hdomain : ∀ n, (G n).domain = D := fun n => by
    have := hfin n
    rw [hG.domain_eq n, singularSet_eq_empty_of_finite, sdiff_empty]
  have hcell : ∀ n (z : Euc d), z ∈ U → ∃ v : closedCellsMeeting (G n) U, z ∈ ((G n).cell v).carrier := by
    intro n z hz
    obtain ⟨i, hi⟩ := (G n).toTilingData.exists_mem_cell (by rw [hdomain n]; exact hUsub hz)
    exact ⟨⟨i, Or.inl ⟨z, hi, hz⟩⟩, hi⟩
  have hroot : ∀ n, ∃ v : closedCellsMeeting (G n) U, (G n).pos v = rootNucleus (S (n₀ + n)) ∧ (0 : Euc d) ∈ ((G n).cell v).carrier := by
    intro n
    obtain ⟨hmem, h0⟩ := (hS (n₀ + n)).good.root_mem
    obtain ⟨i, hi⟩ := (hpatch n).vertex_of_meets _ hmem ⟨0, h0, h0U⟩
    have h0i : (0 : Euc d) ∈ ((G n).cell i).carrier := by
      rw [(hpatch n).patch.cell_eq i, hi]
      exact h0
    exact ⟨⟨i, Or.inl ⟨0, h0i, h0U⟩⟩, hi, h0i⟩
  have hex : ∀ n (z : Euc d), ∃ v : closedCellsMeeting (G n) U, (z ∈ U → z ∈ ((G n).cell v).carrier) ∧
      (z = 0 → (G n).pos v = rootNucleus (S (n₀ + n))) := by
    intro n z
    by_cases hz0 : z = 0
    · obtain ⟨v, hv1, hv2⟩ := hroot n
      exact ⟨v, fun _ => by rw [hz0]; exact hv2, fun _ => hv1⟩
    · by_cases hzU : z ∈ U
      · obtain ⟨v, hv⟩ := hcell n z hzU
        exact ⟨v, fun _ => hv, fun h => absurd h hz0⟩
      · obtain ⟨v, -⟩ := hroot n
        exact ⟨v, fun h => absurd h hzU, fun h => absurd h hz0⟩
  choose s hs₁ hs₂ using hex
  have hsel : IsStartSelection G U s := by
    intro ε hε
    have hev := hG.mesh.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))
    filter_upwards [hev] with n hn z hz
    have hcell_z := hs₁ n z hz
    have hpos : (G n).pos (s n z) ∈ ((G n).cell (s n z)).carrier :=
      interior_subset ((G n).toTilingData.pos_mem_interior _)
    have hdiam : edist ((G n).pos (s n z)) z ≤ ((G n).cell (s n z)).diamENN := by
      unfold ConvexPolytope.diamENN
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (Metric.dist_le_diam_of_mem ((G n).cell (s n z)).compact.isBounded hpos hcell_z)
    have h1 : edist ((G n).pos (s n z)) z ≤ (G n).mesh :=
      hdiam.trans (le_iSup (fun v : (G n).V => ((G n).cell v).diamENN) (s n z : (G n).V))
    have h2 := (h1.trans_lt hn).le
    rw [edist_dist] at h2
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).1 h2
  have hUWC := uniformWalkConvergence_speedMeasure hUD hνD hdec hfull hG hfin hshape hsel
  have htarget := hc.targetLaw_eq hUo hUD h0D
  have hkey : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      levyProkhorovEDist ((natWalkLaw ν (S (n₀ + n))).map (stopBall R)) ((lbmLaw ν).map (stopBall R)) ≤ ENNReal.ofReal η := by
    intro η hη
    filter_upwards [hUWC.2.1, hUWC.2.2 η hη] with n hexv hdist
    obtain ⟨𝓧, Y, hv⟩ := hexv 0 h0U
    have hle := (hdist 0 h0U 𝓧 Y hv).2
    have := hfin n
    have hstart : (G n).pos (s n 0) = rootNucleus (S (n₀ + n)) := hs₂ n 0 rfl
    have hL : IsWalkLaw (S (n₀ + n)) ((G n).pos (s n 0)) (walkTrajLaw (S (n₀ + n))) := by
      rw [hstart]; exact (hS (n₀ + n)).walk
    have hb4 := walkLaw_eq_natLaw_stopped (hpatch n) (hS (n₀ + n)).good.countable (hS (n₀ + n)).pi
      (fun v hv' => hmb.cell_mass (hS (n₀ + n)).good hv') hUo (hG.connected_refGraph hd hUo hUc hUsub n) hL
      (hS (n₀ + n)).nonexplosive hv
    rw [hb4, htarget] at hle
    exact hle
  have hlim : Tendsto (fun n => levyProkhorovEDist ((natWalkLaw ν (S (n₀ + n))).map (stopBall R)) ((lbmLaw ν).map (stopBall R))) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    by_cases htop : ε = ⊤
    · simp [htop]
    · have := hkey ε.toReal (ENNReal.toReal_pos hε.ne' htop)
      simpa [ENNReal.ofReal_toReal htop] using this
  have hshift := (tendsto_add_atTop_iff_nat (f := fun n => levyProkhorovEDist ((natWalkLaw ν (S n)).map (stopBall R)) ((lbmLaw ν).map (stopBall R))) n₀).1
    (by simpa only [add_comm] using hlim)
  exact hshift

end GMCTilings
