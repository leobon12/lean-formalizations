import SmallParameterAllDim.G.Lower.Tube
import HigherDimLQGMetric.Metric.Internal
import HigherDimLQGMetric.Select.GeodRel
import LQGMetric.Metric.Midpoint

/-!
# Midline window events of G §9 in every dimension (packet G2-P9c of `planning/PLAN-G.md`)

G (`source/transverse-geodesics-every-dimension-2026-10-26.pdf`), §9, Step 4 of Proposition 9.1 (p. 29) and the proof of
Proposition 9.2 (p. 30) use the events `B_k` ("the internal metric on `U_R` has a `0`-to-`e₁` minimizing curve with
image in `ϕ_{u_k}(T_r)`"), which need internal-geodesic uniqueness, an analytic-set argument and completed σ-algebras.
Following flaw **F9.1** of `blueprint/G2.md` (SIMPLER), they are replaced by **midline window events**, ported from
`SmallGammaGeodesics/Lower/Windows.lean` (lines 51–307; the line `{Re z = 1/2}` with points `1/2 + iq`, `q ∈ ℚ`, becomes
the hyperplane `H = {s = 1/2}` with the points `hPt d q = (1/2, q₂, …, q_d)`, `q ∈ ℚ^d`):
`Win(D, S) :⟺ D(0, e₁) < ∞ ∧ ∃ δ > 0, ∀ q, hPt q ∈ S → D(0, hPt q) + D(hPt q, e₁) ≥ D(0, e₁) + δ` (`winEventRd`).

* (W1) `measurableSet_winEventRd`: countably many values of `D` are read.
* (W2) `winEventRd_smul_iff`: invariant under `D ↦ c D`, `c ∈ (0, ∞)` (G: "invariance of geodesic images under constant
  shifts", via Weyl scaling).
* (W3) `not_winEventRd_and`: for the internal metric on `U_R` of a continuous length metric, the window events of two
  windows `B̄(c, ρ)`, `B̄(c', ρ)` with `|c − c'| > 2ρ` are disjoint — deterministically (every path in `U_R` from `0` to `e₁`
  crosses `H`, `exists_midH_lt_of_internal_lt`; continuity of the internal metric and density of the rational points of
  `H`, `le_add_of_forall_hPt`). This replaces G's "the events `B_k` are pairwise disjoint almost surely" (which used the
  internal half of Lemma 4.1).
* (A7) `winEventRd_of_geod_subset_tube`: if the `D`-geodesic `P` from `0` to `e₁` is unique and lies in `T_r`, geodesics
  join all pairs, and `D(z, w; V_u) = c · d′(ϕ_u z, ϕ_u w)` on `V_u = ψ_u(U_R)` (`bendDom`, packet G2-P9b), then
  `Win(d′, (U_R ∩ H) ∖ B̄((1/2, u), 2r))` — G's "`A(h) ⟹ B_k(h̃_k + g_k)`". Ingredients: `D(0, e₁; V_u) = D(0, e₁)`
  (`internal_eq_of_isConstSpeedGeod`), a strict triangle inequality off the unique geodesic
  (`lt_dist_add_dist_of_notMem_range`, via the concatenation `exists_isConstSpeedGeod_through`, ports of
  `LQGMetric.GM.internal_le_of_isGeod01` and `LQGMetric.GM.exists_geod_through` to `HigherDimLQGMetric.IsConstSpeedGeod`),
  made uniform on the compact band `{x ∈ H : 5r/3 ≤ |y| ≤ 1}` (`exists_gap_of_isCompact`), and the midline geometry
  `bendPsi_midline` of G2-P9b. `winEventRd_of_mobMetric` is the same statement in the form produced by `Mob.MobCovRd`
  (`c = 1`, `d′ = D_{h̄+f}(·, ·; U_R)`).
* `iSup_infDist_le_iff`: the event `{M ≤ r}` (the body of `STG.maxDev`) is `{η ⊂ T_r}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

namespace SmallParameterAllDim.G

open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Lower (horiz transv)
open HigherDimLQGMetric

variable {d : ℕ}

/-- the rational points `(1/2, q₂, …, q_d)` of the plane `H` (the first coordinate of `q` is ignored) -/
def hPt (d : ℕ) (q : Fin d → ℚ) : Rd d :=
  WithLp.toLp 2 (fun i : Fin d => if (i : ℕ) = 0 then (1 / 2 : ℝ) else (q i : ℝ))

/-- **The window event** `Win(D, S)` (flaw F9.1; port of `SmallGammaGeodesics.winEvent`) -/
def winEventRd (D : Rd d → Rd d → ℝ≥0∞) (S : Set (Rd d)) : Prop :=
  D 0 (e₁ d) < ⊤ ∧ ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ q : Fin d → ℚ, hPt d q ∈ S →
    D 0 (e₁ d) + δ ≤ D 0 (hPt d q) + D (hPt d q) (e₁ d)

theorem horiz_hPt (hd : 0 < d) (q : Fin d → ℚ) : horiz (hPt d q) = 1 / 2 := by
  rw [HigherDimLFPP.Lower.horiz_apply hd]; simp [hPt]

theorem hPt_mem_midH (hd : 0 < d) (q : Fin d → ℚ) : hPt d q ∈ midH d := horiz_hPt hd q

/-! ### (W1) Measurability -/

theorem winEventRd_iff_exists_nat (D : Rd d → Rd d → ℝ≥0∞) (S : Set (Rd d)) :
    winEventRd D S ↔ D 0 (e₁ d) < ⊤ ∧ ∃ n : ℕ, ∀ q : Fin d → ℚ, hPt d q ∈ S →
      D 0 (e₁ d) + (n : ℝ≥0∞)⁻¹ ≤ D 0 (hPt d q) + D (hPt d q) (e₁ d) := by
  refine and_congr_right fun _ => ⟨fun ⟨δ, hδ, h⟩ => ?_, fun ⟨n, h⟩ =>
    ⟨_, ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n), h⟩⟩
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
  exact ⟨n, fun q hq => (add_le_add le_rfl hn.le).trans (h q hq)⟩

/-- **(W1)** the window event of a random distance function is measurable when each value `D(z, w)` is -/
theorem measurableSet_winEventRd {Ω : Type*} [MeasurableSpace Ω] (D : Ω → Rd d → Rd d → ℝ≥0∞)
    (hD : ∀ z w, Measurable fun ω => D ω z w) (S : Set (Rd d)) :
    MeasurableSet {ω | winEventRd (D ω) S} := by
  simp_rw [winEventRd_iff_exists_nat]
  rw [ofPred_and]
  refine (measurableSet_lt (hD 0 (e₁ d)) measurable_const).inter ?_
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun n => ?_
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun q => ?_
  by_cases hq : hPt d q ∈ S
  · simp only [hq, forall_const]
    exact measurableSet_le ((hD 0 (e₁ d)).add measurable_const) ((hD 0 (hPt d q)).add (hD (hPt d q) (e₁ d)))
  · simp only [hq, IsEmpty.forall_iff, ofPred_true, MeasurableSet.univ]

/-! ### (W2) Scale invariance -/

/-- **(W2)** `Win(c D, S) ⟺ Win(D, S)` for `c ∈ (0, ∞)` -/
theorem winEventRd_smul_iff (D : Rd d → Rd d → ℝ≥0∞) (S : Set (Rd d)) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hct : c ≠ ⊤) : winEventRd (fun z w => c * D z w) S ↔ winEventRd D S := by
  unfold winEventRd
  have hfin : c * D 0 (e₁ d) < ⊤ ↔ D 0 (e₁ d) < ⊤ := by
    refine ⟨fun h => lt_top_iff_ne_top.2 fun h' => ?_, fun h => ENNReal.mul_lt_top
      (lt_top_iff_ne_top.2 hct) h⟩
    rw [h', ENNReal.mul_top hc0] at h
    exact lt_irrefl _ h
  rw [hfin]
  refine and_congr_right fun _ => ⟨fun ⟨δ, hδ, h⟩ => ⟨δ / c, ?_, fun q hq => ?_⟩,
    fun ⟨δ, hδ, h⟩ => ⟨c * δ, ?_, fun q hq => ?_⟩⟩
  · exact ENNReal.div_pos_iff.2 ⟨hδ.ne', hct⟩
  · rw [← ENNReal.mul_le_mul_iff_right hc0 hct, mul_add, mul_add, ENNReal.mul_div_cancel hc0 hct]
    exact h q hq
  · exact ENNReal.mul_pos hc0 hδ.ne'
  · rw [← mul_add, ← mul_add]
    exact (ENNReal.mul_le_mul_iff_right hc0 hct).2 (h q hq)

/-! ### (W3) Disjointness -/

theorem continuousOn_internal_add (D : ContMetric d) (hD : D.IsLength) {U : Set (Rd d)} (hU : IsOpen U)
    {a b : Rd d} (ha : a ∈ U) (hb : b ∈ U) :
    ContinuousOn (fun y => D.internal U a y + D.internal U y b) U := by
  have hc := D.continuousOn_internal hD hU
  have h1 : ContinuousOn (fun y => D.internal U a y) U :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨ha, hy⟩
  have h2 : ContinuousOn (fun y => D.internal U y b) U :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn fun y hy => ⟨hy, hb⟩
  exact h1.add h2

/-- **Crossing**: a path in `U` from `0` to `e₁` meets `H`, so `D(0, e₁; U) < x` gives `y ∈ U ∩ H` with
`D(0, y; U) + D(y, e₁; U) < x` -/
theorem exists_midH_lt_of_internal_lt (hd : 0 < d) (D : ContMetric d) {U : Set (Rd d)} {x : ℝ≥0∞}
    (hx : D.internal U 0 (e₁ d) < x) :
    ∃ y ∈ U, horiz y = 1 / 2 ∧ D.internal U 0 y + D.internal U y (e₁ d) < x := by
  obtain ⟨⟨γ, hγU⟩, hγ⟩ := iInf_lt_iff.1 hx
  have hf : Continuous fun t : unitInterval => horiz (D.unpt (γ t)) :=
    (continuous_const.inner continuous_id).comp (D.continuous_unpt.comp γ.continuous)
  obtain ⟨s, hs⟩ : (1 / 2 : ℝ) ∈ range fun t : unitInterval => horiz (D.unpt (γ t)) := by
    refine intermediate_value_univ 0 1 hf ⟨?_, ?_⟩
    · simp only [Path.source, ContMetric.unpt_pt, HigherDimLFPP.Lower.horiz_zero]; norm_num
    · simp only [Path.target, ContMetric.unpt_pt, HigherDimLFPP.Lower.horiz_e₁ hd]; norm_num
  refine ⟨D.unpt (γ s), D.mem_image_pt.1 (hγU s), hs, lt_of_le_of_lt ?_ hγ⟩
  have hQc : Continuous γ.extend := γ.continuous_extend
  have hmaps : ∀ a b : ℝ, MapsTo γ.extend (Icc a b) (D.pt '' U) := by
    intro a b t _
    obtain ⟨t', ht'⟩ : γ.extend t ∈ range γ := γ.extend_range ▸ mem_range_self t
    rw [← ht']
    exact hγU t'
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have l1 := LQGMetric.MetricGeometry.internalEDist_le_curveLength hs0 hQc.continuousOn (hmaps 0 s)
  have l2 := LQGMetric.MetricGeometry.internalEDist_le_curveLength hs1 hQc.continuousOn (hmaps s 1)
  rw [Path.extend_zero, γ.extend_extends' s] at l1
  rw [Path.extend_one, γ.extend_extends' s] at l2
  calc D.internal U 0 (D.unpt (γ s)) + D.internal U (D.unpt (γ s)) (e₁ d)
      = LQGMetric.MetricGeometry.internalEDist (D.pt '' U) (D.pt 0) (γ s) +
          LQGMetric.MetricGeometry.internalEDist (D.pt '' U) (γ s) (D.pt (e₁ d)) := rfl
    _ ≤ LQGMetric.MetricGeometry.curveLength γ.extend 0 s +
          LQGMetric.MetricGeometry.curveLength γ.extend s 1 := add_le_add l1 l2
    _ = LQGMetric.MetricGeometry.curveLength γ.extend 0 1 :=
          LQGMetric.MetricGeometry.curveLength_add _ hs0 hs1
    _ = LQGMetric.MetricGeometry.pathLength γ := rfl


/-- the affine chart `w ↦ (1/2, w₂, …, w_d)` of `H` -/
def hChart (d : ℕ) (w : Fin d → ℝ) : Rd d :=
  WithLp.toLp 2 (fun i : Fin d => if (i : ℕ) = 0 then (1 / 2 : ℝ) else w i)

theorem continuous_hChart (d : ℕ) : Continuous (hChart d) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases hi : (i : ℕ) = 0
  · simp only [hi, ite_true]; exact continuous_const
  · simp only [hi, ite_false]; exact continuous_apply i

theorem hChart_ofLp (hd : 0 < d) {y : Rd d} (hy : horiz y = 1 / 2) : hChart d y.ofLp = y := by
  rw [HigherDimLFPP.Lower.horiz_apply hd] at hy
  have : (fun i : Fin d => if (i : ℕ) = 0 then (1 / 2 : ℝ) else y.ofLp i) = y.ofLp := by
    funext i
    by_cases hi : (i : ℕ) = 0
    · have : i = ⟨0, hd⟩ := Fin.ext hi
      simp only [hi, ite_true]; rw [this, hy]
    · simp only [hi, ite_false]
  rw [hChart, this]

/-- **Density** (port of SGG `le_add_of_forall_midQ`): a lower bound for `D(0, ·; U) + D(·, e₁; U)` at the rational
points of `(U ∩ H) ∖ W`, `W` closed, holds at every point of `(U ∩ H) ∖ W`. -/
theorem le_add_of_forall_hPt (hd : 0 < d) (D : ContMetric d) (hD : D.IsLength) {U : Set (Rd d)}
    (hU : IsOpen U) (h0 : (0 : Rd d) ∈ U) (h1 : e₁ d ∈ U) {W : Set (Rd d)} (hW : IsClosed W) {x : ℝ≥0∞}
    (hq : ∀ q : Fin d → ℚ, hPt d q ∈ (U ∩ midH d) \ W →
      x ≤ D.internal U 0 (hPt d q) + D.internal U (hPt d q) (e₁ d))
    {y : Rd d} (hy : y ∈ (U ∩ midH d) \ W) :
    x ≤ D.internal U 0 y + D.internal U y (e₁ d) := by
  obtain ⟨⟨hyU, hyH⟩, hyW⟩ := hy
  by_contra hle
  have hlt := not_le.1 hle
  set F : Rd d → ℝ≥0∞ := fun z => D.internal U 0 z + D.internal U z (e₁ d) with hF
  have hFc : ContinuousOn F U := continuousOn_internal_add D hD hU h0 h1
  have hgy : hChart d y.ofLp = y := hChart_ofLp hd hyH
  have hgc := continuous_hChart d
  have hev : ∀ᶠ w in 𝓝 y.ofLp, F (hChart d w) < x ∧ hChart d w ∈ U ∧ hChart d w ∉ W := by
    have hA : ∀ᶠ w in 𝓝 y.ofLp, F (hChart d w) < x := by
      have hcont : ContinuousAt (F ∘ hChart d) y.ofLp :=
        ContinuousAt.comp_of_eq (hFc.continuousAt (hU.mem_nhds hyU)) hgc.continuousAt hgy
      exact hcont.eventually (gt_mem_nhds (by simpa only [Function.comp_apply, hgy] using hlt))
    have hB : ∀ᶠ w in 𝓝 y.ofLp, hChart d w ∈ U :=
      hgc.continuousAt.eventually_mem (hU.mem_nhds (by rw [hgy]; exact hyU))
    have hC : ∀ᶠ w in 𝓝 y.ofLp, hChart d w ∉ W :=
      hgc.continuousAt.eventually_mem (hW.isOpen_compl.mem_nhds (by rw [hgy]; exact hyW))
    exact hA.and (hB.and hC)
  obtain ⟨t, hts, hto, hyt⟩ := mem_nhds_iff.1 hev
  have hdense : DenseRange (Pi.map fun (_ : Fin d) (a : ℚ) => (a : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨_, htq, q, rfl⟩ := Dense.inter_open_nonempty hdense t hto ⟨_, hyt⟩
  obtain ⟨hFq, hqU, hqW⟩ := hts htq
  have hgq : hChart d (Pi.map (fun (_ : Fin d) (a : ℚ) => (a : ℝ)) q) = hPt d q := rfl
  rw [hgq] at hFq hqU hqW
  exact absurd (hq q ⟨⟨hqU, hPt_mem_midH hd q⟩, hqW⟩) (not_le.2 hFq)

theorem zero_mem_slabU {K R : ℝ} (hKR : 0 < K * R) : (0 : Rd d) ∈ slabU d K R := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [HigherDimLFPP.Lower.horiz_zero, HigherDimLFPP.Lower.transv_zero, hKR]
  all_goals norm_num

theorem e₁_mem_slabU (hd : 0 < d) {K R : ℝ} (hKR : 0 < K * R) : e₁ d ∈ slabU d K R := by
  have ht : transv (e₁ d) = 0 := by
    simpa using HigherDimLFPP.Lower.transv_smul_e₁ hd (1 : ℝ)
  exact ⟨by rw [HigherDimLFPP.Lower.horiz_e₁ hd]; norm_num,
    by rw [HigherDimLFPP.Lower.horiz_e₁ hd]; norm_num, by rw [ht, norm_zero]; exact hKR⟩

/-- **(W3)** (port of SGG `not_winEvent_and_winEvent`): for the internal metric on `U_R` of a continuous length metric,
the window events of two windows `B̄(c, ρ)`, `B̄(c', ρ)` with `|c − c'| > 2ρ` cannot both hold. -/
theorem not_winEventRd_and (hd : 0 < d) (D : ContMetric d) (hD : D.IsLength) {K R : ℝ} (hKR : 0 < K * R)
    {c c' : Rd d} {ρ : ℝ} (hcc : 2 * ρ < ‖c - c'‖) :
    ¬ (winEventRd (D.internal (slabU d K R)) ((slabU d K R ∩ midH d) \ Metric.closedBall c ρ) ∧
       winEventRd (D.internal (slabU d K R)) ((slabU d K R ∩ midH d) \ Metric.closedBall c' ρ)) := by
  rintro ⟨⟨hfin, δ, hδ, hW⟩, ⟨-, δ', hδ', hW'⟩⟩
  have hU := isOpen_slabU d K R
  have h0 := zero_mem_slabU (d := d) hKR
  have h1 := e₁_mem_slabU hd hKR
  have hδm : 0 < min δ δ' := lt_min hδ hδ'
  obtain ⟨y, hyU, hyH, hy⟩ := exists_midH_lt_of_internal_lt hd D
    (ENNReal.lt_add_right hfin.ne hδm.ne')
  refine absurd hy (not_lt.2 ?_)
  by_cases hJ : y ∈ Metric.closedBall c ρ
  · have hJ' : y ∉ Metric.closedBall c' ρ := by
      intro h'
      rw [Metric.mem_closedBall, dist_eq_norm] at hJ h'
      have : ‖c - c'‖ ≤ 2 * ρ := by
        calc ‖c - c'‖ = ‖(y - c') - (y - c)‖ := by congr 1; abel
          _ ≤ ‖y - c'‖ + ‖y - c‖ := norm_sub_le _ _
          _ ≤ 2 * ρ := by linarith
      linarith
    exact (add_le_add le_rfl (min_le_right _ _)).trans
      (le_add_of_forall_hPt hd D hD hU h0 h1 Metric.isClosed_closedBall hW' ⟨⟨hyU, hyH⟩, hJ'⟩)
  · exact (add_le_add le_rfl (min_le_left _ _)).trans
      (le_add_of_forall_hPt hd D hD hU h0 h1 Metric.isClosed_closedBall hW ⟨⟨hyU, hyH⟩, hJ⟩)


/-! ### (A7) The window event for the Möbius-transported metric -/

/-- a constant-speed geodesic inside `V` bounds the internal metric: `D(u, v; V) ≤ D(u, v)`
(port of `LQGMetric.GM.internal_le_of_isGeod01`) -/
theorem internal_le_of_isConstSpeedGeod {D : ContMetric d} {u v : Rd d} {η : C(unitInterval, Rd d)}
    {V : Set (Rd d)} (hη : IsConstSpeedGeod D u v η) (hV : range η ⊆ V) :
    D.internal V u v ≤ ENNReal.ofReal (D.1 (u, v)) := by
  set P : ℝ → D.Space := fun t => D.pt (η (Set.projIcc 0 1 zero_le_one t)) with hPdef
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (P s) (P t) ≤ D.1 (u, v) * dist s t := by
    intro s hs t ht
    have e1 : dist (P s) (P t) = D.1 (η (Set.projIcc 0 1 zero_le_one s),
      η (Set.projIcc 0 1 zero_le_one t)) := rfl
    rw [e1, hη.2.2, Set.projIcc_of_mem _ hs, Set.projIcc_of_mem _ ht, Real.dist_eq, mul_comm]
  obtain ⟨hc, hlen⟩ := LQGMetric.MetricGeometry.curveLength_le_of_dist_le_mul (D.nonneg u v) hd
  have h0 : P 0 = D.pt u := by
    simp only [hPdef, Set.projIcc_left]
    rw [← hη.1]; rfl
  have h1 : P 1 = D.pt v := by
    simp only [hPdef, Set.projIcc_right]
    rw [← hη.2.1]; rfl
  have hmaps : MapsTo P (Icc 0 1) (D.pt '' V) := fun t _ =>
    ⟨_, hV ⟨Set.projIcc 0 1 zero_le_one t, rfl⟩, rfl⟩
  have := LQGMetric.MetricGeometry.internalEDist_le_curveLength zero_le_one hc hmaps
  rw [h0, h1] at this
  exact this.trans hlen

/-- a constant-speed geodesic contained in `V` realizes the internal distance of `V` -/
theorem internal_eq_of_isConstSpeedGeod {D : ContMetric d} {u v : Rd d} {η : C(unitInterval, Rd d)}
    {V : Set (Rd d)} (hη : IsConstSpeedGeod D u v η) (hV : range η ⊆ V) :
    D.internal V u v = ENNReal.ofReal (D.1 (u, v)) :=
  le_antisymm (internal_le_of_isConstSpeedGeod hη hV) (D.ofReal_le_internal V u v)

/-- `t ↦ projIcc 0 1 t ∈ [0, 1]` -/
def pjI (t : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one t

theorem pjI_coe_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (pjI t : ℝ) = t := by
  simp [pjI, Set.projIcc_of_mem _ ht]

/-- **Concatenation** (port of `LQGMetric.GM.exists_geod_through`): a point `x` with `D(u, x) = t D(u, v)` and
`D(x, v) = (1 − t) D(u, v)`, `0 < t < 1`, lies on a constant-speed geodesic from `u` to `v` -/
theorem exists_isConstSpeedGeod_through {D : ContMetric d} {u v x : Rd d} {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) {η₁ η₂ : C(unitInterval, Rd d)} (h1 : IsConstSpeedGeod D u x η₁)
    (h2 : IsConstSpeedGeod D x v η₂) (hux : D.1 (u, x) = t * D.1 (u, v))
    (hxv : D.1 (x, v) = (1 - t) * D.1 (u, v)) :
    ∃ η : C(unitInterval, Rd d), IsConstSpeedGeod D u v η ∧ η (pjI t) = x := by
  set L := D.1 (u, v) with hL
  have ht1' : 0 < 1 - t := by linarith
  have e0 : pjI 0 = 0 := Subtype.ext (pjI_coe_of_mem ⟨le_rfl, zero_le_one⟩)
  have e1 : pjI 1 = 1 := Subtype.ext (pjI_coe_of_mem ⟨zero_le_one, le_rfl⟩)
  let F : unitInterval → Rd d := fun s =>
    if (s : ℝ) ≤ t then η₁ (pjI ((s : ℝ) / t)) else η₂ (pjI (((s : ℝ) - t) / (1 - t)))
  have hFc : Continuous F := by
    refine Continuous.if_le (η₁.continuous.comp (continuous_projIcc.comp
      (continuous_subtype_val.div_const t))) (η₂.continuous.comp (continuous_projIcc.comp
      ((continuous_subtype_val.sub continuous_const).div_const _))) continuous_subtype_val
      continuous_const fun s hs => ?_
    show η₁ (pjI ((s : ℝ) / t)) = η₂ (pjI (((s : ℝ) - t) / (1 - t)))
    rw [hs, div_self ht0.ne', sub_self, zero_div, e1, e0, h1.2.1, h2.1]
  have hp1 : ∀ s : unitInterval, (s : ℝ) ≤ t → ((pjI ((s : ℝ) / t) : unitInterval) : ℝ) = s / t :=
    fun s hs => pjI_coe_of_mem ⟨div_nonneg s.2.1 ht0.le, (div_le_one ht0).2 hs⟩
  have hp2 : ∀ s : unitInterval, ¬ (s : ℝ) ≤ t →
      ((pjI (((s : ℝ) - t) / (1 - t)) : unitInterval) : ℝ) = (s - t) / (1 - t) := fun s hs =>
    pjI_coe_of_mem ⟨div_nonneg (by linarith [not_le.1 hs]) ht1'.le,
      (div_le_one ht1').2 (by linarith [s.2.2])⟩
  have d1 : ∀ a b : unitInterval, D.1 (η₁ a, η₁ b) = |(b : ℝ) - a| * (t * L) := fun a b => by
    rw [h1.2.2 a b, hux, abs_sub_comm]
  have d2 : ∀ a b : unitInterval, D.1 (η₂ a, η₂ b) = |(b : ℝ) - a| * ((1 - t) * L) := fun a b => by
    rw [h2.2.2 a b, hxv, abs_sub_comm]
  have hL0 : 0 ≤ L := D.nonneg u v
  have hend : ∀ s : unitInterval, D.1 (u, F s) = s * L ∧ D.1 (F s, v) = (1 - s) * L ∧
      D.1 (F s, x) = |(s : ℝ) - t| * L := by
    intro s
    by_cases hs : (s : ℝ) ≤ t
    · have hF : F s = η₁ (pjI ((s : ℝ) / t)) := ite_eq_left hs
      have a1 : D.1 (u, F s) = s * L := by
        rw [hF, ← h1.1, d1, hp1 s hs, show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero,
          abs_of_nonneg (div_nonneg s.2.1 ht0.le)]
        field_simp
      have a3 : D.1 (F s, x) = |(s : ℝ) - t| * L := by
        rw [hF, ← h1.2.1, d1, hp1 s hs, show ((1 : unitInterval) : ℝ) = 1 from rfl,
          abs_of_nonneg (by rw [sub_nonneg, div_le_one ht0]; exact hs),
          abs_of_nonpos (by linarith)]
        field_simp; ring
      refine ⟨a1, le_antisymm ?_ ?_, a3⟩
      · have := D.2.triangle (F s) x v
        rw [a3, hxv, abs_of_nonpos (by linarith)] at this; linarith
      · have := D.2.triangle u (F s) v
        rw [a1] at this; linarith
    · have hF : F s = η₂ (pjI (((s : ℝ) - t) / (1 - t))) := ite_eq_right hs
      have hst : t < s := not_le.1 hs
      have a2 : D.1 (F s, v) = (1 - s) * L := by
        rw [hF, ← h2.2.1, d2, hp2 s hs, show ((1 : unitInterval) : ℝ) = 1 from rfl,
          abs_of_nonneg (by rw [sub_nonneg, div_le_one ht1']; linarith [s.2.2])]
        field_simp; ring
      have a3 : D.1 (F s, x) = |(s : ℝ) - t| * L := by
        rw [D.apply_comm, hF, ← h2.1, d2, hp2 s hs, show ((0 : unitInterval) : ℝ) = 0 from rfl,
          sub_zero, abs_of_nonneg (div_nonneg (by linarith) ht1'.le), abs_of_nonneg (by linarith)]
        field_simp
      refine ⟨le_antisymm ?_ ?_, a2, a3⟩
      · have := D.2.triangle u x (F s)
        rw [hux, D.apply_comm x (F s), a3, abs_of_nonneg (by linarith)] at this; linarith
      · have := D.2.triangle u (F s) v
        rw [a2] at this; linarith
  have hup : ∀ a b : unitInterval, (a : ℝ) ≤ b → D.1 (F a, F b) ≤ ((b : ℝ) - a) * L := by
    intro a b hab
    by_cases ha : (a : ℝ) ≤ t
    · by_cases hb : (b : ℝ) ≤ t
      · have hFa : F a = η₁ (pjI ((a : ℝ) / t)) := ite_eq_left ha
        have hFb : F b = η₁ (pjI ((b : ℝ) / t)) := ite_eq_left hb
        rw [hFa, hFb, d1, hp1 a ha, hp1 b hb, ← sub_div, abs_of_nonneg (div_nonneg
          (by linarith) ht0.le)]
        field_simp; rfl
      · have := D.2.triangle (F a) x (F b)
        rw [(hend a).2.2, D.apply_comm x (F b), (hend b).2.2, abs_of_nonpos (by linarith),
          abs_of_nonneg (by linarith [not_le.1 hb])] at this
        linarith
    · have hb : ¬ (b : ℝ) ≤ t := fun hb => ha (hab.trans hb)
      have hFa : F a = η₂ (pjI (((a : ℝ) - t) / (1 - t))) := ite_eq_right ha
      have hFb : F b = η₂ (pjI (((b : ℝ) - t) / (1 - t))) := ite_eq_right hb
      rw [hFa, hFb, d2, hp2 a ha, hp2 b hb, ← sub_div, abs_of_nonneg (div_nonneg
        (by linarith) ht1'.le)]
      field_simp; ring_nf; rfl
  have hinc : ∀ a b : unitInterval, (a : ℝ) ≤ b → D.1 (F a, F b) = ((b : ℝ) - a) * L := by
    intro a b hab
    refine le_antisymm (hup a b hab) ?_
    have h₁ := D.2.triangle u (F a) v
    have h₂ := D.2.triangle (F a) (F b) v
    rw [(hend a).1, (hend b).2.1] at *
    linarith [(hend a).2.1]
  refine ⟨⟨F, hFc⟩, ⟨?_, ?_, fun a b => ?_⟩, ?_⟩
  · show F 0 = u
    have : F 0 = η₁ (pjI (((0 : unitInterval) : ℝ) / t)) := ite_eq_left (by simp [ht0.le])
    rw [this, show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_div, e0, h1.1]
  · show F 1 = v
    have : F 1 = η₂ (pjI ((((1 : unitInterval) : ℝ) - t) / (1 - t))) :=
      ite_eq_right (by simp; linarith)
    rw [this, show ((1 : unitInterval) : ℝ) = 1 from rfl, div_self ht1'.ne', e1, h2.2.1]
  · show D.1 (F a, F b) = |(a : ℝ) - b| * L
    rcases le_total (a : ℝ) b with hab | hab
    · rw [hinc a b hab, abs_of_nonpos (by linarith)]; ring
    · rw [D.apply_comm, hinc b a hab, abs_of_nonneg (by linarith)]
  · show F (pjI t) = x
    have hpt : ((pjI t : unitInterval) : ℝ) = t := pjI_coe_of_mem ⟨ht0.le, ht1.le⟩
    have : F (pjI t) = η₁ (pjI (((pjI t : unitInterval) : ℝ) / t)) := ite_eq_left hpt.le
    rw [this, hpt, div_self ht0.ne', e1, h1.2.1]


/-- **Strict triangle inequality off the unique geodesic** (port of SGG `lt_dist_add_dist_of_notMem_range`): if
geodesics join all pairs and the geodesic `P` from `a` to `b ≠ a` is unique, every `z ∉ {a, b}` off `P` has
`D(a, b) < D(a, z) + D(z, b)` (otherwise geodesics `a → z → b` concatenate to a second geodesic through `z`). -/
theorem lt_dist_add_dist_of_notMem_range (D : ContMetric d)
    (hgeo : ∀ z w : Rd d, ∃ η, IsConstSpeedGeod D z w η) {a b : Rd d} (hab : a ≠ b)
    {P : C(unitInterval, Rd d)} (huniq : ∀ η, IsConstSpeedGeod D a b η → η = P)
    {z : Rd d} (hza : z ≠ a) (hzb : z ≠ b) (hzP : z ∉ range P) :
    D.1 (a, b) < D.1 (a, z) + D.1 (z, b) := by
  have hpos : ∀ x y : Rd d, x ≠ y → 0 < D.1 (x, y) := fun x y hxy =>
    lt_of_le_of_ne (D.nonneg x y) fun h => hxy (D.2.eq_of_eq_zero x y h.symm)
  refine lt_of_le_of_ne (D.2.triangle a z b) fun heq => hzP ?_
  have hL := hpos a b hab
  have haz := hpos a z (Ne.symm hza)
  have hzb' := hpos z b hzb
  set t := D.1 (a, z) / D.1 (a, b) with ht
  have ht0 : 0 < t := div_pos haz hL
  have ht1 : t < 1 := (div_lt_one hL).2 (by linarith)
  have hux : D.1 (a, z) = t * D.1 (a, b) := (div_mul_cancel₀ _ hL.ne').symm
  have hxv : D.1 (z, b) = (1 - t) * D.1 (a, b) := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hL.ne']; linarith
  obtain ⟨η₁, h₁⟩ := hgeo a z
  obtain ⟨η₂, h₂⟩ := hgeo z b
  obtain ⟨η, hη, hηt⟩ := exists_isConstSpeedGeod_through ht0 ht1 h₁ h₂ hux hxv
  exact ⟨pjI t, by rw [← huniq η hη, hηt]⟩

/-- the strict triangle inequality is uniform on compact sets off the geodesic -/
theorem exists_gap_of_isCompact (D : ContMetric d)
    (hgeo : ∀ z w : Rd d, ∃ η, IsConstSpeedGeod D z w η) {a b : Rd d} (hab : a ≠ b)
    {P : C(unitInterval, Rd d)} (huniq : ∀ η, IsConstSpeedGeod D a b η → η = P)
    {Z : Set (Rd d)} (hZ : IsCompact Z) (hZP : ∀ z ∈ Z, z ∉ range P ∧ z ≠ a ∧ z ≠ b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Z, D.1 (a, b) + δ ≤ D.1 (a, z) + D.1 (z, b) := by
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun z hz => absurd hz (notMem_empty z)⟩
  have hcont : Continuous fun z => D.1 (a, z) + D.1 (z, b) :=
    (D.1.continuous.comp (continuous_const.prodMk continuous_id)).add
      (D.1.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨z₀, hz₀, hmin⟩ := hZ.exists_isMinOn hne hcont.continuousOn
  have h := lt_dist_add_dist_of_notMem_range D hgeo hab huniq (hZP z₀ hz₀).2.1 (hZP z₀ hz₀).2.2
    (hZP z₀ hz₀).1
  exact ⟨D.1 (a, z₀) + D.1 (z₀, b) - D.1 (a, b), by linarith, fun z hz => by
    have := hmin hz; simp only [mem_ofPred_eq] at this; linarith⟩

/-- the compact band `{x ∈ H : ρ ≤ |y| ≤ 1}` -/
theorem isCompact_midH_band (hd : 0 < d) (ρ : ℝ) :
    IsCompact {x : Rd d | horiz x = 1 / 2 ∧ ρ ≤ ‖transv x‖ ∧ ‖transv x‖ ≤ 1} := by
  have hh : Continuous (horiz (d := d)) := continuous_const.inner continuous_id
  have ht : Continuous (transv (d := d)) := continuous_id.sub (hh.smul continuous_const)
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (isClosed_eq hh continuous_const).inter ((isClosed_le continuous_const ht.norm).inter
      (isClosed_le ht.norm continuous_const))
  · refine (Metric.isBounded_closedBall (x := (0 : Rd d)) (r := 3 / 2)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h := norm_add_le (horiz x • e₁ d) (transv x)
    rw [HigherDimLFPP.Lower.horiz_add_transv, norm_smul, HigherDimLFPP.Lower.norm_e₁ hd, mul_one,
      Real.norm_eq_abs, hx.1] at h
    norm_num at h
    linarith [hx.2.2]

/-- the event `{M ≤ r}`: `max_t dist(η t, [0, e₁]) ≤ r` iff `η ⊂ T_r` (the body of `STG.maxDev`) -/
theorem iSup_infDist_le_iff (η : C(unitInterval, Rd d)) (r : ℝ) :
    (⨆ t : unitInterval, Metric.infDist (η t) (segment ℝ (0 : Rd d) (e₁ d))) ≤ r ↔
      ∀ t, η t ∈ tubeRd d r := by
  have hc : Continuous fun t : unitInterval => Metric.infDist (η t) (segment ℝ (0 : Rd d) (e₁ d)) :=
    (Metric.continuous_infDist_pt _).comp η.continuous
  exact ciSup_le_iff (isCompact_range hc).bddAbove

/-- **(A7)** (port of SGG `winEvent_of_geod_subset_tube`; G p. 29, Step 4, "A(h) ⟹ B_k", with flaw F9.1's window
events): if the `D`-geodesic `P` from `0` to `e₁` is unique and lies in `T_r`, geodesics join all pairs, and the
conformal identity holds on `V_u = ψ_u(U_R)` up to a constant `c ∈ (0, ∞)`,
`D(z, w; V_u) = c · d′(ϕ_u z, ϕ_u w)` for `z, w ∈ V_u`, then the transported distance `d′` satisfies the window event
of `U_R ∩ H` outside the window `B̄((1/2, u), 2r)`. (`0 < r ≤ R ≤ 1/1000`, `|u| ≤ R`, `K_d = 200`.) -/
theorem winEventRd_of_geod_subset_tube (hd : 0 < d) (D : ContMetric d)
    (hgeo : ∀ z w : Rd d, ∃ η, IsConstSpeedGeod D z w η)
    {P : C(unitInterval, Rd d)} (hP : IsConstSpeedGeod D 0 (e₁ d) P)
    (huniq : ∀ η, IsConstSpeedGeod D 0 (e₁ d) η → η = P)
    {R : ℝ} (hR0 : 0 < R) (hR : R ≤ 1 / 1000) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (huR : ‖u‖ ≤ R)
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hPT : ∀ t, P t ∈ tubeRd d r)
    {d' : Rd d → Rd d → ℝ≥0∞} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hMC : ∀ z ∈ bendDom u 200 R, ∀ w ∈ bendDom u 200 R,
      D.internal (bendDom u 200 R) z w = c * d' (bendPhi u z) (bendPhi u w)) :
    winEventRd d' ((slabU d 200 R ∩ midH d) \ Metric.closedBall ((1 / 2 : ℝ) • e₁ d + u) (2 * r)) := by
  set V := bendDom u 200 R with hV
  have hu1 : ‖u‖ ≤ 1 / 1000 := huR.trans hR
  have hKR : (200 : ℝ) * R ≤ 1 / 4 := by linarith
  have hPV : range P ⊆ V := by
    rintro _ ⟨t, rfl⟩
    exact tubeRd_subset_bendDom hd hR0 hR hu huR hrR (hPT t)
  have h0V : (0 : Rd d) ∈ V := hP.1 ▸ hPV ⟨0, rfl⟩
  have h1V : e₁ d ∈ V := hP.2.1 ▸ hPV ⟨1, rfl⟩
  have he0 : (0 : Rd d) ≠ e₁ d := fun h => by
    have := HigherDimLFPP.Lower.norm_e₁ hd; rw [← h, norm_zero] at this; norm_num at this
  -- Step 1: `D(0, e₁; V) = D(0, e₁)`, since `P ⊂ T_r ⊂ V`
  have h01 : D.internal V 0 (e₁ d) = ENNReal.ofReal (D.1 (0, e₁ d)) :=
    internal_eq_of_isConstSpeedGeod hP hPV
  have h01' : D.internal V 0 (e₁ d) = c * d' 0 (e₁ d) := by
    rw [hMC 0 h0V _ h1V, bendPhi_zero, bendPhi_e₁ hd hu]
  -- Step 2: a uniform gap on the compact band `{x ∈ H : 5r/3 ≤ |y| ≤ 1}`
  obtain ⟨δ, hδ, hgap⟩ := exists_gap_of_isCompact D hgeo he0 huniq (isCompact_midH_band hd (5 * r / 3))
    (fun z hz => by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨t, rfl⟩
        have := norm_transv_le_of_mem_tubeRd hd (hPT t)
        linarith [hz.2.1]
      · rintro rfl
        have := hz.1; rw [HigherDimLFPP.Lower.horiz_zero] at this; norm_num at this
      · rintro rfl
        have := hz.1; rw [HigherDimLFPP.Lower.horiz_e₁ hd] at this; norm_num at this)
  -- Steps 3–4: the window bound with gap `δ / c`
  refine ⟨?_, ENNReal.ofReal δ / c, ENNReal.div_pos_iff.2 ⟨by simpa using hδ, hct⟩, fun q hq => ?_⟩
  · refine lt_top_iff_ne_top.2 fun htop => ?_
    rw [htop, ENNReal.mul_top hc0, h01] at h01'
    exact ENNReal.ofReal_ne_top h01'
  · obtain ⟨hqUH, hqJ⟩ := hq
    obtain ⟨hxH, hx1, hx56⟩ := bendPsi_midline hd hu hu1 hKR hqUH
    obtain ⟨hxV, hφx, -⟩ := bendPsi_mem_bendDom hd hu hu1 hKR hqUH.1
    set x := bendPsi u (hPt d q)
    have hfar : 2 * r < ‖hPt d q - ((1 / 2 : ℝ) • e₁ d + u)‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hqJ; exact hqJ
    have hxZ : x ∈ {x : Rd d | horiz x = 1 / 2 ∧ 5 * r / 3 ≤ ‖transv x‖ ∧ ‖transv x‖ ≤ 1} :=
      ⟨hxH, by linarith, hx1⟩
    have e1 : D.internal V 0 x = c * d' 0 (hPt d q) := by
      rw [hMC 0 h0V _ hxV, bendPhi_zero, hφx]
    have e2 : D.internal V x (e₁ d) = c * d' (hPt d q) (e₁ d) := by
      rw [hMC _ hxV _ h1V, hφx, bendPhi_e₁ hd hu]
    rw [← ENNReal.mul_le_mul_iff_right hc0 hct, mul_add, mul_add, ENNReal.mul_div_cancel hc0 hct,
      ← h01', ← e1, ← e2, h01]
    calc ENNReal.ofReal (D.1 (0, e₁ d)) + ENNReal.ofReal δ = ENNReal.ofReal (D.1 (0, e₁ d) + δ) :=
          (ENNReal.ofReal_add (D.nonneg _ _) hδ.le).symm
      _ ≤ ENNReal.ofReal (D.1 (0, x) + D.1 (x, e₁ d)) := ENNReal.ofReal_le_ofReal (hgap x hxZ)
      _ = ENNReal.ofReal (D.1 (0, x)) + ENNReal.ofReal (D.1 (x, e₁ d)) :=
          ENNReal.ofReal_add (D.nonneg _ _) (D.nonneg _ _)
      _ ≤ D.internal V 0 x + D.internal V x (e₁ d) :=
          add_le_add (D.ofReal_le_internal V _ _) (D.ofReal_le_internal V _ _)


/-- **(A7) in the form produced by `Mob.MobCovRd`** (G (1.3) for `ϕ_u` on `(V_u, U_R)`, `Conformal/Defs.lean`): if
`D_h(z, w; V_u) = D_{h̄+f}(ϕ_u z, ϕ_u w; ϕ_u(V_u))` on `V_u`, the window event holds for the internal metric of
`D_{h̄+f}` on `U_R` (`ϕ_u(V_u) = U_R` by `bendPhi_image_bendDom`). -/
theorem winEventRd_of_mobMetric (hd : 0 < d) (Dh : ContMetric d)
    (hgeo : ∀ z w : Rd d, ∃ η, IsConstSpeedGeod Dh z w η)
    {P : C(unitInterval, Rd d)} (hP : IsConstSpeedGeod Dh 0 (e₁ d) P)
    (huniq : ∀ η, IsConstSpeedGeod Dh 0 (e₁ d) η → η = P)
    {R : ℝ} (hR0 : 0 < R) (hR : R ≤ 1 / 1000) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (huR : ‖u‖ ≤ R)
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hPT : ∀ t, P t ∈ tubeRd d r)
    (D : DistRd d → ContMetric d) (hbar : DistRd d) (f : C(Rd d, ℝ))
    (hMC : ∀ z ∈ bendDom u 200 R, ∀ w ∈ bendDom u 200 R,
      Dh.internal (bendDom u 200 R) z w = Mob.mobMetric D (bendPhi u) (bendDom u 200 R) hbar f z w) :
    winEventRd ((D (addFun hbar f)).internal (slabU d 200 R))
      ((slabU d 200 R ∩ midH d) \ Metric.closedBall ((1 / 2 : ℝ) • e₁ d + u) (2 * r)) := by
  have hKR : (200 : ℝ) * R ≤ 1 / 4 := by linarith
  have himg := bendPhi_image_bendDom hd hu (huR.trans hR) hKR
  refine winEventRd_of_geod_subset_tube hd Dh hgeo hP huniq hR0 hR hu huR hr hrR hPT one_ne_zero
    ENNReal.one_ne_top fun z hz w hw => ?_
  rw [hMC z hz w hw, Mob.mobMetric, himg, one_mul]

end SmallParameterAllDim.G
