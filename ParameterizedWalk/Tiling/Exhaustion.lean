import ParameterizedWalk.Tiling.StarVolume
import ParameterizedWalk.Tiling.ZeroPerimeter
import Mathlib.MeasureTheory.Integral.Average

/-!
# Exhaustions with vanishing perimeter

Blueprint W2 Proposition 3.2 (paper Prop 3.2, request Q6): a connected subgraph `H` of a bounded tiling graph with zero
perimeter at `∞` is exhausted by finite connected induced subgraphs `W_m` such that the total area of the contacts
between `W_m` and its complement in `H` tends to `0`.

The subgraph is given by its vertex set `S` and a `SimpleGraph S` all of whose edges are edges of the tiling.
-/

open scoped BigOperators ENNReal NNReal MeasureTheory Topology
open MeasureTheory Filter

namespace ParameterizedWalk.CellGeometry

open BouRabeeGwynne

variable {d : ℕ} (T : OrthogonalTiling d)

/-- (3.14) The cutset `E(s)` of the ball `B_s(x)`, with each edge oriented from the inside to the outside. -/
def cutSet (x : Euc d) (s : ℝ) : Set (T.V × T.V) :=
  {p | T.adj p.1 p.2 ∧ T.pos p.1 ∈ Metric.ball x s ∧ T.pos p.2 ∉ Metric.ball x s}

/-- The total contact area of a cutset. -/
noncomputable def cutArea (x : Euc d) (s : ℝ) : ℝ≥0∞ :=
  ∑' p : T.V × T.V, (cutSet T x s).indicator (fun p => T.facetVolume p.1 p.2) p

/-- The edges which can belong to a cutset of a sub-ball of `B_r(x)`. -/
private def cutEdges (x : Euc d) (r : ℝ) : Set (T.V × T.V) :=
  {p | T.adj p.1 p.2 ∧ dist (T.pos p.1) x < r ∧ dist (T.pos p.1) x < dist (T.pos p.2) x}

private lemma isOrientedEdgeSet_cutEdges (x : Euc d) (r : ℝ) :
    IsOrientedEdgeSet (cutEdges T x r) :=
  ⟨fun _ hp => hp.1, fun _ hp hq => lt_asymm hp.2.2 hq.2.2⟩

private lemma dualPolytope_subset_tildeRegion (x : Euc d) (r : ℝ) {p : T.V × T.V}
    (hp : p ∈ cutEdges T x r) :
    T.toTilingData.dualPolytope p.1 p.2 ⊆ tildeRegion T (Metric.ball x r) := by
  intro y hy
  refine Set.mem_iUnion₂.mpr ⟨p.1, Metric.mem_ball.mpr hp.2.1, Or.inr ?_⟩
  exact Set.mem_iUnion₂.mpr ⟨p.2, hp.1, hy⟩

/-- (3.16) and the choice of radius (3.17): some `s ∈ (r/2, r)` has a cutset of total area at most
`2d Vol_d(\widetilde{B_r(x)}) / r`. -/
theorem exists_cutArea_le (hd : 1 ≤ d) (x : Euc d) {r : ℝ} (hr : 0 < r) :
    ∃ s ∈ Set.Ioo (r / 2) r, cutArea T x s ≤
      2 * (d * volume (tildeRegion T (Metric.ball x r))) / ENNReal.ofReal r := by
  have := countable_vertices T
  classical
  -- the integrand as a sum of indicators of intervals
  let c : T.V × T.V → ℝ≥0∞ := fun p => if T.adj p.1 p.2 then T.facetVolume p.1 p.2 else 0
  let I : T.V × T.V → Set ℝ := fun p => Set.Ioc (dist (T.pos p.1) x) (dist (T.pos p.2) x)
  have hcut : ∀ s, cutArea T x s = ∑' p, (I p).indicator (fun _ => c p) s := by
    intro s
    refine tsum_congr fun p => ?_
    by_cases hadj : T.adj p.1 p.2
    · by_cases hs : s ∈ I p
      · have hmem : p ∈ cutSet T x s :=
          ⟨hadj, Metric.mem_ball.mpr hs.1, fun h => absurd (Metric.mem_ball.mp h) (not_lt.mpr hs.2)⟩
        simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hs, c, hadj]
      · have hnot : p ∉ cutSet T x s := fun hmem =>
          hs ⟨Metric.mem_ball.mp hmem.2.1, not_lt.mp fun h => hmem.2.2 (Metric.mem_ball.mpr h)⟩
        simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hs]
    · have hnot : p ∉ cutSet T x s := fun hmem => hadj hmem.1
      simp [Set.indicator_of_notMem hnot, c, hadj]
  have hmeas : Measurable (cutArea T x) := by
    have : cutArea T x = fun s => ∑' p, (I p).indicator (fun _ => c p) s := funext hcut
    rw [this]
    exact Measurable.tsum fun p => measurable_const.indicator measurableSet_Ioc
  -- Tonelli
  let s₀ : Set ℝ := Set.Ioo (r / 2) r
  have hs₀ : volume s₀ = ENNReal.ofReal (r / 2) := by
    rw [Real.volume_Ioo]; congr 1; ring
  have hint : ∫⁻ s in s₀, cutArea T x s ≤
      ∑' p : cutEdges T x r, ENNReal.ofReal ‖T.pos p.1.2 - T.pos p.1.1‖ *
        T.facetVolume p.1.1 p.1.2 := by
    simp_rw [hcut]
    rw [lintegral_tsum fun p =>
      (measurable_const.indicator measurableSet_Ioc).aemeasurable, tsum_subtype (cutEdges T x r)
      (fun p => ENNReal.ofReal ‖T.pos p.2 - T.pos p.1‖ * T.facetVolume p.1 p.2)]
    refine ENNReal.tsum_le_tsum fun p => ?_
    by_cases hp : p ∈ cutEdges T x r
    · rw [Set.indicator_of_mem hp, lintegral_indicator_const measurableSet_Ioc]
      have hc : c p = T.facetVolume p.1 p.2 := by simp [c, hp.1]
      have hlen : (volume.restrict s₀) (I p) ≤ ENNReal.ofReal ‖T.pos p.2 - T.pos p.1‖ := by
        refine (Measure.restrict_apply_le _ _).trans ?_
        rw [Real.volume_Ioc]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← dist_eq_norm]
        have := dist_triangle (T.pos p.2) (T.pos p.1) x
        linarith
      rw [hc, mul_comm]
      gcongr
    · rw [Set.indicator_of_notMem hp]
      refine le_of_eq ?_
      rw [← lintegral_zero (μ := volume.restrict s₀)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      by_cases hsI : s ∈ I p
      · by_cases hadj : T.adj p.1 p.2
        · exact absurd ⟨hadj, hsI.1.trans hs.2, hsI.1.trans_le hsI.2⟩ hp
        · simp [c, hadj]
      · exact Set.indicator_of_notMem hsI _
  have hint' : ∫⁻ s in s₀, cutArea T x s ≤ d * volume (tildeRegion T (Metric.ball x r)) :=
    hint.trans (tsum_norm_mul_facetVolume_le hd (isOrientedEdgeSet_cutEdges T x r)
      fun p hp => dualPolytope_subset_tildeRegion T x r hp)
  have hne : volume s₀ ≠ 0 := by
    rw [hs₀]; simpa using half_pos hr
  obtain ⟨s, hs, hle⟩ := exists_le_setLAverage (μ := volume) hne (by rw [hs₀]; simp)
    hmeas.aemeasurable
  refine ⟨s, hs, hle.trans ?_⟩
  rw [setLAverage_eq, hs₀, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hinv : (ENNReal.ofReal r / 2)⁻¹ = 2 / ENNReal.ofReal r :=
    ENNReal.inv_div (Or.inr (by simp)) (Or.inr (by simp [hr]))
  rw [ENNReal.div_eq_inv_mul, hinv, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_comm 2,
    mul_assoc, mul_comm _ 2]
  gcongr

variable {T}

/-- The cut radius for one pair of the family in (1.10), after discarding the pairs with (3.13) violated. -/
private lemma exists_cut_radius (hd : 1 ≤ d) (x : Euc d) (r : ℝ≥0) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ r ∧
      (∀ z ∈ singularSet T, z ∈ Metric.ball x ((r : ℝ) / 2) → z ∈ Metric.ball x s) ∧
      (∀ y ∈ Metric.ball x s, ∃ z ∈ singularSet T, dist y z < 2 * s) ∧
      cutArea T x s ≤ 2 * (d * (volume (tildeRegion T (Metric.ball x r) ∪ Metric.ball x r) /
        (r : ℝ≥0∞))) := by
  by_cases hX : ((Metric.ball x ((r : ℝ) / 2)) ∩ singularSet T).Nonempty
  · obtain ⟨z₀, hz₀, hz₀X⟩ := hX
    have hr : (0 : ℝ) < r := by
      have := Metric.mem_ball.mp hz₀
      have := dist_nonneg (x := z₀) (y := x)
      linarith
    obtain ⟨s, hs, hle⟩ := exists_cutArea_le T hd x hr
    refine ⟨s, by linarith [hs.1], hs.2.le, fun z _ hz => Metric.ball_subset_ball hs.1.le hz,
      fun y hy => ⟨z₀, hz₀X, ?_⟩, hle.trans ?_⟩
    · have h1 := Metric.mem_ball.mp hy
      have h2 := Metric.mem_ball.mp hz₀
      have h3 := dist_triangle_right y z₀ x
      linarith [hs.1]
    · rw [ENNReal.ofReal_coe_nnreal]
      have hm : volume (tildeRegion T (Metric.ball x r)) ≤
          volume (tildeRegion T (Metric.ball x r) ∪ Metric.ball x r) :=
        measure_mono Set.subset_union_left
      calc
        _ ≤ 2 * (d * volume (tildeRegion T (Metric.ball x r) ∪ Metric.ball x r)) / (r : ℝ≥0∞) := by
          gcongr
        _ = _ := by simp only [ENNReal.div_eq_inv_mul]; ring
  · refine ⟨0, le_rfl, r.2, fun z hz hzb => (hX ⟨z, hzb, hz⟩).elim, fun y hy => ?_, ?_⟩
    · simp at hy
    · have : cutArea T x 0 = 0 := by
        refine ENNReal.tsum_eq_zero.mpr fun p => Set.indicator_of_notMem ?_ _
        intro hp
        simpa using hp.2.1
      rw [this]
      exact zero_le

/-- For each `ε`, a family of balls covering `X`, with small radii, near `X`, and with cutsets of total area at most
`2dε`: (3.12), (3.13), (3.17), (3.19). -/
private lemma exists_cut_family (hd : 2 ≤ d) (hz : ZeroPerimeterAtInfinity T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : ℕ → Euc d) (s : ℕ → ℝ),
      (singularSet T ⊆ ⋃ j, Metric.ball (x j) (s j)) ∧
      (∀ j, ∀ y ∈ Metric.ball (x j) (s j), ∃ z ∈ singularSet T, dist y z < 2 * s j) ∧
      (∀ j, omega d * ENNReal.ofReal (s j) ^ (d - 1) ≤ ENNReal.ofReal ε) ∧
      ∑' j, cutArea T (x j) (s j) ≤ 2 * (d * ENNReal.ofReal ε) := by
  obtain ⟨x, r, hcov, hsum⟩ := hz ε hε
  choose s hs0 hsr hscov hsnear hsarea using fun j => exists_cut_radius (T := T) (by omega) (x j) (r j)
  refine ⟨x, s, ?_, hsnear, ?_, ?_⟩
  · intro z hz
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hz)
    exact Set.mem_iUnion.mpr ⟨j, hscov j z hz hj⟩
  · intro j
    refine le_trans ?_ (omega_mul_pow_le T hd hsum j)
    gcongr
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hsr j)
  · calc
      _ ≤ ∑' j, 2 * (d * (volume (tildeRegion T (Metric.ball (x j) (r j)) ∪ Metric.ball (x j) (r j)) /
            (r j : ℝ≥0∞))) := ENNReal.tsum_le_tsum hsarea
      _ = 2 * (d * ∑' j, volume (tildeRegion T (Metric.ball (x j) (r j)) ∪ Metric.ball (x j) (r j)) /
            (r j : ℝ≥0∞)) := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ _ := by gcongr

private noncomputable def scale (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((n : ℝ) + 1))

private lemma tendsto_scale : Tendsto scale atTop (𝓝 0) := by
  have := (ENNReal.continuous_ofReal.tendsto 0).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h : scale = fun n : ℕ => ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := funext fun n => by simp [scale]
  rw [h]
  simpa [Function.comp_def] using this

/-- The graph-theoretic part of Prop 3.2: in a connected graph, an increasing exhaustion by finite sets gives
an increasing exhaustion by finite connected induced subgraphs (the components of a fixed vertex). -/
theorem exists_connected_exhaustion {S : Type*} (H : SimpleGraph S) (hconn : H.Connected)
    (B : ℕ → Set S) (hmono : Monotone B) (hfin : ∀ m, (B m).Finite) (hcov : ∀ a, ∃ m, a ∈ B m)
    {v : S} (hv : v ∈ B 0) :
    ∃ W : ℕ → Finset S, Monotone W ∧ (∀ a, ∃ m, a ∈ W m) ∧
      (∀ m, (H.induce (W m : Set S)).Connected) ∧ (∀ m, (W m : Set S) ⊆ B m) ∧
      ∀ m a b, a ∈ W m → H.Adj a b → b ∉ W m → b ∉ B m := by
  classical
  have hvm (m : ℕ) : v ∈ B m := hmono (Nat.zero_le m) hv
  let R (m : ℕ) : Set S :=
    {a | ∃ h : a ∈ B m, (H.induce (B m)).Reachable ⟨v, hvm m⟩ ⟨a, h⟩}
  have hRB (m : ℕ) : R m ⊆ B m := fun a ha => ha.1
  have hRfin (m : ℕ) : (R m).Finite := (hfin m).subset (hRB m)
  have hmem (m : ℕ) (a : S) : a ∈ (hRfin m).toFinset ↔ a ∈ R m := Set.Finite.mem_toFinset _
  have hvR (m : ℕ) : v ∈ R m := ⟨hvm m, SimpleGraph.Reachable.refl _⟩
  have hext (m : ℕ) {a b : S} (ha : a ∈ R m) (hab : H.Adj a b) (hb : b ∈ B m) : b ∈ R m := by
    obtain ⟨h, hr⟩ := ha
    refine ⟨hb, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
    simpa using hab
  have hRmono : Monotone R := by
    intro m m' hmm a ha
    obtain ⟨h, hr⟩ := ha
    exact ⟨hmono hmm h, hr.map (SimpleGraph.induceHomOfLE H (hmono hmm)).toHom⟩
  refine ⟨fun m => (hRfin m).toFinset, ?_, ?_, ?_, ?_, ?_⟩
  · intro m m' hmm a ha
    exact (hmem m' a).mpr (hRmono hmm ((hmem m a).mp ha))
  · intro a
    have hreach : H.Reachable v a := hconn.preconnected v a
    rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
    induction hreach with
    | refl => exact ⟨0, (hmem 0 v).mpr (hvR 0)⟩
    | @tail a' b _ hab ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨m', hm'⟩ := hcov b
      refine ⟨max m m', (hmem _ _).mpr (hext _ (hRmono (le_max_left m m') ((hmem m a').mp hm)) hab
        (hmono (le_max_right m m') hm'))⟩
  · intro m
    set W : Set S := ((hRfin m).toFinset : Set S) with hW
    have hWeq : W = R m := by
      ext a
      simp only [hW, Finset.mem_coe]
      exact hmem m a
    have hvW : v ∈ W := by rw [hWeq]; exact hvR m
    have hreach : ∀ y : B m, (H.induce (B m)).Reachable ⟨v, hvm m⟩ y →
        ∃ hy : y.1 ∈ W, (H.induce W).Reachable ⟨v, hvW⟩ ⟨y.1, hy⟩ := by
      intro y hy
      rw [SimpleGraph.reachable_iff_reflTransGen] at hy
      induction hy with
      | refl => exact ⟨hvW, SimpleGraph.Reachable.refl _⟩
      | @tail y' z _ hab ih =>
        obtain ⟨hy', hr⟩ := ih
        have hab' : H.Adj y'.1 z.1 := by simpa using hab
        have hz : z.1 ∈ W := by
          rw [hWeq] at hy' ⊢
          exact hext m hy' hab' z.2
        refine ⟨hz, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
        simpa using hab'
    have hall : ∀ a : W, (H.induce W).Reachable ⟨v, hvW⟩ a := by
      rintro ⟨a, ha⟩
      have haR : a ∈ R m := by rw [← hWeq]; exact ha
      obtain ⟨hB, hr⟩ := haR
      exact (hreach ⟨a, hB⟩ hr).2
    exact (SimpleGraph.connected_iff _).mpr
      ⟨fun a b => (hall a).symm.trans (hall b), ⟨⟨v, hvW⟩⟩⟩
  · intro m a ha
    exact hRB m ((hmem m a).mp (by simpa using ha))
  · intro m a b ha hab hb hbB
    exact hb ((hmem m b).mpr (hext m ((hmem m a).mp ha) hab hbB))

/-- **Paper Prop 3.2; blueprint W2 Proposition 3.2** (request Q6). Let `H` be a connected subgraph, with vertex set
`S`, of a bounded tiling graph with zero perimeter at `∞`. Then there is an increasing sequence `W m` of finite
sets of vertices of `H` exhausting `S`, each inducing a connected subgraph of `H` (hence also all edges of `H` are
eventually in the induced subgraphs), such that (3.11) `∑_{a ∈ W m} ∑_{b ∼_H a, b ∉ W m} Vol_{d-1}(P_a ∩ P_b) → 0`. -/
theorem exists_exhaustion_perimeter_tendsto_zero (hd : 2 ≤ d)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hz : ZeroPerimeterAtInfinity T)
    {S : Set T.V} (H : SimpleGraph S) (hH : ∀ a b, H.Adj a b → T.adj a b) (hconn : H.Connected) :
    ∃ W : ℕ → Finset S, Monotone W ∧ (∀ a, ∃ m, a ∈ W m) ∧
      (∀ m, (H.induce (W m : Set S)).Connected) ∧
      Tendsto (fun m => ∑ a ∈ W m, ∑' b : S,
        {b : S | H.Adj a b ∧ b ∉ W m}.indicator (fun b : S => T.facetVolume a b) b) atTop (𝓝 0) := by
  classical
  have hX : IsClosed (singularSet T) := isClosed_singularSet T
  have hε (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  choose x s hcov hnear hsmall harea using fun n => exists_cut_family (T := T) hd hz (hε n)
  have hsmall' {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ j, s n j < δ := by
    have hc : 0 < omega d * ENNReal.ofReal δ ^ (d - 1) :=
      ENNReal.mul_pos omega_pos.ne' (pow_ne_zero _ (by simpa using hδ))
    have hlim := tendsto_scale
    filter_upwards [hlim.eventually (gt_mem_nhds hc)] with n hn j
    by_contra hge
    refine absurd (hsmall n j) (not_le.mpr (hn.trans_le ?_))
    gcongr
    exact not_lt.mp hge
  -- the vertex sets (3.18)
  let A (n : ℕ) : Set S := {a | ∀ j, T.pos a ∉ Metric.ball (x n j) (s n j)}
  have hAfin (n : ℕ) : (A n).Finite := by
    let K : Set (Euc d) := closure (⋃ v, (T.cell v).carrier) \ ⋃ j, Metric.ball (x n j) (s n j)
    have hK : IsCompact K := hb.isCompact_closure.diff (isOpen_iUnion fun j => Metric.isOpen_ball)
    have hKX : Disjoint K (singularSet T) :=
      Set.disjoint_left.mpr fun y hy hyX => hy.2 (hcov n hyX)
    refine ((finite_cellsMeeting_of_isCompact T hK hKX).preimage
      Subtype.val_injective.injOn).subset fun a ha => ?_
    refine ⟨T.pos a, interior_subset (T.pos_mem_interior a), ?_, ?_⟩
    · exact subset_closure (Set.mem_iUnion.mpr ⟨a, interior_subset (T.pos_mem_interior a)⟩)
    · intro hmem
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
      exact ha j hj
  have hAev (a : S) : ∀ᶠ n in atTop, a ∈ A n := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hX.isOpen_compl _ (pos_notMem_singularSet T a)
    filter_upwards [hsmall' (half_pos hδ)] with n hn j hj
    obtain ⟨z, hzX, hzd⟩ := hnear n j _ hj
    refine hball (Metric.mem_ball'.mpr ?_) hzX
    have := hn j
    rw [dist_comm] at hzd ⊢
    linarith
  have hstep (n : ℕ) : ∃ n', n < n' ∧ A n ⊆ A n' := by
    have hall : ∀ᶠ n' in atTop, ∀ a ∈ A n, a ∈ A n' :=
      (Filter.eventually_all_finite (hAfin n)).mpr fun a _ => hAev a
    obtain ⟨n', hn', hsub⟩ := (hall.and (eventually_gt_atTop n)).exists.imp fun _ h => h.symm
    exact ⟨n', hn', hsub⟩
  choose f hf1 hf2 using hstep
  obtain ⟨v, -⟩ : ∃ v : S, True := by
    obtain ⟨v⟩ := hconn.nonempty
    exact ⟨v, trivial⟩
  obtain ⟨n₀, hn₀⟩ := (hAev v).exists
  let k : ℕ → ℕ := fun m => Nat.rec n₀ (fun _ n => f n) m
  have hk : StrictMono k := strictMono_nat_of_lt_succ fun m => hf1 (k m)
  let B (m : ℕ) : Set S := A (k m)
  have hBmono : Monotone B := monotone_nat_of_le_succ fun m => hf2 (k m)
  have hBcov (a : S) : ∃ m, a ∈ B m :=
    (hk.tendsto_atTop.eventually (hAev a)).exists
  obtain ⟨W, hWmono, hWcov, hWconn, hWB, hWout⟩ :=
    exists_connected_exhaustion H hconn B hBmono (fun m => hAfin (k m)) hBcov (v := v) hn₀
  refine ⟨W, hWmono, hWcov, hWconn, ?_⟩
  -- the perimeter
  let F (n : ℕ) (p : T.V × T.V) : ℝ≥0∞ :=
    ∑' j, (cutSet T (x n j) (s n j)).indicator (fun p => T.facetVolume p.1 p.2) p
  have htotal (n : ℕ) : ∑' p, F n p ≤ 2 * (d * scale n) := by
    rw [ENNReal.tsum_comm]
    exact harea n
  have hperim (m : ℕ) : ∑ a ∈ W m, ∑' b : S,
      {b : S | H.Adj a b ∧ b ∉ W m}.indicator (fun b : S => T.facetVolume a b) b ≤
        2 * (d * scale (k m)) := by
    refine le_trans ?_ (htotal (k m))
    have hterm : ∀ a b : S, a ∈ W m →
        {b : S | H.Adj a b ∧ b ∉ W m}.indicator (fun b : S => T.facetVolume a b) b ≤
          F (k m) (b.1, a.1) := by
      intro a b ha
      by_cases hab : H.Adj a b ∧ b ∉ W m
      · rw [Set.indicator_of_mem (show b ∈ {b : S | H.Adj a b ∧ b ∉ W m} from hab)]
        have hbB := hWout m a b ha hab.1 hab.2
        have haB : a ∈ B m := hWB m ha
        have hexists : ∃ j, T.pos b ∈ Metric.ball (x (k m) j) (s (k m) j) := by
          by_contra hne
          exact hbB fun j hj => hne ⟨j, hj⟩
        obtain ⟨j, hj⟩ := hexists
        refine le_trans ?_ (ENNReal.le_tsum j)
        have hmem : ((b.1, a.1) : T.V × T.V) ∈ cutSet T (x (k m) j) (s (k m) j) :=
          ⟨T.adj_symm (hH a b hab.1), hj, haB j⟩
        rw [Set.indicator_of_mem hmem]
        exact (T.toTilingData.facetVolume_symm _ _).le
      · rw [Set.indicator_of_notMem (show b ∉ {b : S | H.Adj a b ∧ b ∉ W m} from hab)]
        exact zero_le
    calc
      _ ≤ ∑ a ∈ W m, ∑' b : S, F (k m) (b.1, a.1) :=
          Finset.sum_le_sum fun a ha => ENNReal.tsum_le_tsum fun b => hterm a b ha
      _ ≤ ∑' a : S, ∑' b : S, F (k m) (b.1, a.1) := ENNReal.sum_le_tsum _
      _ = ∑' q : S × S, F (k m) (q.2.1, q.1.1) := (ENNReal.tsum_prod (f := fun a b : S => F (k m) (b.1, a.1))).symm
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective (f := fun q : S × S => (q.2.1, q.1.1))
          (fun q q' h => by
            have h1 := congrArg Prod.fst h
            have h2 := congrArg Prod.snd h
            exact Prod.ext (Subtype.ext h2) (Subtype.ext h1)) _
  have hlim : Tendsto (fun m : ℕ => 2 * (d * scale (k m))) atTop (𝓝 0) := by
    have h2 := tendsto_scale.comp hk.tendsto_atTop
    have h3 := ENNReal.Tendsto.const_mul (a := (d : ℝ≥0∞)) h2 (Or.inr (ENNReal.natCast_ne_top d))
    have h4 := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) h3 (Or.inr (by simp))
    simpa [Function.comp_def] using h4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) hperim

end ParameterizedWalk.CellGeometry
