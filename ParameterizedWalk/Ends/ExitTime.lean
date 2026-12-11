import ParameterizedWalk.Glue.RefGraphGeometry
import ParameterizedWalk.LInfty.QuadraticBarrier
import ParameterizedWalk.Walk.LaplaceTransform
import ParameterizedWalk.Revised.S2Walk
import ParameterizedWalk.Revised.S35Geometry
import ParameterizedWalk.Discrete.WellPosedness

/-!
# The exit time bound (Proposition 3.10) — packet PW2-E

Revised paper (L. Bonanno, 7 Dec 2026), §3.4, PDF pp. 22–23: for the walk reflected off of `∞` with rate `π(v)/Vol_d(P_v)`, a
non-empty `A ⊆ V[U]` with connected induced subgraph and `T = inf{t : X_t ∈ V \ A}`, `sup_{v ∈ A} E_v[T] ≤ diam(Q_A)²/d` (3.44).

The proof is the paper's (Laplace transform and barrier):

* `lintegral_le_of_laplace`: if `(1 - E[e^{-λT}])/λ ≤ M` for every `λ > 0`, then `E[T] ≤ M` (Fatou along `λ = 1/(n+1)`, since
  `(1 - e^{-λt})/λ → t` for `t ∈ [0, ∞]`, `tendsto_one_sub_laplaceTop`);
* `lintegral_hitT_le`: for a reflected walk with rate `π/b` on a connected graph, by Lemma 2.18 (`u(v) = E_v[e^{-λT}]` for the
  minimizer with killing `λb` and boundary value `1`), a bound `(1 - u(x))/λ ≤ M` on the minimizers gives `E_x[T] ≤ M`;
* `IsKilledMinimizer.one_sub_div_le_quadraticBarrier`: the barrier bound (3.A4) (blueprint W2 Lemma 3.H) on the whole tiling
  graph `toConductanceGraph T hfin`, from (3.A6) (`tsum_pairing_normSq_eq`) and the comparison `one_sub_div_le_barrier`; on the
  reference graph it is `IsKilledMinimizer.one_sub_div_le_normSqBarrier` (PW-GLUE1);
* `lintegral_hitT_le_of_setting3`: (3.44) for the walk on `G` (connected); `lintegral_hitT_le_refGraph_of_setting3`: (3.44) for the walk
  on the reference graph `(V̄[U], Ē[U])`, which contains every edge with an endpoint in `A` and is connected without any
  assumption on `G`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace ParameterizedWalk.ExitBound

open BouRabeeGwynne ReflectedWalk ParameterizedWalk CellGeometry

universe u

/-! ## From the Laplace transform to the expectation -/

/-- `(1 - e^{-λ t})/λ → t` as `λ = 1/(n+1) ↓ 0`, in `[0, ∞]` (with `e^{-λ ∞} = 0`). -/
lemma tendsto_one_sub_laplaceTop (t : WithTop ℝ≥0) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((1 - laplaceTop (1 / ((n : ℝ) + 1)) t) / (1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (t : ℝ≥0∞)) := by
  rcases eq_or_ne t ⊤ with rfl | ht
  · have h : (fun n : ℕ => ENNReal.ofReal ((1 - laplaceTop (1 / ((n : ℝ) + 1)) ⊤) / (1 / ((n : ℝ) + 1)))) =
        fun n : ℕ => ENNReal.ofReal ((n : ℝ) + 1) := by
      funext n
      rw [laplaceTop_top, sub_zero, one_div_one_div]
    rw [h]
    exact ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  · obtain ⟨s, rfl⟩ := WithTop.ne_top_iff_exists.1 ht
    have hderiv : HasDerivAt (fun l : ℝ => 1 - Real.exp (-l * s)) (s : ℝ) 0 := by
      have h1 : HasDerivAt (fun l : ℝ => -l * s) (-1 * (s : ℝ)) 0 := (hasDerivAt_id' (0 : ℝ)).neg.mul_const _
      exact (h1.exp.const_sub 1).congr_deriv (by simp)
    have hlam' : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun n => by simp only [mem_compl_iff, mem_singleton_iff]; positivity)
    have hlim := hderiv.tendsto_slope_zero.comp hlam'
    have hfun : (fun n : ℕ => (1 - laplaceTop (1 / ((n : ℝ) + 1)) (s : WithTop ℝ≥0)) / (1 / ((n : ℝ) + 1))) =
        (fun t => t⁻¹ • ((fun l : ℝ => 1 - Real.exp (-l * s)) (0 + t) - (fun l : ℝ => 1 - Real.exp (-l * s)) 0)) ∘
          fun n : ℕ => 1 / ((n : ℝ) + 1) := by
      funext n
      simp only [Function.comp, laplaceTop_coe, zero_add, neg_zero, zero_mul, Real.exp_zero, sub_self, sub_zero,
        smul_eq_mul]
      ring
    have hlim2 : Tendsto (fun n : ℕ => (1 - laplaceTop (1 / ((n : ℝ) + 1)) (s : WithTop ℝ≥0)) /
        (1 / ((n : ℝ) + 1))) atTop (𝓝 (s : ℝ)) := by
      rw [hfun]
      exact hlim
    have hlim3 := ENNReal.tendsto_ofReal hlim2
    rw [ENNReal.ofReal_coe_nnreal] at hlim3
    exact hlim3

/-- A `[0, ∞]`-valued time whose Laplace transforms are a.e. strongly measurable is a.e. measurable: it is the pointwise limit
of `(1 - e^{-λT})/λ` (`tendsto_one_sub_laplaceTop`). So `E[T] = ∫⁻ T` is a genuine expectation. -/
lemma aemeasurable_of_laplace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → WithTop ℝ≥0}
    (hT : ∀ lam : ℝ, 0 < lam → AEStronglyMeasurable (fun ω => laplaceTop lam (T ω)) P) :
    AEMeasurable (β := ℝ≥0∞) (fun ω => T ω) P :=
  aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (((hT _ (by positivity)).aemeasurable.const_sub 1).div_const _).ennreal_ofReal)
    (Eventually.of_forall fun ω => tendsto_one_sub_laplaceTop (T ω))

/-- The hitting time of a non-empty set by a reflected walk is a.e. measurable (as a `[0, ∞]`-valued function). -/
lemma aemeasurable_hitT {V : Type u} [Countable V] {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer}
    {𝓧 : ProcessFamily V} (h : IsReflectedWalk G w hmin 𝓧) {B : Set V} (hB : B.Nonempty) (x : V) :
    AEMeasurable (β := ℝ≥0∞) (fun ω => hitT B (𝓧.trajectory ω)) (𝓧.P x) :=
  aemeasurable_of_laplace fun _ hlam =>
    (Revised.S2.integrable_laplaceTop_hitT h hB hlam.le x).aestronglyMeasurable

/-- **From the Laplace transform to the expectation**: if `T ∈ [0, ∞]` satisfies `(1 - E[e^{-λT}])/λ ≤ M` for every `λ > 0`
(with `e^{-λ∞} = 0`), then `E[T] ≤ M`. -/
theorem lintegral_le_of_laplace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → WithTop ℝ≥0} (hT : ∀ lam : ℝ, 0 < lam → Integrable (fun ω => laplaceTop lam (T ω)) P) {M : ℝ}
    (hM : ∀ lam : ℝ, 0 < lam → (1 - ∫ ω, laplaceTop lam (T ω) ∂P) / lam ≤ M) :
    ∫⁻ ω, (T ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal M := by
  set lam : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hlam
  have hlam0 : ∀ n, 0 < lam n := fun n => by positivity
  set f : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal ((1 - laplaceTop (lam n) (T ω)) / lam n) with hf
  have hfm : ∀ n, AEMeasurable (f n) P := fun n =>
    (((hT _ (hlam0 n)).aestronglyMeasurable.aemeasurable.const_sub 1).div_const _).ennreal_ofReal
  have hfle : ∀ n, ∫⁻ ω, f n ω ∂P ≤ ENNReal.ofReal M := by
    intro n
    have hnn : 0 ≤ᵐ[P] fun ω => (1 - laplaceTop (lam n) (T ω)) / lam n :=
      Eventually.of_forall fun ω => div_nonneg (sub_nonneg.2 (laplaceTop_le_one (hlam0 n).le _)) (hlam0 n).le
    have hi : Integrable (fun ω => (1 - laplaceTop (lam n) (T ω)) / lam n) P :=
      ((integrable_const 1).sub (hT _ (hlam0 n))).div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_div, integral_sub (integrable_const 1) (hT _ (hlam0 n)), integral_const, probReal_univ,
      one_smul]
    exact hM _ (hlam0 n)
  calc ∫⁻ ω, (T ω : ℝ≥0∞) ∂P = ∫⁻ ω, liminf (fun n => f n ω) atTop ∂P :=
        lintegral_congr fun ω => ((tendsto_one_sub_laplaceTop (T ω)).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ ω, f n ω ∂P) atTop := lintegral_liminf_le' hfm
    _ ≤ ENNReal.ofReal M := liminf_le_of_frequently_le' (Frequently.of_forall hfle)

/-- **The expected hitting time from the killed minimizers** (Lemma 2.18 and `lintegral_le_of_laplace`): for the reflected walk
with rate `π/b` on a connected graph (`b > 0` summable), and a non-empty `B`, if every minimizer `u` of the energy with killing
`λ b` and boundary value `1` on `B` satisfies `(1 - u(x))/λ ≤ M`, then `E_x[inf{t : X_t ∈ B}] ≤ M`. -/
theorem lintegral_hitT_le {V : Type u} [Countable V] [Nontrivial V] {G : ConductanceGraph V}
    (hG : G.toSimpleGraph.Connected) {b : V → ℝ≥0} (hbpos : ∀ v, 0 < b v) (hbsum : Summable fun v => (b v : ℝ))
    {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V} (h : IsReflectedWalk G (fun v => G.pi v / b v) hmin 𝓧)
    {B : Set V} (hB : B.Nonempty) (x : V) {M : ℝ}
    (hbar : ∀ lam : ℝ≥0, 0 < lam → ∀ u : V → ℝ, IsKilledMinimizer G (fun v => lam * b v) B (fun _ => 1) u →
      (1 - u x) / lam ≤ M) :
    ∫⁻ ω, (hitT B (𝓧.trajectory ω) : ℝ≥0∞) ∂𝓧.P x ≤ ENNReal.ofReal M := by
  refine lintegral_le_of_laplace (fun lam hlam => Revised.S2.integrable_laplaceTop_hitT h hB hlam.le x)
    fun lam hlam => ?_
  set l : ℝ≥0 := ⟨lam, hlam.le⟩ with hl
  have hks : Summable (Bᶜ.indicator fun v => ((l * b v : ℝ≥0) : ℝ)) :=
    ((hbsum.mul_left lam).congr fun v => (NNReal.coe_mul l (b v)).symm).indicator _
  obtain ⟨u, hu⟩ := exists_isKilledMinimizer hG hB ⟨fun _ => 1, fun _ _ => rfl, killedEnergy_const_lt_top hks 1⟩
  have hux := eq_integral_laplaceTop_hitT_of_killing hG hbpos hbsum h l hB hu x
  have hb := hbar l (show (0 : ℝ≥0) < l from hlam) u hu
  rw [hux] at hb
  exact hb

/-! ## The barrier on the whole tiling graph -/

section Tiling

variable {d : ℕ} {T : OrthogonalTiling d}

/-- `Vol_d(P_v)`, as a non-negative real. -/
noncomputable def cellVolume (T : OrthogonalTiling d) (v : T.V) : ℝ≥0 := (volume (T.cell v).carrier).toNNReal

lemma coe_cellVolume (v : T.V) : (cellVolume T v : ℝ) = (volume (T.cell v).carrier).toReal := rfl

lemma cellVolume_pos (v : T.V) : 0 < cellVolume T v :=
  ENNReal.toNNReal_pos ((isOpen_interior.measure_pos volume (T.cell v).interior_nonempty).trans_le
    (measure_mono interior_subset)).ne' (T.cell v).compact.measure_lt_top.ne

/-- `∑_v Vol_d(P_v) < ∞` for a bounded tiling: the cells have disjoint interiors and null boundaries. -/
lemma summable_cellVolume (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) :
    Summable fun v => (cellVolume T v : ℝ) := by
  have h1 : ∑' v, volume (T.cell v).carrier = volume (⋃ v, interior (T.cell v).carrier) := by
    rw [measure_iUnion (fun v w hvw => T.interiors_pairwise_disjoint hvw) fun _ => isOpen_interior.measurableSet]
    exact tsum_congr fun v => (measure_interior_of_null_frontier ((T.cell v).convex.addHaar_frontier volume)).symm
  have htop : ∑' v, volume (T.cell v).carrier ≠ ⊤ := by
    rw [h1]
    exact ((measure_mono (iUnion_mono fun v => interior_subset)).trans_lt hb.measure_lt_top).ne
  exact ENNReal.summable_toReal htop

variable {hfin : GraphLocallyFinite T}

/-- **(3.A6) on the whole tiling graph**, in the form of the barrier hypothesis of `one_sub_div_le_barrier`: for `ψ ≥ 0` bounded,
vanishing off `A`, of finite energy, `∑_v Vol_d(P_v) ψ(v) ≤ ∑_{e ∈ Ē[A]} a(e) ∇Θ(e) ∇ψ(e)`, `Θ(v) = (R² - ‖v - x‖²)/d`. -/
theorem tsum_cellVolume_mul_le_dirichletForm (hd : 2 ≤ d) (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (hz : ZeroPerimeterAtInfinity T) {A : Set T.V} (hconn : (inducedGraph T A).Connected)
    (hA : ∀ v ∈ A, EssentiallyCovered T v) {x : Euc d} {R : ℝ} (hR : ∀ v ∈ T.closedVertexSet A, ‖T.pos v - x‖ ≤ R)
    {ψ : T.V → ℝ} (hψ : ∀ v, 0 ≤ ψ v) (hψb : ∃ C, ∀ v, ψ v ≤ C) (hψ0 : EqOn ψ 0 Aᶜ)
    (hψE : (toConductanceGraph T hfin).HasFiniteEnergy ψ) :
    ∑' v, (cellVolume T v : ℝ) * ψ v ≤
      (touchingGraph (toConductanceGraph T hfin) A).dirichletForm (quadraticBarrier T x R) ψ := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C, hC⟩ := hψb
  have hM : ∀ v ∈ A, |ψ v| ≤ C := fun v _ => by rw [abs_of_nonneg (hψ v)]; exact hC v
  have hE : edgeEnergy T A ψ ≠ ⊤ := by
    have h1 : edgeEnergy T A ψ ≤ dirichletEnergy (toConductanceGraph T hfin) ψ := by
      rw [← dirichletEnergy_touchingCellGraph (hfin := hfin)]
      refine ENNReal.div_le_div_right (ENNReal.tsum_le_tsum fun p => ENNReal.ofReal_le_ofReal ?_) _
      exact mul_le_mul_of_nonneg_right (touchingGraph_c_le A p.1 p.2) (sq_nonneg _)
    exact (h1.trans_lt (dirichletEnergy_lt_top_iff.2 hψE)).ne
  have hpair := tsum_pairing_normSq_eq hd hb hz hconn (fun v _ => hfin v) hA hR hM
    (fun u hu => hψ0 hu.1) hE
  have hform : (touchingGraph (toConductanceGraph T hfin) A).dirichletForm (quadraticBarrier T x R) ψ =
      ∑' v : A, (volume (starCell T v)).toReal * ψ v := by
    rw [ConductanceGraph.dirichletForm]
    simp_rw [show touchingGraph (toConductanceGraph T hfin) A = touchingCellGraph T hfin A from rfl,
      gradProd_touchingCellGraph]
    exact hpair
  rw [hform]
  have hVQ := summable_volume_starCell hfin hd1 hb hA
  have hle : ∀ v : A, (volume (T.cell v).carrier).toReal ≤ (volume (starCell T v)).toReal := fun v =>
    volume_cell_toReal_le_starCell hd1 hb (hA v v.2) (hfin v)
  have hVQψ : Summable fun v : A => (volume (starCell T v)).toReal * ψ v :=
    summable_mul_of_abs_le (by simpa using hVQ.congr fun v => (abs_of_nonneg ENNReal.toReal_nonneg).symm)
      fun v => hM v v.2
  have hVPψ : Summable fun v : A => (volume (T.cell v).carrier).toReal * ψ v :=
    hVQψ.of_nonneg_of_le (fun v => mul_nonneg ENNReal.toReal_nonneg (hψ v))
      fun v => mul_le_mul_of_nonneg_right (hle v) (hψ v)
  have hsub : ∑' v, (cellVolume T v : ℝ) * ψ v = ∑' v : A, (volume (T.cell v).carrier).toReal * ψ v := by
    rw [tsum_subtype A fun v => (volume (T.cell v).carrier).toReal * ψ v]
    refine tsum_congr fun v => ?_
    by_cases hv : v ∈ A
    · rw [indicator_of_mem hv, coe_cellVolume]
    · rw [indicator_of_notMem hv, hψ0 hv]
      simp
  rw [hsub]
  exact hVPψ.tsum_le_tsum (fun v => mul_le_mul_of_nonneg_right (hle v) (hψ v)) hVQψ

/-- **Blueprint W2 Lemma 3.H, (3.A4), on the whole tiling graph**: for `A` connected, of essentially covered cells, with
`‖v - x‖ ≤ R` on `B₁A`, and the minimizer `u` of the energy with killing `λ Vol_d(P_v)` and boundary value `1` on `V \ A`,
`(1 - u(v))/λ ≤ (R² - ‖v - x‖²)/d` on `B₁A`. -/
theorem IsKilledMinimizer.one_sub_div_le_quadraticBarrier (hd : 2 ≤ d)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hz : ZeroPerimeterAtInfinity T)
    (hG : (toConductanceGraph T hfin).toSimpleGraph.Connected) {A : Set T.V} (hconn : (inducedGraph T A).Connected)
    (hA : ∀ v ∈ A, EssentiallyCovered T v) (hAc : Aᶜ.Nonempty) {x : Euc d} {R : ℝ}
    (hR : ∀ v ∈ T.closedVertexSet A, ‖T.pos v - x‖ ≤ R) {lam : ℝ≥0} (hlam : 0 < lam) {u : T.V → ℝ}
    (hu : IsKilledMinimizer (toConductanceGraph T hfin) (fun v => lam * cellVolume T v) Aᶜ (fun _ => 1) u)
    {v : T.V} (hv : v ∈ T.closedVertexSet A) : (1 - u v) / lam ≤ quadraticBarrier T x R v := by
  have hd1 : 1 ≤ d := by omega
  have hclosed : ∀ a, (a ∈ A ∨ ∃ w ∈ A, (toConductanceGraph T hfin).Adj a w) → a ∈ T.closedVertexSet A := by
    rintro a (ha | ⟨w, hw, haw⟩)
    · exact Or.inl ha
    · by_cases ha : a ∈ A
      · exact Or.inl ha
      · exact Or.inr ⟨ha, w, hw, T.adj_symm (T.conductanceReal_pos_iff.1 haw)⟩
  have hκ : Summable (A.indicator fun v => (cellVolume T v : ℝ)) :=
    (summable_cellVolume hb).indicator A
  have hΘE : (touchingGraph (toConductanceGraph T hfin) A).HasFiniteEnergy (quadraticBarrier T x R) :=
    hasFiniteEnergy_of_killedEnergy_lt_top (cellEnergy_quadraticBarrier_lt_top (hfin := hfin)
      (b := fun _ => 0) hd1 hb hR (by simp))
  refine ParameterizedWalk.IsKilledMinimizer.one_sub_div_le_barrier hG hAc hκ hlam hu
    (fun a ha => quadraticBarrier_nonneg (hR a (hclosed a ha))) hΘE
    (fun ψ hψ hψb hψ0 hψE => tsum_cellVolume_mul_le_dirichletForm hd hb hz hconn hA hR hψ hψb hψ0 hψE) ?_
  rcases hv with hv | ⟨hv, w, hw, hwv⟩
  · exact Or.inl hv
  · exact Or.inr ⟨w, hw, T.conductanceReal_pos (T.adj_symm hwv)⟩

end Tiling

/-! ## Proposition 3.10 in the setup of §3 -/

section Setting

variable {d : ℕ} {T : OrthogonalTiling d} {U D : Set (Euc d)}

open Revised.S35

/-- The geometric data of Proposition 3.10 in the setup of §3, for `A ⊆ V[U]` with connected induced subgraph: the cells of
`A` are essentially covered (for the tiling with `domain = D \ X`), `∂A ≠ ∅` (Corollary 3.F), and the vertices of `B₁A` lie in
`Q_A`, so within `diam(Q_A)` of every vertex of `A`. -/
lemma exitData_of_setting3 (S : Setting3 T U D) {A : Set T.V} (hA : A ⊆ cellsMeeting T U)
    (hconn : (inducedGraph T A).Connected) :
    (∀ v ∈ A, EssentiallyCovered (withDomain T D S.covers.1) v) ∧ (T.vertexBoundary A).Nonempty ∧
      ∀ x ∈ A, ∀ v ∈ T.closedVertexSet A, ‖T.pos v - T.pos x‖ ≤ Metric.diam (starRegion T A) := by
  have hcov : ∀ v ∈ A, EssentiallyCovered (withDomain T D S.covers.1) v := fun v hv =>
    S.essentiallyCovered (subset_closedCellsMeeting T U (hA hv))
  obtain ⟨⟨a, ha⟩⟩ := hconn.nonempty
  refine ⟨hcov, CellGeometry.vertexBoundary_nonempty (T := withDomain T D S.covers.1) S.two_le S.isBounded_cells S.covers.2
    ⟨a, ha⟩ hcov, fun x hx v hv => ?_⟩
  have hQb := isBounded_starRegion S.isBounded_cells A
  have hpos : ∀ y ∈ A, T.pos y ∈ starRegion T A := fun y hy =>
    mem_iUnion₂.2 ⟨y, hy, Or.inl (interior_subset (T.pos_mem_interior y))⟩
  rw [← dist_eq_norm]
  refine Metric.dist_le_diam_of_mem hQb ?_ (hpos x hx)
  rcases hv with hv | ⟨-, y, hy, hyv⟩
  · exact hpos v hv
  · exact mem_iUnion₂.2 ⟨y, hy, Or.inr (mem_iUnion₂.2 ⟨v, hyv, Or.inr (T.toTilingData.pos_mem_cellPyramid v y)⟩)⟩

lemma quadraticBarrier_self (T : OrthogonalTiling d) (R : ℝ) (x : T.V) :
    quadraticBarrier T (T.pos x) R x = R ^ 2 / d := by
  simp [quadraticBarrier]

/-- **(3.44) for the walk on `G`**: in the setup of §3, if the tiling graph `G` is connected (so that the walk reflected off of
`∞` on `G` is defined, §2.4), then for every reflected walk on `G` with rate `π(v)/Vol_d(P_v)` and every non-empty `A ⊆ V[U]` with
connected induced subgraph, `sup_{v ∈ A} E_v[inf{t : X_t ∈ V \ A}] ≤ diam(Q_A)²/d`. -/
theorem lintegral_hitT_le_of_setting3 (S : Setting3 T U D)
    (hG : (toConductanceGraph T S.locallyFinite).toSimpleGraph.Connected) {A : Set T.V} (hA : A ⊆ cellsMeeting T U)
    (hconn : (inducedGraph T A).Connected) {hmin : (toConductanceGraph T S.locallyFinite).EnergyMinimizer}
    {𝓧 : ProcessFamily T.V}
    (h𝓧 : IsReflectedWalk (toConductanceGraph T S.locallyFinite)
      (fun v => (toConductanceGraph T S.locallyFinite).pi v / (volume (T.cell v).carrier).toReal) hmin 𝓧) :
    ⨆ v ∈ A, ∫⁻ ω, (hitT Aᶜ (𝓧.trajectory ω) : ℝ≥0∞) ∂𝓧.P v ≤
      ENNReal.ofReal (Metric.diam (starRegion T A) ^ 2 / d) := by
  obtain ⟨hcov, ⟨w, hw⟩, hR⟩ := exitData_of_setting3 S hA hconn
  obtain ⟨⟨a, ha⟩⟩ := hconn.nonempty
  have : Nontrivial T.V := ⟨⟨a, w, fun h => hw.1 (h ▸ ha)⟩⟩
  have hAc : Aᶜ.Nonempty := ⟨w, hw.1⟩
  refine iSup₂_le fun x hx => ?_
  refine lintegral_hitT_le (b := cellVolume T) hG cellVolume_pos (summable_cellVolume S.isBounded_cells) h𝓧 hAc x
    fun lam hlam u hu => ?_
  have h : (1 - u x) / lam ≤ quadraticBarrier T (T.pos x) (Metric.diam (starRegion T A)) x :=
    IsKilledMinimizer.one_sub_div_le_quadraticBarrier (T := withDomain T D S.covers.1)
      (hfin := S.locallyFinite) S.two_le S.isBounded_cells S.covers.2 hG hconn hcov hAc (hR x hx) hlam hu (Or.inl hx)
  rwa [quadraticBarrier_self T _ x] at h

/-- **(3.44) for the walk on the reference graph** `(V̄[U], Ē[U])` (ruling W15, the graph of the walks of §1.4): it contains every
edge of `G` with an endpoint in `A ⊆ V[U]` and is connected (Proposition 3.1), with no assumption on `G`. For every reflected walk
on it with rate `π'(v)/Vol_d(P_v)` (`π'` the conductance sum in the reference graph, `refRate`), and every non-empty `A ⊆ V[U]`
with connected induced subgraph, `sup_{v ∈ A} E_v[inf{t : X_t ∈ V̄[U] \ A}] ≤ diam(Q_A)²/d`. -/
theorem lintegral_hitT_le_refGraph_of_setting3 (S : Setting3 T U D) {A : Set T.V} (hA : A ⊆ cellsMeeting T U)
    (hconn : (inducedGraph T A).Connected) {hmin : (refGraph T S.locallyFinite U).EnergyMinimizer}
    {𝓧 : ProcessFamily (closedCellsMeeting T U)}
    (h𝓧 : IsReflectedWalk (refGraph T S.locallyFinite U) (refRate T S.locallyFinite U volume) hmin 𝓧) :
    ⨆ (v : closedCellsMeeting T U) (_ : (v : T.V) ∈ A),
        ∫⁻ ω, (hitT (Subtype.val ⁻¹' A)ᶜ (𝓧.trajectory ω) : ℝ≥0∞) ∂𝓧.P v ≤
      ENNReal.ofReal (Metric.diam (starRegion T A) ^ 2 / d) := by
  have hd1 : 1 ≤ d := by have := S.two_le; omega
  obtain ⟨hcov, ⟨w, hw⟩, hR⟩ := exitData_of_setting3 S hA hconn
  obtain ⟨⟨a, ha⟩⟩ := hconn.nonempty
  have hG : (refGraph T S.locallyFinite U).toSimpleGraph.Connected :=
    connected_refGraph T S.two_le S.locallyFinite (S.covers.mono S.U_subset_D) S.isOpen_U S.isConnected_U
  have hwc : w ∈ closedCellsMeeting T U := vertexBoundary_mem_closed hA hw
  have hac : a ∈ closedCellsMeeting T U := subset_closedCellsMeeting T U (hA ha)
  have : Nontrivial (closedCellsMeeting T U) :=
    ⟨⟨⟨a, hac⟩, ⟨w, hwc⟩, fun h => by
      have haw : a = w := congrArg Subtype.val h
      exact hw.1 (haw ▸ ha)⟩⟩
  have hAc : (Subtype.val ⁻¹' A : Set (closedCellsMeeting T U))ᶜ.Nonempty := ⟨⟨w, hwc⟩, hw.1⟩
  have hbsum : Summable fun v : closedCellsMeeting T U => (cellVolume T v : ℝ) :=
    (summable_cellVolume S.isBounded_cells).comp_injective Subtype.val_injective
  have hκ : ∀ v : closedCellsMeeting T U, (v : T.V) ∈ A →
      ((cellVolume T v : ℝ≥0) : ℝ) ≤ (volume (starCell T v)).toReal := fun v hv =>
    volume_cell_toReal_le_starCell (T := withDomain T D S.covers.1) hd1 S.isBounded_cells (hcov v hv)
      (S.locallyFinite v)
  refine iSup₂_le fun x hx => ?_
  refine lintegral_hitT_le (b := fun v => cellVolume T v) hG (fun v => cellVolume_pos (v : T.V)) hbsum h𝓧 hAc x
    fun lam hlam u hu => ?_
  have h : (1 - u x) / lam ≤ normSqBarrier T (Metric.diam (starRegion T A)) (T.pos x) x :=
    IsKilledMinimizer.one_sub_div_le_normSqBarrier (T := withDomain T D S.covers.1) S.locallyFinite S.two_le
      S.isBounded_cells S.covers.2 hG hA hconn hcov hAc (hR x hx) hκ hlam hu (v := x) (Or.inl hx)
  have hval : normSqBarrier T (Metric.diam (starRegion T A)) (T.pos x) x = Metric.diam (starRegion T A) ^ 2 / d := by
    simp [normSqBarrier]
  rwa [hval] at h

end Setting

end ParameterizedWalk.ExitBound
