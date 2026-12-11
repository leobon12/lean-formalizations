import GMCTilings.Environment.ClockLaw

/-!
# Mass transport and the stationarity of the jump environment (T5 Lemma 6.2, Corollary 6.J (6.8), Proposition 6.3)

The environment is the pair `p = (ν, N)` (`EnvPair`); the similarities act by `simPair` ((6.Q)). A function of a doubly rooted
environment is *covariant of degree `k`* (`IsCovariant`, T5 (6.B)) when `Φ(S_{z,r} p, r⁻¹(x-z), r⁻¹(y-z)) = r^k Φ(p, x, y)`, required between
good environments only (W5's `goodSet` is anchored at `0`, see `State.lean`).

* `VertexMassTransport`: (6.8), `E_{Q_cell}[m(o)⁻¹ ∑_v F(o, v)] = E_{Q_cell}[m(o)⁻¹ ∑_v F(v, o)]` for `F` covariant of degree `2 - d`.
* `jumpStationary_of_vertexMassTransport`: **Proposition 6.3**, `Q_jump` is `K`-invariant, by (6.8) with `F(u, v) = a(u, v) φ(v)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi BouRabeeGwynne HigherDimLQGMetric

variable {d : ℕ}

/-- The environment: speed measure and configuration (T5 Definition 6.B, with `ν` for the field). -/
abbrev EnvPair (d : ℕ) := Measure (Euc d) × Config (Euc d)

/-- `S_{z,r}` on environments. -/
noncomputable def simPair (z : Euc d) (r : ℝ) (p : EnvPair d) : EnvPair d :=
  (simMeasure z r p.1, p.2.map (simPt z r))

/-- Good environments: a configuration in W5's `goodSet` and a speed measure finite on balls. -/
def goodPair (d : ℕ) : Set (EnvPair d) :=
  {p | p.2 ∈ goodSet d ∧ ∀ R : ℕ, p.1 (Metric.closedBall 0 (R : ℝ)) ≠ ⊤}

/-- Covariance of degree `k` (T5 (6.B)), between good environments. -/
def IsCovariant (k : ℝ) (Φ : EnvPair d → Euc d → Euc d → ℝ≥0∞) : Prop :=
  ∀ p ∈ goodPair d, ∀ (z : Euc d) (r : ℝ), 0 < r → simPair z r p ∈ goodPair d → ∀ x y : Euc d,
    Φ (simPair z r p) (simPt z r x) (simPt z r y) = ENNReal.ofReal (r ^ k) * Φ p x y

/-- Covariance of degree `k` on pairs of nuclei, between good environments. -/
def IsCovariantOn (k : ℝ) (F : EnvPair d → Euc d → Euc d → ℝ≥0∞) : Prop :=
  ∀ p ∈ goodPair d, ∀ (z : Euc d) (r : ℝ), 0 < r → simPair z r p ∈ goodPair d → ∀ u ∈ nuclei p.2, ∀ v ∈ nuclei p.2,
    F (simPair z r p) (simPt z r u) (simPt z r v) = ENNReal.ofReal (r ^ k) * F p u v

section Cone

variable {Ω : Type} [MeasurableSpace Ω]

/-- **(6.8), vertex mass transport**, for the cone `h` and its process `N`, with the root `o = rootNucleus` and `m(o) = ν(P_o)`. -/
def VertexMassTransport (γ : ℝ) (P : Measure Ω) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) : Prop :=
  ∀ F : EnvPair d → Euc d → Euc d → ℝ≥0∞, Measurable (fun q : EnvPair d × Euc d × Euc d => F q.1 q.2.1 q.2.2) →
    IsCovariantOn (2 - (d : ℝ)) F →
    ∫⁻ ω, (gmc (alpha d γ) (h ω) (voronoiCell (nuclei (N ω)) (rootNucleus (nuclei (N ω)))))⁻¹ *
        ∑' v : nuclei (N ω), F (gmc (alpha d γ) (h ω), N ω) (rootNucleus (nuclei (N ω))) v ∂P =
      ∫⁻ ω, (gmc (alpha d γ) (h ω) (voronoiCell (nuclei (N ω)) (rootNucleus (nuclei (N ω)))))⁻¹ *
        ∑' v : nuclei (N ω), F (gmc (alpha d γ) (h ω), N ω) v (rootNucleus (nuclei (N ω))) ∂P

end Cone

/-! ### Proposition 6.3 from (6.8) -/

lemma voronoiCond_comm (S : Set (Euc d)) (u v : Euc d) : voronoiCond S u v = voronoiCond S v u := by
  simp only [voronoiCond, inter_comm, norm_sub_rev]

/-- `π(o) = ∑_{v ≠ o} a(o, v)`, with the diagonal removed. -/
lemma voronoiPi_eq_tsum (S : Set (Euc d)) (o : Euc d) :
    voronoiPi S o = ∑' v : S, if (v : Euc d) = o then 0 else voronoiCond S o v := by
  classical
  unfold voronoiPi
  rfl

/-- The test function of Proposition 6.3: `F(u, v) = a(u, v) 1_A(v)`, off the diagonal, in measurable form. -/
noncomputable def stationTest (A : Set (WClass d)) (p : EnvPair d) (u v : Euc d) : ℝ≥0∞ :=
  haveI := Classical.dec
  if p.2 ∈ goodSet d ∧ u ≠ v then condF p.2 u v * A.indicator 1 (toClass ((p.1, p.2, v) : WState d)) else 0

lemma measurable_stationTest {A : Set (WClass d)} (hA : MeasurableSet A) :
    Measurable (fun q : EnvPair d × Euc d × Euc d => stationTest A q.1 q.2.1 q.2.2) := by
  classical
  unfold stationTest
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurable_snd.comp measurable_fst measurableSet_goodSet).inter
      (measurableSet_eq_fun (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)).compl
  · refine (measurable_condF (measurable_snd.comp measurable_fst) (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd)).mul ?_
    exact (measurable_one.indicator hA).comp (measurable_toClass.comp
      ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))))

lemma stationTest_of_mem {A : Set (WClass d)} {p : EnvPair d} (hp : p.2 ∈ goodSet d) {u v : Euc d}
    (hu : u ∈ nuclei p.2) (hv : v ∈ nuclei p.2) :
    stationTest A p u v = (if u = v then 0 else voronoiCond (nuclei p.2) u v) *
      A.indicator 1 (toClass ((p.1, p.2, v) : WState d)) := by
  classical
  by_cases huv : u = v
  · simp [stationTest, huv]
  · have hc : p.2 ∈ goodSet d ∧ u ≠ v := ⟨hp, huv⟩
    unfold stationTest
    rw [if_pos hc, if_neg huv, voronoiCond_eq_condF hp hu hv huv]

lemma isCovariantOn_stationTest (hd : 1 ≤ d) {A : Set (WClass d)} (hA : MeasurableSet A) :
    IsCovariantOn (2 - (d : ℝ)) (stationTest A) := by
  classical
  intro p hp z r hr hp' u hu v hv
  have hN' : nuclei (simPair z r p).2 = simPt z r '' nuclei p.2 := nuclei_map_simPt hr.ne' p.2
  have hu' : simPt z r u ∈ nuclei (simPair z r p).2 := by rw [hN']; exact mem_image_of_mem _ hu
  have hv' : simPt z r v ∈ nuclei (simPair z r p).2 := by rw [hN']; exact mem_image_of_mem _ hv
  rw [stationTest_of_mem hp'.1 hu' hv', stationTest_of_mem hp.1 hu hv]
  have hind : A.indicator (1 : WClass d → ℝ≥0∞) (toClass (((simPair z r p).1, (simPair z r p).2, simPt z r v) : WState d)) =
      A.indicator 1 (toClass ((p.1, p.2, v) : WState d)) := by
    have hs : ((p.1, p.2, v) : WState d) ∈ goodState d := ⟨hp.1, hv, hp.2⟩
    have hs' : simState z r ((p.1, p.2, v) : WState d) ∈ goodState d := ⟨hp'.1, hv', hp'.2⟩
    have hiff := hA.2 _ hs z r hr hs'
    have e : toClass (((simPair z r p).1, (simPair z r p).2, simPt z r v) : WState d) =
        toClass (simState z r ((p.1, p.2, v) : WState d)) := rfl
    rw [e]
    by_cases h1 : toClass ((p.1, p.2, v) : WState d) ∈ A
    · have h2 : toClass (simState z r ((p.1, p.2, v) : WState d)) ∈ A := hiff.2 h1
      rw [indicator_of_mem h1, indicator_of_mem h2]
      rfl
    · have h2 : toClass (simState z r ((p.1, p.2, v) : WState d)) ∉ A := fun h => h1 (hiff.1 h)
      rw [indicator_of_notMem h1, indicator_of_notMem h2]
  rw [hind]
  by_cases huv : u = v
  · subst huv; simp
  · have huv' : simPt z r u ≠ simPt z r v := fun h => huv (simPt_injective hr.ne' h)
    simp only [huv, huv', ↓reduceIte]
    rw [hN', voronoiCond_image_simPt hd hr]
    simp only [simFactor]
    ring

/-- `jumpProb` at a nucleus, through the conductances off the diagonal. -/
lemma jumpProb_eq_div {S : Set (Euc d)} {o w : Euc d} (ho : o ∈ S) (hw : w ∈ S) :
    jumpProb S o w = (if o = w then 0 else voronoiCond S o w) / voronoiPi S o := by
  classical
  by_cases how : o = w
  · subst how; simp [jumpProb]
  · have hwo : w ≠ o := Ne.symm how
    simp [jumpProb, ho, hw, hwo, how]

/-- **T5 Proposition 6.3**: `Q_jump` is invariant for the jump kernel, by the vertex mass transport (6.8). -/
theorem invariant_jumpLaw_of_vertexMassTransport (hd : 1 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ} {h : Ω → DistRd d} {N : Ω → Config (Euc d)} (hh : Measurable h)
    (hgmc : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d))) (hN : Measurable N)
    (hgood : ∀ᵐ ω ∂P, N ω ∈ goodSet d) (hZ0 : normalizer d γ (P.map h) ≠ 0) (hVMT : VertexMassTransport γ P h N) :
    (walkKernel hd).Invariant (jumpLaw γ P h N) := by
  classical
  ext A hA
  rw [Measure.bind_apply hA (walkKernel hd).aemeasurable]
  set Z := normalizer d γ (P.map h) with hZdef
  have hdens : Measurable fun c : WClass d => jumpWeight (c : WState d) / Z := (measurable_jumpWeight_class hd).div_const _
  have hKA : Measurable fun c : WClass d => walkKernel hd c A := (walkKernel hd).measurable_coe hA
  have hrc : Measurable fun ω => toClass (rootState γ h N ω) := measurable_toClass.comp (measurable_rootState hh hgmc hN)
  rw [jumpLaw, lintegral_withDensity_eq_lintegral_mul _ hdens hKA, cellLaw, lintegral_map (hdens.mul hKA) hrc,
    withDensity_apply _ hA, ← lintegral_indicator hA, lintegral_map (hdens.indicator hA) hrc]
  have hV := hVMT (stationTest A) (measurable_stationTest hA) (isCovariantOn_stationTest hd hA)
  -- the two sides, pointwise at good environments
  have hL : ∀ᵐ ω ∂P, ((fun c : WClass d => jumpWeight (c : WState d) / Z) * fun c : WClass d => walkKernel hd c A)
      (toClass (rootState γ h N ω)) =
      Z⁻¹ * ((gmc (alpha d γ) (h ω) (voronoiCell (nuclei (N ω)) (rootNucleus (nuclei (N ω)))))⁻¹ *
        ∑' v : nuclei (N ω), stationTest A (gmc (alpha d γ) (h ω), N ω) (rootNucleus (nuclei (N ω))) v) := by
    filter_upwards [hgood] with ω hω
    have hro : rootNucleus (nuclei (N ω)) = enum d 0 (N ω) := rootNucleus_eq hd hω
    have ho : enum d 0 (N ω) ∈ nuclei (N ω) := (enum_spec hd hω 0).1
    have hπ := hpi_of_mem_goodSet hd hω _ ho
    have hgs : rootState γ h N ω ∈ goodState d := ⟨hω, ho, fun R => gmc_closedBall_ne_top _ (h ω) R⟩
    have hS : MeasurableSet {w : Euc d | toClass ((gmc (alpha d γ) (h ω), N ω, w) : WState d) ∈ A} :=
      measurable_mkState _ _ hA
    show jumpWeight (rootState γ h N ω) / Z * walkKernelFun (rootState γ h N ω) A = _
    rw [walkKernelFun_apply_of_good hgs hA, hro]
    change jumpWeight (rootState γ h N ω) / Z *
      stepLaw (nuclei (N ω)) (enum d 0 (N ω)) {w | toClass ((gmc (alpha d γ) (h ω), N ω, w) : WState d) ∈ A} = _
    rw [stepLaw_apply _ _ hS]
    have hjw : jumpWeight (rootState γ h N ω) =
        voronoiPi (nuclei (N ω)) (enum d 0 (N ω)) / gmc (alpha d γ) (h ω) (voronoiCell (nuclei (N ω)) (enum d 0 (N ω))) := by
      simp only [jumpWeight, hgs, ↓reduceIte]
      show (speedRatio (gmc (alpha d γ) (h ω)) (nuclei (N ω)) (enum d 0 (N ω)))⁻¹ = _
      rw [speedRatio, ENNReal.inv_div (Or.inl hπ.2) (Or.inl hπ.1)]
    have hterm : ∀ w : nuclei (N ω), jumpProb (nuclei (N ω)) (enum d 0 (N ω)) w *
        {w : Euc d | toClass ((gmc (alpha d γ) (h ω), N ω, w) : WState d) ∈ A}.indicator 1 (w : Euc d) =
        (voronoiPi (nuclei (N ω)) (enum d 0 (N ω)))⁻¹ *
          stationTest A (gmc (alpha d γ) (h ω), N ω) (enum d 0 (N ω)) w := by
      intro w
      rw [jumpProb_eq_div ho w.2, stationTest_of_mem hω ho w.2]
      have hind : {w : Euc d | toClass ((gmc (alpha d γ) (h ω), N ω, w) : WState d) ∈ A}.indicator (1 : Euc d → ℝ≥0∞) w =
          A.indicator 1 (toClass ((gmc (alpha d γ) (h ω), N ω, (w : Euc d)) : WState d)) := by
        by_cases hw : toClass ((gmc (alpha d γ) (h ω), N ω, (w : Euc d)) : WState d) ∈ A
        · rw [indicator_of_mem (show (w : Euc d) ∈ {w : Euc d | toClass ((gmc (alpha d γ) (h ω), N ω, w) : WState d) ∈ A} from hw),
            indicator_of_mem hw]; rfl
        · rw [indicator_of_notMem (show (w : Euc d) ∉ {w : Euc d | toClass ((gmc (alpha d γ) (h ω), N ω, w) : WState d) ∈ A} from hw),
            indicator_of_notMem hw]
      rw [hind, div_eq_mul_inv]
      ring
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, hjw]
    set π0 := voronoiPi (nuclei (N ω)) (enum d 0 (N ω))
    calc π0 / gmc (alpha d γ) (h ω) (voronoiCell (nuclei (N ω)) (enum d 0 (N ω))) / Z *
          (π0⁻¹ * ∑' v : nuclei (N ω), stationTest A (gmc (alpha d γ) (h ω), N ω) (enum d 0 (N ω)) v)
        = (π0 * π0⁻¹) * (Z⁻¹ * ((gmc (alpha d γ) (h ω) (voronoiCell (nuclei (N ω)) (enum d 0 (N ω))))⁻¹ *
          ∑' v : nuclei (N ω), stationTest A (gmc (alpha d γ) (h ω), N ω) (enum d 0 (N ω)) v)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hπ.1 hπ.2, one_mul]
  have hR : ∀ᵐ ω ∂P, A.indicator (fun c : WClass d => jumpWeight (c : WState d) / Z) (toClass (rootState γ h N ω)) =
      Z⁻¹ * ((gmc (alpha d γ) (h ω) (voronoiCell (nuclei (N ω)) (rootNucleus (nuclei (N ω)))))⁻¹ *
        ∑' v : nuclei (N ω), stationTest A (gmc (alpha d γ) (h ω), N ω) v (rootNucleus (nuclei (N ω)))) := by
    filter_upwards [hgood] with ω hω
    have hro : rootNucleus (nuclei (N ω)) = enum d 0 (N ω) := rootNucleus_eq hd hω
    have ho : enum d 0 (N ω) ∈ nuclei (N ω) := (enum_spec hd hω 0).1
    have hπ := hpi_of_mem_goodSet hd hω _ ho
    have hgs : rootState γ h N ω ∈ goodState d := ⟨hω, ho, fun R => gmc_closedBall_ne_top _ (h ω) R⟩
    rw [hro]
    have hjw : jumpWeight (rootState γ h N ω) =
        voronoiPi (nuclei (N ω)) (enum d 0 (N ω)) / gmc (alpha d γ) (h ω) (voronoiCell (nuclei (N ω)) (enum d 0 (N ω))) := by
      simp only [jumpWeight, hgs, ↓reduceIte]
      show (speedRatio (gmc (alpha d γ) (h ω)) (nuclei (N ω)) (enum d 0 (N ω)))⁻¹ = _
      rw [speedRatio, ENNReal.inv_div (Or.inl hπ.2) (Or.inl hπ.1)]
    have hterm : ∀ w : nuclei (N ω), stationTest A (gmc (alpha d γ) (h ω), N ω) w (enum d 0 (N ω)) =
        (if (w : Euc d) = enum d 0 (N ω) then 0 else voronoiCond (nuclei (N ω)) (enum d 0 (N ω)) w) *
          A.indicator 1 (toClass (rootState γ h N ω)) := by
      intro w
      rw [stationTest_of_mem hω w.2 ho, voronoiCond_comm]
      rfl
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right, ← voronoiPi_eq_tsum]
    have hind : A.indicator (fun c : WClass d => jumpWeight (c : WState d) / Z) (toClass (rootState γ h N ω)) =
        jumpWeight (rootState γ h N ω) / Z * A.indicator 1 (toClass (rootState γ h N ω)) := by
      by_cases hc : toClass (rootState γ h N ω) ∈ A
      · rw [indicator_of_mem hc, indicator_of_mem hc]; simp; rfl
      · rw [indicator_of_notMem hc, indicator_of_notMem hc, mul_zero]
    rw [hind, hjw, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [lintegral_congr_ae hL, lintegral_congr_ae hR, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hZ0),
    lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hZ0), hV]

/-! ### (6.8) from Lemma 6.2 -/

section Homogeneous

variable {Ω : Type} [MeasurableSpace Ω]

/-- **T5 Lemma 6.2 (6.7), homogeneous mass transport**, for the cone `h` and its process `N`: for `Φ` covariant of degree `d - 2`,
`E ∫ Φ(ω, 0, y) ν(dy) = E ∫ Φ(ω, y, 0) ν(dy)`. -/
def HomogeneousMassTransport (γ : ℝ) (P : Measure Ω) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) : Prop :=
  ∀ Φ : EnvPair d → Euc d → Euc d → ℝ≥0∞, Measurable (fun q : EnvPair d × Euc d × Euc d => Φ q.1 q.2.1 q.2.2) →
    IsCovariant ((d : ℝ) - 2) Φ →
    ∫⁻ ω, ∫⁻ y, Φ (gmc (alpha d γ) (h ω), N ω) 0 y ∂(gmc (alpha d γ) (h ω)) ∂P =
      ∫⁻ ω, ∫⁻ y, Φ (gmc (alpha d γ) (h ω), N ω) y 0 ∂(gmc (alpha d γ) (h ω)) ∂P

end Homogeneous

open Classical in
/-- `1_{P̄_u}(x)` through the mass of the ball around `x` through `u` (W5's criterion). -/
noncomputable def cellInd (N : Config (Euc d)) (u x : Euc d) : ℝ≥0∞ :=
  if locPart N (Metric.ball x ‖x - u‖) = 0 then 1 else 0

/-- `m(u) = ν(P̄_u)`, in jointly measurable form. -/
noncomputable def cellMassF (p : EnvPair d) (u : Euc d) : ℝ≥0∞ :=
  locPart p.1 {x | locPart p.2 (Metric.ball x ‖x - u‖) = 0}

lemma measurable_cellInd {Y : Type*} [MeasurableSpace Y] {M : Y → Config (Euc d)} (hM : Measurable M) {U X : Y → Euc d}
    (hU : Measurable U) (hX : Measurable X) : Measurable fun y => cellInd (M y) (U y) (X y) := by
  classical
  exact Measurable.ite (measurableSet_cellRel hM hU hX) measurable_const measurable_const

lemma measurable_cellMassF {Y : Type*} [MeasurableSpace Y] {p : Y → EnvPair d} (hp : Measurable p) {U : Y → Euc d}
    (hU : Measurable U) : Measurable fun y => cellMassF (p y) (U y) := by
  have hM2 : Measurable fun q : Y × Euc d => (p q.1).2 := (measurable_snd.comp hp).comp measurable_fst
  have hU2 : Measurable fun q : Y × Euc d => U q.1 := hU.comp measurable_fst
  have hA : MeasurableSet {q : Y × Euc d | locPart (p q.1).2 (Metric.ball q.2 ‖q.2 - U q.1‖) = 0} :=
    measurableSet_cellRel hM2 hU2 measurable_snd
  have hM1 : Measurable fun y => (p y).1 := measurable_fst.comp hp
  have := measurable_locPart_section hM1 hA
  have e : (fun y => locPart (p y).1 (Prod.mk y ⁻¹' {q : Y × Euc d | locPart (p q.1).2 (Metric.ball q.2 ‖q.2 - U q.1‖) = 0})) =
      fun y => cellMassF (p y) (U y) := by
    funext y; rfl
  rw [← e]; exact this

lemma cellInd_eq {N₀ : Config (Euc d)} (hN₀ : N₀ ∈ goodSet d) (u x : Euc d) :
    cellInd N₀ u x = (voronoiCell (nuclei N₀) u).indicator 1 x := by
  classical
  by_cases hx : x ∈ voronoiCell (nuclei N₀) u
  · rw [indicator_of_mem hx, cellInd, if_pos ((mem_voronoiCell_iff_locPart hN₀ u x).1 hx)]; rfl
  · rw [indicator_of_notMem hx, cellInd, if_neg (fun h => hx ((mem_voronoiCell_iff_locPart hN₀ u x).2 h))]

lemma cellMassF_eq {p : EnvPair d} (hp : p ∈ goodPair d) (u : Euc d) :
    cellMassF p u = p.1 (voronoiCell (nuclei p.2) u) := by
  rw [cellMassF, locPart_eq hp.2]
  congr 1
  ext x
  exact (mem_voronoiCell_iff_locPart hp.1 u x).symm

lemma measurableSet_goodPair : MeasurableSet (goodPair d) := by
  have h2 : MeasurableSet {p : EnvPair d | ∀ R : ℕ, p.1 (Metric.closedBall 0 (R : ℝ)) ≠ ⊤} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun R =>
      (Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp measurable_fst
        (measurableSet_singleton ⊤).compl
  exact (measurable_snd measurableSet_goodSet).inter h2

open Classical in
/-- The transport function of the proof of (6.8): `Φ(p, x, y) = F(p, c(x), c(y)) / (m(c(x)) m(c(y)))`, written with the cells. -/
noncomputable def transportPhi (F : EnvPair d → Euc d → Euc d → ℝ≥0∞) (p : EnvPair d) (x y : Euc d) : ℝ≥0∞ :=
  if p ∈ goodPair d then
    ∑' k, ∑' l, cellInd p.2 (enum d k p.2) x * cellInd p.2 (enum d l p.2) y * F p (enum d k p.2) (enum d l p.2) *
      (cellMassF p (enum d k p.2))⁻¹ * (cellMassF p (enum d l p.2))⁻¹
  else 0

lemma measurable_transportPhi {F : EnvPair d → Euc d → Euc d → ℝ≥0∞}
    (hF : Measurable (fun q : EnvPair d × Euc d × Euc d => F q.1 q.2.1 q.2.2)) :
    Measurable (fun q : EnvPair d × Euc d × Euc d => transportPhi F q.1 q.2.1 q.2.2) := by
  classical
  unfold transportPhi
  refine Measurable.ite (measurable_fst measurableSet_goodPair) ?_ measurable_const
  refine Measurable.ennreal_tsum fun k => Measurable.ennreal_tsum fun l => ?_
  have hN : Measurable fun q : EnvPair d × Euc d × Euc d => q.1.2 := measurable_snd.comp measurable_fst
  have hk : Measurable fun q : EnvPair d × Euc d × Euc d => enum d k q.1.2 := (measurable_enum k).comp hN
  have hl : Measurable fun q : EnvPair d × Euc d × Euc d => enum d l q.1.2 := (measurable_enum l).comp hN
  refine ((((measurable_cellInd hN hk (measurable_fst.comp measurable_snd)).mul
    (measurable_cellInd hN hl (measurable_snd.comp measurable_snd))).mul ?_).mul ?_).mul ?_
  · exact hF.comp (measurable_fst.prodMk (hk.prodMk hl))
  · exact (measurable_cellMassF measurable_fst hk).inv
  · exact (measurable_cellMassF measurable_fst hl).inv

/-- The transport function through the nuclei, on good environments. -/
lemma transportPhi_eq (hd : 1 ≤ d) (F : EnvPair d → Euc d → Euc d → ℝ≥0∞) {p : EnvPair d} (hp : p ∈ goodPair d) (x y : Euc d) :
    transportPhi F p x y = ∑' u : nuclei p.2, ∑' v : nuclei p.2,
      (voronoiCell (nuclei p.2) u).indicator 1 x * (voronoiCell (nuclei p.2) v).indicator 1 y * F p u v *
        (p.1 (voronoiCell (nuclei p.2) u))⁻¹ * (p.1 (voronoiCell (nuclei p.2) v))⁻¹ := by
  classical
  simp only [transportPhi, hp, ↓reduceIte]
  rw [← (enumEquiv hd hp.1).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [← (enumEquiv hd hp.1).tsum_eq]
  refine tsum_congr fun l => ?_
  simp only [coe_enumEquiv, cellInd_eq hp.1, cellMassF_eq hp]

lemma ofReal_rpow_inv_simFactor {r : ℝ} (hr : 0 < r) : (simFactor d r)⁻¹ = ENNReal.ofReal (r ^ ((d : ℝ) - 2)) := by
  rw [simFactor, ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr _), ← Real.rpow_neg hr.le]
  congr 2
  ring

/-- The transport function is covariant of degree `d - 2` when `F` is covariant of degree `2 - d` (degrees `(2-d) - 2(2-d)`). -/
lemma isCovariant_transportPhi (hd : 1 ≤ d) {F : EnvPair d → Euc d → Euc d → ℝ≥0∞} (hF : IsCovariantOn (2 - (d : ℝ)) F) :
    IsCovariant ((d : ℝ) - 2) (transportPhi F) := by
  intro p hp z r hr hp' x y
  rw [transportPhi_eq hd F hp', transportPhi_eq hd F hp]
  have hN' : nuclei (simPair z r p).2 = simPt z r '' nuclei p.2 := nuclei_map_simPt hr.ne' p.2
  have hinj := (simPt_injective (d := d) (z := z) hr.ne')
  have hc0 : simFactor d r ≠ 0 := simFactor_ne_zero hr
  have hct : simFactor d r ≠ ⊤ := simFactor_ne_top r
  have hcell : ∀ u : Euc d, (simPair z r p).1 (voronoiCell (nuclei (simPair z r p).2) (simPt z r u)) =
      simFactor d r * p.1 (voronoiCell (nuclei p.2) u) := by
    intro u
    rw [hN', voronoiCell_image_simPt hr]
    exact simMeasure_image hr p.1 (isClosed_voronoiCell _ u).measurableSet
  have hind : ∀ (u w : Euc d), (voronoiCell (nuclei (simPair z r p).2) (simPt z r u)).indicator (1 : Euc d → ℝ≥0∞)
      (simPt z r w) = (voronoiCell (nuclei p.2) u).indicator 1 w := by
    intro u w
    rw [hN', voronoiCell_image_simPt hr, Set.indicator_image hinj]
    rfl
  -- reindex the two sums along the similarity
  have hre : ∀ G : Euc d → Euc d → ℝ≥0∞,
      ∑' u : nuclei (simPair z r p).2, ∑' v : nuclei (simPair z r p).2, G u v =
        ∑' u : nuclei p.2, ∑' v : nuclei p.2, G (simPt z r u) (simPt z r v) := by
    intro G
    rw [show (∑' u : nuclei (simPair z r p).2, ∑' v : nuclei (simPair z r p).2, G u v) =
        ∑' u : simPt z r '' nuclei p.2, ∑' v : simPt z r '' nuclei p.2, G u v by rw [hN']]
    rw [tsum_image (fun u => ∑' v : simPt z r '' nuclei p.2, G u v) hinj.injOn]
    refine tsum_congr fun u => ?_
    exact tsum_image (fun v => G (simPt z r u) v) hinj.injOn
  rw [hre (fun u v => (voronoiCell (nuclei (simPair z r p).2) u).indicator 1 (simPt z r x) *
      (voronoiCell (nuclei (simPair z r p).2) v).indicator 1 (simPt z r y) * F (simPair z r p) u v *
      ((simPair z r p).1 (voronoiCell (nuclei (simPair z r p).2) u))⁻¹ *
      ((simPair z r p).1 (voronoiCell (nuclei (simPair z r p).2) v))⁻¹)]
  rw [← ofReal_rpow_inv_simFactor hr, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [hind, hind, hF p hp z r hr hp' u u.2 v v.2, hcell, hcell, ENNReal.mul_inv (Or.inl hc0) (Or.inl hct),
    ENNReal.mul_inv (Or.inl hc0) (Or.inl hct), simFactor]
  set c := ENNReal.ofReal (r ^ (2 - (d : ℝ)))
  have hcc : c * c⁻¹ = 1 := ENNReal.mul_inv_cancel hc0 hct
  calc (voronoiCell (nuclei p.2) u).indicator 1 x * (voronoiCell (nuclei p.2) v).indicator 1 y * (c * F p u v) *
        (c⁻¹ * (p.1 (voronoiCell (nuclei p.2) u))⁻¹) * (c⁻¹ * (p.1 (voronoiCell (nuclei p.2) v))⁻¹)
      = (c * c⁻¹) * (c⁻¹ * ((voronoiCell (nuclei p.2) u).indicator 1 x * (voronoiCell (nuclei p.2) v).indicator 1 y *
          F p u v * (p.1 (voronoiCell (nuclei p.2) u))⁻¹ * (p.1 (voronoiCell (nuclei p.2) v))⁻¹)) := by ring
    _ = _ := by rw [hcc, one_mul]

lemma cellMass_ne_top (hd : 1 ≤ d) {N₀ : Config (Euc d)} (hN₀ : N₀ ∈ goodSet d) {v : Euc d} (hv : v ∈ nuclei N₀)
    {ν : Measure (Euc d)} (hν : ∀ R : ℕ, ν (Metric.closedBall 0 (R : ℝ)) ≠ ⊤) : ν (voronoiCell (nuclei N₀) v) ≠ ⊤ := by
  have hgood := isGoodNuclei_of_mem_goodSet hd hN₀
  obtain ⟨R, hR⟩ := (hgood.bounded_cell v hv).subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_ge R
  exact ne_top_of_le_ne_top (hν n) (measure_mono (hR.trans (Metric.closedBall_subset_closedBall hn)))

lemma zero_mem_cell_iff (hd : 1 ≤ d) {N₀ : Config (Euc d)} (hN₀ : N₀ ∈ goodSet d) {u : Euc d} (hu : u ∈ nuclei N₀) :
    (0 : Euc d) ∈ voronoiCell (nuclei N₀) u ↔ u = rootNucleus (nuclei N₀) := by
  have hgood := isGoodNuclei_of_mem_goodSet hd hN₀
  obtain ⟨o, ho, huniq⟩ := hgood.existsUnique_root
  have hr := hgood.root_mem
  constructor
  · intro h0
    rw [huniq u ⟨hu, h0⟩, huniq _ hr]
  · rintro rfl
    exact hr.2

/-- `∑_u 1_{P̄_u}(0) G(u) = G(o)` on a good configuration. -/
lemma tsum_indicator_zero (hd : 1 ≤ d) {N₀ : Config (Euc d)} (hN₀ : N₀ ∈ goodSet d) (G : Euc d → ℝ≥0∞) :
    ∑' u : nuclei N₀, (voronoiCell (nuclei N₀) u).indicator 1 (0 : Euc d) * G u = G (rootNucleus (nuclei N₀)) := by
  classical
  have hr := (isGoodNuclei_of_mem_goodSet hd hN₀).root_mem
  rw [tsum_eq_single ⟨rootNucleus (nuclei N₀), hr.1⟩]
  · simp [indicator_of_mem hr.2]
  · intro u hu
    have h0 : (0 : Euc d) ∉ voronoiCell (nuclei N₀) u := fun h =>
      hu (Subtype.ext ((zero_mem_cell_iff hd hN₀ u.2).1 h))
    simp [indicator_of_notMem h0]

/-- Evaluation of the transport function at a good environment with cells of positive mass. -/
lemma lintegral_transportPhi (hd : 1 ≤ d) (F : EnvPair d → Euc d → Euc d → ℝ≥0∞) {ν : Measure (Euc d)} {N₀ : Config (Euc d)}
    (hN₀ : N₀ ∈ goodSet d) (hν : ∀ R : ℕ, ν (Metric.closedBall 0 (R : ℝ)) ≠ ⊤)
    (hpos : ∀ v ∈ nuclei N₀, ν (voronoiCell (nuclei N₀) v) ≠ 0) :
    (∫⁻ y, transportPhi F (ν, N₀) 0 y ∂ν = (ν (voronoiCell (nuclei N₀) (rootNucleus (nuclei N₀))))⁻¹ *
        ∑' v : nuclei N₀, F (ν, N₀) (rootNucleus (nuclei N₀)) v) ∧
      (∫⁻ y, transportPhi F (ν, N₀) y 0 ∂ν = (ν (voronoiCell (nuclei N₀) (rootNucleus (nuclei N₀))))⁻¹ *
        ∑' v : nuclei N₀, F (ν, N₀) v (rootNucleus (nuclei N₀))) := by
  haveI : Countable (nuclei N₀) := (LocFin.countable (locFin_of_mem_goodSet hN₀)).to_subtype
  have hp : ((ν, N₀) : EnvPair d) ∈ goodPair d := ⟨hN₀, hν⟩
  set S := nuclei N₀ with hSdef
  set m : Euc d → ℝ≥0∞ := fun u => ν (voronoiCell S u) with hmdef
  have hcellm : ∀ v : Euc d, Measurable ((voronoiCell S v).indicator (1 : Euc d → ℝ≥0∞)) :=
    fun v => measurable_one.indicator (isClosed_voronoiCell S v).measurableSet
  have hinvm : ∀ v : S, (m v)⁻¹ * ν (voronoiCell S v) = 1 := fun v =>
    ENNReal.inv_mul_cancel (hpos v v.2) (cellMass_ne_top hd hN₀ v.2 hν)
  -- the sums of integrals
  have hsum : ∀ (T : S → S → Euc d → ℝ≥0∞), (∀ u v, Measurable (T u v)) →
      ∫⁻ y, ∑' u, ∑' v, T u v y ∂ν = ∑' u, ∑' v, ∫⁻ y, T u v y ∂ν := by
    intro T hT
    rw [lintegral_tsum fun u => (Measurable.ennreal_tsum fun v => hT u v).aemeasurable]
    exact tsum_congr fun u => lintegral_tsum fun v => (hT u v).aemeasurable
  constructor
  · have e0 : (fun y => transportPhi F (ν, N₀) 0 y) = fun y => ∑' u : S, ∑' v : S,
        ((voronoiCell S u).indicator 1 (0 : Euc d) * F (ν, N₀) u v * (m u)⁻¹ * (m v)⁻¹) *
          (voronoiCell S v).indicator 1 y := by
      funext y
      rw [transportPhi_eq hd F hp 0 y]
      refine tsum_congr fun u => tsum_congr fun v => ?_
      ring
    rw [e0, hsum (fun u v y => ((voronoiCell S u).indicator 1 (0 : Euc d) * F (ν, N₀) u v * (m u)⁻¹ * (m v)⁻¹) *
        (voronoiCell S v).indicator 1 y) fun u v => measurable_const.mul (hcellm v)]
    have e1 : ∀ u v : S, ∫⁻ y, ((voronoiCell S u).indicator 1 (0 : Euc d) * F (ν, N₀) u v * (m u)⁻¹ * (m v)⁻¹) *
        (voronoiCell S v).indicator 1 y ∂ν = (voronoiCell S u).indicator 1 (0 : Euc d) * (F (ν, N₀) u v * (m u)⁻¹) := by
      intro u v
      rw [lintegral_const_mul _ (hcellm v), lintegral_indicator_one (isClosed_voronoiCell S v).measurableSet]
      calc (voronoiCell S u).indicator 1 (0 : Euc d) * F (ν, N₀) u v * (m u)⁻¹ * (m v)⁻¹ * ν (voronoiCell S v)
          = (voronoiCell S u).indicator 1 (0 : Euc d) * (F (ν, N₀) u v * (m u)⁻¹) * ((m v)⁻¹ * ν (voronoiCell S v)) := by
            ring
        _ = _ := by rw [hinvm v, mul_one]
    simp_rw [e1, ENNReal.tsum_mul_left]
    rw [tsum_indicator_zero hd hN₀ (fun u => ∑' v : S, F (ν, N₀) u v * (m u)⁻¹), ENNReal.tsum_mul_right, mul_comm]
  · have e0 : (fun y => transportPhi F (ν, N₀) y 0) = fun y => ∑' u : S, ∑' v : S,
        ((voronoiCell S v).indicator 1 (0 : Euc d) * F (ν, N₀) u v * (m u)⁻¹ * (m v)⁻¹) *
          (voronoiCell S u).indicator 1 y := by
      funext y
      rw [transportPhi_eq hd F hp y 0]
      refine tsum_congr fun u => tsum_congr fun v => ?_
      ring
    rw [e0, hsum (fun u v y => ((voronoiCell S v).indicator 1 (0 : Euc d) * F (ν, N₀) u v * (m u)⁻¹ * (m v)⁻¹) *
        (voronoiCell S u).indicator 1 y) fun u v => measurable_const.mul (hcellm u)]
    have e1 : ∀ u v : S, ∫⁻ y, ((voronoiCell S v).indicator 1 (0 : Euc d) * F (ν, N₀) u v * (m u)⁻¹ * (m v)⁻¹) *
        (voronoiCell S u).indicator 1 y ∂ν = (voronoiCell S v).indicator 1 (0 : Euc d) * (F (ν, N₀) u v * (m v)⁻¹) := by
      intro u v
      rw [lintegral_const_mul _ (hcellm u), lintegral_indicator_one (isClosed_voronoiCell S u).measurableSet]
      calc (voronoiCell S v).indicator 1 (0 : Euc d) * F (ν, N₀) u v * (m u)⁻¹ * (m v)⁻¹ * ν (voronoiCell S u)
          = (voronoiCell S v).indicator 1 (0 : Euc d) * (F (ν, N₀) u v * (m v)⁻¹) * ((m u)⁻¹ * ν (voronoiCell S u)) := by
            ring
        _ = _ := by rw [hinvm u, mul_one]
    simp_rw [e1]
    have e2 : ∀ u : S, ∑' v : S, (voronoiCell S v).indicator 1 (0 : Euc d) * (F (ν, N₀) u v * (m v)⁻¹) =
        F (ν, N₀) u (rootNucleus S) * (m (rootNucleus S))⁻¹ :=
      fun u => tsum_indicator_zero hd hN₀ (fun v => F (ν, N₀) u v * (m v)⁻¹)
    simp_rw [e2]
    rw [ENNReal.tsum_mul_right, mul_comm]

/-- **Corollary 6.J, (6.8), from Lemma 6.2.** -/
theorem vertexMassTransport_of_homogeneous (hd : 1 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ}
    {h : Ω → DistRd d} {N : Ω → Config (Euc d)} (hgood : ∀ᵐ ω ∂P, N ω ∈ goodSet d)
    (hpos : ∀ᵐ ω ∂P, ∀ v ∈ nuclei (N ω), gmc (alpha d γ) (h ω) (voronoiCell (nuclei (N ω)) v) ≠ 0)
    (hHMT : HomogeneousMassTransport γ P h N) : VertexMassTransport γ P h N := by
  intro F hFm hFc
  have h1 := hHMT (transportPhi F) (measurable_transportPhi hFm) (isCovariant_transportPhi hd hFc)
  have hL : ∀ᵐ ω ∂P, ∫⁻ y, transportPhi F (gmc (alpha d γ) (h ω), N ω) 0 y ∂(gmc (alpha d γ) (h ω)) =
      (gmc (alpha d γ) (h ω) (voronoiCell (nuclei (N ω)) (rootNucleus (nuclei (N ω)))))⁻¹ *
        ∑' v : nuclei (N ω), F (gmc (alpha d γ) (h ω), N ω) (rootNucleus (nuclei (N ω))) v := by
    filter_upwards [hgood, hpos] with ω hω hp0
    exact (lintegral_transportPhi hd F hω (fun R => gmc_closedBall_ne_top _ (h ω) R) hp0).1
  have hR : ∀ᵐ ω ∂P, ∫⁻ y, transportPhi F (gmc (alpha d γ) (h ω), N ω) y 0 ∂(gmc (alpha d γ) (h ω)) =
      (gmc (alpha d γ) (h ω) (voronoiCell (nuclei (N ω)) (rootNucleus (nuclei (N ω)))))⁻¹ *
        ∑' v : nuclei (N ω), F (gmc (alpha d γ) (h ω), N ω) v (rootNucleus (nuclei (N ω))) := by
    filter_upwards [hgood, hpos] with ω hω hp0
    exact (lintegral_transportPhi hd F hω (fun R => gmc_closedBall_ne_top _ (h ω) R) hp0).2
  rw [← lintegral_congr_ae hL, ← lintegral_congr_ae hR]
  exact h1

end GMCTilings.Environment
