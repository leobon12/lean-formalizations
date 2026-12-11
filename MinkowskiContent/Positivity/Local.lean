import MinkowskiContent.Positivity.FreeCore
import MinkowskiContent.Cube.Local

/-!
# Strict positivity (packet MA-7): free-core counts as countable functions of the internal metric

For `C = cube a s` (`s > 0`), `U = 3C` and a length metric `D`, the free-core count `F_ε(C; D)` is determined by
countably many values of `D^U` (`fcount_le_iff_cond`): the core is `{x ∈ C : ε < inf_{y ∈ S∂} D^U(x, y)}` with `S∂` a
fixed countable dense subset of `∂C` (`infEDist_frontier_eq_iInf_cdense`), the candidate points are a fixed countable
dense subset of `int C` (the core is open), and the centres are handled by MA-2's countable characterization.

Consequence (the locality (Z2) of the free-core marks, `exists_local_fcount`): for an LGF-plus-continuous field `h`, a
continuous `f`, an open `V ⊇ 3C`, almost surely and simultaneously in `ε`, `F_ε(C; D_{h+f})` is a fixed Borel function
of `(h|_V, ε)` (locality axiom (II) applied on `3C`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Positivity

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open MinkowskiContent.Endgame (cube openCube tripleCube internalCoverNum)
open MinkowskiContent.Coarse (freeCore freeCoreNum coverCount coverCond exhaust cdense borelCount)

variable {d : ℕ}

/-- If `g` is continuous within `U` at `y ∈ closure S`, `S ⊆ U`, then `inf_S g ≤ g y`. -/
theorem biInf_le_of_continuousWithinAt {g : Rd d → ℝ≥0∞} {S U : Set (Rd d)} (hSU : S ⊆ U) {y : Rd d}
    (hy : y ∈ closure S) (hg : ContinuousWithinAt g U y) : ⨅ z ∈ S, g z ≤ g y := by
  have hne : (𝓝[S] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
  have ht : Tendsto g (𝓝[S] y) (𝓝 (g y)) := hg.tendsto.mono_left (nhdsWithin_mono y hSU)
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun z hz => biInf_le g hz)

/-- `inf_{y ∈ ∂C} D^{3C}(x, y)` is attained along the countable dense subset `cdense ∂C`. -/
theorem iInf_frontier_eq_iInf_cdense {D : ContMetric d} (hD : D.IsLength) {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s)
    {x : Rd d} (hx : x ∈ cube a s) :
    ⨅ y ∈ frontier (cube a s), D.internal (tripleCube a s) x y =
      ⨅ y ∈ cdense (frontier (cube a s)), D.internal (tripleCube a s) x y := by
  apply le_antisymm
  · exact biInf_mono fun y hy => Coarse.cdense_subset _ hy
  · refine le_iInf₂ fun y hy => ?_
    have hc := D.continuousOn_internal hD (Scale.isOpen_tripleCube a s)
    have hxU := Scale.cube_subset_tripleCube hs hx
    have hyU := frontier_cube_subset_tripleCube hs hy
    have hg : ContinuousOn (fun z => D.internal (tripleCube a s) x z) (tripleCube a s) :=
      hc.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨hxU, hz⟩
    exact biInf_le_of_continuousWithinAt ((Coarse.cdense_subset _).trans (frontier_cube_subset_tripleCube hs))
      (Coarse.subset_closure_cdense _ hy) (hg y hyU)

/-- The core predicate in terms of an abstract internal metric `ρ` (evaluated at countably many points). -/
def coreP (a : Fin d → ℝ) (s : ℝ) (ρ : Rd d → Rd d → ℝ≥0∞) (ε : ℝ) (x : Rd d) : Prop :=
  x ∈ cube a s ∧ ENNReal.ofReal ε < ⨅ y ∈ cdense (frontier (cube a s)), ρ x y

/-- The countable condition `F_ε(C) ≤ k` in terms of an abstract internal metric `ρ` of `3C`. -/
def fcCond (a : Fin d → ℝ) (s : ℝ) (ρ : Rd d → Rd d → ℝ≥0∞) (ε : ℝ) (k : ℕ) : Prop :=
  coverCond (exhaust (tripleCube a s)) (cdense (openCube a s))
    (∀ x ∈ cdense (openCube a s), ¬ coreP a s ρ ε x) (coreP a s ρ ε) ρ (ENNReal.ofReal ε) k

theorem mem_freeCore_iff_coreP {D : ContMetric d} (hD : D.IsLength) {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s)
    (ε : ℝ) (x : Rd d) : x ∈ freeCore D ε (cube a s) ↔ coreP a s (D.internal (tripleCube a s)) ε x := by
  rw [mem_freeCore_iff_internal hD hs]
  unfold coreP
  refine and_congr_right fun hx => ?_
  rw [iInf_frontier_eq_iInf_cdense hD hs hx]

/-- **The countable characterization of `F_ε(C; D) ≤ k`** (length metrics). -/
theorem fcount_le_iff_cond {D : ContMetric d} (hD : D.IsLength) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (ε : ℝ)
    (k : ℕ) : fcount D a s ε ≤ k ↔ fcCond a s (D.internal (tripleCube a s)) ε k := by
  have hU := Scale.isOpen_tripleCube a s
  have hc := D.continuousOn_internal hD hU
  have hTU : freeCore D ε (cube a s) ⊆ tripleCube a s :=
    (freeCore_subset_openCube D ε a s).trans (openCube_subset_tripleCube hs)
  have hopen := Coarse.isOpen_freeCore D ε (cube a s)
  have hT₀ : freeCore D ε (cube a s) ⊆ closure (cdense (openCube a s) ∩ freeCore D ε (cube a s)) := by
    intro x hx
    have h1 : x ∈ closure (cdense (openCube a s)) :=
      Coarse.subset_closure_cdense _ (freeCore_subset_openCube D ε a s hx)
    have h2 := hopen.inter_closure ⟨hx, h1⟩
    rwa [inter_comm] at h2
  rw [fcount_eq_coverCount hD a hs]
  rw [Coarse.coverCount_le_iff_cond (Coarse.isCompact_exhaust _) (Coarse.exhaust_mono _) (Coarse.exhaust_subset _)
    (fun c hc => Coarse.exhaust_mem_nhds hU hc) hT₀ ?_ ?_ ?_ ?_ _ k]
  · unfold fcCond coverCond
    have hE : freeCore D ε (cube a s) = ∅ ↔
        ∀ x ∈ cdense (openCube a s), ¬ coreP a s (D.internal (tripleCube a s)) ε x := by
      constructor
      · intro h x _ hx
        rw [← mem_freeCore_iff_coreP hD hs, h] at hx
        exact hx
      · intro h
        by_contra hne
        obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
        obtain ⟨y, hyT, hy⟩ := closure_nonempty_iff.1 ⟨x, hT₀ hx⟩
        exact h y hyT ((mem_freeCore_iff_coreP hD hs ε y).1 hy)
    refine or_congr hE (exists_congr fun j => forall_congr' fun n => exists_congr fun c =>
      and_congr Iff.rfl (forall₂_congr fun x _ => imp_congr_left ?_))
    exact mem_freeCore_iff_coreP hD hs ε x
  · intro c hcU x hx
    have h : ContinuousOn (fun y => D.internal (tripleCube a s) y c) (freeCore D ε (cube a s)) :=
      hc.comp (continuousOn_id.prodMk continuousOn_const) fun y hy => ⟨hTU hy, hcU⟩
    exact (h x hx).lowerSemicontinuousWithinAt
  · intro x hx c hcU
    have h : ContinuousOn (fun y => D.internal (tripleCube a s) x y) (tripleCube a s) :=
      hc.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hTU hx.2, hy⟩
    exact (h c hcU).lowerSemicontinuousWithinAt
  · intro x _ c _ c' _
    exact D.internal_triangle _ x c c'
  · intro c hcU
    have h : ContinuousOn (fun y => D.internal (tripleCube a s) c y) (tripleCube a s) :=
      hc.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hcU, hy⟩
    have h' := h c hcU
    rw [ContinuousWithinAt, D.internal_self hcU] at h'
    exact h'

theorem coreP_congr {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) {ρ ρ' : Rd d → Rd d → ℝ≥0∞}
    (h : ∀ x ∈ tripleCube a s, ∀ y ∈ tripleCube a s, ρ x y = ρ' x y) (ε : ℝ) {x : Rd d}
    (hx : x ∈ openCube a s) : coreP a s ρ ε x ↔ coreP a s ρ' ε x := by
  unfold coreP
  refine and_congr_right fun _ => ?_
  rw [iInf_congr fun y => iInf_congr fun hy => h x (openCube_subset_tripleCube hs hx) y
    (frontier_cube_subset_tripleCube hs (Coarse.cdense_subset _ hy))]

/-- `fcCond` only sees `ρ` on `3C × 3C`. -/
theorem fcCond_congr {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) {ρ ρ' : Rd d → Rd d → ℝ≥0∞}
    (h : ∀ x ∈ tripleCube a s, ∀ y ∈ tripleCube a s, ρ x y = ρ' x y) (ε : ℝ) (k : ℕ) :
    fcCond a s ρ ε k ↔ fcCond a s ρ' ε k := by
  have hT₀ : ∀ x ∈ cdense (openCube a s), x ∈ openCube a s := fun x hx => Coarse.cdense_subset _ hx
  unfold fcCond coverCond
  refine or_congr (forall₂_congr fun x hx => not_congr (coreP_congr hs h ε (hT₀ x hx)))
    (exists_congr fun j => forall_congr' fun n => exists_congr fun c => and_congr_right fun hc =>
      forall₂_congr fun x hx => imp_congr (coreP_congr hs h ε (hT₀ x hx)) (exists_congr fun i => ?_))
  rw [h x (openCube_subset_tripleCube hs (hT₀ x hx)) _ (Coarse.exhaust_subset _ j (hc i))]

theorem measurableSet_fcCond {Θ : Type*} [MeasurableSpace Θ] (a : Fin d → ℝ) (s : ℝ)
    {ρ : Θ → Rd d → Rd d → ℝ≥0∞} (hρ : ∀ x y, Measurable fun p => ρ p x y) {e : Θ → ℝ} (he : Measurable e)
    (k : ℕ) : MeasurableSet {p | fcCond a s (ρ p) (e p) k} := by
  have hA : ∀ x, MeasurableSet {p | coreP a s (ρ p) (e p) x} := by
    intro x
    have : {p | coreP a s (ρ p) (e p) x} = {_p | x ∈ cube a s} ∩
        {p | ENNReal.ofReal (e p) < ⨅ y ∈ cdense (frontier (cube a s)), ρ p x y} := rfl
    rw [this]
    exact (MeasurableSet.const _).inter (measurableSet_lt (ENNReal.measurable_ofReal.comp he)
      (Measurable.biInf _ (Coarse.countable_cdense _) fun y _ => hρ x y))
  refine Coarse.measurableSet_coverCond (E := fun p => ∀ x ∈ cdense (openCube a s), ¬ coreP a s (ρ p) (e p) x)
    (A := fun x p => coreP a s (ρ p) (e p) x) (ρ := ρ) (e := fun p => ENNReal.ofReal (e p))
    (exhaust (tripleCube a s)) (Coarse.countable_cdense _) ?_ (fun x _ => hA x) hρ
    (ENNReal.measurable_ofReal.comp he) k
  have : {p | ∀ x ∈ cdense (openCube a s), ¬ coreP a s (ρ p) (e p) x} =
      ⋂ x ∈ cdense (openCube a s), {p | coreP a s (ρ p) (e p) x}ᶜ := by
    ext p; simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
  rw [this]
  exact MeasurableSet.biInter (Coarse.countable_cdense _) fun x _ => (hA x).compl

/-! ## Locality of the free-core counts of the fields -/

section Field

variable {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Locality of one free-core count**: for a fixed continuous `f` and a cube `C` with `3C ⊆ V`, the count
`F_ε(C; D_{h+f})` is a.s. (simultaneously in `ε`) a Borel function of `h|_V`. -/
theorem exists_local_fcount (hD : IsStrongExpMetric d ξ Q D) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) {V : TopologicalSpace.Opens (Rd d)} {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s)
    (hUV : tripleCube a s ⊆ (V : Set (Rd d))) (f : C(Rd d, ℝ)) :
    ∃ G : DistOn V × ℝ → ℕ∞, Measurable G ∧
      ∀ᵐ ω ∂P, ∀ ε : ℝ, fcount (D (addFun (h ω) f)) a s ε = G (restrictTo V (h ω), ε) := by
  have hU : IsOpen (tripleCube a s) := Scale.isOpen_tripleCube a s
  have hh' : IsLGFPlusCont (fun ω => addFun (h ω) f) P := hh.addFun measurable_const
  obtain ⟨F, hFm, hF⟩ := hD.locality P _ hh' ⟨tripleCube a s, hU⟩
  have hUV' : (⟨tripleCube a s, hU⟩ : TopologicalSpace.Opens (Rd d)) ≤ V := hUV
  set Ψ := Cube.restrictAdd hUV' (restrictTo _ (ofCont f)) with hΨ
  have hΨm : Measurable Ψ := Cube.measurable_restrictAdd _ _
  refine ⟨borelCount fun k (p : DistOn V × ℝ) => fcCond a s (F (Ψ p.1)) p.2 k,
    Coarse.measurable_borelCount fun k => measurableSet_fcCond a s
      (fun x y => (measurable_pi_apply y).comp ((measurable_pi_apply x).comp (hFm.comp (hΨm.comp measurable_fst))))
      measurable_snd k, ?_⟩
  filter_upwards [hF, hD.length P _ hh'] with ω hω hL ε
  refine Coarse.eq_borelCount fun k => ?_
  rw [fcount_le_iff_cond hL a hs ε k]
  have e : Ψ (restrictTo V (h ω)) = restrictTo ⟨tripleCube a s, hU⟩ (addFun (h ω) f) := by
    simp only [hΨ, Cube.restrictAdd, restrictOn_restrictTo, addFun, restrictTo_add]
  show _ ↔ fcCond a s (F (Ψ (restrictTo V (h ω)))) ε k
  rw [e]
  exact fcCond_congr hs (fun x hx y hy => hω x hx y hy) ε k

end Field

end MinkowskiContent.Positivity
