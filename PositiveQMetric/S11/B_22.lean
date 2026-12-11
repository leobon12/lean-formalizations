import PositiveQMetric.S11.B_Inputs
import PositiveQMetric.S11.B_23
import PositiveQMetric.S11.CompactPaths
import PositiveQMetric.S11.NetworksNormalize
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# SV-11.22: one common mass in the limiting finite network

Lemma 12.9, PDF pp. 44–45, text lines 2375–2395. Edge budgets are retained
jointly with vertices and contact parameters. After these limits are fixed,
individual edge extraction cannot alter incidence or multiply the common mass.
The full finite-family result is conditional on the precisely named unfinished
predecessors in B_Inputs; the moment passage is unconditional Fatou.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S11

/-- Compact-range limits of actual confined paths remain actual confined
paths, with the limiting edge budget. Endpoints and budgets are fixed first. -/
theorem B_networkConnection_limit {X : Type*} [MetricSpace X]
    (D : LSCMetric X) (Dn : ℕ → ExtMetric X)
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hval : ∀ n, Continuous (Dn n).val)
    {K : Set X} (hK : IsCompact K) {xn yn : ℕ → X} {x y : X}
    (hx : Tendsto xn atTop (𝓝 x)) (hy : Tendsto yn atTop (𝓝 y))
    {cn : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hc : Tendsto cn atTop (𝓝 c))
    (C : ℝ≥0) (hC : ∀ n, cn n ≤ C)
    (hconn : ∀ n, NetworkConnection (Dn n) K (xn n) (yn n) (cn n)) :
    NetworkConnection D.toExtMetric K x y c := by
  classical
  choose γ hγK hγlen using hconn
  have hγfin (n : ℕ) : pathLength (γ n) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top ((hγlen n).trans (hC n))
  choose δ hδlen hδrange hδlip using fun n => exists_lipschitz_path (γ n) (hγfin n)
  let Pn : ℕ → C(unitInterval, X) := fun n =>
    ⟨(Dn n).val ∘ δ n, (hval n).comp (δ n).continuous⟩
  have hPnK : ∀ n t, Pn n t ∈ K := by
    intro n t
    obtain ⟨s, hs⟩ := hδrange n (mem_range_self t)
    change (Dn n).val (δ n t) ∈ K
    rw [← hs]
    exact hγK n s
  have hM : ∀ n s t, Dn n (Pn n s, Pn n t) ≤ ENNReal.ofReal (C * dist s t) := by
    intro n s t
    have h := hδlip n s t
    rw [ENNReal.coe_toNNReal (hγfin n)] at h
    change Dn n (Pn n s, Pn n t) ≤ pathLength (γ n) * edist s t at h
    refine h.trans ?_
    rw [edist_dist, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul ((hγlen n).trans (hC n)) le_rfl bot_le bot_le
  obtain ⟨φ, hφ, Q, hunif, hQK, hQspeed⟩ :=
    compact_prelimit_path_subsequence D Dn hD hK Pn C hPnK hM
  have hzero (n : ℕ) : Pn n 0 = xn n := by
    change (Dn n).val (δ n 0) = xn n
    rw [Path.source]
    rfl
  have hone (n : ℕ) : Pn n 1 = yn n := by
    change (Dn n).val (δ n 1) = yn n
    rw [Path.target]
    rfl
  have hQ0 : Q 0 = x := by
    apply tendsto_nhds_unique (hunif.tendsto_at 0)
    simpa only [hzero, Function.comp_def] using hx.comp hφ.tendsto_atTop
  have hQ1 : Q 1 = y := by
    apply tendsto_nhds_unique (hunif.tendsto_at 1)
    simpa only [hone, Function.comp_def] using hy.comp hφ.tendsto_atTop
  have hQl : LipschitzWith C (fun t => D.toExtMetric.pt (Q t)) := by
    intro s t
    change D (Q s, Q t) ≤ (C : ℝ≥0∞) * edist s t
    have h := (hQspeed s t).1.trans (hQspeed s t).2
    simpa only [edist_dist, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal] using h
  let Γ : Path (D.toExtMetric.pt x) (D.toExtMetric.pt y) :=
    ⟨⟨fun t => D.toExtMetric.pt (Q t), hQl.continuous⟩,
      congrArg D.toExtMetric.pt hQ0, congrArg D.toExtMetric.pt hQ1⟩
  have hconv : ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n => (Dn (φ n)).val ((δ (φ n)).extend t)) atTop
        (𝓝 (D.toExtMetric.val (Γ.extend t))) := by
    intro t ht
    simp only [Path.extend_apply _ ht]
    change Tendsto (fun n => Pn (φ n) ⟨t, ht⟩) atTop (𝓝 (Q ⟨t, ht⟩))
    exact hunif.tendsto_at ⟨t, ht⟩
  have hlower := length_le_liminf_of_epigraph D.toExtMetric (fun n => Dn (φ n))
    (hD.comp_strictMono hφ) hconv
  have hupper : liminf (fun n => (Dn (φ n)).len
      (fun t => (Dn (φ n)).val ((δ (φ n)).extend t)) 0 1) atTop ≤ c := by
    calc
      _ ≤ liminf (fun n => cn (φ n)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n => by
          change pathLength (δ (φ n)) ≤ cn (φ n)
          rw [hδlen]
          exact hγlen (φ n))
      _ = c := (hc.comp hφ.tendsto_atTop).liminf_eq
  exact ⟨Γ, fun t => hQK t, hlower.trans hupper⟩

/-- Finite graph incidence, contact parameters, and edge budgets are retained
in one compact product. Individual edge paths may then be extracted separately:
their endpoint limits and budgets have already been fixed by the common product.
The limiting total is bounded by the limit of the original single total budget. -/
theorem B_fixed_network_limit {X V : Type*} [MetricSpace X] [Fintype V] [DecidableEq V]
    (D : LSCMetric X) (Dn : ℕ → ExtMetric X)
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hval : ∀ n, Continuous (Dn n).val) {K : Set X} (hK : IsCompact K)
    (G : SimpleGraph V) (locn : ℕ → V → X)
    (nets : ∀ n, FinitePathNetwork (Dn n) K (locn n))
    (hvertices : ∀ n, (nets n).vertices = Finset.univ)
    (hgraph : ∀ n, (nets n).graph = G)
    (C : ℝ≥0) (hC : ∀ n, (nets n).total ≤ C)
    (budget : ℕ → ℝ≥0∞) {B : ℝ≥0∞}
    (hbudget : Tendsto budget atTop (𝓝 B)) (hnet : ∀ n, (nets n).total ≤ budget n)
    {k : ℕ} (contact : Fin k → V) (τn : ℕ → Fin k → ℝ)
    (a b : Fin k → ℝ) (P : Fin k → ℝ → X) (Pn : ℕ → Fin k → ℝ → X)
    (hP : ∀ i, ContinuousOn (P i) (Icc (a i) (b i)))
    (hunif : ∀ i, TendstoUniformlyOn (fun n => Pn n i) (P i) atTop (Icc (a i) (b i)))
    (hτ : ∀ n i, τn n i ∈ Icc (a i) (b i))
    (hmeet : ∀ n i, locn n (contact i) = Pn n i (τn n i)) :
    ∃ (loc : V → X) (net : FinitePathNetwork D.toExtMetric K loc),
      net.vertices = Finset.univ ∧ net.graph = G ∧ net.total ≤ B ∧
      ∀ i, ∃ t ∈ Icc (a i) (b i), loc (contact i) = P i t := by
  classical
  let S : Set ((V → X) × ((Sym2 V → ℝ≥0∞) × (Fin k → ℝ))) :=
    (Set.pi univ fun _ => K) ×ˢ (univ ×ˢ (Set.pi univ fun i => Icc (a i) (b i)))
  have hS : IsCompact S := (isCompact_univ_pi fun _ : V => hK).prod
    (isCompact_univ.prod (isCompact_univ_pi fun i : Fin k => isCompact_Icc))
  have hmem (n : ℕ) : (locn n, (nets n).weight, τn n) ∈ S := by
    refine ⟨?_, mem_univ _, ?_⟩
    · intro v _
      exact (nets n).vertex_mem v (hvertices n ▸ Finset.mem_univ v)
    · intro i _
      exact hτ n i
  obtain ⟨z, hz, φ, hφ, hzlim⟩ := hS.tendsto_subseq hmem
  have hloc (v : V) : Tendsto (fun n => locn (φ n) v) atTop (𝓝 (z.1 v)) :=
    ((continuous_apply v).tendsto z.1).comp hzlim.fst_nhds
  have hw (e : Sym2 V) : Tendsto (fun n => (nets (φ n)).weight e) atTop (𝓝 (z.2.1 e)) :=
    ((continuous_apply e).tendsto z.2.1).comp hzlim.snd_nhds.fst_nhds
  have htau (i : Fin k) : Tendsto (fun n => τn (φ n) i) atTop (𝓝 (z.2.2 i)) :=
    ((continuous_apply i).tendsto z.2.2).comp hzlim.snd_nhds.snd_nhds
  let net : FinitePathNetwork D.toExtMetric K z.1 := {
    vertices := Finset.univ
    graph := G
    weight := z.2.1
    support_subset := fun _ _ => Finset.mem_univ _
    joined := fun x _ y _ => by
      rw [← hgraph 0]
      exact (nets 0).joined x (hvertices 0 ▸ Finset.mem_univ x) y (hvertices 0 ▸ Finset.mem_univ y)
    vertex_mem := fun v _ => hz.1 v (mem_univ v)
    connection := fun x y hxy => by
      have hwC (n : ℕ) : (nets (φ n)).weight s(x, y) ≤ C := by
        apply le_trans ?_ (hC (φ n))
        change (nets (φ n)).weight s(x, y) ≤
          ∑ e ∈ (nets (φ n)).graph.edgeFinset, (nets (φ n)).weight e
        exact Finset.single_le_sum (fun _ _ => bot_le) (by
          rw [hgraph]
          exact SimpleGraph.mem_edgeFinset.mpr hxy)
      exact B_networkConnection_limit D (fun n => Dn (φ n)) (hD.comp_strictMono hφ)
        (fun n => hval (φ n)) hK (hloc x) (hloc y) (hw s(x, y)) C hwC
        (fun n => (nets (φ n)).connection x y (by rw [hgraph]; exact hxy)) }
  refine ⟨z.1, net, rfl, rfl, ?_, ?_⟩
  · have hsum : Tendsto (fun n => ∑ e ∈ G.edgeFinset, (nets (φ n)).weight e) atTop
        (𝓝 (∑ e ∈ G.edgeFinset, z.2.1 e)) := tendsto_finsetSum _ fun e _ => hw e
    exact le_of_tendsto_of_tendsto' hsum (hbudget.comp hφ.tendsto_atTop) (fun n => by
      have h := hnet (φ n)
      change (∑ e ∈ G.edgeFinset, (nets (φ n)).weight e) ≤ budget (φ n)
      change (∑ e ∈ (nets (φ n)).graph.edgeFinset, (nets (φ n)).weight e) ≤ budget (φ n) at h
      rwa [hgraph] at h)
  · intro i
    refine ⟨z.2.2 i, hz.2.2 i (mem_univ i), ?_⟩
    have hu : TendstoUniformlyOn (fun n => Pn (φ n) i) (P i) atTop (Icc (a i) (b i)) :=
      fun u hu => hφ.tendsto_atTop.eventually ((hunif i) u hu)
    have hp := hu.tendsto_comp
      (hP i _ (hz.2.2 i (mem_univ i)))
      (tendsto_nhdsWithin_iff.mpr ⟨htau i, Eventually.of_forall fun n => hτ (φ n) i⟩)
    exact tendsto_nhds_unique (hloc (contact i)) (by simpa only [hmeet] using hp)

/-- A finite list of abstract types admits a fixed-type subsequence. -/
theorem B_fixed_code_subsequence {Code : Type*} [Finite Code]
    (F : ℕ → Code → Prop) (hF : ∀ n, ∃ c, F n c) :
    ∃ (c : Code) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n, F (φ n) c := by
  have hf : ∃ᶠ n in (atTop : Filter ℕ), ∃ c, F n c := Frequently.of_forall hF
  obtain ⟨c, hc⟩ := Filter.frequently_exists.mp hf
  obtain ⟨φ, hφ, hf⟩ := extraction_of_frequently_atTop hc
  exact ⟨c, φ, hφ, hf⟩

/-- SV-11.22: every finite limiting arm family has an actual connected
confined network whose single total is bounded by α times the sum of arm
lengths plus the SAME retained M. The network may depend on the family.

The prelimit theorem is uncapped and all-outcomes; rational menus and success
bits do not enter this proof. No universally fixed geometric core is claimed. -/
theorem finite_arm_common_mass_limit {d : ℕ}
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hD : B_EpigraphInput D.toExtMetric Dn)
    (hval : ∀ n, Continuous (Dn n).val)
    (hRecovery : B_FinitePathRecoveryInput D.toExtMetric Dn)
    (hReduction : B_ReducedNetworkInput (d := d))
    (I O Ipre Opre : RationalCube d)
    (hIbuffer : closure I.openSet ⊆ Ipre.openSet)
    (hObuffer : closure Opre.openSet ⊆ O.openSet)
    (hIOpre : closure Ipre.openSet ⊆ Opre.openSet)
    {K : Set (Space d)} (hK : IsCompact K)
    (αn Mn : ℕ → ℝ≥0∞) {α M : ℝ≥0∞}
    (hα : Tendsto αn atTop (𝓝 α)) (hM : Tendsto Mn atTop (𝓝 M))
    (hαfin : α < ∞) (hMfin : M < ∞)
    (hPre : B_PrelimitCoreNetworkInput Dn Ipre Opre K αn Mn)
    (k : ℕ) (P : Fin k → ℝ → Space d) (a b : Fin k → ℝ)
    (hArm : ∀ i, B_IsArm D.toExtMetric I O (P i) (a i) (b i)) :
    ∃ (v : ℕ) (loc : Fin v → Space d) (net : FinitePathNetwork D.toExtMetric K loc)
      (contact : Fin k → Fin v),
      (∀ i, contact i ∈ net.vertices ∧ ∃ t ∈ Icc (a i) (b i), loc (contact i) = P i t) ∧
      net.total ≤ α * ∑ i, D.toExtMetric.len (P i) (a i) (b i) + M := by
  classical
  have hPe (i : Fin k) : ContinuousOn (P i) (Icc (a i) (b i)) :=
    D.continuousOn_curve_of_compact_range O.isCompact_closedSet (hArm i).1
      (fun t ht => ((hArm i).2.2.1 ht).1)
  have hrecs (i : Fin k) := hRecovery (P i) (a i) (b i)
    (hArm i).1 (hArm i).2.1 univ isOpen_univ (mapsTo_univ _ _)
  choose Pseq hseq hunif hlen _ _ using hrecs
  let Pn : ℕ → Fin k → ℝ → Space d := fun n i => Pseq i n
  let budget : ℕ → ℝ≥0∞ := fun n => αn n * ∑ i, (Dn n).len (Pn n i) (a i) (b i) + Mn n
  let B := α * ∑ i, D.toExtMetric.len (P i) (a i) (b i) + M
  have hsumfin : (∑ i, D.toExtMetric.len (P i) (a i) (b i)) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun i _ => (hArm i).2.1.ne
  have hBfin : B ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top hαfin.ne hsumfin, hMfin.ne⟩
  have hbudget : Tendsto budget atTop (𝓝 B) :=
    (ENNReal.Tendsto.mul hα (Or.inr hsumfin)
      (tendsto_finsetSum _ fun i _ => hlen i) (Or.inr hαfin.ne)).add hM
  let C : ℝ≥0 := B.toNNReal + 1
  have hBC : B < (C : ℝ≥0∞) := by
    calc B = (B.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hBfin).symm
         _ < (C : ℝ≥0∞) := by exact_mod_cast lt_add_one B.toNNReal
  have hbudgetC : ∀ᶠ n in atTop, budget n ≤ C :=
    (hbudget.eventually (gt_mem_nhds hBC)).mono fun _ h => h.le
  have hcross (i : Fin k) : ∀ᶠ n in atTop,
      ∃ u v : ℝ, u ∈ Icc (a i) (b i) ∧ v ∈ Icc (a i) (b i) ∧
        Pn n i u ∈ Ipre.openSet ∧ Pn n i v ∉ Opre.openSet := by
    have hab := (hArm i).1.1
    have ha : a i ∈ Icc (a i) (b i) := ⟨le_rfl, hab⟩
    have hb : b i ∈ Icc (a i) (b i) := ⟨hab, le_rfl⟩
    have hout (x : Space d) (hx : x ∈ frontier O.openSet) : x ∈ (closure Opre.openSet)ᶜ := by
      intro h
      exact (O.isOpen.frontier_eq ▸ hx).2 (hObuffer h)
    rcases (hArm i).2.2.2 with ⟨hai, hbo⟩ | ⟨hbi, hao⟩
    · have hin := (hunif i).tendsto_at ha |>.eventually
        (Ipre.isOpen.mem_nhds (hIbuffer (frontier_subset_closure hai)))
      have hex := (hunif i).tendsto_at hb |>.eventually
        (isClosed_closure.isOpen_compl.mem_nhds (hout _ hbo))
      filter_upwards [hin, hex] with n hn he
      exact ⟨a i, b i, ha, hb, hn, fun h => he (subset_closure h)⟩
    · have hin := (hunif i).tendsto_at hb |>.eventually
        (Ipre.isOpen.mem_nhds (hIbuffer (frontier_subset_closure hbi)))
      have hex := (hunif i).tendsto_at ha |>.eventually
        (isClosed_closure.isOpen_compl.mem_nhds (hout _ hao))
      filter_upwards [hin, hex] with n hn he
      exact ⟨b i, a i, hb, ha, hn, fun h => he (subset_closure h)⟩
  let F : ℕ → B_NetworkCode k → Prop := fun n code =>
    ∃ (loc : Fin code.1.val → Space d) (net : FinitePathNetwork (Dn n) K loc)
      (τ : Fin k → ℝ), net.vertices = Finset.univ ∧ net.graph = code.2.1 ∧
      net.total ≤ budget n ∧ (∀ i, τ i ∈ Icc (a i) (b i) ∧ loc (code.2.2 i) = Pn n i (τ i))
  have hF : ∀ᶠ n in atTop, ∃ code, F n code := by
    have hall : ∀ᶠ n in atTop, ∀ i, ∃ u v : ℝ,
        u ∈ Icc (a i) (b i) ∧ v ∈ Icc (a i) (b i) ∧
          Pn n i u ∈ Ipre.openSet ∧ Pn n i v ∉ Opre.openSet :=
      Filter.eventually_all.mpr hcross
    filter_upwards [hall, hPre] with n hn hpren
    have htrim (i : Fin k) : ∃ s t : ℝ,
        a i ≤ s ∧ s ≤ t ∧ t ≤ b i ∧ B_IsArm (Dn n) Ipre Opre (Pn n i) s t := by
      obtain ⟨u, v, hu, hv, hi, ho⟩ := hn i
      exact B_extract_arm (Dn n) (hseq i n).1
        ((hval n).comp_continuousOn (hseq i n).1.2) (hseq i n).2.1 Ipre Opre hIOpre hu hv hi ho
    choose s t hst using htrim
    obtain ⟨v, loc, net, contact, τ, hmeet, hcost⟩ := hpren k (Pn n) s t (fun i => (hst i).2.2.2)
    obtain ⟨code, loc', red, hverts, hgraph, _, hloc', hred, _, _, _⟩ :=
      hReduction (Dn n) K v loc net k contact (fun i => (hmeet i).1)
    refine ⟨code, loc', red, τ, hverts, hgraph, ?_, ?_⟩
    · apply hred.trans (hcost.trans ?_)
      apply add_le_add _ le_rfl
      apply mul_le_mul le_rfl _ bot_le bot_le
      exact Finset.sum_le_sum fun i _ =>
        curveLength_mono ((Dn n).pt ∘ Pn n i) (hst i).1 (hst i).2.2.1
    · intro i
      exact ⟨⟨(hst i).1.trans (hmeet i).2.1.1, (hmeet i).2.1.2.trans (hst i).2.2.1⟩,
        (hloc' i).trans (hmeet i).2.2⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hF.and hbudgetC)
  have hshift : StrictMono (fun n : ℕ => n + N) := fun n m hnm => Nat.add_lt_add_right hnm N
  have : Finite (B_NetworkCode k) := by dsimp [B_NetworkCode]; infer_instance
  obtain ⟨code, φ, hφ, hφF⟩ := B_fixed_code_subsequence
    (fun n code => F (n + N) code) (fun n => (hN (n + N) (Nat.le_add_left N n)).1)
  let ψ : ℕ → ℕ := fun n => φ n + N
  have hψ : StrictMono ψ := hshift.comp hφ
  choose locn nets τn hverts hgraph hnet hmeet using hφF
  obtain ⟨loc, net, hverts', _, htotal, hcontacts⟩ :=
    B_fixed_network_limit D (fun n => Dn (ψ n)) (hD.comp_strictMono hψ)
      (fun n => hval (ψ n)) hK code.2.1 locn nets hverts hgraph C
      (fun n => (hnet n).trans (hN (ψ n) (Nat.le_add_left N (φ n))).2)
      (fun n => budget (ψ n)) (hbudget.comp hψ.tendsto_atTop) hnet code.2.2 τn a b P
      (fun n i => Pn (ψ n) i) hPe
      (fun i u hu => hψ.tendsto_atTop.eventually (hunif i u hu))
      (fun n i => (hmeet n i).1) (fun n i => (hmeet n i).2)
  exact ⟨code.1.val, loc, net, code.2.2, fun i =>
    ⟨hverts' ▸ Finset.mem_univ _, hcontacts i⟩, htotal⟩

/-- SV-11.22 with the SV-11.21 reduction premise discharged by its proved
provider. The remaining premises are the retained convergence, full path
recovery and all-outcomes prelimit network estimate. -/
theorem finite_arm_common_mass_limit_reduced {d : ℕ}
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hD : B_EpigraphInput D.toExtMetric Dn)
    (hval : ∀ n, Continuous (Dn n).val)
    (hRecovery : B_FinitePathRecoveryInput D.toExtMetric Dn)
    (I O Ipre Opre : RationalCube d)
    (hIbuffer : closure I.openSet ⊆ Ipre.openSet)
    (hObuffer : closure Opre.openSet ⊆ O.openSet)
    (hIOpre : closure Ipre.openSet ⊆ Opre.openSet)
    {K : Set (Space d)} (hK : IsCompact K)
    (αn Mn : ℕ → ℝ≥0∞) {α M : ℝ≥0∞}
    (hα : Tendsto αn atTop (𝓝 α)) (hM : Tendsto Mn atTop (𝓝 M))
    (hαfin : α < ∞) (hMfin : M < ∞)
    (hPre : B_PrelimitCoreNetworkInput Dn Ipre Opre K αn Mn)
    (k : ℕ) (P : Fin k → ℝ → Space d) (a b : Fin k → ℝ)
    (hArm : ∀ i, B_IsArm D.toExtMetric I O (P i) (a i) (b i)) :
    ∃ (v : ℕ) (loc : Fin v → Space d) (net : FinitePathNetwork D.toExtMetric K loc)
      (contact : Fin k → Fin v),
      (∀ i, contact i ∈ net.vertices ∧ ∃ t ∈ Icc (a i) (b i), loc (contact i) = P i t) ∧
      net.total ≤ α * ∑ i, D.toExtMetric.len (P i) (a i) (b i) + M :=
  finite_arm_common_mass_limit D Dn hD hval hRecovery reduced_network_input
    I O Ipre Opre hIbuffer hObuffer hIOpre hK αn Mn hα hM hαfin hMfin hPre k P a b hArm

/-- SV-11.22: every uniform nonnegative power-moment bound passes to the
retained limit. This also applies to products s_n Y_n without independence. -/
theorem retained_core_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Yn : ℕ → Ω → ℝ≥0∞) (Y : Ω → ℝ≥0∞)
    (hYn : ∀ n, Measurable (Yn n))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Yn n ω) atTop (𝓝 (Y ω)))
    (q : ℝ) (K : ℝ≥0∞) (hbound : ∀ n, ∫⁻ ω, Yn n ω ^ q ∂μ ≤ K) :
    ∫⁻ ω, Y ω ^ q ∂μ ≤ K := by
  have hpow : ∀ᵐ ω ∂μ, liminf (fun n => Yn n ω ^ q) atTop = Y ω ^ q := by
    filter_upwards [hlim] with ω hω
    exact ((ENNReal.continuous_rpow_const.tendsto (Y ω)).comp hω).liminf_eq
  calc
    _ = ∫⁻ ω, liminf (fun n => Yn n ω ^ q) atTop ∂μ := lintegral_congr_ae (by
      filter_upwards [hpow] with ω hω
      exact hω.symm)
    _ ≤ liminf (fun n => ∫⁻ ω, Yn n ω ^ q ∂μ) atTop :=
      lintegral_liminf_le fun n => ENNReal.continuous_rpow_const.measurable.comp (hYn n)
    _ ≤ K := liminf_le_of_frequently_le' (Frequently.of_forall hbound)

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.B_networkConnection_limit
#print axioms PositiveQMetric.S11.B_fixed_network_limit
#print axioms PositiveQMetric.S11.finite_arm_common_mass_limit
#print axioms PositiveQMetric.S11.finite_arm_common_mass_limit_reduced
#print axioms PositiveQMetric.S11.retained_core_moment
