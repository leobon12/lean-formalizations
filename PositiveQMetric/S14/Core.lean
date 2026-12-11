import PositiveQMetric.S14.UpperMesh
import PositiveQMetric.S03.Routing
import PositiveQMetric.S03.Inputs
import PositiveQMetric.S14.Geometry
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# A finite annular core and its unconditional envelope

SV-14.13, paper Lemma 13.7 and (13.7), text lines 2997–3023 and
3111–3124. The graph consists of finitely many signed nearest-neighbor
edges; their actual metric paths need not form an embedded tree.
The envelope is defined on every outcome, including mesh failure.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S14

/-- The normalized intermediate annulus has fixed clearance from both
boundaries of the working annulus. Its definition is independent of `L`. -/
def coreReferenceAnnulus (d : ℕ) : Set (Rd d) :=
  {x | (5 : ℝ) / 8 < ‖WithLp.ofLp x‖ ∧ ‖WithLp.ofLp x‖ < 19 / 8}

/-- A closed band in any norm is path connected in dimension at least two.
This is a direct adapter of Mathlib's punctured-space connectedness. -/
theorem isPathConnected_closed_norm_band {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hd : 1 < Module.rank ℝ X) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IsPathConnected {x : X | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} := by
  let f : X → X := fun x => ((max a (min b ‖x‖)) / ‖x‖) • x
  have hc : Continuous (fun x : X => max a (min b ‖x‖)) :=
    continuous_const.max (continuous_const.min continuous_norm)
  have hf : ContinuousOn f ({0}ᶜ : Set X) := by
    apply (hc.continuousOn.div continuous_norm.continuousOn ?_).smul continuousOn_id
    intro x hx
    exact norm_ne_zero_iff.mpr (by simpa using hx)
  have heq : f '' ({0}ᶜ : Set X) = {x : X | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr (by simpa using hx)
      have hma : 0 ≤ max a (min b ‖x‖) := le_trans ha.le (le_max_left _ _)
      have hn : ‖f x‖ = max a (min b ‖x‖) := by
        simp only [f, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hma hnx.le)]
        exact div_mul_cancel₀ _ hnx.ne'
      rw [mem_setOf_eq, hn]
      exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    · intro hy
      have hny : 0 < ‖y‖ := ha.trans_le hy.1
      refine ⟨y, by simpa using (norm_ne_zero_iff.mp hny.ne'), ?_⟩
      simp only [f, min_eq_right hy.2, max_eq_right hy.1,
        div_self hny.ne', one_smul]
  rw [← heq]
  exact (isPathConnected_compl_singleton_of_one_lt_rank hd 0).image' hf

/-- All points in the fixed inner closed band can be joined in the
reference annulus. This uses the supremum norm, while retaining the
original Euclidean topology on `Rd d`. -/
theorem core_reference_joined {d : ℕ} (hd : 3 ≤ d) {x y : Rd d}
    (hx : (3 : ℝ) / 4 ≤ ‖WithLp.ofLp x‖ ∧ ‖WithLp.ofLp x‖ ≤ 9 / 4)
    (hy : (3 : ℝ) / 4 ≤ ‖WithLp.ofLp y‖ ∧ ‖WithLp.ofLp y‖ ≤ 9 / 4) :
    JoinedIn (coreReferenceAnnulus d) x y := by
  have hrank : 1 < Module.rank ℝ (Fin d → ℝ) := by
    rw [← Module.finrank_eq_rank, Module.finrank_pi, Fintype.card_fin]
    exact_mod_cast (show 1 < d by omega)
  have hpc := isPathConnected_closed_norm_band hrank
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 : ℝ) / 4 ≤ 9 / 4)
  have hj := (hpc.joinedIn (WithLp.ofLp x) hx (WithLp.ofLp y) hy).map
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).continuousOn
  apply hj.mono
  rintro _ ⟨w, hw, rfl⟩
  change (5 : ℝ) / 8 < ‖w‖ ∧ ‖w‖ < 19 / 8
  constructor <;> linarith [hw.1, hw.2]

/-- The fixed reference annulus is open in the original Euclidean topology. -/
theorem isOpen_coreReferenceAnnulus (d : ℕ) : IsOpen (coreReferenceAnnulus d) := by
  have hc := (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).norm
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

/-- §3 routing of two representatives through the fixed annulus. The
smallness assumption is precisely the clearance required for the cluster
detours and their complete paid edge buffers. -/
theorem annular_good_route {d : ℕ} (hd : 3 ≤ d)
    {Good : Set (Zd d)} (hf : Goodᶜ.Finite) {D : ℕ}
    (hs : SmallClusters Good D) {s : ℝ} (hsp : 0 < s)
    (hsmall : ((D : ℝ) + 4) * s < 1 / 8)
    {u v : Zd d} (hu : u ∈ infCluster Good) (hv : v ∈ infCluster Good)
    (hux : (3 : ℝ) / 4 ≤ ‖WithLp.ofLp (latPt s u)‖ ∧
      ‖WithLp.ofLp (latPt s u)‖ ≤ 9 / 4)
    (hvx : (3 : ℝ) / 4 ≤ ‖WithLp.ofLp (latPt s v)‖ ∧
      ‖WithLp.ofLp (latPt s v)‖ ≤ 9 / 4) :
    ∃ γ : List (Zd d), γ.Nodup ∧ γ.IsChain LAdj ∧
      γ.head? = some u ∧ γ.getLast? = some v ∧
      ∀ a ∈ γ, a ∈ Good ∧ ‖WithLp.ofLp (latPt s a)‖ < 5 / 2 ∧
        ∀ y : Fin d → ℝ, ‖y - WithLp.ofLp (latPt s a)‖ < 2 * s →
          y ∈ workingAnnulus 0 1 := by
  obtain ⟨γ, hnd, hch, hh, hl, hmem⟩ := good_route_near hd hf hs hsp
    (isOpen_coreReferenceAnnulus d) hu hv (core_reference_joined hd hux hvx)
  refine ⟨γ, hnd, hch, hh, hl, fun a ha => ?_⟩
  obtain ⟨hgood, w, hw, haw⟩ := hmem a ha
  have hrad : 0 < ((D : ℝ) + 2) * s := by positivity
  have hdist : ‖WithLp.ofLp (latPt s a) - WithLp.ofLp w‖ <
      ((D : ℝ) + 2) * s := by
    apply (pi_norm_lt_iff hrad).mpr
    intro i
    exact haw i
  have hsum := norm_add_le (WithLp.ofLp (latPt s a) - WithLp.ofLp w) (WithLp.ofLp w)
  rw [sub_add_cancel] at hsum
  have hw' : (5 : ℝ) / 8 < ‖WithLp.ofLp w‖ ∧ ‖WithLp.ofLp w‖ < 19 / 8 := hw
  refine ⟨hgood, by nlinarith, fun y hy => ?_⟩
  have htri : ‖y - WithLp.ofLp w‖ ≤
      ‖y - WithLp.ofLp (latPt s a)‖ +
        ‖WithLp.ofLp (latPt s a) - WithLp.ofLp w‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le
      (y - WithLp.ofLp (latPt s a))
      (WithLp.ofLp (latPt s a) - WithLp.ofLp w)
  have hupp := norm_add_le (y - WithLp.ofLp w) (WithLp.ofLp w)
  rw [sub_add_cancel] at hupp
  have hlow := norm_add_le (WithLp.ofLp w - y) y
  rw [sub_add_cancel, norm_sub_rev] at hlow
  change 1 / 2 < ‖y - 0‖ ∧ ‖y - 0‖ < 3 * 1
  simp only [sub_zero, mul_one]
  constructor <;> nlinarith

/-- A representative within one quarter of a point of the test band lies
in the fixed inner reference band, with no assumption of point finiteness. -/
theorem representative_mem_reference_band {d : ℕ} {x q : Fin d → ℝ}
    (hx : x ∈ testBand 0 1) (hq : ‖q - x‖ ≤ 1 / 4) :
    (3 : ℝ) / 4 ≤ ‖q‖ ∧ ‖q‖ ≤ 9 / 4 := by
  have h1 : ‖q‖ ≤ ‖q - x‖ + ‖x‖ := by
    simpa only [sub_add_cancel] using norm_add_le (q - x) x
  have h2 : ‖x‖ ≤ ‖q - x‖ + ‖q‖ := by
    simpa only [sub_add_cancel, norm_sub_rev] using norm_add_le (x - q) q
  have hx' : 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 := by simpa [testBand] using hx
  constructor <;> linarith [hx'.1, hx'.2]

/-- Deterministic menu of all level-`L` lattice vertices in the working
annulus. The bounding cube is fixed, irrespective of the labels. -/
def coreMenuIndices (d L : ℕ) : Finset (Zd d) := by
  classical
  exact (boxF 0 (3 * 2 ^ L)).filter fun a =>
    WithLp.ofLp (latPt (rscale L) a) ∈ workingAnnulus 0 1

/-- The deterministic bounded grid has the source's exponential cardinality. -/
theorem core_menu_card_le (d L : ℕ) :
    (coreMenuIndices d L).card ≤ 7 ^ d * 2 ^ (d * L) := by
  calc
    (coreMenuIndices d L).card ≤ (boxF (0 : Zd d) (3 * 2 ^ L)).card :=
      by classical exact Finset.card_filter_le _ _
    _ = (2 * (3 * 2 ^ L) + 1) ^ d := card_boxF _ _
    _ ≤ (7 * 2 ^ L) ^ d := by
      apply Nat.pow_le_pow_left
      have hh : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by omega)
      omega
    _ = 7 ^ d * 2 ^ (d * L) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm L d]

/-- Every normalized bounded routed vertex belongs to the deterministic menu. -/
theorem routed_vertex_mem_menu {d L : ℕ} {a : Zd d}
    (hn : ‖WithLp.ofLp (latPt (rscale L) a)‖ < 5 / 2)
    (hv : WithLp.ofLp (latPt (rscale L) a) ∈ workingAnnulus 0 1) :
    a ∈ coreMenuIndices d L := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨mem_boxF.mpr (fun i => ?_), hv⟩
  have hi := (norm_le_pi_norm (WithLp.ofLp (latPt (rscale L) a)) i).trans_lt hn
  have hpow : rscale L * (2 : ℝ) ^ L = 1 := by
    rw [rscale, ← mul_pow]
    norm_num
  have hia : |(a i : ℝ)| < 3 * (2 : ℝ) ^ L := by
    simp only [HigherDimLFPP.DGZ.latPt_apply, Real.norm_eq_abs,
      abs_mul, abs_of_pos (rscale_pos L)] at hi
    nlinarith [rscale_pos L]
  have hia' : |a i| ≤ (3 * 2 ^ L : ℕ) := by
    exact_mod_cast hia.le
  simpa only [Pi.zero_apply, sub_zero] using hia'

/-- The target of a signed nearest-neighbor edge. -/
def coreEdgeTarget {d : ℕ} (a : Zd d) (i : Fin d) (neg : Bool) : Zd d :=
  if neg then a - Pi.single i 1 else a + Pi.single i 1

/-- Signed edges are exactly nearest-neighbor edges. -/
theorem exists_coreEdgeTarget {d : ℕ} {a c : Zd d} (h : LAdj a c) :
    ∃ i neg, c = coreEdgeTarget a i neg := by
  obtain ⟨i, hi | hi⟩ := h.exists_eq_add_single
  · exact ⟨i, false, hi⟩
  · refine ⟨i, true, ?_⟩
    simp only [coreEdgeTarget, ↓reduceIte]
    rw [hi]
    abel

/-- A simple chain charges each starting vertex only once. The weights can
be the exact sum of lengths of all paid outgoing edge paths at that vertex. -/
theorem path_of_weighted_chain {X V : Type*} [DecidableEq V]
    (E : ExtMetric X) (node : V → X) (R : V → V → Prop)
    (U : Set X) (cost : V → ℝ≥0∞) (l : List V) {u v : V}
    (hnd : l.Nodup) (hh : l.head? = some u) (hl : l.getLast? = some v)
    (hc : l.IsChain R) (hnode : ∀ a ∈ l, node a ∈ U)
    (hedge : ∀ a ∈ l, ∀ c ∈ l, R a c →
      ∃ J : Path (E.pt (node a)) (E.pt (node c)),
        pathLength J ≤ cost a ∧ ∀ t, E.val (J t) ∈ U) :
    ∃ J : Path (E.pt (node u)) (E.pt (node v)),
      pathLength J ≤ ∑ a ∈ l.toFinset, cost a ∧
      ∀ t, E.val (J t) ∈ U := by
  induction l generalizing u v with
  | nil => simp at hh
  | cons a l ih =>
    have hau : a = u := by simpa using hh
    subst u
    cases l with
    | nil =>
      have hav : a = v := by simpa using hl
      subst v
      refine ⟨Path.refl (E.pt (node a)), ?_, fun _ => hnode a (by simp)⟩
      simp only [pathLength_refl]
      exact bot_le
    | cons c l =>
      have hnd' := List.nodup_cons.mp hnd
      obtain ⟨J, hJ, hJU⟩ := hedge a (by simp) c (by simp) (List.isChain_cons_cons.mp hc).1
      obtain ⟨K, hK, hKU⟩ := ih hnd'.2 (u := c) (v := v) (by simp)
        (by simpa using hl) (List.isChain_cons_cons.mp hc).2
        (fun a ha => hnode a (by simp [ha]))
        (fun a ha c hc => hedge a (by simp [ha]) c (by simp [hc]))
      refine ⟨J.trans K, ?_, fun t => ?_⟩
      · rw [pathLength_trans]
        calc pathLength J + pathLength K ≤ cost a + ∑ z ∈ (c :: l).toFinset, cost z :=
            add_le_add hJ hK
          _ = _ := by
            conv_rhs => rw [List.toFinset_cons]
            rw [Finset.sum_insert (by simpa only [List.mem_toFinset] using hnd'.1)]
      · have ht : J.trans K t ∈ Set.range J ∪ Set.range K := by
          rw [← J.trans_range K]
          exact Set.mem_range_self t
        rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
        · exact hs ▸ hJU s
        · exact hs ▸ hKU s

/-- A finite family of actual edge paths is a connected core whenever its
combinatorial routes connect the requested vertices. The mass is the sum
of the actual path lengths, including multiplicity. -/
theorem finite_edge_path_core {d : ℕ} {X : Type*} (E : ExtMetric X)
    (node : Zd d → X) (U : Set X) (sites : Finset (Zd d))
    (edge : ∀ a : sites, ∀ i : Fin d, ∀ neg : Bool,
      Path (E.pt (node a)) (E.pt (node (coreEdgeTarget a i neg))))
    (hU : ∀ a i neg t, E.val (edge a i neg t) ∈ U)
    {u v : Zd d} (γ : List (Zd d))
    (hnd : γ.Nodup) (hh : γ.head? = some u) (hl : γ.getLast? = some v)
    (hc : γ.IsChain LAdj) (hγ : ∀ a ∈ γ, a ∈ sites)
    (hnode : ∀ a ∈ sites, node a ∈ U) :
    ∃ J : Path (E.pt (node u)) (E.pt (node v)),
      pathLength J ≤ ∑ a : sites, ∑ i : Fin d, ∑ neg : Bool,
        pathLength (edge a i neg) ∧ ∀ t, E.val (J t) ∈ U := by
  classical
  let cost : Zd d → ℝ≥0∞ := fun a =>
    if ha : a ∈ sites then ∑ i : Fin d, ∑ neg : Bool,
      pathLength (edge ⟨a, ha⟩ i neg) else 0
  have he : ∀ a ∈ γ, ∀ c ∈ γ, LAdj a c →
      ∃ J : Path (E.pt (node a)) (E.pt (node c)),
        pathLength J ≤ cost a ∧ ∀ t, E.val (J t) ∈ U := by
    intro a ha c hc hac
    obtain ⟨i, neg, heq⟩ := exists_coreEdgeTarget hac
    subst c
    refine ⟨edge ⟨a, hγ a ha⟩ i neg, ?_, hU ⟨a, hγ a ha⟩ i neg⟩
    simp only [cost, dif_pos (hγ a ha)]
    calc
      pathLength (edge ⟨a, hγ a ha⟩ i neg) ≤
          ∑ b : Bool, pathLength (edge ⟨a, hγ a ha⟩ i b) :=
        Finset.single_le_sum (f := fun b : Bool => pathLength (edge ⟨a, hγ a ha⟩ i b))
          (fun _ _ => by positivity) (Finset.mem_univ neg)
      _ ≤ ∑ j : Fin d, ∑ b : Bool, pathLength (edge ⟨a, hγ a ha⟩ j b) :=
        Finset.single_le_sum (f := fun j : Fin d => ∑ b : Bool,
          pathLength (edge ⟨a, hγ a ha⟩ j b)) (fun _ _ => by positivity) (Finset.mem_univ i)
  obtain ⟨J, hJ, hJU⟩ := path_of_weighted_chain E node LAdj U cost γ
    hnd hh hl hc (fun a ha => hnode a (hγ a ha)) he
  refine ⟨J, hJ.trans ?_, hJU⟩
  calc
    ∑ a ∈ γ.toFinset, cost a ≤ ∑ a ∈ sites, cost a :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun a ha => hγ a (List.mem_toFinset.mp ha)) (fun _ _ _ => by positivity)
    _ = _ := by
      rw [← Finset.sum_coe_sort]
      apply Finset.sum_congr rfl
      intro a _
      simp only [cost, dif_pos a.2]

/-- Translation and positive scaling preserve the literal cubical annulus. -/
theorem affine_point_mem_working {d : ℕ} (z : Fin d → ℝ) {r : ℝ}
    (hr : 0 < r) {q : Fin d → ℝ} (hq : q ∈ workingAnnulus 0 1) :
    (fun i => z i + r * q i) ∈ workingAnnulus z r := by
  have heq : (fun i => z i + r * q i) - z = r • q := by ext i; simp
  have hn : ‖(fun i => z i + r * q i) - z‖ = r * ‖q‖ := by
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hq' : 1 / 2 < ‖q‖ ∧ ‖q‖ < 3 := by simpa [workingAnnulus] using hq
  change r / 2 < _ ∧ _ < 3 * r
  rw [hn]
  constructor <;> nlinarith

/-- The entire physical paid edge buffer is contained in the working
annulus whenever the normalized paid buffer has the proved clearance. -/
theorem affine_paid_buffer_subset {d : ℕ} (z : Fin d → ℝ) {r s : ℝ}
    (hr : 0 < r) {q : Fin d → ℝ}
    (hq : ∀ y : Fin d → ℝ, ‖y - q‖ < 2 * s → y ∈ workingAnnulus 0 1) :
    {y : Fin d → ℝ | ‖y - (fun i => z i + r * q i)‖ < 2 * r * s} ⊆
      workingAnnulus z r := by
  intro y hy
  let w : Fin d → ℝ := fun i => (y i - z i) / r
  have heq : y = fun i => z i + r * w i := by
    ext i
    dsimp [w]
    field_simp
    ring
  have hd : y - (fun i => z i + r * q i) = r • (w - q) := by
    rw [heq]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hn : ‖y - (fun i => z i + r * q i)‖ = r * ‖w - q‖ := by
    rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hw : ‖w - q‖ < 2 * s := by
    change ‖y - (fun i => z i + r * q i)‖ < 2 * r * s at hy
    rw [hn] at hy
    nlinarith
  rw [heq]
  exact affine_point_mem_working z hr (hq w hw)

/-- Eligible sources of paid core edges, selected from the fixed menu.
The good label is literal, and buffer containment is a deterministic test. -/
def corePaidSources (d L : ℕ) (Good : Set (Zd d)) : Finset (Zd d) := by
  classical
  exact (coreMenuIndices d L).filter fun a => a ∈ Good ∧
    ∀ y : Fin d → ℝ, ‖y - WithLp.ofLp (latPt (rscale L) a)‖ < 2 * rscale L →
      y ∈ workingAnnulus 0 1

/-- The paid outgoing family has at most `2d` paths per menu vertex. -/
theorem core_paid_source_card_le (d L : ℕ) (Good : Set (Zd d)) :
    (corePaidSources d L Good).card ≤ 7 ^ d * 2 ^ (d * L) := by
  classical
  exact (Finset.card_filter_le _ _).trans (core_menu_card_le d L)

/-- Every signed target is a literal nearest neighbor. -/
theorem coreEdgeTarget_adj {d : ℕ} (a : Zd d) (i : Fin d) (neg : Bool) :
    LAdj a (coreEdgeTarget a i neg) := by
  cases neg with
  | false => exact lAdj_add_single a i
  | true =>
    have hh := (lAdj_add_single (a - Pi.single i 1) i).symm
    have heq : a - Pi.single i 1 + Pi.single i 1 = a := by abel
    rw [heq] at hh
    exact hh

/-- The finite annular core of SV-14.13. All good edges are chosen only
in their actual paid buffers. The one finite family connects every pair
of representatives in the infinite good component and reference band.
Its mass is the sum of its actual edge lengths, rather than an infimum.
The deterministic menu is independent of `Good`, `E`, and `G`. -/
theorem annular_finite_core {d : ℕ} (hd : 3 ≤ d)
    (E : ExtMetric (Fin d → ℝ)) (Good : Set (Zd d))
    (hf : Goodᶜ.Finite) {D L : ℕ} (hs : SmallClusters Good D)
    (hsmall : ((D : ℝ) + 4) * rscale L < 1 / 8)
    (z : Fin d → ℝ) {r T c : ℝ} (hr : 0 < r) (hT : 0 < T) (hc : 0 < c)
    (ξ : ℝ) (G : (Fin d → ℝ) → ℝ) (A : ℝ)
    (hG : ∀ y ∈ workingAnnulus z r, ξ * G y ≤ A)
    (hgood : ∀ a ∈ Good,
      (fun i => z i + r * latPt (rscale L) a i) ∈ workingAnnulus z r →
      ∀ a', LAdj a a' →
        E.weightedDistOn (fun y => Real.exp (-ξ * G y))
          {y | ‖y - (fun i => z i + r * latPt (rscale L) a i)‖ < 2 * r * rscale L}
          ((fun i => z i + r * latPt (rscale L) a i),
            (fun i => z i + r * latPt (rscale L) a' i)) ≤ ENNReal.ofReal (T * c)) :
    let sites := corePaidSources d L Good
    let node : Zd d → Fin d → ℝ := fun a i => z i + r * latPt (rscale L) a i
    ∃ edge : ∀ a : sites, ∀ i : Fin d, ∀ neg : Bool,
      Path (E.pt (node a)) (E.pt (node (coreEdgeTarget a i neg))),
      (∀ a i neg t, E.val (edge a i neg t) ∈ workingAnnulus z r) ∧
      (∑ a : sites, ∑ i : Fin d, ∑ neg : Bool, pathLength (edge a i neg)) ≤
        ENNReal.ofReal ((4 * (d : ℝ) * (7 : ℝ) ^ d) * (2 : ℝ) ^ (d * L) *
          T * c * Real.exp A) ∧
      ∀ u v : Zd d,
        u ∈ infCluster Good → v ∈ infCluster Good →
        ((3 : ℝ) / 4 ≤ ‖WithLp.ofLp (latPt (rscale L) u)‖ ∧
          ‖WithLp.ofLp (latPt (rscale L) u)‖ ≤ 9 / 4) →
        ((3 : ℝ) / 4 ≤ ‖WithLp.ofLp (latPt (rscale L) v)‖ ∧
          ‖WithLp.ofLp (latPt (rscale L) v)‖ ≤ 9 / 4) →
        u ∈ coreMenuIndices d L ∧ v ∈ coreMenuIndices d L ∧
        ∃ J : Path (E.pt (node u)) (E.pt (node v)),
          pathLength J ≤ ∑ a : sites, ∑ i : Fin d, ∑ neg : Bool,
            pathLength (edge a i neg) ∧
          ∀ t, E.val (J t) ∈ workingAnnulus z r := by
  classical
  let sites := corePaidSources d L Good
  let node : Zd d → Fin d → ℝ := fun a i => z i + r * latPt (rscale L) a i
  let buffer : Zd d → Set (Fin d → ℝ) := fun a =>
    {y | ‖y - node a‖ < 2 * r * rscale L}
  have hsrc (a : sites) := (Finset.mem_filter.mp a.2).2
  have hbuf : ∀ a : sites, buffer a ⊆ workingAnnulus z r :=
    fun a => affine_paid_buffer_subset z hr (hsrc a).2
  have hnode : ∀ a ∈ sites, node a ∈ workingAnnulus z r := by
    intro a ha
    apply hbuf ⟨a, ha⟩
    change ‖node a - node a‖ < 2 * r * rscale L
    simp only [sub_self, norm_zero]
    exact mul_pos (mul_pos (by norm_num) hr) (rscale_pos L)
  have hex : ∀ a : sites, ∀ i : Fin d, ∀ neg : Bool,
      ∃ J : Path (E.pt (node a)) (E.pt (node (coreEdgeTarget a i neg))),
        pathLength J ≤ ENNReal.ofReal (2 * (Real.exp A * (T * c))) ∧
        ∀ t, E.val (J t) ∈ workingAnnulus z r := by
    intro a i neg
    have hadj := coreEdgeTarget_adj a.1 i neg
    obtain ⟨has, hat⟩ := affine_edge_endpoints z hr (rscale_pos L) hadj
    have hbnd := restore_internal_bound E (fun y => ξ * G y) (buffer a)
      ⟨node a, has⟩ ⟨node (coreEdgeTarget a i neg), hat⟩
      (fun y hy => hG y (hbuf a hy))
      (by simpa only [neg_mul] using hgood a (hsrc a).1 (hnode a a.2) _ hadj)
    obtain ⟨J, hJ, hJU⟩ := path_of_internal_bound E (buffer a)
      ⟨node a, has⟩ ⟨node (coreEdgeTarget a i neg), hat⟩
      (mul_pos (Real.exp_pos A) (mul_pos hT hc)) hbnd
    exact ⟨J, hJ, fun t => hbuf a (hJU t)⟩
  choose edge hedge hU using hex
  refine ⟨edge, hU, ?_, ?_⟩
  · calc
      (∑ a : sites, ∑ i : Fin d, ∑ neg : Bool, pathLength (edge a i neg)) ≤
          ∑ _a : sites, ∑ _i : Fin d, ∑ _neg : Bool,
            ENNReal.ofReal (2 * (Real.exp A * (T * c))) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun neg _ => hedge a i neg
      _ = ENNReal.ofReal ((sites.card : ℝ) * (d : ℝ) * 2 *
          (2 * (Real.exp A * (T * c)))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool,
          Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul]
        have he : ENNReal.ofReal ((sites.card : ℝ) * (d : ℝ) * 2 *
            (2 * (Real.exp A * (T * c)))) =
            (sites.card : ℝ≥0∞) * (d : ℝ≥0∞) * 2 *
              ENNReal.ofReal (2 * (Real.exp A * (T * c))) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
        rw [he]
        ring
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hn : (sites.card : ℝ) ≤ (7 : ℝ) ^ d * (2 : ℝ) ^ (d * L) := by
          exact_mod_cast core_paid_source_card_le d L Good
        have hp := mul_le_mul_of_nonneg_right hn
          (show 0 ≤ (d : ℝ) * 2 * (2 * (Real.exp A * (T * c))) by positivity)
        nlinarith
  · intro u v hu hv hux hvx
    obtain ⟨γ, hnd, hch, hh, hl, hγ⟩ := annular_good_route hd hf hs
      (rscale_pos L) hsmall hu hv hux hvx
    have hsites : ∀ a ∈ γ, a ∈ sites := by
      intro a ha
      obtain ⟨hga, hna, hba⟩ := hγ a ha
      have hva : WithLp.ofLp (latPt (rscale L) a) ∈ workingAnnulus 0 1 :=
        hba _ (by simp only [sub_self, norm_zero]; exact mul_pos (by norm_num) (rscale_pos L))
      exact Finset.mem_filter.mpr ⟨routed_vertex_mem_menu hna hva, hga, hba⟩
    have hum := (Finset.mem_filter.mp (hsites u (List.mem_of_mem_head? hh))).1
    have hvm := (Finset.mem_filter.mp (hsites v (List.mem_of_mem_getLast? hl))).1
    exact ⟨hum, hvm, finite_edge_path_core E node (workingAnnulus z r) sites edge hU
      γ hnd hh hl hch hsites hnode⟩

/-- One deterministic threshold makes the representative perturbations
and the complete bad-cluster detours smaller than the fixed clearance. -/
theorem exists_core_mesh_level (B : ℕ) : ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
    (((B * (1 + L) ^ 2 : ℕ) : ℝ) + 4) * rscale L < 1 / 8 ∧
      ((B : ℝ) + 2) * (1 + (L : ℝ)) ^ 2 * rscale L < 1 / 4 := by
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp
    ((polynomial_mesh_radius_tendsto_zero ((B : ℝ) + 4)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  refine ⟨L₀, fun L hL => ?_⟩
  have hh := hL₀ L hL
  have hp : (1 : ℝ) ≤ (1 + (L : ℝ)) ^ 2 := by
    nlinarith [show 0 ≤ (L : ℝ) by positivity]
  have hs := rscale_pos L
  push_cast
  constructor <;> nlinarith

/-- The actual finite deterministic menu of physical vertices. -/
def coreMenu {d : ℕ} (z : Fin d → ℝ) (r : ℝ) (L : ℕ) :
    Finset (Fin d → ℝ) := by
  classical
  exact (coreMenuIndices d L).image fun a i => z i + r * latPt (rscale L) a i

/-- Every menu point is in the fixed working annulus. -/
theorem core_menu_subset {d : ℕ} (z : Fin d → ℝ) {r : ℝ} (hr : 0 < r) (L : ℕ) :
    (coreMenu z r L : Set (Fin d → ℝ)) ⊆ workingAnnulus z r := by
  classical
  rintro x hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  exact affine_point_mem_working z hr (Finset.mem_filter.mp ha).2

/-- Rational centers and scales give rational coordinates for every menu point. -/
theorem core_menu_rational {d : ℕ} (zq : Fin d → ℚ) (rq : ℚ) (L : ℕ)
    {x : Fin d → ℝ} (hx : x ∈ coreMenu (fun i => (zq i : ℝ)) rq L) :
    ∀ i, ∃ q : ℚ, x i = q := by
  classical
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  intro i
  refine ⟨zq i + rq * ((2 : ℚ)⁻¹ ^ L * (a i : ℚ)), ?_⟩
  simp only [HigherDimLFPP.DGZ.latPt_apply, rscale]
  push_cast
  rfl

/-- The random upper envelope in (13.7), defined on every outcome. Its
last argument is the literal compact supremum of `Gσ-h_r(z)`. -/
def coreEnvelope (C : ℝ) (d L : ℕ) (cσ cr ξ S : ℝ) : ℝ :=
  C * (2 : ℝ) ^ (d * L) * (cσ / cr) * Real.exp (ξ * S)

/-- The envelope cancels exactly against the original normalization.
No event restriction occurs in its definition or this identity. -/
theorem core_envelope_normalization (C : ℝ) (d L : ℕ) (cσ cr ξ S h : ℝ)
    (hcr : cr ≠ 0) :
    coreEnvelope C d L cσ cr ξ S * (cr * Real.exp (ξ * h)) =
      C * (2 : ℝ) ^ (d * L) * cσ * Real.exp (ξ * S + ξ * h) := by
  rw [coreEnvelope, Real.exp_add]
  field_simp

end PositiveQMetric.S14
