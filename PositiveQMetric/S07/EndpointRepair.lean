import PositiveQMetric.S07.Replacement
import PositiveQMetric.S04.PointMoments
import PositiveQMetric.S04.RandomCore
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!+# Fine-only endpoint radii for SV-07.10

Paper Lemma 7.3, (7.5), text lines 1583–1610. The radius below is the
literal least positive integer radius of a lattice box containing a free
site. It is determined by the fine labels alone. Finiteness, the bound on
the small-cluster event, and measurability are proved without a
probabilistic independence assumption. The enclosing-cluster Peierls series is proved here; its exponential
conversion is in `UpperComparison`. Random-box moments are bounded
without assuming independence between radius and edge costs.
-/

noncomputable section

open MeasureTheory Set Relation
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox convex_obox mem_obox_self)
open HigherDimLQGMetric.DGZ
open scoped ENNReal

namespace PositiveQMetric

/-- Finite exterior modification makes every bad cluster bounded. This
lemma chooses a bound only to establish existence; the endpoint radius
itself does not use the chosen bound. -/
theorem exists_smallClusters_of_finite_bad {d : ℕ} {O : Set (Zd d)}
    (hf : Oᶜ.Finite) : ∃ D : ℕ, SmallClusters O D := by
  obtain ⟨R, hR⟩ := exists_forall_withinInf_of_finite hf
  refine ⟨2 * R.natAbs, fun C hC => ⟨⟨R, fun z hz => hR z (hC.2.1 hz)⟩, ?_⟩⟩
  intro z hz z' hz' i
  have hzR := hR z (hC.2.1 hz) i
  have hz'R := hR z' (hC.2.1 hz') i
  simp only [Pi.zero_apply, sub_zero] at hzR hz'R
  have htri : |z i - z' i| ≤ |z i| + |z' i| := abs_sub _ _
  have hRabs : R ≤ (R.natAbs : ℤ) := Int.le_natAbs
  change |z i - z' i| ≤ ((2 * R.natAbs : ℕ) : ℤ)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Int.natCast_natAbs] at hRabs ⊢
  omega

/-- A free site exists in some finite box around every deterministic
endpoint, even before any small-cluster event is imposed. -/
theorem exists_free_box {d : ℕ} (hd : 2 ≤ d) {O : Set (Zd d)}
    (hf : Oᶜ.Finite) (v : Zd d) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ z : Zd d, FreeSite O z ∧ WithinInf (n : ℤ) z v := by
  obtain ⟨D, hD⟩ := exists_smallClusters_of_finite_bad hf
  obtain ⟨z, hnear, hz⟩ := holeLemma d hd O D hD v
  refine ⟨D + 1, by omega, z, hz, ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one] using hnear

/-- The fine-only repair radius: the least positive box radius meeting
the free component. There is no fallback value. -/
def fineRepairRadius {d : ℕ} (hd : 2 ≤ d) (O : Set (Zd d))
    (hf : Oᶜ.Finite) (v : Zd d) : ℕ := by
  classical
  exact Nat.find (exists_free_box hd hf v)

theorem fineRepairRadius_pos {d : ℕ} (hd : 2 ≤ d) (O : Set (Zd d))
    (hf : Oᶜ.Finite) (v : Zd d) : 1 ≤ fineRepairRadius hd O hf v := by
  classical
  exact (Nat.find_spec (exists_free_box hd hf v)).1

theorem fineRepairRadius_spec {d : ℕ} (hd : 2 ≤ d) (O : Set (Zd d))
    (hf : Oᶜ.Finite) (v : Zd d) :
    ∃ z : Zd d, FreeSite O z ∧ WithinInf (fineRepairRadius hd O hf v : ℤ) z v := by
  classical
  exact (Nat.find_spec (exists_free_box hd hf v)).2

/-- On the nice event, the nearest-free repair box has the required
polynomial radius. -/
theorem fineRepairRadius_le_of_smallClusters {d : ℕ} (hd : 2 ≤ d)
    {O : Set (Zd d)} (hf : Oᶜ.Finite) {D : ℕ}
    (hs : SmallClusters O D) (v : Zd d) :
    fineRepairRadius hd O hf v ≤ D + 1 := by
  classical
  obtain ⟨z, hnear, hz⟩ := holeLemma d hd O D hs v
  exact Nat.find_min' (exists_free_box hd hf v)
    ⟨by omega, z, hz, by simpa only [Nat.cast_add, Nat.cast_one] using hnear⟩

theorem fineRepairRadius_le_iff {d : ℕ} (hd : 2 ≤ d) (O : Set (Zd d))
    (hf : Oᶜ.Finite) (v : Zd d) (n : ℕ) :
    fineRepairRadius hd O hf v ≤ n ↔
      1 ≤ n ∧ ∃ z : Zd d, FreeSite O z ∧ WithinInf (n : ℤ) z v := by
  classical
  constructor
  · intro hn
    obtain ⟨z, hz, hnear⟩ := fineRepairRadius_spec hd O hf v
    exact ⟨(fineRepairRadius_pos hd O hf v).trans hn, z, hz,
      hnear.mono (by exact_mod_cast hn)⟩
  · exact Nat.find_min' (exists_free_box hd hf v)

/-- A connected set of nonfree sites lies in a single filled bad
cluster. This extracts the enclosing cluster, rather than replacing a
filled-hull tail by a tail for the cluster containing the endpoint. -/
theorem connected_nonfree_set_in_filled_cluster {d : ℕ} (hd : 2 ≤ d)
    {O : Set (Zd d)} {D : ℕ} (hs : SmallClusters O D)
    {S : Set (Zd d)} (hS : ConnIn S SAdj) (hne : S.Nonempty)
    (hnofree : ∀ z ∈ S, ¬ FreeSite O z) :
    ∃ C, IsClosedCluster O C ∧ S ⊆ filled C := by
  have hcov : ∀ z ∈ S, ∃ C, IsClosedCluster O C ∧ z ∈ filled C :=
    fun z hz => exists_mem_filled_of_not_freeSite (by omega) hs (hnofree z hz)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨C₀, ⟨hC₀, hxC₀⟩, hmax⟩ := Set.exists_max_image
    {C | IsClosedCluster O C ∧ x ∈ filled C} (fun C => (filled C).ncard)
    (finite_setOf_mem_filled hd hs x) (hcov x hx)
  refine ⟨C₀, hC₀, fun z hz => ?_⟩
  have hp := hS x hx z hz
  clear hz
  induction hp with
  | refl => exact hxC₀
  | @tail b c _ hbc ih =>
    obtain ⟨C', hC', hcC'⟩ := hcov c hbc.2.1
    by_cases hCC : C₀ = C'
    · rwa [hCC]
    rcases (closedCluster_subset_ext_or_encl hC₀ hC' hCC).2 with hext | hencl
    · rcases (closedCluster_subset_ext_or_encl hC' hC₀ (Ne.symm hCC)).2 with hext' | hencl'
      · exact absurd hbc.2.2 ((filled_disjoint_nonadj hd hC₀ hC' (hs C₀ hC₀).1
          (hs C' hC').1 hext hext').2 b ih c hcC')
      · have hsub : filled C₀ ⊆ filled C' :=
          filled_subset_of_subset_encl hd (hs C' hC').1 hencl'
        have hle : (filled C').ncard ≤ (filled C₀).ncard := hmax C' ⟨hC', hsub hxC₀⟩
        have heq : filled C₀ = filled C' :=
          Set.eq_of_subset_of_ncard_le hsub hle (finite_filled hd (hs C' hC').2)
        rwa [heq]
    · exact filled_subset_of_subset_encl hd (hs C₀ hC₀).1 hencl hcC'

/-- A large repair radius forces a genuinely large enclosing bad
cluster. Its filled hull contains both ends of the deterministic ray
segment of length `N`, so the bad cluster has diameter at least `N`.
The cluster need not contain the endpoint. -/
theorem large_repairRadius_forces_large_enclosing_cluster {d : ℕ} (hd : 2 ≤ d)
    {O : Set (Zd d)} (hf : Oᶜ.Finite) (v : Zd d) {N : ℕ} (hN : 1 ≤ N)
    (hlarge : N < fineRepairRadius hd O hf v) :
    ∃ C, IsClosedCluster O C ∧ v ∈ filled C ∧
      ∃ z ∈ C, ∃ z' ∈ C, ¬ WithinInf ((N - 1 : ℕ) : ℤ) z z' := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let S : Set (Zd d) := {z | ∃ t : ℕ, t ≤ N ∧ z = v + Pi.single i₀ (t : ℤ)}
  have hmem : ∀ t : ℕ, t ≤ N → v + Pi.single i₀ (t : ℤ) ∈ S :=
    fun t ht => ⟨t, ht, rfl⟩
  have hv : v ∈ S := ⟨0, Nat.zero_le _, by simp⟩
  have hconnv : ∀ z ∈ S, ReflTransGen (StepIn S SAdj) v z := by
    rintro z ⟨t, ht, rfl⟩
    exact ReflTransGen.mono (fun a b (hab : StepIn S LAdj a b) =>
      (⟨hab.1, hab.2.1, hab.2.2.sAdj⟩ : StepIn S SAdj a b)) _ _
      (reflTransGen_add_single_nat v i₀ t fun s hs => hmem s (by omega))
  have hconn : ConnIn S SAdj := fun z hz z' hz' =>
    (reflTransGen_sAdj_symm (hconnv z hz)).trans (hconnv z' hz')
  have hnofree : ∀ z ∈ S, ¬ FreeSite O z := by
    rintro z ⟨t, ht, rfl⟩ hz
    apply (not_le_of_gt hlarge) ((fineRepairRadius_le_iff hd O hf v N).mpr ?_)
    refine ⟨hN, _, hz, fun i => ?_⟩
    rw [add_single_apply, abs_le]
    split_ifs <;> constructor <;> omega
  obtain ⟨D, hs⟩ := exists_smallClusters_of_finite_bad hf
  obtain ⟨C, hC, hSC⟩ := connected_nonfree_set_in_filled_cluster hd hs hconn ⟨v, hv⟩ hnofree
  refine ⟨C, hC, hSC hv, ?_⟩
  by_contra hfar
  push Not at hfar
  have hdiam := withinInf_of_mem_filled hd hfar (hSC (hmem N le_rfl)) (hSC hv) i₀
  rw [add_single_apply_self, abs_le] at hdiam
  omega

/-- The enclosing cluster can be charged to its own least integer
diameter. It meets a deterministic box of that radius around the
endpoint. Summing the Peierls diameter bound over these radii is enough;
no independence between the radius and its labels is needed. -/
theorem large_repairRadius_diameter_witness {d : ℕ} (hd : 2 ≤ d)
    {O : Set (Zd d)} (hf : Oᶜ.Finite) (v : Zd d) {N : ℕ} (hN : 1 ≤ N)
    (hlarge : N < fineRepairRadius hd O hf v) :
    ∃ k : ℕ, N ≤ k ∧ ∃ C, IsClosedCluster O C ∧
      (∃ z ∈ C, WithinInf (k : ℤ) z v) ∧
      ∃ z ∈ C, ∃ z' ∈ C, ¬ WithinInf ((k - 1 : ℕ) : ℤ) z z' := by
  classical
  obtain ⟨C, hC, hvC, z, hz, z', hz', hfar⟩ :=
    large_repairRadius_forces_large_enclosing_cluster hd hf v hN hlarge
  obtain ⟨D, hs⟩ := exists_smallClusters_of_finite_bad hf
  have hex : ∃ k : ℕ, ∀ z ∈ C, ∀ z' ∈ C, WithinInf (k : ℤ) z z' :=
    ⟨D, (hs C hC).2⟩
  let k := Nat.find hex
  have hk : ∀ z ∈ C, ∀ z' ∈ C, WithinInf (k : ℤ) z z' := Nat.find_spec hex
  have hNk : N ≤ k := by
    by_contra h
    exact hfar ((hk z hz z' hz').mono (by exact_mod_cast (by omega : k ≤ N - 1)))
  have hminimal : ¬ ∀ z ∈ C, ∀ z' ∈ C, WithinInf ((k - 1 : ℕ) : ℤ) z z' :=
    Nat.find_min hex (by dsimp [k]; omega)
  push Not at hminimal
  exact ⟨k, hNk, C, hC,
    ⟨z, hz, (withinInf_of_mem_filled_of_mem hd hk hvC hz).symm⟩, hminimal⟩

/-- The exact Peierls-series tail bound for the fine-only repair radius.
Its hypotheses are the library's finite-range product bound and fixed
marginal threshold, before any cutoffs or endpoints are chosen. -/
theorem fineRepairRadius_tail_series {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (closed : Zd d → Set Ω) (hf : ∀ ω, {z | ω ∈ closed z}.Finite)
    {range : ℕ} {ε θ : ℝ≥0∞}
    (hε : ∀ z, P (closed z) ≤ ε) (hind : ProductBound P closed range)
    (hθ1 : θ ≤ 1) (hεθ : ε ≤ θ ^ ((range + 1) ^ d))
    (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹) (v : Zd d) {N : ℕ} (hN : 1 ≤ N) :
    P {ω | N < fineRepairRadius hd {z | ω ∉ closed z}
      (by simpa only [compl_ofPred, not_not] using hf ω) v} ≤
      ∑' k : ℕ, if N ≤ k then
        (2 * (k : ℝ≥0∞) + 1) ^ d * (2⁻¹ : ℝ≥0∞) ^ ((k - 1) / 2) else 0 := by
  let E : ℕ → Set Ω := fun k => {ω | N ≤ k ∧
    ∃ C, IsClosedCluster {z | ω ∉ closed z} C ∧
      (∃ z ∈ C, WithinInf (k : ℤ) z v) ∧
      ∃ z ∈ C, ∃ z' ∈ C, ¬ WithinInf ((k - 1 : ℕ) : ℤ) z z'}
  have hsub : {ω | N < fineRepairRadius hd {z | ω ∉ closed z}
      (by simpa only [compl_ofPred, not_not] using hf ω) v} ⊆ ⋃ k, E k := by
    intro ω hω
    obtain ⟨k, hk, hC⟩ := large_repairRadius_diameter_witness hd
      (by simpa only [compl_ofPred, not_not] using hf ω) v hN hω
    exact mem_iUnion.mpr ⟨k, hk, hC⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le E).trans ?_)
  apply ENNReal.tsum_le_tsum
  intro k
  by_cases hk : N ≤ k
  · simp only [ite_eq_left hk]
    exact (measure_mono (show E k ⊆ {ω |
      ∃ C, IsClosedCluster {z | ω ∉ closed z} C ∧
        (∃ z ∈ C, WithinInf (k : ℤ) z v) ∧
        ∃ z ∈ C, ∃ z' ∈ C, ¬ WithinInf ((k - 1 : ℕ) : ℤ) z z'}
      from fun _ h => h.2)).trans
      (diameterBound d P closed range ε θ hε hind hθ1 hεθ hθ v k (k - 1))
  · have hEk : E k = ∅ := by ext ω; simp only [E, hk, false_and, mem_ofPred_eq, mem_empty_iff_false]
    simp only [hEk, measure_empty, ite_eq_right hk, le_refl]

/-- Connectivity in a countable lattice is a measurable event. The
proof uses the pinned library's finite-list characterization of the
reflexive transitive closure. -/
theorem measurableSet_reflTransGen_of_countable
    {Ω α : Type*} [MeasurableSpace Ω] [Countable α]
    {r : Ω → α → α → Prop}
    (hr : ∀ a b, MeasurableSet {ω | r ω a b}) (a b : α) :
    MeasurableSet {ω | ReflTransGen (r ω) a b} := by
  classical
  have hchain : ∀ l : List α, MeasurableSet {ω | l.IsChain (r ω)} := by
    intro l
    induction l with
    | nil => simp only [List.isChain_nil, ofPred_true]; exact MeasurableSet.univ
    | cons x l ih =>
      cases l with
      | nil => simp only [List.isChain_singleton, ofPred_true]; exact MeasurableSet.univ
      | cons y l =>
        simpa only [List.isChain_cons_cons, ofPred_and] using (hr x y).inter ih
  have heq : {ω | ReflTransGen (r ω) a b} =
      {ω | ∃ l : List α, (a :: l).IsChain (r ω) ∧
        (a :: l).getLast (List.cons_ne_nil _ _) = b} := by
    ext ω
    constructor
    · exact List.exists_isChain_cons_of_relationReflTransGen
    · rintro ⟨l, hch, hlast⟩
      exact List.relationReflTransGen_of_exists_isChain_cons l hch hlast
  rw [heq]
  simp only [ofPred_exists, ofPred_and]
  exact MeasurableSet.iUnion fun l => (hchain (a :: l)).inter (MeasurableSet.const _)

/-- The free-site event is measurable with respect to the labels. In
particular it is fine measurable when the labels are fine measurable. -/
theorem measurableSet_freeSite {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {O : Ω → Set (Zd d)}
    (hO : ∀ z, MeasurableSet {ω | z ∈ O ω})
    (hf : ∀ ω, (O ω)ᶜ.Finite) (v : Zd d) :
    MeasurableSet {ω | FreeSite (O ω) v} := by
  have hreach : ∀ u w, MeasurableSet {ω | ReflTransGen (StepIn (O ω) LAdj) u w} := by
    intro u w
    apply measurableSet_reflTransGen_of_countable
    intro z z'
    exact (hO z).inter ((hO z').inter (MeasurableSet.const _))
  have heq : {ω | FreeSite (O ω) v} = {ω | v ∈ infCluster (O ω)} := by
    ext ω
    obtain ⟨R, hR⟩ := exists_forall_withinInf_of_finite (hf ω)
    obtain ⟨D, hD⟩ := exists_smallClusters_of_finite_bad (hf ω)
    exact Iff.symm (Set.ext_iff.mp (infCluster_eq_freeSite hd hR hD) v)
  rw [heq]
  change MeasurableSet {ω | v ∈ O ω ∧ ∀ R : ℤ, ∃ w,
    ¬ WithinInf R w 0 ∧ ReflTransGen (StepIn (O ω) LAdj) v w}
  have hmeas := (hO v).inter (MeasurableSet.iInter fun R : ℤ =>
    MeasurableSet.iUnion fun w : Zd d =>
      (MeasurableSet.const (¬ WithinInf R w 0)).inter (hreach v w))
  convert hmeas using 1
  ext ω
  simp only [mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq]

/-- Measurability of the literal minimum radius, in the sigma-algebra of
the fine labels. No radius/edge independence is imposed. -/
theorem measurable_fineRepairRadius {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {O : Ω → Set (Zd d)}
    (hO : ∀ z, MeasurableSet {ω | z ∈ O ω})
    (hf : ∀ ω, (O ω)ᶜ.Finite) (v : Zd d) :
    Measurable (fun ω => fineRepairRadius hd (O ω) (hf ω) v) := by
  apply measurable_of_Iic
  intro n
  have heq : (fun ω => fineRepairRadius hd (O ω) (hf ω) v) ⁻¹' Iic n =
      {ω | 1 ≤ n ∧ ∃ z : Zd d, FreeSite (O ω) z ∧ WithinInf (n : ℤ) z v} := by
    ext ω
    exact fineRepairRadius_le_iff hd (O ω) (hf ω) v n
  rw [heq]
  simp only [ofPred_and, ofPred_exists]
  exact (MeasurableSet.const _).inter (MeasurableSet.iUnion fun z =>
    (measurableSet_freeSite hd hO hf z).inter (MeasurableSet.const _))

/-- A conservative fine-only repair mass: all fine edge costs in the
box, multiplied by the number of vertices. The additional polynomial
factor is harmless for an exponentially tailed radius and avoids any
measurable choice of a repair path. -/
def fineBoxEdgeMass {d : ℕ} (ξ : ℝ) (F : Space d → ℝ) (r : ℝ)
    (v : Zd d) (t : ℕ) : ℝ :=
  by
    classical
    exact ((boxF v t).card : ℝ) *
      ∑ z ∈ boxF v t, ∑ z' ∈ boxF v t, if LAdj z z' then
        lfppDistOn ξ F (obox (latPt r z) (2 * r)) (latPt r z) (latPt r z') else 0

theorem fineBoxEdgeMass_nonneg {d : ℕ} (ξ : ℝ) (F : Space d → ℝ)
    (r : ℝ) (v : Zd d) (t : ℕ) : 0 ≤ fineBoxEdgeMass ξ F r v t := by
  classical
  unfold fineBoxEdgeMass
  apply mul_nonneg (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro z hz
  apply Finset.sum_nonneg
  intro z' hz'
  split_ifs
  · exact lfppDistOn_nonneg _ _ _ _ _
  · exact le_rfl

/-- Every site in the repair box can be joined to the endpoint with
cost at most the literal fine-only box mass. All real distances used in
the proof have explicitly joined endpoints in convex open cubes. -/
theorem fine_distance_le_boxEdgeMass {d : ℕ} {ξ r : ℝ} (hr : 0 < r)
    {F : Space d → ℝ} (hF : Continuous F) (v : Zd d) (t : ℕ)
    {w : Zd d} (hw : WithinInf (t : ℤ) w v) :
    lfppDistOn ξ F (obox (latPt r v) (((t : ℝ) + 3) * r))
      (latPt r v) (latPt r w) ≤ fineBoxEdgeMass ξ F r v t := by
  classical
  let S : Set (Zd d) := {z | WithinInf (t : ℤ) z v}
  have hvS : v ∈ S := withinInf_refl (by positivity) _
  have hp : ReflTransGen (StepIn S LAdj) v w := by
    apply reflTransGen_of_forall_between (S := S)
    intro z hz i
    have hi := hz i
    have hw' := hw i
    rw [abs_le] at hw' ⊢
    rcases le_total (v i) (w i) with h | h
    · rw [min_eq_left h, max_eq_right h] at hi
      constructor <;> omega
    · rw [min_eq_right h, max_eq_left h] at hi
      constructor <;> omega
  obtain ⟨l, hnd, hch, hlh, hll, hlS⟩ :=
    HigherDimLFPP.DGZ.exists_nodup_isChain_of_reflTransGen hvS hp
  let V := obox (latPt r v) (((t : ℝ) + 3) * r)
  let b : ℝ := ∑ z ∈ boxF v t, ∑ z' ∈ boxF v t, if LAdj z z' then
    lfppDistOn ξ F (obox (latPt r z) (2 * r)) (latPt r z) (latPt r z') else 0
  have hb : 0 ≤ b := by
    apply Finset.sum_nonneg
    intro z _
    apply Finset.sum_nonneg
    intro z' _
    split_ifs
    · exact lfppDistOn_nonneg _ _ _ _ _
    · exact le_rfl
  have hbuffer : ∀ z ∈ S, obox (latPt r z) (2 * r) ⊆ V := by
    intro z hz x hx i
    have h1 := abs_latPt_sub_le_of_withinInf hr.le hz i
    have h2 := hx i
    have h3 := abs_sub_le (x i) (latPt r z i) (latPt r v i)
    push_cast at h1
    dsimp [V]
    nlinarith
  have hSV : ∀ z ∈ S, latPt r z ∈ V :=
    fun z hz => hbuffer z hz (mem_obox_self _ (by positivity))
  have hstep : ∀ z ∈ S, ∀ z' ∈ S, LAdj z z' →
      lfppDistOn ξ F V (latPt r z) (latPt r z') ≤ b := by
    intro z hz z' hz' hzz'
    have hz'in : latPt r z' ∈ obox (latPt r z) (2 * r) := by
      intro i
      have hh := abs_latPt_sub_le_of_withinInf hr.le (LAdj.withinInf hzz').symm i
      push_cast at hh
      linarith
    refine (lfppDistOn_mono (hbuffer z hz)
      (PcwJoined.of_convex (convex_obox _ _) (mem_obox_self _ (by positivity)) hz'in)).trans ?_
    have hterm : (if LAdj z z' then
        lfppDistOn ξ F (obox (latPt r z) (2 * r)) (latPt r z) (latPt r z') else 0) ≤ b := by
      apply (Finset.single_le_sum (s := boxF v t) (f := fun y => if LAdj z y then
        lfppDistOn ξ F (obox (latPt r z) (2 * r)) (latPt r z) (latPt r y) else 0)
        (fun y hy => by split_ifs; exact lfppDistOn_nonneg _ _ _ _ _; exact le_rfl)
        (mem_boxF.mpr hz')).trans
      dsimp [b]
      apply Finset.single_le_sum (a := z)
      · intro y hy
        apply Finset.sum_nonneg
        intro y' hy'
        split_ifs
        · exact lfppDistOn_nonneg _ _ _ _ _
        · exact le_rfl
      · exact mem_boxF.mpr hz
    simpa only [ite_eq_left hzz'] using hterm
  have hchain := lfppDistOn_le_mul_of_isChain hF (convex_obox _ _) hSV hstep
    l v w hch hlh hll hlS
  have hlen : l.length ≤ (boxF v t).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card (fun z hz => mem_boxF.mpr (hlS z (List.mem_toFinset.mp hz)))
  exact hchain.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Nat.sub_le l.length 1).trans hlen) hb)

/-- The deterministic box mass is measurable in the continuous fine
field; the radius parameter here is deterministic. -/
theorem measurable_fineBoxEdgeMass {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ξ r : ℝ) (F : Ω → C(Space d, ℝ)) (hF : Measurable F) (v : Zd d) (t : ℕ) :
    Measurable (fun ω => fineBoxEdgeMass ξ (F ω) r v t) := by
  classical
  unfold fineBoxEdgeMass
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro z hz
  apply Finset.measurable_sum
  intro z' hz'
  by_cases hzz' : LAdj z z'
  · simp only [ite_eq_left hzz']
    exact (measurable_lfppDistOn_continuousMap
      (HigherDimLFPP.DGZ.isOpen_obox _ _) ξ (latPt r z) (latPt r z')).comp hF
  · simp only [ite_eq_right hzz']
    exact measurable_const

/-- The small-order moment of the fine box mass grows only
polynomially in its radius. The premise is precisely the individual
fine-edge moment estimate supplied by SV-07.7. -/
theorem fineBoxEdgeMass_lintegral_rpow_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ r : ℝ) (F : Ω → C(Space d, ℝ)) (hF : Measurable F)
    (v : Zd d) (t : ℕ) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) {H : ℝ≥0∞}
    (hedge : ∀ z z' : Zd d, LAdj z z' →
      (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (F ω)
        (obox (latPt r z) (2 * r)) (latPt r z) (latPt r z')) ^ u ∂P) ≤ H) :
    (∫⁻ ω, ENNReal.ofReal (fineBoxEdgeMass ξ (F ω) r v t) ^ u ∂P) ≤
      ((boxF v t).card : ℝ≥0∞) ^ u * ((boxF v t).card : ℝ≥0∞) ^ 2 * H := by
  classical
  let E : Zd d → Zd d → Ω → ℝ≥0∞ := fun z z' ω => if LAdj z z' then
    ENNReal.ofReal (lfppDistOn ξ (F ω) (obox (latPt r z) (2 * r))
      (latPt r z) (latPt r z')) else 0
  have hE : ∀ z z', Measurable (E z z') := by
    intro z z'
    by_cases hz : LAdj z z'
    · simpa only [E, ite_eq_left hz, Function.comp_def] using
        ((measurable_lfppDistOn_continuousMap
          (HigherDimLFPP.DGZ.isOpen_obox (latPt r z) (2 * r))
          ξ (latPt r z) (latPt r z')).comp hF).ennreal_ofReal
    · simpa only [E, ite_eq_right hz] using (measurable_const : Measurable (fun _ : Ω => (0 : ℝ≥0∞)))
  have hEnonneg : ∀ (z z' : Zd d) (ω : Ω), 0 ≤
      (if LAdj z z' then lfppDistOn ξ (F ω) (obox (latPt r z) (2 * r))
        (latPt r z) (latPt r z') else 0) := by
    intro z z' ω
    split_ifs
    · exact lfppDistOn_nonneg _ _ _ _ _
    · exact le_rfl
  have heq : ∀ ω, ENNReal.ofReal (fineBoxEdgeMass ξ (F ω) r v t) =
      ((boxF v t).card : ℝ≥0∞) * ∑ z ∈ boxF v t, ∑ z' ∈ boxF v t, E z z' ω := by
    intro ω
    unfold fineBoxEdgeMass
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg (fun z hz => Finset.sum_nonneg fun z' hz' => hEnonneg z z' ω)]
    apply Finset.sum_congr rfl
    intro z hz
    rw [ENNReal.ofReal_sum_of_nonneg (fun z' hz' => hEnonneg z z' ω)]
    apply Finset.sum_congr rfl
    intro z' hz'
    by_cases hzz' : LAdj z z' <;> simp only [E, hzz', ite_true, ite_false, ENNReal.ofReal_zero]
  have hsum : Measurable (fun ω => ∑ z ∈ boxF v t, ∑ z' ∈ boxF v t, E z z' ω) :=
    Finset.measurable_sum _ fun z hz => Finset.measurable_sum _ fun z' hz' => hE z z'
  simp_rw [heq, ENNReal.mul_rpow_of_nonneg _ _ hu.le]
  rw [lintegral_const_mul _ (hsum.pow_const u)]
  have hbound : (∫⁻ ω, (∑ z ∈ boxF v t, ∑ z' ∈ boxF v t, E z z' ω) ^ u ∂P) ≤
      ∑ z ∈ boxF v t, ∑ z' ∈ boxF v t, H := by
    refine (lintegral_finsetSum_rpow_le P (boxF v t)
      (fun z hz => (Finset.measurable_sum _ fun z' hz' => hE z z').aemeasurable) hu hu1).trans ?_
    apply Finset.sum_le_sum
    intro z hz
    refine (lintegral_finsetSum_rpow_le P (boxF v t)
      (fun z' hz' => (hE z z').aemeasurable) hu hu1).trans ?_
    apply Finset.sum_le_sum
    intro z' hz'
    by_cases hzz' : LAdj z z'
    · simpa only [E, ite_eq_left hzz'] using hedge z z' hzz'
    · simp only [E, ite_eq_right hzz', ENNReal.zero_rpow_of_pos hu, lintegral_zero, zero_le]
  refine (mul_le_mul_of_nonneg_left hbound zero_le).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- The fine repair mass at the least fine-label radius. Both ingredients
are functions of the fine field and fine labels alone. -/
def fineRepairMass {d : ℕ} {Ω : Type*} (hd : 2 ≤ d) (ξ r : ℝ)
    (F : Ω → C(Space d, ℝ)) (Good : Ω → Set (Zd d))
    (hf : ∀ ω, (Good ω)ᶜ.Finite) (v : Zd d) (ω : Ω) : ℝ :=
  fineBoxEdgeMass ξ (F ω) r v (fineRepairRadius hd (Good ω) (hf ω) v)

theorem fineRepairMass_nonneg {d : ℕ} {Ω : Type*} (hd : 2 ≤ d) (ξ r : ℝ)
    (F : Ω → C(Space d, ℝ)) (Good : Ω → Set (Zd d))
    (hf : ∀ ω, (Good ω)ᶜ.Finite) (v : Zd d) (ω : Ω) :
    0 ≤ fineRepairMass hd ξ r F Good hf v ω :=
  fineBoxEdgeMass_nonneg _ _ _ _ _

/-- The constructed repair mass is measurable in any sigma-algebra for
which its fine field and labels are measurable. -/
theorem measurable_fineRepairMass {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hd : 2 ≤ d) (ξ r : ℝ) (F : Ω → C(Space d, ℝ)) (hF : Measurable F)
    (Good : Ω → Set (Zd d)) (hGood : ∀ z, MeasurableSet {ω | z ∈ Good ω})
    (hf : ∀ ω, (Good ω)ᶜ.Finite) (v : Zd d) :
    Measurable (fineRepairMass hd ξ r F Good hf v) := by
  have hm : Measurable (fun p : Ω × ℕ => fineBoxEdgeMass ξ (F p.1) r v p.2) :=
    measurable_from_prod_countable_left (f := fun p : Ω × ℕ =>
      fineBoxEdgeMass ξ (F p.1) r v p.2) fun t => measurable_fineBoxEdgeMass ξ r F hF v t
  have hp : Measurable (fun ω : Ω => (ω, fineRepairRadius hd (Good ω) (hf ω) v)) :=
    measurable_id.prodMk (measurable_fineRepairRadius hd hGood hf v)
  have heq : fineRepairMass hd ξ r F Good hf v =
      (fun p : Ω × ℕ => fineBoxEdgeMass ξ (F p.1) r v p.2) ∘
        (fun ω : Ω => (ω, fineRepairRadius hd (Good ω) (hf ω) v)) := by
    funext ω
    rfl
  rw [heq]
  exact hm.comp hp

/-- The actual random-box mass obeys the Cauchy–Schwarz radius sum.
The radius may be fully dependent on every fine edge cost. -/
theorem fineRepairMass_lintegral_le_radius_sum {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (hd : 2 ≤ d) (ξ r : ℝ)
    (F : Ω → C(Space d, ℝ)) (hF : Measurable F)
    (Good : Ω → Set (Zd d)) (hGood : ∀ z, MeasurableSet {ω | z ∈ Good ω})
    (hf : ∀ ω, (Good ω)ᶜ.Finite) (v : Zd d)
    {p : ℝ} (hp : 0 < p) (hp2 : 2 * p ≤ 1) {H : ℝ≥0∞}
    (hedge : ∀ z z' : Zd d, LAdj z z' →
      (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (F ω)
        (obox (latPt r z) (2 * r)) (latPt r z) (latPt r z')) ^ (2 * p) ∂P) ≤ H) :
    (∫⁻ ω, ENNReal.ofReal (fineRepairMass hd ξ r F Good hf v ω) ^ p ∂P) ≤
      ∑' t : ℕ,
        (P {ω | fineRepairRadius hd (Good ω) (hf ω) v = t}) ^ (1 / 2 : ℝ) *
          (((boxF v t).card : ℝ≥0∞) ^ (2 * p) * ((boxF v t).card : ℝ≥0∞) ^ 2 * H) ^ (1 / 2 : ℝ) := by
  have hcs := lintegral_selected_rpow_le_cauchySchwarz_sum P
    (Z := fun t ω => ENNReal.ofReal (fineBoxEdgeMass ξ (F ω) r v t))
    (measurable_fineRepairRadius hd hGood hf v)
    (fun t => (measurable_fineBoxEdgeMass ξ r F hF v t).ennreal_ofReal.aemeasurable) p
  change (∫⁻ ω, ENNReal.ofReal (fineRepairMass hd ξ r F Good hf v ω) ^ p ∂P) ≤ _ at hcs
  refine hcs.trans (ENNReal.tsum_le_tsum fun t => ?_)
  apply mul_le_mul_of_nonneg_left _ zero_le
  exact ENNReal.rpow_le_rpow
    (fineBoxEdgeMass_lintegral_rpow_le P ξ r F hF v t (by positivity) hp2 hedge) (by norm_num)

/-- Fine-selected free sites admit a full-field repair estimate with
the coarse field centered on the original deterministic endpoint.
On the small-cluster event the coarse inspection cube is deterministic. -/
theorem full_endpoint_repair_of_smallClusters {d : ℕ} (hd : 2 ≤ d)
    {ξ r h : ℝ} (hξ : 0 ≤ ξ) (hr : 0 < r)
    {F G : Space d → ℝ} (hF : Continuous F) (hG : Continuous G)
    {Good : Set (Zd d)} (hf : Goodᶜ.Finite) {D : ℕ} (hs : SmallClusters Good D)
    (v : Zd d) {V : Set (Space d)}
    (hbuffer : obox (latPt r v) (((D : ℝ) + 4) * r) ⊆ V)
    (hcoarse : ∀ z ∈ obox (latPt r v) (((D : ℝ) + 4) * r), G z ≤ h) :
    ∃ w : Zd d, FreeSite Good w ∧
      WithinInf (fineRepairRadius hd Good hf v : ℤ) w v ∧
      lfppDistOn ξ (fun z => F z + G z) V (latPt r v) (latPt r w) ≤
        fineBoxEdgeMass ξ F r v (fineRepairRadius hd Good hf v) * Real.exp (ξ * h) := by
  obtain ⟨w, hw, hnear⟩ := fineRepairRadius_spec hd Good hf v
  let T := fineRepairRadius hd Good hf v
  have hT : T ≤ D + 1 := fineRepairRadius_le_of_smallClusters hd hf hs v
  let U := obox (latPt r v) (((T : ℝ) + 3) * r)
  have hU : U ⊆ obox (latPt r v) (((D : ℝ) + 4) * r) := by
    intro z hz i
    have hT' : (T : ℝ) ≤ D + 1 := by exact_mod_cast hT
    exact (hz i).trans_le (by nlinarith)
  have hwU : latPt r w ∈ U := by
    intro i
    have hh := abs_latPt_sub_le_of_withinInf hr.le hnear i
    push_cast at hh
    dsimp [U]
    nlinarith
  have hjoin : PcwJoined U (latPt r v) (latPt r w) :=
    PcwJoined.of_convex (convex_obox _ _) (mem_obox_self _ (by positivity)) hwU
  have hcmp := lfppDistOn_le_mul_of_exp_le (ζ := ξ) (V := U)
    (x := latPt r v) (y := latPt r w) (hF.add hG) hF (Real.exp_pos (ξ * h)).le
    (fun z hz => by
      change Real.exp (ξ * (F z + G z)) ≤ _
      rw [mul_add, Real.exp_add]
      exact (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hcoarse z (hU hz)) hξ))
        (Real.exp_pos (ξ * F z)).le).trans_eq (mul_comm _ _))
  refine ⟨w, hw, hnear, ?_⟩
  calc
    lfppDistOn ξ (fun z => F z + G z) V (latPt r v) (latPt r w)
        ≤ lfppDistOn ξ (fun z => F z + G z) U (latPt r v) (latPt r w) :=
      lfppDistOn_mono (hU.trans hbuffer) hjoin
    _ ≤ Real.exp (ξ * h) * lfppDistOn ξ F U (latPt r v) (latPt r w) := hcmp
    _ ≤ Real.exp (ξ * h) * fineBoxEdgeMass ξ F r v T :=
      mul_le_mul_of_nonneg_left (fine_distance_le_boxEdgeMass hr hF v T hnear) (Real.exp_pos _).le
    _ = _ := mul_comm _ _

end PositiveQMetric

#print axioms PositiveQMetric.fineRepairRadius_le_of_smallClusters
#print axioms PositiveQMetric.large_repairRadius_diameter_witness
#print axioms PositiveQMetric.fineRepairRadius_tail_series
#print axioms PositiveQMetric.measurable_fineRepairRadius
#print axioms PositiveQMetric.fine_distance_le_boxEdgeMass
#print axioms PositiveQMetric.fineBoxEdgeMass_lintegral_rpow_le
#print axioms PositiveQMetric.measurable_fineRepairMass
#print axioms PositiveQMetric.fineRepairMass_lintegral_le_radius_sum
#print axioms PositiveQMetric.full_endpoint_repair_of_smallClusters
