import LocalMeasureNonexistence.Root.LocEvent

/-!
# Packet ROOTMASS: the punctured-ball mass identity (22) of LM for the rooted field

LM: `source/higher-dimensional-local-measure-nonexistence.txt` §5.1, l. 453–486 (the comparison of
`µ = m^{ℝ^d}_{G_z}` and `µ̃ = m^{ℝ^d∖{z}}_{G_z|}` on Boolean pieces, l. 462–465, and (22), l. 466–482). Graph nodes
`LM:eq22#pieces` (contract `lm.eq22#pieces` v1) and `LM:eq22` (contract `lm.eq22` v1), both under contract GCR C6 of
`planning/PACKETS-LM.md` §5.2 (route R′: `G_z ↦ rootField Q z` on `hatP d`; the domain `ℝ^d∖{z}` narrowed to `B(z,r)∖{z}`,
`GCR-LM-1` l. 434–454).

Early start (rule D-6 of CR28): the predecessor ROOTLAW has not landed, so the rooted statements are proved in the form
`_of`, whose hypothesis `hROOT` is exactly the probe statement of ROOTLAW's `isAdmissible_rootField`
(`planning/drafts/PLAN-LM/Probe.lean` l. 421–423). When ROOTLAW lands, the headline is
`ae_rooted_mass_eq_of isAdmissible_rootField hd Q m hm hloc z r hr`. The `_of` helpers close nothing.

The engine (`ae_piece_eq_of_isAdmissible`, `ae_open_mass_eq_of_isAdmissible`) is stated for any probability space, any
field `G : Ω → 𝒟'(ℝ^d)` and any domain `U` on which `G|_U` is admissible.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace LocalMeasureNonexistence.Root

variable {d : ℕ}

/-- For `S ⊆ V ≤ U`, the image of `{x : V | ↑x ∈ S}` under the inclusion `V ↪ U` is `{y : U | ↑y ∈ S}`. -/
theorem image_incl_preimage_val {U V : TopologicalSpace.Opens (Rd d)} (hVU : V ≤ U) {S : Set (Rd d)}
    (hS : S ⊆ V) :
    (fun x : V => (⟨x.1, hVU x.2⟩ : U)) '' (Subtype.val ⁻¹' S) = Subtype.val ⁻¹' S := by
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨x, hx, hxy⟩
    simp only [Subtype.mk.injEq] at hxy
    subst hxy
    exact hx
  · intro h
    exact ⟨⟨y, hS h⟩, h, rfl⟩

/-- A Boolean piece lies in its first ball. -/
theorem pieceSet_subset_ratBallD (i j : ℕ) (s : Finset (ℕ × ℕ)) :
    pieceSet d i j s ⊆ ((ratBallD d i j).1 : Set (Rd d)) := by
  unfold pieceSet
  exact sdiff_subset

/-- **Pieces, any admissible domain** (the mechanism of `LM:eq22#pieces`, LM l. 462–465): if `G|_U` is admissible on the
domain `U`, then almost surely, on `{G ∈ E}`, `m^{ℝ^d}_G` and `m^U_{G|_U}` agree on every Boolean piece of rational balls
whose first ball lies in `U` (locality (2) on the countably many balls `B_{ij} ≤ U`, plus the defining identity of `E`). -/
theorem ae_piece_eq_of_isAdmissible (hd : 2 ≤ d) (m : Assignment d) (hloc : IsLocal hd m)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (G : Ω → DistRd d) (U : Domain d)
    (hadm : IsAdmissible hd U.1 P (fun ω => restrictTo U.1 (G ω))) :
    ∀ᵐ ω ∂P, G ω ∈ locEvent m → ∀ (i j : ℕ) (s : Finset (ℕ × ℕ)), (ratBallD d i j).1 ≤ U.1 →
      m (univD d) (restrictTo (univD d).1 (G ω)) (Subtype.val ⁻¹' pieceSet d i j s) =
        m U (restrictTo U.1 (G ω)) (Subtype.val ⁻¹' pieceSet d i j s) := by
  have key : ∀ k : ℕ × ℕ, ∀ᵐ ω ∂P, ∀ hle : (ratBallD d k.1 k.2).1 ≤ U.1, ∀ s : Finset (ℕ × ℕ),
      m U (restrictTo U.1 (G ω)) (Subtype.val ⁻¹' pieceSet d k.1 k.2 s) =
        m (ratBallD d k.1 k.2) (restrictTo (ratBallD d k.1 k.2).1 (G ω))
          (Subtype.val ⁻¹' pieceSet d k.1 k.2 s) := by
    intro k
    by_cases hk : (ratBallD d k.1 k.2).1 ≤ U.1
    · filter_upwards [hloc U P (fun ω => restrictTo U.1 (G ω)) hadm (ratBallD d k.1 k.2) hk] with ω hω _ s
      have h1 := hω (Subtype.val ⁻¹' pieceSet d k.1 k.2 s)
        (measurable_subtype_coe (measurableSet_pieceSet k.1 k.2 s))
      rwa [image_incl_preimage_val hk (pieceSet_subset_ratBallD k.1 k.2 s), restrictOn_restrictTo] at h1
    · exact Eventually.of_forall fun ω hle => absurd hle hk
  filter_upwards [ae_all_iff.2 key] with ω hω hE i j s hle
  simp only [locEvent, mem_ofPred_eq] at hE
  rw [hE i j s]
  exact (hω (i, j) hle s).symm

/-- **Open sets, any admissible domain** (the mechanism of `LM:eq22`, LM l. 466–482): if `G|_U` is admissible on the
domain `U`, then almost surely, on `{G ∈ E}`, `m^{ℝ^d}_G(O) = m^U_{G|_U}(O)` for every open `O ⊆ U` (one null set for all
`O`). Proof as in the note: the rational balls inside `O` cover `O` (ADM `exists_ratBall_cover`), their disjointization
`disjointed` consists of Boolean pieces `pieceSet` (or empty sets), and countable additivity (`measure_iUnion`) on both
sides; no σ-finiteness and no uniqueness of extension is used. -/
theorem ae_open_mass_eq_of_isAdmissible (hd : 2 ≤ d) (m : Assignment d) (hloc : IsLocal hd m)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (G : Ω → DistRd d) (U : Domain d)
    (hadm : IsAdmissible hd U.1 P (fun ω => restrictTo U.1 (G ω))) :
    ∀ᵐ ω ∂P, G ω ∈ locEvent m → ∀ O : Set (Rd d), IsOpen O → O ⊆ U.1 →
      m (univD d) (restrictTo (univD d).1 (G ω)) (Subtype.val ⁻¹' O) =
        m U (restrictTo U.1 (G ω)) (Subtype.val ⁻¹' O) := by
  classical
  filter_upwards [ae_piece_eq_of_isAdmissible hd m hloc P G U hadm] with ω hω hE O hO hOU
  -- the `n`-th rational ball, kept if it lies in `O`
  set R : ℕ → Set (Rd d) := fun n => ((ratBallD d (Nat.unpair n).1 (Nat.unpair n).2).1 : Set (Rd d)) with hR
  set B : ℕ → Set (Rd d) := fun n => if R n ⊆ O then R n else ∅ with hB
  set s : ℕ → Finset (ℕ × ℕ) := fun n => ((Finset.range n).filter fun k => R k ⊆ O).image Nat.unpair with hs
  have hBm : ∀ n, MeasurableSet (B n) := by
    intro n
    simp only [hB]
    split_ifs
    · exact (TopologicalSpace.Opens.isOpen _).measurableSet
    · exact MeasurableSet.empty
  have hpiece : ∀ n, R n ⊆ O → disjointed B n = pieceSet d (Nat.unpair n).1 (Nat.unpair n).2 (s n) := by
    intro n hn
    ext x
    rw [disjointed_eq_inter_compl]
    simp only [hB, hs, ite_eq_left hn, pieceSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      Set.mem_sdiff, Set.mem_iUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range, exists_prop,
      not_exists, not_and]
    constructor
    · rintro ⟨hx, hj⟩
      refine ⟨hx, ?_⟩
      rintro k ⟨a, ⟨han, hca⟩, rfl⟩ hxk
      refine hj a han ?_
      rw [ite_eq_left hca]
      exact hxk
    · rintro ⟨hx, hk⟩
      refine ⟨hx, fun a han hxa => ?_⟩
      by_cases hca : R a ⊆ O
      · rw [ite_eq_left hca] at hxa
        exact hk _ ⟨a, ⟨han, hca⟩, rfl⟩ hxa
      · rw [ite_eq_right hca] at hxa
        exact hxa
  have hunion : O = ⋃ n, disjointed B n := by
    rw [iUnion_disjointed]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, j, -, hxB, hBO, -⟩ := Adm.exists_ratBall_cover hd hadm (hOU hx) hO hx
      refine mem_iUnion.2 ⟨Nat.pair i j, ?_⟩
      have hRn : R (Nat.pair i j) = ((ratBallD d i j).1 : Set (Rd d)) := by simp only [hR, Nat.unpair_pair]
      simp only [hB]
      rw [ite_eq_left (hRn ▸ hBO), hRn]
      exact hxB
    · refine iUnion_subset fun n => ?_
      simp only [hB]
      split_ifs with h
      · exact h
      · exact empty_subset _
  have heach : ∀ n, m (univD d) (restrictTo (univD d).1 (G ω)) (Subtype.val ⁻¹' disjointed B n) =
      m U (restrictTo U.1 (G ω)) (Subtype.val ⁻¹' disjointed B n) := by
    intro n
    by_cases hn : R n ⊆ O
    · rw [hpiece n hn]
      exact hω hE _ _ _ (fun x hx => hOU (hn hx))
    · have h0 : disjointed B n = ∅ :=
        subset_empty_iff.1 ((disjointed_subset B n).trans (by simp only [hB, ite_eq_right hn]; exact Subset.rfl))
      simp only [h0, preimage_empty, measure_empty]
  have hdisj : ∀ (V : TopologicalSpace.Opens (Rd d)), Pairwise (Function.onFun Disjoint fun n => (Subtype.val ⁻¹' disjointed B n : Set V)) :=
    fun V i j hij => (disjoint_disjointed B hij).preimage _
  have hmeas : ∀ (V : TopologicalSpace.Opens (Rd d)) n, MeasurableSet (Subtype.val ⁻¹' disjointed B n : Set V) :=
    fun V n => measurable_subtype_coe (MeasurableSet.disjointed hBm n)
  rw [hunion, preimage_iUnion, preimage_iUnion, measure_iUnion (hdisj _) (hmeas _), measure_iUnion (hdisj _) (hmeas _)]
  exact tsum_congr heach

/-! ### The rooted field on punctured balls (early-start forms against ROOTLAW's probe statement) -/

/-- Early-start form of graph node `LM:eq22#pieces` (contract `lm.eq22#pieces` v1; LM l. 453–465, route R′ under GCR C6,
narrowed to `B(z,r)∖{z}`): almost surely, on `{G_z ∈ E}`, `µ = m^{ℝ^d}_{G_z}` and `µ̃ = m^{B(z,r)∖{z}}_{G_z|}` agree on every
Boolean piece `B_{ij} ∖ ⋃_{k∈s} B_k` with `B_{ij} ⊆ B(z,r)∖{z}`. Hypothesis `hROOT` = the probe statement of ROOTLAW's
`isAdmissible_rootField`. -/
theorem ae_rooted_piece_eq_of
    (hROOT : ∀ (hd : 2 ≤ d) (Q : ℝ) (z : Rd d) (r : ℝ) (hr : 0 < r),
      IsAdmissible hd (puncBall hd z r hr).1 (hatP d) (fun p => restrictTo (puncBall hd z r hr).1 (rootField Q z p)))
    (hd : 2 ≤ d) (Q : ℝ) (m : Assignment d) (hloc : IsLocal hd m) (z : Rd d) (r : ℝ) (hr : 0 < r) :
    ∀ᵐ p ∂(hatP d), rootField Q z p ∈ locEvent m → ∀ (i j : ℕ) (s : Finset (ℕ × ℕ)),
      (ratBallD d i j).1 ≤ (puncBall hd z r hr).1 →
      m (univD d) (restrictTo (univD d).1 (rootField Q z p)) (Subtype.val ⁻¹' pieceSet d i j s) =
        m (puncBall hd z r hr) (restrictTo (puncBall hd z r hr).1 (rootField Q z p))
          (Subtype.val ⁻¹' pieceSet d i j s) := by
  have := isProbabilityMeasure_hatP hd
  exact ae_piece_eq_of_isAdmissible hd m hloc (hatP d) (rootField Q z) (puncBall hd z r hr) (hROOT hd Q z r hr)

/-- Early-start form of graph node `LM:eq22` (contract `lm.eq22` v1; LM (22), l. 453–482, route R′ under GCR C6, narrowed
to `B(z,r)∖{z}`): almost surely, on `{G_z ∈ E}`, `µ(O) = µ̃(O)` for every open `O ⊆ B(z,r)∖{z}` (one event for all `O`).
Hypothesis `hROOT` = the probe statement of ROOTLAW's `isAdmissible_rootField`. -/
theorem ae_rooted_open_eq_of
    (hROOT : ∀ (hd : 2 ≤ d) (Q : ℝ) (z : Rd d) (r : ℝ) (hr : 0 < r),
      IsAdmissible hd (puncBall hd z r hr).1 (hatP d) (fun p => restrictTo (puncBall hd z r hr).1 (rootField Q z p)))
    (hd : 2 ≤ d) (Q : ℝ) (m : Assignment d) (hloc : IsLocal hd m) (z : Rd d) (r : ℝ) (hr : 0 < r) :
    ∀ᵐ p ∂(hatP d), rootField Q z p ∈ locEvent m → ∀ O : Set (Rd d), IsOpen O → O ⊆ Metric.ball z r \ {z} →
      m (univD d) (restrictTo (univD d).1 (rootField Q z p)) (Subtype.val ⁻¹' O) =
        m (puncBall hd z r hr) (restrictTo (puncBall hd z r hr).1 (rootField Q z p)) (Subtype.val ⁻¹' O) := by
  have := isProbabilityMeasure_hatP hd
  exact ae_open_mass_eq_of_isAdmissible hd m hloc (hatP d) (rootField Q z) (puncBall hd z r hr) (hROOT hd Q z r hr)

/-- Early-start form of the ROOTMASS headline `ae_rooted_mass_eq` (`LM:eq22#pieces`, `LM:eq22`; probe l. 434–439): the
headline's binders and conclusion, plus the hypothesis `hROOT` = the probe statement of ROOTLAW's
`isAdmissible_rootField`. The case `O = B(z,r)∖{z}` of `ae_rooted_open_eq_of`. -/
theorem ae_rooted_mass_eq_of
    (hROOT : ∀ (hd : 2 ≤ d) (Q : ℝ) (z : Rd d) (r : ℝ) (hr : 0 < r),
      IsAdmissible hd (puncBall hd z r hr).1 (hatP d) (fun p => restrictTo (puncBall hd z r hr).1 (rootField Q z p)))
    (hd : 2 ≤ d) (Q : ℝ) (m : Assignment d) (hm : ∀ U, Measurable (m U))
    (hloc : IsLocal hd m) (z : Rd d) (r : ℝ) (hr : 0 < r) :
    ∀ᵐ p ∂(hatP d), rootField Q z p ∈ locEvent m →
      m (univD d) (restrictTo (univD d).1 (rootField Q z p)) (Subtype.val ⁻¹' (Metric.ball z r \ {z})) =
        m (puncBall hd z r hr) (restrictTo (puncBall hd z r hr).1 (rootField Q z p)) univ := by
  filter_upwards [ae_rooted_open_eq_of hROOT hd Q m hloc z r hr] with p hp hE
  rw [hp hE _ (Metric.isOpen_ball.sdiff isClosed_singleton) Subset.rfl]
  congr 1
  exact eq_univ_of_forall fun x => x.2

end LocalMeasureNonexistence.Root
