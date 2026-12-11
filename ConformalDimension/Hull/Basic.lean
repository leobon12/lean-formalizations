import HigherDimLQGMetric.Metric.Internal

/-!
# Basic metric facts for the escape-level hulls (blueprint A §A0, packet PA-1)

For `D : HigherDimLQGMetric.ContMetric d` (a continuous metric on `E = ℝ^d` inducing the Euclidean topology):

* continuity of `z ↦ D(y, z)` for the Euclidean topology (`continuous_metric_left`, `continuous_metric_right`);
* under `[ProperSpace D.Space]`: closed `D`-balls are compact in `E` (`isCompact_closedBallD`), hence Euclidean-bounded,
  and `D(x, z) → ∞` as `|z| → ∞` (`exists_lt_metric_of_norm_ge`, blueprint A (S2));
* under `D.IsLength` and `[ProperSpace D.Space]`: geodesics as continuous maps `ℝ → E` clamped outside
  `[0, D(p, q)]` (`exists_geodesicMap`, blueprint A (S1));
* `D`-diameters `dDiam D S` (the diameter of `S` in `D.Space`);
* the generic lemma "a preconnected set meeting `U` and `Uᶜ` meets `frontier U`" (`inter_frontier_nonempty_of_isPreconnected`,
  port of `LQGMetric.GM.jb_inter_frontier_nonempty`, for arbitrary `U` in any topological space);
* `cocompact E` along paths: `tendsto_cocompact_iff_norm`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology

namespace ConformalDimension.Hull

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Continuity of the distance functions -/

/-- `z ↦ D(y, z)` is continuous for the Euclidean topology. -/
theorem continuous_metric_left (D : ContMetric d) (y : Rd d) : Continuous fun z => D.1 (y, z) :=
  D.continuous_apply.comp (continuous_const.prodMk continuous_id)

/-- `z ↦ D(z, y)` is continuous for the Euclidean topology. -/
theorem continuous_metric_right (D : ContMetric d) (y : Rd d) : Continuous fun z => D.1 (z, y) :=
  D.continuous_apply.comp (continuous_id.prodMk continuous_const)

/-- `D(·, ·)` is small near the diagonal: for `ε > 0` there is a Euclidean ball around `x` on which `D(x, ·) < ε`. -/
theorem eventually_metric_lt (D : ContMetric d) (x : Rd d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 x, D.1 (x, z) < ε := by
  have h := (continuous_metric_left D x).tendsto x
  rw [D.apply_self] at h
  exact h (gt_mem_nhds hε)

/-! ### Properness: compact balls and coercivity -/

/-- Closed `D`-balls are compact (in `E`) when `(ℝ^d, D)` is proper. -/
theorem isCompact_closedBallD (D : ContMetric d) [ProperSpace D.Space] (x : Rd d) (r : ℝ) :
    IsCompact {z | D.1 (x, z) ≤ r} := by
  have hset : {z | D.1 (x, z) ≤ r} = D.ptHomeomorph ⁻¹' Metric.closedBall (D.pt x) r := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, ContMetric.ptHomeomorph_apply, Metric.mem_closedBall,
      ContMetric.dist_pt, D.apply_comm z x]
  rw [hset, Homeomorph.isCompact_preimage]
  exact isCompact_closedBall _ _

/-- Closed `D`-balls are Euclidean-bounded when `(ℝ^d, D)` is proper. -/
theorem isBounded_closedBallD (D : ContMetric d) [ProperSpace D.Space] (x : Rd d) (r : ℝ) :
    Bornology.IsBounded {z | D.1 (x, z) ≤ r} :=
  (isCompact_closedBallD D x r).isBounded

/-- **Coercivity** (blueprint A (S2)): for every `M` there is `R` with `D(x, z) > M` whenever `|z − x| ≥ R`. -/
theorem exists_lt_metric_of_norm_ge (D : ContMetric d) [ProperSpace D.Space] (x : Rd d) (M : ℝ) :
    ∃ R, ∀ z, R ≤ ‖z - x‖ → M < D.1 (x, z) := by
  obtain ⟨r, hr⟩ := (isBounded_closedBallD D x M).subset_closedBall x
  refine ⟨r + 1, fun z hz => ?_⟩
  by_contra hle
  have h := hr (show z ∈ {z | D.1 (x, z) ≤ M} from not_lt.1 hle)
  rw [Metric.mem_closedBall, dist_eq_norm] at h
  linarith

/-! ### Geodesics as continuous maps -/

/-- **Geodesics** (blueprint A (S1)) as continuous maps `ℝ → E`: `P 0 = p`, `P (D(p, q)) = q`,
`D(P s, P t) = |t − s|` on `[0, D(p, q)]`, `P` is constant outside `[0, D(p, q)]`, `D(P s, P t) ≤ |t − s|` everywhere,
and the `D`-length of `P` on `[0, D(p, q)]` is `D(p, q)`. -/
theorem exists_geodesicMap (D : ContMetric d) (hL : D.IsLength) [ProperSpace D.Space] (p q : Rd d) :
    ∃ P : C(ℝ, Rd d), P 0 = p ∧ P (D.1 (p, q)) = q ∧
      (∀ s ∈ Icc 0 (D.1 (p, q)), ∀ t ∈ Icc 0 (D.1 (p, q)), D.1 (P s, P t) = |t - s|) ∧
      (∀ s t, D.1 (P s, P t) ≤ |t - s|) ∧
      D.len P 0 (D.1 (p, q)) = ENNReal.ofReal (D.1 (p, q)) := by
  obtain ⟨P, h0, h1, hgeo, -, hdist⟩ := D.exists_geodesic hL p q
  set L := D.1 (p, q) with hLdef
  have hL0 : 0 ≤ L := D.nonneg p q
  have hPc : ContinuousOn P (Icc 0 L) := D.continuousOn_pt_comp_iff.1 hgeo.2.1
  let f : ℝ → ℝ := fun t => (projIcc 0 L hL0 t : ℝ)
  have hf : Continuous f := continuous_subtype_val.comp continuous_projIcc
  have hfmem : ∀ t, f t ∈ Icc 0 L := fun t => (projIcc 0 L hL0 t).2
  have hfid : ∀ t ∈ Icc 0 L, f t = t := fun t ht => by simp [f, projIcc_of_mem hL0 ht]
  refine ⟨⟨P ∘ f, hPc.comp_continuous hf hfmem⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ContinuousMap.coe_mk, Function.comp_apply]
    rw [hfid 0 ⟨le_rfl, hL0⟩, h0]
  · simp only [ContinuousMap.coe_mk, Function.comp_apply]
    rw [hfid L ⟨hL0, le_rfl⟩, h1]
  · intro s hs t ht
    simp only [ContinuousMap.coe_mk, Function.comp_apply]
    rw [hfid s hs, hfid t ht]
    exact hdist s hs t ht
  · intro s t
    simp only [ContinuousMap.coe_mk, Function.comp_apply]
    rw [hdist (f s) (hfmem s) (f t) (hfmem t)]
    exact abs_projIcc_sub_projIcc hL0
  · have hcongr : EqOn (P ∘ f) P (Icc 0 L) := fun t ht => by simp [hfid t ht]
    rw [show (⇑(⟨P ∘ f, hPc.comp_continuous hf hfmem⟩ : C(ℝ, Rd d))) = P ∘ f from rfl,
      D.len_congr hcongr, ContMetric.len_def, hgeo.2.2, Function.comp_apply, Function.comp_apply, h0, h1,
      ContMetric.edist_pt]

/-! ### `D`-diameters -/

/-- The `D`-diameter of `S ⊆ ℝ^d`: the diameter of `S` in `D.Space` (`0` for `D`-unbounded sets). -/
def dDiam (D : ContMetric d) (S : Set (Rd d)) : ℝ :=
  Metric.diam (D.pt '' S)

theorem dDiam_nonneg (D : ContMetric d) (S : Set (Rd d)) : 0 ≤ dDiam D S :=
  Metric.diam_nonneg

/-- A set contained in a closed `D`-ball is bounded in `D.Space`. -/
theorem isBounded_image_pt_of_subset (D : ContMetric d) {S : Set (Rd d)} {x : Rd d} {r : ℝ}
    (h : ∀ z ∈ S, D.1 (x, z) ≤ r) : Bornology.IsBounded (D.pt '' S) := by
  refine (Metric.isBounded_closedBall (x := D.pt x) (r := r)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [Metric.mem_closedBall, ContMetric.dist_pt, D.apply_comm]
  exact h z hz

/-- Distances in a `D`-bounded set are at most its `D`-diameter. -/
theorem metric_le_dDiam (D : ContMetric d) {S : Set (Rd d)} (hS : Bornology.IsBounded (D.pt '' S))
    {z w : Rd d} (hz : z ∈ S) (hw : w ∈ S) : D.1 (z, w) ≤ dDiam D S := by
  rw [← ContMetric.dist_pt]
  exact Metric.dist_le_diam_of_mem hS (mem_image_of_mem _ hz) (mem_image_of_mem _ hw)

/-- A bound on all pairwise distances bounds the `D`-diameter. -/
theorem dDiam_le (D : ContMetric d) {S : Set (Rd d)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ S, ∀ w ∈ S, D.1 (z, w) ≤ C) : dDiam D S ≤ C := by
  refine Metric.diam_le_of_forall_dist_le hC ?_
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  rw [ContMetric.dist_pt]
  exact h z hz w hw

/-- If `dDiam D S > c ≥ 0` then two points of `S` are at `D`-distance `> c`. -/
theorem exists_lt_metric_of_lt_dDiam (D : ContMetric d) {S : Set (Rd d)} {c : ℝ} (hc : 0 ≤ c)
    (h : c < dDiam D S) : ∃ z ∈ S, ∃ w ∈ S, c < D.1 (z, w) := by
  by_contra hne
  push Not at hne
  exact absurd (dDiam_le D hc hne) (not_le.2 h)

/-- Comparison of `D`-diameters: if `D' ≤ C D` (`C ≥ 0`) and `S` is `D`-bounded, then
`diam_{D'} S ≤ C diam_D S`. -/
theorem dDiam_le_of_le_mul {D D' : ContMetric d} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x z, D'.1 (x, z) ≤ C * D.1 (x, z))
    {S : Set (Rd d)} (hS : Bornology.IsBounded (D.pt '' S)) : dDiam D' S ≤ C * dDiam D S :=
  dDiam_le D' (mul_nonneg hC (dDiam_nonneg D S)) fun z hz w hw =>
    (h z w).trans (mul_le_mul_of_nonneg_left (metric_le_dDiam D hS hz hw) hC)

/-- Comparison of `D`-diameters: if `c D ≤ D'` (`c ≥ 0`) and `S` is `D'`-bounded, then
`c diam_D S ≤ diam_{D'} S`. -/
theorem mul_dDiam_le_of_mul_le {D D' : ContMetric d} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x z, c * D.1 (x, z) ≤ D'.1 (x, z))
    {S : Set (Rd d)} (hS : Bornology.IsBounded (D'.pt '' S)) : c * dDiam D S ≤ dDiam D' S := by
  rcases hc.eq_or_lt with rfl | hcpos
  · rw [zero_mul]; exact dDiam_nonneg D' S
  rw [← le_div_iff₀' hcpos]
  refine dDiam_le D (div_nonneg (dDiam_nonneg D' S) hcpos.le) fun z hz w hw => ?_
  rw [le_div_iff₀' hcpos]
  exact (h z w).trans (metric_le_dDiam D' hS hz hw)

/-! ### Topology -/

/-- A preconnected set meeting `U` and `Uᶜ` meets `frontier U` (any `U`; port of
`LQGMetric.GM.jb_inter_frontier_nonempty`). -/
theorem inter_frontier_nonempty_of_isPreconnected {X : Type*} [TopologicalSpace X] {U C : Set X}
    (hC : IsPreconnected C) (h₁ : (C ∩ U).Nonempty) (h₂ : (C \ U).Nonempty) :
    (C ∩ frontier U).Nonempty := by
  by_contra hne
  have hsub : C ⊆ interior U ∪ interior Uᶜ := fun x hx => by
    by_cases hxc : x ∈ closure U
    · left
      by_contra hi
      exact hne ⟨x, hx, hxc, hi⟩
    · right
      rwa [interior_compl, mem_compl_iff]
  have hdisj : Disjoint (interior U) (interior Uᶜ) :=
    Disjoint.mono interior_subset interior_subset disjoint_compl_right
  rcases hC.subset_or_subset isOpen_interior isOpen_interior hdisj hsub with h | h
  · obtain ⟨x, hxC, hxU⟩ := h₂
    exact hxU (interior_subset (h hxC))
  · obtain ⟨x, hxC, hxU⟩ := h₁
    exact interior_subset (h hxC) hxU

/-- `ℝ^d` is nontrivial for `d ≥ 1`. -/
theorem nontrivial_rd (hd : 0 < d) : Nontrivial (Rd d) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  infer_instance

/-- A map tends to `cocompact E` iff its distance to a fixed point tends to `∞`. -/
theorem tendsto_cocompact_iff_norm {α : Type*} {l : Filter α} {γ : α → Rd d} (c : Rd d) :
    Tendsto γ l (cocompact (Rd d)) ↔ Tendsto (fun t => ‖γ t - c‖) l atTop := by
  rw [← Metric.cobounded_eq_cocompact, ← Metric.tendsto_dist_right_atTop_iff c]
  simp only [dist_eq_norm]

end ConformalDimension.Hull
