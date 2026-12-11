import PositiveQMetric.S08.B_Orthant
import PositiveQMetric.S03.NiceGeometry
import HigherDimLQGMetric.DGZ.Fold
import HigherDimLFPP.Perc.Surgery
import HigherDimLQGMetric.DGZ.FreeSitesDefs

/-!
# SV-08.11 groundwork: folding nearest-neighbour routes into the inward region

Blueprint SV-08.11 ("Reflect labels across each inward grid boundary to find routes, then fold those
routes back. … Folding is coordinatewise absolute value about the boundary; it maps adjacent sites
to adjacent or equal sites, preserves badness …"), Proposition 8.2, paper lines 1736–1756.

PR-SV-08-B's `inwardFold` (B_Orthant) is the signed fold about the inward boundary `b`, with its
star-adjacency property `inwardFold_sAdj`. The §3/§4 routes and good edges use nearest-neighbour
adjacency `LAdj`, so this file proves:
* `inwardFold_lAdj`: the fold maps nearest neighbours to nearest neighbours or to the same site;
* `fold_route`: a nearest-neighbour route all of whose sites have good folded labels (a route for
  the reflected labels `Good ∘ fold`) folds to a nearest-neighbour route of good sites in the inward
  region, between the folded endpoints, of at most the same length.

* `fold_infCluster`, `infCluster_inward_subset`: the infinite cluster of the reflected
  configuration folds into the infinite cluster of the good inward sites, and the latter lies in the
  former. This is the corrected cross-level step (see the packet report, IMPRECISE (SV-08.11)):
  eligible vertices are chosen among inward sites, so a coarse nice site's fine neighbourhood is in
  the fine inward region and its fine images are reflected-good.

* `smallClusters_fold`: small closed clusters of a label configuration give small closed clusters
  (diameter at most doubled) of its reflection. So the interior records event (§3's small clusters
  at every level) already controls the reflected labels, and the orthant routes have the same depth
  tail as the interior ones (blueprint SV-08.11: "the same depth tail holds"); `fold_bad_finite`
  keeps the bad sites finite.

These are the deterministic routing steps of the orthant construction. The instantiation of the
records, chains and core in clipped geometry is not done (see the packet report).
-/

noncomputable section
open Set HigherDimLFPP HigherDimLFPP.Perc

namespace PositiveQMetric

variable {d : ℕ}

/-- Folding maps nearest neighbours to nearest neighbours or to the same site. -/
theorem inwardFold_lAdj {clipped : Finset (Fin d)} {s b : Fin d → ℤ} (hs : IsSignVec clipped s)
    {x y : Zd d} (hxy : LAdj x y) :
    inwardFold clipped s b x = inwardFold clipped s b y ∨
      LAdj (inwardFold clipped s b x) (inwardFold clipped s b y) := by
  have hle : ∑ i, |inwardFold clipped s b x i - inwardFold clipped s b y i| ≤ 1 :=
    (Finset.sum_le_sum fun i _ => inwardFold_coord_le hs x y i).trans (le_of_eq hxy)
  have hnn : 0 ≤ ∑ i, |inwardFold clipped s b x i - inwardFold clipped s b y i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  rcases (show ∑ i, |inwardFold clipped s b x i - inwardFold clipped s b y i| = 0 ∨
      ∑ i, |inwardFold clipped s b x i - inwardFold clipped s b y i| = 1 by omega) with h0 | h1
  · left
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg _)).mp h0 i
      (Finset.mem_univ i)
    exact sub_eq_zero.mp (abs_eq_zero.mp this)
  · right
    exact h1

/-- **Folding a route (SV-08.11).** A nearest-neighbour route of sites whose folded labels are good
folds to a nearest-neighbour route of good sites in the inward region, from the folded first site to
the folded last site, of at most the same length. -/
theorem fold_route {clipped : Finset (Fin d)} {s b : Fin d → ℤ} (hs : IsSignVec clipped s)
    (Good : Set (Zd d)) :
    ∀ (x : Zd d) (t : List (Zd d)), (x :: t).IsChain LAdj →
      (∀ z ∈ x :: t, inwardFold clipped s b z ∈ Good) →
      ∃ γ' : List (Zd d), γ'.IsChain LAdj ∧ γ'.head? = some (inwardFold clipped s b x) ∧
        γ'.getLast? = some (inwardFold clipped s b ((x :: t).getLast (List.cons_ne_nil x t))) ∧
        γ'.length ≤ (x :: t).length ∧
        ∀ z ∈ γ', z ∈ Good ∧ z ∈ inwardRegion clipped s b ∧
          ∃ y ∈ x :: t, z = inwardFold clipped s b y := by
  intro x t
  induction t generalizing x with
  | nil =>
    intro _ hgood
    refine ⟨[inwardFold clipped s b x], List.isChain_singleton _, rfl, rfl, le_rfl, ?_⟩
    intro z hz
    rw [List.mem_singleton] at hz
    subst hz
    exact ⟨hgood x List.mem_cons_self, inwardFold_mem hs x, x, List.mem_cons_self, rfl⟩
  | cons y rest ih =>
    intro hch hgood
    rw [List.isChain_cons_cons] at hch
    obtain ⟨γ, hγch, hγh, hγl, hγlen, hγg⟩ := ih y hch.2 (fun z hz => hgood z
      (List.mem_cons_of_mem _ hz))
    have hlast : (x :: y :: rest).getLast (List.cons_ne_nil x (y :: rest)) =
        (y :: rest).getLast (List.cons_ne_nil y rest) := List.getLast_cons _
    rcases inwardFold_lAdj (b := b) hs hch.1 with heq | hadj
    · refine ⟨γ, hγch, by rw [hγh, heq], by rw [hγl, hlast], ?_, fun z hz => ?_⟩
      · simp only [List.length_cons] at hγlen ⊢; omega
      · obtain ⟨h1, h2, y, hy, hzy⟩ := hγg z hz
        exact ⟨h1, h2, y, List.mem_cons_of_mem _ hy, hzy⟩
    · refine ⟨inwardFold clipped s b x :: γ, ?_, rfl, ?_, ?_, ?_⟩
      · cases γ with
        | nil => exact List.isChain_singleton _
        | cons g γt =>
          simp only [List.head?_cons, Option.some.injEq] at hγh
          rw [List.isChain_cons_cons]
          exact ⟨hγh ▸ hadj, hγch⟩
      · cases γ with
        | nil => simp at hγh
        | cons g γt =>
          rw [List.getLast?_cons_cons, hγl, hlast]
      · simp only [List.length_cons] at hγlen ⊢; omega
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨hgood x List.mem_cons_self, inwardFold_mem hs x, x, List.mem_cons_self, rfl⟩
        · obtain ⟨h1, h2, y, hy, hzy⟩ := hγg z hz
          exact ⟨h1, h2, y, List.mem_cons_of_mem _ hy, hzy⟩


/-- **Folding the reflected infinite cluster.** A site of the infinite cluster of the reflected
configuration `fold⁻¹(Good)` folds to a site of the infinite cluster of the good inward sites. -/
theorem fold_infCluster {clipped : Finset (Fin d)} {s b : Fin d → ℤ} (hs : IsSignVec clipped s)
    (Good : Set (Zd d)) {x : Zd d}
    (hx : x ∈ HigherDimLQGMetric.DGZ.infCluster (inwardFold clipped s b ⁻¹' Good)) :
    inwardFold clipped s b x ∈
      HigherDimLQGMetric.DGZ.infCluster (Good ∩ inwardRegion clipped s b) := by
  refine ⟨⟨hx.1, inwardFold_mem hs x⟩, fun R => ?_⟩
  obtain ⟨w, hw, hxw⟩ := hx.2 (R + 2 * ∑ i, |b i|)
  refine ⟨inwardFold clipped s b w, ?_, HigherDimLQGMetric.DGZ.reflTransGen_stepIn_map
    (S := inwardFold clipped s b ⁻¹' Good) (T := Good ∩ inwardRegion clipped s b)
    (inwardFold clipped s b) (fun z hz => ⟨hz, inwardFold_mem hs z⟩)
    (fun _ _ h => inwardFold_lAdj hs h) hxw⟩
  intro hwin
  apply hw
  intro i
  have h1 := hwin i
  have hbi : |b i| ≤ ∑ j, |b j| :=
    Finset.single_le_sum (f := fun j => |b j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  simp only [Pi.zero_apply, sub_zero] at h1 ⊢
  by_cases hi : i ∈ clipped
  · simp only [inwardFold, hi, if_true] at h1
    have hs1 : |s i| = 1 := by rcases hs i hi with h | h <;> rw [h] <;> norm_num
    have h2 : |w i - b i| ≤ abs (b i + s i * |w i - b i|) + |b i| := by
      have := abs_sub_abs_le_abs_sub (s i * |w i - b i|) (-b i)
      rw [abs_mul, hs1, one_mul, abs_abs, abs_neg, sub_neg_eq_add, add_comm] at this
      linarith
    have h3 := abs_sub_abs_le_abs_sub (w i) (b i)
    linarith
  · simp only [inwardFold, hi, if_false] at h1
    have : (0 : ℤ) ≤ ∑ j, |b j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith

/-- The good inward sites' infinite cluster lies in the reflected configuration's. -/
theorem infCluster_inward_subset {clipped : Finset (Fin d)} {s b : Fin d → ℤ}
    (hs : IsSignVec clipped s) (Good : Set (Zd d)) :
    HigherDimLQGMetric.DGZ.infCluster (Good ∩ inwardRegion clipped s b) ⊆
      HigherDimLQGMetric.DGZ.infCluster (inwardFold clipped s b ⁻¹' Good) :=
  infCluster_mono fun z hz => by
    show inwardFold clipped s b z ∈ Good
    rw [inwardFold_of_mem hs hz.2]
    exact hz.1


/-- **SV-08.11, same depth tail.** Small closed clusters of a configuration give small closed
clusters, of at most twice the diameter, of its reflection `fold⁻¹(O)`. -/
theorem smallClusters_fold {clipped : Finset (Fin d)} {s b : Fin d → ℤ} (hs : IsSignVec clipped s)
    {O : Set (Zd d)} {D : ℕ} (h : HigherDimLQGMetric.DGZ.SmallClusters O D) :
    HigherDimLQGMetric.DGZ.SmallClusters (inwardFold clipped s b ⁻¹' O) (2 * D) := by
  intro C hC
  obtain ⟨⟨c₀, hc₀⟩, hCcl, hCconn, -⟩ := hC
  have hfc₀ : inwardFold clipped s b c₀ ∉ O := hCcl hc₀
  have hsub : ∀ x ∈ C, inwardFold clipped s b x ∈ closedComp O (inwardFold clipped s b c₀) := by
    intro x hx
    exact HigherDimLQGMetric.DGZ.reflTransGen_stepIn_map (S := C) (T := Oᶜ)
      (inwardFold clipped s b) (fun z hz => hCcl hz) (fun _ _ h => inwardFold_sAdj hs h)
      (hCconn c₀ hc₀ x hx)
  obtain ⟨-, hdiam⟩ := h _ (isClosedCluster_closedComp hfc₀)
  have hD : ∀ x ∈ C, ∀ y ∈ C, WithinInf (2 * (D : ℤ)) x y :=
    inwardFold_diameter hs hCconn (by positivity)
      (fun x hx y hy => hdiam _ (hsub x hx) _ (hsub y hy))
  refine ⟨⟨2 * D + ∑ i, |c₀ i|, fun y hy i => ?_⟩, fun y hy y' hy' i => ?_⟩
  · have h1 := hD y hy c₀ hc₀ i
    have h2 : |c₀ i| ≤ ∑ j, |c₀ j| :=
      Finset.single_le_sum (f := fun j => |c₀ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    simp only [Pi.zero_apply, sub_zero]
    have := abs_sub_abs_le_abs_sub (y i) (c₀ i)
    linarith
  · have := hD y hy y' hy' i
    push_cast
    exact this


/-- Reflected labels keep finitely many bad sites. -/
theorem fold_bad_finite {clipped : Finset (Fin d)} {s b : Fin d → ℤ} (hs : IsSignVec clipped s)
    {O : Set (Zd d)} (hO : Oᶜ.Finite) : (inwardFold clipped s b ⁻¹' O)ᶜ.Finite := by
  rw [← Set.preimage_compl]
  refine hO.preimage' fun y _ => ?_
  obtain ⟨T, -, hT⟩ := inwardFold_card_fiber_le hs y
  exact T.finite_toSet.subset fun x hx => hT x hx

end PositiveQMetric

#print axioms PositiveQMetric.inwardFold_lAdj
#print axioms PositiveQMetric.fold_route
#print axioms PositiveQMetric.fold_infCluster
#print axioms PositiveQMetric.infCluster_inward_subset
#print axioms PositiveQMetric.smallClusters_fold
#print axioms PositiveQMetric.fold_bad_finite
