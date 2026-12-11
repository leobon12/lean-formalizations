import PositiveQMetric.S14.Geometry
import PositiveQMetric.Metric.Weighted
import PositiveQMetric.S03.MeshSkeleton
import PositiveQMetric.S03.MeshEvent
import PositiveQMetric.S12.WeightedCalculus
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Upper nice-mesh representatives and actual links

SV-14.11, paper Lemma 13.7, item 1 and display (13.8), text lines
2997–3076. Representatives are good vertices, whereas the charge in (13.8)
is indexed by the distinct half-open cell center of `S14.Geometry`.
The lattice and successive nice-component routing are reused from §3.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ
open LQGMetric.MetricGeometry
open MeasureTheory ProbabilityTheory

namespace PositiveQMetric.S14

/-- The hole-lemma representatives can be chosen on every level, without
passing to a subsequence of finite-cutoff skeletons. -/
theorem infinite_mesh_representatives {d : ℕ} (hd : 3 ≤ d) (B : ℕ)
    (Good : ℕ → Set (Zd d)) (hf : ∀ m, (Good m)ᶜ.Finite) (L : ℕ)
    (hs : ∀ m, L ≤ m →
      SmallClusters (NiceSitesOf (Good m) (Good (m + 1))) (B * (1 + m) ^ 2))
    (x : Rd d) : ∃ sx : ℕ → Zd d, ∀ m, L ≤ m →
      sx m ∈ infCluster (NiceSitesOf (Good m) (Good (m + 1))) ∧
      latPt (rscale m) (sx m) ∈ cbox x
        (((B : ℝ) + 2) * (1 + (m : ℝ)) ^ 2 * rscale m) := by
  classical
  have hex : ∀ m : ℕ, ∃ v : Zd d, L ≤ m →
      v ∈ infCluster (NiceSitesOf (Good m) (Good (m + 1))) ∧
      latPt (rscale m) v ∈ cbox x
        (((B : ℝ) + 2) * (1 + (m : ℝ)) ^ 2 * rscale m) := by
    intro m
    by_cases hm : L ≤ m
    · obtain ⟨v, hv, hnear⟩ := exists_infCluster_near_point hd
        (niceSitesOf_compl_finite (hf m) (hf (m + 1))) (hs m hm)
        (rscale_pos m) x
      refine ⟨v, fun _ => ⟨hv, fun i => ?_⟩⟩
      have hh := hnear i
      have hp : (1 : ℝ) ≤ (1 + (m : ℝ)) ^ 2 := by
        nlinarith [show 0 ≤ (m : ℝ) by positivity]
      push_cast at hh
      nlinarith [rscale_pos m]
    · exact ⟨0, fun h => (hm h).elim⟩
  choose sx hsx using hex
  exact ⟨sx, hsx⟩

/-- Infinite-level successive routing uses the same nice component at both
scales. The routes are actual finite lists at the finer level `m+1`. -/
theorem infinite_mesh_successive_routes {d : ℕ} (hd : 3 ≤ d) (B : ℕ)
    (Good : ℕ → Set (Zd d)) (hf : ∀ m, (Good m)ᶜ.Finite) (L : ℕ)
    (hgood : ∀ m, L ≤ m → SmallClusters (Good m) (B * (1 + m) ^ 2))
    (hnice : ∀ m, L ≤ m →
      SmallClusters (NiceSitesOf (Good m) (Good (m + 1))) (B * (1 + m) ^ 2))
    (x : Rd d) : ∃ (sx : ℕ → Zd d) (route : ℕ → List (Zd d)),
      (∀ m, L ≤ m →
        sx m ∈ infCluster (NiceSitesOf (Good m) (Good (m + 1))) ∧
        latPt (rscale m) (sx m) ∈ cbox x
          (((B : ℝ) + 2) * (1 + (m : ℝ)) ^ 2 * rscale m)) ∧
      ∀ m, L ≤ m →
        SkeletonRoute B Good (m + 1) (2 • sx m) (sx (m + 1)) x (route m) := by
  classical
  obtain ⟨sx, hsx⟩ := infinite_mesh_representatives hd B Good hf L hnice x
  have hex : ∀ m : ℕ, ∃ γ : List (Zd d), L ≤ m →
      SkeletonRoute B Good (m + 1) (2 • sx m) (sx (m + 1)) x γ := by
    intro m
    by_cases hm : L ≤ m
    · have hfinite : MeshRepresentatives B Good L (m + 2) x sx :=
        fun j hj _ => hsx j hj
      obtain ⟨γ, hγ⟩ := mesh_representatives_successive_route hd B Good hm
        (by omega : m + 1 < m + 2) (hf (m + 1))
        (hgood (m + 1) (by omega)) hfinite
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨[], fun h => (hm h).elim⟩
  choose route hroute using hex
  exact ⟨sx, route, hsx, hroute⟩

/-- A finite positive bound on an actual internal distance gives an actual
metric-continuous edge path, with the factor-two reserve used in (13.8). -/
theorem path_of_internal_bound {X : Type*} (E : ExtMetric X) (U : Set X)
    (x y : U) {b : ℝ} (hb : 0 < b)
    (hxy : E.internal U (x, y) ≤ ENNReal.ofReal b) :
    ∃ J : Path (E.pt x) (E.pt y),
      pathLength J ≤ ENNReal.ofReal (2 * b) ∧
      ∀ t, E.val (J t) ∈ U := by
  have hstrict : ENNReal.ofReal b < ENNReal.ofReal (2 * b) := by
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have h := hxy.trans_lt hstrict
  change (⨅ J : {J : Path (E.pt x) (E.pt y) //
    ∀ t, J t ∈ E.pt '' U}, pathLength J.1) < ENNReal.ofReal (2 * b) at h
  obtain ⟨J, hJ⟩ := iInf_lt_iff.mp h
  refine ⟨J.1, hJ.le, fun t => ?_⟩
  obtain ⟨z, hz, he⟩ := J.2 t
  exact (congrArg E.val he) ▸ hz

/-- Assemble a finite chain of literal metric paths. Only the consecutive
edges are charged, and the image stays in their common prescribed region. -/
theorem path_of_finite_chain {X V : Type*} (E : ExtMetric X) (node : V → X)
    (R : V → V → Prop) (U : Set X) (b : ℝ≥0∞)
    (l : List V) {u v : V} (hh : l.head? = some u) (hl : l.getLast? = some v)
    (hc : l.IsChain R) (hnode : ∀ a ∈ l, node a ∈ U)
    (hedge : ∀ a ∈ l, ∀ c ∈ l, R a c →
      ∃ J : Path (E.pt (node a)) (E.pt (node c)),
        pathLength J ≤ b ∧ ∀ t, E.val (J t) ∈ U) :
    ∃ J : Path (E.pt (node u)) (E.pt (node v)),
      pathLength J ≤ (l.length : ℝ≥0∞) * b ∧ ∀ t, E.val (J t) ∈ U := by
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
      simp only [pathLength_refl, List.length_singleton, Nat.cast_one, one_mul, zero_le]
    | cons c l =>
      obtain ⟨J, hJ, hJU⟩ := hedge a (by simp) c (by simp) (List.isChain_cons_cons.mp hc).1
      obtain ⟨K, hK, hKU⟩ := ih (u := c) (v := v) (by simp)
        (by simpa using hl) (List.isChain_cons_cons.mp hc).2
        (fun a ha => hnode a (by simp [ha]))
        (fun a ha c hc => hedge a (by simp [ha]) c (by simp [hc]))
      refine ⟨J.trans K, ?_, fun t => ?_⟩
      · rw [pathLength_trans]
        calc pathLength J + pathLength K ≤ b + ((c :: l).length : ℝ≥0∞) * b :=
            add_le_add hJ hK
          _ = ((a :: c :: l).length : ℝ≥0∞) * b := by
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            ac_rfl
      · have ht : J.trans K t ∈ Set.range J ∪ Set.range K := by
          rw [← J.trans_range K]
          exact Set.mem_range_self t
        rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
        · exact hs ▸ hJU s
        · exact hs ▸ hKU s

/-- Restore the coarse field on a whole buffered edge using the actual
weighted internal distance. No pointwise surrogate distance is introduced. -/
theorem restore_internal_bound {X : Type*} (E : ExtMetric X) (G : X → ℝ)
    (U : Set X) (x y : U) {A b : ℝ}
    (hG : ∀ p ∈ U, G p ≤ A)
    (hf : E.weightedDistOn (fun p => Real.exp (-G p)) U (x, y) ≤ ENNReal.ofReal b) :
    E.internal U (x, y) ≤ ENNReal.ofReal (Real.exp A * b) := by
  have hlo : ENNReal.ofReal (Real.exp (-A)) * E.internal U (x, y) ≤
      E.weightedDistOn (fun p => Real.exp (-G p)) U (x, y) := by
    rw [← E.weightedDistOn_const U (Real.exp_pos (-A))]
    exact E.weightedDistOn_mono_weight U
      (fun p hp => Real.exp_le_exp.mpr (neg_le_neg (hG p hp))) (x, y)
  have he : ENNReal.ofReal (Real.exp A) * ENNReal.ofReal (Real.exp (-A)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg A), ← Real.exp_add]
    simp only [add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
  calc E.internal U (x, y)
      = ENNReal.ofReal (Real.exp A) *
          (ENNReal.ofReal (Real.exp (-A)) * E.internal U (x, y)) := by
            rw [← mul_assoc, he, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp A) * ENNReal.ofReal b :=
      mul_le_mul le_rfl (hlo.trans hf) (by positivity) (by positivity)
    _ = ENNReal.ofReal (Real.exp A * b) :=
      (ENNReal.ofReal_mul (Real.exp_nonneg A)).symm

/-- Realize a §3 skeleton by actual `E` paths. The bound is precisely the
edge count times the factor-two fine-edge threshold and coarse maximum;
it is the deterministic length calculation behind paper (13.8). -/
theorem realize_skeleton_route {d : ℕ} {X : Type*} (E : ExtMetric X)
    {B j : ℕ} {Good : ℕ → Set (Zd d)} {u v : Zd d} {x : Rd d}
    {γ : List (Zd d)} (hγ : SkeletonRoute B Good j u v x γ)
    (node : Zd d → X) (U : Set X) (buffer : Zd d → Set X)
    (G : X → ℝ) {A b : ℝ} (hb : 0 < b)
    (hnode : ∀ a ∈ γ, node a ∈ U)
    (hbuffer : ∀ a ∈ γ, buffer a ⊆ U)
    (hend : ∀ a ∈ γ, ∀ c ∈ γ, LAdj a c →
      node a ∈ buffer a ∧ node c ∈ buffer a)
    (hG : ∀ a ∈ γ, ∀ p ∈ buffer a, G p ≤ A)
    (hf : ∀ a ∈ γ, ∀ c ∈ γ, LAdj a c →
      E.weightedDistOn (fun p => Real.exp (-G p)) (buffer a) (node a, node c) ≤
        ENNReal.ofReal b) :
    ∃ J : Path (E.pt (node u)) (E.pt (node v)),
      pathLength J ≤ ENNReal.ofReal
        (2 * ((10 * B + 27 : ℕ) : ℝ) ^ d * (1 + (j : ℝ)) ^ (2 * d) *
          b * Real.exp A) ∧ ∀ t, E.val (J t) ∈ U := by
  obtain ⟨hnd, hchain, hhead, hlast, hcount, hmem⟩ := hγ
  have he : ∀ a ∈ γ, ∀ c ∈ γ, LAdj a c →
      ∃ J : Path (E.pt (node a)) (E.pt (node c)),
        pathLength J ≤ ENNReal.ofReal (2 * (Real.exp A * b)) ∧
          ∀ t, E.val (J t) ∈ U := by
    intro a ha c hc hadj
    obtain ⟨has, hct⟩ := hend a ha c hc hadj
    have hcost := restore_internal_bound E G (buffer a) ⟨node a, has⟩
      ⟨node c, hct⟩ (hG a ha) (hf a ha c hc hadj)
    obtain ⟨J, hlen, hJU⟩ := path_of_internal_bound E (buffer a)
      ⟨node a, has⟩ ⟨node c, hct⟩ (mul_pos (Real.exp_pos A) hb) hcost
    exact ⟨J, hlen, fun t => hbuffer a ha (hJU t)⟩
  obtain ⟨J, hJ, hJU⟩ := path_of_finite_chain E node LAdj U
    (ENNReal.ofReal (2 * (Real.exp A * b))) γ hhead hlast hchain hnode he
  refine ⟨J, hJ.trans ?_, hJU⟩
  have hc : (γ.length : ℝ≥0∞) ≤ ENNReal.ofReal
      (((10 * B + 27 : ℕ) : ℝ) ^ d * (1 + (j : ℝ)) ^ (2 * d)) := by
    exact_mod_cast (ENNReal.ofReal_le_ofReal hcount)
  calc (γ.length : ℝ≥0∞) * ENNReal.ofReal (2 * (Real.exp A * b))
      ≤ ENNReal.ofReal (((10 * B + 27 : ℕ) : ℝ) ^ d *
          (1 + (j : ℝ)) ^ (2 * d)) * ENNReal.ofReal (2 * (Real.exp A * b)) :=
        mul_le_mul hc le_rfl (by positivity) (by positivity)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- Polynomial routing radii shrink at the dyadic rate, independently of
the annulus center and radius. -/
theorem polynomial_mesh_radius_tendsto_zero (C : ℝ) :
    Tendsto (fun m : ℕ => C * (1 + (m : ℝ)) ^ 2 * rscale m)
      atTop (𝓝 0) := by
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have h2 := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  convert ((h2.add ((h1.const_mul 2).add h0)).const_mul C) using 1
  · funext m
    simp only [rscale, pow_one]
    ring
  · simp

/-- A uniform shrinking neighborhood of every point of the test band is
eventually inside the same fixed working annulus. Its size is independent
of the point, center, and radius after the affine normalization. -/
theorem exists_mesh_level_inside_annulus (C : ℝ) :
    ∃ L : ℕ, ∀ m, L ≤ m → ∀ {d : ℕ} (z x y : Fin d → ℝ) {r : ℝ},
      0 < r → x ∈ testBand z r →
      ‖y - x‖ ≤ C * (1 + (m : ℝ)) ^ 2 * rscale m * r →
      y ∈ workingAnnulus z r := by
  have hlim := polynomial_mesh_radius_tendsto_zero C
  obtain ⟨L, hL⟩ := (eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by norm_num :
    (0 : ℝ) < 1 / 2))))
  refine ⟨L, fun m hm d z x y r hr hx hxy => ?_⟩
  have hsmall : C * (1 + (m : ℝ)) ^ 2 * rscale m * r < r / 2 := by
    nlinarith [mul_lt_mul_of_pos_right (hL m hm) hr]
  have htri : ‖y - z‖ ≤ ‖y - x‖ + ‖x - z‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (y - x) (x - z)
  have hrev : ‖x - z‖ ≤ ‖y - x‖ + ‖y - z‖ := by
    have hh := norm_add_le (x - y) (y - z)
    rw [sub_add_sub_cancel, norm_sub_rev x y] at hh
    exact hh
  constructor <;> dsimp [testBand] at hx <;> linarith [hx.1, hx.2]

/-- Physical affine images of the literal lattice points satisfy the
supremum-norm cube bound. The underlying normalized grid remains §3's grid. -/
theorem affine_cbox_norm_le {d : ℕ} (z : Fin d → ℝ) {r : ℝ} (hr : 0 < r)
    {x y : Rd d} {A : ℝ} (hA : 0 ≤ A) (hy : y ∈ cbox x A) :
    ‖(fun i => z i + r * y i) - (fun i => z i + r * x i)‖ ≤ r * A := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hr.le hA)).mpr
  intro i
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  have heq : z i + r * y i - (z i + r * x i) = r * (y i - x i) := by ring
  rw [heq, abs_mul, abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left (hy i) hr.le

/-- A paid edge cube is inside one polynomial neighborhood of the
original point, after translation and scaling by arbitrary `z,r`. -/
theorem affine_edge_buffer_subset {d : ℕ} {B j : ℕ}
    {Good : ℕ → Set (Zd d)} {u v a : Zd d} {x : Rd d} {γ : List (Zd d)}
    (hγ : SkeletonRoute B Good j u v x γ) (ha : a ∈ γ)
    (z : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    {y : Fin d → ℝ |
      ‖y - (fun i => z i + r * latPt (rscale j) a i)‖ < 2 * r * rscale j} ⊆
    {y : Fin d → ℝ |
      ‖y - (fun i => z i + r * x i)‖ <
        ((3 * B + 11 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 * rscale j * r} := by
  intro y hy
  have hcenter := (hγ.2.2.2.2.2 a ha).2.1
  have hnorm := affine_cbox_norm_le z hr
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (rscale_pos j).le) hcenter
  have htri := norm_add_le (y - (fun i => z i + r * latPt (rscale j) a i))
    ((fun i => z i + r * latPt (rscale j) a i) - (fun i => z i + r * x i))
  rw [sub_add_sub_cancel] at htri
  have hp : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ 2 := by
    nlinarith [show 0 ≤ (j : ℝ) by positivity]
  change ‖y - (fun i => z i + r * x i)‖ < _
  change ‖y - (fun i => z i + r * latPt (rscale j) a i)‖ < 2 * r * rscale j at hy
  push_cast at hnorm ⊢
  have hpol := mul_nonneg (sub_nonneg.mpr hp) (mul_pos hr (rscale_pos j)).le
  nlinarith

/-- Every vertex lies in its own paid edge buffer, and every nearest
neighbor lies there with a fixed factor-two geometric margin. -/
theorem affine_edge_endpoints {d : ℕ} (z : Fin d → ℝ) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) {a c : Zd d} (hac : LAdj a c) :
    ‖(fun i => z i + r * latPt s a i) -
        (fun i => z i + r * latPt s a i)‖ < 2 * r * s ∧
      ‖(fun i => z i + r * latPt s c i) -
        (fun i => z i + r * latPt s a i)‖ < 2 * r * s := by
  constructor
  · simp only [sub_self, norm_zero]
    exact mul_pos (mul_pos (by norm_num) hr) hs
  · have hc : latPt s c ∈ cbox (latPt s a) s := by
      intro i
      have h := hac.withinInf.symm i
      have hreal : |(c i : ℝ) - (a i : ℝ)| ≤ 1 := by exact_mod_cast h
      simp only [HigherDimLFPP.DGZ.latPt_apply, ← mul_sub, abs_mul, abs_of_pos hs]
      nlinarith
    exact (affine_cbox_norm_le z hr hs.le hc).trans_lt (by nlinarith)

/-- The actual-path form of (13.8) for any realized finer-mesh route.
The oscillation bound covers the entire enlarged neighborhood, so all
edge images and charged endpoints use the same cell-center coarse factor.
The label implication is only the literal fine-edge threshold definition.
Artificial exterior-good sites cannot be used because `hinspect` places
the complete route neighborhood in the fixed inspection buffer. -/
theorem upper_mesh_route_length {d : ℕ} (E : ExtMetric (Fin d → ℝ))
    {B j : ℕ} {Good : ℕ → Set (Zd d)} {u v : Zd d} {x : Rd d}
    {γ : List (Zd d)} (hγ : SkeletonRoute B Good j u v x γ)
    (z center : Fin d → ℝ) {r T c ξ O : ℝ} (hr : 0 < r)
    (hT : 0 < T) (hc : 0 < c) (G : (Fin d → ℝ) → ℝ)
    (inspection : Set (Fin d → ℝ))
    (hinspect : {y : Fin d → ℝ |
      ‖y - (fun i => z i + r * x i)‖ <
        ((3 * B + 11 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 * rscale j * r} ⊆ inspection)
    (hosc : ∀ y : Fin d → ℝ,
      ‖y - (fun i => z i + r * x i)‖ <
        ((3 * B + 11 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 * rscale j * r →
      ξ * G y ≤ ξ * G center + ξ * O)
    (hgood : ∀ a ∈ Good j,
      (fun i => z i + r * latPt (rscale j) a i) ∈ inspection →
      ∀ a', LAdj a a' →
        E.weightedDistOn (fun y => Real.exp (-ξ * G y))
          {y | ‖y - (fun i => z i + r * latPt (rscale j) a i)‖ < 2 * r * rscale j}
          ((fun i => z i + r * latPt (rscale j) a i),
            (fun i => z i + r * latPt (rscale j) a' i)) ≤ ENNReal.ofReal (T * c)) :
    ∃ J : Path (E.pt (fun i => z i + r * latPt (rscale j) u i))
        (E.pt (fun i => z i + r * latPt (rscale j) v i)),
      pathLength J ≤ ENNReal.ofReal
        (2 * ((10 * B + 27 : ℕ) : ℝ) ^ d * (1 + (j : ℝ)) ^ (2 * d) *
          (T * c) * Real.exp (ξ * G center + ξ * O)) ∧
      ∀ t, ‖E.val (J t) - (fun i => z i + r * x i)‖ <
        ((3 * B + 11 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 * rscale j * r := by
  let node : Zd d → Fin d → ℝ := fun a i => z i + r * latPt (rscale j) a i
  let buffer : Zd d → Set (Fin d → ℝ) := fun a =>
    {y | ‖y - node a‖ < 2 * r * rscale j}
  let U : Set (Fin d → ℝ) := {y |
    ‖y - (fun i => z i + r * x i)‖ <
      ((3 * B + 11 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 * rscale j * r}
  have hb : ∀ a ∈ γ, buffer a ⊆ U :=
    fun a ha => affine_edge_buffer_subset hγ ha z hr
  have hn : ∀ a ∈ γ, node a ∈ U := by
    intro a ha
    apply hb a ha
    change ‖node a - node a‖ < 2 * r * rscale j
    simp only [sub_self, norm_zero]
    exact mul_pos (mul_pos (by norm_num) hr) (rscale_pos j)
  apply realize_skeleton_route E hγ node U buffer (fun y => ξ * G y)
    (mul_pos hT hc) hn hb
  · intro a ha a' ha' hadj
    exact affine_edge_endpoints z hr (rscale_pos j) hadj
  · intro a ha y hy
    exact hosc y (hb a ha hy)
  · intro a ha a' ha' hadj
    simpa only [neg_mul] using hgood a (hγ.2.2.2.2.2 a ha).1
      (hinspect (hn a ha)) a' hadj

/-- The §3 finite-cutoff good-mesh events give a single event on all
canonical mesh levels. Its failure has exactly the summable Gaussian-in-level
tail in SV-14.11. No independence between levels or endpoints is assumed. -/
theorem infinite_mesh_event_of_peierls {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Good Nice : ℕ → Zd d → Set Ω)
    (hmG : ∀ m a, MeasurableSet (Good m a))
    (hmN : ∀ m a, MeasurableSet (Nice m a))
    (R N : ℕ) (ε θ : ℝ≥0∞) (hθ : θ ≤ 1)
    (hεθ : ε ≤ θ ^ ((R + 1) ^ d)) (h3 : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hεG : ∀ m a, P (Good m a)ᶜ ≤ ε)
    (hεN : ∀ m a, P (Nice m a)ᶜ ≤ ε)
    (hPBG : ∀ m, ProductBound P (fun a => (Good m a)ᶜ) R)
    (hPBN : ∀ m, ProductBound P (fun a => (Nice m a)ᶜ) R)
    (hNG : ∀ m a ω, ω ∉ Good m a → WithinInf ((N * 2 ^ m : ℕ) : ℤ) a 0)
    (hNN : ∀ m a ω, ω ∉ Nice m a → WithinInf ((N * 2 ^ m : ℕ) : ℤ) a 0)
    (L : ℕ) : ∃ event : Set Ω, MeasurableSet event ∧
      (P eventᶜ).toReal ≤ (2 * (2 * (N : ℝ) + 1) ^ d) *
        (∑' m : ℕ, if L - 1 ≤ m then meshTailWeight d m else 0) ∧
      ∀ ω ∈ event, ∀ m, L - 1 ≤ m →
        SmallClusters {a | ω ∈ Good m a} (2 * (1 + m) ^ 2) ∧
        SmallClusters {a | ω ∈ Nice m a} (2 * (1 + m) ^ 2) := by
  classical
  let F : ℕ → Set Ω := fun n => goodMeshEvent univ Good Nice L n
  have hF (n : ℕ) := good_mesh_event_of_peierls P univ MeasurableSet.univ
    (by simp) Good Nice hmG hmN R N ε θ hθ hεθ h3 hεG hεN hPBG hPBN hNG hNN L n
  let event : Set Ω := ⋂ n, F n
  have hm : MeasurableSet event := MeasurableSet.iInter fun n => (hF n).1
  refine ⟨event, hm, ?_, ?_⟩
  · have hmono : Monotone (fun n => (F n)ᶜ) := by
      intro n k hnk ω hω hωk
      apply hω
      refine ⟨mem_univ _, fun m hm => hωk.2 m ?_⟩
      obtain ⟨hmL, hmn⟩ := Finset.mem_Ico.mp hm
      exact Finset.mem_Ico.mpr ⟨hmL, lt_of_lt_of_le hmn hnk⟩
    have heq : eventᶜ = ⋃ n, (F n)ᶜ := by simp only [event, compl_iInter]
    have hbound : P eventᶜ ≤ ENNReal.ofReal
        ((2 * (2 * (N : ℝ) + 1) ^ d) *
          ∑' m : ℕ, if L - 1 ≤ m then meshTailWeight d m else 0) := by
      rw [heq, hmono.measure_iUnion]
      refine iSup_le fun n => ?_
      apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ?_).mpr (hF n).2
      exact mul_nonneg (by positivity) (tsum_nonneg fun m => by
        split_ifs <;> simp only [meshTailWeight_nonneg, le_refl])
    have hnonneg : 0 ≤ (2 * (2 * (N : ℝ) + 1) ^ d) *
        ∑' m : ℕ, if L - 1 ≤ m then meshTailWeight d m else 0 :=
      mul_nonneg (by positivity) (tsum_nonneg fun m => by
        split_ifs <;> simp only [meshTailWeight_nonneg, le_refl])
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
      (ENNReal.toReal_ofReal hnonneg)
  · intro ω hω m hm
    have h := (mem_iInter.mp hω (m + 1)).2 m
      (Finset.mem_Ico.mpr ⟨hm, by omega⟩)
    exact h

/-- The level-`m+1` routing neighborhood is controlled at level `m` by
one fixed geometric constant. -/
theorem successor_routing_radius_le (B m : ℕ) :
    ((3 * B + 11 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 * rscale (m + 1) ≤
      (2 * ((3 * B + 11 : ℕ) : ℝ)) * (1 + (m : ℝ)) ^ 2 * rscale m := by
  rw [rscale_double_succ m]
  have hm : (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (1 + (m : ℝ)) ^ 2 := by
    push_cast
    nlinarith [show 0 ≤ (m : ℝ) by positivity]
  have hh := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ ((3 * B + 11 : ℕ) : ℝ) * rscale (m + 1) from
      mul_nonneg (Nat.cast_nonneg _) (rscale_pos _).le)
  nlinarith

/-- SV-14.11's deterministic representative-and-link construction. All
quantities are uniform in the affine center `z` and scale `r`. The complete
neighborhood, and hence every actual path image, is inside `V(z,r)`.
The hypotheses on `Good` are exactly the earlier §3 cluster conclusions
and the literal buffered fine-edge label; no upper-link conclusion is used.

The representatives are lattice vertices `sx m`. The distinct charge center
is literally `cellCenter z (r*rscale m) (z+r*x)` in the oscillation and length
bounds. Consecutive representatives are joined using mesh `m+1`.
-/
theorem upper_mesh_representative_links {d : ℕ} (hd : 3 ≤ d) (B : ℕ) :
    ∃ L₀ : ℕ, ∀ (E : ExtMetric (Fin d → ℝ)) (Good : ℕ → Set (Zd d))
      (_hf : ∀ m, (Good m)ᶜ.Finite) (L : ℕ), L₀ ≤ L →
      (∀ m, L ≤ m → SmallClusters (Good m) (B * (1 + m) ^ 2)) →
      (∀ m, L ≤ m →
        SmallClusters (NiceSitesOf (Good m) (Good (m + 1))) (B * (1 + m) ^ 2)) →
      ∀ (z : Fin d → ℝ) (r T : ℝ), 0 < r → 0 < T →
      ∀ (c : ℕ → ℝ), (∀ m, 0 < c m) →
      ∀ (ξ : ℝ) (G O : ℕ → (Fin d → ℝ) → ℝ)
        (inspection : Set (Fin d → ℝ)),
      workingAnnulus z r ⊆ inspection →
      (∀ m a, a ∈ Good m →
        (fun i => z i + r * latPt (rscale m) a i) ∈ inspection →
        ∀ a', LAdj a a' →
          E.weightedDistOn (fun y => Real.exp (-ξ * G m y))
            {y | ‖y - (fun i => z i + r * latPt (rscale m) a i)‖ < 2 * r * rscale m}
            ((fun i => z i + r * latPt (rscale m) a i),
              (fun i => z i + r * latPt (rscale m) a' i)) ≤ ENNReal.ofReal (T * c m)) →
      ∀ x : Rd d, (fun i => z i + r * x i) ∈ testBand z r →
      (∀ m, L ≤ m → ∀ y : Fin d → ℝ,
        ‖y - (fun i => z i + r * x i)‖ <
          ((3 * B + 11 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 * rscale (m + 1) * r →
        ξ * G (m + 1) y ≤
          ξ * G (m + 1) (cellCenter z (r * rscale m) (fun i => z i + r * x i)) +
          ξ * O m (cellCenter z (r * rscale m) (fun i => z i + r * x i))) →
      ∃ sx : ℕ → Zd d,
        (∀ m, L ≤ m →
          sx m ∈ infCluster (NiceSitesOf (Good m) (Good (m + 1))) ∧
          ‖(fun i => z i + r * latPt (rscale m) (sx m) i) -
              (fun i => z i + r * x i)‖ ≤
            ((B : ℝ) + 2) * (1 + (m : ℝ)) ^ 2 * rscale m * r) ∧
        ∀ m, L ≤ m →
          ∃ J : Path (E.pt (fun i => z i + r * latPt (rscale m) (sx m) i))
              (E.pt (fun i => z i + r * latPt (rscale (m + 1)) (sx (m + 1)) i)),
            pathLength J ≤ ENNReal.ofReal
              ((2 * ((10 * B + 27 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ (2 * d) * T) *
                (1 + (m : ℝ)) ^ (2 * d) * c (m + 1) * Real.exp
                  (ξ * G (m + 1) (cellCenter z (r * rscale m) (fun i => z i + r * x i)) +
                    ξ * O m (cellCenter z (r * rscale m) (fun i => z i + r * x i)))) ∧
            (∀ t, E.val (J t) ∈ workingAnnulus z r) ∧
            ∀ t, ‖E.val (J t) - (fun i => z i + r * x i)‖ <
              (2 * ((3 * B + 11 : ℕ) : ℝ)) * (1 + (m : ℝ)) ^ 2 * rscale m * r := by
  obtain ⟨L₀, hL₀⟩ := exists_mesh_level_inside_annulus
    (2 * ((3 * B + 11 : ℕ) : ℝ))
  refine ⟨L₀, ?_⟩
  intro E Good hf L hL hgood hnice z r T hr hT c hc ξ G O inspection hins hedge x hx hosc
  obtain ⟨sx, route, hsx, hroute⟩ :=
    infinite_mesh_successive_routes hd B Good hf L hgood hnice x
  refine ⟨sx, ?_, fun m hm => ?_⟩
  · intro m hm
    refine ⟨(hsx m hm).1, ?_⟩
    have hh := affine_cbox_norm_le z hr
      (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (rscale_pos m).le)
      (hsx m hm).2
    nlinarith
  · have hrad : ∀ y : Fin d → ℝ,
        ‖y - (fun i => z i + r * x i)‖ <
          ((3 * B + 11 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 * rscale (m + 1) * r →
        ‖y - (fun i => z i + r * x i)‖ <
          (2 * ((3 * B + 11 : ℕ) : ℝ)) * (1 + (m : ℝ)) ^ 2 * rscale m * r := by
      intro y hy
      exact hy.trans_le (mul_le_mul_of_nonneg_right (successor_routing_radius_le B m) hr.le)
    have hV : ∀ y : Fin d → ℝ,
        ‖y - (fun i => z i + r * x i)‖ <
          ((3 * B + 11 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 * rscale (m + 1) * r →
        y ∈ workingAnnulus z r := by
      intro y hy
      exact hL₀ m (hL.trans hm) z _ y hr hx (hrad y hy).le
    obtain ⟨J, hJ, hJU⟩ := upper_mesh_route_length E (hroute m hm) z
      (cellCenter z (r * rscale m) (fun i => z i + r * x i)) hr hT (hc (m + 1))
      (G (m + 1)) inspection (fun y hy => hins (hV y hy)) (hosc m hm)
      (hedge (m + 1))
    have hnode : (fun i => z i + r * latPt (rscale (m + 1)) (2 • sx m) i) =
        (fun i => z i + r * latPt (rscale m) (sx m) i) := by
      dsimp only [rscale]
      rw [latPt_two_smul]
    let K := J.cast (congrArg E.pt hnode).symm rfl
    have hKlen : pathLength K = pathLength J := rfl
    refine ⟨K, hKlen.trans_le (hJ.trans ?_), fun t => hV _ (hJU t),
      fun t => hrad _ (hJU t)⟩
    apply ENNReal.ofReal_le_ofReal
    have hpoly : (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) ≤
        (2 : ℝ) ^ (2 * d) * (1 + (m : ℝ)) ^ (2 * d) := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      nlinarith [show 0 ≤ (m : ℝ) by positivity]
    have hh := mul_le_mul_of_nonneg_left hpoly
      (show 0 ≤ 2 * ((10 * B + 27 : ℕ) : ℝ) ^ d * (T * c (m + 1)) *
          Real.exp (ξ * G (m + 1) (cellCenter z (r * rscale m) (fun i => z i + r * x i)) +
            ξ * O m (cellCenter z (r * rscale m) (fun i => z i + r * x i))) by
              have hcm := hc (m + 1)
              positivity)
    nlinarith

/-- A positive fine-edge moment gives the upper edge-label failure bound.
Applying this to SV-14.10's actual normalized weighted internal distance
requires no independence between the coarse factor and the full metric. -/
theorem fine_edge_large_probability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ≥0∞) {p : ℝ} (hp : 0 < p)
    (C t : ℝ≥0∞) (ht0 : t ≠ 0) (htt : t ≠ ∞)
    (hY : AEMeasurable (fun ω => Y ω ^ p) P)
    (hmom : (∫⁻ ω, Y ω ^ p ∂P) ≤ C) :
    P {ω | t < Y ω} ≤ C / t ^ p := by
  have htp0 : t ^ p ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ht0) htt).ne'
  have htpt : t ^ p ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hp.le htt).ne
  calc P {ω | t < Y ω} ≤ P {ω | t ^ p ≤ Y ω ^ p} :=
        measure_mono fun ω hω => ENNReal.rpow_le_rpow hω.le hp.le
    _ ≤ (∫⁻ ω, Y ω ^ p ∂P) / t ^ p :=
      meas_ge_le_lintegral_div hY htp0 htpt
    _ ≤ C / t ^ p := ENNReal.div_le_div hmom le_rfl

/-- A vertex checks its finitely many signed neighboring edges. No edge
independence is used in the marginal bound that selects the deterministic
good-edge threshold. -/
theorem fine_vertex_failure_of_edge_moments {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Fin d → Bool → Ω → ℝ≥0∞) {p : ℝ} (hp : 0 < p)
    (C t : ℝ≥0∞) (ht0 : t ≠ 0) (htt : t ≠ ∞)
    (hY : ∀ i neg, AEMeasurable (fun ω => Y i neg ω ^ p) P)
    (hmom : ∀ i neg, (∫⁻ ω, Y i neg ω ^ p ∂P) ≤ C) :
    P {ω | ¬ ∀ i neg, Y i neg ω ≤ t} ≤ (2 * d : ℝ≥0∞) * C / t ^ p := by
  classical
  have heq : {ω | ¬ ∀ i neg, Y i neg ω ≤ t} =
      ⋃ i : Fin d, ⋃ neg : Bool, {ω | t < Y i neg ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, not_forall, not_le]
  rw [heq]
  calc P (⋃ i : Fin d, ⋃ neg : Bool, {ω | t < Y i neg ω})
      ≤ ∑ i : Fin d, P (⋃ neg : Bool, {ω | t < Y i neg ω}) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ i : Fin d, ∑ neg : Bool, P {ω | t < Y i neg ω} :=
      Finset.sum_le_sum fun i _ => measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin d, ∑ _neg : Bool, C / t ^ p :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun neg _ =>
        fine_edge_large_probability P (Y i neg) hp C t ht0 htt (hY i neg) (hmom i neg)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]; ring

/-- The finite-set product hypothesis used by Peierls follows from
independence of the complete codes and measurable label factors.
It applies equally to a one-level block or a correctly reconstructed
two-level nice-label block, and takes no finite-range label assertion as input. -/
theorem productBound_of_independent_complete_codes {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [mS : MeasurableSpace S]
    (P : Measure Ω) (Labels : Zd d → Set Ω) (R : ℕ)
    (code : Zd d → Ω → S)
    (hfactor : ∀ a, MeasurableSet[mS.comap (code a)] (Labels a))
    (hind : ∀ A : Finset (Zd d),
      (∀ a ∈ A, ∀ c ∈ A, a ≠ c → ¬ WithinInf (R : ℤ) a c) →
      iIndepFun (fun a : A => code a.1) P) : ProductBound P Labels R := by
  classical
  intro A hsep
  have heq := (hind A hsep).meas_iInter (fun a : A => hfactor a.1)
  have hset : (⋂ a : A, Labels a.1) = ⋂ a ∈ A, Labels a := by
    ext ω
    simp only [mem_iInter, Subtype.forall]
  rw [hset] at heq
  have hprod : (∏ a : A, P (Labels a.1)) = ∏ a ∈ A, P (Labels a) :=
    Finset.prod_coe_sort A (fun a => P (Labels a))
  exact (heq.trans hprod).le

/-- Smooth half-band reconstruction is an identity of the actual metrics.
If `H = G_s-G_t`, restoring `exp(ξH)` to the `s`-fine metric gives the
`t`-fine metric. This is precisely the local two-level identity used for
nice labels, and follows from the already proved Weyl composition theorem. -/
theorem halfband_fine_metric_eq {X : Type*} (E : ExtMetric X) (hE : E.IsLength)
    (ξ : ℝ) (Gs Gt H : X → ℝ)
    (hs : Continuous ((fun x => Real.exp (-ξ * Gs x)) ∘ E.val))
    (ht : Continuous ((fun x => Real.exp (-ξ * Gt x)) ∘ E.val))
    (hH : Continuous ((fun x => Real.exp (ξ * H x)) ∘ E.val))
    (hband : ∀ x, Gs x - Gt x = H x) :
    (E.weighted (fun x => Real.exp (-ξ * Gs x)) hs (fun _ => Real.exp_pos _)).weighted
        (fun x => Real.exp (ξ * H x))
        (hH.comp (E.continuous_from_weighted _ hs (fun _ => Real.exp_pos _)))
        (fun _ => Real.exp_pos _) =
      E.weighted (fun x => Real.exp (-ξ * Gt x)) ht (fun _ => Real.exp_pos _) := by
  rw [E.weightedMetric_comp hE _ _ hH hs (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)]
  apply ExtMetric.ext
  intro p
  apply E.weightedDistOn_congr_weight univ
  intro x hx
  rw [← Real.exp_add, ← hband x]
  congr 1
  ring

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.upper_mesh_representative_links
#print axioms PositiveQMetric.S14.infinite_mesh_event_of_peierls
#print axioms PositiveQMetric.S14.productBound_of_independent_complete_codes
#print axioms PositiveQMetric.S14.fine_vertex_failure_of_edge_moments
#print axioms PositiveQMetric.S14.halfband_fine_metric_eq
