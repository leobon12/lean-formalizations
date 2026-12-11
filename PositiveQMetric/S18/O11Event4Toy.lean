import PositiveQMetric.S18.T18F4Obligations
import PositiveQMetric.S18.T18O8F4

/-!
# O11-Event4, part 2: a Euclidean rule with the Weyl identity at the zero field

Tools for the counterexample of `S18/O11Event4False.lean`:

* segments of the Euclidean metric `t18o11M d` (O8-F4's `t18o8EuclidMetric`): Lipschitz, length
  `≤ |y − x|`, internal and weighted distances along a segment inside a set;
* `t18o11M_isLength`, `t18o11M_val_continuous`: the Euclidean metric is a length metric with
  continuous identity;
* `t18o11_weighted_lsc`: the Euclidean metric weighted by a continuous positive weight is lower
  semicontinuous, so it is an `LSCMetric` (`t18o11WM`);
* **`t18o11Rule p`**: the rule equal to the Euclidean metric at the zero field and to its Weyl
  perturbation `e^{ξ f}` at `addFun 0 f`; **`t18o11Rule_goodField`**: `0 ∈ s18GoodField p (t18o11Rule p)`;
* the cubical collar `{s ≤ ρ(· − z) ≤ 2s}` has internal Euclidean diameter `≤ 24 √d s`
  (`t18o11_collar_internal_le`; six axis segments through the hubs `z ± (3s/2) e_i`).
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

section Toy

variable {d : ℕ}

/-- The Euclidean extended metric on `Space d`. -/
abbrev t18o11M (d : ℕ) : ExtMetric (Space d) := (t18o8EuclidMetric d).toExtMetric

theorem t18o11M_apply (x y : Space d) : t18o11M d (x, y) = edist x y := rfl

/-- The affine segment from `x` to `y`. -/
def t18o11Seg (x y : Space d) : ℝ → Space d := fun t => x + t • (y - x)

@[simp] theorem t18o11Seg_zero (x y : Space d) : t18o11Seg x y 0 = x := by simp [t18o11Seg]

@[simp] theorem t18o11Seg_one (x y : Space d) : t18o11Seg x y 1 = y := by simp [t18o11Seg]

theorem t18o11_edist_seg (x y : Space d) (s t : ℝ) :
    edist (t18o11Seg x y s) (t18o11Seg x y t) = ‖y - x‖₊ * edist s t := by
  simp only [t18o11Seg, edist_add_left]
  rw [edist_eq_enorm_sub, edist_eq_enorm_sub, ← sub_smul, enorm_smul, mul_comm]
  rfl

theorem t18o11_seg_lip (x y : Space d) :
    LipschitzWith ‖y - x‖₊ ((t18o11M d).pt ∘ t18o11Seg x y) := by
  intro s t
  show edist (t18o11Seg x y s) (t18o11Seg x y t) ≤ _
  rw [t18o11_edist_seg]

theorem t18o11_seg_curve (x y : Space d) : (t18o11M d).IsCurve (t18o11Seg x y) 0 1 :=
  ⟨zero_le_one, (t18o11_seg_lip x y).continuous.continuousOn⟩

theorem t18o11_seg_len (x y : Space d) : (t18o11M d).len (t18o11Seg x y) 0 1 ≤ edist x y := by
  have h := ((t18o11_seg_lip x y).lipschitzOnWith (s := Icc (0 : ℝ) 1)).comp_eVariationOn_le
    (g := id) (s := Icc (0 : ℝ) 1) (fun u hu => hu)
  simp only [Function.comp_id, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one,
    mul_one] at h
  calc (t18o11M d).len (t18o11Seg x y) 0 1
      = eVariationOn ((t18o11M d).pt ∘ t18o11Seg x y) (Icc 0 1) := rfl
    _ ≤ ‖y - x‖₊ := h
    _ = edist x y := by rw [edist_comm, edist_eq_enorm_sub]; rfl

/-- Internal distance in `U` is at most the length of a segment inside `U`. -/
theorem t18o11_internal_le_seg (U : Set (Space d)) (a b : U)
    (hU : MapsTo (t18o11Seg a.1 b.1) (Icc 0 1) U) :
    (t18o11M d).internal U (a, b) ≤ edist a.1 b.1 := by
  have h := (t18o11M d).internal_le_len U (t18o11_seg_curve a.1 b.1) hU
  have e : ∀ (p q : Space d) (hp : p ∈ U) (hq : q ∈ U), p = a.1 → q = b.1 →
      (t18o11M d).internal U (⟨p, hp⟩, ⟨q, hq⟩) = (t18o11M d).internal U (a, b) := by
    rintro p q hp hq rfl rfl
    rfl
  rw [e _ _ _ _ (t18o11Seg_zero _ _) (t18o11Seg_one _ _)] at h
  exact h.trans (t18o11_seg_len _ _)

/-- Weighted distance in `U` along a segment inside `U` on which the weight is `≤ B`. -/
theorem t18o11_weighted_le_seg (w : Space d → ℝ) (U : Set (Space d)) (x y : Space d) {B : ℝ}
    (hU : MapsTo (t18o11Seg x y) (Icc 0 1) U)
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, w (t18o11Seg x y t) ≤ B) :
    (t18o11M d).weightedDistOn w U (x, y) ≤ ENNReal.ofReal B * edist x y := by
  have h := (t18o11M d).weightedDistOn_le_weightedLen w U (t18o11_seg_curve x y) hU
  rw [t18o11Seg_zero, t18o11Seg_one] at h
  refine h.trans ((weightedLength_le_ofReal_mul_curveLength (fun s hs => hB s hs)).trans ?_)
  exact mul_le_mul' le_rfl (t18o11_seg_len x y)

/-- The Euclidean metric is a length metric. -/
theorem t18o11M_isLength (d : ℕ) : (t18o11M d).IsLength := by
  intro x y
  apply le_antisymm
  · have h := internalEDist_le_curveLength (Y := univ) zero_le_one
      (t18o11_seg_curve x y).2 (fun _ _ => mem_univ _)
    simp only [Function.comp_apply, t18o11Seg_zero, t18o11Seg_one] at h
    exact h.trans (t18o11_seg_len x y)
  · exact edist_le_internalEDist (X := (t18o11M d).Space) univ ((t18o11M d).pt x)
      ((t18o11M d).pt y)

/-- The identity from the Euclidean metric space is continuous. -/
theorem t18o11M_val_continuous (d : ℕ) : Continuous (t18o11M d).val := by
  apply LipschitzWith.continuous (K := 1)
  intro a b
  rw [ENNReal.coe_one, one_mul]
  exact le_rfl

/-- **The Euclidean metric weighted by a continuous positive weight is lower semicontinuous.** -/
theorem t18o11_weighted_lsc (w : Space d → ℝ) (hw : Continuous w) (hpos : ∀ x, 0 < w x) :
    LowerSemicontinuous (fun q : Space d × Space d => (t18o11M d).weightedDistOn w univ q) := by
  set Wm := (t18o11M d).weighted w (hw.comp (t18o11M_val_continuous d)) hpos with hWm
  have hWapp : ∀ q, (t18o11M d).weightedDistOn w univ q = Wm q := fun _ => rfl
  -- near every point the weighted distance to it is small
  have hloc : ∀ (z₀ : Space d) (ε : ℝ≥0∞), 0 < ε →
      ∀ᶠ z in 𝓝 z₀, (t18o11M d).weightedDistOn w univ (z₀, z) < ε := by
    intro z₀ ε hε
    set B : ℝ := w z₀ + 1 with hB
    have hnear : ∀ᶠ z in 𝓝 z₀, w z < B :=
      (hw.continuousAt).eventually (gt_mem_nhds (by linarith))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
    have ht : Tendsto (fun z => ENNReal.ofReal B * edist z₀ z) (𝓝 z₀)
        (𝓝 (ENNReal.ofReal B * edist z₀ z₀)) :=
      ENNReal.Tendsto.const_mul (tendsto_const_nhds.edist tendsto_id)
        (Or.inr ENNReal.ofReal_ne_top)
    rw [edist_self, mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hε), Metric.ball_mem_nhds z₀ hδ] with z hz hzb
    refine lt_of_le_of_lt (t18o11_weighted_le_seg w univ z₀ z (fun _ _ => mem_univ _)
      (fun t ht => ?_)) hz
    have hconv := (convex_ball z₀ δ).segment_subset (Metric.mem_ball_self hδ) hzb
    have hmem : t18o11Seg z₀ z t ∈ Metric.ball z₀ δ := by
      apply hconv
      refine ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, ?_⟩
      simp only [t18o11Seg]
      rw [smul_sub, sub_smul, one_smul]
      abel
    exact (hball _ hmem).le
  rintro ⟨x₀, y₀⟩ a ha
  obtain ⟨r, hr0, har⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 ha
  have hr2 : (0 : ℝ≥0∞) < (r : ℝ≥0∞) / 2 :=
    ENNReal.half_pos (ENNReal.coe_ne_zero.mpr hr0.ne')
  have h1 := (continuous_fst.tendsto (x₀, y₀)).eventually (hloc x₀ _ hr2)
  have h2 := (continuous_snd.tendsto (x₀, y₀)).eventually (hloc y₀ _ hr2)
  filter_upwards [h1, h2] with q hq1 hq2
  have ha_top : a ≠ ⊤ := ne_top_of_lt ha
  by_contra hle
  push_neg at hle
  have htri : Wm (x₀, y₀) ≤ Wm (x₀, q.1) + Wm (q.1, q.2) + Wm (q.2, y₀) :=
    (Wm.triangle x₀ q.2 y₀).trans (add_le_add (Wm.triangle x₀ q.1 q.2) le_rfl)
  rw [← hWapp, ← hWapp, ← hWapp, ← hWapp] at htri
  have hsym : (t18o11M d).weightedDistOn w univ (q.2, y₀) =
      (t18o11M d).weightedDistOn w univ (y₀, q.2) := by
    rw [hWapp, hWapp]; exact Wm.comm _ _
  rw [hsym] at htri
  have hsum : (t18o11M d).weightedDistOn w univ (x₀, q.1) +
      (t18o11M d).weightedDistOn w univ (y₀, q.2) < (r : ℝ≥0∞) := by
    calc _ < (r : ℝ≥0∞) / 2 + (r : ℝ≥0∞) / 2 := ENNReal.add_lt_add hq1 hq2
      _ = r := ENNReal.add_halves _
  have : (t18o11M d).weightedDistOn w univ (x₀, y₀) < a + r := by
    calc (t18o11M d).weightedDistOn w univ (x₀, y₀)
        ≤ (t18o11M d).weightedDistOn w univ (x₀, q.1) +
            (t18o11M d).weightedDistOn w univ (q.1, q.2) +
            (t18o11M d).weightedDistOn w univ (y₀, q.2) := htri
      _ ≤ (t18o11M d).weightedDistOn w univ (x₀, q.1) + a +
            (t18o11M d).weightedDistOn w univ (y₀, q.2) := by gcongr
      _ = a + ((t18o11M d).weightedDistOn w univ (x₀, q.1) +
            (t18o11M d).weightedDistOn w univ (y₀, q.2)) := by ring
      _ < a + r := ENNReal.add_lt_add_left ha_top hsum
  exact absurd har (not_lt.mpr this.le)

/-- The weighted Euclidean metric as an `LSCMetric`. -/
def t18o11WM (w : Space d → ℝ) (hw : Continuous w) (hpos : ∀ x, 0 < w x) :
    LSCMetric (Space d) :=
  ⟨fun q => (t18o11M d).weightedDistOn w univ q,
    ((t18o11M d).weighted w (hw.comp (t18o11M_val_continuous d)) hpos).isExtMetric,
    t18o11_weighted_lsc w hw hpos⟩

theorem t18o11WM_apply (w : Space d → ℝ) (hw : Continuous w) (hpos : ∀ x, 0 < w x)
    (q : Space d × Space d) : t18o11WM w hw hpos q = (t18o11M d).weightedDistOn w univ q := rfl

end Toy

/-! ## The rule -/

open Classical in
/-- **The toy rule**: the Euclidean metric at the zero field, its Weyl perturbation by `e^{ξ f}`
at `addFun 0 f`, the Euclidean metric elsewhere. -/
def t18o11Rule (p : Parameters) : Rule p := fun g =>
  if g = 0 then t18o8EuclidMetric p.d
  else if h : ∃ f : C(Space p.d, ℝ), g = addFun 0 f then
    t18o11WM (fun z => Real.exp (p.ξ.1 * (Classical.choose h) z))
      (Real.continuous_exp.comp (continuous_const.mul (Classical.choose h).continuous))
      (fun _ => Real.exp_pos _)
  else t18o8EuclidMetric p.d

theorem t18o11Rule_zero (p : Parameters) : t18o11Rule p 0 = t18o8EuclidMetric p.d := by
  simp [t18o11Rule]

theorem t18o11_addFun_zero_eq {d : ℕ} {f g : C(Space d, ℝ)}
    (h : addFun (0 : Distribution d) f = addFun 0 g) : f = g := by
  apply ofCont_injective
  simpa [addFun] using h

/-- **The zero field is good for the toy rule**: the Weyl identity at `0` for every continuous `f`,
the length property and continuity of the identity. -/
theorem t18o11Rule_goodField (p : Parameters) :
    (0 : Distribution p.d) ∈ s18GoodField p (t18o11Rule p) := by
  refine ⟨fun f x y => ?_, ?_, ?_⟩
  · rw [t18o11Rule_zero]
    by_cases hf : addFun (0 : Distribution p.d) f = 0
    · have hf0 : f = 0 := by
        apply t18o11_addFun_zero_eq
        rw [hf, addFun_zero]
      subst hf0
      rw [hf, t18o11Rule_zero]
      have hw : (t18o11M p.d).weightedDistOn
            (fun z => Real.exp (p.ξ.1 * (0 : C(Space p.d, ℝ)) z)) univ (x, y) =
          (t18o11M p.d).weightedDistOn (fun _ => (1 : ℝ)) univ (x, y) :=
        (t18o11M p.d).weightedDistOn_congr_weight univ (fun z _ => by simp) (x, y)
      have hc := (t18o11M p.d).weightedDistOn_const univ (c := 1) one_pos
        ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩
      have hl := (t18o11M p.d).internal_univ (t18o11M_isLength p.d) x y
      show t18o11M p.d (x, y) = _
      rw [hw]
      rw [ENNReal.ofReal_one, one_mul, hl] at hc
      exact hc.symm
    · have hex : ∃ f' : C(Space p.d, ℝ), addFun (0 : Distribution p.d) f = addFun 0 f' := ⟨f, rfl⟩
      have hspec := Classical.choose_spec hex
      have heq : Classical.choose hex = f := (t18o11_addFun_zero_eq hspec).symm
      simp only [t18o11Rule, if_neg hf, dif_pos hex]
      rw [t18o11WM_apply, heq]
  · rw [t18o11Rule_zero]
    exact t18o11M_isLength p.d
  · rw [t18o11Rule_zero]
    exact t18o11M_val_continuous p.d

/-! ## Cubical radius by coordinates -/

section Coord

variable {d : ℕ}

theorem t18o11_abs_le_cr (v : Space d) (i : Fin d) : |v i| ≤ cubicalRadius v := by
  have := norm_le_pi_norm (fun j => v j) i
  rwa [Real.norm_eq_abs] at this

theorem t18o11_cr_le_of (v : Space d) {m : ℝ} (hm : 0 ≤ m) (h : ∀ i, |v i| ≤ m) :
    cubicalRadius v ≤ m := by
  unfold cubicalRadius
  refine (pi_norm_le_iff_of_nonneg hm).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact h i

theorem t18o11_exists_coord (v : Space d) {s : ℝ} (hs : 0 < s) (h : s ≤ cubicalRadius v) :
    ∃ i, s ≤ |v i| := by
  by_contra hc
  push_neg at hc
  have : cubicalRadius v < s := by
    unfold cubicalRadius
    refine (pi_norm_lt_iff hs).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact hc i
  linarith

theorem t18o11_cr_sub_le (a b : Space d) :
    cubicalRadius (a - b) ≤ cubicalRadius a + cubicalRadius b := by
  unfold cubicalRadius
  have : (fun i => (a - b) i) = (fun i => a i) - (fun i => b i) := by
    funext i; simp
  rw [this]
  exact norm_sub_le _ _

/-- The cubical collar `s ≤ ρ(· − z) ≤ 2s`. -/
def t18o11Col (z : Space d) (s : ℝ) : Set (Space d) :=
  {w | s ≤ cubicalRadius (w - z) ∧ cubicalRadius (w - z) ≤ 2 * s}

/-- A segment along which one coordinate keeps a sign and modulus `≥ s`, between points of the
cube `ρ(· − z) ≤ 2s`, stays in the collar. -/
theorem t18o11_seg_mem_col (z p q : Space d) {s σ : ℝ} (hs : 0 < s) (hσ : |σ| = 1) (i : Fin d)
    (hpi : s ≤ σ * (p - z) i) (hqi : s ≤ σ * (q - z) i)
    (hp : cubicalRadius (p - z) ≤ 2 * s) (hq : cubicalRadius (q - z) ≤ 2 * s) :
    MapsTo (t18o11Seg p q) (Icc 0 1) (t18o11Col z s) := by
  intro t ht
  have hcoord : ∀ k, (t18o11Seg p q t - z) k = (1 - t) * (p - z) k + t * (q - z) k := by
    intro k
    simp only [t18o11Seg, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ (t18o11_abs_le_cr _ i)
    rw [hcoord]
    have h1 : σ * ((1 - t) * (p - z) i + t * (q - z) i) ≥ s := by
      have : σ * ((1 - t) * (p - z) i + t * (q - z) i) =
          (1 - t) * (σ * (p - z) i) + t * (σ * (q - z) i) := by ring
      rw [this]
      nlinarith [ht.1, ht.2]
    calc s ≤ σ * ((1 - t) * (p - z) i + t * (q - z) i) := h1
      _ ≤ |σ * ((1 - t) * (p - z) i + t * (q - z) i)| := le_abs_self _
      _ = |(1 - t) * (p - z) i + t * (q - z) i| := by rw [abs_mul, hσ, one_mul]
  · refine t18o11_cr_le_of _ (by linarith) fun k => ?_
    rw [hcoord]
    have hpk := (t18o11_abs_le_cr (p - z) k).trans hp
    have hqk := (t18o11_abs_le_cr (q - z) k).trans hq
    calc |(1 - t) * (p - z) k + t * (q - z) k|
        ≤ |(1 - t) * (p - z) k| + |t * (q - z) k| := abs_add_le _ _
      _ = (1 - t) * |(p - z) k| + t * |(q - z) k| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
      _ ≤ (1 - t) * (2 * s) + t * (2 * s) := by
          gcongr
          · linarith [ht.2]
          · exact ht.1
      _ = 2 * s := by ring

/-- Points of the collar are at Euclidean distance `≤ 4 √d s`. -/
theorem t18o11_col_edist_le (z p q : Space d) {s : ℝ} (hp : p ∈ t18o11Col z s)
    (hq : q ∈ t18o11Col z s) : edist p q ≤ ENNReal.ofReal (4 * Real.sqrt d * s) := by
  rw [edist_dist, dist_eq_norm]
  apply ENNReal.ofReal_le_ofReal
  have h1 := norm_le_sqrt_mul_cubicalRadius (p - q)
  have h2 : cubicalRadius (p - q) ≤ 4 * s := by
    have : p - q = (p - z) - (q - z) := by abel
    rw [this]
    linarith [t18o11_cr_sub_le (p - z) (q - z), hp.2, hq.2]
  calc ‖p - q‖ ≤ Real.sqrt d * cubicalRadius (p - q) := h1
    _ ≤ Real.sqrt d * (4 * s) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = 4 * Real.sqrt d * s := by ring

/-- The hub `z + (σ · 3s/2) e_i`. -/
def t18o11Hub (z : Space d) (s σ : ℝ) (i : Fin d) : Space d :=
  z + EuclideanSpace.single i (σ * (3 * s / 2))

/-- The corner `z + (σ · 3s/2) e_i + (τ · 3s/2) e_k`. -/
def t18o11Corner (z : Space d) (s σ τ : ℝ) (i k : Fin d) : Space d :=
  z + EuclideanSpace.single i (σ * (3 * s / 2)) + EuclideanSpace.single k (τ * (3 * s / 2))

theorem t18o11_hub_coord (z : Space d) (s σ : ℝ) (i j : Fin d) :
    (t18o11Hub z s σ i - z) j = if j = i then σ * (3 * s / 2) else 0 := by
  simp [t18o11Hub, PiLp.single_apply]

theorem t18o11_corner_coord (z : Space d) (s σ τ : ℝ) (i k j : Fin d) :
    (t18o11Corner z s σ τ i k - z) j =
      (if j = i then σ * (3 * s / 2) else 0) + (if j = k then τ * (3 * s / 2) else 0) := by
  simp [t18o11Corner, PiLp.single_apply]
  ring

theorem t18o11_sign_abs {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : |σ| = 1 := by
  rcases hσ with rfl | rfl <;> simp

theorem t18o11_hub_cr (z : Space d) {s σ : ℝ} (hs : 0 < s) (hσ : σ = 1 ∨ σ = -1) (i : Fin d) :
    cubicalRadius (t18o11Hub z s σ i - z) ≤ 2 * s := by
  refine t18o11_cr_le_of _ (by linarith) fun j => ?_
  rw [t18o11_hub_coord]
  split_ifs
  · rw [abs_mul, t18o11_sign_abs hσ, one_mul, abs_of_pos (by linarith)]; linarith
  · simp; linarith

theorem t18o11_hub_mem (z : Space d) {s σ : ℝ} (hs : 0 < s) (hσ : σ = 1 ∨ σ = -1) (i : Fin d) :
    t18o11Hub z s σ i ∈ t18o11Col z s := by
  refine ⟨?_, t18o11_hub_cr z hs hσ i⟩
  refine le_trans ?_ (t18o11_abs_le_cr _ i)
  rw [t18o11_hub_coord, if_pos rfl, abs_mul, t18o11_sign_abs hσ, one_mul, abs_of_pos (by linarith)]
  linarith

theorem t18o11_corner_cr (z : Space d) {s σ τ : ℝ} (hs : 0 < s) (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = -1) {i k : Fin d} (hik : i ≠ k) :
    cubicalRadius (t18o11Corner z s σ τ i k - z) ≤ 2 * s := by
  refine t18o11_cr_le_of _ (by linarith) fun j => ?_
  rw [t18o11_corner_coord]
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl, if_neg hik, add_zero, abs_mul, t18o11_sign_abs hσ, one_mul,
      abs_of_pos (by linarith)]
    linarith
  · rw [if_neg hji, zero_add]
    split_ifs
    · rw [abs_mul, t18o11_sign_abs hτ, one_mul, abs_of_pos (by linarith)]; linarith
    · simp; linarith

theorem t18o11_corner_mem (z : Space d) {s σ τ : ℝ} (hs : 0 < s) (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = -1) {i k : Fin d} (hik : i ≠ k) :
    t18o11Corner z s σ τ i k ∈ t18o11Col z s := by
  refine ⟨?_, t18o11_corner_cr z hs hσ hτ hik⟩
  refine le_trans ?_ (t18o11_abs_le_cr _ i)
  rw [t18o11_corner_coord, if_pos rfl, if_neg hik, add_zero, abs_mul, t18o11_sign_abs hσ,
    one_mul, abs_of_pos (by linarith)]
  linarith

/-- One hop: a segment inside the collar costs at most `4 √d s`. -/
theorem t18o11_hop (z : Space d) {s : ℝ} (a b : t18o11Col z s)
    (hU : MapsTo (t18o11Seg a.1 b.1) (Icc 0 1) (t18o11Col z s)) :
    (t18o11M d).internal (t18o11Col z s) (a, b) ≤ ENNReal.ofReal (4 * Real.sqrt d * s) :=
  (t18o11_internal_le_seg _ a b hU).trans (t18o11_col_edist_le z a.1 b.1 a.2 b.2)

theorem t18o11_sigma_mul_self {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

/-- A point of the collar reaches a hub in one hop. -/
theorem t18o11_point_hub (z : Space d) {s : ℝ} (hs : 0 < s) (v : t18o11Col z s) :
    ∃ (i : Fin d) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1),
      (t18o11M d).internal (t18o11Col z s)
        (v, ⟨t18o11Hub z s σ i, t18o11_hub_mem z hs hσ i⟩) ≤
        ENNReal.ofReal (4 * Real.sqrt d * s) := by
  obtain ⟨i, hi⟩ := t18o11_exists_coord (v.1 - z) hs v.2.1
  have hσ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ s ≤ σ * (v.1 - z) i := by
    rcases le_abs'.1 hi with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  obtain ⟨σ, hσ, hσv⟩ := hσ
  refine ⟨i, σ, hσ, t18o11_hop z _ _ ?_⟩
  refine t18o11_seg_mem_col z _ _ hs (t18o11_sign_abs hσ) i hσv ?_ v.2.2 (t18o11_hub_cr z hs hσ i)
  rw [t18o11_hub_coord, if_pos rfl, ← mul_assoc, t18o11_sigma_mul_self hσ, one_mul]
  linarith

/-- Two hubs on different axes are joined in two hops. -/
theorem t18o11_hub_hub_ne (z : Space d) {s σ τ : ℝ} (hs : 0 < s) (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = -1) {i k : Fin d} (hik : i ≠ k) :
    (t18o11M d).internal (t18o11Col z s)
      (⟨t18o11Hub z s σ i, t18o11_hub_mem z hs hσ i⟩, ⟨t18o11Hub z s τ k, t18o11_hub_mem z hs hτ k⟩)
      ≤ 2 * ENNReal.ofReal (4 * Real.sqrt d * s) := by
  set c : t18o11Col z s := ⟨t18o11Corner z s σ τ i k, t18o11_corner_mem z hs hσ hτ hik⟩
  have h1 : (t18o11M d).internal (t18o11Col z s)
      (⟨t18o11Hub z s σ i, t18o11_hub_mem z hs hσ i⟩, c) ≤
        ENNReal.ofReal (4 * Real.sqrt d * s) := by
    refine t18o11_hop z _ _ ?_
    refine t18o11_seg_mem_col z _ _ hs (t18o11_sign_abs hσ) i ?_ ?_ (t18o11_hub_cr z hs hσ i)
      (t18o11_corner_cr z hs hσ hτ hik)
    · rw [t18o11_hub_coord, if_pos rfl, ← mul_assoc, t18o11_sigma_mul_self hσ, one_mul]
      linarith
    · show s ≤ σ * (t18o11Corner z s σ τ i k - z) i
      rw [t18o11_corner_coord, if_pos rfl, if_neg hik, add_zero, ← mul_assoc,
        t18o11_sigma_mul_self hσ, one_mul]
      linarith
  have h2 : (t18o11M d).internal (t18o11Col z s)
      (c, ⟨t18o11Hub z s τ k, t18o11_hub_mem z hs hτ k⟩) ≤
        ENNReal.ofReal (4 * Real.sqrt d * s) := by
    refine t18o11_hop z _ _ ?_
    refine t18o11_seg_mem_col z _ _ hs (t18o11_sign_abs hτ) k ?_ ?_
      (t18o11_corner_cr z hs hσ hτ hik) (t18o11_hub_cr z hs hτ k)
    · show s ≤ τ * (t18o11Corner z s σ τ i k - z) k
      rw [t18o11_corner_coord, if_neg (Ne.symm hik), if_pos rfl, zero_add, ← mul_assoc,
        t18o11_sigma_mul_self hτ, one_mul]
      linarith
    · rw [t18o11_hub_coord, if_pos rfl, ← mul_assoc, t18o11_sigma_mul_self hτ, one_mul]
      linarith
  calc _ ≤ _ := (t18o11M d).internal_triangle _ _ c _
    _ ≤ ENNReal.ofReal (4 * Real.sqrt d * s) + ENNReal.ofReal (4 * Real.sqrt d * s) :=
        add_le_add h1 h2
    _ = 2 * ENNReal.ofReal (4 * Real.sqrt d * s) := (two_mul _).symm

/-- Any two hubs are joined in at most four hops (`d ≥ 2`). -/
theorem t18o11_hub_hub (z : Space d) (hd : 2 ≤ d) {s σ τ : ℝ} (hs : 0 < s)
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (i k : Fin d) :
    (t18o11M d).internal (t18o11Col z s)
      (⟨t18o11Hub z s σ i, t18o11_hub_mem z hs hσ i⟩, ⟨t18o11Hub z s τ k, t18o11_hub_mem z hs hτ k⟩)
      ≤ 4 * ENNReal.ofReal (4 * Real.sqrt d * s) := by
  have hE : 2 * ENNReal.ofReal (4 * Real.sqrt d * s) ≤ 4 * ENNReal.ofReal (4 * Real.sqrt d * s) := by
    gcongr; norm_num
  by_cases hik : i = k
  · subst hik
    -- an axis different from `i`
    obtain ⟨l, hl⟩ : ∃ l : Fin d, l ≠ i := by
      by_cases h0 : i.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => h0 (by rw [← h])⟩
    have hone : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
    calc _ ≤ _ := (t18o11M d).internal_triangle _ _
          ⟨t18o11Hub z s 1 l, t18o11_hub_mem z hs hone l⟩ _
      _ ≤ 2 * ENNReal.ofReal (4 * Real.sqrt d * s) + 2 * ENNReal.ofReal (4 * Real.sqrt d * s) :=
          add_le_add (t18o11_hub_hub_ne z hs hσ hone (Ne.symm hl))
            (t18o11_hub_hub_ne z hs hone hτ hl)
      _ = 4 * ENNReal.ofReal (4 * Real.sqrt d * s) := by ring
  · exact (t18o11_hub_hub_ne z hs hσ hτ hik).trans hE

/-- **The collar's internal Euclidean diameter is `≤ 24 √d s`** (`d ≥ 2`). -/
theorem t18o11_collar_internal_le (z : Space d) (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (a b : t18o11Col z s) :
    (t18o11M d).internal (t18o11Col z s) (a, b) ≤ ENNReal.ofReal (24 * Real.sqrt d * s) := by
  obtain ⟨i, σ, hσ, ha⟩ := t18o11_point_hub z hs a
  obtain ⟨k, τ, hτ, hb⟩ := t18o11_point_hub z hs b
  rw [(t18o11M d).internal_comm] at hb
  have hhh := t18o11_hub_hub z hd hs hσ hτ i k
  set E := ENNReal.ofReal (4 * Real.sqrt d * s)
  have hE6 : 6 * E = ENNReal.ofReal (24 * Real.sqrt d * s) := by
    simp only [E]
    rw [show (24 : ℝ) * Real.sqrt d * s = 6 * (4 * Real.sqrt d * s) by ring,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6), ENNReal.ofReal_ofNat]
  calc (t18o11M d).internal (t18o11Col z s) (a, b)
      ≤ _ := (t18o11M d).internal_triangle _ _ ⟨t18o11Hub z s σ i, t18o11_hub_mem z hs hσ i⟩ _
    _ ≤ E + _ := add_le_add ha le_rfl
    _ ≤ E + ((t18o11M d).internal (t18o11Col z s)
          (⟨t18o11Hub z s σ i, t18o11_hub_mem z hs hσ i⟩,
            ⟨t18o11Hub z s τ k, t18o11_hub_mem z hs hτ k⟩) + E) :=
        add_le_add le_rfl (((t18o11M d).internal_triangle _ _ _ _).trans (add_le_add le_rfl hb))
    _ ≤ E + (4 * E + E) := add_le_add le_rfl (add_le_add hhh le_rfl)
    _ = 6 * E := by ring
    _ = _ := hE6

end Coord

end PositiveQMetric

#print axioms PositiveQMetric.t18o11Rule_goodField
#print axioms PositiveQMetric.t18o11_collar_internal_le
