import ConformalDimension.Hull.Bands
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Measurability of hull data (blueprint A §A2.3 note on `F_*`, §A9.6 (I4); packet PA-1, item 4)

For a fixed `D` with `D.IsLength` and `[ProperSpace D.Space]`:
* joint continuity of `(y, p) ↦ e_y(p)` is `continuous_escLevel_prod` (file `Escape`);
* `{(x, v) : diam_D Σ_v(x) > c}` is Borel in `E × ℝ` (`measurableSet_bigSphereRadii`): for `c ≥ 0` it is the countable
  union of the projections of the compact sets
  `{(x, v, z, z') : z, z' ∈ Σ_v(x), D(z, z') ≥ c + 1/(n+1), |(x, v, z, z')| ≤ m}`;
  hence `x ↦ Leb(I ∩ {v : diam_D Σ_v(x) > c})` is measurable (`measurable_volume_bigSphereRadii`) and
  `{x : F_*(x, j)}` is measurable (`measurableSet_fStar`);
* `(x, ρ) ↦ in_x H°_ρ(x)` is lower semicontinuous (`lowerSemicontinuous_inRad_hullOpen`, `d ≥ 1`) and
  `(x, ρ) ↦ out_x H•_ρ(x)` is upper semicontinuous (`upperSemicontinuous_outRad_hullClosed`); both are Borel.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory

namespace ConformalDimension.Hull

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {D : ContMetric d}

/-! ### `{(x, v) : diam_D Σ_v(x) > c}` is Borel -/

/-- The set of `((x, v), (z, z'))` with `z, z' ∈ Σ_v(x)` and `D(z, z') ≥ r` is closed. -/
theorem isClosed_sphere_pairs (hL : D.IsLength) [ProperSpace D.Space] (r : ℝ) :
    IsClosed {w : (Rd d × ℝ) × (Rd d × Rd d) | w.2.1 ∈ hullSphere D w.1.1 w.1.2 ∧
      w.2.2 ∈ hullSphere D w.1.1 w.1.2 ∧ r ≤ D.1 (w.2.1, w.2.2)} := by
  have he := continuous_escLevel_prod hL (D := D) (cocompact (Rd d))
  have hD := D.continuous_apply
  have h1 : Continuous fun w : (Rd d × ℝ) × (Rd d × Rd d) => escLevel D (cocompact (Rd d)) w.1.1 w.2.1 :=
    he.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have h2 : Continuous fun w : (Rd d × ℝ) × (Rd d × Rd d) => escLevel D (cocompact (Rd d)) w.1.1 w.2.2 :=
    he.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  have h3 : Continuous fun w : (Rd d × ℝ) × (Rd d × Rd d) => D.1 (w.1.1, w.2.1) :=
    hD.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have h4 : Continuous fun w : (Rd d × ℝ) × (Rd d × Rd d) => D.1 (w.1.1, w.2.2) :=
    hD.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  have h5 : Continuous fun w : (Rd d × ℝ) × (Rd d × Rd d) => D.1 (w.2.1, w.2.2) :=
    hD.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
  have hv : Continuous fun w : (Rd d × ℝ) × (Rd d × Rd d) => w.1.2 := continuous_snd.comp continuous_fst
  exact ((isClosed_eq h1 hv).inter (isClosed_eq h3 hv)).inter
    (((isClosed_eq h2 hv).inter (isClosed_eq h4 hv)).inter (isClosed_le continuous_const h5))

/-- `{(x, v) : diam_D Σ_v(x) > c}` is a Borel subset of `E × ℝ`. -/
theorem measurableSet_bigSphereRadii (hL : D.IsLength) [ProperSpace D.Space] (c : ℝ) :
    MeasurableSet {q : Rd d × ℝ | c < dDiam D (hullSphere D q.1 q.2)} := by
  rcases lt_or_ge c 0 with hc | hc
  · have : {q : Rd d × ℝ | c < dDiam D (hullSphere D q.1 q.2)} = univ :=
      eq_univ_of_forall fun q => hc.trans_le (dDiam_nonneg D _)
    rw [this]; exact MeasurableSet.univ
  set T : ℕ → Set ((Rd d × ℝ) × (Rd d × Rd d)) := fun n =>
    {w | w.2.1 ∈ hullSphere D w.1.1 w.1.2 ∧ w.2.2 ∈ hullSphere D w.1.1 w.1.2 ∧
      c + 1 / ((n : ℝ) + 1) ≤ D.1 (w.2.1, w.2.2)} with hT
  have hset : {q : Rd d × ℝ | c < dDiam D (hullSphere D q.1 q.2)} =
      ⋃ n : ℕ, ⋃ m : ℕ, Prod.fst '' (T n ∩ Metric.closedBall 0 m) := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hq
      obtain ⟨z, hz, z', hz', hlt⟩ := exists_lt_metric_of_lt_dDiam D hc hq
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      obtain ⟨m, hm⟩ := exists_nat_ge ‖((q, (z, z')) : (Rd d × ℝ) × (Rd d × Rd d))‖
      refine ⟨n, m, (q, (z, z')), ⟨⟨hz, hz', by linarith⟩, ?_⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hm
    · rintro ⟨n, m, w, ⟨⟨hz, hz', hle⟩, -⟩, rfl⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact lt_of_lt_of_le (by linarith) (hle.trans
        (metric_le_dDiam D (isBounded_image_hullSphere w.1.1 w.1.2) hz hz'))
  rw [hset]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => ?_
  refine IsCompact.measurableSet ?_
  refine IsCompact.image ?_ continuous_fst
  exact (isCompact_closedBall _ _).inter_left (isClosed_sphere_pairs hL _)

/-- `x ↦ Leb(I ∩ {v : diam_D Σ_v(x) > c})` is measurable, for every Borel `I ⊆ ℝ`. -/
theorem measurable_volume_bigSphereRadii (hL : D.IsLength) [ProperSpace D.Space] {I : Set ℝ}
    (hI : MeasurableSet I) (c : ℝ) :
    Measurable fun x : Rd d => volume (I ∩ bigSphereRadii D x c) := by
  have hs : MeasurableSet ((univ ×ˢ I) ∩ {q : Rd d × ℝ | c < dDiam D (hullSphere D q.1 q.2)}) :=
    (MeasurableSet.univ.prod hI).inter (measurableSet_bigSphereRadii hL c)
  have heq : (fun x : Rd d => volume (I ∩ bigSphereRadii D x c)) = fun x => volume (Prod.mk x ⁻¹'
      ((univ ×ˢ I) ∩ {q : Rd d × ℝ | c < dDiam D (hullSphere D q.1 q.2)})) := by
    funext x
    congr 1
    ext v
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and, bigSphereRadii, mem_ofPred_eq]
  rw [heq]
  exact measurable_measure_prodMk_left hs

/-- **`F_*` is measurable**: `{x : F_*(x, j)}` is a Borel set. -/
theorem measurableSet_fStar (hL : D.IsLength) [ProperSpace D.Space] (α ζ R₀ : ℝ) (j : ℤ) :
    MeasurableSet {x : Rd d | FStar D α ζ R₀ j x} :=
  measurableSet_lt measurable_const (measurable_volume_bigSphereRadii hL measurableSet_Icc _)

/-! ### Semicontinuity of the Euclidean radii of hulls -/

/-- `(x, ρ) ↦ in_x H°_ρ(x)` is lower semicontinuous (`d ≥ 1`). -/
theorem lowerSemicontinuous_inRad_hullOpen (hd : 0 < d) (hL : D.IsLength) [ProperSpace D.Space] :
    LowerSemicontinuous fun q : Rd d × ℝ => inRad q.1 (hullOpen D q.1 q.2) := by
  refine lowerSemicontinuous_iff.2 fun q => lowerSemicontinuousAt_iff.2 fun r hr => ?_
  obtain ⟨x, ρ⟩ := q
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact Eventually.of_forall fun q' => hr0.trans_le (inRad_nonneg _ _)
  set s' := (r + inRad x (hullOpen D x ρ)) / 2 with hs'
  have hrs' : r < s' := by rw [hs']; linarith
  have hball : Metric.ball x s' ⊆ hullOpen D x ρ := ball_subset_of_lt_inRad (by rw [hs']; linarith)
  set s := (r + s') / 2 with hs
  have hrs : r < s := by rw [hs]; linarith
  have hss' : s < s' := by rw [hs]; linarith
  have hcb : Metric.closedBall x s ⊆ hullOpen D x ρ :=
    (Metric.closedBall_subset_ball hss').trans hball
  obtain ⟨k₀, hk₀, hmax⟩ := (isCompact_closedBall x s).exists_isMaxOn
    ⟨x, Metric.mem_closedBall_self (by linarith)⟩ (continuous_escLevel hL (cocompact (Rd d)) x).continuousOn
  set M := escLevel D (cocompact (Rd d)) x k₀ with hM
  have hMρ : M < ρ := hcb hk₀
  set δ := (ρ - M) / 3 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  -- eventual conditions near `(x, ρ)`
  have e1 : ∀ᶠ q' : Rd d × ℝ in 𝓝 (x, ρ), D.1 (x, q'.1) < δ :=
    (continuous_fst.tendsto ((x, ρ) : Rd d × ℝ)).eventually (eventually_metric_lt D x hδpos)
  have e2 : ∀ᶠ q' : Rd d × ℝ in 𝓝 (x, ρ), ρ - δ < q'.2 :=
    (continuous_snd.tendsto ((x, ρ) : Rd d × ℝ)).eventually (lt_mem_nhds (by linarith))
  have e3 : ∀ᶠ q' : Rd d × ℝ in 𝓝 (x, ρ), ‖q'.1 - x‖ < s - r := by
    have : ∀ᶠ x' in 𝓝 x, dist x' x < s - r := Metric.ball_mem_nhds x (by linarith)
    filter_upwards [(continuous_fst.tendsto ((x, ρ) : Rd d × ℝ)).eventually this] with q' hq'
    rwa [← dist_eq_norm]
  filter_upwards [e1, e2, e3] with q' h1 h2 h3
  obtain ⟨x', ρ'⟩ := q'
  simp only at h1 h2 h3 ⊢
  obtain ⟨p, hp⟩ := exists_notMem_hullClosed (D := D) hd x' ρ'
  have hp' : p ∉ hullOpen D x' ρ' := fun h => hp (hullOpen_subset_hullClosed x' ρ' h)
  have hsub : Metric.ball x' (s - ‖x' - x‖) ⊆ hullOpen D x' ρ' := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hzx : z ∈ Metric.closedBall x s := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖z - x‖ = ‖(z - x') + (x' - x)‖ := by congr 1; abel
        _ ≤ ‖z - x'‖ + ‖x' - x‖ := norm_add_le _ _
        _ ≤ s := by linarith
    have hez : escLevel D (cocompact (Rd d)) x z ≤ M := hmax hzx
    have hc := escLevel_sub_le_center (D := D) (cocompact (Rd d)) x x' z
    show escLevel D (cocompact (Rd d)) x' z < ρ'
    linarith
  exact lt_of_lt_of_le (by linarith) (le_inRad hp' (by linarith) hsub)

/-- `(x, ρ) ↦ out_x H•_ρ(x)` is upper semicontinuous. -/
theorem upperSemicontinuous_outRad_hullClosed (hL : D.IsLength) [ProperSpace D.Space] :
    UpperSemicontinuous fun q : Rd d × ℝ => outRad q.1 (hullClosed D q.1 q.2) := by
  refine upperSemicontinuous_iff.2 fun q => upperSemicontinuousAt_iff.2 fun R hR => ?_
  obtain ⟨x, ρ⟩ := q
  simp only at hR
  set o := outRad x (hullClosed D x ρ) with ho
  have ho0 : 0 ≤ o := outRad_nonneg _ _
  set R' := (o + R) / 2 with hR'
  have hoR' : o < R' := by rw [hR']; linarith
  have hR'R : R' < R := by rw [hR']; linarith
  have hin : hullClosed D x ρ ⊆ Metric.ball x R' := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_sub_le_outRad (isBounded_hullClosed x ρ) hz).trans_lt hoR'
  -- a margin `δ` with `H•_{ρ+δ}(x) ⊆ B^E_{R'}(x)`
  obtain ⟨δ, hδ, hδsub⟩ : ∃ δ > 0, hullClosed D x (ρ + δ) ⊆ Metric.ball x R' := by
    set K := hullClosed D x (ρ + 1) ∩ (Metric.ball x R')ᶜ with hK
    have hKc : IsCompact K := (isCompact_hullClosed hL x (ρ + 1)).inter_right Metric.isOpen_ball.isClosed_compl
    rcases K.eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun z hz => ?_⟩
      by_contra hzb
      have : z ∈ K := ⟨hz, hzb⟩
      rw [he] at this
      exact this
    · obtain ⟨k₀, hk₀, hmin⟩ := hKc.exists_isMinOn hne (continuous_escLevel hL (cocompact (Rd d)) x).continuousOn
      have hk₀ρ : ρ < escLevel D (cocompact (Rd d)) x k₀ := by
        by_contra hle
        exact hk₀.2 (hin (not_lt.1 hle))
      refine ⟨min 1 ((escLevel D (cocompact (Rd d)) x k₀ - ρ) / 2), lt_min one_pos (by linarith),
        fun z hz => ?_⟩
      by_contra hzb
      have hm1 := min_le_left 1 ((escLevel D (cocompact (Rd d)) x k₀ - ρ) / 2)
      have hzK : z ∈ K := ⟨hullClosed_mono (by linarith) hz, hzb⟩
      have h1 : escLevel D (cocompact (Rd d)) x k₀ ≤ escLevel D (cocompact (Rd d)) x z := hmin hzK
      have h2 : escLevel D (cocompact (Rd d)) x z ≤ ρ + min 1 ((escLevel D (cocompact (Rd d)) x k₀ - ρ) / 2) := hz
      have h3 := min_le_right 1 ((escLevel D (cocompact (Rd d)) x k₀ - ρ) / 2)
      linarith
  -- eventual conditions near `(x, ρ)`
  have e1 : ∀ᶠ q' : Rd d × ℝ in 𝓝 (x, ρ), D.1 (q'.1, x) < δ / 2 := by
    have h := eventually_metric_lt D x (half_pos hδ)
    filter_upwards [(continuous_fst.tendsto ((x, ρ) : Rd d × ℝ)).eventually h] with q' hq'
    rw [D.apply_comm]; exact hq'
  have e2 : ∀ᶠ q' : Rd d × ℝ in 𝓝 (x, ρ), q'.2 < ρ + δ / 2 :=
    (continuous_snd.tendsto ((x, ρ) : Rd d × ℝ)).eventually (gt_mem_nhds (by linarith))
  have e3 : ∀ᶠ q' : Rd d × ℝ in 𝓝 (x, ρ), ‖q'.1 - x‖ < (R - R') / 2 := by
    have : ∀ᶠ x' in 𝓝 x, dist x' x < (R - R') / 2 := Metric.ball_mem_nhds x (by linarith)
    filter_upwards [(continuous_fst.tendsto ((x, ρ) : Rd d × ℝ)).eventually this] with q' hq'
    rwa [← dist_eq_norm]
  filter_upwards [e1, e2, e3] with q' h1 h2 h3
  obtain ⟨x', ρ'⟩ := q'
  simp only at h1 h2 h3 ⊢
  have hsub : hullClosed D x' ρ' ⊆ Metric.ball x R' :=
    (hullClosed_subset_hullClosed_center (x := x') (x' := x) (ρ' := ρ + δ) (by linarith)).trans hδsub
  refine lt_of_le_of_lt (outRad_le (r := R' + (R - R') / 2) (by linarith) fun z hz => ?_) (by linarith)
  have hz' := hsub hz
  rw [Metric.mem_ball, dist_eq_norm] at hz'
  calc ‖z - x'‖ = ‖(z - x) + (x - x')‖ := by congr 1; abel
    _ ≤ ‖z - x‖ + ‖x - x'‖ := norm_add_le _ _
    _ ≤ R' + (R - R') / 2 := by rw [norm_sub_rev x x']; linarith

/-- `(x, ρ) ↦ in_x H°_ρ(x)` is Borel (`d ≥ 1`). -/
theorem measurable_inRad_hullOpen (hd : 0 < d) (hL : D.IsLength) [ProperSpace D.Space] :
    Measurable fun q : Rd d × ℝ => inRad q.1 (hullOpen D q.1 q.2) :=
  (lowerSemicontinuous_inRad_hullOpen hd hL).measurable

/-- `(x, ρ) ↦ out_x H•_ρ(x)` is Borel. -/
theorem measurable_outRad_hullClosed (hL : D.IsLength) [ProperSpace D.Space] :
    Measurable fun q : Rd d × ℝ => outRad q.1 (hullClosed D q.1 q.2) :=
  (upperSemicontinuous_outRad_hullClosed hL).measurable

end ConformalDimension.Hull
