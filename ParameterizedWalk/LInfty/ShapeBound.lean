import ParameterizedWalk.LInfty.Iteration
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The bound under the shape condition (Paper Thm 5.4), abstract form

Blueprint W3 Theorem 5.4, for a set `A` of cells, data `f`, killing `b` and vertex values `φ`, with the energy estimate
(Cor 4.G) and the solvability of the discrete problem on subsets of `A` (Lemma 4.D(f)) as hypotheses;
`LInfty/Convergence.lean` discharges them.

* `CellEnergyBound`: the conclusion (5.C1) of Cor 4.G;
* `abs_sub_le_of_shape`: (5.27), `|u_D - φ| ≤ C ε^{1-δ̄} log(1/ε)` on `A`.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk CellGeometry

variable {d : ℕ} {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {b : T.V → ℝ≥0} {A : Set T.V}
  {f φ : T.V → ℝ}

/-- The energy estimate (5.C1): for `W ⊆ A` and a discrete solution `u` on `W`, equal to `φ` off `W`, and an effective mesh
bound `e ≤ 1` of `W`, `𝓔_W(u - φ) ≤ Γ e^{2θ} 𝒜(W)`, where `θ = 1 - δ̄` (Cor 4.G). -/
def CellEnergyBound (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T) (b : T.V → ℝ≥0) (A : Set T.V)
    (f φ : T.V → ℝ) (Γ θ : ℝ) : Prop :=
  ∀ W ⊆ A, ∀ u, IsDiscreteSolution T hfin b W f u → (∀ v ∉ W, u v = φ v) → ∀ e, IsEffectiveMeshBound T W e →
    e ≤ 1 → cellEnergy T hfin b W (u - φ) ≤ ENNReal.ofReal (Γ * e ^ (2 * θ)) * massArea T b W

/-- A bound of `diam(Q_v)` on `W` bounds the effective mesh (4.1a). -/
lemma isEffectiveMeshBound_of_ediam_starCell {W : Set T.V} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ v ∈ W, Metric.ediam (starCell T v) ≤ ENNReal.ofReal e) : IsEffectiveMeshBound T W e := by
  have hdist : ∀ v ∈ W, ∀ x ∈ starCell T v, ∀ y ∈ starCell T v, dist x y ≤ e := fun v hv x hx y hy => by
    rw [← ENNReal.ofReal_le_ofReal_iff he, ← edist_dist]
    exact (Metric.edist_le_ediam_of_mem hx hy).trans (h v hv)
  refine ⟨he, fun v hv x hx y hy => hdist v hv x (Or.inl hx) y (Or.inl hy), fun v hv w hw y hy => ?_⟩
  have hwn : w ∈ T.neighbors v := hw
  exact hdist v hv y (Or.inr (mem_iUnion₂.2 ⟨w, hwn, Or.inl (T.toTilingData.facet_subset_cellPyramid v w hy)⟩))
    _ (Or.inr (mem_iUnion₂.2 ⟨w, hwn, Or.inr (T.toTilingData.pos_mem_cellPyramid w v)⟩))

/-- The edges of `Ē[W]` have length at most `sup_W diam(Q_v)`. -/
lemma norm_pos_sub_le_of_ediam_starCell {W : Set T.V} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ v ∈ W, Metric.ediam (starCell T v) ≤ ENNReal.ofReal e) {v w : T.V} (hvw : touchingEdge T W v w) :
    ‖T.pos w - T.pos v‖ ≤ e := by
  have key : ∀ a c : T.V, a ∈ W → T.adj a c → dist (T.pos a) (T.pos c) ≤ e := fun a c ha hac => by
    rw [← ENNReal.ofReal_le_ofReal_iff he, ← edist_dist]
    refine (Metric.edist_le_ediam_of_mem ?_ ?_).trans (h a ha)
    · exact Or.inl (interior_subset (T.pos_mem_interior a))
    · exact Or.inr (mem_iUnion₂.2 ⟨c, hac, Or.inr (T.toTilingData.pos_mem_cellPyramid c a)⟩)
  rw [← dist_eq_norm]
  rcases hvw.2 with hv | hw
  · rw [dist_comm]
    exact key v w hv hvw.1
  · exact key w v hw (T.adj_symm hvw.1)

/-- Splitting a sum in a regime of constant bound and a regime of geometric decay (5.47). -/
lemma sum_range_le_of_two_regimes {a : ℕ → ℝ} {B K q : ℝ} {r : ℕ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (h1 : ∀ k ≤ r, a k ≤ B) (h2 : ∀ j, r ≤ j → a (j + 1) ≤ K * q ^ j) (i : ℕ) :
    ∑ k ∈ Finset.range (i + 1), a k ≤ (r + 1) * B + K * (q ^ r / (1 - q)) := by
  have hmain : ∑ k ∈ Finset.range (i + 1), a k ≤
      (min i r + 1 : ℕ) * B + K * ∑ j ∈ Finset.Ico r i, q ^ j := by
    induction i with
    | zero =>
      have h := h1 0 (Nat.zero_le _)
      simpa using h
    | succ i ih =>
      rw [Finset.sum_range_succ]
      rcases le_or_gt r i with hri | hri
      · rw [Finset.sum_Ico_succ_top hri, min_eq_right (by omega : r ≤ i + 1)]
        rw [min_eq_right hri] at ih
        have := h2 i hri
        rw [mul_add]
        linarith
      · rw [min_eq_left (by omega : i + 1 ≤ r), Finset.Ico_eq_empty_of_le (by omega : i + 1 ≤ r)]
        rw [min_eq_left hri.le, Finset.Ico_eq_empty_of_le hri.le] at ih
        have := h1 (i + 1) (by omega)
        push_cast at ih ⊢
        simp only [Finset.sum_empty, mul_zero, add_zero] at ih ⊢
        linarith
  refine hmain.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hq0 hq1) hK))
  refine mul_le_mul_of_nonneg_right ?_ hB
  have : (min i r : ℕ) ≤ r := min_le_right _ _
  push_cast
  have h2 : ((min i r : ℕ) : ℝ) ≤ r := by exact_mod_cast this
  have h3 : ((min i r : ℕ) : ℝ) = min (i : ℝ) r := by push_cast; rfl
  linarith

/-- The integer `r = ⌈α⁻¹ log₂(ε⁻¹)⌉` of (5.47). -/
lemma exists_nat_rpow_le {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) :
    ∃ r : ℕ, ((2 : ℝ) ^ (-α)) ^ r ≤ ε ∧
      (r : ℝ) + 1 ≤ (α⁻¹ / Real.log 2 + 2) * Real.log ε⁻¹ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 : 1 ≤ Real.log ε⁻¹ := by
    have h1 : (3 : ℝ) ≤ ε⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hε]
      simpa using hε3
    have h2 : Real.log 3 ≤ Real.log ε⁻¹ := Real.log_le_log (by norm_num) h1
    have h3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    linarith
  set L := Real.log ε⁻¹ with hL
  set t : ℝ := α⁻¹ * (L / Real.log 2) with ht
  have ht0 : 0 ≤ t := by positivity
  refine ⟨⌈t⌉₊, ?_, ?_⟩
  · have hle := Nat.le_ceil t
    set r := ⌈t⌉₊
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.log_le_log_iff
      (Real.rpow_pos_of_pos (by norm_num) _) hε, Real.log_rpow (by norm_num)]
    have h1 : α * t = L / Real.log 2 := by
      rw [ht]
      field_simp
    have h2 : α * t ≤ α * r := mul_le_mul_of_nonneg_left hle hα.le
    have h3 : L ≤ α * r * Real.log 2 := by
      rw [h1, div_le_iff₀ hlog2] at h2
      exact h2
    have h4 : Real.log ε = -L := by rw [hL, Real.log_inv, neg_neg]
    rw [h4]
    nlinarith
  · have hlt : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0
    have h5 : t = α⁻¹ / Real.log 2 * L := by
      rw [ht]
      field_simp
    have h6 : 0 ≤ α⁻¹ / Real.log 2 := by positivity
    nlinarith

/-- The cells have positive diameter and volume. -/
lemma cell_nontrivial (hd : 1 ≤ d) (v : T.V) : (T.cell v).carrier.Nontrivial := by
  have hnt : Nontrivial (Euc d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  by_contra hsub
  rw [Set.not_nontrivial_iff] at hsub
  have hsub' : (interior (T.cell v).carrier).Subsingleton := hsub.anti interior_subset
  have h0 := hsub'.measure_zero (volume : Measure (Euc d))
  exact (isOpen_interior.measure_pos _ (T.cell v).interior_nonempty).ne' h0

lemma ediam_starCell_pos (hd : 1 ≤ d) (v : T.V) : 0 < Metric.ediam (starCell T v) :=
  Metric.ediam_pos_iff.2 ((cell_nontrivial hd v).mono Set.subset_union_left)

lemma volume_cell_pos (v : T.V) : 0 < volume (T.cell v).carrier :=
  (isOpen_interior.measure_pos _ (T.cell v).interior_nonempty).trans_le (measure_mono interior_subset)

/-- `(e^θ)² = e^{2θ}`. -/
lemma rpow_two_mul_eq_sq {e θ : ℝ} (he : 0 ≤ e) : e ^ (2 * θ) = (e ^ θ) ^ 2 := by
  rw [mul_comm, Real.rpow_mul he, Real.rpow_two]

/-- `T² ≥ 4 D̂² Γ` for `T = 2 D̂ √Γ + 1`. -/
lemma four_mul_le_threshold_sq {Dh Γ : ℝ} (hDh : 0 ≤ Dh) (hΓ : 0 ≤ Γ) :
    4 * Dh ^ 2 * Γ ≤ (2 * Dh * √Γ + 1) ^ 2 := by
  have h := Real.sq_sqrt hΓ
  have h2 : 0 ≤ Dh * √Γ := by positivity
  nlinarith

/-- The constant `C` of (5.48). -/
noncomputable def shapeConstant (Dh Γ J Astar α θ : ℝ) : ℝ :=
  (2 * Dh * √Γ + 1 + 1) * (3 * α⁻¹ / Real.log 2 + 6 + (J * Astar ^ α) ^ θ / (1 - ((2 : ℝ) ^ (-α)) ^ θ))

/-- **Paper Thm 5.4, (5.27)** (blueprint W3), abstract form: on `A`, `|u_D - φ| ≤ C ε^{1-δ̄} log(1/ε)`, where `θ = 1 - δ̄`. The
hypotheses are the shape condition (5.23) (`hshape`), the smallness conditions (5.26) (`hε3`, `hsmall`), `diam(Q_v) ≤ 3ε` on
`A` (`hQ`, Lemma 4.A(a)), the estimate of Cor 4.G (`hE`), and the solvability of the discrete problem on subsets of `A`
(`hsol`, Lemma 4.D(f)). -/
theorem abs_sub_le_of_shape (hd : 2 ≤ d) (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (hz : ZeroPerimeterAtInfinity T) (hcov : ∀ v ∈ A, EssentiallyCovered T v)
    {Γ θ Dh Astar ε J α : ℝ} (hΓ : 0 ≤ Γ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hDh : 1 ≤ Dh)
    (hdiam : Metric.ediam (starRegion T A) ≤ ENNReal.ofReal Dh)
    (hAstar : massArea T b A ≤ ENNReal.ofReal Astar) (hAstar0 : 0 ≤ Astar)
    (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) (hQ : ∀ v ∈ A, Metric.ediam (starCell T v) ≤ ENNReal.ofReal (3 * ε))
    (hsmall : Γ * (3 * ε) ^ (2 * θ) ≤ d / 4) (hJ : 0 ≤ J) (hα : 0 < α)
    (hshape : ∀ v ∈ A, Metric.ediam (starCell T v) ≤ ENNReal.ofReal J * volume (starCell T v) ^ α)
    (hE : CellEnergyBound T hfin b A f φ Γ θ)
    (hsol : ∀ S ⊆ A, ∃ u', IsDiscreteSolution T hfin b S f u' ∧ ∀ v ∉ S, u' v = φ v)
    {uD : T.V → ℝ} (huD : IsDiscreteSolution T hfin b A f uD) (heq : ∀ v ∉ A, uD v = φ v) (v : T.V) :
    |uD v - φ v| ≤ shapeConstant Dh Γ J Astar α θ * ε ^ θ * Real.log ε⁻¹ := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hDh0 : 0 ≤ Dh := by linarith
  have hacc := cellsAccessible_of_essentiallyCovered hd hbd hz hcov
  set Thr : ℝ := 2 * Dh * √Γ + 1 with hThr
  have hThr0 : 0 < Thr := by positivity
  set next : Set T.V → ℝ := fun S => (⨆ w ∈ S, Metric.ediam (starCell T w)).toReal with hnext
  obtain ⟨u, δ, hit0, hu0, hδ0, hδs0⟩ := exists_isIteration (T := T) (hfin := hfin) (b := b) (A := A) (f := f)
    (φ := φ) hsol huD heq next (fun x => Thr * |x| ^ θ) (fun x => |x|) ε (fun x => by positivity)
  set κ : ℕ → ℝ := fun i => Thr * |δ i| ^ θ with hκdef
  set τ : ℕ → ℝ := fun i => |δ i| with hτdef
  have hit : IsIteration T hfin b A f φ κ τ u := hit0
  have hδs : ∀ i, δ (i + 1) = next (iterCore T φ κ τ u i) := hδs0
  have hκ : ∀ i, 0 ≤ κ i := fun i => by positivity
  have hτ : ∀ i, 0 ≤ τ i := fun i => abs_nonneg _
  set S := iterCore T φ κ τ u with hS
  have hSA : ∀ i, S i ⊆ A := hit.iterCore_subset hκ
  have hsup : ∀ i, (⨆ w ∈ S i, Metric.ediam (starCell T w)) ≤ ENNReal.ofReal (3 * ε) := fun i =>
    iSup₂_le fun w hw => hQ w (hSA i hw)
  have hδnn : ∀ i, 0 ≤ δ i := fun i => by
    cases i with
    | zero => rw [hδ0]; exact hε.le
    | succ i => rw [hδs]; exact ENNReal.toReal_nonneg
  have hδ3 : ∀ i, δ i ≤ 3 * ε := fun i => by
    cases i with
    | zero => rw [hδ0]; linarith
    | succ i => rw [hδs]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hsup i)
  have hδ1 : ∀ i, δ i ≤ 1 := fun i => (hδ3 i).trans (by linarith)
  have habs : ∀ i, |δ i| = δ i := fun i => abs_of_nonneg (hδnn i)
  -- Step 3: the area halves
  have hstep : ∀ i, massArea T b (S (i + 1)) ≤ massArea T b (S i) / 2 := by
    intro i
    rcases (S i).eq_empty_or_nonempty with he | ⟨w, hw⟩
    · have hsub : S (i + 1) ⊆ S i := hit.iterCore_succ_subset hκ i
      rw [he, subset_empty_iff] at hsub
      rw [hsub, massArea_empty]
      exact zero_le
    set e := δ (i + 1) with he'
    have hsupne : (⨆ w ∈ S i, Metric.ediam (starCell T w)) ≠ ⊤ :=
      ((hsup i).trans_lt ENNReal.ofReal_lt_top).ne
    have hQe : ∀ x ∈ S i, Metric.ediam (starCell T x) ≤ ENNReal.ofReal e := fun x hx => by
      rw [he', hδs i, ENNReal.ofReal_toReal hsupne]
      exact le_iSup₂_of_le x hx le_rfl
    have he0 : 0 < e := by
      have h1 := (ediam_starCell_pos hd1 w).trans_le (hQe w hw)
      exact ENNReal.ofReal_pos.1 h1
    have he1 : e ≤ 1 := hδ1 _
    have hs : κ (i + 1) = Thr * e ^ θ := by simp only [hκdef, he', habs]
    have hs0 : 0 < κ (i + 1) := by rw [hs]; positivity
    have hτe : τ (i + 1) = e := habs _
    refine massArea_coreSet_le_half (W := S i) (hfin := hfin) (c := Γ * e ^ (2 * θ)) (Dh := Dh) hd hbd hz
      (fun x hx => hcov x (hSA i hx)) (fun x hx => by simp [hit.eq_succ i x hx]) (by positivity) hs0 hDh
      ((Metric.ediam_mono (biUnion_subset_biUnion_left (hSA i))).trans hdiam) ?_ ?_
      (hE (S i) (hSA i) _ (hit.sol_succ i) (hit.eq_succ i) e
        (isEffectiveMeshBound_of_ediam_starCell he0.le hQe) he1)
      (fun x y hxy => ?_)
    · rw [hs, rpow_two_mul_eq_sq he0.le]
      have h1 := four_mul_le_threshold_sq hDh0 hΓ
      calc 4 * Dh ^ 2 * (Γ * (e ^ θ) ^ 2) = (4 * Dh ^ 2 * Γ) * (e ^ θ) ^ 2 := by ring
        _ ≤ Thr ^ 2 * (e ^ θ) ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ hΓ) hsmall
      exact Real.rpow_le_rpow he0.le (hδ3 _) (by positivity)
    · rw [hτe]
      exact norm_pos_sub_le_of_ediam_starCell he0.le hQe hxy
  -- (5.45)
  have hS0 : massArea T b (S 0) ≤ ENNReal.ofReal Astar := (massArea_mono (hSA 0)).trans hAstar
  have harea : ∀ i, massArea T b (S i) ≤ ENNReal.ofReal (Astar / 2 ^ i) := fun i => by
    refine (IsIteration.massArea_le hstep i).trans ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    gcongr
  -- every vertex leaves the sets `S_i`
  obtain ⟨i, hi⟩ : ∃ i, v ∉ S i := by
    by_contra hcon
    push Not at hcon
    have hm := volume_cell_pos (T := T) v
    have hlim : Tendsto (fun i : ℕ => ENNReal.ofReal (Astar / 2 ^ i)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
    obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hm)).exists
    have hle : volume (T.cell v).carrier ≤ massArea T b (S j) :=
      (volume_cell_le_volume_starCell v).trans (volume_starCell_le_massArea (hcon j))
    exact absurd (hle.trans (harea j)) (not_le.2 hj)
  -- (5.46)
  set K := J * Astar ^ α with hK
  have hK0 : 0 ≤ K := by positivity
  have h2α0 : (0 : ℝ) < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
  have hδK : ∀ j, δ (j + 1) ≤ K * ((2 : ℝ) ^ (-α)) ^ j := by
    intro j
    rw [hδs]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (iSup₂_le fun w hw => ?_)
    have h1 : volume (starCell T w) ≤ ENNReal.ofReal (Astar / 2 ^ j) :=
      (volume_starCell_le_massArea hw).trans (harea j)
    refine (hshape w (hSA j hw)).trans ?_
    calc ENNReal.ofReal J * volume (starCell T w) ^ α
        ≤ ENNReal.ofReal J * ENNReal.ofReal (Astar / 2 ^ j) ^ α := by gcongr
      _ = ENNReal.ofReal (J * (Astar / 2 ^ j) ^ α) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hα.le, ENNReal.ofReal_mul hJ]
      _ = _ := by
          congr 1
          have h2 : ((2 : ℝ) ^ j) ^ α = ((2 : ℝ) ^ α) ^ j := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul (by norm_num), mul_comm]
          rw [Real.div_rpow hAstar0 (by positivity), hK, mul_assoc, div_eq_mul_inv, h2,
            Real.rpow_neg (by norm_num), inv_pow]
  -- the sum (5.47)
  obtain ⟨r, hr1, hr2⟩ := exists_nat_rpow_le hα hε hε3
  set q := ((2 : ℝ) ^ (-α)) ^ θ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    refine Real.rpow_lt_one h2α0.le ?_ hθ0
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hB0 : 0 ≤ 3 * ε ^ θ := by positivity
  have h1a : ∀ k ≤ r, δ k ^ θ ≤ 3 * ε ^ θ := fun k _ => by
    have h1 : δ k ^ θ ≤ (3 * ε) ^ θ := Real.rpow_le_rpow (hδnn k) (hδ3 k) hθ0.le
    rw [Real.mul_rpow (by norm_num) hε.le] at h1
    have h2 : (3 : ℝ) ^ θ ≤ 3 := by
      calc (3 : ℝ) ^ θ ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1
        _ = 3 := Real.rpow_one 3
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have h2a : ∀ j, r ≤ j → δ (j + 1) ^ θ ≤ K ^ θ * q ^ j := fun j _ => by
    have h1 := Real.rpow_le_rpow (hδnn _) (hδK j) hθ0.le
    rw [Real.mul_rpow hK0 (by positivity)] at h1
    refine h1.trans (le_of_eq ?_)
    rw [hq]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h2α0.le, ← Real.rpow_mul h2α0.le, mul_comm]
  have hsum := sum_range_le_of_two_regimes hB0 (by positivity : 0 ≤ K ^ θ) hq0 hq1 h1a h2a i
  have hqr : q ^ r ≤ ε ^ θ := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul h2α0.le, mul_comm, Real.rpow_mul h2α0.le, Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) hr1 hθ0.le
  set Cstar := K ^ θ / (1 - q) with hCstar
  have h1q : 0 < 1 - q := by linarith
  have hCstar0 : 0 ≤ Cstar := by positivity
  have hε0 : 0 ≤ ε ^ θ := by positivity
  have hsum2 : ∑ k ∈ Finset.range (i + 1), δ k ^ θ ≤ ε ^ θ * (3 * ((r : ℝ) + 1) + Cstar) := by
    refine hsum.trans ?_
    have h3 : K ^ θ * (q ^ r / (1 - q)) ≤ Cstar * ε ^ θ := by
      rw [hCstar, div_mul_eq_mul_div, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div_of_nonneg_right hqr h1q.le
    nlinarith
  -- (5.35a)
  have hmain := hit.abs_zero_sub_le_of_notMem hκ hτ hacc hi
  rw [hu0] at hmain
  have hsum3 : ∑ k ∈ Finset.range (i + 1), (κ k + τ k) ≤
      (Thr + 1) * ∑ k ∈ Finset.range (i + 1), δ k ^ θ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [hκdef, hτdef, habs]
    have h4 : δ k ≤ δ k ^ θ := by
      calc δ k = δ k ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ δ k ^ θ := Real.rpow_le_rpow_of_exponent_ge' (hδnn k) (hδ1 k) hθ0.le hθ1
    linarith
  -- (5.48)
  have hL1 : 1 ≤ Real.log ε⁻¹ := by
    have h1 : (3 : ℝ) ≤ ε⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hε]
      simpa using hε3
    have h2 : Real.log 3 ≤ Real.log ε⁻¹ := Real.log_le_log (by norm_num) h1
    have h3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    linarith
  have hfinal : 3 * ((r : ℝ) + 1) + Cstar ≤
      (3 * α⁻¹ / Real.log 2 + 6 + Cstar) * Real.log ε⁻¹ := by
    have h5 : 3 * ((r : ℝ) + 1) ≤ (3 * α⁻¹ / Real.log 2 + 6) * Real.log ε⁻¹ := by
      calc 3 * ((r : ℝ) + 1) ≤ 3 * ((α⁻¹ / Real.log 2 + 2) * Real.log ε⁻¹) := by linarith
        _ = _ := by ring
    nlinarith
  have hThr1 : 0 ≤ Thr + 1 := by positivity
  calc |uD v - φ v| ≤ ∑ k ∈ Finset.range (i + 1), (κ k + τ k) := hmain
    _ ≤ (Thr + 1) * ∑ k ∈ Finset.range (i + 1), δ k ^ θ := hsum3
    _ ≤ (Thr + 1) * (ε ^ θ * (3 * ((r : ℝ) + 1) + Cstar)) :=
        mul_le_mul_of_nonneg_left hsum2 hThr1
    _ ≤ (Thr + 1) * (ε ^ θ * ((3 * α⁻¹ / Real.log 2 + 6 + Cstar) * Real.log ε⁻¹)) := by
        gcongr
    _ = _ := by
        rw [shapeConstant]
        ring

end ParameterizedWalk
