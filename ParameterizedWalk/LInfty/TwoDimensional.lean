import ParameterizedWalk.LInfty.LocalBound
import BouRabeeGwynne.Section3GoodLines

/-!
# `L^∞` convergence in two dimensions (Paper Prop 5.2), abstract form

Blueprint W3 Prop 5.2. From the bound of the energy of `g = u - φ`, Prop 3.6 (`lintegral_columnSup_le`) and Markov's
inequality give, near every point, four lines on which `|g| < Bd` (5.18), (5.19). They bound a rectangle `S`; the local
bound Lemma 5.1 on the cells inside `S` gives (5.21):

* `abs_sub_le_two_dim`: `|g(v)| ≤ Bd + L_C R + κ R² / 2`, `R = 4√2 ℓ + ε`, whenever `Dh E ≤ Bd² ℓ`.

In the blueprint `ℓ = k⁻²` and `Bd = A_{k,ε}`. `LInfty/Convergence.lean` chooses them.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk CellGeometry

variable {T : OrthogonalTiling 2} {hfin : GraphLocallyFinite T} {b : T.V → ℝ≥0} {A : Set T.V}

lemma norm_coordinateAxis_two (k : Fin 2) : ‖(coordinateAxis k : Euc 2)‖ = 1 := by
  simp [coordinateAxis]

lemma inner_coordinateAxis_two (i : Fin 2) (x : Euc 2) : inner ℝ (coordinateAxis i : Euc 2) x = x i := by
  simp [coordinateAxis, EuclideanSpace.inner_single_left]

/-- In the plane, the projection along `e_i` sends `x` to `x_j e_j`, for `j ≠ i`. -/
lemma hyperplaneProjection_coordinateAxis_two {i j : Fin 2} (hij : i ≠ j) (x : Euc 2) :
    hyperplaneProjection (coordinateAxis i) x = x j • coordinateAxis j := by
  rw [hyperplaneProjection_apply, inner_coordinateAxis_two, inner_coordinateAxis_two]
  ext k
  have hk : k = i ∨ k = j := by omega
  rcases hk with rfl | rfl
  · simp [coordinateAxis, EuclideanSpace.basisFun_apply, hij]
  · simp [coordinateAxis, EuclideanSpace.basisFun_apply, hij.symm]

/-- The set of bad lines (5.18) has measure at most `ℓ` when `Dh E ≤ Bd² ℓ`. -/
lemma measure_badLines_le (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (hz : ZeroPerimeterAtInfinity T) (hcov : ∀ v ∈ A, EssentiallyCovered T v) {g : T.V → ℝ}
    (hzero : ∀ u ∈ T.vertexBoundary A, g u = 0) (i : Fin 2) {Bd ℓ Dh E : ℝ} (hBd : 0 < Bd) (hDh : 0 ≤ Dh)
    (hdiam : Metric.ediam (starRegion T A) ≤ ENNReal.ofReal Dh)
    (hE : edgeEnergy T A g ≤ ENNReal.ofReal E) (hD : Dh * E ≤ Bd ^ 2 * ℓ) :
    μHE[1] {y | ENNReal.ofReal (Bd ^ 2) ≤ columnSup T A g i y} ≤ ENNReal.ofReal ℓ := by
  have hBd2 : 0 < Bd ^ 2 := by positivity
  have h1 := mul_meas_ge_le_lintegral (μ := μHE[1]) (measurable_columnSup (T := T) A g i)
    (ENNReal.ofReal (Bd ^ 2))
  have h2 := lintegral_columnSup_le (n := 1) (by norm_num) hbd hz hcov hzero i
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hBd2).ne' ENNReal.ofReal_ne_top).1 ?_
  calc ENNReal.ofReal (Bd ^ 2) * μHE[1] {y | ENNReal.ofReal (Bd ^ 2) ≤ columnSup T A g i y}
      ≤ Metric.ediam (starRegion T A) * edgeEnergy T A g := h1.trans h2
    _ ≤ ENNReal.ofReal Dh * ENNReal.ofReal E := mul_le_mul' hdiam hE
    _ = ENNReal.ofReal (Dh * E) := (ENNReal.ofReal_mul hDh).symm
    _ ≤ ENNReal.ofReal (Bd ^ 2 * ℓ) := ENNReal.ofReal_le_ofReal hD
    _ = _ := ENNReal.ofReal_mul hBd2.le

/-- (5.19): on a good line, `|g| < Bd` for the cells of `A` meeting the line. -/
lemma abs_lt_of_mem_goodLine {g : T.V → ℝ} {i j : Fin 2} (hij : i ≠ j) {Bd t : ℝ} (hBd : 0 < Bd)
    (hgood : t • (coordinateAxis j : Euc 2) ∉ {y | ENNReal.ofReal (Bd ^ 2) ≤ columnSup T A g i y}) {w : T.V}
    (hw : w ∈ A) {x : Euc 2} (hx : x ∈ (T.cell w).carrier) (hxt : x j = t) : |g w| < Bd := by
  by_contra hcon
  rw [not_lt] at hcon
  apply hgood
  have hy : t • (coordinateAxis j : Euc 2) ∈
      (T.cell w).projectedBase (coordinateAxis i) (coordinateAxis_ne_zero i) := by
    rw [ConvexPolytope.projectedBase_eq_image]
    exact ⟨x, hx, by rw [hyperplaneProjection_coordinateAxis_two hij, hxt]⟩
  have h1 : ENNReal.ofReal (g w ^ 2) ≤ columnSup T A g i (t • coordinateAxis j) := by
    refine le_trans ?_ (le_iSup _ (⟨w, hw⟩ : A))
    rw [Set.indicator_of_mem hy]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
  rw [← sq_abs (g w)]
  exact pow_le_pow_left₀ hBd.le hcon 2

/-- A convex set meeting and leaving a rectangle meets one of the four lines bounding it. -/
lemma exists_mem_line_of_not_subset {C : Set (Euc 2)} (hC : Convex ℝ C) {lo hi : Fin 2 → ℝ} {x y : Euc 2}
    (hx : x ∈ C) (hy : y ∈ C) (hxS : ∀ k, lo k < x k ∧ x k < hi k) (hyS : ¬∀ k, lo k < y k ∧ y k < hi k) :
    ∃ k, ∃ z ∈ C, z k = lo k ∨ z k = hi k := by
  push Not at hyS
  obtain ⟨k, hk⟩ := hyS
  have himg := (hC.linear_image (EuclideanSpace.proj k : Euc 2 →L[ℝ] ℝ).toLinearMap).ordConnected
  have hxi : x k ∈ (EuclideanSpace.proj k : Euc 2 →L[ℝ] ℝ).toLinearMap '' C := ⟨x, hx, rfl⟩
  have hyi : y k ∈ (EuclideanSpace.proj k : Euc 2 →L[ℝ] ℝ).toLinearMap '' C := ⟨y, hy, rfl⟩
  obtain ⟨hl, hh⟩ := hxS k
  by_cases hlo : lo k < y k
  · have hhi := hk hlo
    obtain ⟨z, hz, hzk⟩ := himg.out hxi hyi ⟨hh.le, hhi⟩
    exact ⟨k, z, hz, Or.inr hzk⟩
  · obtain ⟨z, hz, hzk⟩ := himg.out hyi hxi ⟨not_lt.1 hlo, hl.le⟩
    exact ⟨k, z, hz, Or.inl hzk⟩

/-- `diam(S) ≤ 4√2 ℓ` for a rectangle with sides at most `4ℓ`. -/
lemma dist_le_of_mem_rectangle {x y : Euc 2} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (h : ∀ k, |x k - y k| ≤ 4 * ℓ) :
    dist x y ≤ 4 * √2 * ℓ := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  have h0 := h 0
  have h1 := h 1
  have h3 : |x 0 - y 0| ^ 2 ≤ (4 * ℓ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have h4 : |x 1 - y 1| ^ 2 ≤ (4 * ℓ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc |x 0 - y 0| ^ 2 + |x 1 - y 1| ^ 2 ≤ (4 * ℓ) ^ 2 + (4 * ℓ) ^ 2 := add_le_add h3 h4
    _ = 16 * ℓ ^ 2 * (√2) ^ 2 := by rw [h2]; ring
    _ = (4 * √2 * ℓ) ^ 2 := by ring

/-- **Paper Prop 5.2, (5.21)** (blueprint W3), abstract form. Let `u` be a discrete solution on `A`, equal to `φ` on `∂A`,
`g = u - φ`, with `𝓓(g, Ē[A]) ≤ E`, `diam(Q_A) ≤ Dh`, `diam(P_w) ≤ ε` on `B₁A`. If `Dh E ≤ Bd² ℓ`, then on `A`,
`|g| ≤ Bd + L_C R + (M_f + M_b M_u) R² / 2`, with `R = 4√2 ℓ + ε`. -/
theorem abs_sub_le_two_dim (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (hz : ZeroPerimeterAtInfinity T) (hcov : ∀ v ∈ A, EssentiallyCovered T v)
    {f u φ : T.V → ℝ} (hu : IsDiscreteSolution T hfin b A f u)
    (hzero : ∀ w ∈ T.vertexBoundary A, u w = φ w) {Bd ℓ Dh E ε Mf Mb Mu LC : ℝ} (hBd : 0 < Bd) (hℓ : 0 < ℓ)
    (hDh : 0 ≤ Dh) (hε : 0 ≤ ε) (hMf : 0 ≤ Mf) (hMb : 0 ≤ Mb) (hMu : 0 ≤ Mu) (hLC : 0 ≤ LC)
    (hdiam : Metric.ediam (starRegion T A) ≤ ENNReal.ofReal Dh)
    (hE : edgeEnergy T A (u - φ) ≤ ENNReal.ofReal E) (hD : Dh * E ≤ Bd ^ 2 * ℓ)
    (hmesh : ∀ w ∈ T.closedVertexSet A, ∀ x ∈ (T.cell w).carrier, ∀ y ∈ (T.cell w).carrier, dist x y ≤ ε)
    (hf : ∀ v ∈ A, |f v| ≤ Mf * (volume (T.cell v).carrier).toReal)
    (hb : ∀ v ∈ A, (b v : ℝ) ≤ Mb * (volume (T.cell v).carrier).toReal)
    (hφ : ∀ v ∈ A, |φ v| ≤ Mu)
    (hLip : ∀ v ∈ A, ∀ w ∈ T.closedVertexSet A, |φ w - φ v| ≤ LC * ‖T.pos w - T.pos v‖)
    {v : T.V} (hv : v ∈ A) :
    |u v - φ v| ≤ Bd + LC * (4 * √2 * ℓ + ε) + (Mf + Mb * Mu) * ((4 * √2 * ℓ + ε) ^ 2 / (2 : ℕ)) := by
  classical
  set g := u - φ with hg
  set R := 4 * √2 * ℓ + ε with hR
  have hR0 : 0 ≤ R := by positivity
  have hextra : 0 ≤ LC * R + (Mf + Mb * Mu) * (R ^ 2 / (2 : ℕ)) := by positivity
  by_cases hsmall : |g v| ≤ Bd
  · have : |u v - φ v| = |g v| := rfl
    linarith
  rw [not_le] at hsmall
  have hg0 : ∀ w ∈ T.vertexBoundary A, g w = 0 := fun w hw => by simp [hg, hzero w hw]
  -- four good lines around `v`
  set Y : Fin 2 → Set (Euc 2) := fun i => {y | ENNReal.ofReal (Bd ^ 2) ≤ columnSup T A g i y} with hY
  have hYm : ∀ i, μHE[1] (Y i) ≤ ENNReal.ofReal ℓ := fun i =>
    measure_badLines_le hbd hz hcov hg0 i hBd hDh hdiam hE hD
  have hnext : ∀ k : Fin 2, k + 1 ≠ k := by decide
  have hlines : ∀ k : Fin 2, ∀ a : ℝ, ∃ t ∈ Set.Ioo a (a + 2 * ℓ),
      t • (coordinateAxis k : Euc 2) ∉ Y (k + 1) := fun k a =>
    exists_unitLine_parameter_outside_of_bound (norm_coordinateAxis_two k) _ hℓ.le (hYm _) (by linarith)
  choose lo hlo hlog using fun k => hlines k (T.pos v k - 2 * ℓ)
  choose hi hhi hhig using fun k => hlines k (T.pos v k)
  have hgoodlo : ∀ k, ∀ w ∈ A, ∀ x ∈ (T.cell w).carrier, x k = lo k → |g w| < Bd := fun k w hw x hx hxt =>
    abs_lt_of_mem_goodLine (hnext k) hBd (hlog k) hw hx hxt
  have hgoodhi : ∀ k, ∀ w ∈ A, ∀ x ∈ (T.cell w).carrier, x k = hi k → |g w| < Bd := fun k w hw x hx hxt =>
    abs_lt_of_mem_goodLine (hnext k) hBd (hhig k) hw hx hxt
  have hline : ∀ w ∈ A, ∀ x ∈ (T.cell w).carrier, (∀ k, lo k < x k ∧ x k < hi k) →
      (¬∀ z ∈ (T.cell w).carrier, ∀ k, lo k < z k ∧ z k < hi k) → |g w| < Bd := fun w hw x hx hxS hnot => by
    push Not at hnot
    obtain ⟨y, hy, k, hk⟩ := hnot
    have hyS : ¬∀ k, lo k < y k ∧ y k < hi k := fun h => absurd (h k).2 (not_lt.2 (hk (h k).1))
    obtain ⟨k', z, hz, hzk⟩ := exists_mem_line_of_not_subset (T.cell w).convex hx hy hxS hyS
    rcases hzk with h | h
    · exact hgoodlo k' w hw z hz h
    · exact hgoodhi k' w hw z hz h
  -- the cells inside the rectangle
  set A' : Set T.V := {w | w ∈ A ∧ ∀ z ∈ (T.cell w).carrier, ∀ k, lo k < z k ∧ z k < hi k} with hA'
  have hA'A : A' ⊆ A := fun w hw => hw.1
  have hposS : ∀ k, lo k < T.pos v k ∧ T.pos v k < hi k := fun k => ⟨(hlo k).2.trans_eq (by ring), (hhi k).1⟩
  have hvA' : v ∈ A' := by
    refine ⟨hv, ?_⟩
    by_contra hnot
    have := hline v hv _ (interior_subset (T.pos_mem_interior v)) hposS hnot
    linarith
  have hbdry : ∀ w ∈ T.vertexBoundary A', |u w - φ w| ≤ Bd := by
    rintro w ⟨hwA', a, haA', haw⟩
    by_cases hwA : w ∈ A
    · obtain ⟨z, hza, hzw⟩ := haw.2.1
      exact (hline w hwA z hzw (haA'.2 z hza) fun hall => hwA' ⟨hwA, hall⟩).le
    · rw [hzero w ⟨hwA, a, haA'.1, haw⟩, sub_self, abs_zero]
      exact hBd.le
  -- distances
  have hrect : ∀ x y : Euc 2, (∀ k, lo k < x k ∧ x k < hi k) → (∀ k, lo k < y k ∧ y k < hi k) →
      dist x y ≤ 4 * √2 * ℓ := fun x y hx hy => by
    refine dist_le_of_mem_rectangle hℓ.le fun k => ?_
    have h1 := hlo k
    have h2 := hhi k
    have h3 := hx k
    have h4 := hy k
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have hdist : ∀ y ∈ A', ∀ w ∈ T.closedVertexSet A', ‖T.pos w - T.pos y‖ ≤ R := by
    intro y hy w hw
    rw [← dist_eq_norm]
    have hyS := hy.2 _ (interior_subset (T.pos_mem_interior y))
    rcases hw with hw | ⟨hwn, a, ha, haw⟩
    · have := hrect _ _ (hw.2 _ (interior_subset (T.pos_mem_interior w))) hyS
      rw [hR]
      linarith
    · obtain ⟨z, hza, hzw⟩ := haw.2.1
      have h1 := hrect _ _ (ha.2 z hza) hyS
      have hwB : w ∈ T.closedVertexSet A := by
        by_cases hwA : w ∈ A
        · exact Or.inl hwA
        · exact Or.inr ⟨hwA, a, ha.1, haw⟩
      have h2 := hmesh w hwB _ (interior_subset (T.pos_mem_interior w)) z hzw
      rw [hR]
      linarith [dist_triangle (T.pos w) z (T.pos y)]
  -- Lemma 5.1
  exact (hu.mono hA'A).abs_sub_le_of_starRegion (by norm_num) hbd hz (fun x hx => hcov x (hA'A hx)) hMf hMb hMu hLC
    hBd.le (fun x hx => hf x (hA'A hx)) (fun x hx => hb x (hA'A hx)) (fun x hx => hφ x (hA'A hx))
    (fun x hx w hw => hLip x (hA'A hx) w (closedVertexSet_mono hA'A (Or.inr hw))) hbdry hdist hvA'

end ParameterizedWalk
