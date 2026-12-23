import NonposCharge.Proofs.S08ConLev

/-!
# Descending inside a cube, Proposition 5.7(b) (`prop:cone`)

`C_r(y) ⊆ 𝖪`, `h_i = 3 P₀(i)2^{-i}`; `yp D y r x i = y_i(x)` is the point of `C_{r-h_i}(y)` closest to `x`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Con

open Sha

variable {d : ℕ}

/-- `y_i(x)`. -/
def yp (D : DepthParam d) (y : Space d) (r : ℝ) (x : Space d) (i : ℕ) : Space d := clampPt y (r - 3 * rad D i) x

theorem Joined.dist_le {ξ : ℝ} {f : Space d → ℝ} {V : Set (Space d)} {x y : Space d} {c : ℝ≥0∞} (h : Joined ξ f V x y c) :
    weightedDistanceIn ξ f V x y ≤ c := by
  obtain ⟨Q, h1, h2, h3⟩ := h
  exact (fieldDistIn_le_lfppLen (IsPolygonal.isPcw h1) h2).trans h3

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P}

namespace Good

variable {X : MeshPoints S ξ} {D : DepthParam d} {t : ℝ≥0} {ω : Ω} {l : ℕ} {v : ℕ → Space d → Zd d} (h : Good X D t ω l v)
include h

theorem gCost_eq (x : Space d) (k : ℕ) : S.gCost ξ D t k x ω = ∑ i ∈ Finset.Icc k ⌊t⌋₊, term S ξ D t x ω i := by
  have := h.hξ; rfl

theorem term_le_gCost {k i : ℕ} (hk : k ≤ i) (hi : i ≤ ⌊t⌋₊) (x : Space d) : term S ξ D t x ω i ≤ S.gCost ξ D t k x ω := by
  rw [h.gCost_eq]
  exact Finset.single_le_sum (f := term S ξ D t x ω) (fun j _ => (h.term_pos x j).le) (Finset.mem_Icc.2 ⟨hk, hi⟩)

theorem gCost_pos {k : ℕ} (hk : k ≤ ⌊t⌋₊) (x : Space d) : 0 < S.gCost ξ D t k x ω := (h.term_pos x k).trans_le (h.term_le_gCost le_rfl hk x)

variable {y : Space d} {r : ℝ} (hB : cbox y r ⊆ D.geo.core) (hr : 4 * rad D l ≤ r) {x : Space d} (hx : x ∈ cbox y r)

include hr

theorem yp_mem {i : ℕ} (hi : l ≤ i) (x : Space d) : yp D y r x i ∈ cbox y (r - 3 * rad D i) :=
  clampPt_mem (by linarith [h.rad_anti le_rfl hi, h.rad_pos l]) x

theorem yp_mem' {i : ℕ} (hi : l ≤ i) (x : Space d) : yp D y r x i ∈ cbox y r :=
  cbox_le (by linarith [h.rad_pos i]) (h.yp_mem hr hi x)

include hx

omit hr in
theorem yp_near {i : ℕ} : yp D y r x i ∈ cbox x (3 * rad D i) := clampPt_near (by linarith [h.rad_pos i]) hx

include hB

/-- From `v_j(x)` to `v_j(y_j)`. -/
theorem to_yp {j : ℕ} (hj : l ≤ j) (hjT : j ≤ ⌊t⌋₊) :
    Joined ξ (S.sharp t ω) (cbox x (8 * rad D j)) (X.pt t j (v j x) ω) (X.pt t j (v j (yp D y r x j)) ω)
      (ENNReal.ofReal (1 / 8 * term S ξ D t x ω j)) := by
  have hp := h.rad_pos j
  have hxx : x ∈ cbox x (3 * rad D j) := fun i => by rw [sub_self, abs_zero]; positivity
  refine h.seg_near hj hjT (A := cbox x (3 * rad D j) ∩ cbox y r) ((convex_cbox' _ _).inter (convex_cbox' _ _)) (fun z hz => hB hz.2)
    (fun z hz q hq => cbox_le (by linarith) (cbox_trans hq hz.1)) (hB hx) (fun z hz => cbox_le (by linarith) hz.1) ⟨hxx, hx⟩
    ⟨h.yp_near hx, h.yp_mem' hr hj x⟩ (cbox_le (by linarith) (h.yp_near hx))

/-- From `v_i(y_i)` to `v_{i+1}(y_{i+1})`. -/
theorem step {i j : ℕ} (hi : l ≤ i) (hij : i + 1 ≤ j) (hjT : j ≤ ⌊t⌋₊) :
    Joined ξ (S.sharp t ω) (cbox y (r - (2 : ℝ) ^ (8 - (j : ℝ)))) (X.pt t i (v i (yp D y r x i)) ω)
      (X.pt t (i + 1) (v (i + 1) (yp D y r x (i + 1))) ω)
      (ENNReal.ofReal (1 / 8 * term S ξ D t x ω i + 1 / 4 * term S ξ D t x ω (i + 1))) := by
  have hiT : i < ⌊t⌋₊ := by omega
  have hi1 : l ≤ i + 1 := by omega
  have hxc := hB hx
  have hP := h.eval_ge i
  have hP1 := h.eval_ge (i + 1)
  have h0 := h.rad_pos i
  have h1 := h.rad_pos (i + 1)
  have h2 := h.rad_le_two i
  have h3 := h.rad_succ i hi
  have hu := h.unit_pos (i + 1)
  have ht0 := h.term_pos x i
  have ht1 := h.term_pos x (i + 1)
  have hV : (2 : ℝ) ^ (8 - (j : ℝ)) ≤ 2 * rad D (i + 1) := by
    have e : (2 : ℝ) ^ (8 - (j : ℝ)) = 2 * (128 * (2 : ℝ) ^ (-(j : ℝ))) := by
      rw [sub_eq_add_neg, Real.rpow_add two_pos]; norm_num; ring
    rw [e]
    linarith [h.rad_ge j, h.rad_anti hi1 hij]
  have hy := h.yp_mem (y := y) hr hi x
  have hy' := h.yp_mem' (y := y) hr hi x
  have hyn := h.yp_near (i := i) hx
  have hf := (S.sharp t ω).continuous
  -- the interlevel edge
  have hA : Joined ξ (S.sharp t ω) (cbox y (r - (2 : ℝ) ^ (8 - (j : ℝ)))) (X.pt t i (v i (yp D y r x i)) ω)
      (X.pt t (i + 1) (child (v i (yp D y r x i))) ω) (ENNReal.ofReal (1 / 8 * term S ξ D t x ω i)) := by
    have hn := h.near i hi hiT.le (yp D y r x i)
    have hs := h.sub_dom (hB hy') hi
    have a1 := joined_inter X (D := D) (natCast_le hiT.le) h.C₀_pos (h.B_pos i) hs hiT hn.1.1 (edgeDom_sub (D := D) h.poly hn)
    refine (h.up (b := S.H 0 i x ω + Real.log 2 / (200 * ξ) * i) hiT.le a1 fun z hz =>
      h.osc hi hiT.le hxc (hs hz) (r := 3 * rad D i + rad D i) (by linarith) (cbox_trans hz hyn)).mono
      (fun z hz => cbox_le (by linarith) (cbox_trans hz hy)) (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans (le_of_eq ?_) (h.cost_le hi x (M := 1) (by nlinarith))
    rw [one_mul]; rfl
  -- the route between the levels
  have hR : Joined ξ (S.sharp t ω) (cbox y (r - (2 : ℝ) ^ (8 - (j : ℝ)))) (X.pt t (i + 1) (child (v i (yp D y r x i))) ω)
      (X.pt t (i + 1) (v (i + 1) (yp D y r x i)) ω) (ENNReal.ofReal (1 / 8 * term S ξ D t x ω (i + 1))) := by
    obtain ⟨γ, hγ⟩ := h.poly.route_up (X.labels D t ω) i D.geo.isBounded_dom hiT (h.evR i hi hiT.le) (h.evR (i + 1) hi1 hiT) (yp D y r x i) _ _
      (h.near i hi hiT.le _) (h.near (i + 1) hi1 hiT _)
    have e1 : (i : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
    have e2 : -(i : ℝ) - 1 = -((i + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e2, e1] at hγ
    have hs := h.sub_dom (hB hy') hi1
    have a1 := joined_route X (D := D) (natCast_le hiT) h.C₀_pos (h.B_pos (i + 1)) hs hγ
    refine (h.up (b := S.H 0 (i + 1 : ℕ) x ω + Real.log 2 / (200 * ξ) * (i + 1 : ℕ)) hiT a1 fun z hz =>
      h.osc hi1 hiT hxc (hs hz) (r := 3 * rad D i + rad D (i + 1)) (by linarith) (cbox_trans hz hyn)).mono
      (fun z hz => cbox_le (by linarith) (cbox_trans hz hy)) (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans (le_of_eq ?_) (h.cost_le hi1 x (M := D.P₀.eval ((i + 1 : ℕ) : ℝ)) (by nlinarith))
    unfold unit; ring
  -- the segment from `y_i` to `y_{i+1}`
  have hS : Joined ξ (S.sharp t ω) (cbox y (r - (2 : ℝ) ^ (8 - (j : ℝ)))) (X.pt t (i + 1) (v (i + 1) (yp D y r x i)) ω)
      (X.pt t (i + 1) (v (i + 1) (yp D y r x (i + 1))) ω) (ENNReal.ofReal (1 / 8 * term S ξ D t x ω (i + 1))) := by
    have hyn1 := h.yp_near (i := i + 1) hx
    refine h.seg_near hi1 hiT (A := cbox x (3 * rad D i) ∩ cbox y (r - 3 * rad D (i + 1))) ((convex_cbox' _ _).inter (convex_cbox' _ _))
      (fun z hz => hB (cbox_le (by linarith) hz.2)) (fun z hz q hq => cbox_le (by linarith) (cbox_trans hq hz.2)) hxc
      (fun z hz => cbox_le (by linarith) hz.1) ⟨hyn, cbox_le (by linarith) hy⟩ ⟨cbox_le (by linarith) hyn1, h.yp_mem hr hi1 x⟩ ?_
    exact cbox_le (by linarith) (cbox_trans hyn1 (cbox_symm hyn))
  refine ((hA.trans hf hR).trans hf hS).mono subset_rfl (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- From `v_ℓ(y_ℓ)` to `v_j(y_j)` inside `C_{r-2^{8-j}}(y)`. -/
theorem descend {j : ℕ} (hj : l ≤ j) (hjT : j ≤ ⌊t⌋₊) :
    Joined ξ (S.sharp t ω) (cbox y (r - (2 : ℝ) ^ (8 - (j : ℝ)))) (X.pt t l (v l (yp D y r x l)) ω) (X.pt t j (v j (yp D y r x j)) ω)
      (ENNReal.ofReal (S.gCost ξ D t l x ω)) := by
  have hT := h.term_pos x
  have key : ∀ n, l ≤ n → n ≤ j → Joined ξ (S.sharp t ω) (cbox y (r - (2 : ℝ) ^ (8 - (j : ℝ)))) (X.pt t l (v l (yp D y r x l)) ω)
      (X.pt t n (v n (yp D y r x n)) ω) (ENNReal.ofReal (∑ i ∈ Finset.Ico l n, term S ξ D t x ω i + 1 / 2 * term S ξ D t x ω n)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine fun _ => (joined_self ?_).mono subset_rfl zero_le
      have e : (2 : ℝ) ^ (8 - (j : ℝ)) = 2 * (128 * (2 : ℝ) ^ (-(j : ℝ))) := by
        rw [sub_eq_add_neg, Real.rpow_add two_pos]; norm_num; ring
      refine cbox_le ?_ (cbox_trans (h.pt_mem_rad le_rfl (hj.trans hjT) _) (h.yp_mem hr le_rfl x))
      rw [e]
      linarith [h.rad_ge j, h.rad_anti le_rfl hj]
    | succ n hn ih =>
      intro hnj
      have h0 : 0 ≤ ∑ i ∈ Finset.Ico l n, term S ξ D t x ω i := Finset.sum_nonneg fun i _ => (hT i).le
      have h1 := hT n
      have h2 := hT (n + 1)
      have h3 := (ih (by omega)).trans (S.sharp t ω).continuous (h.step hB hr hx hn hnj hjT)
      refine h3.mono subset_rfl ?_
      rw [← ENNReal.ofReal_add (by linarith) (by linarith), Finset.sum_Ico_succ_top hn]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (key j hj le_rfl).mono subset_rfl (ENNReal.ofReal_le_ofReal ?_)
  rw [h.gCost_eq]
  have h1 : ∑ i ∈ Finset.Ico l (j + 1), term S ξ D t x ω i ≤ ∑ i ∈ Finset.Icc l ⌊t⌋₊, term S ξ D t x ω i :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by simp only [Finset.mem_Ico, Finset.mem_Icc] at hi ⊢; omega) fun i _ _ => (hT i).le
  rw [Finset.sum_Ico_succ_top hj] at h1
  linarith [hT j]

end Good

end NonposCharge.Proofs.Con
