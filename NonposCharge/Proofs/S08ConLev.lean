import NonposCharge.Proofs.S05Cha
import NonposCharge.Proofs.S08ConGeom

/-!
# One level of the chains in Proposition 5.7 (`prop:cone`)

`Good X D t ω l v`: the properties of one outcome which are used, for the levels `l ≤ i ≤ ⌊t⌋`; `v i x` is the chosen vertex `v_i(x)`.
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

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P}

/-- `P₀(i) 2^{-i}`. -/
def rad (D : DepthParam d) (i : ℕ) : ℝ := D.P₀.eval (i : ℝ) * (2 : ℝ) ^ (-(i : ℝ))

/-- `2 C₀ 2^{-i} 𝔅_{t-i}`, the cost of an edge. -/
def unit (D : DepthParam d) (t : ℝ≥0) (i : ℕ) : ℝ := 2 * D.C₀ * (2 : ℝ) ^ (-(i : ℝ)) * D.B (t - i)

/-- The summand of `𝔤(x)` of level `i`. -/
def term (S : Setup K P) (ξ : ℝ) (D : DepthParam d) (t : ℝ≥0) (x : Space d) (ω : Ω) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(1 - 1 / 40) * (i : ℝ)) * D.B (t - i) * Real.exp (ξ * S.H 0 i x ω)

structure Good (X : MeshPoints S ξ) (D : DepthParam d) (t : ℝ≥0) (ω : Ω) (l : ℕ) (v : ℕ → Space d → Zd d) : Prop where
  hξ : 0 < ξ
  poly : IsRoutePoly d D.P₀
  C₀_pos : 0 < D.C₀
  split : ∀ i : ℕ, i ≤ ⌊t⌋₊ → ∀ z, S.H 0 t z ω = S.H 0 i z ω + S.H i t z ω
  B_pos : ∀ i : ℕ, 0 < D.B (t - i)
  near : ∀ i, l ≤ i → i ≤ ⌊t⌋₊ → ∀ x, (X.labels D t ω).IsNear i x (v i x)
  evR : ∀ i, l ≤ i → i ≤ ⌊t⌋₊ → (X.labels D t ω).eventR i
  evO : ∀ i, l ≤ i → i ≤ ⌊t⌋₊ → S.eventO ξ D t i ω
  rad_le : ∀ i, l ≤ i → rad D i ≤ D.geo.rad
  rad_succ : ∀ i, l ≤ i → rad D (i + 1) ≤ rad D i
  bud : ∀ i : ℕ, l ≤ i → (12 * D.P₀.eval (i : ℝ) + 1) * D.P₀.eval (i : ℝ) * (2 * D.C₀) ≤ 1 / 8 * (2 : ℝ) ^ (1 / 50 * (i : ℝ))

omit [NeZero d] in
theorem cbox_trans {x y z : Space d} {r s : ℝ} (hz : z ∈ cbox y r) (hy : y ∈ cbox x s) : z ∈ cbox x (s + r) := fun i => by
  linarith [abs_sub_le (z i) (y i) (x i), hz i, hy i]

omit [NeZero d] in
theorem cbox_le {x : Space d} {r s : ℝ} (h : r ≤ s) : cbox x r ⊆ cbox x s := fun _ hy i => (hy i).trans h

omit [NeZero d] in
theorem cbox_symm {x y : Space d} {r : ℝ} (h : x ∈ cbox y r) : y ∈ cbox x r := fun i => by rw [abs_sub_comm]; exact h i

theorem natCast_le {t : ℝ≥0} {i : ℕ} (hi : i ≤ ⌊t⌋₊) : (i : ℝ) ≤ t := by
  exact_mod_cast (Nat.cast_le.2 hi).trans (Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ t))

namespace Good

variable {X : MeshPoints S ξ} {D : DepthParam d} {t : ℝ≥0} {ω : Ω} {l : ℕ} {v : ℕ → Space d → Zd d} (h : Good X D t ω l v)
include h

theorem eval_ge (i : ℕ) : 128 ≤ D.P₀.eval (i : ℝ) := by
  have h1 := h.poly.le_eval i i.cast_nonneg
  linarith [one_le_rOne d]

theorem rad_ge (i : ℕ) : 128 * (2 : ℝ) ^ (-(i : ℝ)) ≤ rad D i :=
  mul_le_mul_of_nonneg_right (h.eval_ge i) (Sha.two_rpow_pos _).le

theorem rad_pos (i : ℕ) : 0 < rad D i := lt_of_lt_of_le (mul_pos (by norm_num) (Sha.two_rpow_pos _)) (h.rad_ge i)

theorem unit_pos (i : ℕ) : 0 < unit D t i := by
  have := h.C₀_pos; have := h.B_pos i; have := Sha.two_rpow_pos (i : ℝ)
  unfold unit; positivity

theorem term_pos (x : Space d) (i : ℕ) : 0 < term S ξ D t x ω i := by
  have := h.B_pos i; unfold term; positivity

theorem rad_anti {i j : ℕ} (hi : l ≤ i) (hij : i ≤ j) : rad D j ≤ rad D i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (h.rad_succ n (hi.trans hn)).trans ih

theorem rad_le_two (i : ℕ) : rad D i ≤ 2 * rad D (i + 1) := by
  have h1 : D.P₀.eval (i : ℝ) ≤ D.P₀.eval ((i + 1 : ℕ) : ℝ) := eval_mono h.poly.coeff_nonneg i.cast_nonneg (by push_cast; linarith)
  have h2 : (2 : ℝ) ^ (-(i : ℝ)) = 2 * (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ)) := by
    nth_rewrite 2 [← Real.rpow_one 2]
    rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
  unfold rad
  rw [h2]
  have := Sha.two_rpow_pos ((i + 1 : ℕ) : ℝ)
  nlinarith

theorem sub_dom {x : Space d} (hx : x ∈ D.geo.core) {i : ℕ} (hi : l ≤ i) : cbox x (rad D i) ⊆ D.geo.dom :=
  cbox_sub_dom D.geo hx (h.rad_le i hi)

theorem pt_mem_rad {i : ℕ} (hi : l ≤ i) (hiT : i ≤ ⌊t⌋₊) (x : Space d) : X.pt t i (v i x) ω ∈ cbox x (rad D i) :=
  edgeDom_sub (D := D) h.poly (h.near i hi hiT x) (pt_mem_edgeDom X t i (v i x) ω)

/-- From `H_{i,t}` to `H_t`. -/
theorem up {i : ℕ} (hiT : i ≤ ⌊t⌋₊) {V : Set (Space d)} {p q : Space d} {c b : ℝ} (hj : Joined ξ (fun z => S.H i t z ω) V p q (ENNReal.ofReal c))
    (hb : ∀ z ∈ V, S.H 0 i z ω ≤ b) : Joined ξ (S.sharp t ω) V p q (ENNReal.ofReal (Real.exp (ξ * b) * c)) := by
  obtain ⟨Q, h1, h2, h3⟩ := hj
  refine ⟨Q, h1, h2, (Sha.length_le_of_split h.hξ (g := fun z => S.H i t z ω) (b := b) fun s hs => ?_).trans ?_⟩
  · rw [Setup.sharp_apply, h.split i hiT]; linarith [hb _ (h2 hs)]
  · rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; exact mul_le_mul' le_rfl h3

/-- Routes of level `i` along a chain of points with small steps. -/
theorem chain_level {i : ℕ} (hi : l ≤ i) (hiT : i ≤ ⌊t⌋₊) {V : Set (Space d)} {b : ℝ} {z : ℕ → Space d} (hz : ∀ a, z a ∈ D.geo.core)
    (hV : ∀ a, cbox (z a) (rad D i) ⊆ V) (hb : ∀ a, ∀ q ∈ cbox (z a) (rad D i), S.H 0 i q ω ≤ b)
    (hs : ∀ a k, |z a k - z (a + 1) k| ≤ 4 * (2 : ℝ) ^ (-(i : ℝ))) (n : ℕ) :
    Joined ξ (S.sharp t ω) V (X.pt t i (v i (z 0)) ω) (X.pt t i (v i (z n)) ω)
      (ENNReal.ofReal (n * (Real.exp (ξ * b) * (D.P₀.eval (i : ℝ) * unit D t i)))) := by
  have hP := h.eval_ge i
  have hu := h.unit_pos i
  induction n with
  | zero => exact (joined_self (hV 0 (h.pt_mem_rad hi hiT _))).mono subset_rfl zero_le
  | succ n ih =>
    obtain ⟨γ, hγ⟩ := h.poly.route_level (X.labels D t ω) i D.geo.isBounded_dom hiT (h.evR i hi hiT) (z n) (z (n + 1)) _ _ (hs n)
      (h.near i hi hiT _) (h.near i hi hiT _)
    have h1 := joined_route X (D := D) (natCast_le hiT) h.C₀_pos (h.B_pos i) (h.sub_dom (hz n) hi) hγ
    have h2 := (h.up hiT h1 (hb n)).mono (hV n) le_rfl
    refine (ih.trans (S.sharp t ω).continuous h2).mono subset_rfl (le_of_eq ?_)
    change _ + ENNReal.ofReal (Real.exp (ξ * b) * (D.P₀.eval (i : ℝ) * unit D t i)) = _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; push_cast; ring

/-- Routes of level `i` along a segment. -/
theorem seg_level {i : ℕ} (hi : l ≤ i) (hiT : i ≤ ⌊t⌋₊) {A V : Set (Space d)} {b : ℝ} (hA : Convex ℝ A) (hAc : A ⊆ D.geo.core)
    (hV : ∀ z ∈ A, cbox z (rad D i) ⊆ V) (hb : ∀ z ∈ A, ∀ q ∈ cbox z (rad D i), S.H 0 i q ω ≤ b) {p q : Space d} (hp : p ∈ A) (hq : q ∈ A)
    {N : ℕ} (hN : 0 < N) (hpq : ∀ k, |p k - q k| ≤ N * (2 : ℝ) ^ (-(i : ℝ))) :
    Joined ξ (S.sharp t ω) V (X.pt t i (v i p) ω) (X.pt t i (v i q) ω)
      (ENNReal.ofReal (N * (Real.exp (ξ * b) * (D.P₀.eval (i : ℝ) * unit D t i)))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let z : ℕ → Space d := fun a => HigherDimLFPP.segPath p q (min (a : ℝ) N / N)
  have hz : ∀ a, z a ∈ A := fun a => HigherDimLFPP.mapsTo_segPath hA hp hq
    ⟨by positivity, (div_le_one hN').2 (min_le_right _ _)⟩
  have h2 := Sha.two_rpow_pos (i : ℝ)
  have hs : ∀ a k, |z a k - z (a + 1) k| ≤ 4 * (2 : ℝ) ^ (-(i : ℝ)) := fun a k => by
    have e : z a k - z (a + 1) k = (min (a : ℝ) N - min ((a + 1 : ℕ) : ℝ) N) / N * (q k - p k) := by
      simp only [z, HigherDimLFPP.segPath, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    have h3 : |min (a : ℝ) N - min ((a + 1 : ℕ) : ℝ) N| ≤ 1 := by
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      push_cast; simp
    rw [e, abs_mul, abs_div, abs_of_pos hN', abs_sub_comm (q k)]
    calc |min (a : ℝ) N - min ((a + 1 : ℕ) : ℝ) N| / N * |p k - q k| ≤ 1 / N * (N * (2 : ℝ) ^ (-(i : ℝ))) := by
          gcongr; exact hpq k
      _ = (2 : ℝ) ^ (-(i : ℝ)) := by field_simp
      _ ≤ _ := by linarith
  have := h.chain_level hi hiT (V := V) (b := b) (fun a => hAc (hz a)) (fun a => hV _ (hz a)) (fun a => hb _ (hz a)) hs N
  have e0 : z 0 = p := by simp [z, HigherDimLFPP.segPath]
  have e1 : z N = q := by simp [z, HigherDimLFPP.segPath, hN'.ne']
  rwa [e0, e1] at this

/-! ### Costs -/

/-- The oscillation of `H_i` near `x`. -/
theorem osc {i : ℕ} (hi : l ≤ i) (hiT : i ≤ ⌊t⌋₊) {x z : Space d} (hx : x ∈ D.geo.core) (hz : z ∈ D.geo.dom) {r : ℝ} (hr : r ≤ 16 * rad D i)
    (hzx : z ∈ cbox x r) : S.H 0 i z ω ≤ S.H 0 i x ω + Real.log 2 / (200 * ξ) * i := by
  have hplus : ∀ y ∈ D.geo.dom, y ∈ D.geo.domPlus := fun y hy => ⟨y, hy, fun i => by simp⟩
  have := (h.evO i hi hiT).1 z (hplus z hz) x (hplus x (D.geo.core_subset hx)) fun k => by
    rw [mul_assoc]; exact (hzx k).trans hr
  linarith [(abs_le.1 this).2]

/-- At most `(12 P₀(i) + 1) P₀(i)` edges near `x` cost at most an eighth of the summand. -/
theorem cost_le {i : ℕ} (hi : l ≤ i) (x : Space d) {M : ℝ} (hM : M ≤ (12 * D.P₀.eval (i : ℝ) + 1) * D.P₀.eval (i : ℝ)) :
    M * (Real.exp (ξ * (S.H 0 i x ω + Real.log 2 / (200 * ξ) * i)) * unit D t i) ≤ 1 / 8 * term S ξ D t x ω i := by
  have hξ := h.hξ
  have hC := h.C₀_pos
  have hB := h.B_pos i
  have hr := Sha.two_rpow_pos (i : ℝ)
  have e1 : Real.exp (ξ * (S.H 0 i x ω + Real.log 2 / (200 * ξ) * i)) = (2 : ℝ) ^ (1 / 200 * (i : ℝ)) * Real.exp (ξ * S.H 0 i x ω) := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]; congr 1; field_simp; ring
  have e2 : (2 : ℝ) ^ (-(1 - 1 / 40) * (i : ℝ)) = (2 : ℝ) ^ (1 / 50 * (i : ℝ)) * (2 : ℝ) ^ (1 / 200 * (i : ℝ)) * (2 : ℝ) ^ (-(i : ℝ)) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
  have h1 : M * (2 * D.C₀) ≤ 1 / 8 * (2 : ℝ) ^ (1 / 50 * (i : ℝ)) :=
    (mul_le_mul_of_nonneg_right hM (by positivity)).trans (h.bud i hi)
  unfold unit term
  rw [e1, e2]
  calc _ = M * (2 * D.C₀) * ((2 : ℝ) ^ (1 / 200 * (i : ℝ)) * Real.exp (ξ * S.H 0 i x ω) * (2 : ℝ) ^ (-(i : ℝ)) * D.B (t - i)) := by ring
    _ ≤ 1 / 8 * (2 : ℝ) ^ (1 / 50 * (i : ℝ)) * ((2 : ℝ) ^ (1 / 200 * (i : ℝ)) * Real.exp (ξ * S.H 0 i x ω) * (2 : ℝ) ^ (-(i : ℝ)) * D.B (t - i)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

/-- A segment of level `i` near `x`. -/
theorem seg_near {i : ℕ} (hi : l ≤ i) (hiT : i ≤ ⌊t⌋₊) {A V : Set (Space d)} (hA : Convex ℝ A) (hAc : A ⊆ D.geo.core)
    (hV : ∀ z ∈ A, cbox z (rad D i) ⊆ V) {x : Space d} (hx : x ∈ D.geo.core) (hAx : A ⊆ cbox x (15 * rad D i)) {p q : Space d} (hp : p ∈ A)
    (hq : q ∈ A) (hpq : q ∈ cbox p (12 * rad D i)) :
    Joined ξ (S.sharp t ω) V (X.pt t i (v i p) ω) (X.pt t i (v i q) ω) (ENNReal.ofReal (1 / 8 * term S ξ D t x ω i)) := by
  have hP := h.eval_ge i
  have hN : 12 * D.P₀.eval (i : ℝ) ≤ ⌈12 * D.P₀.eval (i : ℝ)⌉₊ := Nat.le_ceil _
  have hN' : (⌈12 * D.P₀.eval (i : ℝ)⌉₊ : ℝ) ≤ 12 * D.P₀.eval (i : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine (h.seg_level hi hiT hA hAc hV (b := S.H 0 i x ω + Real.log 2 / (200 * ξ) * i) (fun z hz q hq => ?_) hp hq
    (N := ⌈12 * D.P₀.eval (i : ℝ)⌉₊) (Nat.ceil_pos.2 (by positivity)) fun k => ?_).mono subset_rfl (ENNReal.ofReal_le_ofReal ?_)
  · exact h.osc hi hiT hx (h.sub_dom (hAc hz) hi hq) (by linarith) (cbox_trans hq (hAx hz))
  · rw [abs_sub_comm]
    refine (hpq k).trans ?_
    unfold rad
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hN (Sha.two_rpow_pos _).le
  · refine le_trans (le_of_eq ?_) (h.cost_le hi x (M := ⌈12 * D.P₀.eval (i : ℝ)⌉₊ * D.P₀.eval (i : ℝ)) (by gcongr))
    ring

end Good

end NonposCharge.Proofs.Con
