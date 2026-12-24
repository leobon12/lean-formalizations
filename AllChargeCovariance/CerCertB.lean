import AllChargeCovariance.CerCertA

/-!
# The certificate for `q > 0`, part 4b: one level of the chains

`Ctx`: the properties of one outcome from the level `Λ` on. `spt v i x` is the mesh point of level `i` near `x`. The proofs follow `NonposCharge.Proofs.S08ConLev`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd LAdj)
open NonposCharge NonposCharge.Proofs
open scoped NNReal ENNReal

namespace AllChargeCovariance.Cer
open Sta

variable {d : ℕ}

/-- `P₀(i) 2^{-i}`. -/
def radP (P₀ : Polynomial ℝ) (i : ℕ) : ℝ := P₀.eval (i : ℝ) * (2 : ℝ) ^ (-(i : ℝ))

/-- The summand of `g(x)` of level `i`. -/
def termE (ξ q : ℝ) (η : ℕ → Space d → ℝ) (x : Space d) (i : ℕ) : ℝ := (2 : ℝ) ^ ((-(ξ * q) + 1 / 20) * (i : ℝ)) * Real.exp (ξ * η i x)

theorem termE_pos (ξ q : ℝ) (η : ℕ → Space d → ℝ) (x : Space d) (i : ℕ) : 0 < termE ξ q η x i := by unfold termE; positivity

def spt (v : ℕ → Space d → Zd d) (i : ℕ) (x : Space d) : Space d := vtx i (v i x)

variable [NeZero d]

/-- What is used of one outcome. -/
structure Ctx (K : NoiseKernel d) (ξ : ℝ) (P₀ : Polynomial ℝ) (T C₁ : ℝ) (Λ : ℕ) (η : ℕ → Space d → ℝ) (E : ExtMetric (Space d)) (v : ℕ → Space d → Zd d) : Prop where
  hξ : 0 < ξ
  poly : IsRoutePoly d P₀
  hT : 0 < T
  one_le : 1 ≤ Λ
  cont : ∀ i, Continuous (η i)
  reg : IsLocallyRegular E
  mesh : MeshGood ξ (kapX K ξ) P₀ T C₁ Λ η E
  near : ∀ i, Λ ≤ i → ∀ x, (meshLab ξ (kapX K ξ) η E T (i + 1)).IsNear i x (v i x)
  rad_le : ∀ i, Λ ≤ i → 16 * radP P₀ i ≤ (2 : ℝ) ^ (-(i : ℝ) / 2)
  rad_succ : ∀ i, Λ ≤ i → radP P₀ (i + 1) ≤ radP P₀ i
  bud : ∀ i : ℕ, Λ ≤ i → (12 * P₀.eval (i : ℝ) + 1) * P₀.eval (i : ℝ) * T ≤ 1 / 8 * (2 : ℝ) ^ (1 / 50 * (i : ℝ))

namespace Ctx

variable {K : NoiseKernel d} {ξ : ℝ} {P₀ : Polynomial ℝ} {T C₁ : ℝ} {Λ : ℕ} {η : ℕ → Space d → ℝ} {E : ExtMetric (Space d)} {v : ℕ → Space d → Zd d}
  (h : Ctx K ξ P₀ T C₁ Λ η E v)
include h

theorem eval_ge (i : ℕ) : 2 * rOne d + 128 ≤ P₀.eval (i : ℝ) := by
  have h1 := h.poly.le_eval i i.cast_nonneg
  linarith

theorem eval_pos (i : ℕ) : 128 ≤ P₀.eval (i : ℝ) := by linarith [h.eval_ge i, Sha.one_le_rOne d]

theorem rad_ge (i : ℕ) : 128 * (2 : ℝ) ^ (-(i : ℝ)) ≤ radP P₀ i := mul_le_mul_of_nonneg_right (h.eval_pos i) (Sha.two_rpow_pos _).le

theorem rad_pos (i : ℕ) : 0 < radP P₀ i := lt_of_lt_of_le (mul_pos (by norm_num) (Sha.two_rpow_pos _)) (h.rad_ge i)

theorem rad_le_two (i : ℕ) : radP P₀ i ≤ 2 * radP P₀ (i + 1) := by
  have h1 : P₀.eval (i : ℝ) ≤ P₀.eval ((i + 1 : ℕ) : ℝ) := Con.eval_mono h.poly.coeff_nonneg i.cast_nonneg (by push_cast; linarith)
  unfold radP
  rw [S05Mta.two_rpow_succ]
  have := Sha.two_rpow_pos (i : ℝ)
  nlinarith

theorem rad_one {i : ℕ} (hi : Λ ≤ i) : 16 * radP P₀ i ≤ 1 :=
  (h.rad_le i hi).trans (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by have := i.cast_nonneg (α := ℝ); linarith))

/-- Boxes of radius `16 P₀(i)2^{-i}` are in `Ω`. -/
theorem sub_dom {x : Space d} (hx : x ∈ cbox (0 : Space d) 16) {i : ℕ} (hi : Λ ≤ i) {r : ℝ} (hr : r ≤ 16 * radP P₀ i) : cbox x r ⊆ obox 0 18 := fun z hz k => by
  have h1 := mem_cbox_trans hz hx k
  linarith [h.rad_one hi]

theorem spt_mem {i : ℕ} (hi : Λ ≤ i) (x : Space d) : spt v i x ∈ cbox x (1 / 2 * radP P₀ i) := fun k => by
  have := h.poly.near (h.near i hi x) k
  unfold radP; rw [← mul_assoc]; exact this

theorem spt_mem' {i : ℕ} (hi : Λ ≤ i) (x : Space d) : spt v i x ∈ cbox x (radP P₀ i) := cbox_sub_cbox (by linarith [h.rad_pos i]) (h.spt_mem hi x)

theorem nice_near {i : ℕ} (hi : Λ ≤ i) (x : Space d) : v i x ∈ (meshLab ξ (kapX K ξ) η E T (i + 1)).nice i :=
  (h.poly.component (meshLab ξ (kapX K ξ) η E T (i + 1)) i (HigherDimLQGMetric.DGZ.isBounded_obox _ _) (Nat.le_succ i) (h.mesh.clusters i hi)).1.1.2.1 (h.near i hi x).1

/-- One route of level `i`. -/
theorem level_step {i : ℕ} (hi : Λ ≤ i) {V : Set (Space d)} {b : ℝ} {x y : Space d} (hV : cbox x (radP P₀ i) ⊆ V) (hd : cbox x (radP P₀ i) ⊆ obox 0 18)
    (hb : ∀ p ∈ cbox x (radP P₀ i), η i p ≤ b) (hxy : ∀ k, |x k - y k| ≤ 4 * (2 : ℝ) ^ (-(i : ℝ))) :
    NonposCharge.intDist E V (spt v i x) (spt v i y) ≤ ENNReal.ofReal (P₀.eval (i : ℝ) * unitE ξ (charge K ξ) T b i) := by
  obtain ⟨γ, hγ⟩ := h.poly.route_level (meshLab ξ (kapX K ξ) η E T (i + 1)) i (HigherDimLQGMetric.DGZ.isBounded_obox _ _) (Nat.le_succ i) (h.mesh.clusters i hi) x y _ _ hxy
    (h.near i hi x) (h.near i hi y)
  exact (Bind.intDist_anti E hV _ _).trans (route_le h.hξ h.hT.le (h.cont i) h.reg hd hb hγ)

/-- Routes of level `i` along a chain of points with small steps. -/
theorem chain_level {i : ℕ} (hi : Λ ≤ i) {V : Set (Space d)} {b : ℝ} {z : ℕ → Space d} (hV : ∀ a, cbox (z a) (radP P₀ i) ⊆ V) (hd : ∀ a, cbox (z a) (radP P₀ i) ⊆ obox 0 18)
    (hb : ∀ a, ∀ p ∈ cbox (z a) (radP P₀ i), η i p ≤ b) (hs : ∀ a k, |z a k - z (a + 1) k| ≤ 4 * (2 : ℝ) ^ (-(i : ℝ))) (n : ℕ) :
    NonposCharge.intDist E V (spt v i (z 0)) (spt v i (z n)) ≤ ENNReal.ofReal (n * (P₀.eval (i : ℝ) * unitE ξ (charge K ξ) T b i)) := by
  have hP := h.eval_pos i
  have hu := unitE_nonneg (ξ := ξ) (q := charge K ξ) (b := b) h.hT.le i
  induction n with
  | zero => rw [Bind.intDist_self E (hV 0 (h.spt_mem' hi _))]; exact zero_le
  | succ n ih =>
    refine (Bind.intDist_triangle E V _ (spt v i (z n)) _).trans ((add_le_add ih (h.level_step hi (hV n) (hd n) (hb n) (hs n))).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; push_cast; ring

/-- Routes of level `i` along a segment. -/
theorem seg_level {i : ℕ} (hi : Λ ≤ i) {A V : Set (Space d)} {b : ℝ} (hA : Convex ℝ A) (hV : ∀ z ∈ A, cbox z (radP P₀ i) ⊆ V) (hd : ∀ z ∈ A, cbox z (radP P₀ i) ⊆ obox 0 18)
    (hb : ∀ z ∈ A, ∀ p ∈ cbox z (radP P₀ i), η i p ≤ b) {p q : Space d} (hp : p ∈ A) (hq : q ∈ A) {N : ℕ} (hN : 0 < N) (hpq : ∀ k, |p k - q k| ≤ N * (2 : ℝ) ^ (-(i : ℝ))) :
    NonposCharge.intDist E V (spt v i p) (spt v i q) ≤ ENNReal.ofReal (N * (P₀.eval (i : ℝ) * unitE ξ (charge K ξ) T b i)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let z : ℕ → Space d := fun a => HigherDimLFPP.segPath p q (min (a : ℝ) N / N)
  have hz : ∀ a, z a ∈ A := fun a => HigherDimLFPP.mapsTo_segPath hA hp hq ⟨by positivity, (div_le_one hN').2 (min_le_right _ _)⟩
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
  have := h.chain_level hi (V := V) (b := b) (fun a => hV _ (hz a)) (fun a => hd _ (hz a)) (fun a => hb _ (hz a)) hs N
  have e0 : z 0 = p := by simp [z, HigherDimLFPP.segPath]
  have e1 : z N = q := by simp [z, HigherDimLFPP.segPath, hN'.ne']
  rwa [e0, e1] at this

/-- The oscillation of `η_i` near `x`. -/
theorem osc {i : ℕ} (hi : Λ ≤ i) {x z : Space d} (hx : x ∈ cbox (0 : Space d) 16) {r : ℝ} (hr : r ≤ 16 * radP P₀ i) (hzx : z ∈ cbox x r) :
    η i z ≤ η i x + Real.log 2 / (200 * ξ) * i := by
  have h0 := h.rad_pos i
  have hx' : x ∈ obox (0 : Space d) 18 := h.sub_dom hx hi le_rfl (self_mem_cbox x (by positivity))
  have := h.mesh.osc i hi z (h.sub_dom hx hi hr hzx) x hx' fun k => by
    rw [mul_assoc]; exact (hzx k).trans hr
  linarith [(abs_le.1 this).2]

/-- At most `(12 P₀(i) + 1) P₀(i)` edges near `x` cost at most an eighth of the summand. -/
theorem cost_le {i : ℕ} (hi : Λ ≤ i) (x : Space d) {M : ℝ} (hM : M ≤ (12 * P₀.eval (i : ℝ) + 1) * P₀.eval (i : ℝ)) :
    M * unitE ξ (charge K ξ) T (η i x + Real.log 2 / (200 * ξ) * i) i ≤ 1 / 8 * termE ξ (charge K ξ) η x i := by
  have hξ := h.hξ
  have hT := h.hT
  have e1 : Real.exp (ξ * (η i x + Real.log 2 / (200 * ξ) * i)) = (2 : ℝ) ^ (1 / 200 * (i : ℝ)) * Real.exp (ξ * η i x) := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]; congr 1; field_simp; ring
  have h1 : M * T ≤ 1 / 8 * (2 : ℝ) ^ (1 / 50 * (i : ℝ)) := (mul_le_mul_of_nonneg_right hM hT.le).trans (h.bud i hi)
  have h2 : (2 : ℝ) ^ (1 / 50 * (i : ℝ)) * (2 : ℝ) ^ (1 / 200 * (i : ℝ)) * (2 : ℝ) ^ (-(ξ * charge K ξ) * (i : ℝ)) ≤ (2 : ℝ) ^ ((-(ξ * charge K ξ) + 1 / 20) * (i : ℝ)) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have := i.cast_nonneg (α := ℝ)
    linarith
  unfold unitE termE
  rw [e1]
  calc _ = M * T * ((2 : ℝ) ^ (1 / 200 * (i : ℝ)) * Real.exp (ξ * η i x) * (2 : ℝ) ^ (-(ξ * charge K ξ) * (i : ℝ))) := by ring
    _ ≤ 1 / 8 * (2 : ℝ) ^ (1 / 50 * (i : ℝ)) * ((2 : ℝ) ^ (1 / 200 * (i : ℝ)) * Real.exp (ξ * η i x) * (2 : ℝ) ^ (-(ξ * charge K ξ) * (i : ℝ))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 1 / 8 * ((2 : ℝ) ^ (1 / 50 * (i : ℝ)) * (2 : ℝ) ^ (1 / 200 * (i : ℝ)) * (2 : ℝ) ^ (-(ξ * charge K ξ) * (i : ℝ)) * Real.exp (ξ * η i x)) := by ring
    _ ≤ _ := by gcongr

/-- A segment of level `i` near `x`. -/
theorem seg_near {i : ℕ} (hi : Λ ≤ i) {A V : Set (Space d)} (hA : Convex ℝ A) (hV : ∀ z ∈ A, cbox z (radP P₀ i) ⊆ V) {x : Space d} (hx : x ∈ cbox (0 : Space d) 16)
    (hAx : A ⊆ cbox x (15 * radP P₀ i)) {p q : Space d} (hp : p ∈ A) (hq : q ∈ A) (hpq : q ∈ cbox p (12 * radP P₀ i)) :
    NonposCharge.intDist E V (spt v i p) (spt v i q) ≤ ENNReal.ofReal (1 / 8 * termE ξ (charge K ξ) η x i) := by
  have hP := h.eval_pos i
  have hN : 12 * P₀.eval (i : ℝ) ≤ ⌈12 * P₀.eval (i : ℝ)⌉₊ := Nat.le_ceil _
  have hN' : (⌈12 * P₀.eval (i : ℝ)⌉₊ : ℝ) ≤ 12 * P₀.eval (i : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hsub : ∀ z ∈ A, cbox z (radP P₀ i) ⊆ cbox x (16 * radP P₀ i) := fun z hz w hw => cbox_sub_cbox (by linarith) (mem_cbox_trans hw (hAx hz))
  refine (h.seg_level hi hA hV (b := η i x + Real.log 2 / (200 * ξ) * i) (fun z hz => (hsub z hz).trans (h.sub_dom hx hi le_rfl))
    (fun z hz w hw => h.osc hi hx le_rfl (hsub z hz hw)) hp hq (N := ⌈12 * P₀.eval (i : ℝ)⌉₊) (Nat.ceil_pos.2 (by positivity)) fun k => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [abs_sub_comm]
    refine (hpq k).trans ?_
    unfold radP
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hN (Sha.two_rpow_pos _).le
  · rw [← mul_assoc]
    exact h.cost_le hi x (by gcongr)

/-- From level `i` to level `i + 1` at a point `y` near `x`. -/
theorem near_up {i : ℕ} (hi : Λ ≤ i) {V : Set (Space d)} {x y : Space d} (hx : x ∈ cbox (0 : Space d) 16) (hy : y ∈ cbox x (2 * radP P₀ i)) (hV : cbox y (radP P₀ i) ⊆ V) :
    NonposCharge.intDist E V (spt v i y) (spt v (i + 1) y) ≤
      ENNReal.ofReal (1 / 8 * termE ξ (charge K ξ) η x i) + ENNReal.ofReal (1 / 8 * termE ξ (charge K ξ) η x (i + 1)) := by
  have hi' : Λ ≤ i + 1 := hi.trans (Nat.le_succ i)
  have hr := h.rad_pos i
  have hP := h.eval_ge i
  have hr1 := Sha.one_le_rOne d
  have hP' := h.eval_pos (i + 1)
  have h2 := Sha.two_rpow_pos (i : ℝ)
  have hsub : cbox y (radP P₀ i) ⊆ cbox x (3 * radP P₀ i) := fun w hw => cbox_sub_cbox (by linarith) (mem_cbox_trans hw hy)
  have hdom : cbox y (radP P₀ i) ⊆ obox 0 18 := hsub.trans (h.sub_dom hx hi (by linarith))
  have hE1 : obox (vtx i (v i y)) (rOne d * (2 : ℝ) ^ (-(i : ℝ))) ⊆ cbox y (radP P₀ i) := fun w hw => by
    refine cbox_sub_cbox ?_ (mem_cbox_trans (z := w) (y := vtx i (v i y)) (fun k => (hw k).le) (h.spt_mem hi y))
    unfold radP; nlinarith
  have a1 : NonposCharge.intDist E V (spt v i y) (vtx (i + 1) (child (v i y))) ≤ ENNReal.ofReal (1 / 8 * termE ξ (charge K ξ) η x i) := by
    refine ((Bind.intDist_anti E (hE1.trans hV) _ _).trans (inter_le (K := K) h.hξ (Nat.lt_succ_self i) (h.cont i) h.reg (h.nice_near hi y) (hdom (h.spt_mem' hi y))
      (b := η i x + Real.log 2 / (200 * ξ) * i) fun p hp => h.osc hi hx (by linarith) (hsub (hE1 hp)))).trans (ENNReal.ofReal_le_ofReal ?_)
    have := h.cost_le hi x (M := 1) (by nlinarith)
    rwa [one_mul] at this
  have hs : cbox y (radP P₀ (i + 1)) ⊆ cbox y (radP P₀ i) := cbox_sub_cbox (h.rad_succ i hi)
  have h4 := h.rad_le_two i
  have a2 : NonposCharge.intDist E V (vtx (i + 1) (child (v i y))) (spt v (i + 1) y) ≤ ENNReal.ofReal (1 / 8 * termE ξ (charge K ξ) η x (i + 1)) := by
    obtain ⟨γ, hγ⟩ := h.poly.route_up (meshLab ξ (kapX K ξ) η E T (i + 1 + 1)) i (HigherDimLQGMetric.DGZ.isBounded_obox _ _) (show i < i + 1 + 1 by omega)
      (eventR_top (Nat.lt_succ_self i) (by omega) (h.mesh.clusters i hi)) (h.mesh.clusters (i + 1) hi') y _ _ (isNear_top (Nat.lt_succ_self i) (by omega) (h.near i hi y))
      (h.near (i + 1) hi' y)
    have e1 : P₀.eval ((i : ℝ) + 1) * (2 : ℝ) ^ (-(i : ℝ) - 1) = radP P₀ (i + 1) := by unfold radP; push_cast; congr 2; ring
    rw [e1] at hγ
    refine ((Bind.intDist_anti E (hs.trans hV) _ _).trans (route_le (K := K) h.hξ h.hT.le (h.cont (i + 1)) h.reg (hs.trans hdom)
      (b := η (i + 1) x + Real.log 2 / (200 * ξ) * ((i + 1 : ℕ) : ℝ)) (fun p hp => h.osc hi' hx (r := 3 * radP P₀ i) (by linarith [h.rad_pos (i + 1)]) (hsub (hs hp))) hγ)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine h.cost_le hi' x ?_
    push_cast at hP' ⊢; nlinarith
  exact (Bind.intDist_triangle E V _ _ _).trans (add_le_add a1 a2)

end Ctx

end AllChargeCovariance.Cer
