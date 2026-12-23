import NonposCharge.Proofs.S06TamNum
import NonposCharge.Defs.S16

/-!
# Proposition 6.3 (`prop:tame`): the estimate for one outcome

`Tame X D t ω m v z K₀ R L`: the properties of the outcome which are used; `R = max(C_*,0)`, `L j` is the error `C log(j+2)` in Lemma 6.1.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S06Tam

open Sha

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P}

structure Tame (X : MeshPoints S ξ) (D : DepthParam d) (t : ℝ≥0) (ω : Ω) (m : ℕ) (v : ℕ → Space d → Zd d) (z : Space d) (K₀ R : ℝ)
    (L : ℕ → ℝ) : Prop where
  good : Con.Good X D t ω m v
  hmt : m ≤ ⌊t⌋₊
  core : D.geo.core = cbox 0 4
  dom : D.geo.dom ⊆ cbox 0 8
  hz : z ∈ cbox (0 : Space d) 3
  R_nonneg : 0 ≤ R
  R_le : R * (2 : ℝ) ^ (-(m : ℝ)) ≤ 1
  R_le' : R ≤ D.P₀.eval (m : ℝ)
  Bt_pos : 0 < D.B t
  K₀_nonneg : 0 ≤ K₀
  sub_le : ∀ j ≤ ⌊t⌋₊, D.B (t - j) ≤ K₀ * (2 : ℝ) ^ ((chi K ξ + 1 / 100) * (j : ℝ)) * D.B t
  m1 : 1 / 2 ≤ ξ * (charge K ξ + betaPar d ξ)
  m2 : ξ * (charge K ξ - alphaPar K ξ) = 1 / 4
  beta : 0 < betaPar d ξ
  poly_le : D.P₀.eval (m : ℝ) ≤ (2 : ℝ) ^ (1 / 100 * (m : ℝ))
  /-- Lemma 6.1 -/
  ins : ∀ j, m ≤ j → j ≤ ⌊t⌋₊ → ∀ y : Space d, ‖y - z‖ ≤ Real.sqrt d * (R * (2 : ℝ) ^ (-(j : ℝ)) + Con.rad D j) →
    j * Real.log 2 - L j ≤ S.bandCov 0 t y z
  L_le : ∀ j, m ≤ j → ξ * betaPar d ξ * L j ≤ Real.log 2 * (j / 100)
  walk0 : S.H 0 m z ω ≤ Real.log 2 / (8 * ξ) * m
  walk : ∀ i : ℕ, S.H 0 ((m + i : ℕ) : ℝ) z ω - S.H 0 m z ω ≤ (alphaPar K ξ + betaPar d ξ) * Real.log 2 * i + Real.log 2 / (16 * ξ) * m
  /-- Proposition 5.6 -/
  chain : ∀ x ∈ D.geo.core, ∃ (Q : ℕ → ℝ → Space d) (p : ℕ → Space d), p m = X.pt t m (v m x) ω ∧ p (⌊t⌋₊ + 1) = x ∧
    ∀ j : ℕ, m ≤ j → j ≤ ⌊t⌋₊ → IsPolygonal (Q j) (p j) (p (j + 1)) ∧ MapsTo (Q j) (Icc 0 1) (cbox x (Con.rad D j)) ∧
      weightedLength ξ (fun y => S.H j t y ω) (Q j) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(1 - 1 / 50) * (j : ℝ)) * D.B (t - j))

omit [NeZero d] in
theorem norm_sub_le {x z y : Space d} {r s : ℝ} (hx : x ∈ cbox z r) (hy : y ∈ cbox x s) : ‖y - z‖ ≤ Real.sqrt d * (r + s) :=
  norm_le_of_mem_cbox_S04Aco (Con.cbox_trans hy hx)

namespace Tame

variable {X : MeshPoints S ξ} {D : DepthParam d} {t : ℝ≥0} {ω : Ω} {m : ℕ} {v : ℕ → Space d → Zd d} {z : Space d} {K₀ R : ℝ} {L : ℕ → ℝ}
  (h : Tame X D t ω m v z K₀ R L)
include h

omit h in
theorem continuous_f : Continuous fun y => S.insertedOne ξ t z y ω :=
  (S.continuous_H t.coe_nonneg ω).sub ((S.continuous_bandCov_left t.coe_nonneg z).const_mul _)

theorem near_core {x : Space d} (hx : x ∈ cbox z (R * (2 : ℝ) ^ (-(m : ℝ)))) : x ∈ D.geo.core := by
  rw [h.core]
  exact Con.cbox_le (by linarith [h.R_le]) (Con.cbox_trans hx h.hz)

theorem z_mem : z ∈ cbox z (R * (2 : ℝ) ^ (-(m : ℝ))) := fun i => by
  have := h.R_nonneg; have := Sha.two_rpow_pos (m : ℝ)
  rw [sub_self, abs_zero]; positivity

/-- A chain with the bounds `ξ b_j ≤ U + e_j log 2` for the exponents of the pieces. -/
theorem chain_le {x : Space d} (hx : x ∈ D.geo.core) {U σ : ℝ} (b e : ℕ → ℝ)
    (hσ : ∀ n, ∑ j ∈ Finset.Icc m n, (2 : ℝ) ^ (-((m : ℝ) / 4) - ((j : ℝ) - m) / 5) ≤ σ * (2 : ℝ) ^ (-((m : ℝ) / 4)))
    (hb : ∀ j, m ≤ j → j ≤ ⌊t⌋₊ → ∀ y ∈ cbox x (Con.rad D j), S.H 0 j y ω - betaPar d ξ * S.bandCov 0 t y z ≤ b j)
    (hbe : ∀ j, m ≤ j → j ≤ ⌊t⌋₊ → ξ * b j ≤ U + Real.log 2 * e j)
    (he : ∀ j, m ≤ j → j ≤ ⌊t⌋₊ → e j + -(1 - 1 / 50) * (j : ℝ) + (chi K ξ + 1 / 100) * (j : ℝ) ≤ -((m : ℝ) / 4) - ((j : ℝ) - m) / 5) :
    weightedDistanceIn ξ (fun y => S.insertedOne ξ t z y ω) (cbox 0 8) (X.pt t m (v m x) ω) x ≤
      ENNReal.ofReal (K₀ * D.B t * Real.exp U * (σ * (2 : ℝ) ^ (-((m : ℝ) / 4)))) := by
  obtain ⟨Q, p, hp, hpx, hQ⟩ := h.chain x hx
  have hKB : 0 ≤ K₀ * D.B t := mul_nonneg h.K₀_nonneg h.Bt_pos.le
  have hpc : ∀ j, m ≤ j → j ≤ ⌊t⌋₊ → weightedDistanceIn ξ (fun y => S.insertedOne ξ t z y ω) (cbox 0 8) (p j) (p (j + 1)) ≤
      ENNReal.ofReal (K₀ * D.B t * Real.exp U * (2 : ℝ) ^ (-((m : ℝ) / 4) - ((j : ℝ) - m) / 5)) := fun j hj hjt => by
    obtain ⟨h1, h2, h3⟩ := hQ j hj hjt
    have h4 := joined_change h.good.hξ (f := fun y => S.insertedOne ξ t z y ω) (b := b j) ⟨Q j, h1, h2, h3⟩ fun y hy => by
      simp only [Setup.insertedOne]
      rw [h.good.split j hjt y]
      linarith [hb j hj hjt y hy]
    refine (Con.Joined.dist_le (h4.mono ((h.good.sub_dom hx hj).trans h.dom) le_rfl)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact term_le (h.sub_le j hjt) hKB (hbe j hj hjt) (he j hj hjt)
  rw [← hp]
  conv_lhs => rw [← hpx]
  refine (Sha.dist_chain_le (continuous_f (S := S) (ξ := ξ) (t := t) (ω := ω) (z := z)) h.hmt hpc).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hσ _) (by positivity))

/-- Step 1: the chain at `x`. -/
theorem step_x {x : Space d} (hx : x ∈ cbox z (R * (2 : ℝ) ^ (-(m : ℝ)))) {u σ : ℝ}
    (hσ : ∀ n, ∑ j ∈ Finset.Icc m n, (2 : ℝ) ^ (-((m : ℝ) / 4) - ((j : ℝ) - m) / 5) ≤ σ * (2 : ℝ) ^ (-((m : ℝ) / 4)))
    (hu : ∀ i : ℕ, m + i ≤ ⌊t⌋₊ → S.H 0 ((m + i : ℕ) : ℝ) x ω - S.H 0 m z ω ≤ alphaPar K ξ * i * Real.log 2 + u) :
    weightedDistanceIn ξ (fun y => S.insertedOne ξ t z y ω) (cbox 0 8) (X.pt t m (v m x) ω) x ≤
      ENNReal.ofReal (K₀ * D.B t * Real.exp (ξ * u) * (σ * (2 : ℝ) ^ (-((m : ℝ) / 4)))) := by
  have hξ := h.good.hξ
  have hxc := h.near_core hx
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set q := charge K ξ
  set β := betaPar d ξ with hβ
  refine h.chain_le hxc
    (b := fun j => S.H 0 j x ω + Real.log 2 / (200 * ξ) * j - β * (m * Real.log 2 - L m))
    (e := fun j => (m : ℝ) / 8 + (ξ * q - 1 / 4) * ((j : ℝ) - m) + j / 200 - ξ * β * m + m / 100) hσ (fun j hj hjt y hy => ?_)
    (fun j hj hjt => ?_) fun j hj hjt => ?_
  · have h1 := h.good.osc hj hjt hxc (h.good.sub_dom hxc hj hy) (by linarith [h.good.rad_pos j]) hy
    have h2 := h.ins m le_rfl h.hmt y (norm_sub_le hx (Con.cbox_le (h.good.rad_anti le_rfl hj) hy))
    have h3 := mul_le_mul_of_nonneg_left h2 h.beta.le
    linarith
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have h1 := mul_le_mul_of_nonneg_left (hu i hjt) hξ.le
    have h2 := mul_le_mul_of_nonneg_left h.walk0 hξ.le
    have h3 := h.L_le m le_rfl
    have h4 : ξ * (Real.log 2 / (8 * ξ) * m) = Real.log 2 * (m / 8) := by field_simp
    have h5 : ξ * (Real.log 2 / (200 * ξ) * ((m + i : ℕ) : ℝ)) = Real.log 2 * (((m + i : ℕ) : ℝ) / 200) := by field_simp
    have h6 : ξ * alphaPar K ξ = ξ * q - 1 / 4 := by linarith [h.m2]
    have h7 : ξ * (alphaPar K ξ * i * Real.log 2 + u) = (ξ * q - 1 / 4) * i * Real.log 2 + ξ * u := by rw [← h6]; ring
    rw [h4] at h2
    rw [h7] at h1
    have h8 : ((m + i : ℕ) : ℝ) - m = i := by push_cast; ring
    rw [h8]
    calc _ = ξ * (S.H 0 ((m + i : ℕ) : ℝ) x ω - S.H 0 m z ω) + ξ * S.H 0 m z ω + ξ * (Real.log 2 / (200 * ξ) * ((m + i : ℕ) : ℝ)) -
          ξ * β * m * Real.log 2 + ξ * β * L m := by ring
      _ ≤ _ := by rw [h5]; linarith
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have h1 := mul_le_mul_of_nonneg_right h.m1 (m.cast_nonneg (α := ℝ))
    have h2 := i.cast_nonneg (α := ℝ)
    have h3 := m.cast_nonneg (α := ℝ)
    unfold chi
    push_cast
    nlinarith

/-- Step 2: the chain at `z`. -/
theorem step_z {σ : ℝ}
    (hσ : ∀ n, ∑ j ∈ Finset.Icc m n, (2 : ℝ) ^ (-((m : ℝ) / 4) - ((j : ℝ) - m) / 5) ≤ σ * (2 : ℝ) ^ (-((m : ℝ) / 4))) :
    weightedDistanceIn ξ (fun y => S.insertedOne ξ t z y ω) (cbox 0 8) (X.pt t m (v m z) ω) z ≤
      ENNReal.ofReal (K₀ * D.B t * Real.exp 0 * (σ * (2 : ℝ) ^ (-((m : ℝ) / 4)))) := by
  have hξ := h.good.hξ
  have hzc := h.near_core h.z_mem
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set q := charge K ξ
  set β := betaPar d ξ with hβ
  refine h.chain_le hzc
    (b := fun j => S.H 0 j z ω + Real.log 2 / (200 * ξ) * j - β * (j * Real.log 2 - L j))
    (e := fun j => 3 * (m : ℝ) / 16 + (ξ * q - 1 / 4 + ξ * β) * ((j : ℝ) - m) + j / 200 - ξ * β * j + j / 100) hσ (fun j hj hjt y hy => ?_)
    (fun j hj hjt => ?_) fun j hj hjt => ?_
  · have h1 := h.good.osc hj hjt hzc (h.good.sub_dom hzc hj hy) (by linarith [h.good.rad_pos j]) hy
    have hzz : z ∈ cbox z (R * (2 : ℝ) ^ (-(j : ℝ))) := fun i => by
      have := h.R_nonneg; have := Sha.two_rpow_pos (j : ℝ)
      rw [sub_self, abs_zero]; positivity
    have h2 := h.ins j hj hjt y (norm_sub_le hzz hy)
    have h3 := mul_le_mul_of_nonneg_left h2 h.beta.le
    linarith
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have h1 := mul_le_mul_of_nonneg_left (h.walk i) hξ.le
    have h2 := mul_le_mul_of_nonneg_left h.walk0 hξ.le
    have h3 := h.L_le (m + i) hj
    have h4 : ξ * (Real.log 2 / (8 * ξ) * m) = Real.log 2 * (m / 8) := by field_simp
    have h5 : ξ * (Real.log 2 / (200 * ξ) * ((m + i : ℕ) : ℝ)) = Real.log 2 * (((m + i : ℕ) : ℝ) / 200) := by field_simp
    have h6 : ξ * alphaPar K ξ = ξ * q - 1 / 4 := by linarith [h.m2]
    have h7 : ξ * ((alphaPar K ξ + β) * Real.log 2 * i + Real.log 2 / (16 * ξ) * m) =
        (ξ * q - 1 / 4 + ξ * β) * i * Real.log 2 + Real.log 2 * (m / 16) := by rw [← h6]; field_simp
    rw [h4] at h2
    rw [h7] at h1
    have h8 : ((m + i : ℕ) : ℝ) - m = i := by push_cast; ring
    rw [h8]
    calc _ = ξ * (S.H 0 ((m + i : ℕ) : ℝ) z ω - S.H 0 m z ω) + ξ * S.H 0 m z ω + ξ * (Real.log 2 / (200 * ξ) * ((m + i : ℕ) : ℝ)) -
          ξ * β * ((m + i : ℕ) : ℝ) * Real.log 2 + ξ * β * L (m + i) := by ring
      _ ≤ _ := by rw [h5]; linarith
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have h1 := mul_le_mul_of_nonneg_right h.m1 (m.cast_nonneg (α := ℝ))
    have h2 := i.cast_nonneg (α := ℝ)
    have h3 := m.cast_nonneg (α := ℝ)
    unfold chi
    push_cast
    nlinarith

/-- Step 3: the route from `v_m(x)` to `v_m(z)`. -/
theorem step_join {x : Space d} (hx : x ∈ cbox z (R * (2 : ℝ) ^ (-(m : ℝ)))) {N : ℕ} (hN : 0 < N) (hRN : R ≤ N) :
    weightedDistanceIn ξ (fun y => S.insertedOne ξ t z y ω) (cbox 0 8) (X.pt t m (v m x) ω) (X.pt t m (v m z) ω) ≤
      ENNReal.ofReal (2 * D.C₀ * N * (K₀ * D.B t * Real.exp 0 * (2 : ℝ) ^ (-((m : ℝ) / 4)))) := by
  have hξ := h.good.hξ
  have hzc := h.near_core h.z_mem
  have hr := Sha.two_rpow_pos (m : ℝ)
  have hrad := h.good.rad_pos m
  have hRr : R * (2 : ℝ) ^ (-(m : ℝ)) ≤ Con.rad D m := mul_le_mul_of_nonneg_right h.R_le' hr.le
  set β := betaPar d ξ with hβ
  set q := charge K ξ
  have hrad1 : Con.rad D m ≤ 1 := (h.good.rad_le m le_rfl).trans D.geo.rad_lt_one.le
  have hA : cbox z (R * (2 : ℝ) ^ (-(m : ℝ))) ⊆ D.geo.core := fun y hy => h.near_core hy
  set b₀ := S.H 0 m z ω + Real.log 2 / (200 * ξ) * m with hb₀
  have h1 := h.good.seg_level (V := cbox z (R * (2 : ℝ) ^ (-(m : ℝ)) + Con.rad D m)) (b := b₀) le_rfl h.hmt (PositiveQMetric.convex_cbox' _ _) hA
    (fun y hy w hw => Con.cbox_trans hw hy)
    (fun y hy w hw => h.good.osc le_rfl h.hmt hzc (h.good.sub_dom (hA hy) le_rfl hw) (by linarith) (Con.cbox_trans hw hy))
    hx h.z_mem hN fun k => (hx k).trans (mul_le_mul_of_nonneg_right hRN hr.le)
  have h2 := joined_change hξ (f := fun y => S.insertedOne ξ t z y ω) (b := -(β * (m * Real.log 2 - L m))) h1 fun y hy => by
    have h3 := mul_le_mul_of_nonneg_left (h.ins m le_rfl h.hmt y (norm_le_of_mem_cbox_S04Aco hy)) h.beta.le
    simp only [Setup.insertedOne, Setup.sharp_apply]
    linarith
  have hsub : cbox z (R * (2 : ℝ) ^ (-(m : ℝ)) + Con.rad D m) ⊆ cbox 0 8 := fun y hy =>
    Con.cbox_le (by linarith [h.R_le]) (Con.cbox_trans hy h.hz)
  refine (Con.Joined.dist_le (h2.mono hsub le_rfl)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hC := h.good.C₀_pos
  have hB := h.good.B_pos m
  have hterm := term_le (ξb := ξ * (-(β * (m * Real.log 2 - L m)) + b₀)) (ξu := 0) (e₁ := (m : ℝ) / 8 + m / 200 - ξ * β * m + m / 100)
    (e₂ := 1 / 100 * (m : ℝ) + -(m : ℝ)) (e₃ := -((m : ℝ) / 4)) (h.sub_le m h.hmt) (mul_nonneg h.K₀_nonneg h.Bt_pos.le) ?_ ?_
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Real.rpow_add two_pos] at hterm
    unfold Con.unit
    have hsp : Real.exp (ξ * (-(β * (m * Real.log 2 - L m)) + b₀)) =
        Real.exp (ξ * -(β * (m * Real.log 2 - L m))) * Real.exp (ξ * b₀) := by rw [← Real.exp_add]; congr 1; ring
    calc _ = 2 * D.C₀ * N * (Real.exp (ξ * (-(β * (m * Real.log 2 - L m)) + b₀)) *
          (D.P₀.eval (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) * D.B (t - m))) := by rw [hsp]; ring
      _ ≤ 2 * D.C₀ * N * (Real.exp (ξ * (-(β * (m * Real.log 2 - L m)) + b₀)) *
          ((2 : ℝ) ^ (1 / 100 * (m : ℝ)) * (2 : ℝ) ^ (-(m : ℝ)) * D.B (t - m))) := by
          have := h.poly_le; gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hterm (by positivity)
  · have h2 := mul_le_mul_of_nonneg_left h.walk0 hξ.le
    have h3 := h.L_le m le_rfl
    have h4 : ξ * (Real.log 2 / (8 * ξ) * m) = Real.log 2 * (m / 8) := by field_simp
    have h5 : ξ * (Real.log 2 / (200 * ξ) * m) = Real.log 2 * ((m : ℝ) / 200) := by field_simp
    rw [h4] at h2
    calc _ = ξ * S.H 0 m z ω + ξ * (Real.log 2 / (200 * ξ) * m) - ξ * β * m * Real.log 2 + ξ * β * L m := by rw [hb₀]; ring
      _ ≤ _ := by rw [h5]; linarith
  · have h1 := mul_le_mul_of_nonneg_right h.m1 (m.cast_nonneg (α := ℝ))
    have h3 := m.cast_nonneg (α := ℝ)
    unfold chi
    nlinarith

/-- The sum of the three contributions. -/
theorem total {x : Space d} (hx : x ∈ cbox z (R * (2 : ℝ) ^ (-(m : ℝ)))) {u σ : ℝ} (hu0 : 0 ≤ u) (hσ0 : 0 < σ) {N : ℕ} (hN : 0 < N) (hRN : R ≤ N)
    (hσ : ∀ n, ∑ j ∈ Finset.Icc m n, (2 : ℝ) ^ (-((m : ℝ) / 4) - ((j : ℝ) - m) / 5) ≤ σ * (2 : ℝ) ^ (-((m : ℝ) / 4)))
    (hu : ∀ i : ℕ, m + i ≤ ⌊t⌋₊ → S.H 0 ((m + i : ℕ) : ℝ) x ω - S.H 0 m z ω ≤ alphaPar K ξ * i * Real.log 2 + u)
    (hm : K₀ * (2 * σ + 2 * D.C₀ * N) ≤ (2 : ℝ) ^ (1 / 20 * (m : ℝ))) :
    weightedDistanceIn ξ (fun y => S.insertedOne ξ t z y ω) (cbox 0 8) x z ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-((m : ℝ) / 5)) * Real.exp (ξ * u) * D.B t) := by
  have hf := (continuous_f (S := S) (ξ := ξ) (t := t) (ω := ω) (z := z))
  have hB := h.Bt_pos
  have hK := h.K₀_nonneg
  have hC := h.good.C₀_pos
  have hE : 1 ≤ Real.exp (ξ * u) := Real.one_le_exp (mul_nonneg h.good.hξ.le hu0)
  have h1 := h.step_x hx hσ hu
  rw [weightedDistanceIn_comm ξ hf] at h1
  refine (weightedDistanceIn_triangle ξ hf _ _ (X.pt t m (v m x) ω) _).trans ((add_le_add h1
    ((weightedDistanceIn_triangle ξ hf _ _ (X.pt t m (v m z) ω) _).trans (add_le_add (h.step_join hx hN hRN) (h.step_z hσ)))).trans ?_)
  rw [Real.exp_zero, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set T := (2 : ℝ) ^ (-((m : ℝ) / 4)) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos two_pos _
  have e : (2 : ℝ) ^ (-((m : ℝ) / 5)) = (2 : ℝ) ^ (1 / 20 * (m : ℝ)) * T := by rw [hT, ← Real.rpow_add two_pos]; congr 1; ring
  have h2 : 0 ≤ K₀ * D.B t * T * (2 * D.C₀ * N + σ) := by positivity
  calc _ = K₀ * D.B t * T * σ * Real.exp (ξ * u) + K₀ * D.B t * T * (2 * D.C₀ * N + σ) * 1 := by ring
    _ ≤ K₀ * D.B t * T * σ * Real.exp (ξ * u) + K₀ * D.B t * T * (2 * D.C₀ * N + σ) * Real.exp (ξ * u) := by gcongr
    _ = K₀ * (2 * σ + 2 * D.C₀ * N) * (T * Real.exp (ξ * u) * D.B t) := by ring
    _ ≤ (2 : ℝ) ^ (1 / 20 * (m : ℝ)) * (T * Real.exp (ξ * u) * D.B t) := by gcongr
    _ = _ := by rw [e]; ring

end Tame

end NonposCharge.Proofs.S06Tam
