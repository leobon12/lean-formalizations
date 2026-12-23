import NonposCharge.Proofs.S05CorB
import NonposCharge.Proofs.S06TamNum
import NonposCharge.Proofs.S04AcoStep

/-!
# Proposition 6.2 (`prop:moment`): the estimate for one outcome with `M_t ≤ t`

`end_le`: from the mesh point `X^m_{v_m(w)}` to the inserted point `w`. `core_le`: between two mesh points of level `m`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S06Mom

open Sha

variable {d : ℕ}

/-- The geometry `𝖪 = C_a`, `Ω = C_{a+1}°`, `ϱ = 1/2`. -/
def geo (d : ℕ) (a : ℝ) (ha : 0 < a) : Geometry d where
  core := cbox 0 a
  dom := obox 0 (a + 1)
  rad := 1 / 2
  isOpen_dom := HigherDimLFPP.DGZ.isOpen_obox _ _
  isBounded_dom := HigherDimLQGMetric.DGZ.isBounded_obox _ _
  isConnected_dom := (HigherDimLFPP.DGZ.convex_obox _ _).isConnected ⟨0, HigherDimLFPP.DGZ.mem_obox_self _ (by linarith)⟩
  core_eq := ⟨{(0, a)}, by simpa using ha, by simp⟩
  isConnected_core := (PositiveQMetric.convex_cbox' _ _).isConnected ⟨0, fun i => by simpa using ha.le⟩
  core_subset := fun x hx i => (hx i).trans_lt (by linarith)
  rad_pos := by norm_num
  rad_lt_one := by norm_num
  dist_core := fun x hx y hy => by
    simp only [obox, mem_ofPred_eq, not_forall, not_lt] at hy
    obtain ⟨i, hi⟩ := hy
    refine ⟨i, ?_⟩
    have h1 := hx i
    simp only [PiLp.zero_apply, sub_zero] at h1 hi
    have h2 := abs_sub_abs_le_abs_sub (y i) (x i)
    rw [abs_sub_comm] at h2
    linarith

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {X : MeshPoints S ξ}
  {D : DepthParam d} {t : ℝ≥0} {ω : Ω} {m : ℕ} {v : ℕ → Space d → Zd d}

/-- The exponential rate `ξ(q+β) - 1/20` of the chains at an inserted point. -/
def rate (K : NoiseKernel d) (ξ : ℝ) : ℝ := ξ * (charge K ξ + betaPar d ξ) - 1 / 20

/-- The chain at an inserted point `w`: `L j` is the error in Lemma 6.1. -/
theorem end_le (h : Con.Good X D t ω m v) (hmT : m ≤ ⌊t⌋₊) {w : Space d} (hw : w ∈ D.geo.core) {K₁ : ℝ} (hK : 0 ≤ K₁) (hBt : 0 < D.B t)
    (hsub : ∀ j ≤ ⌊t⌋₊, D.B (t - j) ≤ K₁ * (2 : ℝ) ^ ((chi K ξ + 1 / 100) * (j : ℝ)) * D.B t)
    (chain : ∃ (Q : ℕ → ℝ → Space d) (p : ℕ → Space d), p m = X.pt t m (v m w) ω ∧ p (⌊t⌋₊ + 1) = w ∧
      ∀ j : ℕ, m ≤ j → j ≤ ⌊t⌋₊ → IsPolygonal (Q j) (p j) (p (j + 1)) ∧ MapsTo (Q j) (Icc 0 1) (cbox w (Con.rad D j)) ∧
        weightedLength ξ (fun y => S.H j t y ω) (Q j) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(1 - 1 / 50) * (j : ℝ)) * D.B (t - j)))
    {f : Space d → ℝ} (hf : Continuous f) (hfw : ∀ z, f z ≤ S.H 0 t z ω - betaPar d ξ * S.bandCov 0 t z w) (hβ : 0 < betaPar d ξ)
    {L : ℕ → ℝ} (ins : ∀ j, m ≤ j → j ≤ ⌊t⌋₊ → ∀ z ∈ cbox w (Con.rad D j), j * Real.log 2 - L j ≤ S.bandCov 0 t z w)
    (hL : ∀ j, m ≤ j → ξ * betaPar d ξ * L j ≤ Real.log 2 * (j / 100)) :
    weightedDistanceIn ξ f D.geo.dom (X.pt t m (v m w) ω) w ≤
      ENNReal.ofReal (K₁ * D.B t * ∑ j ∈ Finset.Icc m ⌊t⌋₊, (2 : ℝ) ^ (-rate K ξ * (j : ℝ)) * Real.exp (ξ * S.H 0 j w ω)) := by
  obtain ⟨Q, p, hp, hpw, hQ⟩ := chain
  have hKB : 0 ≤ K₁ * D.B t := mul_nonneg hK hBt.le
  set β := betaPar d ξ with hβd
  have hpc : ∀ j, m ≤ j → j ≤ ⌊t⌋₊ → weightedDistanceIn ξ f D.geo.dom (p j) (p (j + 1)) ≤
      ENNReal.ofReal (K₁ * D.B t * Real.exp (ξ * S.H 0 j w ω) * (2 : ℝ) ^ (-rate K ξ * (j : ℝ))) := fun j hj hjt => by
    obtain ⟨h1, h2, h3⟩ := hQ j hj hjt
    have h4 := S06Tam.joined_change h.hξ (f := f) (b := S.H 0 j w ω + Real.log 2 / (200 * ξ) * j - β * (j * Real.log 2 - L j))
      ⟨Q j, h1, h2, h3⟩ fun z hz => by
        have h5 := h.osc hj hjt hw (h.sub_dom hw hj hz) (by linarith [h.rad_pos j]) hz
        have h6 := mul_le_mul_of_nonneg_left (ins j hj hjt z hz) hβ.le
        have h7 := hfw z
        rw [h.split j hjt z] at h7
        linarith
    refine (Con.Joined.dist_le (h4.mono (h.sub_dom hw hj) le_rfl)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine S06Tam.term_le (e₁ := (j : ℝ) / 200 - ξ * β * j + j / 100) (hsub j hjt) hKB ?_ ?_
    · have h3 := hL j hj
      have hξ := h.hξ
      have h5 : ξ * (Real.log 2 / (200 * ξ) * j) = Real.log 2 * ((j : ℝ) / 200) := by field_simp
      calc _ = ξ * S.H 0 j w ω + ξ * (Real.log 2 / (200 * ξ) * j) - ξ * β * j * Real.log 2 + ξ * β * L j := by ring
        _ ≤ _ := by rw [h5]; linarith
    · have h3 := j.cast_nonneg (α := ℝ)
      unfold chi rate
      nlinarith
  rw [← hp]
  conv_lhs => rw [← hpw]
  refine (Sha.dist_chain_le hf hmT hpc).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal (le_of_eq (Finset.sum_congr rfl fun j _ => by ring))

/-- Two mesh points of level `m`, in the field `H_t`. -/
theorem core_le (h : Con.Good X D t ω m v) (hmT : m ≤ ⌊t⌋₊) (hdep : X.depth D t ω = m) {x y : Space d} (hx : x ∈ D.geo.core)
    (hy : y ∈ D.geo.core) {R : ℝ} (hR : 1 ≤ R) (hcR : D.geo.core ⊆ cbox 0 R) {K₁ : ℝ} (hBt : 0 < D.B t)
    (hsub : D.B (t - m) ≤ K₁ * (2 : ℝ) ^ ((chi K ξ + 1 / 100) * (m : ℝ)) * D.B t)
    (hm : 2 * (3 * (R + 1)) ^ d * (2 * D.C₀) * K₁ * D.P₀.eval (m : ℝ) ≤ (2 : ℝ) ^ (m : ℝ)) :
    weightedDistanceIn ξ (S.sharp t ω) D.geo.dom (X.pt t m (v m x) ω) (X.pt t m (v m y) ω) ≤
      ENNReal.ofReal (X.coreY D (S05Cor.cOne K ξ) t ω * D.B t) := by
  have hs := Sha.two_rpow_pos (m : ℝ)
  have hs1 : (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp)
  set b := supOn (fun x => |S.H 0 (m : ℝ) x ω|) D.geo.dom with hb
  have hbs : ∀ z ∈ D.geo.dom, S.H 0 m z ω ≤ b := fun z hz =>
    (le_abs_self _).trans (le_supOn (f := fun x => |S.H 0 (m : ℝ) x ω|) (S.continuous_H m.cast_nonneg ω).abs D.geo.isBounded_dom hz)
  obtain ⟨n, z, hn, hz0, hzn, hzA, hzs⟩ := S05Cor.exists_core_chain D.geo.isConnected_core.isPreconnected hR hcR hs hs1 hx hy
  have h1 := h.chain_level le_rfl hmT hzA (fun a => h.sub_dom (hzA a) le_rfl) (b := b) (fun a q hq => hbs q (h.sub_dom (hzA a) le_rfl hq)) hzs n
  rw [hz0, hzn] at h1
  refine (Con.Joined.dist_le h1).trans (ENNReal.ofReal_le_ofReal ?_)
  have hY : X.coreY D (S05Cor.cOne K ξ) t ω = (2 : ℝ) ^ (S05Cor.cOne K ξ * (m : ℝ)) * Real.exp (ξ * b) := by
    unfold MeshPoints.coreY; rw [hdep]; rfl
  have hP := h.eval_ge m
  have hC := h.C₀_pos
  have hB0 := h.B_pos m
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hR1 : 0 < R + 1 := by linarith
  set T := (2 : ℝ) ^ (m : ℝ) with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow one_le_two hm0
  have hT0 : 0 < T := by linarith
  have e2 : (2 : ℝ) ^ (-(m : ℝ)) = T⁻¹ := Real.rpow_neg two_pos.le _
  set c := (2 : ℝ) ^ ((chi K ξ + 1 / 100) * (m : ℝ)) with hc
  have hchi : c ≤ (2 : ℝ) ^ (|chi K ξ + 1 / 100| * (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right (le_abs_self _) hm0)
  set c' := (2 : ℝ) ^ (|chi K ξ + 1 / 100| * (m : ℝ)) with hc'
  have hc0 : 0 < c := Real.rpow_pos_of_pos two_pos _
  have e3 : (2 : ℝ) ^ (S05Cor.cOne K ξ * (m : ℝ)) = T ^ d * T ^ d * c' * T := by
    rw [hT, ← Real.rpow_mul_natCast two_pos.le, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; unfold S05Cor.cOne; ring
  rw [e2, div_inv_eq_mul, mul_pow] at hn
  rw [hY, e3]
  unfold Con.unit
  rw [e2]
  have hTinv : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT1
  have hTd : 1 ≤ T ^ d := one_le_pow₀ hT1
  have hKc : 0 ≤ K₁ * c * D.B t := hB0.le.trans hsub
  calc (n : ℝ) * (Real.exp (ξ * b) * (D.P₀.eval (m : ℝ) * (2 * D.C₀ * T⁻¹ * D.B (t - m))))
      ≤ 2 * ((3 * (R + 1)) ^ d * T ^ d) * (Real.exp (ξ * b) * (D.P₀.eval (m : ℝ) * (2 * D.C₀ * 1 * (K₁ * c * D.B t)))) := by gcongr
    _ = (2 * (3 * (R + 1)) ^ d * (2 * D.C₀) * K₁ * D.P₀.eval (m : ℝ)) * (T ^ d * c * Real.exp (ξ * b) * D.B t) := by ring
    _ ≤ T * (T ^ d * c * Real.exp (ξ * b) * D.B t) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ T * (T ^ d * T ^ d * c' * Real.exp (ξ * b) * D.B t) := by
        have : T ^ d ≤ T ^ d * T ^ d := le_mul_of_one_le_left (by positivity) hTd
        gcongr
    _ = _ := by ring

end NonposCharge.Proofs.S06Mom
