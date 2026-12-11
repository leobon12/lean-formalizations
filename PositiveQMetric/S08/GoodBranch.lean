import PositiveQMetric.S08.GoodCharges
import PositiveQMetric.S08.GoodCore
import PositiveQMetric.S08.RelativeAttachment
import PositiveQMetric.S08.QuantileMarkov

/-!
# SV-08.5–SV-08.7 assembled on one outcome of the success event

Proposition 8.2, proof, paper text lines 1691–1716 (PDF pp. 31–32), corrected blueprint SV-08.5,
SV-08.6, SV-08.7.

Fix the cubical annular template: test band `r₀ ≤ ‖x‖_∞ ≤ r₁`, buffered open region
`V = {r₀ - η < ‖x‖_∞ < r₁ + η}`. On an outcome of the success event at depth `m` for the cutoff `N`
(`s08Success`), and for any prelimit metric `D` whose internal distances are bounded by the LFPP
distances of `X_N` and whose distances dominate the whole-space LFPP distance:
* one finite connected polygonal core inside `V` is built from the level-`m` good lattice
  (`s08_good_core`), with mass at most `2d(2K+1)^d · 2·2^{-m} b_{N-m}(q) · e^{ξ sup H_m}`;
* **every** crossing arm (continuous, finite `D`-length, from the inner cube to the outer test
  boundary through the test band) is within internal distance
  `C_rel R_N 2^{-cm} len_D(P)` of the core in `V`.
The constants `C_rel, c` are fixed before `N, m`, the outcome and the arms. This is SV-08.5 (charged
one-sided chains and completed-shell lower charges), SV-08.6 (centre cancellation, averaging) and
SV-08.7 (the single core) on the record outcome; no measurability in the arm is asserted.
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The geometric size constant of all cubes, tubes and shells used at a level. -/
def s08Lambda (Rρ : ℝ) (Rin : ℕ) : ℝ := chainTubeConstant Rρ + 2 * Rin + Rρ + 6

/-- The oscillation-neighbourhood constant of the records. -/
def s08OscConst (d : ℕ) (Rρ : ℝ) (Rin : ℕ) : ℝ :=
  Real.sqrt d * (chainTubeConstant Rρ + 1 + 2 * Rin + Rρ)

theorem obox_subset_s08Band {α β r : ℝ} {w : Space d} (hw : w ∈ s08Band α β) :
    obox w r ⊆ s08Band (α - r) (β + r) := by
  obtain ⟨hw1, i, hi⟩ := hw
  intro y hy
  refine ⟨fun l => ?_, i, ?_⟩
  · have h1 := hy l
    have := abs_sub_abs_le_abs_sub (y l) (w l)
    linarith [hw1 l]
  · have h1 := hy i
    have := abs_sub_abs_le_abs_sub (w i) (y i)
    rw [abs_sub_comm] at h1
    linarith

theorem s08Band_mono {α β α' β' : ℝ} (h1 : α' ≤ α) (h2 : β ≤ β') :
    s08Band (d := d) α β ⊆ s08Band α' β' := by
  rintro x ⟨hx1, i, hi⟩
  exact ⟨fun l => (hx1 l).trans_le h2, i, h1.trans_lt hi⟩

theorem s08Cells_mono {R R' : ℝ} (h : R ≤ R') (ℓ : ℕ) :
    s08Cells (d := d) R ℓ ⊆ s08Cells R' ℓ := by
  intro z hz
  unfold s08Cells at *
  rw [mem_boxF] at *
  intro i
  refine (hz i).trans ?_
  have : ⌈R / rscale ℓ⌉₊ ≤ ⌈R' / rscale ℓ⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right h (rscale_pos ℓ).le)
  exact_mod_cast Nat.add_le_add_right this 1

/-- Corners of the listed cells are within `R + 2s` of the origin. -/
theorem s08Cells_corner_le {R : ℝ} (hR : 0 ≤ R) {ℓ : ℕ} {z : Zd d} (hz : z ∈ s08Cells R ℓ)
    (i : Fin d) : |latPt (rscale ℓ) z i| ≤ R + 2 * rscale ℓ := by
  have hs := rscale_pos ℓ
  unfold s08Cells at hz
  have h := (mem_boxF.mp hz) i
  simp only [Pi.zero_apply, sub_zero] at h
  rw [HigherDimLFPP.DGZ.latPt_apply, abs_mul, abs_of_pos hs]
  have hc := Nat.ceil_lt_add_one (div_nonneg hR hs.le)
  have h' : |(z i : ℝ)| ≤ (⌈R / rscale ℓ⌉₊ : ℝ) + 1 := by exact_mod_cast h
  have : rscale ℓ * |(z i : ℝ)| ≤ rscale ℓ * (R / rscale ℓ + 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hs.le
  rw [mul_add, mul_div_cancel₀ _ hs.ne'] at this
  linarith

/-- A point lies in the cube of radius `2^{-ℓ}` about the corner of its level-`ℓ` cell. -/
theorem mem_cbox_cellCorner (ℓ : ℕ) (x : Space d) :
    x ∈ cbox (latPt (rscale ℓ) (armCellIndex ℓ x)) (rscale ℓ) := by
  intro i
  have hcell := mem_armDyadicCell_index ℓ x i
  rw [HigherDimLFPP.DGZ.latPt_apply, abs_le]
  change rscale ℓ * (armCellIndex ℓ x i : ℝ) ≤ x.ofLp i ∧
    x.ofLp i < rscale ℓ * ((armCellIndex ℓ x i : ℝ) + 1) at hcell
  constructor <;> nlinarith [hcell.1, hcell.2]


/-- Oscillation on the two charge cubes of a listed cell, from the oscillation record. -/
theorem s08_osc_cube {Rρ : ℝ} (hRρ : 0 ≤ Rρ) {Rin : ℕ} {r₁ η Rw δ : ℝ} (hr₁ : 0 ≤ r₁)
    (hRw : r₁ + 2 * η ≤ Rw) {ℓ : ℕ}
    (hsmallℓ : s08Lambda Rρ Rin * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ ≤ η / 4)
    (G : C(Space d, ℝ))
    (hosc : ∀ x ∈ cbox 0 Rw, ∀ y ∈ cbox 0 Rw,
      ‖x - y‖ ≤ s08OscConst d Rρ Rin * (1 + (ℓ : ℝ)) ^ (2 : ℝ) * rscale ℓ →
      |G x - G y| ≤ δ * ℓ) :
    ∀ z ∈ s08Cells (d := d) r₁ ℓ,
      ∀ x ∈ cbox (latPt (rscale ℓ) z) (upCubeR (chainTubeConstant Rρ) ℓ),
      ∀ y ∈ cbox (latPt (rscale ℓ) z) (lowCubeR Rin Rρ ℓ), G x - G y ≤ δ * ℓ := by
  intro z hz x hx y hy
  have hs := rscale_pos ℓ
  have hp : (1 : ℝ) ≤ (1 + (ℓ : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hRin0 : (0 : ℝ) ≤ Rin := Nat.cast_nonneg _
  have hA0 : (0 : ℝ) ≤ chainTubeConstant Rρ := by unfold chainTubeConstant; linarith
  set Λ := s08Lambda Rρ Rin with hΛdef
  have hΛ : 27 ≤ Λ := by rw [hΛdef]; unfold s08Lambda chainTubeConstant; linarith
  set p := (1 + (ℓ : ℝ)) ^ 2 with hpdef
  set s := rscale ℓ with hsdef
  have hps : 0 ≤ p * s := by positivity
  have hup : upCubeR (chainTubeConstant Rρ) ℓ ≤ Λ * p * s := by
    unfold upCubeR
    rw [← hpdef, ← hsdef, mul_assoc Λ]
    have : chainTubeConstant Rρ * p + 1 ≤ Λ * p := by
      rw [hΛdef]; unfold s08Lambda; nlinarith
    calc (chainTubeConstant Rρ * p + 1) * s ≤ (Λ * p) * s := mul_le_mul_of_nonneg_right this hs.le
      _ = Λ * (p * s) := by ring
  have hlo : lowCubeR Rin Rρ ℓ ≤ Λ * p * s := by
    unfold lowCubeR
    rw [← hsdef, mul_assoc Λ]
    have : 2 * (Rin : ℝ) + Rρ ≤ Λ * p := by
      rw [hΛdef]; unfold s08Lambda chainTubeConstant; nlinarith
    calc (2 * (Rin : ℝ) + Rρ) * s ≤ (Λ * p) * s := mul_le_mul_of_nonneg_right this hs.le
      _ = Λ * (p * s) := by ring
  have h2s : 2 * s ≤ Λ * p * s := by
    have : 2 ≤ Λ * p := by nlinarith
    nlinarith
  have hcorner := s08Cells_corner_le hr₁ hz
  have hxW : x ∈ cbox 0 Rw := by
    intro i
    have a1 := hx i
    have a2 := hcorner i
    have a3 := abs_sub_abs_le_abs_sub (x i) (latPt (rscale ℓ) z i)
    simp only [PiLp.zero_apply, sub_zero]
    linarith
  have hyW : y ∈ cbox 0 Rw := by
    intro i
    have a1 := hy i
    have a2 := hcorner i
    have a3 := abs_sub_abs_le_abs_sub (y i) (latPt (rscale ℓ) z i)
    simp only [PiLp.zero_apply, sub_zero]
    linarith
  have hcoord : ∀ i, |x i - y i| ≤ (chainTubeConstant Rρ + 1 + 2 * Rin + Rρ) * p * s := by
    intro i
    have a1 := hx i
    have a2 := hy i
    have a3 := abs_sub_le (x i) (latPt (rscale ℓ) z i) (y i)
    rw [abs_sub_comm (latPt (rscale ℓ) z i) (y i)] at a3
    have hsum : upCubeR (chainTubeConstant Rρ) ℓ + lowCubeR Rin Rρ ℓ ≤
        (chainTubeConstant Rρ + 1 + 2 * Rin + Rρ) * p * s := by
      unfold upCubeR lowCubeR
      rw [← hpdef, ← hsdef]
      have e1 : (chainTubeConstant Rρ * p + 1) * s + (2 * Rin + Rρ) * s =
          chainTubeConstant Rρ * (p * s) + (1 + 2 * Rin + Rρ) * s := by ring
      have e2 : (chainTubeConstant Rρ + 1 + 2 * Rin + Rρ) * p * s =
          chainTubeConstant Rρ * (p * s) + (1 + 2 * Rin + Rρ) * (p * s) := by ring
      rw [e1, e2]
      have : (1 + 2 * (Rin : ℝ) + Rρ) * s ≤ (1 + 2 * Rin + Rρ) * (p * s) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      linarith
    linarith
  have hxy : ‖x - y‖ ≤ s08OscConst d Rρ Rin * (1 + (ℓ : ℝ)) ^ (2 : ℝ) * rscale ℓ := by
    rw [show (1 + (ℓ : ℝ)) ^ (2 : ℝ) = (1 + (ℓ : ℝ)) ^ 2 by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    have := HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le hcoord
    unfold s08OscConst
    calc ‖x - y‖ ≤ Real.sqrt d * ((chainTubeConstant Rρ + 1 + 2 * Rin + Rρ) * p * s) := this
      _ = _ := by rw [hpdef, hsdef]; ring
  exact (le_abs_self _).trans (hosc x hxW y hyW hxy)

/-- The nonterminal coefficient: `C (1+ℓ)^{2d} s b /(s C e^{-εℓ}) e^{ξδℓ} ≤ C(K_q+1) R_N (1+ℓ)^{2d} e^{θℓ}`. -/
theorem s08_coef_nonterminal {Cch Kq RN Rℓ Cℓ b ε ξ δ s : ℝ} (ℓ : ℕ) (hCch : 0 ≤ Cch)
    (hKq : 0 ≤ Kq) (hs : 0 < s) (hCℓ : 0 < Cℓ) (hb : b ≤ Kq * (Rℓ * Cℓ)) (hRℓ : Rℓ ≤ RN)
    (hRℓ0 : 0 ≤ Rℓ) :
    Cch * (1 + (ℓ : ℝ)) ^ (2 * d) * s * b / (s * (Cℓ * Real.exp (-(ε * ℓ)))) *
        Real.exp (ξ * (δ * ℓ)) ≤
      Cch * (Kq + 1) * RN * (1 + (ℓ : ℝ)) ^ (2 * d) * Real.exp ((ε + ξ * δ) * ℓ) := by
  have he : 0 < Real.exp (-(ε * ℓ)) := Real.exp_pos _
  have hp : 0 ≤ (1 + (ℓ : ℝ)) ^ (2 * d) := by positivity
  have hrewrite : Cch * (1 + (ℓ : ℝ)) ^ (2 * d) * s * b / (s * (Cℓ * Real.exp (-(ε * ℓ)))) *
      Real.exp (ξ * (δ * ℓ)) = Cch * (1 + (ℓ : ℝ)) ^ (2 * d) * (b / Cℓ) *
        Real.exp ((ε + ξ * δ) * ℓ) := by
    rw [show (ε + ξ * δ) * ℓ = -(-(ε * ℓ)) + ξ * (δ * ℓ) by ring, Real.exp_add, Real.exp_neg]
    field_simp
  rw [hrewrite]
  have hbC : b / Cℓ ≤ Kq * RN := by
    rw [div_le_iff₀ hCℓ]
    calc b ≤ Kq * (Rℓ * Cℓ) := hb
      _ ≤ Kq * (RN * Cℓ) := by gcongr
      _ = Kq * RN * Cℓ := by ring
  have hRN0 : 0 ≤ RN := hRℓ0.trans hRℓ
  calc Cch * (1 + (ℓ : ℝ)) ^ (2 * d) * (b / Cℓ) * Real.exp ((ε + ξ * δ) * ℓ)
      ≤ Cch * (1 + (ℓ : ℝ)) ^ (2 * d) * (Kq * RN) * Real.exp ((ε + ξ * δ) * ℓ) := by
        gcongr
    _ ≤ Cch * (1 + (ℓ : ℝ)) ^ (2 * d) * ((Kq + 1) * RN) * Real.exp ((ε + ξ * δ) * ℓ) := by
        gcongr; linarith
    _ = _ := by ring

/-- The terminal coefficient. -/
theorem s08_coef_terminal {Cch Kq RN ε ξ δ s : ℝ} (N : ℕ) {Rin : ℝ} (hCch : 0 ≤ Cch)
    (hKq : 0 ≤ Kq) (hs : 0 < s) (hRin : 1 ≤ Rin) (hRN : 1 ≤ RN) (hε : 0 ≤ ε) :
    Cch * (1 + (N : ℝ)) ^ (2 * d) * s * 1 / (Rin * s) * Real.exp (ξ * (δ * N)) ≤
      Cch * (Kq + 1) * RN * (1 + (N : ℝ)) ^ (2 * d) * Real.exp ((ε + ξ * δ) * N) := by
  have hp : 0 ≤ (1 + (N : ℝ)) ^ (2 * d) := by positivity
  have hRin0 : 0 < Rin := by linarith
  have hrewrite : Cch * (1 + (N : ℝ)) ^ (2 * d) * s * 1 / (Rin * s) * Real.exp (ξ * (δ * N)) =
      Cch * (1 + (N : ℝ)) ^ (2 * d) * (1 / Rin) * Real.exp (ξ * (δ * N)) := by
    field_simp
  rw [hrewrite]
  have h1 : 1 / Rin ≤ (Kq + 1) * RN := by
    rw [div_le_iff₀ hRin0]
    have h' : 1 ≤ RN * Rin := one_le_mul_of_one_le_of_one_le hRN hRin
    have h'' : 0 ≤ Kq * (RN * Rin) := mul_nonneg hKq (by positivity)
    nlinarith
  have h2 : Real.exp (ξ * (δ * N)) ≤ Real.exp ((ε + ξ * δ) * N) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ ε * (N : ℝ) := mul_nonneg hε (Nat.cast_nonneg N)
    nlinarith
  calc Cch * (1 + (N : ℝ)) ^ (2 * d) * (1 / Rin) * Real.exp (ξ * (δ * N))
      ≤ Cch * (1 + (N : ℝ)) ^ (2 * d) * ((Kq + 1) * RN) * Real.exp ((ε + ξ * δ) * N) := by
        gcongr
    _ = _ := by ring

/-- The ENNReal comparison `U ≤ A l` from a real coefficient bound and the centre cancellation. -/
theorem s08_upper_le {u l coef A : ℝ} (hA : 0 ≤ A) (hl : 0 ≤ l) (hu : u ≤ coef * l)
    (hcoef : coef ≤ A) : ENNReal.ofReal u ≤ ENNReal.ofReal A * ENNReal.ofReal l := by
  rw [← ENNReal.ofReal_mul hA]
  exact ENNReal.ofReal_le_ofReal (hu.trans (mul_le_mul_of_nonneg_right hcoef hl))

/-- Chain tubes around test-band points stay in the buffered region. -/
theorem s08_tube_fit {Rρ : ℝ} (hRρ : 0 ≤ Rρ) {Rin : ℕ} {r₀ r₁ η : ℝ} {ℓ : ℕ}
    (hsmallℓ : s08Lambda Rρ Rin * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ ≤ η / 4) (hη : 0 < η)
    {x : Space d} (hx : x ∈ s08TestBand r₀ r₁) :
    tube (chainTubeConstant Rρ) ℓ {x} ⊆ s08Band (r₀ - η) (r₁ + η) := by
  refine (s08_tube_singleton_subset_cbox _ ℓ x).trans (cbox_subset_s08Band ?_ hx)
  have hs := rscale_pos ℓ
  have hp : 0 ≤ (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ := by positivity
  have hRin0 : (0 : ℝ) ≤ Rin := Nat.cast_nonneg _
  have : chainTubeConstant Rρ * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ ≤
      s08Lambda Rρ Rin * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ := by
    rw [mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hp
    unfold s08Lambda; linarith
  linarith

/-- The outer shell radius is below a quarter of the coordinate buffer. -/
theorem s08_shell_small {Rρ : ℝ} (hRρ : 0 ≤ Rρ) {Rin : ℕ} {τ : ℝ} {ℓ : ℕ}
    (hsmallℓ : s08Lambda Rρ Rin * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ ≤ τ / 16) (hτ : 0 < τ) :
    2 * Rin * rscale ℓ < τ / 2 / 2 := by
  have hs := rscale_pos ℓ
  have hp : (1 : ℝ) ≤ (1 + (ℓ : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hRin0 : (0 : ℝ) ≤ Rin := Nat.cast_nonneg _
  have h1 : 2 * (Rin : ℝ) ≤ s08Lambda Rρ Rin := by unfold s08Lambda chainTubeConstant; linarith
  have h2 : s08Lambda Rρ Rin * rscale ℓ ≤ s08Lambda Rρ Rin * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith
  have h3 : 2 * (Rin : ℝ) * rscale ℓ ≤ s08Lambda Rρ Rin * rscale ℓ :=
    mul_le_mul_of_nonneg_right h1 hs.le
  linarith

/-- Splitting the top index of an `Icc` sum. -/
theorem sum_Icc_eq_Ico_add {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a N : ℕ} (h : a ≤ N) :
    ∑ ℓ ∈ Finset.Icc a N, f ℓ = (∑ ℓ ∈ Finset.Ico a N, f ℓ) + f N := by
  rw [← Finset.sum_Ico_succ_top h]
  rfl

end PositiveQMetric

#print axioms PositiveQMetric.obox_subset_s08Band
#print axioms PositiveQMetric.s08_osc_cube
