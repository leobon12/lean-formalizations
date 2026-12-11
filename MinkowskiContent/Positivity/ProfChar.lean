import MinkowskiContent.Positivity.Mark
import MinkowskiContent.Scale.FullCube

/-!
# Strict positivity (packet MA-7): (12.1)–(12.2) for `ψ₀` (blueprint A §A13.8 (h))

`ψ₀(u, g, Z) = 1_{|u| ≤ K} min(1, ψ̃_u)` satisfies MC-5's `ProfChar` under the free-core mark law, for every `r ≥ 1/2`,
with `κ = 1/2` and constants uniform in `r` (`profChar_psi0`):

* (12.1): `0 ≤ ψ₀ ≤ 1_{|u| ≤ K} ≤ e^{(γ+η)K} e^{−γu−η|u|}`;
* (12.2): with `ϑ = ‖g − g'‖`, the Weyl sandwich and the modulus in `u` give, for each cube `C_i` of the unit
  characteristic, `|F̃_u(C_i; g) − F̃_u(C_i; g')| ≤ 2ϑ F_{e^{ξ(u−ϑ)}}(C_i; g)` (`abs_flog_sub_le`), hence
  `|ψ₀(g) − ψ₀(g')| ≤ min(1, 2ϑ Σ_i F_i)` (`abs_psi0_sub_le`); `min(1, y)^r ≤ y^{1/2}`, `F_i ≤ N_{ε}(C_i; D_X^{3C_i})` at
  `ε = e^{−ξ(K + 1 + ‖g‖)}` (Weyl), and B-FRAC (MB-1's `lintegral_cubeCount_rpow_le` with `θ = 1/2`, MA-4's full-cube
  moment) bound the expectation by `C ϑ^{1/2} e^{C‖g‖}`. For `ϑ ≥ 1` the trivial bound `1 ≤ ϑ^{1/2}` is used.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Positivity

open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube openCube tripleCube internalCoverNum)
open MinkowskiContent.Boundary (descIdx descCorner)
open MinkowskiContent.Profile (PBall extendP extendP_apply ProfChar)
open MinkowskiContent.Cube (UIdx ucorner uside profR profR_pos MarkSp IsGoodField tcount)
open MinkowskiContent.Field (fieldXLaw fieldX)

variable {d : ℕ}

/-! ## Deterministic estimates -/

/-- Superadditivity of `F̃` over the children. -/
theorem sum_flog_children_le {ξ : ℝ} {D : ContMetric d} (hD : D.IsLength) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s)
    {m : ℕ} (hm : 0 < m) (u : ℝ) :
    ∑ κ ∈ descIdx d m 1, flog ξ D (descCorner a s m 1 κ) (s / m ^ 1) u ≤ flog ξ D a s u := by
  unfold flog
  have hmeas : ∀ κ ∈ descIdx d m 1, Measurable fun w : ℝ =>
      (fcount D (descCorner a s m 1 κ) (s / m ^ 1) (Real.exp (ξ * (u + w))) : ℝ≥0∞) := fun κ _ =>
    (measurable_fcount_exp ξ _ _).comp (f := fun w : ℝ => (D, u + w))
      (measurable_const.prodMk (measurable_const.add measurable_id))
  rw [← lintegral_finsetSum _ hmeas]
  refine lintegral_mono fun w => ?_
  have h := sum_fcount_children_le hD a hs hm (Real.exp (ξ * (u + w)))
  have h' : ((∑ κ ∈ descIdx d m 1, fcount D (descCorner a s m 1 κ) (s / m ^ 1) (Real.exp (ξ * (u + w))) : ℕ∞) :
      ℝ≥0∞) ≤ (fcount D a s (Real.exp (ξ * (u + w))) : ℝ≥0∞) := ENat.toENNReal_le.2 h
  rwa [toENNReal_finsetSum] at h'

/-- `ψ̃_u` as a real number: `F̃_u(C₀) − Σ F̃_u(C')` (length metrics). -/
theorem psiL_toReal {ξ : ℝ} (hξ : 0 ≤ ξ) {D : ContMetric d} (hD : D.IsLength) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    (psiL ξ m D u).toReal = (flog ξ D 0 1 u).toReal -
      ∑ κ : descIdx d m 1, (flog ξ D (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) u).toReal := by
  have hle : ∑ κ : descIdx d m 1, flog ξ D (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) u ≤ flog ξ D 0 1 u := by
    have := sum_flog_children_le (ξ := ξ) hD 0 one_pos hm u
    rwa [← Finset.sum_coe_sort (descIdx d m 1)] at this
  have hfin : ∀ κ : descIdx d m 1, flog ξ D (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) u ≠ ⊤ := fun κ =>
    (flog_lt_top hξ hD _ (by positivity) u).ne
  rw [psiL, ENNReal.toReal_sub_of_le hle (flog_lt_top hξ hD 0 one_pos u).ne,
    ENNReal.toReal_sum fun κ _ => hfin κ]

theorem abs_sub_le_of_mem_Icc {x y A B : ℝ} (hx : x ∈ Icc A (A + B)) (hy : y ∈ Icc A (A + B)) : |x - y| ≤ B := by
  rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

section Det

variable {ξ R : ℝ} (hR : 0 < R) {D₀ : ContMetric d} {Df : C(PBall d R, ℝ) → ContMetric d}

/-- **One cube**: `|F̃_u(C; D_g) − F̃_u(C; D_{g'})| ≤ 2ϑ F_{e^{ξ(u−ϑ)}}(C; D_g)`, `ϑ = ‖g' − g‖`. -/
theorem abs_flog_sub_le (hξ : 0 < ξ)
    (hW : ∀ g x y, ENNReal.ofReal ((Df g).1 (x, y)) = weylScale ξ (extendP hR g) D₀ x y)
    (hL : ∀ g, (Df g).IsLength) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (g g' : C(PBall d R, ℝ)) (u : ℝ) :
    |(flog ξ (Df g) a s u).toReal - (flog ξ (Df g') a s u).toReal| ≤
      2 * ‖g' - g‖ * (fcount (Df g) a s (Real.exp (ξ * (u - ‖g' - g‖))) : ℝ≥0∞).toReal := by
  set θ := ‖g' - g‖ with hθ
  have hθ0 : 0 ≤ θ := norm_nonneg _
  set F : ℝ≥0∞ := (fcount (Df g) a s (Real.exp (ξ * (u - θ))) : ℝ≥0∞)
  have hF : F ≠ ⊤ := ENat.toENNReal_ne_top.2 (fcount_lt_top (hL g) a hs (Real.exp_pos _)).ne
  have hfin : ∀ (h : C(PBall d R, ℝ)) (v : ℝ), flog ξ (Df h) a s v ≠ ⊤ := fun h v =>
    (flog_lt_top hξ.le (hL h) a hs v).ne
  -- the sandwich in `[0, ∞]`
  have h1 : flog ξ (Df g') a s u ≤ flog ξ (Df g) a s (u - θ) := flog_le_of_norm_le hR hξ hW a s g g' le_rfl u
  have h2 : flog ξ (Df g) a s (u + θ) ≤ flog ξ (Df g') a s u := by
    have := flog_le_of_norm_le hR hξ hW a s g' g (le_of_eq (norm_sub_rev g g')) (u + θ)
    rwa [add_sub_cancel_right] at this
  have h3 := flog_le_flog_add hξ.le (Df g) a s u hθ0
  have h4 : flog ξ (Df g) a s (u + θ) ≤ flog ξ (Df g) a s u := flog_anti hξ.le _ a s (by linarith)
  have h5 : flog ξ (Df g) a s u ≤ flog ξ (Df g) a s (u - θ) := flog_anti hξ.le _ a s (by linarith)
  -- to reals
  set A := (flog ξ (Df g) a s (u + θ)).toReal
  have hB : ENNReal.ofReal (2 * θ) * F ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF
  have hAB : (flog ξ (Df g) a s (u + θ) + ENNReal.ofReal (2 * θ) * F).toReal = A + 2 * θ * F.toReal := by
    rw [ENNReal.toReal_add (hfin g _) hB, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  refine abs_sub_le_of_mem_Icc (A := A) ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · exact ENNReal.toReal_mono (hfin g _) h4
  · rw [← hAB]; exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin g _, hB⟩) (h5.trans h3)
  · exact ENNReal.toReal_mono (hfin g' _) h2
  · rw [← hAB]; exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin g _, hB⟩) (h1.trans h3)

end Det

/-- `|min(1, a) − min(1, b)| ≤ min(1, |a − b|)` for `a, b ≥ 0`. -/
theorem abs_min_one_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |min 1 a - min 1 b| ≤ min 1 |a - b| := by
  refine le_min ?_ (abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp))
  rw [abs_le]
  constructor
  · have := min_le_left 1 a; have := le_min (zero_le_one) hb; linarith [min_le_left (1 : ℝ) b, le_min zero_le_one ha]
  · linarith [min_le_left (1 : ℝ) a, le_min zero_le_one hb]

/-- `(Σ a_i)^p ≤ Σ a_i^p` for `0 ≤ p ≤ 1` in `[0, ∞]`. -/
theorem rpow_finsetSum_le {ι : Type*} (S : Finset ι) (f : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ S, f i) ^ p ≤ ∑ i ∈ S, f i ^ p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans (add_le_add le_rfl ih)

theorem extendP_zero {R : ℝ} (hR : 0 < R) : extendP hR (0 : C(PBall d R, ℝ)) = 0 := by
  ext z; rfl

/-! ## The profile modulus on good fields -/

section Good

variable {ξ : ℝ} {D : DistRd d → ContMetric d}

/-- **Pointwise modulus**: on a good field `k`,
`|ψ₀(u,g,Z_k) − ψ₀(u,g',Z_k)| ≤ min(1, 2ϑ Σ_i F_{e^{ξ(u−ϑ)}}(C_i; D_{k+g}))`, `ϑ = ‖g' − g‖`. -/
theorem abs_psi0_sub_le (hξ : 0 < ξ) {m : ℕ} (hm : 0 < m) {k : DistRd d} (hk : IsGoodField ξ D k) (K u : ℝ)
    (g g' : C(PBall d (profR d), ℝ)) :
    |psi0 m K u g (markMapF D ξ m k) - psi0 m K u g' (markMapF D ξ m k)| ≤
      min 1 (2 * ‖g' - g‖ * ∑ i : UIdx d m, (fcount (D (addFun k (extendP profR_pos g))) (ucorner m i) (uside m i)
        (Real.exp (ξ * (u - ‖g' - g‖))) : ℝ≥0∞).toReal) := by
  set Df : C(PBall d (profR d), ℝ) → ContMetric d := fun g => D (addFun k (extendP profR_pos g))
  have hW : ∀ (g : C(PBall d (profR d), ℝ)) x y, ENNReal.ofReal ((Df g).1 (x, y)) =
      weylScale ξ (extendP profR_pos g) (D k) x y := fun g x y => (hk.weyl _ x y).symm
  have hL : ∀ g, (Df g).IsLength := fun g => hk.length _
  have hY : 0 ≤ 2 * ‖g' - g‖ * ∑ i : UIdx d m, (fcount (Df g) (ucorner m i) (uside m i)
      (Real.exp (ξ * (u - ‖g' - g‖))) : ℝ≥0∞).toReal := by positivity
  rw [psi0_markMapF hξ hm hk, psi0_markMapF hξ hm hk]
  split_ifs with hu
  · have hfin : ∀ h, psiL ξ m (Df h) u ≠ ⊤ := fun h =>
      ne_top_of_le_ne_top (flog_lt_top hξ.le (hL h) 0 one_pos u).ne tsub_le_self
    rw [ENNReal.toReal_min ENNReal.one_ne_top (hfin g), ENNReal.toReal_min ENNReal.one_ne_top (hfin g'),
      ENNReal.toReal_one]
    refine (abs_min_one_sub_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans (min_le_min_left _ ?_)
    rw [psiL_toReal hξ.le (hL g) hm, psiL_toReal hξ.le (hL g') hm]
    have hm' : 0 < 1 / (m : ℝ) ^ 1 := by positivity
    have h0 := abs_flog_sub_le profR_pos hξ hW hL 0 one_pos g g' u
    have hκ := fun κ : descIdx d m 1 => abs_flog_sub_le profR_pos hξ hW hL (descCorner 0 1 m 1 κ) hm' g g' u
    rw [Fintype.sum_option, mul_add, Finset.mul_sum]
    simp only [ucorner, uside]
    have e : (flog ξ (Df g) 0 1 u).toReal - ∑ κ : descIdx d m 1,
          (flog ξ (Df g) (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) u).toReal -
        ((flog ξ (Df g') 0 1 u).toReal - ∑ κ : descIdx d m 1,
          (flog ξ (Df g') (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) u).toReal) =
        ((flog ξ (Df g) 0 1 u).toReal - (flog ξ (Df g') 0 1 u).toReal) -
          ∑ κ : descIdx d m 1, ((flog ξ (Df g) (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) u).toReal -
            (flog ξ (Df g') (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) u).toReal) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add h0 ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun κ _ => ?_)))
    have := hκ κ
    linarith
  · simp only [sub_self, abs_zero]
    exact le_min zero_le_one hY

end Good

/-! ## (12.1)–(12.2) -/

section Main

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}

local notation "stdP" => LQGDimension.ExistAsm.stdP
local notation "stdWN" => ConformalDimension.Field.stdWN

omit [NeZero d] in
theorem uside_le_one {m : ℕ} (hm : 0 < m) (i : UIdx d m) : uside m i ≤ 1 := by
  cases i with
  | none => simp [uside]
  | some κ =>
    simp only [uside, pow_one]
    rw [div_le_one (by exact_mod_cast hm)]
    exact_mod_cast hm

/-- **B-FRAC** (MB-1's `lintegral_cubeCount_rpow_le` with `θ = 1/2`, MA-4's full-cube moment) for the cubes of the unit
characteristic, on the standard white noise. -/
theorem exists_lintegral_tcount_sqrt_le (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hQ : Real.sqrt (2 * d) < Q) {m : ℕ} (hm : 0 < m) :
    ∃ p C : ℝ, 0 < p ∧ 0 ≤ C ∧ ∀ (i : UIdx d m) (ε : ℝ), 0 < ε →
      ∫⁻ ω, (tcount (D (fieldX stdP (stdWN d) ω)) (ucorner m i) (uside m i) ε : ℝ≥0∞) ^ (1 / 2 : ℝ) ∂stdP ≤
        1 + ENNReal.ofReal ((C * ε ^ (-p)) ^ (1 / 2 : ℝ)) := by
  have hW := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  have hQ0 : 0 < Q := (Real.sqrt_nonneg _).trans_lt hQ
  have hq : 0 < Q / ξ := div_pos hQ0 hξ
  have hq' : Q / ξ < 2 * Q / ξ := by rw [mul_div_assoc]; linarith
  have hχ : (d : ℝ) < Coarse.chi ξ Q (Q / ξ) := by
    have h2 : 2 * (d : ℝ) < Q ^ 2 := by
      have hs : 0 ≤ Real.sqrt (2 * d) := Real.sqrt_nonneg _
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 * d by positivity)]
    unfold Coarse.chi
    field_simp
    nlinarith
  have hfull := Scale.fullCubeMoment_fieldX hd hξ hD hW hq hq' hχ
  obtain ⟨C, hC, h⟩ := Scale.lintegral_cubeCount_rpow_le
    (hD.measurable.comp (Field.measurable_fieldX hW)).aemeasurable
    (Field.ae_isLength_fieldX hD hW) hq (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)] : (d : ℝ) < _) hfull
  refine ⟨Q / ξ, C, hq, hC, fun i ε hε => ?_⟩
  have hs := Cube.uside_pos hm i
  have h1 := h (ucorner m i) (uside m i) hs (uside_le_one hm i) ε hε (1 / 2) (by norm_num) (by norm_num)
  refine h1.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  have hκ : 0 ≤ Coarse.chi ξ Q (Q / ξ) := le_trans (Nat.cast_nonneg d) hχ.le
  have hr : uside m i ^ Coarse.chi ξ Q (Q / ξ) ≤ 1 := Real.rpow_le_one hs.le (uside_le_one hm i) hκ
  have hpos : 0 ≤ C * ε ^ (-(Q / ξ)) := by positivity
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  calc C * ε ^ (-(Q / ξ)) * uside m i ^ Coarse.chi ξ Q (Q / ξ) ≤ C * ε ^ (-(Q / ξ)) * 1 :=
        mul_le_mul_of_nonneg_left hr hpos
    _ = C * ε ^ (-(Q / ξ)) := mul_one _

theorem one_le_exp_mul_of_mem {γ η K u : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η) (hu : u ∈ Icc (-K) K) :
    1 ≤ Real.exp ((γ + η) * K) * Real.exp (-(γ * u) - η * |u|) := by
  rw [← Real.exp_add, Real.one_le_exp_iff]
  have h1 : γ * u ≤ γ * K := mul_le_mul_of_nonneg_left hu.2 hγ
  have h2 : η * |u| ≤ η * K := mul_le_mul_of_nonneg_left (abs_le.2 hu) hη
  nlinarith

theorem lintegral_markLawF {D : DistRd d → ContMetric d} (hDm : Measurable D) (ξ : ℝ) (m : ℕ)
    {F : MarkSp d m → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ Z, F Z ∂(markLawF D ξ m) = ∫⁻ ω, F (markMapF D ξ m (fieldX stdP (stdWN d) ω)) ∂stdP := by
  rw [markLawF, lintegral_map hF (measurable_markMapF hDm ξ m), Field.fieldXLaw,
    lintegral_map (f := fun a => F (markMapF D ξ m a)) (hF.comp (measurable_markMapF hDm ξ m))
      (Field.measurable_fieldX ConformalDimension.Field.isWhiteNoise_stdWN)]

/-- **(12.1)–(12.2) for `ψ₀`** (blueprint A §A13.8 (h)): for every `r ≥ 1/2`, with `κ = 1/2` and a constant
independent of `r`. -/
theorem profChar_psi0 (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D) (hQ : Real.sqrt (2 * d) < Q)
    {m : ℕ} (hm : 0 < m) {γ η K : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 / 2 ≤ r → ProfChar (markLawF D ξ m) (psi0 m K) γ η (1 / 2) C r := by
  have hW := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  obtain ⟨p, CB, hp, hCB, hB⟩ := exists_lintegral_tcount_sqrt_le hd hξ hD hQ hm
  set N : ℝ := (Fintype.card (UIdx d m) : ℝ)
  set E : ℝ := Real.exp ((γ + η) * K)
  set A : ℝ := CB ^ (1 / 2 : ℝ) * Real.exp (p * ξ * (K + 1) / 2)
  have hE : 0 < E := Real.exp_pos _
  have hA : 0 ≤ A := by positivity
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set C : ℝ := max (E * (Real.sqrt 2 * N * (1 + A))) (max E (p * ξ / 2))
  have hCE : E ≤ C := le_trans (le_max_left E (p * ξ / 2)) (le_max_right _ _)
  have hC0 : 0 ≤ C := hE.le.trans hCE
  have hCb : p * ξ / 2 ≤ C := le_trans (le_max_right E (p * ξ / 2)) (le_max_right _ _)
  have hCA : E * (Real.sqrt 2 * N * (1 + A)) ≤ C := le_max_left _ _
  refine ⟨C, hC0, fun r hr => ⟨measurable_psi0 m K, fun u g => ?_, fun u g g' => ?_⟩⟩
  · -- (12.1)
    have hr0 : 0 < r := by linarith
    by_cases hu : u ∈ Icc (-K) K
    · calc ∫⁻ z, ENNReal.ofReal (|psi0 m K u g z| ^ r) ∂(markLawF D ξ m) ≤ ∫⁻ _z, 1 ∂(markLawF D ξ m) := by
            refine lintegral_mono fun z => ?_
            rw [← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal (Real.rpow_le_one (abs_nonneg _) ?_ hr0.le)
            rw [abs_of_nonneg (psi0_nonneg m K u g z)]
            exact psi0_le_one m K u g z
        _ = 1 := by simp
        _ ≤ ENNReal.ofReal (C * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|)) := by
            rw [← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := one_le_exp_mul_of_mem hγ hη hu
            have h2 : 1 ≤ Real.exp (C * ‖g‖) := Real.one_le_exp_iff.2 (by positivity)
            calc (1 : ℝ) ≤ E * Real.exp (-(γ * u) - η * |u|) := h1
              _ ≤ C * Real.exp (-(γ * u) - η * |u|) := mul_le_mul_of_nonneg_right hCE (Real.exp_pos _).le
              _ ≤ C * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|) := by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le h2) hC0
    · calc ∫⁻ z, ENNReal.ofReal (|psi0 m K u g z| ^ r) ∂(markLawF D ξ m) = ∫⁻ _z, 0 ∂(markLawF D ξ m) := by
            refine lintegral_congr fun z => ?_
            rw [psi0_eq_zero_of_notMem m hu, abs_zero, Real.zero_rpow hr0.ne', ENNReal.ofReal_zero]
        _ = 0 := lintegral_zero
        _ ≤ _ := zero_le
  · -- (12.2)
    have hr0 : 0 < r := by linarith
    set θ := ‖g - g'‖ with hθdef
    have hθ0 : 0 ≤ θ := norm_nonneg _
    have hθ' : ‖g' - g‖ = θ := norm_sub_rev g' g
    by_cases hu : u ∈ Icc (-K) K
    swap
    · calc ∫⁻ z, ENNReal.ofReal (|psi0 m K u g z - psi0 m K u g' z| ^ r) ∂(markLawF D ξ m) =
            ∫⁻ _z, 0 ∂(markLawF D ξ m) := by
            refine lintegral_congr fun z => ?_
            rw [psi0_eq_zero_of_notMem m hu, psi0_eq_zero_of_notMem m hu, sub_self, abs_zero,
              Real.zero_rpow hr0.ne', ENNReal.ofReal_zero]
        _ = 0 := lintegral_zero
        _ ≤ _ := zero_le
    have h1 := one_le_exp_mul_of_mem hγ hη hu
    have hG : 1 ≤ Real.exp (C * (‖g‖ + ‖g'‖)) := Real.one_le_exp_iff.2 (by positivity)
    have hexp : 0 < Real.exp (-(γ * u) - η * |u|) := Real.exp_pos _
    by_cases hθ1 : 1 ≤ θ
    · calc ∫⁻ z, ENNReal.ofReal (|psi0 m K u g z - psi0 m K u g' z| ^ r) ∂(markLawF D ξ m) ≤
            ∫⁻ _z, 1 ∂(markLawF D ξ m) := by
            refine lintegral_mono fun z => ?_
            rw [← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal (Real.rpow_le_one (abs_nonneg _) ?_ hr0.le)
            rw [abs_le]
            constructor <;> linarith [psi0_nonneg m K u g z, psi0_le_one m K u g z, psi0_nonneg m K u g' z,
              psi0_le_one m K u g' z]
        _ = 1 := by simp
        _ ≤ _ := by
            rw [← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            have hθr : 1 ≤ θ ^ (1 / 2 : ℝ) := Real.one_le_rpow hθ1 (by norm_num)
            calc (1 : ℝ) ≤ E * Real.exp (-(γ * u) - η * |u|) := h1
              _ ≤ C * Real.exp (-(γ * u) - η * |u|) := mul_le_mul_of_nonneg_right hCE hexp.le
              _ ≤ C * θ ^ (1 / 2 : ℝ) * Real.exp (C * (‖g‖ + ‖g'‖)) * Real.exp (-(γ * u) - η * |u|) := by
                  refine mul_le_mul_of_nonneg_right ?_ hexp.le
                  calc C = C * 1 * 1 := by ring
                    _ ≤ C * θ ^ (1 / 2 : ℝ) * Real.exp (C * (‖g‖ + ‖g'‖)) := by gcongr
    push Not at hθ1
    set ε₁ : ℝ := Real.exp (-(ξ * (K + 1 + ‖g‖)))
    have hε₁ : 0 < ε₁ := Real.exp_pos _
    set T : UIdx d m → DistRd d → ℝ≥0∞ := fun i k => (tcount (D k) (ucorner m i) (uside m i) ε₁ : ℝ≥0∞)
    have hmeasF : Measurable fun z : MarkSp d m => ENNReal.ofReal (|psi0 m K u g z - psi0 m K u g' z| ^ r) := by
      have h1 := (measurable_psi0 (d := d) m K).comp (f := fun z : MarkSp d m => (u, g, z))
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have h2 := (measurable_psi0 (d := d) m K).comp (f := fun z : MarkSp d m => (u, g', z))
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      exact ENNReal.measurable_ofReal.comp (((h1.sub h2).abs).pow_const r)
    rw [lintegral_markLawF hD.measurable ξ m hmeasF]
    -- the pointwise bound on good fields
    have hpt : ∀ k : DistRd d, IsGoodField ξ D k →
        ENNReal.ofReal (|psi0 m K u g (markMapF D ξ m k) - psi0 m K u g' (markMapF D ξ m k)| ^ r) ≤
          ENNReal.ofReal ((2 * θ) ^ (1 / 2 : ℝ)) * ∑ i : UIdx d m, T i k ^ (1 / 2 : ℝ) := by
      intro k hk
      set Df : C(PBall d (profR d), ℝ) → ContMetric d := fun g => D (addFun k (extendP profR_pos g))
      have hW' : ∀ (g : C(PBall d (profR d), ℝ)) x y, ENNReal.ofReal ((Df g).1 (x, y)) =
          weylScale ξ (extendP profR_pos g) (D k) x y := fun g x y => (hk.weyl _ x y).symm
      set Fi : UIdx d m → ℝ≥0∞ := fun i => (fcount (Df g) (ucorner m i) (uside m i)
        (Real.exp (ξ * (u - θ))) : ℝ≥0∞)
      have hFT : ∀ i, Fi i ≤ T i k := by
        intro i
        have hs := Cube.uside_pos hm i
        have hUR := (Cube.tripleCube_ucorner_subset (d := d) hm i).trans ball_subset_closedBall
        have h1 : fcount (Df g) (ucorner m i) (uside m i) (Real.exp (ξ * (u - θ))) ≤
            tcount (Df g) (ucorner m i) (uside m i) (Real.exp (ξ * (u - θ))) := fcount_le_tcount _ _ _ _
        have h2 := Cube.tcount_le_of_norm_le profR_pos hW' hs hUR 0 g (le_of_eq (by rw [sub_zero]))
          (Real.exp (ξ * (u - θ)))
        have e0 : Df 0 = D k := by simp only [Df, extendP_zero, addFun_zero]
        rw [e0] at h2
        have h3 : tcount (D k) (ucorner m i) (uside m i) (Real.exp (ξ * (u - θ)) / Real.exp (|ξ| * ‖g‖)) ≤
            tcount (D k) (ucorner m i) (uside m i) ε₁ := by
          refine Cube.tcount_anti _ _ _ ?_
          rw [abs_of_pos hξ, ← Real.exp_sub, Real.exp_le_exp]
          have : -(K + 1 + ‖g‖) ≤ u - θ - ‖g‖ := by linarith [hu.1]
          nlinarith
        exact ENat.toENNReal_le.2 (h1.trans (h2.trans h3))
      have hFfin : ∀ i, Fi i ≠ ⊤ := fun i => ENat.toENNReal_ne_top.2
        (fcount_lt_top (hk.length _) _ (Cube.uside_pos hm i) (Real.exp_pos _)).ne
      have hY0 : 0 ≤ 2 * θ * ∑ i : UIdx d m, (Fi i).toReal := by positivity
      have habs := abs_psi0_sub_le hξ hm hk K u g g'
      rw [hθ'] at habs
      -- `|·|^r ≤ Y^{1/2}`
      have hmin0 : 0 ≤ min 1 (2 * θ * ∑ i : UIdx d m, (Fi i).toReal) := le_min zero_le_one hY0
      have hstep : |psi0 m K u g (markMapF D ξ m k) - psi0 m K u g' (markMapF D ξ m k)| ^ r ≤
          (2 * θ * ∑ i : UIdx d m, (Fi i).toReal) ^ (1 / 2 : ℝ) := by
        calc |psi0 m K u g (markMapF D ξ m k) - psi0 m K u g' (markMapF D ξ m k)| ^ r
            ≤ (min 1 (2 * θ * ∑ i : UIdx d m, (Fi i).toReal)) ^ r :=
              Real.rpow_le_rpow (abs_nonneg _) habs hr0.le
          _ ≤ (min 1 (2 * θ * ∑ i : UIdx d m, (Fi i).toReal)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge' hmin0 (min_le_left _ _) (by norm_num) hr
          _ ≤ (2 * θ * ∑ i : UIdx d m, (Fi i).toReal) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow hmin0 (min_le_right _ _) (by norm_num)
      calc ENNReal.ofReal (|psi0 m K u g (markMapF D ξ m k) - psi0 m K u g' (markMapF D ξ m k)| ^ r)
          ≤ ENNReal.ofReal ((2 * θ * ∑ i : UIdx d m, (Fi i).toReal) ^ (1 / 2 : ℝ)) := ENNReal.ofReal_le_ofReal hstep
        _ = (ENNReal.ofReal (2 * θ) * ∑ i : UIdx d m, Fi i) ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg hY0 (by norm_num), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_sum_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
            simp only [ENNReal.ofReal_toReal (hFfin _)]
        _ ≤ (ENNReal.ofReal (2 * θ) * ∑ i : UIdx d m, T i k) ^ (1 / 2 : ℝ) := by
            gcongr with i
            exact hFT i
        _ = ENNReal.ofReal (2 * θ) ^ (1 / 2 : ℝ) * (∑ i : UIdx d m, T i k) ^ (1 / 2 : ℝ) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ ≤ ENNReal.ofReal (2 * θ) ^ (1 / 2 : ℝ) * ∑ i : UIdx d m, T i k ^ (1 / 2 : ℝ) := by
            gcongr
            exact rpow_finsetSum_le _ _ (by norm_num) (by norm_num)
        _ = ENNReal.ofReal ((2 * θ) ^ (1 / 2 : ℝ)) * ∑ i : UIdx d m, T i k ^ (1 / 2 : ℝ) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    have hgood := Cube.ae_isGoodField hD stdP (Field.isLGFPlusCont_fieldX hW)
    have hTm : ∀ i, AEMeasurable (fun ω => T i (fieldX stdP (stdWN d) ω) ^ (1 / 2 : ℝ)) stdP := fun i =>
      (Scale.aemeasurable_cubeCount (hD.measurable.comp (Field.measurable_fieldX hW)).aemeasurable
        (Field.ae_isLength_fieldX hD hW) ε₁ (ucorner m i) (Cube.uside_pos hm i)).pow_const _
    calc ∫⁻ ω, ENNReal.ofReal (|psi0 m K u g (markMapF D ξ m (fieldX stdP (stdWN d) ω)) -
            psi0 m K u g' (markMapF D ξ m (fieldX stdP (stdWN d) ω))| ^ r) ∂stdP
        ≤ ∫⁻ ω, ENNReal.ofReal ((2 * θ) ^ (1 / 2 : ℝ)) *
            ∑ i : UIdx d m, T i (fieldX stdP (stdWN d) ω) ^ (1 / 2 : ℝ) ∂stdP :=
          lintegral_mono_ae (hgood.mono fun ω hω => hpt _ hω)
      _ = ENNReal.ofReal ((2 * θ) ^ (1 / 2 : ℝ)) *
            ∑ i : UIdx d m, ∫⁻ ω, T i (fieldX stdP (stdWN d) ω) ^ (1 / 2 : ℝ) ∂stdP := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun i _ => hTm i]
      _ ≤ ENNReal.ofReal ((2 * θ) ^ (1 / 2 : ℝ)) *
            ∑ _i : UIdx d m, (1 + ENNReal.ofReal ((CB * ε₁ ^ (-p)) ^ (1 / 2 : ℝ))) := by
          gcongr with i
          exact hB i ε₁ hε₁
      _ = ENNReal.ofReal ((2 * θ) ^ (1 / 2 : ℝ) * (N * (1 + A * Real.exp (p * ξ / 2 * ‖g‖)))) := by
          have e1 : (CB * ε₁ ^ (-p)) ^ (1 / 2 : ℝ) = A * Real.exp (p * ξ / 2 * ‖g‖) := by
            have hε1p : ε₁ ^ (-p) = Real.exp (p * ξ * (K + 1 + ‖g‖)) := by
              rw [← Real.exp_mul]; congr 1; ring
            rw [hε1p, Real.mul_rpow hCB (Real.exp_pos _).le, ← Real.exp_mul]
            simp only [A]
            rw [mul_assoc (CB ^ (1 / 2 : ℝ)), ← Real.exp_add]
            congr 2
            ring
          rw [e1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hx0 : 0 ≤ (2 * θ) ^ (1 / 2 : ℝ) := by positivity
          have hAe : 0 ≤ A * Real.exp (p * ξ / 2 * ‖g‖) := by positivity
          rw [ENNReal.ofReal_mul (p := (2 * θ) ^ (1 / 2 : ℝ)) (q := N * (1 + A * Real.exp (p * ξ / 2 * ‖g‖))) hx0,
            ENNReal.ofReal_mul (p := N) (q := 1 + A * Real.exp (p * ξ / 2 * ‖g‖)) hN,
            ENNReal.ofReal_add (p := 1) (q := A * Real.exp (p * ξ / 2 * ‖g‖)) zero_le_one hAe, ENNReal.ofReal_one]
          simp only [N, ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          set b : ℝ := p * ξ / 2
          have hb : 0 ≤ b := by positivity
          have heb : 1 ≤ Real.exp (b * ‖g‖) := Real.one_le_exp_iff.2 (by positivity)
          have hebC : Real.exp (b * ‖g‖) ≤ Real.exp (C * (‖g‖ + ‖g'‖)) := by
            rw [Real.exp_le_exp]
            have : b * ‖g‖ ≤ C * ‖g‖ := mul_le_mul_of_nonneg_right hCb (norm_nonneg _)
            nlinarith [norm_nonneg g', hC0]
          have hsq : (2 * θ) ^ (1 / 2 : ℝ) = Real.sqrt 2 * θ ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hθ0, Real.sqrt_eq_rpow]
          have hθr : 0 ≤ θ ^ (1 / 2 : ℝ) := by positivity
          have hkey : Real.sqrt 2 * N * (1 + A) ≤ C * Real.exp (-(γ * u) - η * |u|) := by
            have hpos : 0 ≤ Real.sqrt 2 * N * (1 + A) := by positivity
            calc Real.sqrt 2 * N * (1 + A) ≤ Real.sqrt 2 * N * (1 + A) * (E * Real.exp (-(γ * u) - η * |u|)) :=
                  le_mul_of_one_le_right hpos h1
              _ = E * (Real.sqrt 2 * N * (1 + A)) * Real.exp (-(γ * u) - η * |u|) := by ring
              _ ≤ C * Real.exp (-(γ * u) - η * |u|) := mul_le_mul_of_nonneg_right hCA hexp.le
          rw [hsq]
          calc Real.sqrt 2 * θ ^ (1 / 2 : ℝ) * (N * (1 + A * Real.exp (b * ‖g‖)))
              ≤ Real.sqrt 2 * θ ^ (1 / 2 : ℝ) * (N * ((1 + A) * Real.exp (b * ‖g‖))) := by
                gcongr
                nlinarith
            _ = θ ^ (1 / 2 : ℝ) * (Real.sqrt 2 * N * (1 + A)) * Real.exp (b * ‖g‖) := by ring
            _ ≤ θ ^ (1 / 2 : ℝ) * (C * Real.exp (-(γ * u) - η * |u|)) * Real.exp (C * (‖g‖ + ‖g'‖)) := by
                gcongr
            _ = C * θ ^ (1 / 2 : ℝ) * Real.exp (C * (‖g‖ + ‖g'‖)) * Real.exp (-(γ * u) - η * |u|) := by ring

end Main

end MinkowskiContent.Positivity
