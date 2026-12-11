import MinkowskiContent.Prop92.Weyl
import MinkowskiContent.Prop92.Params
import MinkowskiContent.Cube.Mark

/-!
# Proposition 9.2′ (packet MB-4): the interpolation and moment inputs

Blueprint B §5.3: (9.6) (Hölder interpolation), and the moment inputs (iii) (boundary counts `Z_ε`, MA-4's (5.3)) and (v)
(covering excesses `U_ε`, here with `R`-th moments, MB-2), all for the perturbed fine field `D_{X+g}` with Weyl factors
(§5.5 (a)). Also the a.e.-measurability of every random quantity of Proposition 9.2′ (including `χ̄_ε`, through MA-6's
Borel smoothed counts `scountB`).

* `lintegral_rpow_le_of_le_min` ((9.6) in the form used): `F ≤ X`, `F ≤ Y` ⇒ `E F^r ≤ (E X^r)^θ (E Y^r)^{1−θ}`;
* `lintegral_uSum_rpow_le`: `E[U(r)^R] ≤ C e^{pξL} r^{-p}` (`R ≥ 1`, `χ(p) > dR`, `|g| ≤ L` on `3A`);
* `lintegral_bdryZ_rpow_le`: `E[Z_r^R] ≤ C e^{Rαξ L} r^{-Rα}` (MA-4's boundary exponent `α < Δ`, `1 ≤ R ≤ P_m`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MinkowskiContent.Prop92

open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric addFun diamIn)
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube tripleCube internalCoverNum)
open MinkowskiContent.Boundary (descIdx descCorner)
open MinkowskiContent.Cube (tcount scount vbar chiBar IsRadDensity)
open MinkowskiContent.Scale (cubeExcess)
open MinkowskiContent.Field (fieldX)
open MinkowskiContent.Coarse (chi)

variable {d : ℕ}

/-! ## Elementary inequalities -/

section Generic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `min(x, y) ≤ x^θ y^{1−θ}` (`0 ≤ θ ≤ 1`). -/
theorem min_le_rpow_mul_rpow (x y : ℝ≥0∞) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    min x y ≤ x ^ θ * y ^ (1 - θ) := by
  have h1' : 0 ≤ 1 - θ := by linarith
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    calc x = x ^ θ * x ^ (1 - θ) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ h0 h1', add_sub_cancel, ENNReal.rpow_one]
      _ ≤ x ^ θ * y ^ (1 - θ) := by gcongr
  · rw [min_eq_right h]
    calc y = y ^ θ * y ^ (1 - θ) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ h0 h1', add_sub_cancel, ENNReal.rpow_one]
      _ ≤ x ^ θ * y ^ (1 - θ) := by gcongr

/-- **Interpolation (9.6)**: if `F ≤ X` and `F ≤ Y` a.e. (`X, Y` a.e.-measurable), then for `0 < θ < 1`, `r ≥ 0`:
`E F^r ≤ (E X^r)^θ (E Y^r)^{1−θ}` (Hölder with exponents `1/θ`, `1/(1−θ)`). -/
theorem lintegral_rpow_le_of_le_min {F X Y : Ω → ℝ≥0∞} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {θ r : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hr : 0 ≤ r) (hFX : ∀ᵐ ω ∂P, F ω ≤ X ω) (hFY : ∀ᵐ ω ∂P, F ω ≤ Y ω) :
    ∫⁻ ω, F ω ^ r ∂P ≤ (∫⁻ ω, X ω ^ r ∂P) ^ θ * (∫⁻ ω, Y ω ^ r ∂P) ^ (1 - θ) := by
  have h1θ : 0 < 1 - θ := by linarith
  have hpq : (θ⁻¹).HolderConjugate (1 - θ)⁻¹ := Real.HolderConjugate.inv_one_sub_inv hθ0 hθ1
  have hpt : ∀ᵐ ω ∂P, F ω ^ r ≤ (X ω ^ (θ * r)) * (Y ω ^ ((1 - θ) * r)) := by
    filter_upwards [hFX, hFY] with ω h1 h2
    calc F ω ^ r ≤ (min (X ω) (Y ω)) ^ r := ENNReal.rpow_le_rpow (le_min h1 h2) hr
      _ ≤ (X ω ^ θ * Y ω ^ (1 - θ)) ^ r :=
          ENNReal.rpow_le_rpow (min_le_rpow_mul_rpow _ _ hθ0.le hθ1.le) hr
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  calc ∫⁻ ω, F ω ^ r ∂P ≤ ∫⁻ ω, (X ω ^ (θ * r)) * (Y ω ^ ((1 - θ) * r)) ∂P := lintegral_mono_ae hpt
    _ ≤ (∫⁻ ω, (X ω ^ (θ * r)) ^ θ⁻¹ ∂P) ^ (1 / θ⁻¹) *
          (∫⁻ ω, (Y ω ^ ((1 - θ) * r)) ^ (1 - θ)⁻¹ ∂P) ^ (1 / (1 - θ)⁻¹) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq (hX.pow_const _) (hY.pow_const _)
    _ = _ := by
        have e1 : ∀ z : ℝ≥0∞, (z ^ (θ * r)) ^ θ⁻¹ = z ^ r := fun z => by
          rw [← ENNReal.rpow_mul]; congr 1; field_simp
        have e2 : ∀ z : ℝ≥0∞, (z ^ ((1 - θ) * r)) ^ (1 - θ)⁻¹ = z ^ r := fun z => by
          rw [← ENNReal.rpow_mul]; congr 1; field_simp
        simp only [e1, e2, one_div, inv_inv]

theorem one_le_two_rpow {R : ℝ} (hR : 1 ≤ R) : (1 : ℝ≥0∞) ≤ 2 ^ (R - 1) := by
  simpa using ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by linarith : (0:ℝ) ≤ R - 1)

/-- `(x + y + z)^R ≤ 4^{R−1}(x^R + y^R + z^R)` (`R ≥ 1`). -/
theorem add_add_rpow_le (x y z : ℝ≥0∞) {R : ℝ} (hR : 1 ≤ R) :
    (x + y + z) ^ R ≤ 4 ^ (R - 1) * (x ^ R + y ^ R + z ^ R) := by
  have h2 : (1 : ℝ≥0∞) ≤ 2 ^ (R - 1) := one_le_two_rpow hR
  have e4 : (4 : ℝ≥0∞) ^ (R - 1) = 2 ^ (R - 1) * 2 ^ (R - 1) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]; norm_num
  calc (x + y + z) ^ R ≤ 2 ^ (R - 1) * ((x + y) ^ R + z ^ R) := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hR
    _ ≤ 2 ^ (R - 1) * (2 ^ (R - 1) * (x ^ R + y ^ R) + 2 ^ (R - 1) * z ^ R) := by
        gcongr
        · exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hR
        · exact le_mul_of_one_le_left (zero_le) h2
    _ = _ := by rw [e4, ← mul_add, mul_assoc]

/-- `x^r ≤ 1 + x^R` for `0 ≤ r ≤ R`. -/
theorem rpow_le_one_add_rpow (x : ℝ≥0∞) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) : x ^ r ≤ 1 + x ^ R := by
  rcases le_total x 1 with h | h
  · exact (ENNReal.rpow_le_one h hr).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le h hrR).trans le_add_self

theorem div_four_div_exp_rpow_neg {r : ℝ} (hr : 0 < r) (b t : ℝ) :
    (r / 4 / Real.exp b) ^ (-t) = 4 ^ t * Real.exp (t * b) * r ^ (-t) := by
  have h4 : (0 : ℝ) < 4 ^ t := Real.rpow_pos_of_pos (by norm_num) t
  have hrt : 0 < r ^ t := Real.rpow_pos_of_pos hr t
  rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (Real.exp_pos _).le,
    Real.div_rpow hr.le (by norm_num), ← Real.exp_mul, Real.rpow_neg hr.le, mul_comm b t]
  field_simp

theorem natCast_rpow_sub_one_mul (M : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    (M : ℝ≥0∞) ^ (R - 1) * (M : ℝ≥0∞) = ENNReal.ofReal ((M : ℝ) ^ R) := by
  calc (M : ℝ≥0∞) ^ (R - 1) * (M : ℝ≥0∞) = (M : ℝ≥0∞) ^ ((R - 1) + 1) := by
        rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
    _ = (M : ℝ≥0∞) ^ R := by rw [sub_add_cancel]
    _ = _ := by rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by linarith)]

theorem two_rpow_eq_ofReal (t : ℝ) : (2 : ℝ≥0∞) ^ t = ENNReal.ofReal ((2 : ℝ) ^ t) := by
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_ofNat]

end Generic

/-! ## The cubes of the unit characteristic -/

theorem skel_subset_tripleCube (m : ℕ) : skel d m ⊆ tripleCube 0 1 := by
  intro x hx
  simp only [skel, mem_iUnion] at hx
  obtain ⟨κ, hκ, hx⟩ := hx
  have h1 : frontier (cube (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1)) ⊆ cube (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) :=
    (MinkowskiContent.Scale.isCompact_cube _ _).isClosed.frontier_subset
  have h2 : cube (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) ⊆ cube 0 1 :=
    MinkowskiContent.Scale.subcube_subset (a := 0) zero_le_one hκ
  exact MinkowskiContent.Scale.cube_subset_tripleCube one_pos (h2 (h1 hx))

theorem dbl_subset_tripleCube (c : Fin d → ℝ) {s : ℝ} (hs : 0 < s) : dbl c s ⊆ tripleCube c s := by
  intro x hx
  have h1 : x ∈ cube (fun i => c i - s / 2) (2 * s) :=
    (MinkowskiContent.Scale.isCompact_cube _ _).isClosed.frontier_subset hx
  intro i
  obtain ⟨h2, h3⟩ := h1 i
  constructor <;> linarith

theorem childTriple_subset (m : ℕ) (hm : 1 ≤ m) {κ : Fin d → ℕ} (hκ : κ ∈ descIdx d m 1) :
    tripleCube (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) ⊆ tripleCube 0 1 :=
  MinkowskiContent.Scale.tripleCube_subcube_subset (a := 0) zero_le_one hm hκ

theorem childSide_pos {m : ℕ} (hm : 1 ≤ m) : (0 : ℝ) < 1 / (m : ℝ) ^ 1 := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  positivity

theorem childSide_le_one {m : ℕ} (hm : 1 ≤ m) : 1 / (m : ℝ) ^ 1 ≤ 1 := by
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [pow_one, div_le_one (by linarith)]; exact this


/-! ## Weyl comparison of boundary counts, measurability -/

section Field

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Weyl comparison of covering counts of subsets of a triple** (a.s., all `g`, all cubes, all subsets `S ⊆ 3C`):
`ξ g ≤ b` on `3C` ⇒ `N_ε(S; D_{X+g}^{3C}) ≤ N_{ε e^{-b}}(S; D_X^{3C})`. -/
theorem ae_internalCoverNum_addFun_le (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, ∀ (g : C(Rd d, ℝ)) (b : ℝ) (c : Fin d → ℝ) (s : ℝ) (S : Set (Rd d)), S ⊆ tripleCube c s →
      (∀ x ∈ tripleCube c s, ξ * g x ≤ b) → ∀ ε : ℝ,
        internalCoverNum (D (addFun (fieldX P W ω) g)) (tripleCube c s) ε S ≤
          internalCoverNum (D (fieldX P W ω)) (tripleCube c s) (ε / Real.exp b) S := by
  filter_upwards [MinkowskiContent.Field.ae_weylScale_fieldX hD hW] with ω hω g b c s S hS hb ε
  obtain ⟨mlow, hm⟩ := MinkowskiContent.Scale.exists_le_on_tripleCube (ContinuousMap.const (Rd d) ξ * g) c s
  refine MinkowskiContent.Coarse.internalCoverNum_le_of_internal_le hS (Real.exp_pos b) (fun x _ y _ => ?_) ε
  exact (HigherDimLQGMetric.internal_mem_Icc_of_le (D (addFun (fieldX P W ω) g)) (fun x y => (hω g x y).symm)
    (MinkowskiContent.Scale.isOpen_tripleCube c s) (fun x hx => hm x hx) hb x y).2

theorem measurable_D_addFun (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (g : C(Rd d, ℝ)) :
    Measurable fun ω => D (addFun (fieldX P W ω) g) :=
  hD.measurable.comp ((HigherDimLQGMetric.measurable_addFun_left g).comp
    (MinkowskiContent.Field.measurable_fieldX hW))

theorem ae_isLength_addFun (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, ∀ g : C(Rd d, ℝ), (D (addFun (fieldX P W ω) g)).IsLength := by
  have := hW.isProbabilityMeasure
  exact MinkowskiContent.Coarse.ae_forall_isLength_addFun hD P (MinkowskiContent.Field.isLGFPlusCont_fieldX hW)

/-- Counts of `D_{X+g}` on an open set are a.e.-measurable. -/
theorem aemeasurable_internalCoverNum_addFun (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W)
    (g : C(Rd d, ℝ)) {U S : Set (Rd d)} (hU : IsOpen U) (hSU : S ⊆ U) (ε : ℝ) :
    AEMeasurable (fun ω => (internalCoverNum (D (addFun (fieldX P W ω) g)) U ε S : ℝ≥0∞)) P := by
  have hm : Measurable fun ω => ((MinkowskiContent.Coarse.internalCoverNumB U S (D (addFun (fieldX P W ω) g), ε) :
      ℕ∞) : ℝ≥0∞) :=
    measurable_from_top.comp ((MinkowskiContent.Coarse.measurable_internalCoverNumB U S).comp
      ((measurable_D_addFun hD hW g).prodMk measurable_const))
  refine hm.aemeasurable.congr ?_
  filter_upwards [ae_isLength_addFun hD hW] with ω hω
  rw [MinkowskiContent.Coarse.internalCoverNum_eq_B _ (hω g) hU hSU ε]

theorem aemeasurable_uSum (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {m : ℕ} (hm : 1 ≤ m)
    (g : C(Rd d, ℝ)) (r : ℝ) : AEMeasurable (fun ω => uSum m (D (addFun (fieldX P W ω) g)) r) P := by
  unfold uSum
  exact (MinkowskiContent.Neighbour.aemeasurable_cubeExcess_addFun hD hW g r 0 one_pos).add
    (Finset.aemeasurable_fun_sum _ fun κ _ =>
      MinkowskiContent.Neighbour.aemeasurable_cubeExcess_addFun hD hW g r _ (childSide_pos hm))

theorem aemeasurable_bdryZ (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {m : ℕ} (hm : 1 ≤ m)
    (g : C(Rd d, ℝ)) (r : ℝ) : AEMeasurable (fun ω => bdryZ m (D (addFun (fieldX P W ω) g)) r) P := by
  unfold bdryZ
  refine ((aemeasurable_internalCoverNum_addFun hD hW g (MinkowskiContent.Scale.isOpen_tripleCube 0 1)
    (skel_subset_tripleCube m) _).sub_const 1).add (Finset.aemeasurable_fun_sum _ fun κ _ => ?_)
  exact (aemeasurable_internalCoverNum_addFun hD hW g (MinkowskiContent.Scale.isOpen_tripleCube _ _)
    (dbl_subset_tripleCube _ (childSide_pos hm)) _).sub_const 1

/-- **`χ̄_ε(D_{X+g})` is a.e.-measurable** (MA-6's Borel smoothed counts `scountB`). -/
theorem aemeasurable_chiBar (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {ρ : ℝ → ℝ} {vl vu : ℝ}
    (hρ : IsRadDensity ρ vl vu) {m : ℕ} (hm : 1 ≤ m) (g : C(Rd d, ℝ)) (ε : ℝ) :
    AEMeasurable (fun ω => chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε) P := by
  have hsB : ∀ (a : Fin d → ℝ) (s : ℝ),
      Measurable fun ω => MinkowskiContent.Cube.scountB ρ (D (addFun (fieldX P W ω) g)) a s ε :=
    fun a s => by
      have h1 := MinkowskiContent.Cube.measurable_scountB (d := d) hρ.measurable a s
      have h2 : Measurable fun ω => (D (addFun (fieldX P W ω) g), ε) :=
        (measurable_D_addFun hD hW g).prodMk measurable_const
      have h3 := h1.comp h2
      exact h3
  have hF : Measurable fun ω =>
      ((MinkowskiContent.Cube.scountB ρ (D (addFun (fieldX P W ω) g)) 0 1 ε).toReal - 1) -
        ∑ κ ∈ descIdx d m 1, ((MinkowskiContent.Cube.scountB ρ (D (addFun (fieldX P W ω) g))
          (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) ε).toReal - 1) :=
    (((hsB 0 1).ennreal_toReal).sub_const 1).sub (Finset.measurable_sum _ fun κ _ =>
      ((hsB _ _).ennreal_toReal).sub_const 1)
  refine hF.aemeasurable.congr ?_
  filter_upwards [ae_isLength_addFun hD hW] with ω hω
  rw [MinkowskiContent.Cube.scountB_eq ρ (hω g) _ one_pos]
  rw [Finset.sum_congr rfl fun κ _ => by rw [MinkowskiContent.Cube.scountB_eq ρ (hω g) _ (childSide_pos hm)]]
  rfl

/-! ## Moments -/

/-- **Moments of `U(r) = Σ_{C ∈ {A, A_κ}} V_r(C)` for `D_{X+g}`** (blueprint B §5.3 (v), with `R`-th moments):
for `R ≥ 1`, `p > 0` with `χ(p) > dR`: `E[U(r)^R] ≤ C e^{pξL} r^{-p}` for every `g` with `|g| ≤ L` on `3A`, `r > 0`. -/
theorem lintegral_uSum_rpow_le (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W)
    {m : ℕ} (hm : 1 ≤ m) {R p : ℝ} (hR : 1 ≤ R) (hp : 0 < p) (hχ : (d : ℝ) * R < chi ξ Q p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) →
      ∀ r : ℝ, 0 < r → ∫⁻ ω, uSum m (D (addFun (fieldX P W ω) g)) r ^ R ∂P ≤
        ENNReal.ofReal (C * Real.exp (p * ξ * L) * r ^ (-p)) := by
  obtain ⟨C₀, hC₀, h₀⟩ := MinkowskiContent.Neighbour.lintegral_cubeExcess_addFun_rpow_le_min hd hξ hD hW hR hp hχ hp hχ
  set M : ℕ := (descIdx d m 1).card with hMdef
  have hR0 : 0 ≤ R := by linarith
  have hχ0 : 0 ≤ chi ξ Q p := by
    have : (0 : ℝ) ≤ d * R := by positivity
    linarith
  refine ⟨2 ^ (R - 1) * (1 + (M : ℝ) ^ R) * C₀, by positivity, fun g L hL hg r hr => ?_⟩
  set b : ℝ := ξ * L with hb
  have hgb : ∀ (c : Fin d → ℝ) (s : ℝ), tripleCube c s ⊆ tripleCube 0 1 → ∀ x ∈ tripleCube c s, ξ * g x ≤ b :=
    fun c s hcs x hx => by
      have := hg x (hcs hx)
      have h2 : g x ≤ L := (le_abs_self _).trans this
      exact mul_le_mul_of_nonneg_left h2 hξ.le
  -- the one-cube bound
  have hone : ∀ (c : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ 1 → tripleCube c s ⊆ tripleCube 0 1 →
      ∫⁻ ω, cubeExcess (D (addFun (fieldX P W ω) g)) r c s ^ R ∂P ≤
        ENNReal.ofReal (C₀ * (Real.exp (p * b) * r ^ (-p))) := by
    intro c s hs hs1 hcs
    refine (h₀ g b c s hs hs1 (hgb c s hcs) r hr).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [min_self]
    have hsχ : s ^ chi ξ Q p ≤ 1 := Real.rpow_le_one hs.le hs1 hχ0
    have : 0 ≤ Real.exp (p * b) * r ^ (-p) := by positivity
    calc C₀ * (Real.exp (p * b) * r ^ (-p) * s ^ chi ξ Q p) ≤ C₀ * (Real.exp (p * b) * r ^ (-p) * 1) := by gcongr
      _ = _ := by ring
  set E : ℝ := C₀ * (Real.exp (p * b) * r ^ (-p)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hmeasA := MinkowskiContent.Neighbour.aemeasurable_cubeExcess_addFun hD hW g r 0 one_pos (P := P)
  have hmeasK : ∀ κ ∈ descIdx d m 1, AEMeasurable (fun ω => cubeExcess (D (addFun (fieldX P W ω) g)) r
      (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1)) P :=
    fun κ _ => MinkowskiContent.Neighbour.aemeasurable_cubeExcess_addFun hD hW g r _ (childSide_pos hm)
  have hMR : ((M : ℝ≥0∞)) ^ (R - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
  calc ∫⁻ ω, uSum m (D (addFun (fieldX P W ω) g)) r ^ R ∂P
      ≤ ∫⁻ ω, 2 ^ (R - 1) * (cubeExcess (D (addFun (fieldX P W ω) g)) r 0 1 ^ R +
          (M : ℝ≥0∞) ^ (R - 1) * ∑ κ ∈ descIdx d m 1,
            cubeExcess (D (addFun (fieldX P W ω) g)) r (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) ^ R) ∂P := by
        refine lintegral_mono fun ω => ?_
        unfold uSum
        refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hR).trans ?_
        gcongr
        exact ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hR
    _ = 2 ^ (R - 1) * (∫⁻ ω, cubeExcess (D (addFun (fieldX P W ω) g)) r 0 1 ^ R ∂P +
          (M : ℝ≥0∞) ^ (R - 1) * ∑ κ ∈ descIdx d m 1, ∫⁻ ω,
            cubeExcess (D (addFun (fieldX P W ω) g)) r (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) ^ R ∂P) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top),
          lintegral_add_left' (hmeasA.pow_const R), lintegral_const_mul' _ _ hMR,
          lintegral_finsetSum' _ fun κ hκ => (hmeasK κ hκ).pow_const R]
    _ ≤ 2 ^ (R - 1) * (ENNReal.ofReal E + (M : ℝ≥0∞) ^ (R - 1) * ∑ κ ∈ descIdx d m 1, ENNReal.ofReal E) := by
        gcongr with κ hκ
        · exact hone 0 1 one_pos le_rfl subset_rfl
        · exact hone _ _ (childSide_pos hm) (childSide_le_one hm) (childTriple_subset m hm hκ)
    _ = 2 ^ (R - 1) * (ENNReal.ofReal E + (M : ℝ≥0∞) ^ (R - 1) * ((M : ℝ≥0∞) * ENNReal.ofReal E)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← hMdef]
    _ = ENNReal.ofReal (2 ^ (R - 1) * (1 + (M : ℝ) ^ R) * C₀ * Real.exp (p * ξ * L) * r ^ (-p)) := by
        rw [← mul_assoc ((M : ℝ≥0∞) ^ (R - 1)), natCast_rpow_sub_one_mul M hR, two_rpow_eq_ofReal,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hE0 (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpb : p * b = p * ξ * L := by rw [hb]; ring
        rw [hE, hpb]
        ring

/-- **Moments of the boundary counts `Z_r` for `D_{X+g}`** (blueprint B §5.3 (iii); MA-4's (5.3) with Weyl factors):
for MA-4's exponents `(q, α)` and `1 ≤ R` with `Rα ≤ q`, `(d−1)R < χ(q)`:
`E[Z_r^R] ≤ C e^{Rαξ L} r^{-Rα}` for every `g` with `|g| ≤ L` on `3A`, `r > 0`. -/
theorem lintegral_bdryZ_rpow_le (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W)
    {m : ℕ} (hm : 1 ≤ m) {q α R : ℝ} (hq0 : 0 < q) (hq : q < 2 * Q / ξ) (hR : 1 ≤ R) (hα0 : 0 < α)
    (hRα : R * α ≤ q) (hαq : ((d : ℝ) - 1) * q < chi ξ Q q * α) (hRq : ((d : ℝ) - 1) * R < chi ξ Q q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) →
      ∀ r : ℝ, 0 < r → ∫⁻ ω, bdryZ m (D (addFun (fieldX P W ω) g)) r ^ R ∂P ≤
        ENNReal.ofReal (C * Real.exp (R * α * ξ * L) * r ^ (-(R * α))) := by
  obtain ⟨C₁, hC₁, h₁⟩ := MinkowskiContent.Boundary.exists_lintegral_coverExcess_children_le_min hd hξ hD hW hm
    hq0 hq hR hα0 hRα hαq hRq (P := P) (W := W)
  obtain ⟨C₂, hC₂, h₂⟩ := MinkowskiContent.Boundary.exists_lintegral_coverExcess_frontier_double_le_min hd hξ hD hW
    hq0 hq hR hα0 hRα hαq hRq (P := P) (W := W)
  set M : ℕ := (descIdx d m 1).card with hMdef
  have hR0 : 0 ≤ R := by linarith
  have hRα0 : 0 ≤ R * α := by positivity
  refine ⟨2 ^ (R - 1) * (C₁ + (M : ℝ) ^ R * C₂) * 4 ^ (R * α), by positivity, fun g L hL hg r hr => ?_⟩
  set b : ℝ := ξ * L with hb
  have hgb : ∀ (c : Fin d → ℝ) (s : ℝ), tripleCube c s ⊆ tripleCube 0 1 → ∀ x ∈ tripleCube c s, ξ * g x ≤ b :=
    fun c s hcs x hx => by
      have := hg x (hcs hx)
      have h2 : g x ≤ L := (le_abs_self _).trans this
      exact mul_le_mul_of_nonneg_left h2 hξ.le
  set r' : ℝ := r / 4 / Real.exp b with hr'
  have hr'0 : 0 < r' := by positivity
  set E : ℝ := r' ^ (-(R * α)) with hE
  -- Weyl comparison and MA-4 for each piece
  have hS : ∫⁻ ω, ((internalCoverNum (D (addFun (fieldX P W ω) g)) (tripleCube 0 1) (r / 4) (skel d m) : ℝ≥0∞) - 1)
      ^ R ∂P ≤ ENNReal.ofReal (C₁ * E) := by
    calc _ ≤ ∫⁻ ω, ((internalCoverNum (D (fieldX P W ω)) (tripleCube 0 1) r' (skel d m) : ℝ≥0∞) - 1) ^ R ∂P := by
          refine lintegral_mono_ae ((ae_internalCoverNum_addFun_le hD hW).mono fun ω hω => ?_)
          gcongr
          exact hω g b 0 1 (skel d m) (skel_subset_tripleCube m) (hgb 0 1 subset_rfl) (r / 4)
      _ ≤ ENNReal.ofReal (C₁ * min (r' ^ (-(R * α))) (r' ^ (-q))) := h₁ 0 1 one_pos le_rfl r' hr'0
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_left _ _) hC₁)
  have hK : ∀ κ ∈ descIdx d m 1, ∫⁻ ω, ((internalCoverNum (D (addFun (fieldX P W ω) g))
      (tripleCube (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1)) (r / 4)
        (dbl (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1)) : ℝ≥0∞) - 1) ^ R ∂P ≤ ENNReal.ofReal (C₂ * E) := by
    intro κ hκ
    calc _ ≤ ∫⁻ ω, ((internalCoverNum (D (fieldX P W ω)) (tripleCube (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1)) r'
          (dbl (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1)) : ℝ≥0∞) - 1) ^ R ∂P := by
          refine lintegral_mono_ae ((ae_internalCoverNum_addFun_le hD hW).mono fun ω hω => ?_)
          gcongr
          exact hω g b _ _ _ (dbl_subset_tripleCube _ (childSide_pos hm))
            (hgb _ _ (childTriple_subset m hm hκ)) (r / 4)
      _ ≤ ENNReal.ofReal (C₂ * min (r' ^ (-(R * α))) (r' ^ (-q))) :=
          h₂ _ _ (childSide_pos hm) (childSide_le_one hm) r' hr'0
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_left _ _) hC₂)
  have hmeasS := (aemeasurable_internalCoverNum_addFun hD hW g (MinkowskiContent.Scale.isOpen_tripleCube 0 1)
    (skel_subset_tripleCube m) (r / 4) (P := P)).sub_const 1
  have hmeasK : ∀ κ ∈ descIdx d m 1, AEMeasurable (fun ω => ((internalCoverNum (D (addFun (fieldX P W ω) g))
      (tripleCube (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1)) (r / 4)
        (dbl (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1)) : ℝ≥0∞) - 1)) P :=
    fun κ _ => (aemeasurable_internalCoverNum_addFun hD hW g (MinkowskiContent.Scale.isOpen_tripleCube _ _)
      (dbl_subset_tripleCube _ (childSide_pos hm)) _).sub_const 1
  have hMR : ((M : ℝ≥0∞)) ^ (R - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
  have hE0 : 0 ≤ E := by positivity
  calc ∫⁻ ω, bdryZ m (D (addFun (fieldX P W ω) g)) r ^ R ∂P
      ≤ ∫⁻ ω, 2 ^ (R - 1) * (((internalCoverNum (D (addFun (fieldX P W ω) g)) (tripleCube 0 1) (r / 4)
          (skel d m) : ℝ≥0∞) - 1) ^ R + (M : ℝ≥0∞) ^ (R - 1) * ∑ κ ∈ descIdx d m 1,
            ((internalCoverNum (D (addFun (fieldX P W ω) g)) (tripleCube (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1))
              (r / 4) (dbl (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1)) : ℝ≥0∞) - 1) ^ R) ∂P := by
        refine lintegral_mono fun ω => ?_
        unfold bdryZ
        refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hR).trans ?_
        gcongr
        exact ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hR
    _ = 2 ^ (R - 1) * (∫⁻ ω, ((internalCoverNum (D (addFun (fieldX P W ω) g)) (tripleCube 0 1) (r / 4)
          (skel d m) : ℝ≥0∞) - 1) ^ R ∂P + (M : ℝ≥0∞) ^ (R - 1) * ∑ κ ∈ descIdx d m 1, ∫⁻ ω,
            ((internalCoverNum (D (addFun (fieldX P W ω) g)) (tripleCube (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1))
              (r / 4) (dbl (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1)) : ℝ≥0∞) - 1) ^ R ∂P) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top),
          lintegral_add_left' (hmeasS.pow_const R), lintegral_const_mul' _ _ hMR,
          lintegral_finsetSum' _ fun κ hκ => (hmeasK κ hκ).pow_const R]
    _ ≤ 2 ^ (R - 1) * (ENNReal.ofReal (C₁ * E) + (M : ℝ≥0∞) ^ (R - 1) *
          ∑ κ ∈ descIdx d m 1, ENNReal.ofReal (C₂ * E)) := by
        gcongr with κ hκ
        exact hK κ hκ
    _ = 2 ^ (R - 1) * (ENNReal.ofReal (C₁ * E) + (M : ℝ≥0∞) ^ (R - 1) *
          ((M : ℝ≥0∞) * ENNReal.ofReal (C₂ * E))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← hMdef]
    _ = ENNReal.ofReal (2 ^ (R - 1) * (C₁ + (M : ℝ) ^ R * C₂) * 4 ^ (R * α) * Real.exp (R * α * ξ * L) *
          r ^ (-(R * α))) := by
        rw [← mul_assoc ((M : ℝ≥0∞) ^ (R - 1)), natCast_rpow_sub_one_mul M hR, two_rpow_eq_ofReal,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hRb : R * α * b = R * α * ξ * L := by rw [hb]; ring
        rw [hE, hr', div_four_div_exp_rpow_neg hr, hRb]
        ring

end Field

end MinkowskiContent.Prop92
