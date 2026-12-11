import MinkowskiContent.Scale.Tree
import MinkowskiContent.Coarse.Joint
import LQGMetric.Papers.DDDF.S6DiamLvl

/-!
# Covering moments from the full-cube diameter moment (blueprint B §2.2, §3.2; packet MB-1)

Source: [MC] §6 (6.1), §7 (7.5)–(7.6), replaced for `δ > 0` by blueprint `blueprint/B.md` §2.2 (skeleton moment) and
§3.2 (Proposition 3.2, marginal covering moments). Everything here is stated for an **arbitrary random continuous metric**
`G : Ω → ContMetric d` which is a.e.-measurable and a.s. a length metric (for the fine field: `G ω = D_X`; for a field with
the law of `X`, or for `D_{X+g}`, the same statements apply verbatim).

* `FullCubeMoment G P p κ`: `E diam(C; G^{3C})^p ≤ C r^κ` for every cube `C` of side `r ≤ 1`, uniformly in its position.
  **This is the hypothesis form of the full-cube diameter moment** (blueprint A §A5.4, packet MA-4, running in parallel;
  blueprint B §2.3); for `G = D_X` and `κ = χ(p) = ξQp − ξ²p²/2` it is what MA-4 proves (`χ(p) > d`).
* `lintegral_diamIn_skeleton_le` (**§2.2**, skeleton moment (6.1)): `S_C ⊆ C`, so `E diam(S_C; G^{3C})^p ≤ C r^κ`.
* `lintegral_cubeExcess_le` (**Proposition 3.2**, one exponent): if `κ > d` then
  `E[V_ε(C)] ≤ C ε^{-p} r^κ` for all `ε > 0` and all cubes of side `r ≤ 1`, where `V_ε(C) = N_ε(C; G^{3C}) − 1`.
  Proof: Lemma 3.1 (`m = 2`), `1{diam > ε} ≤ ε^{-p} diam^p` and the moment of each subcube:
  `E V_ε ≤ 2^d Σ_n 2^{dn} ε^{-p} C (r 2^{-n})^κ = 2^d C (1 − 2^{d−κ})^{-1} ε^{-p} r^κ`.
  **[CHANGED w.r.t. blueprint B §3.2: each exponent is used separately, so the small-radius exponent can be any `p > Δ`
  with a full-cube moment (not only `Δ_q = dq/χ(q)`), with the sharp factor `r^{χ(p)}`; no splitting at `n₀` and no
  coarse-multiplier freezing are needed.]**
* `lintegral_cubeExcess_le_min`: two exponents, `E[V_ε(C)] ≤ C min{ε^{-p₁} r^{κ₁}, ε^{-p₂} r^{κ₂}}` (the blueprint's
  `min{r^{χ(Δ_q)} ε^{−Δ_q}, r^{χ(q)} ε^{−q}}` with `p₁ = Δ_q`, `p₂ = q`).
* `lintegral_cubeExcess_rpow_le`: Jensen, `E[V_ε(C)^θ] ≤ (E V_ε(C))^θ` for `0 < θ ≤ 1`.
* measurability: `aemeasurable_cubeDiam`, `aemeasurable_cubeCount`, `aemeasurable_cubeExcess`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Scale

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open MinkowskiContent.Endgame (cube openCube tripleCube internalCoverNum)

variable {d : ℕ}

/-! ## Elementary inequalities -/

/-- Jensen for the concave power: `E[f^θ] ≤ (E f)^θ` on a probability space (`0 < θ ≤ 1`); LQGMetric's
`DDDF.S6D.lintegral_rpow_inv_le` with `p = θ⁻¹`. -/
theorem lintegral_rpow_le_rpow_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∫⁻ ω, f ω ^ θ ∂P ≤ (∫⁻ ω, f ω ∂P) ^ θ := by
  rcases hθ1.eq_or_lt with rfl | hθ1
  · simp
  have h := LQGMetric.DDDF.S6D.lintegral_rpow_inv_le hf ((one_lt_inv₀ hθ0).2 hθ1)
  rwa [one_div, inv_inv] at h

/-- `1{x > ε} ≤ ε^{-p} x^p` (`ε, p > 0`). -/
theorem indicator_lt_le_rpow {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) (x : ℝ≥0∞) :
    (if ENNReal.ofReal ε < x then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (ε ^ (-p)) * x ^ p := by
  split_ifs with h
  · have h1 : ENNReal.ofReal (ε ^ p) ≤ x ^ p := by
      rw [← ENNReal.ofReal_rpow_of_pos hε]
      exact ENNReal.rpow_le_rpow h.le hp.le
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (ε ^ (-p)) * ENNReal.ofReal (ε ^ p) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le _), Real.rpow_neg hε.le,
            inv_mul_cancel₀ (Real.rpow_pos_of_pos hε p).ne', ENNReal.ofReal_one]
      _ ≤ _ := mul_le_mul_right h1 _
  · exact zero_le

/-- The geometric series of the generations (base `m ≥ 2`): `Σ_n (m^n)^d (r/m^n)^κ ≤ r^κ / (1 − m^{d−κ})`. -/
theorem tsum_gen_le_base {m : ℕ} (hm : 2 ≤ m) {κ r : ℝ} (hκ : (d : ℝ) < κ) (hr : 0 ≤ r) :
    ∑' n : ℕ, (((m : ℝ≥0∞)) ^ n) ^ d * ENNReal.ofReal ((r / (m : ℝ) ^ n) ^ κ) ≤
      ENNReal.ofReal ((1 - (m : ℝ) ^ (d : ℝ) / (m : ℝ) ^ κ)⁻¹ * r ^ κ) := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := by positivity
  set ρ : ℝ := (m : ℝ) ^ (d : ℝ) / (m : ℝ) ^ κ with hρ
  have hmκ : (0 : ℝ) < (m : ℝ) ^ κ := Real.rpow_pos_of_pos (by linarith) κ
  have hρ0 : 0 ≤ ρ := div_nonneg (Real.rpow_nonneg hm0 _) hmκ.le
  have hρ1 : ρ < 1 := (div_lt_one hmκ).2 (Real.rpow_lt_rpow_left_iff hm1 |>.2 hκ)
  have hterm : ∀ n : ℕ, (((m : ℝ≥0∞)) ^ n) ^ d * ENNReal.ofReal ((r / (m : ℝ) ^ n) ^ κ) =
      ENNReal.ofReal (r ^ κ) * ENNReal.ofReal ρ ^ n := by
    intro n
    have hmn : (0 : ℝ) < (m : ℝ) ^ n := pow_pos (by linarith) n
    have e1 : (((m : ℝ≥0∞)) ^ n) ^ d = ENNReal.ofReal (((m : ℝ) ^ n) ^ d) := by
      rw [ENNReal.ofReal_pow (pow_nonneg hm0 _), ENNReal.ofReal_pow hm0, ENNReal.ofReal_natCast]
    rw [e1, ← ENNReal.ofReal_pow hρ0, ← ENNReal.ofReal_mul (pow_nonneg (pow_nonneg hm0 _) _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr _)]
    congr 1
    rw [Real.div_rpow hr hmn.le, hρ, div_pow, ← Real.rpow_natCast ((m : ℝ) ^ (d : ℝ)),
      ← Real.rpow_natCast ((m : ℝ) ^ κ), ← Real.rpow_mul hm0, ← Real.rpow_mul hm0,
      ← Real.rpow_natCast (m : ℝ) n, ← Real.rpow_mul hm0, ← Real.rpow_natCast ((m : ℝ) ^ (n : ℝ)) d,
      ← Real.rpow_mul hm0]
    have h1 : (0 : ℝ) < (m : ℝ) ^ ((n : ℝ) * κ) := Real.rpow_pos_of_pos (by linarith) _
    have h2 : (0 : ℝ) < (m : ℝ) ^ (κ * (n : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    rw [mul_comm κ (n : ℝ), mul_comm (d : ℝ) (n : ℝ)]
    field_simp
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hρ0,
    ← ENNReal.ofReal_inv_of_pos (sub_pos.2 hρ1), ← ENNReal.ofReal_mul (Real.rpow_nonneg hr _), mul_comm]

/-- The geometric series of the generations: `Σ_n (2^n)^d (r/2^n)^κ = r^κ / (1 − 2^{d−κ})` (as an upper bound). -/
theorem tsum_gen_le {κ r : ℝ} (hκ : (d : ℝ) < κ) (hr : 0 ≤ r) :
    ∑' n : ℕ, ((2 : ℝ≥0∞) ^ n) ^ d * ENNReal.ofReal ((r / (2 : ℝ) ^ n) ^ κ) ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (d : ℝ) / (2 : ℝ) ^ κ)⁻¹ * r ^ κ) := by
  have h := tsum_gen_le_base (d := d) (m := 2) le_rfl hκ hr
  simpa only [Nat.cast_ofNat] using h

/-! ## Measurability -/

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → ContMetric d}

theorem cubeDiam_eq_B {D : ContMetric d} (hD : D.IsLength) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) :
    cubeDiam D a s = MinkowskiContent.Coarse.diamInAffB (tripleCube a s) (cube a s) (D, 0, 1) := by
  have h := MinkowskiContent.Coarse.diamIn_affine_eq_B hD (isOpen_tripleCube a s) (cube_subset_tripleCube hs)
    (cube_nonempty hs.le) 0 one_ne_zero
  rw [cubeDiam]
  simpa using h

theorem aemeasurable_cubeDiam (hGm : AEMeasurable G P) (hGL : ∀ᵐ ω ∂P, (G ω).IsLength) (a : Fin d → ℝ) {s : ℝ}
    (hs : 0 < s) : AEMeasurable (fun ω => cubeDiam (G ω) a s) P := by
  have hm : AEMeasurable (fun ω => MinkowskiContent.Coarse.diamInAffB (tripleCube a s) (cube a s) (G ω, 0, 1)) P :=
    (MinkowskiContent.Coarse.measurable_diamInAffB _ _).comp_aemeasurable (hGm.prodMk aemeasurable_const)
  exact hm.congr (hGL.mono fun ω hω => (cubeDiam_eq_B hω a hs).symm)

theorem aemeasurable_cubeCount (hGm : AEMeasurable G P) (hGL : ∀ᵐ ω ∂P, (G ω).IsLength) (ε : ℝ)
    (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) : AEMeasurable (fun ω => (cubeCount (G ω) ε a s : ℝ≥0∞)) P := by
  have hm : AEMeasurable (fun ω => ((MinkowskiContent.Coarse.internalCoverNumB (tripleCube a s) (cube a s)
      (G ω, ε) : ℕ∞) : ℝ≥0∞)) P :=
    measurable_from_top.comp_aemeasurable
      ((MinkowskiContent.Coarse.measurable_internalCoverNumB _ _).comp_aemeasurable (hGm.prodMk aemeasurable_const))
  refine hm.congr (hGL.mono fun ω hω => ?_)
  simp only [cubeCount]
  rw [MinkowskiContent.Coarse.internalCoverNum_eq_B (G ω) hω (isOpen_tripleCube a s) (cube_subset_tripleCube hs) ε]

theorem aemeasurable_cubeExcess (hGm : AEMeasurable G P) (hGL : ∀ᵐ ω ∂P, (G ω).IsLength) (ε : ℝ)
    (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) : AEMeasurable (fun ω => cubeExcess (G ω) ε a s) P :=
  (aemeasurable_cubeCount hGm hGL ε a hs).sub_const 1

end Measurability

/-! ## The full-cube moment and its consequences -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → ContMetric d}

/-- **The full-cube diameter moment** (hypothesis; blueprint A §A5.4 = packet MA-4, blueprint B §2.3):
`E diam(C; G^{3C})^p ≤ C r^κ` for every cube `C = cube a r` of side `0 < r ≤ 1`, uniformly in its position `a`.
For `G = D_X` and `κ = χ(p)` this is the scaled full-cube moment (MA-4's A5.4, with `χ(p) > d`). -/
def FullCubeMoment (G : Ω → ContMetric d) (P : Measure Ω) (p κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 →
    ∫⁻ ω, cubeDiam (G ω) a r ^ p ∂P ≤ ENNReal.ofReal (C * r ^ κ)

/-- The closed cube in MA-4's box notation: `box a (r • 1) = Π_i [a_i, a_i + r]` is `cube a r`. -/
theorem cube_eq_boxForm (a : Fin d → ℝ) (r : ℝ) :
    {x : Rd d | ∀ i, a i ≤ x i ∧ x i ≤ a i + (r • fun _ : Fin d => (1 : ℝ)) i} = cube a r := by
  ext x
  simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  rfl

/-- The open triple in MA-4's neighbourhood notation: `nbhd a (r • 1) (r * 1) = Π_i (a_i − r, a_i + 2r)` is
`tripleCube a r`. -/
theorem tripleCube_eq_nbhdForm (a : Fin d → ℝ) (r : ℝ) :
    {x : Rd d | ∀ i, a i - r * 1 < x i ∧ x i < a i + (r • fun _ : Fin d => (1 : ℝ)) i + r * 1} =
      tripleCube a r := by
  ext x
  simp only [Pi.smul_apply, smul_eq_mul, mul_one, Set.mem_ofPred_eq]
  show (∀ i, a i - r < x i ∧ x i < a i + r + r) ↔ ∀ i, a i - r < x i ∧ x i < a i - r + 3 * r
  refine forall_congr' fun i => and_congr Iff.rfl ?_
  constructor <;> intro h <;> linarith

/-- **Adapter for packet MA-4.** The full-cube moment in the box/neighbourhood form of MA-4's
`MinkowskiContent.Boundary.exists_lintegral_diamIn_box_le` with `ℓ = 1`, `R = 1` (`box a (r • 1)`, `nbhd a (r • 1) (r * 1)`,
written out definitionally) gives `FullCubeMoment`. -/
theorem fullCubeMoment_of_boxForm {p κ : ℝ}
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 →
      ∫⁻ ω, diamIn (G ω) {x : Rd d | ∀ i, a i - r * 1 < x i ∧ x i < a i + (r • fun _ : Fin d => (1 : ℝ)) i + r * 1}
        {x : Rd d | ∀ i, a i ≤ x i ∧ x i ≤ a i + (r • fun _ : Fin d => (1 : ℝ)) i} ^ p ∂P ≤
        ENNReal.ofReal (C * r ^ κ)) :
    FullCubeMoment G P p κ := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, fun a r hr hr1 => ?_⟩
  have := hb a r hr hr1
  rwa [cube_eq_boxForm, tripleCube_eq_nbhdForm] at this

/-- **Skeleton moment (blueprint B §2.2, (6.1))**: `E diam(S_C; G^{3C})^p ≤ C r^κ` for the `m`-adic skeleton
`S_C = ⋃_{children} ∂(child)` of every cube `C` of side `r ≤ 1` (any `m`), since `S_C ⊆ C`. -/
theorem lintegral_diamIn_skeleton_le {p κ : ℝ} (hp : 0 ≤ p) (hfull : FullCubeMoment G P p κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (a : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 →
      ∫⁻ ω, diamIn (G ω) (tripleCube a r) (skeleton m a r) ^ p ∂P ≤ ENNReal.ofReal (C * r ^ κ) := by
  obtain ⟨C, hC, h⟩ := hfull
  refine ⟨C, hC, fun m a r hr hr1 => le_trans (lintegral_mono fun ω => ?_) (h a r hr hr1)⟩
  exact ENNReal.rpow_le_rpow (diamIn_mono_set _ _ (skeleton_subset_cube hr.le)) hp

/-- The pathwise tree bound with Markov's indicator bound: `V_ε(C) ≤ 2^d Σ_n Σ_{C′ ∈ 𝒟_n(C)} ε^{-p} diam(C′; G^{3C′})^p`. -/
theorem cubeExcess_le_tsum_rpow (D : ContMetric d) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) {ε p : ℝ} (hε : 0 < ε)
    (hp : 0 < p) :
    cubeExcess D ε a s ≤ (2 : ℝ≥0∞) ^ d * ∑' n, ∑ k ∈ gen d 2 n,
      ENNReal.ofReal (ε ^ (-p)) * cubeDiam D (subCorner a s 2 n k) (s / (2 : ℝ) ^ n) ^ p := by
  refine (cubeExcess_le_badCount D two_pos a hs ε).trans ?_
  have h2 : ((2 : ℕ) : ℝ≥0∞) = 2 := by norm_num
  have h2' : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2]
  gcongr with n
  rw [badCount_eq_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [h2']
  exact indicator_lt_le_rpow hε hp _

/-- **Proposition 3.2 (blueprint B §3.2), one exponent.** If `E diam(C; G^{3C})^p ≤ C r^κ` for all cubes of side `r ≤ 1`
(`FullCubeMoment`), `p > 0` and `κ > d`, then `E[V_ε(C)] ≤ C' ε^{-p} r^κ` for every `ε > 0` and every cube `C` of side
`0 < r ≤ 1` (any position), where `V_ε(C) = N_ε(C; G^{3C}) − 1`. -/
theorem lintegral_cubeExcess_le (hGm : AEMeasurable G P) (hGL : ∀ᵐ ω ∂P, (G ω).IsLength) {p κ : ℝ}
    (hp : 0 < p) (hκ : (d : ℝ) < κ) (hfull : FullCubeMoment G P p κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, cubeExcess (G ω) ε a r ∂P ≤ ENNReal.ofReal (C * ε ^ (-p) * r ^ κ) := by
  obtain ⟨C₀, hC₀, h₀⟩ := hfull
  set A : ℝ := (1 - (2 : ℝ) ^ (d : ℝ) / (2 : ℝ) ^ κ)⁻¹ with hA
  have h2κ : (0 : ℝ) < (2 : ℝ) ^ κ := Real.rpow_pos_of_pos two_pos κ
  have hρ1 : (2 : ℝ) ^ (d : ℝ) / (2 : ℝ) ^ κ < 1 :=
    (div_lt_one h2κ).2 (Real.rpow_lt_rpow_left_iff one_lt_two |>.2 hκ)
  have hA0 : 0 ≤ A := inv_nonneg.2 (sub_nonneg.2 hρ1.le)
  refine ⟨2 ^ d * C₀ * A, by positivity, fun a r hr hr1 ε hε => ?_⟩
  have hsub : ∀ n : ℕ, 0 < r / (2 : ℝ) ^ n ∧ r / (2 : ℝ) ^ n ≤ 1 := fun n =>
    ⟨div_pos hr (pow_pos two_pos n), (div_le_self hr.le (one_le_pow₀ one_le_two)).trans hr1⟩
  have hmeas : ∀ (n : ℕ) (k : Fin d → ℕ), AEMeasurable
      (fun ω => ENNReal.ofReal (ε ^ (-p)) * cubeDiam (G ω) (subCorner a r 2 n k) (r / (2 : ℝ) ^ n) ^ p) P :=
    fun n k => ((aemeasurable_cubeDiam hGm hGL _ (hsub n).1).pow_const p).const_mul _
  calc ∫⁻ ω, cubeExcess (G ω) ε a r ∂P
      ≤ ∫⁻ ω, (2 : ℝ≥0∞) ^ d * ∑' n, ∑ k ∈ gen d 2 n,
          ENNReal.ofReal (ε ^ (-p)) * cubeDiam (G ω) (subCorner a r 2 n k) (r / (2 : ℝ) ^ n) ^ p ∂P :=
        lintegral_mono fun ω => cubeExcess_le_tsum_rpow (G ω) a hr hε hp
    _ = (2 : ℝ≥0∞) ^ d * ∑' n, ∑ k ∈ gen d 2 n, ENNReal.ofReal (ε ^ (-p)) *
          ∫⁻ ω, cubeDiam (G ω) (subCorner a r 2 n k) (r / (2 : ℝ) ^ n) ^ p ∂P := by
        rw [lintegral_const_mul' _ _ (by simp)]
        congr 1
        rw [lintegral_tsum fun n => Finset.aemeasurable_fun_sum _ fun k _ => hmeas n k]
        refine tsum_congr fun n => ?_
        rw [lintegral_finsetSum' _ fun k _ => hmeas n k]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ (2 : ℝ≥0∞) ^ d * ∑' n, ∑ k ∈ gen d 2 n, ENNReal.ofReal (ε ^ (-p)) *
          ENNReal.ofReal (C₀ * (r / (2 : ℝ) ^ n) ^ κ) := by
        gcongr with n k
        exact h₀ _ _ (hsub n).1 (hsub n).2
    _ = (2 : ℝ≥0∞) ^ d * (ENNReal.ofReal (ε ^ (-p)) * ENNReal.ofReal C₀ *
          ∑' n : ℕ, ((2 : ℝ≥0∞) ^ n) ^ d * ENNReal.ofReal ((r / (2 : ℝ) ^ n) ^ κ)) := by
        congr 1
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun n => ?_
        rw [Finset.sum_const, card_gen, nsmul_eq_mul, ENNReal.ofReal_mul hC₀]
        push_cast
        ring
    _ ≤ (2 : ℝ≥0∞) ^ d * (ENNReal.ofReal (ε ^ (-p)) * ENNReal.ofReal C₀ * ENNReal.ofReal (A * r ^ κ)) := by
        gcongr
        exact tsum_gen_le hκ hr.le
    _ = ENNReal.ofReal (2 ^ d * C₀ * A * ε ^ (-p) * r ^ κ) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le _), ← ENNReal.ofReal_mul (by positivity),
          show (2 : ℝ≥0∞) ^ d = ENNReal.ofReal (2 ^ d) by rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat],
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- **Proposition 3.2, two exponents (blueprint B §3.2)**: `E[V_ε(C)] ≤ C min{ε^{-p₁} r^{κ₁}, ε^{-p₂} r^{κ₂}}`. With
`p₁ = Δ_q = dq/χ(q)`, `p₂ = q`, `κᵢ = χ(pᵢ)` this is the blueprint's `min{r^{χ(Δ_q)} ε^{−Δ_q}, r^{χ(q)} ε^{−q}}`; any two
exponents with full-cube moments and `κᵢ > d` are allowed. -/
theorem lintegral_cubeExcess_le_min (hGm : AEMeasurable G P) (hGL : ∀ᵐ ω ∂P, (G ω).IsLength) {p₁ κ₁ p₂ κ₂ : ℝ}
    (hp₁ : 0 < p₁) (hκ₁ : (d : ℝ) < κ₁) (hfull₁ : FullCubeMoment G P p₁ κ₁) (hp₂ : 0 < p₂) (hκ₂ : (d : ℝ) < κ₂)
    (hfull₂ : FullCubeMoment G P p₂ κ₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, cubeExcess (G ω) ε a r ∂P ≤ ENNReal.ofReal (C * min (ε ^ (-p₁) * r ^ κ₁) (ε ^ (-p₂) * r ^ κ₂)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := lintegral_cubeExcess_le hGm hGL hp₁ hκ₁ hfull₁
  obtain ⟨C₂, hC₂, h₂⟩ := lintegral_cubeExcess_le hGm hGL hp₂ hκ₂ hfull₂
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun a r hr hr1 ε hε => ?_⟩
  have e1 : 0 ≤ ε ^ (-p₁) * r ^ κ₁ := mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hr.le _)
  have e2 : 0 ≤ ε ^ (-p₂) * r ^ κ₂ := mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hr.le _)
  rcases le_total (ε ^ (-p₁) * r ^ κ₁) (ε ^ (-p₂) * r ^ κ₂) with h | h
  · rw [min_eq_left h]
    refine (h₁ a r hr hr1 ε hε).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) e1
  · rw [min_eq_right h]
    refine (h₂ a r hr hr1 ε hε).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) e2

/-- **Proposition 3.2, fractional moments (Jensen)**: `E[V_ε(C)^θ] ≤ (C ε^{-p} r^κ)^θ` for `0 < θ ≤ 1`. -/
theorem lintegral_cubeExcess_rpow_le [IsProbabilityMeasure P] (hGm : AEMeasurable G P)
    (hGL : ∀ᵐ ω ∂P, (G ω).IsLength) {p κ : ℝ} (hp : 0 < p) (hκ : (d : ℝ) < κ) (hfull : FullCubeMoment G P p κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 → ∀ ε : ℝ, 0 < ε → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      ∫⁻ ω, cubeExcess (G ω) ε a r ^ θ ∂P ≤ ENNReal.ofReal ((C * ε ^ (-p) * r ^ κ) ^ θ) := by
  obtain ⟨C, hC, h⟩ := lintegral_cubeExcess_le hGm hGL hp hκ hfull
  refine ⟨C, hC, fun a r hr hr1 ε hε θ hθ0 hθ1 => ?_⟩
  calc ∫⁻ ω, cubeExcess (G ω) ε a r ^ θ ∂P ≤ (∫⁻ ω, cubeExcess (G ω) ε a r ∂P) ^ θ :=
        lintegral_rpow_le_rpow_lintegral (aemeasurable_cubeExcess hGm hGL ε a hr) hθ0 hθ1
    _ ≤ ENNReal.ofReal (C * ε ^ (-p) * r ^ κ) ^ θ := ENNReal.rpow_le_rpow (h a r hr hr1 ε hε) hθ0.le
    _ = ENNReal.ofReal ((C * ε ^ (-p) * r ^ κ) ^ θ) :=
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0.le

/-- **Proposition 3.2, fractional moments, two exponents**: `E[V_ε(C)^θ] ≤ (C min{ε^{-p₁} r^{κ₁}, ε^{-p₂} r^{κ₂}})^θ`
for `0 < θ ≤ 1` (blueprint B §4, Step 5: `g(δ) = E V_δ(C₀)^{R/2}`). -/
theorem lintegral_cubeExcess_rpow_le_min [IsProbabilityMeasure P] (hGm : AEMeasurable G P)
    (hGL : ∀ᵐ ω ∂P, (G ω).IsLength) {p₁ κ₁ p₂ κ₂ : ℝ} (hp₁ : 0 < p₁) (hκ₁ : (d : ℝ) < κ₁)
    (hfull₁ : FullCubeMoment G P p₁ κ₁) (hp₂ : 0 < p₂) (hκ₂ : (d : ℝ) < κ₂) (hfull₂ : FullCubeMoment G P p₂ κ₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 → ∀ ε : ℝ, 0 < ε → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      ∫⁻ ω, cubeExcess (G ω) ε a r ^ θ ∂P ≤
        ENNReal.ofReal ((C * min (ε ^ (-p₁) * r ^ κ₁) (ε ^ (-p₂) * r ^ κ₂)) ^ θ) := by
  obtain ⟨C, hC, h⟩ := lintegral_cubeExcess_le_min hGm hGL hp₁ hκ₁ hfull₁ hp₂ hκ₂ hfull₂
  refine ⟨C, hC, fun a r hr hr1 ε hε θ hθ0 hθ1 => ?_⟩
  have hmin : 0 ≤ min (ε ^ (-p₁) * r ^ κ₁) (ε ^ (-p₂) * r ^ κ₂) :=
    le_min (mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hr.le _))
      (mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hr.le _))
  calc ∫⁻ ω, cubeExcess (G ω) ε a r ^ θ ∂P ≤ (∫⁻ ω, cubeExcess (G ω) ε a r ∂P) ^ θ :=
        lintegral_rpow_le_rpow_lintegral (aemeasurable_cubeExcess hGm hGL ε a hr) hθ0 hθ1
    _ ≤ ENNReal.ofReal (C * min (ε ^ (-p₁) * r ^ κ₁) (ε ^ (-p₂) * r ^ κ₂)) ^ θ :=
        ENNReal.rpow_le_rpow (h a r hr hr1 ε hε) hθ0.le
    _ = _ := ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC hmin) hθ0.le

/-- `N_ε(C; D^{3C}) ≤ 1 + V_ε(C)`. -/
theorem cubeCount_le_one_add_cubeExcess (D : ContMetric d) (ε : ℝ) (a : Fin d → ℝ) (s : ℝ) :
    (cubeCount D ε a s : ℝ≥0∞) ≤ 1 + cubeExcess D ε a s := by
  rw [cubeExcess, add_comm]
  exact le_tsub_add

/-- **The counts themselves (blueprint A's B-FRAC)**: `E[N_ε(C; G^{3C})^θ] ≤ 1 + (C ε^{-p} r^κ)^θ` for `0 < θ ≤ 1`. -/
theorem lintegral_cubeCount_rpow_le [IsProbabilityMeasure P] (hGm : AEMeasurable G P)
    (hGL : ∀ᵐ ω ∂P, (G ω).IsLength) {p κ : ℝ} (hp : 0 < p) (hκ : (d : ℝ) < κ) (hfull : FullCubeMoment G P p κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 → ∀ ε : ℝ, 0 < ε → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      ∫⁻ ω, (cubeCount (G ω) ε a r : ℝ≥0∞) ^ θ ∂P ≤ 1 + ENNReal.ofReal ((C * ε ^ (-p) * r ^ κ) ^ θ) := by
  obtain ⟨C, hC, h⟩ := lintegral_cubeExcess_rpow_le hGm hGL hp hκ hfull
  refine ⟨C, hC, fun a r hr hr1 ε hε θ hθ0 hθ1 => ?_⟩
  calc ∫⁻ ω, (cubeCount (G ω) ε a r : ℝ≥0∞) ^ θ ∂P ≤ ∫⁻ ω, (1 + cubeExcess (G ω) ε a r ^ θ) ∂P := by
        refine lintegral_mono fun ω => ?_
        calc (cubeCount (G ω) ε a r : ℝ≥0∞) ^ θ ≤ (1 + cubeExcess (G ω) ε a r) ^ θ :=
              ENNReal.rpow_le_rpow (cubeCount_le_one_add_cubeExcess _ _ _ _) hθ0.le
          _ ≤ 1 ^ θ + cubeExcess (G ω) ε a r ^ θ := ENNReal.rpow_add_le_add_rpow _ _ hθ0.le hθ1
          _ = 1 + cubeExcess (G ω) ε a r ^ θ := by rw [ENNReal.one_rpow]
    _ = 1 + ∫⁻ ω, cubeExcess (G ω) ε a r ^ θ ∂P := by
        rw [lintegral_add_left' aemeasurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by gcongr; exact h a r hr hr1 ε hε θ hθ0 hθ1

end Moments

end MinkowskiContent.Scale
