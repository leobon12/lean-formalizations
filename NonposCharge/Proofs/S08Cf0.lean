import NonposCharge.Proofs.S08Cf0Det
import NonposCharge.Proofs.S02IndScale
import NonposCharge.Proofs.S02LipMargins
import NonposCharge.Proofs.S03Env
import NonposCharge.Proofs.S03Inv
import NonposCharge.Proofs.S09CertA

/-!
# Lemma 8.1 (`lem:confine0`): near-minimizers stay inside
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- `A x - c x²/log(x+2)` is bounded above on `[0,∞)`. -/
theorem exists_exponent_bound {c : ℝ} (hc : 0 < c) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, ∀ x : ℝ, 0 ≤ x → A * x + -c * x ^ 2 / Real.log (x + 2) ≤ B := by
  set ε := c / A with hε
  have hε0 : 0 < ε := div_pos hc hA
  set D := max 1 (2 * ε - Real.log ε) with hD
  have hD0 : 0 < D := lt_max_of_lt_left one_pos
  refine ⟨A * D / ε, fun x hx => ?_⟩
  have hlog0 : 0 < Real.log (x + 2) := Real.log_pos (by linarith)
  have hlog : Real.log (x + 2) ≤ ε * x + D := by
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hε0 (by linarith : 0 < x + 2))
    rw [Real.log_mul hε0.ne' (by linarith)] at h1
    have h2 := le_max_right 1 (2 * ε - Real.log ε)
    linarith
  have hden : 0 < ε * x + D := by positivity
  have h1 : c * x ^ 2 / (ε * x + D) ≤ c * x ^ 2 / Real.log (x + 2) := div_le_div_of_nonneg_left (by positivity) hlog0 hlog
  have h2 : A * x - A * D / ε ≤ c * x ^ 2 / (ε * x + D) := by
    rw [le_div_iff₀ hden]
    have e : A * ε = c := by rw [hε]; field_simp
    have : (A * x - A * D / ε) * (ε * x + D) = c * x ^ 2 - A * D ^ 2 / ε := by rw [← e]; field_simp; ring
    rw [this]
    have : 0 ≤ A * D ^ 2 / ε := by positivity
    linarith
  rw [neg_mul, neg_div]
  linarith

/-- The comparison of the numbers at the end of the proof. -/
theorem final_numbers {i : ℕ} (hi : 4 ≤ i) {s t : ℝ} (hs : s + 3 ≤ i) (ht : 0 ≤ t) {a : ℕ} (ha : 6 + 3 * t ≤ a) :
    2 * Real.exp (s / 2) <
      ((2 * (2 : ℝ) ^ (-(i : ℝ))) ^ a)⁻¹ * Real.exp (-(t * i)) / 2 * ((2 : ℝ) ^ (-(i : ℝ)) * Real.exp (-(i : ℝ))) := by
  have hi' : (4 : ℝ) ≤ i := by exact_mod_cast hi
  set L := Real.log 2 with hL
  have hL1 : 0.69 < L := by have := Real.log_two_gt_d9; linarith
  have hL2 : L < 0.7 := by have := Real.log_two_lt_d9; linarith
  have h2 : (2 : ℝ) = Real.exp L := (Real.exp_log two_pos).symm
  have hr : (2 : ℝ) ^ (-(i : ℝ)) = Real.exp (-(i * L)) := by rw [Real.rpow_def_of_pos two_pos]; congr 1; ring
  have e1 : ((2 * (2 : ℝ) ^ (-(i : ℝ))) ^ a)⁻¹ = Real.exp (a * ((i - 1) * L)) := by
    rw [hr]; nth_rw 1 [h2]
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  have e2 : ∀ x : ℝ, x / 2 = x * Real.exp (-L) := fun x => by rw [Real.exp_neg, ← h2]; rfl
  rw [e1, e2 (_ * _), hr]
  nth_rw 1 [h2]
  simp only [← Real.exp_add]
  refine Real.exp_lt_exp.2 ?_
  have h3 : (6 + 3 * t) * ((i - 1) * L) ≤ a * ((i - 1) * L) := mul_le_mul_of_nonneg_right ha (mul_nonneg (by linarith) (by linarith))
  have h4 : 3 / 4 * (i : ℝ) * L ≤ (i - 1) * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h5 : (6 + 3 * t) * (3 / 4 * (i : ℝ) * L) ≤ (6 + 3 * t) * ((i - 1) * L) := mul_le_mul_of_nonneg_left h4 (by linarith)
  have h6 : (i : ℝ) * 0.69 ≤ i * L := mul_le_mul_of_nonneg_left hL1.le (by linarith)
  have h7 : t * (i : ℝ) * 0.69 ≤ t * i * L := mul_le_mul_of_nonneg_left hL1.le (by positivity)
  have h8 : 0 ≤ t * (i : ℝ) := by positivity
  nlinarith

variable [NeZero d] {K : NoiseKernel d}

/-- The defining property of `C''` concerns the law of `H_i` only, so it passes from one universe to every other one. -/
theorem isFloorConst_transfer.{u, v} {Cpp : ℝ} (hC : IsFloorConst.{u} K Cpp) : IsFloorConst.{v} K Cpp := by
  obtain ⟨h0, C, hC0, h⟩ := hC
  refine ⟨h0, C, hC0, fun {Ω} _ {P} S i => ?_⟩
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) K
  have hup : Measurable (ULift.up.{u} : Ω₀ → ULift.{u} Ω₀) := measurable_up
  have hdown : Measurable (ULift.down : ULift.{u} Ω₀ → Ω₀) := measurable_down
  have hW : HigherDimLFPP.IsWhiteNoise (P₀.map (ULift.up.{u} : Ω₀ → ULift.{u} Ω₀)) fun v ω => S₀.W v ω.down := by
    refine ⟨fun f => (S₀.whiteNoise.measurable f).comp hdown, fun {ι} _ f c => ?_⟩
    have hm : Measurable fun ω : ULift.{u} Ω₀ => ∑ i, c i * S₀.W (f i) ω.down :=
      Finset.measurable_sum _ fun i _ => ((S₀.whiteNoise.measurable (f i)).comp hdown).const_mul (c i)
    refine ⟨hm.aemeasurable, ?_⟩
    rw [Measure.map_map hm hup]
    exact (S₀.whiteNoise.hasLaw f c).map_eq
  obtain ⟨S₁, -⟩ := Setup.exists_setup hW K
  have hG : Measurable fun f : C(Space d, ℝ) => ∃ x ∈ obox (0 : Space d) 8, f x < -Cpp * i := by
    refine measurableSet_setOfPred.1 (IsOpen.measurableSet ?_)
    have : {f : C(Space d, ℝ) | ∃ x ∈ obox (0 : Space d) 8, f x < -Cpp * i} = ⋃ x ∈ obox (0 : Space d) 8, {f | f x < -Cpp * i} := by
      ext f; simp
    rw [this]
    exact isOpen_biUnion fun x _ => isOpen_lt (continuous_eval_const x) continuous_const
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hlaw := (S.band_le hi).map_comp_eq_of_measurable (S₁.band_le hi) S.whiteNoise S₁.whiteNoise
    (G := fun f => ∃ x ∈ obox (0 : Space d) 8, f x < -Cpp * i) hG
  have hG0 : Measurable fun ω => ∃ x ∈ obox (0 : Space d) 8, S.H 0 i x ω < -Cpp * i := hG.comp (S.measurable_sharp i)
  have e := congrArg (fun μ => μ {True}) hlaw
  have hG1 : Measurable fun ω => ∃ x ∈ obox (0 : Space d) 8, S₁.H 0 i x ω < -Cpp * i := hG.comp (S₁.measurable_sharp i)
  simp only [Measure.map_apply hG0 (measurableSet_singleton True), Measure.map_apply hG1 (measurableSet_singleton True)] at e
  have hset : ∀ p : Ω → Prop, p ⁻¹' {True} = {ω | p ω} := fun p => by ext; simp
  have hset1 : ∀ p : ULift.{u} Ω₀ → Prop, p ⁻¹' {True} = {ω | p ω} := fun p => by ext; simp
  rw [hset, hset1] at e
  rw [e]
  exact h S₁ i

/-- The escape distance of `H_{i,n}(z + 2^{-i} ·)` has the tail of that of `H_{n-i}`, by scaling. -/
theorem escape_scaled (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {ξ : ℝ} {i n : ℕ} (hin : i ≤ n) (z : Space d) {p : ℝ≥0∞}
    {V : Set (Space d)} {ϱ v : ℝ}
    (h : ∀ S' : Setup K P, P {ω | escape ξ (S'.sharp ((n - i : ℕ) : ℝ≥0) ω) V ϱ < ENNReal.ofReal (Real.exp (-v) * S'.a ξ ((n - i : ℕ) : ℝ≥0))} ≤ p) :
    P {ω | escape ξ (fun u => S.H i n (z + (2 : ℝ) ^ (-(i : ℝ)) • u) ω) V ϱ <
      ENNReal.ofReal (Real.exp (-v) * S.a ξ ((n - i : ℕ) : ℝ≥0))} ≤ p := by
  have hsub : ((n - i : ℕ) : ℝ) = (n : ℝ) - i := by push_cast [hin]; ring
  obtain ⟨S', hS'⟩ := Setup.exists_setup (noise_scaling hd S i z (LinearIsometryEquiv.refl ℝ (Space d))).1 K
  have hae : ∀ᵐ ω ∂P, ∀ u, S.H i n (z + (2 : ℝ) ^ (-(i : ℝ)) • u) ω = S'.H 0 ((n : ℝ) - i) u ω := by
    rcases hin.eq_or_lt with rfl | hlt
    · refine Eventually.of_forall fun ω u => ?_
      rw [S.band_self, sub_self, S'.band_self]
    · have hlt' : (i : ℝ) < n := by exact_mod_cast hlt
      have h1 := isBandVersion_sim S (i : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) hlt'
      have h2 := S'.band 0 ((n : ℝ) - i) (sub_pos.2 hlt')
      rw [sub_self] at h1
      rw [hS'] at h2
      exact h1.ae_eq_forall h2
  refine le_trans (measure_mono_ae ?_) (h S')
  filter_upwards [hae] with ω hω hlt
  change escape ξ _ V ϱ < _ at hlt
  rw [S'.a_eq S]
  convert hlt using 2
  funext u
  rw [hω u, Setup.sharp_apply]
  simp only [← hsub, NNReal.coe_natCast]

/-- One outcome: if the floor of `H_i` and all escape distances of `H_{i,n}` near the lattice points are good, every near-minimizer stays inside. -/
theorem inside_of_good (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Cpp : ℝ} (hC0 : 0 < Cpp) {η : ℝ} (hη : η ∈ Ioc (0 : ℝ) (1 / 200))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {M : MarkData d} (hM : M.Valid) {i : ℕ} (hi : S.sN ξ η M.n + 3 ≤ i) (hin : i ≤ M.n)
    {ω : Ω} (hadd : ∀ x, S.H 0 M.n x ω = S.H 0 i x ω + S.H i M.n x ω) (hfl : ¬ ∃ x ∈ obox (0 : Space d) 8, S.H 0 i x ω < -Cpp * i)
    (hesc : ∀ z ∈ boxF (0 : Zd d) (8 * 2 ^ i), ENNReal.ofReal (Real.exp (-(i : ℝ)) * S.a ξ ((M.n - i : ℕ) : ℝ≥0)) ≤
      escape ξ (fun u => S.H i M.n (latPt ((2 : ℝ) ^ (-(i : ℝ))) z + (2 : ℝ) ^ (-(i : ℝ)) • u) ω) (cbox 0 1) 1) :
    ∀ G ∈ S.nearMin ξ η (expA ξ Cpp) M (S.levels ω) 1, G ⊆ obox (0 : Space d) (8 - (2 : ℝ) ^ (-(i : ℝ))) := by
  rintro G ⟨hG, -, hJ⟩ x hx
  by_contra hxr
  set r : ℝ := (2 : ℝ) ^ (-(i : ℝ)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (Nat.cast_nonneg i))
  have hs1 := S.one_le_sN ξ η M.n
  have hi4 : 4 ≤ i := by
    have : (4 : ℝ) ≤ i := by linarith
    exact_mod_cast this
  have hE := S.envC_pos hξ η M.n
  -- `G` meets the first window
  have hκ := kHat_nonneg S ξ η M
  have hmark : M.w₀.mark (alphaPar K ξ) (S.kHat ξ η M) (S.levels ω) M.n G < S.kHat ξ η M := by
    have h1 : ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * M.w₀.mark (alphaPar K ξ) (S.kHat ξ η M) (S.levels ω) M.n G)) ≤
        ENNReal.ofReal (2 * Real.exp (S.sN ξ η M.n / 2) * S.envC ξ η M.n) := (le_add_self.trans le_self_add).trans hJ
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity), mul_comm (S.envC ξ η M.n)] at h1
    have h2 := le_of_mul_le_mul_right h1 hE
    rw [← Real.exp_log two_pos, ← Real.exp_add, Real.exp_le_exp, Real.exp_log two_pos] at h2
    have h3 := le_mul_of_one_le_left (M.w₀.mark_nonneg (alphaPar K ξ) (S.kHat ξ η M) (S.levels ω) M.n G) hM.one_le
    have h4 := Real.log_two_lt_d9
    have h5 := M.m.cast_nonneg (α := ℝ)
    have h6 : S.kHat ξ η M = M.m + S.sN ξ η M.n + 10 := rfl
    linarith
  obtain ⟨y, hyG, hyw⟩ := exists_mem_win M.w₀ hκ hmark
  have hy3 : ∀ j, |y j| < 3 := fun j => by
    have h1 := hyw j
    have h2 := M.w₀.site_mem j
    have h3 := (mStar_le_iff (by omega) M.m).1 hM.mStar_le
    have h4 : (1 : ℝ) / (64 * d) ≤ 1 / 64 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [PiLp.zero_apply, sub_zero] at h2
    change |y j - M.w₀.center j| < _ at h1
    change |M.w₀.center j| ≤ _ at h2
    have h5 := abs_sub_abs_le_abs_sub (y j) (M.w₀.center j)
    linarith
  have hyx : y ∉ cbox x r := fun h => hxr fun j => by
    have h1 := h j
    have h2 := hy3 j
    rw [abs_sub_comm] at h1
    have h3 := abs_sub_abs_le_abs_sub (x j) (y j)
    rw [PiLp.zero_apply, sub_zero]
    linarith
  -- the lattice point near `x`
  have hx8 := hG.2.1 hx
  obtain ⟨z, hz⟩ := exists_latPt_near hr0 x
  have hzr : x ∈ cbox (latPt r z) r := fun j => (hz j).trans (by linarith)
  have hr2 : r * 2 ^ i = 1 := by rw [hr, Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
  have hzb : z ∈ boxF (0 : Zd d) (8 * 2 ^ i) := by
    rw [mem_boxF]
    intro j
    have h1 := hz j
    have h2 := hx8 j
    rw [PiLp.zero_apply, sub_zero] at h2
    rw [HigherDimLFPP.DGZ.latPt_apply, abs_sub_comm] at h1
    have h3 := abs_sub_abs_le_abs_sub (r * (z j : ℝ)) (x j)
    rw [abs_mul, abs_of_pos hr0] at h3
    have h4 : r * |(z j : ℝ)| < r * (8 * 2 ^ i + 1) := by
      have : r * (8 * 2 ^ i + 1) = 8 + r := by linear_combination 8 * hr2
      linarith
    have h5 := lt_of_mul_lt_mul_left h4 hr0.le
    have h6 : |z j| < 8 * 2 ^ i + 1 := by exact_mod_cast h5
    simp only [Pi.zero_apply, sub_zero]
    push_cast
    omega
  -- the lower bound
  have hc : Continuous fun u => S.H i M.n u ω := S.continuous_H (by exact_mod_cast hin) ω
  have h1 := le_graphLen hξ.le (expA ξ Cpp) (F := S.levels ω M.n) hc (m₀ := -Cpp * i) (fun w hw => by
    push Not at hfl
    change _ ≤ S.H 0 M.n w ω
    rw [hadd]
    linarith [hfl w hw]) hG hr0 hx hxr hyG hyx
  have h2 := (mul_le_mul_right (hesc z hzb) (ENNReal.ofReal r)).trans (mul_escape_le ξ hc hr0 hzr)
  have h3 := (mul_le_mul_right h2 _).trans (h1.trans ((le_self_add.trans le_self_add).trans hJ))
  have ha : S.envC ξ η M.n ≤ S.a ξ ((M.n - i : ℕ) : ℝ≥0) := by
    refine le_trans ?_ ((envC_sub_ge S ξ η hin).trans (envC_le_a S ξ η _))
    refine le_mul_of_one_le_left hE.le (Real.one_le_rpow one_le_two (mul_nonneg ?_ (Nat.cast_nonneg i)))
    have := (parameter_margins hd K hξ hq).2.2.2.2.1
    linarith [hη.2]
  rw [← ENNReal.ofReal_mul hr0.le, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have h4 := final_numbers hi4 hi (mul_pos hξ hC0).le (a := expA ξ Cpp) ((le_of_eq (by ring)).trans (Nat.le_ceil (6 + 3 * ξ * Cpp)))
  rw [← hr, show -(ξ * Cpp * i) = ξ * (-Cpp * i) by ring] at h4
  set A := ((2 * r) ^ expA ξ Cpp)⁻¹ * Real.exp (ξ * (-Cpp * i)) / 2
  have hA : 0 ≤ A := by positivity
  have h5 : A * (r * Real.exp (-(i : ℝ))) * S.envC ξ η M.n ≤ 2 * Real.exp (S.sN ξ η M.n / 2) * S.envC ξ η M.n := by
    refine le_trans ?_ h3
    calc _ = A * r * Real.exp (-(i : ℝ)) * S.envC ξ η M.n := by ring
      _ ≤ A * r * Real.exp (-(i : ℝ)) * S.a ξ ((M.n - i : ℕ) : ℝ≥0) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = _ := by ring
  exact absurd (le_of_mul_le_mul_right h5 hE) (not_le.2 h4)

/-- **Lemma 8.1** (`lem:confine0`). -/
theorem near_minimizers_inside (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {Cpp : ℝ} (hC : IsFloorConst K Cpp) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ η ∈ Ioc (0 : ℝ) (1 / 200), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (S : Setup K P) (M : MarkData d), M.Valid → ∀ i : ℕ, S.sN ξ η M.n + 3 ≤ i → i ≤ M.n →
        P {ω | ¬ ∀ G ∈ S.nearMin ξ η (expA ξ Cpp) M (S.levels ω) 1, G ⊆ obox (0 : Space d) (8 - (2 : ℝ) ^ (-(i : ℝ)))} ≤
          ENNReal.ofReal (C * Real.exp (-c * i)) := by
  obtain ⟨hC0, C₁, hC₁, hfl⟩ := isFloorConst_transfer hC
  obtain ⟨c, C₂, hc, hC₂, htail⟩ := escape_tail hd K hξ (cbox (0 : Space d) 1) 1 (isCompact_cbox 0 1).isBounded one_pos
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨B, hB⟩ := exists_exponent_bound hc (A := d * Real.log 2 + 1) (by have := Real.log_pos one_lt_two; positivity)
  refine ⟨1, 17 ^ d * C₂ * Real.exp B + C₁, one_pos, by positivity, fun η hη {Ω} _ {P} S M hM i hi hin => ?_⟩
  set r : ℝ := (2 : ℝ) ^ (-(i : ℝ))
  set p : ℝ := C₂ * Real.exp (-c * (i : ℝ) ^ 2 / Real.log (i + 2)) with hp
  have hp0 : 0 < p := by positivity
  set bad : Zd d → Set Ω := fun z => {ω | escape ξ (fun u => S.H i M.n (latPt r z + r • u) ω) (cbox 0 1) 1 <
    ENNReal.ofReal (Real.exp (-(i : ℝ)) * S.a ξ ((M.n - i : ℕ) : ℝ≥0))} with hbad
  have hadd := ae_band_add S (r := 0) (s := i) (t := M.n) (Nat.cast_nonneg i) (by exact_mod_cast hin)
  have h1 : P {ω | ¬ ∀ G ∈ S.nearMin ξ η (expA ξ Cpp) M (S.levels ω) 1, G ⊆ obox (0 : Space d) (8 - r)} ≤
      P ((⋃ z ∈ boxF (0 : Zd d) (8 * 2 ^ i), bad z) ∪ {ω | ∃ x ∈ obox (0 : Space d) 8, S.H 0 i x ω < -Cpp * i}) := by
    refine measure_mono_ae ?_
    filter_upwards [hadd] with ω hω hnot
    by_contra hno
    refine hnot (inside_of_good hd hξ hq hC0 hη S hM hi hin hω (fun h => hno (Or.inr h)) fun z hz => ?_)
    by_contra hlt
    exact hno (Or.inl (mem_iUnion₂.2 ⟨z, hz, not_le.1 hlt⟩))
  have h2 : P (⋃ z ∈ boxF (0 : Zd d) (8 * 2 ^ i), bad z) ≤ ENNReal.ofReal ((17 * 2 ^ i) ^ d * p) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal p) fun z _ =>
      escape_scaled hd S hin (latPt r z) fun S' => htail S' _ (i : ℝ) (Nat.cast_nonneg i)).trans ?_)
    rw [card_boxF, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hp0.le)
    have : (2 * (8 * 2 ^ i) + 1) ^ d ≤ (17 * 2 ^ i) ^ d := Nat.pow_le_pow_left (by have := Nat.one_le_two_pow (n := i); omega) d
    exact_mod_cast this
  refine h1.trans ((measure_union_le _ _).trans ((add_le_add h2 (hfl S i)).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : ((2 : ℝ) ^ i) ^ d * Real.exp (-c * (i : ℝ) ^ 2 / Real.log (i + 2)) ≤ Real.exp B * Real.exp (-(i : ℝ)) := by
    have e : ((2 : ℝ) ^ i) ^ d = Real.exp (d * Real.log 2 * i) := by
      rw [← pow_mul, ← Real.exp_log (pow_pos two_pos (i * d)), Real.log_pow]; congr 1; push_cast; ring
    rw [e, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := hB i (Nat.cast_nonneg i)
    linarith
  rw [show (-1 : ℝ) * i = -(i : ℝ) by ring, add_mul, mul_pow, hp]
  refine add_le_add ?_ le_rfl
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 17 ^ d * C₂)
  refine (le_of_eq ?_).trans (h4.trans (le_of_eq ?_)) <;> ring

end NonposCharge.Proofs
