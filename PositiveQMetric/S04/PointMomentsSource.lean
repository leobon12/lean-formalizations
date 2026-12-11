import PositiveQMetric.S04.MacroscopicChain
import PositiveQMetric.S04.PointMoments
import PositiveQMetric.S04.B_17Arithmetic
import PositiveQMetric.S03.SourceProbability

/-!
# SV-04.14 and SV-04.15: random good depth and point moments, (4.10)

Lemma 4.5, (4.10), paper pp. 21–22, source text lines 1113–1172, in the
stationary convolution model of §3 (fields `H` sharp, `X` convolution, `F` fine,
with §3's three field inputs). This file contains the auxiliary estimates:

* `exists_pow_growth_of_limsup`: limsup upper growth `b_m ≤ C_δ 2^{(γ_p+δ)m}`;
* `firstGoodDepth_gaussian_tail`: the selected depth `M_n` (first good depth of
  §3's events, sentinel `n+1`) has a Gaussian tail uniform in the cutoff;
* `fallback_distance_le`: the deterministic route bound used when no good depth
  below the cutoff exists;
* `ENNReal.add_rpow_le_two_rpow`: `(a+b)^p ≤ 2^p (a^p+b^p)` for every `p > 0`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ (lsph SmallClusters)
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- Upper growth from a finite limsup: `b_m ≤ C 2^{(γ+δ)m}` for every `m`. -/
theorem exists_pow_growth_of_limsup {b : ℕ → ℝ} (hb : ∀ m, 0 < b m)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun m : ℕ => Real.log (b m) / Real.log 2 / m))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, b m ≤ C * (2 : ℝ) ^ ((limsup (fun m : ℕ =>
      Real.log (b m) / Real.log 2 / m) atTop + δ) * m) := by
  set γ := limsup (fun m : ℕ => Real.log (b m) / Real.log 2 / m) atTop
  have hev : ∀ᶠ m : ℕ in atTop, Real.log (b m) / Real.log 2 / m < γ + δ :=
    eventually_lt_of_limsup_lt (by linarith) hbdd
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let C : ℝ := 1 + ∑ m ∈ Finset.range (N + 1), b m / (2 : ℝ) ^ ((γ + δ) * m)
  have hterm : ∀ m, 0 ≤ b m / (2 : ℝ) ^ ((γ + δ) * m) := fun m =>
    div_nonneg (hb m).le (by positivity)
  have hC : 0 < C := by
    dsimp [C]; have := Finset.sum_nonneg fun m (_ : m ∈ Finset.range (N + 1)) => hterm m
    linarith
  refine ⟨C, hC, fun m => ?_⟩
  have hpow : 0 < (2 : ℝ) ^ ((γ + δ) * m) := by positivity
  by_cases hm : m ≤ N
  · have h1 : b m / (2 : ℝ) ^ ((γ + δ) * m) ≤ C := by
      dsimp [C]
      have := Finset.single_le_sum (fun j (_ : j ∈ Finset.range (N + 1)) => hterm j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
      linarith
    rwa [div_le_iff₀ hpow] at h1
  · push Not at hm
    have hm1 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have h := hN m (by omega)
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog : Real.log (b m) < (γ + δ) * m * Real.log 2 := by
      rw [div_div, div_lt_iff₀ (by positivity)] at h
      linarith
    have hlt : b m < (2 : ℝ) ^ ((γ + δ) * m) := by
      rw [← Real.exp_log (hb m), Real.rpow_def_of_pos two_pos]
      exact Real.exp_lt_exp.mpr (by linarith)
    have h1 : (1 : ℝ) ≤ C := by
      dsimp [C]; have := Finset.sum_nonneg fun m (_ : m ∈ Finset.range (N + 1)) => hterm m
      linarith
    nlinarith

/-- `(a+b)^p ≤ 2^p (a^p+b^p)` in `ℝ≥0∞`, for every `p > 0`. -/
theorem ENNReal.add_rpow_le_two_rpow (a b : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  rcases le_total p 1 with hp1 | hp1
  · have h := ENNReal.rpow_add_le_add_rpow a b hp.le hp1
    have h2 : (1 : ℝ≥0∞) ≤ 2 ^ p := ENNReal.one_le_rpow (by norm_num) hp
    calc (a + b) ^ p ≤ a ^ p + b ^ p := h
      _ = 1 * (a ^ p + b ^ p) := (one_mul _).symm
      _ ≤ 2 ^ p * (a ^ p + b ^ p) := by gcongr
  · have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b hp1
    have h2 : (2 : ℝ≥0∞) ^ (p - 1) ≤ 2 ^ p :=
      ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := h
      _ ≤ 2 ^ p * (a ^ p + b ^ p) := by gcongr

/-- The lintegral form of the previous inequality. -/
theorem lintegral_add_rpow_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f P) (hg : AEMeasurable g P) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, (f ω + g ω) ^ p ∂P ≤ 2 ^ p * (∫⁻ ω, f ω ^ p ∂P + ∫⁻ ω, g ω ^ p ∂P) := by
  calc ∫⁻ ω, (f ω + g ω) ^ p ∂P ≤ ∫⁻ ω, 2 ^ p * (f ω ^ p + g ω ^ p) ∂P :=
        lintegral_mono fun ω => ENNReal.add_rpow_le_two_rpow _ _ hp
    _ = 2 ^ p * ∫⁻ ω, (f ω ^ p + g ω ^ p) ∂P := lintegral_const_mul' _ _ (by
        exact ENNReal.rpow_ne_top_of_nonneg hp.le (by norm_num))
    _ = 2 ^ p * (∫⁻ ω, f ω ^ p ∂P + ∫⁻ ω, g ω ^ p ∂P) := by
        rw [lintegral_add_left' (hf.pow_const p)]

/-- The fallback route: for a geometry with preconnected open route region, the
distance is at most the fixed Euclidean route length times the field supremum. -/
theorem fallback_distance_le {d : ℕ} (G : BufferedPointGeometry d) (hGc : IsPreconnected G.V)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (φ : C(Space d, ℝ)) :
    weightedDistanceIn ξ φ G.U G.x G.y ≤ ENNReal.ofReal
      (Real.exp (ξ * ⨆ z : Osc.box (0 : Space d) G.R, φ z) *
        lfppDistOn ξ (fun _ => (0 : ℝ)) G.U G.x G.y) := by
  have hVU : G.V ⊆ G.U := fun w hw => G.buffer w hw (fun i => by simp [G.β_pos.le])
  have hj : PcwJoined G.U G.x G.y :=
    (HigherDimLQGMetric.DGZ.pcwJoined_of_isPreconnected G.isOpen_V hGc G.x_mem_V
      G.y_mem_V).mono hVU
  rw [weightedDistanceIn_eq_ofReal ξ φ.continuous hj]
  apply ENNReal.ofReal_le_ofReal
  haveI : CompactSpace (Osc.box (0 : Space d) G.R) :=
    isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box 0 _)
  have hbdd : BddAbove (range fun z : Osc.box (0 : Space d) G.R => φ z) :=
    (isCompact_range (φ.continuous.comp continuous_subtype_val)).bddAbove
  apply lfppDistOn_le_mul_of_exp_le φ.continuous continuous_const (Real.exp_pos _).le
  intro z hz
  rw [mul_zero, Real.exp_zero, mul_one]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hξ
  exact le_ciSup hbdd ⟨z, G.U_sub hz⟩

/-- The (3.4) series is Gaussian in its starting index. -/
theorem mesh_series_gaussian (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      (∑' m : ℕ, if N ≤ m then (2 : ℝ) ^ (d * m) * Real.exp (-c * (1 + (m : ℝ)) ^ 2) else 0) ≤
        C * Real.exp (-(c / 2) * (N : ℝ) ^ 2) := by
  let a : ℝ := d * Real.log 2
  let A₀ : ℝ := (a + 1) ^ 2 / (2 * c)
  let g : ℕ → ℝ := fun m => Real.exp (A₀ - (m : ℝ))
  have hg : Summable g := by
    have := (Real.summable_exp_neg_nat).mul_left (Real.exp A₀)
    refine this.congr (fun m => ?_)
    dsimp [g]; rw [← Real.exp_add]; ring_nf
  have hg0 : 0 ≤ ∑' m, g m := tsum_nonneg fun m => (Real.exp_pos _).le
  refine ⟨(∑' m, g m) + 1, by linarith, fun N => ?_⟩
  have hterm : ∀ m : ℕ, (if N ≤ m then (2 : ℝ) ^ (d * m) * Real.exp (-c * (1 + (m : ℝ)) ^ 2)
      else 0) ≤ Real.exp (-(c / 2) * (N : ℝ) ^ 2) * g m := by
    intro m
    split_ifs with hm
    · have h2 : (2 : ℝ) ^ (d * m) = Real.exp (a * m) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
        congr 1; dsimp [a]; push_cast; ring
      rw [h2, ← Real.exp_add]
      dsimp only [g]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hmN : (N : ℝ) ≤ m := by exact_mod_cast hm
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hsq : 0 ≤ ((a + 1) - c * (m : ℝ)) ^ 2 / (2 * c) := by positivity
      have hid : ((a + 1) - c * (m : ℝ)) ^ 2 / (2 * c) =
          A₀ - (a + 1) * m + c / 2 * (m : ℝ) ^ 2 := by
        dsimp [A₀]; field_simp; ring
      nlinarith [mul_le_mul hmN hmN hN0 (by linarith)]
    · positivity
  have hsum : Summable (fun m : ℕ => Real.exp (-(c / 2) * (N : ℝ) ^ 2) * g m) := hg.mul_left _
  have hs : Summable (fun m : ℕ => if N ≤ m then (2 : ℝ) ^ (d * m) *
      Real.exp (-c * (1 + (m : ℝ)) ^ 2) else 0) :=
    hsum.of_nonneg_of_le (fun m => by split_ifs <;> positivity) hterm
  calc _ ≤ ∑' m : ℕ, Real.exp (-(c / 2) * (N : ℝ) ^ 2) * g m := hs.tsum_le_tsum hterm hsum
    _ = Real.exp (-(c / 2) * (N : ℝ) ^ 2) * ∑' m, g m := tsum_mul_left
    _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- A Gaussian bound in `j` dominates the `j²/log(j+2)` bound, up to constants,
including finitely many trivial initial values. -/
theorem gaussian_le_goodDepth_weight {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (J : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ j : ℕ,
      (if j ≤ J then (1 : ℝ) else C * Real.exp (-(c / 2) * ((j : ℝ) - 2) ^ 2)) ≤
        C₀ * Real.exp (-(c / 8) * (j : ℝ) ^ 2 / Real.log ((j : ℝ) + 2)) := by
  let K : ℕ := J + 4
  set E := Real.exp ((c / 8) * (K : ℝ) ^ 2 / Real.log 2) with hEdef
  have hE1 : 1 ≤ E := Real.one_le_exp (by have := Real.log_pos one_lt_two; positivity)
  refine ⟨(1 + C) * E + 1, by positivity, fun j => ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogj : Real.log 2 ≤ Real.log ((j : ℝ) + 2) :=
    Real.log_le_log two_pos (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
  have hlogpos : 0 < Real.log ((j : ℝ) + 2) := hl2.trans_le hlogj
  set e := Real.exp (-(c / 8) * (j : ℝ) ^ 2 / Real.log ((j : ℝ) + 2)) with hedef
  have hbase : 0 < e := Real.exp_pos _
  by_cases hjK : j < K
  · have hjr : (j : ℝ) ≤ K := by exact_mod_cast hjK.le
    have hq : (c / 8) * (j : ℝ) ^ 2 / Real.log ((j : ℝ) + 2) ≤
        (c / 8) * (K : ℝ) ^ 2 / Real.log 2 := by
      apply div_le_div₀ (by positivity) _ hl2 hlogj
      gcongr
    have h1 : 1 ≤ E * e := by
      rw [hEdef, hedef, ← Real.exp_add]
      apply Real.one_le_exp
      rw [neg_mul, neg_div]; linarith
    have hval : (if j ≤ J then (1 : ℝ) else C * Real.exp (-(c / 2) * ((j : ℝ) - 2) ^ 2)) ≤
        1 + C := by
      split_ifs
      · linarith
      · have : Real.exp (-(c / 2) * ((j : ℝ) - 2) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((j : ℝ) - 2)])
        nlinarith
    calc _ ≤ 1 + C := hval
      _ ≤ (1 + C) * (E * e) := le_mul_of_one_le_right (by linarith) h1
      _ = ((1 + C) * E) * e := by ring
      _ ≤ ((1 + C) * E + 1) * e := by nlinarith
  · push Not at hjK
    have hjJ : ¬ j ≤ J := by omega
    simp only [hjJ, if_false]
    have hj4 : (4 : ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
    have hlog1 : 1 ≤ Real.log ((j : ℝ) + 2) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have := Real.exp_one_lt_d9; linarith
    have hexp : Real.exp (-(c / 2) * ((j : ℝ) - 2) ^ 2) ≤ e := by
      rw [hedef]
      apply Real.exp_le_exp.mpr
      have h1 : (j : ℝ) ^ 2 / Real.log ((j : ℝ) + 2) ≤ (j : ℝ) ^ 2 :=
        div_le_self (by positivity) hlog1
      have h2 : (j : ℝ) ^ 2 / 4 ≤ ((j : ℝ) - 2) ^ 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c / 8 by positivity)
      have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ c / 2 by positivity)
      have he : -(c / 8) * (j : ℝ) ^ 2 / Real.log ((j : ℝ) + 2) =
          -(c / 8 * ((j : ℝ) ^ 2 / Real.log ((j : ℝ) + 2))) := by ring
      rw [he]
      nlinarith
    have hCle : C ≤ (1 + C) * E + 1 := by nlinarith
    calc C * Real.exp (-(c / 2) * ((j : ℝ) - 2) ^ 2) ≤ C * e :=
          mul_le_mul_of_nonneg_left hexp hC
      _ ≤ ((1 + C) * E + 1) * e := mul_le_mul_of_nonneg_right hCle hbase.le

theorem rscale_eq_rpow (j : ℕ) : rscale j = (2 : ℝ) ^ (-(j : ℝ)) := by
  rw [rscale, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]

/-- Normalized edge coefficient: `2⁻ʲ b_{n-j} ≤ C_b 2^{(κ-1)n} 2^{-κ j}`. -/
theorem rscale_mul_quantile_le {b : ℕ → ℝ} {Cb κ : ℝ}
    (hgrowth : ∀ m : ℕ, b m ≤ Cb * (2 : ℝ) ^ ((κ - 1) * m)) {j n : ℕ} (hjn : j ≤ n) :
    rscale j * b (n - j) ≤ Cb * (2 : ℝ) ^ ((κ - 1) * n) * (2 : ℝ) ^ (-(κ * j)) := by
  have h := hgrowth (n - j)
  have hr := rscale_pos j
  calc rscale j * b (n - j) ≤ rscale j * (Cb * (2 : ℝ) ^ ((κ - 1) * ((n - j : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left h hr.le
    _ = Cb * ((2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ ((κ - 1) * ((n - j : ℕ) : ℝ))) := by
        rw [rscale_eq_rpow]; ring
    _ = Cb * (2 : ℝ) ^ ((κ - 1) * n) * (2 : ℝ) ^ (-(κ * j)) := by
        rw [← Real.rpow_add two_pos, mul_assoc, ← Real.rpow_add two_pos, Nat.cast_sub hjn]
        congr 2; ring

/-- The normalized endpoint series of SV-04.15 at a center `x`. -/
def endpointSeries {d : ℕ} {Ω : Type*} (H : ℝ≥0 → Ω → C(Space d, ℝ)) (ξ κ A : ℝ)
    (x : Space d) (ω : Ω) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal ((1 + (k : ℝ)) ^ (2 * d) * (2 : ℝ) ^ (-(κ * k))) *
    ENNReal.ofReal (Real.exp (ξ * ⨆ z : Osc.box x (A * (1 + (k : ℝ)) ^ 2 * rscale k), H k ω z))

/-- The normalized terminal term of SV-04.15 at a center `x`. -/
def terminalTerm {d : ℕ} {Ω : Type*} (X : ℝ≥0 → Ω → C(Space d, ℝ)) (ξ κ A : ℝ)
    (x : Space d) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + (n : ℝ)) ^ (2 * d) * (2 : ℝ) ^ (-(κ * n))) *
    ENNReal.ofReal (Real.exp (ξ * ⨆ z : Osc.box x (A * (1 + (n : ℝ)) ^ 2 * rscale n), X n ω z))

/-- The selected starting-core variable `Z_j` of SV-04.14. -/
def coreVariable {d : ℕ} {Ω : Type*} (H : ℝ≥0 → Ω → C(Space d, ℝ)) (ξ c R : ℝ) (j : ℕ)
    (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (c * ((j : ℝ) + 1) + ξ * ⨆ z : Osc.box (0 : Space d) R, H j ω z))

theorem sSup_image_cbox_le_iSup {d : ℕ} (f : C(Space d, ℝ)) {R : ℝ} (hR : 0 ≤ R) :
    sSup (f '' cbox (0 : Space d) R) ≤ ⨆ z : Osc.box (0 : Space d) R, f z := by
  haveI : CompactSpace (Osc.box (0 : Space d) R) :=
    isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box 0 _)
  have hbdd : BddAbove (range fun z : Osc.box (0 : Space d) R => f z) :=
    (isCompact_range (f.continuous.comp continuous_subtype_val)).bddAbove
  apply csSup_le ((Set.nonempty_of_mem (show (0 : Space d) ∈ cbox 0 R from
    fun i => by simp [hR])).image f)
  rintro _ ⟨z, hz, rfl⟩
  exact le_ciSup hbdd ⟨z, hz⟩

/-- SV-04.14/15, the normalized pointwise bound on the good event from level `r`. -/
theorem normalized_chain_bound {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Mollifier d)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (F : CutoffPair → Ω → C(Space d, ℝ))
    (hX : ∀ t, Measurable (X t)) {ξ q : ℝ} (hξ : 0 < ξ) (hq0 : 0 < q) (hq1 : q < 1)
    {Rρ : ℝ} (hRρ : 0 ≤ Rρ) (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (G : BufferedPointGeometry d) {Cb κ : ℝ} (hCb : 0 < Cb) (hκ : 0 < κ)
    (hgrowth : ∀ m : ℕ, pointQuantile P (fun k => X k) ξ q m ≤ Cb * (2 : ℝ) ^ ((κ - 1) * m))
    {r n : ℕ} (hrn : r < n) {ω : Ω}
    (hω : ω ∈ sourceGoodMeshEvent P ρ H X F ξ q (cbox 0 G.R) r n)
    (hfit : cbox G.x (4 * (1 + (r : ℝ)) ^ 2 * rscale r) ⊆ G.V ∧
      cbox G.y (4 * (1 + (r : ℝ)) ^ 2 * rscale r) ⊆ G.V ∧
      (∀ w ∈ G.V, obox w ((((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 4) * rscale r) ⊆ G.U) ∧
      (∀ j, r ≤ j → tube (rawTubeConstant Rρ) j {G.x} ⊆ G.U ∩ cbox 0 G.R ∧
        tube (rawTubeConstant Rρ) j {G.y} ⊆ G.U ∩ cbox 0 G.R) ∧
      (∀ n, edgeMollifierBuffer ρ n G.U ⊆ cbox 0 (G.R + Rρ))) :
    weightedDistanceIn ξ (X n ω) G.U G.x G.y ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((κ - 1) * n)) *
        (ENNReal.ofReal ((2 * G.R + 11) ^ d * Cb) *
            coreVariable H ξ (d * Real.log 4) (G.R + Rρ) r ω +
          ENNReal.ofReal ((47 : ℝ) ^ d * Cb) *
            (endpointSeries H ξ κ (rawTubeConstant Rρ) G.x ω +
              endpointSeries H ξ κ (rawTubeConstant Rρ) G.y ω) +
          ENNReal.ofReal (15 * Real.sqrt d) *
            (terminalTerm X ξ κ (rawTubeConstant Rρ) G.x n ω +
              terminalTerm X ξ κ (rawTubeConstant Rρ) G.y n ω)) := by
  obtain ⟨hxV, hyV, hbuf, htube, hmoll⟩ := hfit
  set A := rawTubeConstant Rρ with hAdef
  have hA : 0 ≤ A := by rw [hAdef]; unfold rawTubeConstant; linarith
  set b := pointQuantile P (fun k => X k) ξ q with hbdef
  have hb : ∀ k, 0 < b k := point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1
  have hfitx : ∀ j ∈ Finset.Icc r n, tube A j {G.x} ⊆ G.U ∩ cbox 0 G.R :=
    fun j hj => (htube j (Finset.mem_Icc.mp hj).1).1
  have hfity : ∀ j ∈ Finset.Icc r n, tube A j {G.y} ⊆ G.U ∩ cbox 0 G.R :=
    fun j hj => (htube j (Finset.mem_Icc.mp hj).1).2
  have hbound := macroscopic_chain_bound hd P ρ H X F hX hξ hq0 hq1 hRρ hρ
    (Wplus := cbox 0 G.R) (zplus := 0) (Rplus := G.R) le_rfl hrn hω
    (V := G.V) (U := G.U) (T := cbox 0 (G.R + Rρ)) (R := G.R) G.isOpen_V G.V_sub G.joined
    hxV hyV hbuf G.U_sub (HigherDimLQGMetric.DGZ.isCompact_cbox 0 _) (hmoll n) hfitx hfity
  set sn : ℝ := (2 : ℝ) ^ ((κ - 1) * n) with hsn
  have hsn0 : 0 < sn := by positivity
  -- core
  set cnt : ℝ := (((2 * ⌈G.R / rscale r + ((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 2⌉₊ + 1) ^ d : ℕ) : ℝ)
  have hcnt : cnt ≤ (2 * G.R + 11) ^ d * Real.exp (d * Real.log 4 * r) := by
    have h := macroscopic_good_core_count_le G.R_pos.le 2 d r
    have h4 : (4 : ℝ) ^ (d * r) = Real.exp (d * Real.log 4 * r) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf
    rw [h4] at h
    convert h using 2; push_cast; ring
  have hsup : sSup ((H r ω) '' cbox 0 (G.R + Rρ)) ≤
      ⨆ z : Osc.box (0 : Space d) (G.R + Rρ), H r ω z :=
    sSup_image_cbox_le_iSup (H r ω) (by linarith [G.R_pos])
  have hcoef : rscale r * b (n - r) ≤ Cb * sn :=
    (rscale_mul_quantile_le hgrowth hrn.le).trans (by
      have : (2 : ℝ) ^ (-(κ * r)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
          have := Nat.cast_nonneg (α := ℝ) r; nlinarith)
      have h0 : 0 ≤ Cb * sn := by positivity
      calc Cb * sn * (2 : ℝ) ^ (-(κ * r)) ≤ Cb * sn * 1 := mul_le_mul_of_nonneg_left this h0
        _ = Cb * sn := mul_one _)
  set core := cnt * Real.exp (ξ * sSup ((H r ω) '' cbox 0 (G.R + Rρ))) * (rscale r * b (n - r))
  set Zr := Real.exp (d * Real.log 4 * ((r : ℝ) + 1) + ξ * ⨆ z : Osc.box (0 : Space d) (G.R + Rρ), H r ω z)
  have hcore : core ≤ sn * ((2 * G.R + 11) ^ d * Cb * Zr) := by
    have h1 : Real.exp (ξ * sSup ((H r ω) '' cbox 0 (G.R + Rρ))) ≤
        Real.exp (ξ * ⨆ z : Osc.box (0 : Space d) (G.R + Rρ), H r ω z) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsup hξ.le)
    have h2 : Real.exp (d * Real.log 4 * r) * Real.exp (ξ * ⨆ z : Osc.box (0 : Space d) (G.R + Rρ),
        H r ω z) ≤ Zr := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : 0 ≤ (d : ℝ) * Real.log 4 := by positivity
      nlinarith
    have hcnt0 : 0 ≤ cnt := by positivity
    have hR11 : 0 ≤ (2 * G.R + 11) ^ d := by have := G.R_pos; positivity
    calc core ≤ ((2 * G.R + 11) ^ d * Real.exp (d * Real.log 4 * r)) *
          Real.exp (ξ * ⨆ z : Osc.box (0 : Space d) (G.R + Rρ), H r ω z) * (Cb * sn) := by
          apply mul_le_mul (mul_le_mul hcnt h1 (Real.exp_pos _).le (by positivity)) hcoef
            (mul_nonneg (rscale_pos r).le (hb _).le) (by positivity)
      _ = sn * ((2 * G.R + 11) ^ d * Cb * (Real.exp (d * Real.log 4 * r) *
          Real.exp (ξ * ⨆ z : Osc.box (0 : Space d) (G.R + Rρ), H r ω z))) := by ring
      _ ≤ sn * ((2 * G.R + 11) ^ d * Cb * Zr) := by gcongr
  -- chains
  let g : ℕ → ℝ := fun j => (1 + (j : ℝ)) ^ (2 * d) * (2 : ℝ) ^ (-(κ * j))
  let Ex : ℕ → ℝ := fun j => Real.exp (ξ * ⨆ z : Osc.box G.x (A * (1 + (j : ℝ)) ^ 2 * rscale j),
    H j ω z)
  let Ey : ℕ → ℝ := fun j => Real.exp (ξ * ⨆ z : Osc.box G.y (A * (1 + (j : ℝ)) ^ 2 * rscale j),
    H j ω z)
  have hg0 : ∀ j, 0 ≤ g j := fun j => by positivity
  set chain := (47 : ℝ) ^ d * ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
      (Real.exp (ξ * tubeSup (H j ω) A j {G.x}) + Real.exp (ξ * tubeSup (H j ω) A j {G.y}))
  have hchain : chain ≤ sn * ((47 : ℝ) ^ d * Cb * ∑ j ∈ Finset.Ico r n, (g j * Ex j + g j * Ey j)) := by
    have hterm : ∀ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
        (Real.exp (ξ * tubeSup (H j ω) A j {G.x}) + Real.exp (ξ * tubeSup (H j ω) A j {G.y})) ≤
        Cb * sn * (g j * Ex j + g j * Ey j) := by
      intro j hj
      have hjn : j ≤ n := (Finset.mem_Ico.mp hj).2.le
      have hc := rscale_mul_quantile_le hgrowth hjn
      have hex : Real.exp (ξ * tubeSup (H j ω) A j {G.x}) ≤ Ex j :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (tubeSup_singleton_le _ hA j G.x) hξ.le)
      have hey : Real.exp (ξ * tubeSup (H j ω) A j {G.y}) ≤ Ey j :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (tubeSup_singleton_le _ hA j G.y) hξ.le)
      have hp0 : 0 ≤ (1 + (j : ℝ)) ^ (2 * d) := by positivity
      calc (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
            (Real.exp (ξ * tubeSup (H j ω) A j {G.x}) + Real.exp (ξ * tubeSup (H j ω) A j {G.y}))
          = (1 + (j : ℝ)) ^ (2 * d) * (rscale j * b (n - j)) *
            (Real.exp (ξ * tubeSup (H j ω) A j {G.x}) + Real.exp (ξ * tubeSup (H j ω) A j {G.y})) := by
            ring
        _ ≤ (1 + (j : ℝ)) ^ (2 * d) * (Cb * sn * (2 : ℝ) ^ (-(κ * j))) * (Ex j + Ey j) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hc hp0) (add_le_add hex hey)
              (by positivity) (by positivity)
        _ = Cb * sn * (g j * Ex j + g j * Ey j) := by simp only [g]; ring
    calc chain ≤ (47 : ℝ) ^ d * ∑ j ∈ Finset.Ico r n, Cb * sn * (g j * Ex j + g j * Ey j) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = sn * ((47 : ℝ) ^ d * Cb * ∑ j ∈ Finset.Ico r n, (g j * Ex j + g j * Ey j)) := by
          rw [← Finset.mul_sum]; ring
  have hseries : ENNReal.ofReal (∑ j ∈ Finset.Ico r n, (g j * Ex j + g j * Ey j)) ≤
      endpointSeries H ξ κ A G.x ω + endpointSeries H ξ κ A G.y ω := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    have hsplit : ∀ j, ENNReal.ofReal (g j * Ex j + g j * Ey j) =
        ENNReal.ofReal (g j) * ENNReal.ofReal (Ex j) + ENNReal.ofReal (g j) * ENNReal.ofReal (Ey j) := by
      intro j
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (hg0 j), ENNReal.ofReal_mul (hg0 j)]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    exact add_le_add (ENNReal.sum_le_tsum _) (ENNReal.sum_le_tsum _)
  -- terminal
  set term := 15 * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
      (Real.exp (ξ * tubeSup (X n ω) A n {G.x}) + Real.exp (ξ * tubeSup (X n ω) A n {G.y}))
  let Tx' : ℝ := Real.exp (ξ * ⨆ z : Osc.box G.x (A * (1 + (n : ℝ)) ^ 2 * rscale n), X n ω z)
  let Ty' : ℝ := Real.exp (ξ * ⨆ z : Osc.box G.y (A * (1 + (n : ℝ)) ^ 2 * rscale n), X n ω z)
  have hterm : term ≤ sn * (15 * Real.sqrt d * (g n * Tx' + g n * Ty')) := by
    have hrs : rscale n = sn * (2 : ℝ) ^ (-(κ * n)) := by
      rw [rscale_eq_rpow, hsn, ← Real.rpow_add two_pos]; congr 1; ring
    have hex : Real.exp (ξ * tubeSup (X n ω) A n {G.x}) ≤ Tx' :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (tubeSup_singleton_le _ hA n G.x) hξ.le)
    have hey : Real.exp (ξ * tubeSup (X n ω) A n {G.y}) ≤ Ty' :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (tubeSup_singleton_le _ hA n G.y) hξ.le)
    calc term = 15 * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * (sn * (2 : ℝ) ^ (-(κ * n))) *
          (Real.exp (ξ * tubeSup (X n ω) A n {G.x}) + Real.exp (ξ * tubeSup (X n ω) A n {G.y})) := by
          rw [← hrs]
      _ ≤ 15 * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * (sn * (2 : ℝ) ^ (-(κ * n))) * (Tx' + Ty') := by
          gcongr
      _ = sn * (15 * Real.sqrt d * (g n * Tx' + g n * Ty')) := by simp only [g]; ring
  -- assemble
  have hcore0 : 0 ≤ core := by
    have := rscale_pos r; have := hb (n - r); positivity
  have hchain0 : 0 ≤ chain := by
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg; intro j _
    have := rscale_pos j; have := hb (n - j); positivity
  have hterm0 : 0 ≤ term := by have := rscale_pos n; positivity
  refine hbound.trans ?_
  rw [ENNReal.ofReal_add (add_nonneg hcore0 hchain0) hterm0, ENNReal.ofReal_add hcore0 hchain0]
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine (ENNReal.ofReal_le_ofReal hcore).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hsn0.le, ENNReal.ofReal_mul (by have := G.R_pos; positivity)]
    rfl
  · refine (ENNReal.ofReal_le_ofReal hchain).trans ?_
    rw [ENNReal.ofReal_mul hsn0.le, ENNReal.ofReal_mul (by positivity)]
    gcongr
  · refine (ENNReal.ofReal_le_ofReal hterm).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hsn0.le, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (hg0 n), ENNReal.ofReal_mul (hg0 n)]
    rfl

end PositiveQMetric

#print axioms PositiveQMetric.exists_pow_growth_of_limsup
#print axioms PositiveQMetric.fallback_distance_le
