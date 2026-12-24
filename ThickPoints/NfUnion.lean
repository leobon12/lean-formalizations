import ThickPoints.NfCentre
import ThickPoints.NaMain
import ThickPoints.NbMain
import ThickPoints.MeField

/-!
# Step F9b, part 4: all points at the scale `2^{-n}`

`band_osc`: the oscillation of `H_n` on a cube of side of order `2^{-n}` (F1 and F7). **`union_tail`**: outside a set of probability `C 2^{-n}`, `|⟨h, s^{-j} φ((· - x)/s)⟩ + W(V_θ) - H_n(y)| ≤ L √(n+1)` for all `x` in a box,
`s ∈ [c₀ 2^{-n}, C₀ 2^{-n}]`, `|ι x - y| ≤ C₀ 2^{-n}`: three Gaussian tails for each cell of level `n` (oscillation of the field, the centre, oscillation of the band).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric hiding Test
open HigherDimLQGMetric (DistRd affineComp)
open HigherDimLFPP.DGZ (cbox)
open ThickPoints.Va
open NonposCharge.Proofs (supD)
open StrongConfluence (PinDensity)
open StrongConfluence.Nrm (rho0 avg)
open scoped ENNReal NNReal

namespace ThickPoints.Nf

variable {d j : ℕ} {K : Space d → ℝ}

theorem band_osc (hK : IsBandKernel K) {B : ℝ} (hB : 0 < B) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ}, RT1.Model K P W H →
    ∀ (n : ℕ) (z : Space d) (u : ℝ), 0 ≤ u → P {ω | ∃ y ∈ RT1.cubeAt z (B * (2 : ℝ)⁻¹ ^ n), C * (1 + u) < |H n y ω - H n z ω|} ≤ ENNReal.ofReal (Real.exp (-u ^ 2)) := by
  obtain ⟨ν, C, hν, -, hC, h, -⟩ := Nb.covariance_estimates hK
  set A := √(C * B ^ (2 * ν)) with hA
  have hc := Na.cubeC_pos d ν
  refine ⟨Na.cubeC d ν * A + 1, by positivity, fun {Ω _ P W H} hm n z u hu => ?_⟩
  have hr : (0 : ℝ) < 2⁻¹ ^ n := by positivity
  have hb := hm.bands n
  refine (measure_mono ?_).trans (Na.cube_tail (X := H n) (A := A) hν (HigherDimLFPP.IsBandVersion.isGaussianProcess hb hm.noise) (HigherDimLFPP.IsBandVersion.integral_eq_zero hb hm.noise)
    (z := z) (mul_pos hB hr) (Real.sqrt_nonneg _) (Eventually.of_forall fun ω => (hb.continuous ω).continuousOn) (fun x _ y _ => ?_) hu)
  · rintro ω ⟨y, hy, hlt⟩
    exact ⟨y, hy, lt_of_le_of_lt (by nlinarith) hlt⟩
  · refine ((h P W hm.noise 0 n (H n) (Nat.cast_nonneg n) hb x y).1).trans_eq ?_
    rw [hA, Real.sq_sqrt (by positivity), Real.rpow_natCast, mul_assoc, ← Real.mul_rpow hB.le (by positivity)]
    congr 2
    rw [inv_pow]; field_simp

theorem norm_le_of_box {R : ℝ} {x : Space j} (hx : x ∈ cbox (0 : Space j) R) : ‖x‖ ≤ j * |R| := by
  have h1 : supD 0 x ≤ |R| := (NonposCharge.Proofs.supD_le_iff (abs_nonneg R)).2 fun i => (hx i).trans (le_abs_self R)
  have h2 := norm_sub_le_supD 0 x
  rw [sub_zero] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j))

theorem exp_scale (j n : ℕ) : (2 : ℝ) ^ (j * n) * Real.exp (-((j + 1) * (n + 1))) ≤ (2 : ℝ) ^ (-(1 * (n : ℝ))) := by
  have h1 : Real.exp (-1) ≤ (2 : ℝ)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h2 : Real.exp (-((j + 1) * (n + 1) : ℝ)) ≤ (2 : ℝ)⁻¹ ^ ((j + 1) * n) := by
    calc Real.exp (-((j + 1) * (n + 1) : ℝ)) ≤ Real.exp (((j + 1) * n : ℕ) * (-1 : ℝ)) := Real.exp_le_exp.2 (by push_cast; nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
      _ = Real.exp (-1) ^ ((j + 1) * n) := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 _
  calc _ ≤ (2 : ℝ) ^ (j * n) * (2 : ℝ)⁻¹ ^ ((j + 1) * n) := by gcongr
    _ = _ := by
      rw [one_mul, Real.rpow_neg two_pos.le, Real.rpow_natCast, add_mul, one_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul, inv_pow]

theorem union3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A B C : Set Ω} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hA : P A ≤ ENNReal.ofReal a) (hB : P B ≤ ENNReal.ofReal b)
    (hC : P C ≤ ENNReal.ofReal c) : P (A ∪ (B ∪ C)) ≤ ENNReal.ofReal (a + (b + c)) := by
  rw [ENNReal.ofReal_add ha (by positivity), ENNReal.ofReal_add hb hc]
  exact (measure_union_le _ _).trans (add_le_add hA ((measure_union_le _ _).trans (add_le_add hB hC)))

section Cell
variable {Ω : Type*} (ι : Space j →ᵃⁱ[ℝ] Space d) (φ : PinDensity (Space j)) (h : Ω → Distribution j) (X : Ω → ℝ) (H : ℕ → Space d → Ω → ℝ)

/-- The field oscillates by more than `t` near `z` at the scale `2^{-n}`. -/
def badField (c₀ C₀ t : ℝ) (n : ℕ) (z : Space j) : Set Ω :=
  {ω | ∃ s ∈ Icc c₀ C₀, ∃ u : Space j, ‖u‖ ≤ j ∧ t < |affineComp ((2 : ℝ)⁻¹ ^ n) z (h ω) (sc φ s u) - avg (affineComp ((2 : ℝ)⁻¹ ^ n) z (h ω)) 1 0|}

/-- The field and the band differ by more than `t` at `z`. -/
def badCentre (t : ℝ) (n : ℕ) (z : Space j) : Set Ω := {ω | t < |h ω (sc (rho0 j) ((2 : ℝ)⁻¹ ^ n) z) + X ω - H n (ι z) ω|}

/-- The band oscillates by more than `t` near `ι z` at the scale `2^{-n}`. -/
def badBand (B t : ℝ) (n : ℕ) (z : Space j) : Set Ω := {ω | ∃ y ∈ RT1.cubeAt (ι z) (B * (2 : ℝ)⁻¹ ^ n), t < |H n y ω - H n (ι z) ω|}

/-- Outside the three events all points near `z` are good. -/
theorem good_of_not_bad {c₀ C₀ t : ℝ} (hc₀ : 0 < c₀) {n : ℕ} {z x : Space j} {ω : Ω} (n1 : ω ∉ badField φ h c₀ C₀ t n z) (n2 : ω ∉ badCentre ι h X H t n z)
    (n3 : ω ∉ badBand ι H (|C₀| + j + 1) t n z) (hx : ‖x - z‖ ≤ j * (2 : ℝ)⁻¹ ^ n) {s : ℝ} (hs : s ∈ Icc (c₀ * (2 : ℝ)⁻¹ ^ n) (C₀ * (2 : ℝ)⁻¹ ^ n)) {y : Space d} (hy : ‖ι x - y‖ ≤ C₀ * (2 : ℝ)⁻¹ ^ n) :
    |h ω (sc φ s x) + X ω - H n y ω| ≤ 3 * t := by
  have hr : (0 : ℝ) < 2⁻¹ ^ n := by positivity
  unfold badField at n1
  unfold badBand at n3
  set r : ℝ := 2⁻¹ ^ n
  have hs0 : 0 < s / r := div_pos ((mul_pos hc₀ hr).trans_le hs.1) hr
  have g1 : |h ω (sc φ s x) - h ω (sc (rho0 j) r z)| ≤ t := by
    by_contra hc
    refine n1 ⟨s / r, ⟨(le_div_iff₀ hr).2 hs.1, (div_le_iff₀ hr).2 hs.2⟩, r⁻¹ • (x - z), ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]; linarith
    · rw [avg_eq_sc, affineComp_sc φ hr hs0, affineComp_sc (rho0 j) hr one_pos, mul_one, smul_zero, add_zero, mul_div_cancel₀ _ hr.ne', smul_inv_smul₀ hr.ne', add_sub_cancel]
      exact not_le.1 hc
  have g3 : |H n y ω - H n (ι z) ω| ≤ t := by
    by_contra hc
    refine n3 ⟨y, fun i => ?_, not_le.1 hc⟩
    have k1 : ‖y - ι z‖ ≤ C₀ * r + j * r := by
      have k2 : ‖ι x - ι z‖ = ‖x - z‖ := by rw [← dist_eq_norm, ι.dist_map, dist_eq_norm]
      have k3 := norm_sub_le (ι x - ι z) (ι x - y)
      rw [sub_sub_sub_cancel_left] at k3
      linarith
    have k4 := PiLp.norm_apply_le (y - ι z) i
    rw [Real.norm_eq_abs, PiLp.sub_apply] at k4
    have k5 : C₀ * r ≤ |C₀| * r := mul_le_mul_of_nonneg_right (le_abs_self C₀) hr.le
    calc |y i - ι z i| ≤ |C₀| * r + j * r + r := by linarith
      _ = _ := by ring
  have g2 : |h ω (sc (rho0 j) r z) + X ω - H n (ι z) ω| ≤ t := not_lt.1 n2
  rw [abs_le] at g1 g2 g3 ⊢
  constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2]

end Cell

/-- A Gaussian tail at the level `l √(n+1)` with `l ≥ a/c + 1`. -/
theorem exp_level {a c l : ℝ} (ha : 0 < a) (hc : 0 < c) (hl : a / c + 1 ≤ l) (n : ℕ) : Real.exp (-c * (l * √((n : ℝ) + 1)) ^ 2) ≤ Real.exp (-(a * (n + 1))) := by
  have p : 0 < a / c := by positivity
  have q : a ≤ c * l ^ 2 := (div_le_iff₀' hc).1 (by nlinarith)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_right q (by positivity : (0 : ℝ) ≤ n + 1)
  linarith

theorem badField_tail (hj : 1 ≤ j) (φ : PinDensity (Space j)) (C₀ : ℝ) {c₀ a : ℝ} (hc₀ : 0 < c₀) (ha : 0 < a) : ∃ l₀ C : ℝ, 0 < l₀ ∧ 0 ≤ C ∧ ∀ l ≥ l₀, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → Distribution j}, IsLogField h P → ∀ (n : ℕ) (z : Space j), P (badField φ h c₀ C₀ (l * √(n + 1)) n z) ≤ ENNReal.ofReal (C * Real.exp (-(a * (n + 1)))) := by
  obtain ⟨c, C, hc, hC, T⟩ := sup_tail hj φ C₀ j hc₀
  refine ⟨a / c + 1, C, by positivity, hC.le, fun l hl {Ω _ P h} hh n z => ?_⟩
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  exact (T (hh.affineComp (by positivity : (0 : ℝ) < 2⁻¹ ^ n) z) (l * √((n : ℝ) + 1)) (by positivity)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_level ha hc hl n) hC.le))

theorem badBand_tail (hK : IsBandKernel K) (ι : Space j →ᵃⁱ[ℝ] Space d) {B a : ℝ} (hB : 0 < B) (ha : 1 ≤ a) : ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l ≥ l₀, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ}, RT1.Model K P W H → ∀ (n : ℕ) (z : Space j), P (badBand ι H B (l * √(n + 1)) n z) ≤ ENNReal.ofReal (Real.exp (-(a * (n + 1)))) := by
  obtain ⟨C, hC, T⟩ := band_osc hK hB
  refine ⟨C * (1 + a), by positivity, fun l hl {Ω _ P W H} hm n z => ?_⟩
  have hs1 : (1 : ℝ) ≤ √(n + 1) := Real.one_le_sqrt.2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hs2 : √((n : ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  refine ((measure_mono ?_).trans (T hm n (ι z) (a * √((n : ℝ) + 1)) (by positivity))).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  · rintro ω ⟨y, hy, hlt⟩
    refine ⟨y, hy, lt_of_le_of_lt ?_ hlt⟩
    have : C * (1 + a * √((n : ℝ) + 1)) ≤ C * (1 + a) * √((n : ℝ) + 1) := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_right hl (by positivity))
  · rw [mul_pow, hs2]; nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : a ≤ a ^ 2) hn1.le]

theorem badCentre_tail (hK : IsBandKernel K) (hj : 1 ≤ j) (ι : Space j →ᵃⁱ[ℝ] Space d) (hL2 : ∀ φ : PositiveQMetric.Test j, MemLp (RT1.traceFun K ι φ) 2 volume) (θ : PositiveQMetric.Test j) (R : ℝ)
    {a : ℝ} (ha : 0 < a) : ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l ≥ l₀, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ} {h : Ω → Distribution j}, RT1.Model K P W H →
      IsTrace P K ι W θ h → ∀ (n : ℕ) (z : Space j), ‖z‖ ≤ R → P (badCentre ι h (W ((hL2 θ).toLp _)) H (l * √(n + 1)) n z) ≤ ENNReal.ofReal (2 * Real.exp (-(a * (n + 1)))) := by
  obtain ⟨c, hc, T⟩ := centre_tail hK hj ι hL2 θ (rho0 j) R
  refine ⟨a / c + 1, by positivity, fun l hl {Ω _ P W H h} hm ht n z hz => ?_⟩
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  exact (T hm ht n z hz (l * √((n : ℝ) + 1)) (by positivity)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_level ha hc hl n) two_pos.le))

/-- One cell: the three events together have probability at most `C e^{-(j+1)(n+1)}` at the level `t = l √(n+1)`. -/
theorem cell_tail (hK : IsBandKernel K) (hj : 1 ≤ j) (ι : Space j →ᵃⁱ[ℝ] Space d) (hL2 : ∀ φ : PositiveQMetric.Test j, MemLp (RT1.traceFun K ι φ) 2 volume) (θ : PositiveQMetric.Test j)
    (φ : PinDensity (Space j)) (R C₀ : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ l C : ℝ, 0 < l ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ} {h : Ω → Distribution j}, RT1.Model K P W H → IsLogField h P →
      IsTrace P K ι W θ h → ∀ (n : ℕ) (z : Space j), ‖z‖ ≤ R →
        P (badField φ h c₀ C₀ (l * √(n + 1)) n z ∪ (badCentre ι h (W ((hL2 θ).toLp _)) H (l * √(n + 1)) n z ∪ badBand ι H (|C₀| + j + 1) (l * √(n + 1)) n z)) ≤
          ENNReal.ofReal (C * Real.exp (-((j + 1) * (n + 1)))) := by
  have ha : (1 : ℝ) ≤ j + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have ha0 : (0 : ℝ) < j + 1 := by linarith
  obtain ⟨l₁, C₁, h1, hC₁, T1⟩ := badField_tail hj φ C₀ hc₀ ha0
  obtain ⟨l₂, h2, T2⟩ := badCentre_tail hK hj ι hL2 θ R ha0
  obtain ⟨l₃, h3, T3⟩ := badBand_tail hK ι (B := |C₀| + j + 1) (by positivity) ha
  refine ⟨l₁ + l₂ + l₃, C₁ + (2 + 1), by positivity, by positivity, fun {Ω _ P W H h} hm hh ht n z hz => ?_⟩
  rw [add_mul C₁, add_mul 2, one_mul]
  exact union3 (by positivity) (by positivity) (by positivity) (T1 _ (by linarith) hh n z) (T2 _ (by linarith) hm ht n z hz) (T3 _ (by linarith) hm n z)

theorem union_tail (hK : IsBandKernel K) (hj : 1 ≤ j) (ι : Space j →ᵃⁱ[ℝ] Space d) (hL2 : ∀ φ : PositiveQMetric.Test j, MemLp (RT1.traceFun K ι φ) 2 volume) (θ : PositiveQMetric.Test j)
    (φ : PinDensity (Space j)) (R C₀ : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ L C : ℝ, 0 < L ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ} {h : Ω → Distribution j}, RT1.Model K P W H → IsLogField h P →
      IsTrace P K ι W θ h → ∀ n : ℕ,
        P {ω | ∃ x ∈ cbox (0 : Space j) R, ∃ s ∈ Icc (c₀ * (2 : ℝ)⁻¹ ^ n) (C₀ * (2 : ℝ)⁻¹ ^ n), ∃ y : Space d, ‖ι x - y‖ ≤ C₀ * (2 : ℝ)⁻¹ ^ n ∧
          L * √(n + 1) < |h ω (sc φ s x) + W ((hL2 θ).toLp _) ω - H n y ω|} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 * (n : ℝ)))) := by
  obtain ⟨l, C, hl, hC, T⟩ := cell_tail hK hj ι hL2 θ φ (j * |R| + j) C₀ hc₀
  obtain ⟨M, hM⟩ := cell_union j R
  refine ⟨3 * l, M * C, by positivity, fun {Ω _ P W H h} hm hh ht n => ?_⟩
  have hr : (0 : ℝ) < 2⁻¹ ^ n := by positivity
  set X := W ((hL2 θ).toLp _)
  set t := l * √((n : ℝ) + 1) with htdef
  let E : (Fin j → Bool) → Space j → Set Ω := fun σ x => {ω | ‖ctr σ n x‖ ≤ j * |R| + j ∧
    ω ∈ badField φ h c₀ C₀ t n (ctr σ n x) ∪ (badCentre ι h X H t n (ctr σ n x) ∪ badBand ι H (|C₀| + j + 1) t n (ctr σ n x))}
  have hE : ∀ σ x, P (E σ x) ≤ ENNReal.ofReal (C * Real.exp (-((j + 1) * (n + 1)))) := fun σ x => by
    by_cases hz : ‖ctr σ n x‖ ≤ j * |R| + j
    · exact (measure_mono fun ω hω => hω.2).trans (T hm hh ht n _ hz)
    · rw [show E σ x = ∅ from eq_empty_of_forall_notMem fun ω hω => hz hω.1, measure_empty]; exact zero_le
  have hu := hM P n E _ (by positivity) (fun σ x y hxy => by simp only [E, ctr_eq_of_le hxy le_rfl]; exact subset_rfl) hE
  refine (measure_mono ?_).trans (hu.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro ω ⟨x, hx, s, hs, y, hy, hlt⟩
    refine ⟨x, hx, fun _ => false, ?_⟩
    set z := ctr (fun _ => false) n x with hz
    have h1 : ‖x - z‖ ≤ j * ((2 : ℝ)⁻¹ ^ n / 2) := (norm_sub_le_supD _ _).trans (mul_le_mul_of_nonneg_left (supD_ctr_le _ n x) (Nat.cast_nonneg j))
    have hr1 : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1' : ‖x - z‖ ≤ j * (2 : ℝ)⁻¹ ^ n := h1.trans (by nlinarith)
    refine ⟨?_, ?_⟩
    · have h2 := norm_sub_le x (x - z)
      rw [sub_sub_cancel] at h2
      nlinarith [norm_le_of_box hx]
    by_contra hcon
    rw [mem_union, mem_union, not_or, not_or] at hcon
    have := good_of_not_bad ι φ h X H hc₀ hcon.1 hcon.2.1 hcon.2.2 h1' hs hy
    rw [htdef, ← mul_assoc] at this
    exact absurd hlt (not_lt.2 this)
  · calc _ = M * C * ((2 : ℝ) ^ (j * n) * Real.exp (-((j + 1) * (n + 1)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_scale j n) (by positivity)

end ThickPoints.Nf
