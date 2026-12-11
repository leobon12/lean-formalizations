import MinkowskiContent.Cube.Defs
import MinkowskiContent.Profile.Defs
import MinkowskiContent.Coarse.Joint
import HigherDimLQGMetric.Metric.WeylCompose

/-!
# Cube assembly (packet MA-6): continuity of smoothed counts in the profile and the radius

Deterministic input of the mark construction (blueprint A §A13.2/A13.4). Let `D₀` be a length metric and
`Df g = e^{ξ g}·D₀` (`g` a profile on the ball `B̄(0, R)`, extended by `extendP`). For a cube `C = cube a s` whose open
triple lies in the ball:

* `internal_le_exp_mul_of_norm_le`: `Df(g')^{3C} ≤ e^{|ξ| ‖g' − g‖} Df(g)^{3C}`;
* `tendsto_scount_profile`: `(g, ε) ↦ N̄_ε(C; Df(g)^{3C})` is sequentially continuous at every `(g, ε)` with `ε > 0`
  (Weyl sandwich + continuity of `σ ↦ ∫ ρ(v) N_{v e^σ ε} dv` at `0`, by dominated convergence: a monotone
  `N` has countably many jumps).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Cube

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open MinkowskiContent.Endgame (cube tripleCube internalCoverNum)
open MinkowskiContent.Profile (PBall extendP extendP_apply)
open MinkowskiContent.Boundary (descIdx descCorner)

variable {d : ℕ}

/-! ## Continuity in the radius -/

/-- For an antitone `n` finite on `(0, ∞)`, `σ ↦ ∫ ρ(v) n(v e^σ) dv` is continuous at `0`. -/
theorem tendsto_lintegral_rho_exp {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu) {n : ℝ → ℝ≥0∞}
    (hn : Antitone n) (hfin : ∀ r, 0 < r → n r ≠ ⊤) :
    Tendsto (fun σ : ℝ => ∫⁻ v, ENNReal.ofReal (ρ v) * n (v * Real.exp σ)) (𝓝 0)
      (𝓝 (∫⁻ v, ENNReal.ofReal (ρ v) * n v)) := by
  have hpos := hρ.pos
  set c : ℝ≥0∞ := n (vl * Real.exp (-1))
  refine tendsto_lintegral_filter_of_dominated_convergence (fun v => ENNReal.ofReal (ρ v) * c) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun σ => hρ.measurable.ennreal_ofReal.mul
      (hn.measurable.comp (measurable_id.mul_const _))
  · filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with σ hσ
    refine Eventually.of_forall fun v => ?_
    by_cases hv : v ∈ Icc vl vu
    · refine mul_le_mul_right (hn ?_) _
      exact mul_le_mul hv.1 (Real.exp_le_exp.2 hσ.1) (Real.exp_pos _).le (hpos.le.trans hv.1)
    · rw [hρ.eq_zero_of_notMem hv, ENNReal.ofReal_zero, zero_mul, zero_mul]
  · rw [lintegral_mul_const _ hρ.measurable.ennreal_ofReal, hρ.lintegral_eq_one, one_mul]
    exact hfin _ (mul_pos hpos (Real.exp_pos _))
  · have hcount := hn.countable_not_continuousAt
    filter_upwards [hcount.measure_zero volume |> measure_eq_zero_iff_ae_notMem.1] with v hv
    by_cases hvs : v ∈ Icc vl vu
    · have hc : ContinuousAt n v := by simpa using hv
      have h1 : Tendsto (fun σ : ℝ => v * Real.exp σ) (𝓝 0) (𝓝 v) := by
        have := (Real.continuous_exp.tendsto (0 : ℝ)).const_mul v
        simpa using this
      exact ENNReal.Tendsto.const_mul (hc.tendsto.comp h1) (Or.inr ENNReal.ofReal_ne_top)
    · simp [hρ.eq_zero_of_notMem hvs]

/-! ## Weyl comparison of internal metrics and counts -/

section Weyl

variable {ξ R : ℝ} (hR : 0 < R) {D₀ : ContMetric d} {Df : C(PBall d R, ℝ) → ContMetric d}

theorem internal_le_exp_mul_of_norm_le
    (hW : ∀ g x y, ENNReal.ofReal ((Df g).1 (x, y)) = weylScale ξ (extendP hR g) D₀ x y)
    {U : Set (Rd d)} (hU : IsOpen U) (hUR : U ⊆ closedBall 0 R) (g g' : C(PBall d R, ℝ)) {θ : ℝ}
    (hθ : ‖g' - g‖ ≤ θ) (x y : Rd d) :
    (Df g').internal U x y ≤ ENNReal.ofReal (Real.exp (|ξ| * θ)) * (Df g).internal U x y := by
  rw [← weylScaleOn_eq_internal (Df g') (hW g') hU, ← weylScaleOn_eq_internal (Df g) (hW g) hU]
  refine weylScaleOn_le_exp_mul fun z hz => ?_
  have hz' : z ∈ closedBall (0 : Rd d) R := hUR hz
  have e1 := extendP_apply hR g ⟨z, hz'⟩
  have e2 := extendP_apply hR g' ⟨z, hz'⟩
  simp only at e1 e2
  rw [e1, e2]
  have h1 : |g' ⟨z, hz'⟩ - g ⟨z, hz'⟩| ≤ θ := by
    have := ContinuousMap.norm_coe_le_norm (g' - g) ⟨z, hz'⟩
    simp only [ContinuousMap.sub_apply, Real.norm_eq_abs] at this
    exact this.trans hθ
  have h2 : ξ * (g' ⟨z, hz'⟩ - g ⟨z, hz'⟩) ≤ |ξ| * θ :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg ξ))
  linarith

theorem tcount_le_of_norm_le
    (hW : ∀ g x y, ENNReal.ofReal ((Df g).1 (x, y)) = weylScale ξ (extendP hR g) D₀ x y)
    {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) (hUR : tripleCube a s ⊆ closedBall 0 R) (g g' : C(PBall d R, ℝ))
    {θ : ℝ} (hθ : ‖g' - g‖ ≤ θ) (ε : ℝ) :
    tcount (Df g') a s ε ≤ tcount (Df g) a s (ε / Real.exp (|ξ| * θ)) :=
  Coarse.internalCoverNum_le_of_internal_le (Scale.cube_subset_tripleCube hs) (Real.exp_pos _)
    (fun x _ y _ => internal_le_exp_mul_of_norm_le hR hW (Scale.isOpen_tripleCube a s) hUR g g' hθ x y) ε

/-- **Continuity of the smoothed count in `(g, ε)`** (sequential form). -/
theorem tendsto_scount_profile {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu)
    (hW : ∀ g x y, ENNReal.ofReal ((Df g).1 (x, y)) = weylScale ξ (extendP hR g) D₀ x y)
    (hL : ∀ g, (Df g).IsLength) {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) (hUR : tripleCube a s ⊆ closedBall 0 R)
    {g : C(PBall d R, ℝ)} {gs : ℕ → C(PBall d R, ℝ)} (hg : Tendsto gs atTop (𝓝 g)) {ε : ℝ} (hε : 0 < ε)
    {εs : ℕ → ℝ} (hεs : Tendsto εs atTop (𝓝 ε)) :
    Tendsto (fun j => scount ρ (Df (gs j)) a s (εs j)) atTop (𝓝 (scount ρ (Df g) a s ε)) := by
  set n : ℝ → ℝ≥0∞ := fun r => (tcount (Df g) a s (r * ε) : ℝ≥0∞)
  have hn : Antitone n := fun r r' h => by
    simp only [n]
    exact ENat.toENNReal_le.2 (tcount_anti _ a s (mul_le_mul_of_nonneg_right h hε.le))
  have hfin : ∀ r, 0 < r → n r ≠ ⊤ := fun r hr => by
    simp only [n]
    exact ENat.toENNReal_ne_top.2 (tcount_lt_top (hL g) a hs (mul_pos hr hε)).ne
  have hG := tendsto_lintegral_rho_exp hρ hn hfin
  set G : ℝ → ℝ≥0∞ := fun σ => ∫⁻ v, ENNReal.ofReal (ρ v) * n (v * Real.exp σ)
  have hG0 : ∫⁻ v, ENNReal.ofReal (ρ v) * n v = scount ρ (Df g) a s ε := rfl
  rw [hG0] at hG
  -- the two exponents `τ_j = log(ε_j/ε)` and `λ_j = |ξ| ‖g_j − g‖`
  have hlam : Tendsto (fun j => |ξ| * ‖gs j - g‖) atTop (𝓝 0) := by
    have : Tendsto (fun j => ‖gs j - g‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hg)
    simpa using this.const_mul |ξ|
  have htau : Tendsto (fun j => Real.log (εs j / ε)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => εs j / ε) atTop (𝓝 1) := by
      simpa [div_self hε.ne'] using hεs.div_const ε
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at this
    exact this
  have hpos : ∀ᶠ j in atTop, 0 < εs j := hεs.eventually (lt_mem_nhds hε)
  have hup : ∀ᶠ j in atTop, scount ρ (Df (gs j)) a s (εs j) ≤
      G (Real.log (εs j / ε) - |ξ| * ‖gs j - g‖) := by
    filter_upwards [hpos] with j hj
    refine hρ.lintegral_mono_on fun v _ => ?_
    have e : v * εs j / Real.exp (|ξ| * ‖gs j - g‖) =
        v * Real.exp (Real.log (εs j / ε) - |ξ| * ‖gs j - g‖) * ε := by
      rw [Real.exp_sub, Real.exp_log (div_pos hj hε)]
      field_simp
    have := tcount_le_of_norm_le hR hW hs hUR g (gs j) le_rfl (v * εs j)
    rw [e] at this
    exact ENat.toENNReal_le.2 this
  have hlow : ∀ᶠ j in atTop, G (Real.log (εs j / ε) + |ξ| * ‖gs j - g‖) ≤
      scount ρ (Df (gs j)) a s (εs j) := by
    filter_upwards [hpos] with j hj
    refine hρ.lintegral_mono_on fun v _ => ?_
    have e1 : v * Real.exp (Real.log (εs j / ε) + |ξ| * ‖gs j - g‖) * ε =
        v * εs j * Real.exp (|ξ| * ‖gs j - g‖) := by
      rw [Real.exp_add, Real.exp_log (div_pos hj hε)]
      field_simp
    have e2 : v * εs j * Real.exp (|ξ| * ‖gs j - g‖) / Real.exp (|ξ| * ‖gs j - g‖) = v * εs j := by
      field_simp
    have := tcount_le_of_norm_le hR hW hs hUR (gs j) g (by rw [norm_sub_rev])
      (v * εs j * Real.exp (|ξ| * ‖gs j - g‖))
    rw [e2] at this
    change (tcount (Df g) a s (v * Real.exp (Real.log (εs j / ε) + |ξ| * ‖gs j - g‖) * ε) : ℝ≥0∞) ≤ _
    rw [e1]
    exact ENat.toENNReal_le.2 this
  have h1 : Tendsto (fun j => G (Real.log (εs j / ε) - |ξ| * ‖gs j - g‖)) atTop
      (𝓝 (scount ρ (Df g) a s ε)) := hG.comp (by simpa using htau.sub hlam)
  have h2 : Tendsto (fun j => G (Real.log (εs j / ε) + |ξ| * ‖gs j - g‖)) atTop
      (𝓝 (scount ρ (Df g) a s ε)) := hG.comp (by simpa using htau.add hlam)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 hlow hup

end Weyl


/-! ## The profile ball and the cubes of the unit characteristic -/

/-- The profile radius `2√d + 1`: the open triple `(-1, 2)^d` of `[0,1]^d` lies in `B(0, profR d)`. -/
def profR (d : ℕ) : ℝ := 2 * Real.sqrt d + 1

theorem profR_pos : 0 < profR d := by unfold profR; positivity

/-- Cubes of the unit characteristic: `none` is `[0,1]^d`, `some κ` its `m`-adic child `κ`. -/
abbrev UIdx (d m : ℕ) : Type := Option (descIdx d m 1)

/-- Corner of the cube `i` of the unit characteristic. -/
def ucorner (m : ℕ) : UIdx d m → (Fin d → ℝ)
  | none => 0
  | some κ => descCorner 0 1 m 1 κ

/-- Side of the cube `i` of the unit characteristic. -/
def uside (m : ℕ) : UIdx d m → ℝ
  | none => 1
  | some _ => 1 / (m : ℝ) ^ 1

theorem uside_pos {m : ℕ} (hm : 0 < m) (i : UIdx d m) : 0 < uside m i := by
  cases i with
  | none => simp [uside]
  | some κ => simp only [uside]; positivity

theorem norm_lt_profR {x : Rd d} (hx : ∀ i, -1 < x i ∧ x i < 2) : ‖x‖ < profR d := by
  have h1 : ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, (2 : ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [hx i]
  have h2 : ‖x‖ ≤ 2 * Real.sqrt d := by
    rw [EuclideanSpace.norm_eq]
    calc Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ Real.sqrt (∑ _i : Fin d, (2 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 2 * Real.sqrt d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num), mul_comm]
  unfold profR; linarith

theorem tripleCube_ucorner_subset {m : ℕ} (hm : 0 < m) (i : UIdx d m) :
    tripleCube (ucorner m i) (uside m i) ⊆ ball 0 (profR d) := by
  intro x hx
  rw [mem_ball_zero_iff]
  refine norm_lt_profR fun j => ?_
  obtain ⟨h1, h2⟩ := hx j
  cases i with
  | none => simp only [ucorner, uside, Pi.zero_apply] at h1 h2; constructor <;> linarith
  | some κ =>
    have hκ : (κ : Fin d → ℕ) j < m := by simpa using mem_descIdx.1 κ.2 j
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hκR : ((κ : Fin d → ℕ) j : ℝ) + 1 ≤ m := by exact_mod_cast hκ
    simp only [ucorner, uside, descCorner, pow_one, Pi.zero_apply, zero_add] at h1 h2
    constructor
    · have : (-1 : ℝ) ≤ 1 / m * ((κ : Fin d → ℕ) j : ℝ) - 1 / m := by
        rw [div_mul_eq_mul_div, one_mul, ← sub_div, le_div_iff₀ hmR]
        have : (0 : ℝ) ≤ ((κ : Fin d → ℕ) j : ℝ) := Nat.cast_nonneg _
        nlinarith
      linarith
    · have : 1 / m * ((κ : Fin d → ℕ) j : ℝ) - 1 / m + 3 * (1 / m) ≤ 2 := by
        have e : 1 / m * ((κ : Fin d → ℕ) j : ℝ) - 1 / m + 3 * (1 / m) = (((κ : Fin d → ℕ) j : ℝ) + 2) / m := by
          field_simp; ring
        rw [e, div_le_iff₀ hmR]
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      linarith

/-! ## Borel versions of the counts -/

/-- Borel version of `tcount` (equal to it for length metrics). -/
def tcountB (D : ContMetric d) (a : Fin d → ℝ) (s ε : ℝ) : ℕ∞ :=
  Coarse.internalCoverNumB (tripleCube a s) (cube a s) (D, ε)

theorem tcountB_eq {D : ContMetric d} (hD : D.IsLength) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (ε : ℝ) :
    tcountB D a s ε = tcount D a s ε :=
  (Coarse.internalCoverNum_eq_B D hD (Scale.isOpen_tripleCube a s) (Scale.cube_subset_tripleCube hs) ε).symm

/-- Borel version of `scount`. -/
def scountB (ρ : ℝ → ℝ) (D : ContMetric d) (a : Fin d → ℝ) (s ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (ρ v) * (tcountB D a s (v * ε) : ℝ≥0∞)

theorem scountB_eq (ρ : ℝ → ℝ) {D : ContMetric d} (hD : D.IsLength) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s)
    (ε : ℝ) : scountB ρ D a s ε = scount ρ D a s ε := by
  unfold scountB scount
  simp only [tcountB_eq hD a hs]

theorem measurable_scountB {ρ : ℝ → ℝ} (hρ : Measurable ρ) (a : Fin d → ℝ) (s : ℝ) :
    Measurable fun q : ContMetric d × ℝ => scountB ρ q.1 a s q.2 :=
  Coarse.measurable_lintegral_radius (F := fun q : ContMetric d × ℝ => tcountB q.1 a s q.2)
    ((Coarse.measurable_internalCoverNumB _ _).comp (measurable_fst.prodMk measurable_snd)) hρ.ennreal_ofReal

/-! ## The mark map and the characteristic `φ_ρ` -/

/-- Mark index: a cube of the unit characteristic, an index of the dense profile sequence, a rational radius. -/
abbrev MIdx (d m : ℕ) : Type := UIdx d m × ℕ × ℚ

/-- The mark space `MIdx d m → [0, ∞]` (product σ-algebra). -/
abbrev MarkSp (d m : ℕ) : Type := MIdx d m → ℝ≥0∞

/-- A dense sequence of profiles. -/
def gseq (d : ℕ) : ℕ → C(PBall d (profR d), ℝ) := TopologicalSpace.denseSeq _

/-- **The mark map**: the smoothed counts of `D_{k + g_n}` for every cube of the unit characteristic, every
`g_n` of the dense sequence and every rational radius. -/
def markMap (D : DistRd d → ContMetric d) (ρ : ℝ → ℝ) (m : ℕ) (k : DistRd d) : MarkSp d m :=
  fun p => scountB ρ (D (addFun k (extendP profR_pos (gseq d p.2.1)))) (ucorner m p.1) (uside m p.1) (p.2.2 : ℝ)

theorem measurable_markMap {D : DistRd d → ContMetric d} (hD : Measurable D) {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (m : ℕ) : Measurable (markMap D ρ m) :=
  by
  refine Measurable.of_eval fun p => ?_
  have h1 : Measurable fun k : DistRd d => D (addFun k (extendP profR_pos (gseq d p.2.1))) :=
    hD.comp (measurable_addFun_left _)
  have h2 := (measurable_scountB (d := d) hρ (ucorner m p.1) (uside m p.1)).comp
    (h1.prodMk (measurable_const (a := ((p.2.2 : ℚ) : ℝ))))
  exact h2

theorem exists_gseq_near (g : C(PBall d (profR d), ℝ)) (j : ℕ) : ∃ n, dist (gseq d n) g < 1 / ((j : ℝ) + 1) := by
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (C(PBall d (profR d), ℝ))).exists_dist_lt g
    (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1))
  exact ⟨n, by rw [dist_comm]; exact hn⟩

open Classical in
/-- The first index of the dense sequence within `1/(j+1)` of `g`. -/
def nApprox (g : C(PBall d (profR d), ℝ)) (j : ℕ) : ℕ := Nat.find (exists_gseq_near g j)

/-- A rational approximation of `e^{ξu}` from above, within `1/(j+1)`. -/
def qApprox (ξ u : ℝ) (j : ℕ) : ℚ := (⌈Real.exp (ξ * u) * ((j : ℝ) + 1)⌉₊ : ℚ) / ((j : ℚ) + 1)

/-- Reconstruction of the smoothed count of the cube `i` at `(g, e^{ξu})` from a mark. -/
def recon (ξ : ℝ) {m : ℕ} (Z : MarkSp d m) (i : UIdx d m) (u : ℝ) (g : C(PBall d (profR d), ℝ)) : ℝ≥0∞ :=
  liminf (fun j => Z (i, nApprox g j, qApprox ξ u j)) atTop

/-- **The characteristic `φ_ρ(u, g, Z)`** (blueprint A §A13.2): `χ̄_{e^{ξu}}([0,1]^d; D_{Z+g})`, reconstructed from the
mark (`ρ` enters through the mark map). -/
def phiRho (ξ : ℝ) (m : ℕ) (u : ℝ) (g : C(PBall d (profR d), ℝ)) (Z : MarkSp d m) : ℝ :=
  ((recon ξ Z none u g).toReal - 1) - ∑ κ : descIdx d m 1, ((recon ξ Z (some κ) u g).toReal - 1)

theorem measurable_nApprox (j : ℕ) : Measurable fun g : C(PBall d (profR d), ℝ) => nApprox g j := by
  classical
  refine measurable_find (p := fun g n => dist (gseq d n) g < 1 / ((j : ℝ) + 1)) (fun g => exists_gseq_near g j)
    fun n => ?_
  exact (isOpen_lt (continuous_const.dist continuous_id) continuous_const).measurableSet

theorem measurable_qApprox (ξ : ℝ) (j : ℕ) : Measurable fun u : ℝ => qApprox ξ u j :=
  (measurable_from_top (f := fun n : ℕ => (n : ℚ) / ((j : ℚ) + 1))).comp
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul_const _).nat_ceil

theorem measurable_recon (ξ : ℝ) {m : ℕ} (i : UIdx d m) :
    Measurable fun p : ℝ × C(PBall d (profR d), ℝ) × MarkSp d m => recon ξ p.2.2 i p.1 p.2.1 := by
  refine Measurable.liminf fun j => ?_
  have hF : Measurable fun q : MarkSp d m × (ℕ × ℚ) => q.1 (i, q.2.1, q.2.2) :=
    measurable_from_prod_countable_left fun y => measurable_pi_apply (i, y.1, y.2)
  exact hF.comp (measurable_snd.snd.prodMk (((measurable_nApprox j).comp measurable_snd.fst).prodMk
    ((measurable_qApprox ξ j).comp measurable_fst)))

theorem measurable_phiRho (ξ : ℝ) (m : ℕ) :
    Measurable fun p : ℝ × C(PBall d (profR d), ℝ) × MarkSp d m => phiRho ξ m p.1 p.2.1 p.2.2 := by
  unfold phiRho
  exact ((measurable_recon ξ none).ennreal_toReal.sub_const _).sub
    (Finset.measurable_sum _ fun κ _ => (measurable_recon ξ (some κ)).ennreal_toReal.sub_const _)

theorem tendsto_gseq_nApprox (g : C(PBall d (profR d), ℝ)) :
    Tendsto (fun j => gseq d (nApprox g j)) atTop (𝓝 g) := by
  classical
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => (Nat.find_spec (exists_gseq_near g j)).le) ?_
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem tendsto_qApprox (ξ u : ℝ) : Tendsto (fun j => (qApprox ξ u j : ℝ)) atTop (𝓝 (Real.exp (ξ * u))) := by
  have hq : ∀ j : ℕ, (qApprox ξ u j : ℝ) = (⌈Real.exp (ξ * u) * ((j : ℝ) + 1)⌉₊ : ℝ) / ((j : ℝ) + 1) := by
    intro j; simp [qApprox]
  have hlow : ∀ j : ℕ, Real.exp (ξ * u) ≤ (qApprox ξ u j : ℝ) := fun j => by
    rw [hq, le_div_iff₀ (by positivity)]; exact Nat.le_ceil _
  have hup : ∀ j : ℕ, (qApprox ξ u j : ℝ) ≤ Real.exp (ξ * u) + 1 / ((j : ℝ) + 1) := fun j => by
    rw [hq, div_le_iff₀ (by positivity)]
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp (ξ * u) * ((j : ℝ) + 1))
    have e : (Real.exp (ξ * u) + 1 / ((j : ℝ) + 1)) * ((j : ℝ) + 1) = Real.exp (ξ * u) * ((j : ℝ) + 1) + 1 := by
      field_simp
    rw [e]; exact this.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hlow hup
  have := (tendsto_const_nhds (x := Real.exp (ξ * u))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa using this

/-! ## Good fields -/

/-- A field `k` on which the axioms hold for every continuous perturbation (a.s. for LGF-plus-continuous fields):
`D_{k+f}` is a length metric and `D_{k+f} = e^{ξ f}·D_k` for every `f`. -/
structure IsGoodField (ξ : ℝ) (D : DistRd d → ContMetric d) (k : DistRd d) : Prop where
  length : ∀ f : C(Rd d, ℝ), (D (addFun k f)).IsLength
  weyl : ∀ (f : C(Rd d, ℝ)) (x y : Rd d), weylScale ξ f (D k) x y = ENNReal.ofReal ((D (addFun k f)).1 (x, y))

theorem ae_isGoodField {ξ Q : ℝ} {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsLGFPlusCont h P) :
    ∀ᵐ ω ∂P, IsGoodField ξ D (h ω) := by
  filter_upwards [Coarse.ae_forall_isLength_addFun hD P hh, hD.weyl P h hh] with ω h1 h2
  exact ⟨h1, h2⟩

theorem recon_markMap {ξ : ℝ} {D : DistRd d → ContMetric d} {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu)
    {m : ℕ} (hm : 0 < m) {k : DistRd d} (hk : IsGoodField ξ D k) (i : UIdx d m) (u : ℝ)
    (g : C(PBall d (profR d), ℝ)) :
    recon ξ (markMap D ρ m k) i u g =
      scount ρ (D (addFun k (extendP profR_pos g))) (ucorner m i) (uside m i) (Real.exp (ξ * u)) := by
  have hs := uside_pos hm i
  have hW : ∀ (g : C(PBall d (profR d), ℝ)) x y, ENNReal.ofReal ((D (addFun k (extendP profR_pos g))).1 (x, y)) =
      weylScale ξ (extendP profR_pos g) (D k) x y := fun g x y => (hk.weyl _ x y).symm
  have ht := tendsto_scount_profile (Df := fun g => D (addFun k (extendP profR_pos g))) profR_pos hρ hW
    (fun g => hk.length _) hs ((tripleCube_ucorner_subset hm i).trans ball_subset_closedBall)
    (tendsto_gseq_nApprox g) (Real.exp_pos _) (tendsto_qApprox ξ u)
  refine Tendsto.liminf_eq ?_
  refine ht.congr fun j => ?_
  simp only [markMap]
  rw [scountB_eq ρ (hk.length _) _ hs]

/-- **The mark evaluates the characteristic**: on a good field, `φ_ρ(u, g, markMap k) = χ̄_{e^{ξu}}([0,1]^d; D_{k+g})`. -/
theorem phiRho_markMap {ξ : ℝ} {D : DistRd d → ContMetric d} {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu)
    {m : ℕ} (hm : 0 < m) {k : DistRd d} (hk : IsGoodField ξ D k) (u : ℝ) (g : C(PBall d (profR d), ℝ)) :
    phiRho ξ m u g (markMap D ρ m k) =
      chiBar ρ m (D (addFun k (extendP profR_pos g))) 0 1 (Real.exp (ξ * u)) := by
  unfold phiRho chiBar vbar
  simp only [recon_markMap hρ hm hk]
  congr 1
  rw [← Finset.sum_coe_sort (descIdx d m 1)]
  rfl

end MinkowskiContent.Cube
