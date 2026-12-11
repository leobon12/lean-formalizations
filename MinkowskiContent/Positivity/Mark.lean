import MinkowskiContent.Positivity.Local

/-!
# Strict positivity (packet MA-7): the free-core marks and the characteristic `ψ₀`

The characteristic `ψ₀` of blueprint A §A13.8 (g) is built here with a **log-uniform radius smoothing** (any smoothing
works for the argument; this one makes the profile modulus (12.2) elementary):

* `flog ξ D a s u = F̃_u(C; D) = ∫_0^1 F_{e^{ξ(u+w)}}(C; D) dw` (`C = cube a s`), antitone in `u`, finite, Borel in
  `(D, u)`; in the variable `v = u + w` it is `∫_u^{u+1} F_{e^{ξv}} dv` (`flog_eq_setLIntegral`);
* the **global Weyl comparison** `D_{k+g'} ≤ e^{|ξ| ‖g' − g‖} D_{k+g}` (profiles extended by `extendP`) gives the sandwich
  `F̃_{u+θ}(C; D_{k+g}) ≤ F̃_u(C; D_{k+g'}) ≤ F̃_{u−θ}(C; D_{k+g})` (`θ ≥ ‖g' − g‖`), and with the continuity of
  `u ↦ F̃_u` (dominated convergence; an antitone function has countably many jumps) the continuity of
  `(g, u) ↦ F̃_u(C; D_{k+g})` (`tendsto_flog_profile`);
* `ψ̃_u = F̃_u([0,1]^d) − Σ_{children} F̃_u(C')` (`psiL`, in `[0, ∞]`);
* the **mark map** `markMapF D ξ m k` (the values `F̃_q(C_i; D_{k+g_n})` for the cubes of the unit characteristic, the
  dense profiles `g_n` and rational `q`), the reconstruction `reconF` (`reconF_markMapF`), and
  `ψ₀(u, g, Z) = 1_{|u| ≤ K} min(1, ψ̃_u)` read from the mark (`psi0`, `psi0_markMapF`);
* the **marks of §13** for `ψ₀`: `fineMarkF … n x = markMapF(X'_{t_n,x})` with (Z1)–(Z3) (`isLocalMarks_fineMarkF`, law
  `markLawF D ξ m`).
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
open MinkowskiContent.Coarse (freeCore freeCoreNum coverCount)
open MinkowskiContent.Boundary (descIdx descCorner)
open MinkowskiContent.Profile (PBall extendP extendP_apply)
open MinkowskiContent.Cube (UIdx ucorner uside profR profR_pos MarkSp gseq nApprox IsGoodField IsLocalMarks markDom)
open MinkowskiContent.Field (fieldXLaw fineShift)

variable {d : ℕ}

/-! ## Log-uniformly smoothed free-core counts -/

/-- `F̃_u(C; D) = ∫_0^1 F_{e^{ξ(u+w)}}(C; D) dw`, `C = cube a s`. -/
def flog (ξ : ℝ) (D : ContMetric d) (a : Fin d → ℝ) (s u : ℝ) : ℝ≥0∞ :=
  ∫⁻ w in Icc (0 : ℝ) 1, (fcount D a s (Real.exp (ξ * (u + w))) : ℝ≥0∞)

theorem measurable_fcount_exp (ξ : ℝ) (a : Fin d → ℝ) (s : ℝ) :
    Measurable fun q : ContMetric d × ℝ => (fcount q.1 a s (Real.exp (ξ * q.2)) : ℝ≥0∞) := by
  have h := Coarse.measurable_freeCoreNum (d := d) (cube a s)
  have h2 : Measurable fun q : ContMetric d × ℝ => (q.1, Real.exp (ξ * q.2)) :=
    measurable_fst.prodMk (Real.measurable_exp.comp (measurable_const.mul measurable_snd))
  exact measurable_from_top.comp (h.comp h2)

theorem measurable_flog (ξ : ℝ) (a : Fin d → ℝ) (s : ℝ) :
    Measurable fun q : ContMetric d × ℝ => flog ξ q.1 a s q.2 := by
  have h : Measurable fun p : (ContMetric d × ℝ) × ℝ => (fcount p.1.1 a s (Real.exp (ξ * (p.1.2 + p.2))) : ℝ≥0∞) :=
    (measurable_fcount_exp ξ a s).comp (measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd))
  exact h.lintegral_prod_right'

theorem fcount_exp_anti {ξ : ℝ} (hξ : 0 ≤ ξ) (D : ContMetric d) (a : Fin d → ℝ) (s : ℝ) :
    Antitone fun v : ℝ => (fcount D a s (Real.exp (ξ * v)) : ℝ≥0∞) := fun _ _ h =>
  ENat.toENNReal_le.2 (fcount_anti D a s (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h hξ)))

theorem flog_anti {ξ : ℝ} (hξ : 0 ≤ ξ) (D : ContMetric d) (a : Fin d → ℝ) (s : ℝ) :
    Antitone fun u : ℝ => flog ξ D a s u := fun u u' h =>
  lintegral_mono fun w => fcount_exp_anti hξ D a s (by linarith)

theorem flog_le_fcount {ξ : ℝ} (hξ : 0 ≤ ξ) (D : ContMetric d) (a : Fin d → ℝ) (s u : ℝ) :
    flog ξ D a s u ≤ fcount D a s (Real.exp (ξ * u)) := by
  calc flog ξ D a s u ≤ ∫⁻ _w in Icc (0 : ℝ) 1, (fcount D a s (Real.exp (ξ * u)) : ℝ≥0∞) :=
        setLIntegral_mono measurable_const fun w hw => fcount_exp_anti hξ D a s (by linarith [hw.1])
    _ = fcount D a s (Real.exp (ξ * u)) := by simp

theorem flog_lt_top {ξ : ℝ} (hξ : 0 ≤ ξ) {D : ContMetric d} (hD : D.IsLength) (a : Fin d → ℝ) {s : ℝ}
    (hs : 0 < s) (u : ℝ) : flog ξ D a s u < ⊤ :=
  (flog_le_fcount hξ D a s u).trans_lt (by exact_mod_cast fcount_lt_top hD a hs (Real.exp_pos _))

/-- `F̃_u = ∫_u^{u+1} F_{e^{ξv}} dv`. -/
theorem flog_eq_setLIntegral (ξ : ℝ) (D : ContMetric d) (a : Fin d → ℝ) (s u : ℝ) :
    flog ξ D a s u = ∫⁻ v in Icc u (u + 1), (fcount D a s (Real.exp (ξ * v)) : ℝ≥0∞) := by
  rw [flog, ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
  conv_rhs => rw [← lintegral_add_left_eq_self (μ := (volume : Measure ℝ)) _ u]
  refine lintegral_congr fun w => ?_
  by_cases hw : w ∈ Icc (0 : ℝ) 1
  · have hw' : u + w ∈ Icc u (u + 1) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    rw [indicator_of_mem hw, indicator_of_mem hw']
  · have hw' : u + w ∉ Icc u (u + 1) := fun h => hw ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [indicator_of_notMem hw, indicator_of_notMem hw']

/-- **The modulus in `u`**: `F̃_{u−ϑ} ≤ F̃_{u+ϑ} + 2ϑ F_{e^{ξ(u−ϑ)}}` (`ϑ ≥ 0`). -/
theorem flog_le_flog_add {ξ : ℝ} (hξ : 0 ≤ ξ) (D : ContMetric d) (a : Fin d → ℝ) (s u : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    flog ξ D a s (u - θ) ≤ flog ξ D a s (u + θ) +
      ENNReal.ofReal (2 * θ) * fcount D a s (Real.exp (ξ * (u - θ))) := by
  rw [flog_eq_setLIntegral, flog_eq_setLIntegral]
  set f : ℝ → ℝ≥0∞ := fun v => (fcount D a s (Real.exp (ξ * v)) : ℝ≥0∞)
  have hsub : Icc (u - θ) (u - θ + 1) ⊆ Icc (u - θ) (u + θ) ∪ Icc (u + θ) (u + θ + 1) := by
    intro v hv
    by_cases h : v ≤ u + θ
    · exact Or.inl ⟨hv.1, h⟩
    · exact Or.inr ⟨(not_le.1 h).le, by linarith [hv.2]⟩
  calc ∫⁻ v in Icc (u - θ) (u - θ + 1), f v
      ≤ ∫⁻ v in Icc (u - θ) (u + θ) ∪ Icc (u + θ) (u + θ + 1), f v := lintegral_mono_set hsub
    _ ≤ (∫⁻ v in Icc (u - θ) (u + θ), f v) + ∫⁻ v in Icc (u + θ) (u + θ + 1), f v :=
        lintegral_union_le f _ _
    _ ≤ ENNReal.ofReal (2 * θ) * f (u - θ) + ∫⁻ v in Icc (u + θ) (u + θ + 1), f v := by
        gcongr ?_ + _
        calc ∫⁻ v in Icc (u - θ) (u + θ), f v ≤ ∫⁻ _v in Icc (u - θ) (u + θ), f (u - θ) :=
              setLIntegral_mono measurable_const fun v hv => fcount_exp_anti hξ D a s hv.1
          _ = ENNReal.ofReal (2 * θ) * f (u - θ) := by
              rw [setLIntegral_const, Real.volume_Icc, mul_comm]; congr 2; ring
    _ = _ := add_comm _ _

/-! ## Global Weyl comparison and continuity in the profile -/

section Weyl

variable {ξ R : ℝ} (hR : 0 < R) {D₀ : ContMetric d} {Df : C(PBall d R, ℝ) → ContMetric d}

/-- **Global Weyl comparison**: `D_{g'} ≤ e^{|ξ| θ} D_g` on all of `ℝ^d` when `‖g' − g‖ ≤ θ`. -/
theorem apply_le_exp_mul_of_norm_le
    (hW : ∀ g x y, ENNReal.ofReal ((Df g).1 (x, y)) = weylScale ξ (extendP hR g) D₀ x y)
    (g g' : C(PBall d R, ℝ)) {θ : ℝ} (hθ : ‖g' - g‖ ≤ θ) (x y : Rd d) :
    (Df g').1 (x, y) ≤ Real.exp (|ξ| * θ) * (Df g).1 (x, y) := by
  have h : ENNReal.ofReal ((Df g').1 (x, y)) ≤ ENNReal.ofReal (Real.exp (|ξ| * θ)) *
      ENNReal.ofReal ((Df g).1 (x, y)) := by
    rw [hW, hW]
    refine weylScale_le_exp_mul fun z => ?_
    have e1 : extendP hR g z = g (Profile.ballProjC hR z) := rfl
    have e2 : extendP hR g' z = g' (Profile.ballProjC hR z) := rfl
    rw [e1, e2]
    have h1 : |g' (Profile.ballProjC hR z) - g (Profile.ballProjC hR z)| ≤ θ := by
      have := ContinuousMap.norm_coe_le_norm (g' - g) (Profile.ballProjC hR z)
      simp only [ContinuousMap.sub_apply, Real.norm_eq_abs] at this
      exact this.trans hθ
    have h2 : ξ * (g' (Profile.ballProjC hR z) - g (Profile.ballProjC hR z)) ≤ |ξ| * θ :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg ξ))
    linarith
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le ((Df g).nonneg x y))).1 h

theorem fcount_le_of_norm_le
    (hW : ∀ g x y, ENNReal.ofReal ((Df g).1 (x, y)) = weylScale ξ (extendP hR g) D₀ x y)
    (a : Fin d → ℝ) (s : ℝ) (g g' : C(PBall d R, ℝ)) {θ : ℝ} (hθ : ‖g' - g‖ ≤ θ) (ε : ℝ) :
    fcount (Df g') a s ε ≤ fcount (Df g) a s (ε / Real.exp (|ξ| * θ)) := by
  rw [← fcount_smul (Real.exp_pos (|ξ| * θ))]
  exact fcount_mono (fun x y => by
    rw [ContMetric.smul_apply]; exact apply_le_exp_mul_of_norm_le hR hW g g' hθ x y) a s ε

/-- **The Weyl sandwich for `F̃`** (`ξ > 0`): `F̃_u(C; D_{g'}) ≤ F̃_{u−θ}(C; D_g)` when `‖g' − g‖ ≤ θ`. -/
theorem flog_le_of_norm_le (hξ : 0 < ξ)
    (hW : ∀ g x y, ENNReal.ofReal ((Df g).1 (x, y)) = weylScale ξ (extendP hR g) D₀ x y)
    (a : Fin d → ℝ) (s : ℝ) (g g' : C(PBall d R, ℝ)) {θ : ℝ} (hθ : ‖g' - g‖ ≤ θ) (u : ℝ) :
    flog ξ (Df g') a s u ≤ flog ξ (Df g) a s (u - θ) := by
  refine lintegral_mono fun w => ENat.toENNReal_le.2 ?_
  have h := fcount_le_of_norm_le hR hW a s g g' hθ (Real.exp (ξ * (u + w)))
  have e : Real.exp (ξ * (u + w)) / Real.exp (|ξ| * θ) = Real.exp (ξ * (u - θ + w)) := by
    rw [abs_of_pos hξ, ← Real.exp_sub]; congr 1; ring
  rwa [e] at h

/-- **Continuity of `u ↦ F̃_u`**: dominated convergence (an antitone integrand has countably many jumps). -/
theorem tendsto_flog {ξ : ℝ} (hξ : 0 ≤ ξ) {D : ContMetric d} (hD : D.IsLength) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s)
    (u : ℝ) : Tendsto (fun u' => flog ξ D a s u') (𝓝 u) (𝓝 (flog ξ D a s u)) := by
  set f : ℝ → ℝ≥0∞ := fun v => (fcount D a s (Real.exp (ξ * v)) : ℝ≥0∞)
  have hf : Antitone f := fcount_exp_anti hξ D a s
  have hfm : Measurable f := hf.measurable
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => f (u - 1)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun u' => (hfm.comp (measurable_const.add measurable_id))
  · filter_upwards [Ioo_mem_nhds (by linarith : u - 1 < u) (by linarith : u < u + 1)] with u' hu'
    refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun w hw => hf ?_)
    linarith [hu'.1, hw.1]
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top (ENat.toENNReal_ne_top.2 (fcount_lt_top hD a hs (Real.exp_pos _)).ne)
      (by simp)
  · have hcount := hf.countable_not_continuousAt
    have hnull : volume ((fun w => u + w) ⁻¹' {v | ¬ContinuousAt f v}) = 0 := by
      have := hcount.measure_zero (volume : Measure ℝ)
      rw [← measure_preimage_add (volume : Measure ℝ) u] at this
      exact this
    refine ae_restrict_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with w hw
    have hc : ContinuousAt f (u + w) := by simpa using hw
    exact hc.tendsto.comp ((continuous_id.add continuous_const).tendsto u)

/-- **Continuity of `(g, u) ↦ F̃_u(C; D_g)`** (sequential form, `ξ > 0`). -/
theorem tendsto_flog_profile (hξ : 0 < ξ)
    (hW : ∀ g x y, ENNReal.ofReal ((Df g).1 (x, y)) = weylScale ξ (extendP hR g) D₀ x y)
    (hL : ∀ g, (Df g).IsLength) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s)
    {g : C(PBall d R, ℝ)} {gs : ℕ → C(PBall d R, ℝ)} (hg : Tendsto gs atTop (𝓝 g)) {u : ℝ}
    {us : ℕ → ℝ} (hus : Tendsto us atTop (𝓝 u)) :
    Tendsto (fun j => flog ξ (Df (gs j)) a s (us j)) atTop (𝓝 (flog ξ (Df g) a s u)) := by
  have hθ : Tendsto (fun j => ‖gs j - g‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hg)
  have hc := tendsto_flog hξ.le (hL g) a hs u
  have h1 : Tendsto (fun j => flog ξ (Df g) a s (us j - ‖gs j - g‖)) atTop (𝓝 (flog ξ (Df g) a s u)) :=
    hc.comp (by simpa using hus.sub hθ)
  have h2 : Tendsto (fun j => flog ξ (Df g) a s (us j + ‖gs j - g‖)) atTop (𝓝 (flog ξ (Df g) a s u)) :=
    hc.comp (by simpa using hus.add hθ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 h1 (fun j => ?_) (fun j => ?_)
  · have h := flog_le_of_norm_le hR hξ hW a s (gs j) g (le_of_eq (norm_sub_rev _ _)) (us j + ‖gs j - g‖)
    rwa [add_sub_cancel_right] at h
  · exact flog_le_of_norm_le hR hξ hW a s g (gs j) le_rfl (us j)

end Weyl

/-! ## The mark map and the characteristic `ψ₀` -/

/-- **The free-core mark map**: `F̃_q(C_i; D_{k + g_n})` for the cubes `C_i` of the unit characteristic, the dense
profiles `g_n` and rational `q`. -/
def markMapF (D : DistRd d → ContMetric d) (ξ : ℝ) (m : ℕ) (k : DistRd d) : MarkSp d m :=
  fun p => flog ξ (D (addFun k (extendP profR_pos (gseq d p.2.1)))) (ucorner m p.1) (uside m p.1) (p.2.2 : ℝ)

theorem measurable_markMapF {D : DistRd d → ContMetric d} (hD : Measurable D) (ξ : ℝ) (m : ℕ) :
    Measurable (markMapF D ξ m) := by
  refine Measurable.of_eval fun p => ?_
  have h1 : Measurable fun k : DistRd d => D (addFun k (extendP profR_pos (gseq d p.2.1))) :=
    hD.comp (measurable_addFun_left _)
  have h2 : Measurable fun k : DistRd d => flog ξ (D (addFun k (extendP profR_pos (gseq d p.2.1))))
      (ucorner m p.1) (uside m p.1) ((p.2.2 : ℚ) : ℝ) :=
    (measurable_flog (d := d) ξ (ucorner m p.1) (uside m p.1)).comp
      (g := fun q : ContMetric d × ℝ => flog ξ q.1 (ucorner m p.1) (uside m p.1) q.2)
      (f := fun k : DistRd d => (D (addFun k (extendP profR_pos (gseq d p.2.1))), ((p.2.2 : ℚ) : ℝ)))
      (h1.prodMk measurable_const)
  exact h2

/-- A rational approximation of `u` from above, within `1/(j+1)`. -/
def uApprox (u : ℝ) (j : ℕ) : ℚ := (⌈u * ((j : ℝ) + 1)⌉ : ℚ) / ((j : ℚ) + 1)

theorem measurable_uApprox (j : ℕ) : Measurable fun u : ℝ => uApprox u j :=
  (measurable_from_top (f := fun n : ℤ => (n : ℚ) / ((j : ℚ) + 1))).comp
    ((measurable_id.mul_const _).ceil)

theorem tendsto_uApprox (u : ℝ) : Tendsto (fun j => (uApprox u j : ℝ)) atTop (𝓝 u) := by
  have hq : ∀ j : ℕ, (uApprox u j : ℝ) = (⌈u * ((j : ℝ) + 1)⌉ : ℝ) / ((j : ℝ) + 1) := by
    intro j; simp [uApprox]
  have hlow : ∀ j : ℕ, u ≤ (uApprox u j : ℝ) := fun j => by
    rw [hq, le_div_iff₀ (by positivity)]; exact Int.le_ceil _
  have hup : ∀ j : ℕ, (uApprox u j : ℝ) ≤ u + 1 / ((j : ℝ) + 1) := fun j => by
    rw [hq, div_le_iff₀ (by positivity)]
    have := Int.ceil_lt_add_one (u * ((j : ℝ) + 1))
    have e : (u + 1 / ((j : ℝ) + 1)) * ((j : ℝ) + 1) = u * ((j : ℝ) + 1) + 1 := by field_simp
    rw [e]; exact this.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hlow hup
  have := (tendsto_const_nhds (x := u)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa using this

/-- Reconstruction of `F̃_u(C_i; D_{Z+g})` from a mark. -/
def reconF {m : ℕ} (Z : MarkSp d m) (i : UIdx d m) (u : ℝ) (g : C(PBall d (profR d), ℝ)) : ℝ≥0∞ :=
  liminf (fun j => Z (i, nApprox g j, uApprox u j)) atTop

theorem measurable_reconF {m : ℕ} (i : UIdx d m) :
    Measurable fun p : ℝ × C(PBall d (profR d), ℝ) × MarkSp d m => reconF p.2.2 i p.1 p.2.1 := by
  refine Measurable.liminf fun j => ?_
  have hF : Measurable fun q : MarkSp d m × (ℕ × ℚ) => q.1 (i, q.2.1, q.2.2) :=
    measurable_from_prod_countable_left fun y => measurable_pi_apply (i, y.1, y.2)
  exact hF.comp (measurable_snd.snd.prodMk (((Cube.measurable_nApprox j).comp measurable_snd.fst).prodMk
    ((measurable_uApprox j).comp measurable_fst)))

theorem reconF_markMapF {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d} {m : ℕ} (hm : 0 < m) {k : DistRd d}
    (hk : IsGoodField ξ D k) (i : UIdx d m) (u : ℝ) (g : C(PBall d (profR d), ℝ)) :
    reconF (markMapF D ξ m k) i u g = flog ξ (D (addFun k (extendP profR_pos g))) (ucorner m i) (uside m i) u := by
  have hs := Cube.uside_pos hm i
  have hW : ∀ (g : C(PBall d (profR d), ℝ)) x y, ENNReal.ofReal ((D (addFun k (extendP profR_pos g))).1 (x, y)) =
      weylScale ξ (extendP profR_pos g) (D k) x y := fun g x y => (hk.weyl _ x y).symm
  have ht := tendsto_flog_profile (Df := fun g => D (addFun k (extendP profR_pos g))) profR_pos hξ hW
    (fun g => hk.length _) (ucorner m i) hs (Cube.tendsto_gseq_nApprox g) (tendsto_uApprox u)
  unfold reconF
  refine Tendsto.liminf_eq (ht.congr fun j => ?_)
  rfl

/-- `ψ̃_u = F̃_u([0,1]^d) − Σ_{children} F̃_u(C')` (log-uniform smoothing). -/
def psiL (ξ : ℝ) (m : ℕ) (D : ContMetric d) (u : ℝ) : ℝ≥0∞ :=
  flog ξ D 0 1 u - ∑ κ : descIdx d m 1, flog ξ D (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) u

/-- `ψ̃` read from a mark. -/
def psiRecon (m : ℕ) (Z : MarkSp d m) (u : ℝ) (g : C(PBall d (profR d), ℝ)) : ℝ≥0∞ :=
  reconF Z none u g - ∑ κ : descIdx d m 1, reconF Z (some κ) u g

/-- **The characteristic `ψ₀(u, g, Z) = 1_{|u| ≤ K} min(1, ψ̃_u)`** (blueprint A §A13.8 (g), with the cut-off
`ζ = 1_{[-K,K]}`, truncation level `1` and log-uniform smoothing). -/
def psi0 (m : ℕ) (K : ℝ) (u : ℝ) (g : C(PBall d (profR d), ℝ)) (Z : MarkSp d m) : ℝ :=
  if u ∈ Icc (-K) K then (min 1 (psiRecon m Z u g)).toReal else 0

theorem measurable_psiRecon (m : ℕ) :
    Measurable fun p : ℝ × C(PBall d (profR d), ℝ) × MarkSp d m => psiRecon m p.2.2 p.1 p.2.1 :=
  (measurable_reconF none).sub (Finset.measurable_sum _ fun κ _ => measurable_reconF (some κ))

theorem measurable_psi0 (m : ℕ) (K : ℝ) :
    Measurable fun p : ℝ × C(PBall d (profR d), ℝ) × MarkSp d m => psi0 m K p.1 p.2.1 p.2.2 := by
  unfold psi0
  refine Measurable.ite (measurableSet_Icc.preimage measurable_fst) ?_ measurable_const
  exact (measurable_const.min (measurable_psiRecon m)).ennreal_toReal

theorem psi0_nonneg (m : ℕ) (K u : ℝ) (g : C(PBall d (profR d), ℝ)) (Z : MarkSp d m) : 0 ≤ psi0 m K u g Z := by
  unfold psi0; split_ifs <;> simp

theorem psi0_le_one (m : ℕ) (K u : ℝ) (g : C(PBall d (profR d), ℝ)) (Z : MarkSp d m) : psi0 m K u g Z ≤ 1 := by
  unfold psi0
  split_ifs
  · have : min (1 : ℝ≥0∞) (psiRecon m Z u g) ≤ 1 := min_le_left _ _
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top this
    simpa using h2
  · norm_num

theorem psi0_eq_zero_of_notMem (m : ℕ) {K u : ℝ} (hu : u ∉ Icc (-K) K) (g : C(PBall d (profR d), ℝ))
    (Z : MarkSp d m) : psi0 m K u g Z = 0 := by
  unfold psi0; simp [hu]

/-- **The mark evaluates `ψ₀`**: on a good field `k`, `ψ₀(u, g, markMapF k) = 1_{|u|≤K} min(1, ψ̃_u(D_{k+g}))`. -/
theorem psi0_markMapF {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d} {m : ℕ} (hm : 0 < m) {k : DistRd d}
    (hk : IsGoodField ξ D k) (K u : ℝ) (g : C(PBall d (profR d), ℝ)) :
    psi0 m K u g (markMapF D ξ m k) = if u ∈ Icc (-K) K then
      (min 1 (psiL ξ m (D (addFun k (extendP profR_pos g))) u)).toReal else 0 := by
  unfold psi0 psiRecon psiL
  simp only [reconF_markMapF hξ hm hk]
  rfl

/-! ## The marks of §13 for `ψ₀` -/

section Marks

variable {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Locality of one free-core mark coordinate**. -/
theorem exists_local_flog (hD : IsStrongExpMetric d ξ Q D) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) {V : TopologicalSpace.Opens (Rd d)} {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s)
    (hUV : tripleCube a s ⊆ (V : Set (Rd d))) (f : C(Rd d, ℝ)) (q : ℝ) :
    ∃ G : DistOn V → ℝ≥0∞, Measurable G ∧
      (fun ω => flog ξ (D (addFun (h ω) f)) a s q) =ᵐ[P] fun ω => G (restrictTo V (h ω)) := by
  obtain ⟨G, hG, hGae⟩ := exists_local_fcount (P := P) hD hh hs hUV f
  refine ⟨fun Z => ∫⁻ w in Icc (0 : ℝ) 1, (G (Z, Real.exp (ξ * (q + w))) : ℝ≥0∞), ?_, ?_⟩
  · have h1 : Measurable fun p : DistOn V × ℝ => (G (p.1, Real.exp (ξ * (q + p.2))) : ℝ≥0∞) :=
      measurable_from_top.comp (hG.comp (measurable_fst.prodMk
        (Real.measurable_exp.comp (measurable_const.mul (measurable_const.add measurable_snd)))))
    exact h1.lintegral_prod_right'
  filter_upwards [hGae] with ω hω
  simp only [flog, hω]

/-- The free-core marks of §13: `Z^F_n(x) = markMapF(X'_{t_n, x})`, `t_n = t₀ + nℓ`. -/
def fineMarkF [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) (D : DistRd d → ContMetric d) (ξ : ℝ) (m : ℕ)
    (t₀ ℓ : ℝ) (n : ℕ) (x : Rd d) (ω : Ω) : MarkSp d m :=
  markMapF D ξ m (fineShift P W (t₀ + n * ℓ) x ω)

/-- **The free-core mark law** `ν^F = law(markMapF X)`, `X` the fine field. -/
def markLawF [NeZero d] (D : DistRd d → ContMetric d) (ξ : ℝ) (m : ℕ) : Measure (MarkSp d m) :=
  (fieldXLaw d).map (markMapF D ξ m)

instance [NeZero d] (D : DistRd d → ContMetric d) (ξ : ℝ) (m : ℕ) : IsProbabilityMeasure (markLawF D ξ m) := by
  unfold markLawF
  infer_instance

/-- **The free-core marks satisfy (Z1)–(Z3)** (radius `profR d + 2`, law `markLawF D ξ m`). -/
theorem isLocalMarks_fineMarkF [NeZero d] (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {m : ℕ}
    (hm : 0 < m) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 ≤ ℓ) :
    IsLocalMarks P W (profR d + 2) t₀ ℓ (fineMarkF P W D ξ m t₀ ℓ) (markLawF D ξ m) := by
  have := hW.isProbabilityMeasure
  have ht : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  refine ⟨fun n => ?_, fun n x => ?_, fun n x => ?_⟩
  · exact (measurable_markMapF hD.measurable ξ m).comp (MinkowskiContent.Field.measurable_fineShift_uncurry hW _)
  · refine Cube.measurable_pi_ennreal_of (mα := wnsSigma P W _ _) fun p => ?_
    obtain ⟨G, hG, hGae⟩ := exists_local_flog (P := P) hD (MinkowskiContent.Field.isLGFPlusCont_fineShift hW
      (t₀ + n * ℓ) x) (V := markDom d) (Cube.uside_pos hm p.1) (Cube.tripleCube_ucorner_subset hm p.1)
      (extendP profR_pos (gseq d p.2.1)) (p.2.2 : ℝ)
    refine Cube.measurable_wnsSigma_of_ae_eq ?_ ?_ hGae
    · exact (measurable_pi_apply p).comp ((measurable_markMapF hD.measurable ξ m).comp
        (MinkowskiContent.Field.measurable_fineShift hW _ x))
    · exact hG.comp (MinkowskiContent.Profile.measurable_mark_wnsSigma hW (ht n) (R₀ := profR d)
        (subset_refl _) (by linarith) x)
  · rw [markLawF, ← MinkowskiContent.Field.map_fineShift_eq_fieldXLaw hW (ht n) x,
      Measure.map_map (measurable_markMapF hD.measurable ξ m) (MinkowskiContent.Field.measurable_fineShift hW _ x)]
    rfl

end Marks

end MinkowskiContent.Positivity
