import PositiveQMetric.Field.Mollifier
import PositiveQMetric.Field.CoarseAssembly
import HigherDimLQGMetric.Field.Bump
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smoothness of the mollified distribution `h * ρ_ε`

SV-01.17, first sentence: "For any distribution `g` and `ε > 0`, `h_ε(x) = g(ρ_{ε,x})` is
smooth." (The paper itself only uses continuity, F-0's `continuous_mollify`.)

Route: for a test `u` and a direction `e`, the difference quotients of the translates
`y ↦ u(y - x - t e)` converge, in the test-function topology, to the translate of
`-∂_e u`. This is proved with the library's criterion `HigherDimLQGMetric.continuous_testFamK`
(a family supported in one compact set whose derivatives of every order are jointly continuous
is continuous into `𝓓_K`), applied to the difference-quotient family over a clamped
parameter. Joint continuity at `t = 0` uses the one-dimensional mean value inequality and the
continuity of `D(D^i u)`; identifying the limit needs the symmetry of iterated derivatives of
a smooth function (`iteratedFDeriv_snoc_eq_cons`, proved from second-order symmetry). Then
F-0's `contDiff_of_continuous_coordinate_derivatives` gives smoothness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter Topology Metric TopologicalSpace Function

namespace PositiveQMetric.S01

section Symmetry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem fderiv_apply_multi {n : ℕ} {g : E → E [×n]→L[ℝ] F} {w : E}
    (hg : DifferentiableAt ℝ g w) (m : Fin n → E) (a : E) :
    fderiv ℝ (fun z => g z m) w a = fderiv ℝ g w a m :=
  fderiv_continuousMultilinear_apply_const_apply hg m a

/-- Moving the last vector to the front does not change the iterated derivative of a smooth
function (symmetry, from second-order symmetry by induction). -/
theorem iteratedFDeriv_snoc_eq_cons :
    ∀ (i : ℕ) (f : E → F), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ (w : E) (m : Fin i → E)
      (e : E), iteratedFDeriv ℝ (i + 1) f w (Fin.snoc m e) =
        iteratedFDeriv ℝ (i + 1) f w (Fin.cons e m)
  | 0, f, hf, w, m, e => by
    congr 1
    funext j
    fin_cases j
    rfl
  | i + 1, f, hf, w, m, e => by
    have hdiff : ∀ k : ℕ, Differentiable ℝ (iteratedFDeriv ℝ k f) := fun k =>
      hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
    set a := m 0
    set t := Fin.tail m
    have hm : m = Fin.cons a t := (Fin.cons_self_tail m).symm
    have h1 : iteratedFDeriv ℝ (i + 2) f w (Fin.snoc m e) =
        iteratedFDeriv ℝ (i + 2) f w (Fin.cons a (Fin.cons e t)) := by
      rw [hm, ← Fin.cons_snoc_eq_snoc_cons]
      rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
      simp only [Fin.cons_zero, Fin.tail_cons]
      have hfun : (fun z => iteratedFDeriv ℝ (i + 1) f z (Fin.snoc t e)) =
          (fun z => iteratedFDeriv ℝ (i + 1) f z (Fin.cons e t)) := by
        funext z
        exact iteratedFDeriv_snoc_eq_cons i f hf z t e
      rw [← fderiv_apply_multi (hdiff (i + 1) w), hfun, fderiv_apply_multi (hdiff (i + 1) w)]
    have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iteratedFDeriv ℝ i f) :=
      hf.iteratedFDeriv_right (by exact_mod_cast le_top)
    have hsymm : IsSymmSndFDerivAt ℝ (iteratedFDeriv ℝ i f) w :=
      hg.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
    have hswap : ∀ b c : E, iteratedFDeriv ℝ (i + 2) f w (Fin.cons b (Fin.cons c t)) =
        fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ i f)) w b c t := by
      intro b c
      rw [iteratedFDeriv_succ_apply_left]
      simp only [Fin.cons_zero, Fin.tail_cons]
      have hfun : (fun z => iteratedFDeriv ℝ (i + 1) f z (Fin.cons c t)) =
          fun z => fderiv ℝ (iteratedFDeriv ℝ i f) z c t := by
        funext z
        rw [iteratedFDeriv_succ_apply_left]
        simp only [Fin.cons_zero, Fin.tail_cons]
      rw [← fderiv_apply_multi (hdiff (i + 1) w), hfun]
      have hd2 : Differentiable ℝ (fderiv ℝ (iteratedFDeriv ℝ i f)) :=
        (hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable (by norm_num)
      have hc : fderiv ℝ (fun z => fderiv ℝ (iteratedFDeriv ℝ i f) z c t) w b =
          fderiv ℝ (fun z => fderiv ℝ (iteratedFDeriv ℝ i f) z c) w b t :=
        fderiv_apply_multi ((hd2 w).clm_apply (differentiableAt_const c)) t b
      rw [hc]
      rw [fderiv_clm_apply (hd2 w) (differentiableAt_const c)]
      simp
    rw [h1, hswap, hsymm.eq, ← hswap, hm]

/-- The `i`-th derivative of the directional derivative `z ↦ Du(z) e` is the directional
derivative of `D^i u` in direction `e`. -/
theorem iteratedFDeriv_fderiv_apply_eq {u : E → F} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (e : E) (i : ℕ) (w : E) :
    iteratedFDeriv ℝ i (fun z => fderiv ℝ u z e) w = fderiv ℝ (iteratedFDeriv ℝ i u) w e := by
  have hDu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ u) :=
    hu.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by exact_mod_cast le_rfl)
  have hcomp : (fun z => fderiv ℝ u z e) =
      (ContinuousLinearMap.apply ℝ F e) ∘ fderiv ℝ u := rfl
  ext m
  rw [hcomp, (ContinuousLinearMap.apply ℝ F e).iteratedFDeriv_comp_left hDu.contDiffAt
    (by exact_mod_cast le_top)]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, comp_apply,
    ContinuousLinearMap.apply_apply]
  have hR := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := u) (x := w) (Fin.snoc m e)
  simp only [Fin.init_snoc, Fin.snoc_last] at hR
  rw [← hR, iteratedFDeriv_snoc_eq_cons i u hu w m e, iteratedFDeriv_succ_apply_left]
  simp only [Fin.cons_zero, Fin.tail_cons]

end Symmetry

variable {d : ℕ}

/-- The translate `y ↦ u(y - x)` of a test. -/
def transTest (u : Test d) (x : Space d) : Test d where
  toFun y := u (y - x)
  contDiff' := u.contDiff.comp (contDiff_id.sub contDiff_const)
  hasCompactSupport' := u.hasCompactSupport.comp_homeomorph (Homeomorph.subRight x)
  tsupport_subset' := subset_univ _

@[simp] theorem transTest_apply (u : Test d) (x y : Space d) : transTest u x y = u (y - x) :=
  rfl

/-- The test `z ↦ -Du(z) e`. -/
def derivTest (u : Test d) (e : Space d) : Test d where
  toFun z := -(fderiv ℝ u z e)
  contDiff' := ((u.contDiff.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞))
    (by exact_mod_cast le_rfl)).clm_apply contDiff_const).neg
  hasCompactSupport' := (u.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left
    (g := fun L : Space d →L[ℝ] ℝ => -(L e)) (by simp)
  tsupport_subset' := subset_univ _

@[simp] theorem derivTest_apply (u : Test d) (e z : Space d) :
    derivTest u e z = -(fderiv ℝ u z e) := rfl

/-- Translation is continuous into the test-function space. -/
theorem continuous_transTest (u : Test d) : Continuous (transTest u) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).1
    u.hasCompactSupport.isCompact.isBounded
  let S := Metric.closedBall x₀ 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K : Compacts (Space d) :=
    ⟨Metric.closedBall 0 (‖x₀‖ + max R 0 + 2), isCompact_closedBall _ _⟩
  have hs : ∀ x : S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y => u (y + -(x : Space d))) :=
    fun x => u.contDiff.comp (contDiff_id.add contDiff_const)
  have hK : ∀ x : S, ∀ y ∉ (K : Set (Space d)), u (y + -(x : Space d)) = 0 := by
    intro x y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hg : ‖y + -(x : Space d)‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have hx : ‖(x : Space d) - x₀‖ ≤ 1 := by
      rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp x.2
    have hy' : ‖x₀‖ + max R 0 + 2 < ‖y‖ := by simpa [K] using hy
    have htri : ‖y‖ ≤ ‖y + -(x : Space d)‖ + ‖(x : Space d) - x₀‖ + ‖x₀‖ := by
      calc ‖y‖ = ‖(y + -(x : Space d)) + ((x : Space d) - x₀) + x₀‖ := by
            congr 1; abel
        _ ≤ _ := norm_add₃_le
    linarith [le_max_left R 0]
  have hD : ∀ i : ℕ, Continuous fun p : S × Space d =>
      iteratedFDeriv ℝ i (fun y => u (y + -(p.1 : Space d))) p.2 := by
    intro i
    simp_rw [iteratedFDeriv_comp_add_right]
    exact (u.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_snd.add (continuous_subtype_val.comp continuous_fst).neg)
  have hc := HigherDimLQGMetric.continuous_testFamK K
    (fun (x : S) y => u (y + -(x : Space d))) hs hK hD
  have he : (fun x : S => transTest u (x : Space d)) =
      HigherDimLQGMetric.ofSuppRd K ∘ HigherDimLQGMetric.testFamK K _ hs hK := by
    funext x
    apply TestFunction.ext
    intro y
    change u (y - (x : Space d)) = u (y + -(x : Space d))
    rw [sub_eq_add_neg]
  have hlocal : Continuous fun x : S => transTest u (x : Space d) := by
    rw [he]
    exact (HigherDimLQGMetric.ofSuppRd K).continuous.comp hc
  exact (continuousOn_iff_continuous_domRestrict.mpr hlocal).continuousAt
    (Metric.closedBall_mem_nhds _ one_pos)

/-- The clamp of a real parameter to `[-1,1]`. -/
def clampOne (t : ℝ) : ℝ := max (-1) (min t 1)

theorem continuous_clampOne : Continuous clampOne :=
  continuous_const.max (continuous_id.min continuous_const)

theorem abs_clampOne_le (t : ℝ) : |clampOne t| ≤ 1 := by
  unfold clampOne
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)

theorem clampOne_of_abs_le {t : ℝ} (ht : |t| ≤ 1) : clampOne t = t := by
  unfold clampOne
  rw [abs_le] at ht
  rw [min_eq_left ht.2, max_eq_right ht.1]

/-- The difference-quotient family of translates, with the derivative test at `s = 0`. -/
def dqFamily (u : Test d) (x e : Space d) (s : ℝ) (y : Space d) : ℝ :=
  if s = 0 then derivTest u e (y - x) else s⁻¹ * (u (y - (x + s • e)) - u (y - x))

theorem contDiff_dqFamily (u : Test d) (x e : Space d) (s : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (dqFamily u x e s) := by
  by_cases hs : s = 0
  · have : dqFamily u x e s = fun y => derivTest u e (y - x) := by
      funext y; simp [dqFamily, hs]
    rw [this]
    exact (derivTest u e).contDiff.comp (contDiff_id.sub contDiff_const)
  · have : dqFamily u x e s = fun y => s⁻¹ * (u (y - (x + s • e)) - u (y - x)) := by
      funext y; simp [dqFamily, hs]
    rw [this]
    exact contDiff_const.mul ((u.contDiff.comp (contDiff_id.sub contDiff_const)).sub
      (u.contDiff.comp (contDiff_id.sub contDiff_const)))

theorem iteratedFDeriv_dqFamily_ne (u : Test d) (x e : Space d) {s : ℝ} (hs : s ≠ 0)
    (i : ℕ) (y : Space d) :
    iteratedFDeriv ℝ i (dqFamily u x e s) y = s⁻¹ • (iteratedFDeriv ℝ i u (y - (x + s • e)) -
      iteratedFDeriv ℝ i u (y - x)) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Space d => u (y - (x + s • e))) :=
    u.contDiff.comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Space d => u (y - x)) :=
    u.contDiff.comp (contDiff_id.sub contDiff_const)
  have : dqFamily u x e s = s⁻¹ • ((fun y => u (y - (x + s • e))) - (fun y => u (y - x))) := by
    funext y; simp [dqFamily, hs, smul_eq_mul]
  have h12 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      ((fun y : Space d => u (y - (x + s • e))) - (fun y : Space d => u (y - x))) := h1.sub h2
  rw [this, iteratedFDeriv_const_smul_apply (h12.contDiffAt.of_le
      (by exact_mod_cast le_top)),
    iteratedFDeriv_sub_apply (h1.contDiffAt.of_le (by exact_mod_cast le_top))
      (h2.contDiffAt.of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_comp_sub, iteratedFDeriv_comp_sub]

theorem iteratedFDeriv_dqFamily_zero (u : Test d) (x e : Space d) (i : ℕ) (y : Space d) :
    iteratedFDeriv ℝ i (dqFamily u x e 0) y =
      -(fderiv ℝ (iteratedFDeriv ℝ i u) (y - x) e) := by
  have : dqFamily u x e 0 = -(fun y => fderiv ℝ u (y - x) e) := by
    funext y; simp [dqFamily]
  rw [this, iteratedFDeriv_neg_apply, iteratedFDeriv_comp_sub (f := fun z => fderiv ℝ u z e),
    iteratedFDeriv_fderiv_apply_eq u.contDiff e i]

/-- Joint continuity of all derivatives of the difference-quotient family, including `s = 0`. -/
theorem continuous_iteratedFDeriv_dqFamily (u : Test d) (x e : Space d) (i : ℕ) :
    Continuous fun q : ℝ × Space d => iteratedFDeriv ℝ i (dqFamily u x e q.1) q.2 := by
  set G : Space d → (Space d [×i]→L[ℝ] ℝ) := iteratedFDeriv ℝ i u with hGdef
  have hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G :=
    u.contDiff.iteratedFDeriv_right (by exact_mod_cast le_top)
  have hGd : Differentiable ℝ G := hG.differentiable (by simp)
  have hDGc : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, y₀⟩
  by_cases hs₀ : s₀ ≠ 0
  · have hev : (fun q : ℝ × Space d => iteratedFDeriv ℝ i (dqFamily u x e q.1) q.2) =ᶠ[𝓝 (s₀, y₀)]
        fun q => q.1⁻¹ • (G (q.2 - (x + q.1 • e)) - G (q.2 - x)) := by
      filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds (show (s₀, y₀) ∈
        (fun q : ℝ × Space d => q.1) ⁻¹' {s | s ≠ 0} from hs₀)] with q hq
      exact iteratedFDeriv_dqFamily_ne u x e hq i q.2
    refine ContinuousAt.congr ?_ hev.symm
    apply ContinuousAt.smul (continuousAt_fst.inv₀ hs₀)
    exact (hG.continuous.comp (continuous_snd.sub (continuous_const.add
      (continuous_fst.smul continuous_const)))).continuousAt.sub
      (hG.continuous.comp (continuous_snd.sub continuous_const)).continuousAt
  · push Not at hs₀
    subst hs₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    set w₀ := y₀ - x
    let A : Space d → (Space d [×i]→L[ℝ] ℝ) := fun z => fderiv ℝ G z e
    have hAc : Continuous A := hDGc.clm_apply continuous_const
    set ε' := ε / 4 with hε'
    have hε'0 : 0 < ε' := by positivity
    obtain ⟨η, hη, hηc⟩ := Metric.continuous_iff.1 hAc w₀ ε' hε'0
    refine ⟨η / (‖e‖ + 1), by positivity, ?_⟩
    rintro ⟨s, y⟩ hq
    have hq' : dist s 0 < η / (‖e‖ + 1) ∧ dist y y₀ < η / (‖e‖ + 1) := by
      rw [Prod.dist_eq] at hq
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hq, lt_of_le_of_lt (le_max_right _ _) hq⟩
    have hs : |s| < η / (‖e‖ + 1) := by simpa [Real.dist_eq] using hq'.1
    have hy : ‖y - y₀‖ < η / (‖e‖ + 1) := by simpa [dist_eq_norm] using hq'.2
    set w := y - x
    have hclose : ∀ r : ℝ, |r| ≤ |s| → dist (w - r • e) w₀ < η := by
      intro r hr
      rw [dist_eq_norm]
      have he1 : ‖w - r • e - w₀‖ ≤ ‖y - y₀‖ + |r| * ‖e‖ := by
        calc ‖w - r • e - w₀‖ = ‖(y - y₀) - r • e‖ := by simp [w, w₀]; abel_nf
          _ ≤ ‖y - y₀‖ + ‖r • e‖ := norm_sub_le _ _
          _ = ‖y - y₀‖ + |r| * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs]
      have he2 : |r| * ‖e‖ ≤ η / (‖e‖ + 1) * ‖e‖ :=
        mul_le_mul_of_nonneg_right (hr.trans hs.le) (norm_nonneg _)
      have he3 : ‖y - y₀‖ + η / (‖e‖ + 1) * ‖e‖ < η := by
        have : η / (‖e‖ + 1) + η / (‖e‖ + 1) * ‖e‖ = η := by field_simp; ring
        nlinarith [norm_nonneg e]
      linarith
    have hAw : ‖A w₀ - A w‖ < ε' := by
      have h := hηc w (by simpa using hclose 0 (by simp))
      rw [dist_comm, dist_eq_norm] at h
      exact h
    have htarget : iteratedFDeriv ℝ i (dqFamily u x e (0, y₀).1) (0, y₀).2 = -(A w₀) :=
      iteratedFDeriv_dqFamily_zero u x e i y₀
    rw [htarget, dist_eq_norm]
    by_cases hs0 : s = 0
    · subst hs0
      change ‖iteratedFDeriv ℝ i (dqFamily u x e 0) y - -(A w₀)‖ < ε
      rw [iteratedFDeriv_dqFamily_zero]
      change ‖-(A w) - -(A w₀)‖ < ε
      rw [neg_sub_neg]
      linarith
    · change ‖iteratedFDeriv ℝ i (dqFamily u x e s) y - -(A w₀)‖ < ε
      rw [iteratedFDeriv_dqFamily_ne u x e hs0]
      -- mean value inequality for `φ r = G (w - r e) + r • A w`
      let φ : ℝ → (Space d [×i]→L[ℝ] ℝ) := fun r => G (w - r • e) + r • A w
      let φ' : ℝ → (Space d [×i]→L[ℝ] ℝ) := fun r => A w - A (w - r • e)
      have hφ : ∀ r, HasDerivAt φ (φ' r) r := by
        intro r
        have h1 : HasDerivAt (fun r : ℝ => w - r • e) (-e) r := by
          simpa using ((hasDerivAt_id r).smul_const e).const_sub w
        have h2 := (hGd (w - r • e)).hasFDerivAt.comp_hasDerivAt r h1
        have h3 : HasDerivAt (fun r : ℝ => r • A w) (A w) r := by
          simpa using (hasDerivAt_id r).smul_const (A w)
        have h4 : HasDerivAt (fun r : ℝ => G (w - r • e) + r • A w)
            (fderiv ℝ G (w - r • e) (-e) + A w) r := h2.add h3
        convert h4 using 1
        simp only [φ', A, map_neg]
        abel
      have hbound : ∀ r ∈ uIcc 0 s, ‖φ' r‖ ≤ 2 * ε' := by
        intro r hr
        have hrs : |r| ≤ |s| := by
          rcases (mem_uIcc.1 hr) with h | h
          · rw [abs_of_nonneg h.1]; exact h.2.trans (le_abs_self s)
          · rw [abs_of_nonpos h.2]; exact (neg_le_neg h.1).trans (neg_le_abs s)
        have hA : ‖A (w - r • e) - A w₀‖ < ε' := by
          have h := hηc (w - r • e) (hclose r hrs)
          rw [dist_eq_norm] at h
          exact h
        calc ‖φ' r‖ = ‖(A w - A w₀) - (A (w - r • e) - A w₀)‖ := by
              simp only [φ']; congr 1; abel
          _ ≤ ‖A w - A w₀‖ + ‖A (w - r • e) - A w₀‖ := norm_sub_le _ _
          _ ≤ 2 * ε' := by rw [norm_sub_rev] at hAw; linarith
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := φ) (f' := φ') (fun r _ => (hφ r).hasDerivWithinAt) hbound (convex_uIcc 0 s)
        left_mem_uIcc right_mem_uIcc
      have hφs : φ s - φ 0 = (G (w - s • e) - G w) + s • A w := by
        simp only [φ, zero_smul, sub_zero, add_zero]
        abel
      rw [hφs, sub_zero] at hmv
      have hsabs : 0 < |s| := abs_pos.2 hs0
      have hkey : ‖s⁻¹ • (G (w - s • e) - G w) + A w‖ ≤ 2 * ε' := by
        have h' : s⁻¹ • (G (w - s • e) - G w) + A w =
            s⁻¹ • ((G (w - s • e) - G w) + s • A w) := by
          rw [smul_add, smul_smul, inv_mul_cancel₀ hs0, one_smul]
        rw [h', norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ hsabs]
        rw [Real.norm_eq_abs] at hmv
        linarith
      have hw : y - (x + s • e) = w - s • e := by simp [w]; abel
      rw [hw]
      calc ‖s⁻¹ • (G (w - s • e) - G w) - -(A w₀)‖
          = ‖(s⁻¹ • (G (w - s • e) - G w) + A w) + (A w₀ - A w)‖ := by
            congr 1; abel
        _ ≤ ‖s⁻¹ • (G (w - s • e) - G w) + A w‖ + ‖A w₀ - A w‖ := norm_add_le _ _
        _ < ε := by linarith

/-- The difference quotients of translates converge to the translate of the derivative test, so
for every distribution `T`, `t ↦ T(u(· - x - t e))` has derivative `T(-(∂_e u)(· - x))` at `0`. -/
theorem hasDerivAt_transTest (T : Distribution d) (u : Test d) (x e : Space d) :
    HasDerivAt (fun t : ℝ => T (transTest u (x + t • e)))
      (T (transTest (derivTest u e) x)) 0 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).1
    u.hasCompactSupport.isCompact.isBounded
  let Ψ : ℝ → Space d → ℝ := fun t => dqFamily u x e (clampOne t)
  let K : Compacts (Space d) :=
    ⟨Metric.closedBall 0 (max R 0 + ‖x‖ + ‖e‖ + 1), isCompact_closedBall _ _⟩
  have hs : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Ψ t) := fun t =>
    contDiff_dqFamily u x e (clampOne t)
  have hfar : ∀ (y z : Space d), y ∉ (K : Set (Space d)) → ‖z‖ ≤ ‖e‖ → R < ‖y - x - z‖ := by
    intro y z hy hz
    have hy' : max R 0 + ‖x‖ + ‖e‖ + 1 < ‖y‖ := by simpa [K] using hy
    have htri : ‖y‖ ≤ ‖y - x - z‖ + ‖x‖ + ‖z‖ := by
      calc ‖y‖ = ‖(y - x - z) + x + z‖ := by congr 1; abel
        _ ≤ _ := norm_add₃_le
    linarith [le_max_left R 0, norm_nonneg e]
  have hu0 : ∀ z : Space d, R < ‖z‖ → u z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  have hK : ∀ t, ∀ y ∉ (K : Set (Space d)), Ψ t y = 0 := by
    intro t y hy
    have hc := abs_clampOne_le t
    change dqFamily u x e (clampOne t) y = 0
    by_cases h0 : clampOne t = 0
    · rw [dqFamily, if_pos h0, derivTest_apply]
      have hnot : y - x ∉ tsupport (u : Space d → ℝ) := by
        intro hmem
        have h1 := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right] at h1
        have h2 := hfar y 0 hy (by simp)
        rw [sub_zero] at h2
        linarith
      have hz : fderiv ℝ u (y - x) = 0 := by
        by_contra hne
        exact hnot (support_fderiv_subset ℝ hne)
      rw [hz]; simp
    · rw [dqFamily, if_neg h0]
      have hz1 : ‖clampOne t • e‖ ≤ ‖e‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |clampOne t| * ‖e‖ ≤ 1 * ‖e‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
          _ = ‖e‖ := one_mul _
      have h1 : u (y - (x + clampOne t • e)) = 0 := by
        apply hu0
        have := hfar y (clampOne t • e) hy hz1
        simpa [sub_sub] using this
      have h2 : u (y - x) = 0 := by
        apply hu0
        have := hfar y 0 hy (by simp)
        simpa using this
      rw [h1, h2]; simp
  have hD : ∀ i : ℕ, Continuous fun p : ℝ × Space d => iteratedFDeriv ℝ i (Ψ p.1) p.2 :=
    fun i => (continuous_iteratedFDeriv_dqFamily u x e i).comp
      (continuous_clampOne.prodMap continuous_id)
  have hc := HigherDimLQGMetric.continuous_testFamK K Ψ hs hK hD
  let Φ : ℝ → Test d := fun t =>
    HigherDimLQGMetric.ofSuppRd K (HigherDimLQGMetric.testFamK K Ψ hs hK t)
  have hΦc : Continuous Φ := (HigherDimLQGMetric.ofSuppRd K).continuous.comp hc
  have hΦ0 : Φ 0 = transTest (derivTest u e) x := by
    apply TestFunction.ext
    intro y
    change dqFamily u x e (clampOne 0) y = derivTest u e (y - x)
    have h0 : clampOne 0 = 0 := clampOne_of_abs_le (by simp)
    rw [h0, dqFamily, if_pos rfl]
  have hΦt : ∀ t : ℝ, t ≠ 0 → |t| ≤ 1 →
      T (Φ t) = t⁻¹ * (T (transTest u (x + t • e)) - T (transTest u x)) := by
    intro t ht ht1
    have hfun : Φ t = t⁻¹ • (transTest u (x + t • e) - transTest u x) := by
      apply TestFunction.ext
      intro y
      change dqFamily u x e (clampOne t) y = _
      rw [clampOne_of_abs_le ht1, dqFamily, if_neg ht]
      rfl
    rw [hfun, map_smul, map_sub, smul_eq_mul]
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun t => T (Φ t)) (𝓝[≠] 0) (𝓝 (T (transTest (derivTest u e) x))) := by
    rw [← hΦ0]
    exact ((T.continuous.comp hΦc).tendsto 0).mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  have hball : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| ≤ 1 := by
    apply nhdsWithin_le_nhds
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
    simpa [Real.dist_eq] using ht
  filter_upwards [self_mem_nhdsWithin, hball] with t ht0 ht1
  rw [hΦt t ht0 ht1, slope_def_field]
  simp only [zero_smul, add_zero, sub_zero]
  rw [div_eq_inv_mul]

/-- The iterated coordinate derivative tests `∂^v u` (with the sign convention of
`derivTest`). -/
def iterDerivTest (u : Test d) : (n : ℕ) → (Fin n → Fin d) → Test d
  | 0, _ => u
  | n + 1, v => derivTest (iterDerivTest u n (Fin.tail v)) (WithLp.toLp 2 (Pi.single (v 0) 1))

theorem iterDerivTest_cons (u : Test d) (n : ℕ) (i : Fin d) (v : Fin n → Fin d) :
    iterDerivTest u (n + 1) (Fin.cons i v) =
      derivTest (iterDerivTest u n v) (WithLp.toLp 2 (Pi.single i 1)) := by
  simp only [iterDerivTest, Fin.tail_cons, Fin.cons_zero]

/-- For every distribution `T` and test `u`, `x ↦ T(u(· - x))` is smooth. -/
theorem contDiff_pair_transTest (T : Distribution d) (u : Test d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => T (transTest u x)) := by
  let F : (n : ℕ) → (Fin n → Fin d) → Space d → ℝ :=
    fun n v x => T (transTest (iterDerivTest u n v) x)
  have hC : ∀ n v, Continuous (F n v) := fun n v =>
    T.continuous.comp (continuous_transTest _)
  have hD : ∀ n v i x, HasDerivAt
      (fun t : ℝ => F n v (x + t • WithLp.toLp 2 (Pi.single i (1 : ℝ))))
      (F (n + 1) (Fin.cons i v) x) 0 := by
    intro n v i x
    change HasDerivAt _ (T (transTest (iterDerivTest u (n + 1) (Fin.cons i v)) x)) 0
    rw [iterDerivTest_cons]
    exact hasDerivAt_transTest T (iterDerivTest u n v) x _
  exact contDiff_of_continuous_coordinate_derivatives F hC hD

/-- SV-01.17, first clause: for every distribution `g` and every scale, the mollified field
`x ↦ g(ρ_{ε,x})` is smooth. -/
theorem sv01_17_contDiff_mollify (ρ : Mollifier d) (ε : Scale) (g : Distribution d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollify ρ ε g) := by
  have h : mollify ρ ε g = fun x => g (transTest (mollifierTest ρ ε 0) x) := by
    funext x
    change g (mollifierTest ρ ε x) = g (transTest (mollifierTest ρ ε 0) x)
    congr 1
    apply TestFunction.ext
    intro y
    simp only [transTest_apply, mollifierTest_apply, zero_sub, neg_sub]
  rw [h]
  exact contDiff_pair_transTest g _

#print axioms iteratedFDeriv_snoc_eq_cons
#print axioms continuous_transTest
#print axioms continuous_iteratedFDeriv_dqFamily
#print axioms hasDerivAt_transTest
#print axioms contDiff_pair_transTest
#print axioms sv01_17_contDiff_mollify

end PositiveQMetric.S01
