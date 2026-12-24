import ChargeContinuity.SkelCDef
import NonposCharge.Proofs.S07LipMark

/-!
# `StC5`, part 1: the bound on the sections of a target

`exists_slice`: for the target `(z_i, j_i, J_i, W_i)` and a shift `v` of the noise there is a measurable `S` on `ℝ` with
`|v_{m+l}(x) - v_m(z_i)| ≤ S(τ)` for ALL `l ≥ 0`, `x ∈ W_i`, `x_{j_i} = τ ∈ J_i`, and `∫_{J_i} S ≤ C |J_i| ‖v‖`, `C = C(d,K)`.
So no measurable choice of points of a graph is needed, the graph may be any set, and `v` may charge all scales.
The analytic input is `NonposCharge.Proofs.lintegral_sup_inner_le` (maximal inequality) and `abs_inner_windowKer_le` (Gram kernel).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric
open NonposCharge.Proofs (sec sec_same sec_ne sec_self windowKer)
open NonposCharge.Proofs.Mean (Fld kf)
open HigherDimLFPP.DGZ (cbox)
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped ENNReal NNReal RealInnerProductSpace

namespace ChargeContinuity.C5

variable {d : ℕ}

theorem msh_eq (m : ℕ) : msh m = (2 : ℝ) ^ (-(m : ℝ)) := by
  rw [msh, inv_pow, Real.rpow_neg two_pos.le, Real.rpow_natCast]

/-- the increment of the shift is the inner product with the window kernel -/
theorem inner_windowKer (K : NoiseKernel d) (v : WhiteNoiseIndex d) (m l : ℕ) (z x : Space d) :
    ⟪v, windowKer K m z l x⟫ = kf K v (m + l) x - kf K v m z := by
  rw [windowKer, inner_sub_right]; rfl

/-- **The bound on the sections.** -/
theorem exists_slice [NeZero d] (K : NoiseKernel d) : ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (T : Tgt d) (i : Fin 2) (v : WhiteNoiseIndex d), ∃ S : ℝ → ℝ≥0∞, Measurable S ∧
    (∀ x ∈ T.W m i, x (T.j i) ∈ T.J m i → ∀ l : ℕ, ENNReal.ofReal |kf K v (m + l) x - kf K v m (T.z i)| ≤ S (x (T.j i))) ∧
    ∫⁻ s in T.J m i, S s ≤ ENNReal.ofReal (C * ‖v‖) * volume (T.J m i) := by
  obtain ⟨C, hC, hG⟩ := NonposCharge.Proofs.abs_inner_windowKer_le K (ρ := √(d : ℝ) * 3) (by positivity)
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (NeZero.one_le)
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd
  refine ⟨C + Real.log d + 5, by positivity, fun m T i v => ?_⟩
  set z := T.z i with hz
  set j := T.j i with hj
  have hr : 0 < msh m := msh_pos m
  set lo : ℝ := z j + T.s i * (msh m / (2 * d)) - msh m / (4 * d) with hlo
  set hi : ℝ := z j + T.s i * (msh m / (2 * d)) + msh m / (4 * d) with hhi
  have hJ : T.J m i = Icc lo hi := by rw [Tgt.J, Real.closedBall_eq_Icc]
  have hlen : 2 * (hi - lo) = msh m / d := by rw [hlo, hhi]; field_simp; ring
  have hq : 0 < msh m / (4 * d) := msh_div_pos m (by norm_num)
  have hlt : lo < hi := by rw [hlo, hhi]; linarith
  have hW : ∀ x : Space d, x ∈ T.W m i ↔ ∀ k, |x k - z k| ≤ 2 * msh m := fun x => Iff.rfl
  have hdiv : msh m / (4 * d) ≤ msh m / 4 := by
    rw [mul_comm, ← div_div]; exact div_le_div_of_nonneg_right (div_le_self hr.le hd) (by norm_num)
  have hhalf : msh m / (2 * d) * d = msh m / 2 := by field_simp
  have hhp : 0 < msh m / (2 * d) := msh_div_pos m (by norm_num)
  have hdev : ∀ τ ∈ Icc lo hi, |τ - z j - T.s i * (msh m / (2 * d))| ≤ msh m / 4 := fun τ h => by
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  rcases le_or_gt |T.s i| (5 * d) with hs | hs
  swap
  · -- the interval is outside the cube: no section
    refine ⟨fun _ => 0, measurable_const, fun x hx hxJ l => ?_, by simp⟩
    exfalso
    rw [hJ] at hxJ
    have h1 := hdev _ hxJ
    have h2 := (hW x).1 hx j
    have h3 : 5 / 2 * msh m < |T.s i * (msh m / (2 * d))| := by
      rw [abs_mul, abs_of_pos hhp]; nlinarith
    have h4 : |T.s i * (msh m / (2 * d))| ≤ |x j - z j| + |x j - z j - T.s i * (msh m / (2 * d))| := by
      have := abs_sub (x j - z j) (x j - z j - T.s i * (msh m / (2 * d))); rwa [sub_sub_cancel] at this
    linarith
  -- the points `sec j q τ`, `q ∈ W`, `τ ∈ J`, are in the cube of radius `3·2^{-m}`
  have hin : ∀ q ∈ T.W m i, ∀ τ ∈ Icc lo hi, ‖sec j q τ - z‖ ≤ √(d : ℝ) * 3 * (2 : ℝ) ^ (-(m : ℝ)) := by
    intro q hq' τ hτ
    rw [← msh_eq, mul_assoc]
    refine NonposCharge.Proofs.norm_le_of_forall_abs_le (by positivity) fun k => ?_
    rw [PiLp.sub_apply]
    by_cases hk : k = j
    · rw [hk, sec_same]
      have h1 := hdev τ hτ
      have h3 : |T.s i * (msh m / (2 * d))| ≤ 5 / 2 * msh m := by
        rw [abs_mul, abs_of_pos hhp]; nlinarith
      have h4 : |τ - z j| ≤ |τ - z j - T.s i * (msh m / (2 * d))| + |T.s i * (msh m / (2 * d))| := by
        have := abs_add_le (τ - z j - T.s i * (msh m / (2 * d))) (T.s i * (msh m / (2 * d))); rwa [sub_add_cancel] at this
      linarith
    · rw [sec_ne hk]; exact ((hW q).1 hq' k).trans (by linarith)
  obtain ⟨D, hDw, hDc, hD⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (T.W m i)).exists_countable_dense_subset
  have := hDc.to_subtype
  set κ : D × ℕ → ℝ → WhiteNoiseIndex d := fun p τ => windowKer K m z p.2 (sec j p.1 τ) with hκ
  have hκc : ∀ p, Continuous (κ p) := fun p =>
    (NonposCharge.Proofs.continuous_windowKer K m z p.2).comp (by unfold sec; fun_prop)
  have hterm : ∀ p, Measurable fun τ => ENNReal.ofReal |⟪v, κ p τ⟫| := fun p =>
    (((innerSL ℝ v).continuous.comp (hκc p)).abs.measurable).ennreal_ofReal
  refine ⟨fun τ => ⨆ p, ENNReal.ofReal |⟪v, κ p τ⟫|, .iSup hterm, fun x hx _ l => ?_, ?_⟩
  · have hcl : IsClosed {q : Space d | ENNReal.ofReal |⟪v, windowKer K m z l (sec j q (x j))⟫| ≤ ⨆ p, ENNReal.ofReal |⟪v, κ p (x j)⟫|} := by
      refine isClosed_le (ENNReal.continuous_ofReal.comp (((innerSL ℝ v).continuous.comp
        ((NonposCharge.Proofs.continuous_windowKer K m z l).comp ?_)).abs)) continuous_const
      unfold sec; fun_prop
    have h1 := closure_minimal (s := D) (fun q hq => by
      exact le_iSup (fun p => ENNReal.ofReal |⟪v, κ p (x j)⟫|) (⟨q, hq⟩, l)) hcl (hD hx)
    rwa [mem_ofPred_eq, sec_self rfl, inner_windowKer] at h1
  · rw [hJ, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
    simp_rw [iSup_eq_iSup_finset (fun p => ENNReal.ofReal |⟪v, κ p _⟫|), ← Finset.sup_eq_iSup]
    rw [lintegral_iSup_directed]
    · refine iSup_le fun F => ?_
      rw [mul_right_comm]
      refine NonposCharge.Proofs.lintegral_sup_inner_le v κ (fun p => (hκc p).stronglyMeasurable) F hlt (by positivity)
        (B := 2 * √(((m + F.sup Prod.snd : ℕ) : ℝ) * Real.log 2)) (fun p hp t => (NonposCharge.Proofs.norm_windowKer_le K m z p.2 _).trans ?_) ?_
      · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg one_le_two))) two_pos.le
        exact_mod_cast Nat.add_le_add_left (Finset.le_sup (f := Prod.snd) hp) m
      · intro p _ p' _ s hs' t ht hst
        have h1 : |s - t| ≤ ‖sec j p.1 s - sec j p'.1 t‖ := by
          have := PiLp.norm_apply_le (sec j (p.1 : Space d) s - sec j p'.1 t) j
          rwa [PiLp.sub_apply, sec_same, sec_same, Real.norm_eq_abs] at this
        have h0 : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hst)
        refine (hG m p.2 p'.2 z _ _ (hin _ (hDw p.1.2) s hs') (hin _ (hDw p'.1.2) t ht) fun h => ?_).trans ?_
        · rw [h, sub_self, norm_zero] at h1; exact h0.not_ge h1
        · have h2 : |s - t| ≤ hi - lo := abs_sub_le_iff.2 ⟨by linarith [hs'.2, ht.1], by linarith [ht.2, hs'.1]⟩
          have h3 : hi - lo ≤ msh m := by
            have : msh m / d ≤ msh m := div_le_self hr.le hd
            linarith
          rw [hlen, ← msh_eq, Real.log_div hr.ne' (show (d : ℝ) ≠ 0 by positivity)]
          have h4 : max 0 (Real.log (msh m / ‖sec j (p.1 : Space d) s - sec j p'.1 t‖)) ≤ Real.log (msh m) - Real.log |s - t| := by
            rw [← Real.log_div hr.ne' h0.ne']
            refine max_le (Real.log_nonneg ((one_le_div h0).2 (h2.trans h3))) ?_
            exact Real.log_le_log (div_pos hr (h0.trans_le h1)) (div_le_div_of_nonneg_left hr.le h0 h1)
          linarith
    · intro F
      simp_rw [Finset.sup_eq_iSup]
      exact (Measurable.iSup fun p => Measurable.iSup fun _ => hterm p).aemeasurable
    · exact Monotone.directed_le fun F F' h τ => Finset.sup_mono h

end ChargeContinuity.C5
