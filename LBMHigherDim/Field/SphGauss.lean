import LBMHigherDim.Field.SphLaw

/-!
# The spherical average process is a centred Gaussian process (blueprint L4, Lemma L4.8(a))

For a whole-space LGF `h`, `d ≥ 2` and a centre `x`, with `S = S^x = sphPath (h ·) x`:

* `ae_sphPath_apply`: a.s. `S_t = h_{e^{−t}}(x) − h_1(x)` for all `t`;
* **`isGaussianProcess_sphPath`**: `(S_t)_t` is a Gaussian process; `integral_sphPath`: it is centred;
* **`covariance_sphPath`**: `Cov(S_s, S_t) = ½(φ_d(|s|) + φ_d(|t|) − φ_d(|t − s|))` (polarization of Lemma 3.9).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- A.s. `S^x_t = h_{e^{−t}}(x) − h_1(x)` for all `t`. -/
theorem _root_.HigherDimLQGMetric.IsWholeSpaceLGF.ae_sphPath_apply (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P)
    (x : Rd d) : ∀ᵐ ω ∂P, ∀ t, sphPath (h ω) x t = sphereAvg (h ω) (Real.exp (-t)) x - sphereAvg (h ω) 1 x := by
  filter_upwards [hh.ae_continuousOn_sphereAvg hd] with ω hω t
  have hS : Continuous fun t : ℝ => sphereAvg (h ω) (Real.exp (-t)) x - sphereAvg (h ω) 1 x := by
    have hm : Continuous fun t : ℝ => ((Real.exp (-t), x) : ℝ × Rd d) := by fun_prop
    exact (hω.2.comp_continuous hm fun t => ⟨Real.exp_pos _, mem_univ _⟩).sub continuous_const
  have h1 : sphPath (h ω) x = ⟨_, hS⟩ := by unfold sphPath; rw [dite_eq_left hS]
  rw [h1]
  rfl

/-- **Lemma L4.8(a)**: `(S^x_t)_{t ∈ ℝ}` is a Gaussian process. -/
theorem isGaussianProcess_sphPath (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) (x : Rd d) :
    IsGaussianProcess (fun t ω => sphPath (h ω) x t) P := by
  have hG := (hh.isGaussianProcess_sphereAvg_sub hd).comp_right
    (fun t : ℝ => (Sum.inl (⟨((Real.exp (-t), x), ((1 : ℝ), x)), Real.exp_pos _, one_pos⟩ : SphPair d) :
      SphPair d ⊕ TestRd0 d))
  refine hG.congr fun t => ?_
  filter_upwards [hh.ae_sphPath_apply hd x] with ω hω
  rw [hω t]
  rfl

/-- Lemma L4.8(a): `S^x` is centred. -/
theorem integral_sphPath (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) (x : Rd d) (t : ℝ) :
    ∫ ω, sphPath (h ω) x t ∂P = 0 := by
  rw [integral_congr_ae ((hh.ae_sphPath_apply hd x).mono fun ω hω => hω t)]
  exact (hh.hasGaussianLaw_sphereAvg_sub hd (Real.exp_pos _) one_pos x x).2

theorem variance_sphPath_sub (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) (x : Rd d) (s t : ℝ) :
    Var[fun ω => sphPath (h ω) x t - sphPath (h ω) x s; P] = PhiF d |t - s| := by
  have hae : (fun ω => sphPath (h ω) x t - sphPath (h ω) x s) =ᵐ[P]
      fun ω => sphereAvg (h ω) (Real.exp (-t)) x - sphereAvg (h ω) (Real.exp (-s)) x := by
    filter_upwards [hh.ae_sphPath_apply hd x] with ω hω
    rw [hω t, hω s]
    ring
  rw [variance_congr hae]
  exact hh.variance_sphereAvg_exp_sub_abs hd x t s

theorem variance_sphPath (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) (x : Rd d) (t : ℝ) :
    Var[fun ω => sphPath (h ω) x t; P] = PhiF d |t| := by
  rw [variance_congr ((hh.ae_sphPath_apply hd x).mono fun ω hω => hω t)]
  exact hh.variance_sphereAvg_exp_sub_one hd x t

/-- **Lemma L4.8(a)**: `Cov(S^x_s, S^x_t) = ½(φ_d(|s|) + φ_d(|t|) − φ_d(|t − s|))`. -/
theorem covariance_sphPath (hd : 2 ≤ d) [IsProbabilityMeasure P] (hh : IsWholeSpaceLGF h P) (x : Rd d) (s t : ℝ) :
    cov[fun ω => sphPath (h ω) x s, fun ω => sphPath (h ω) x t; P] =
      (PhiF d |s| + PhiF d |t| - PhiF d |t - s|) / 2 := by
  have hG := isGaussianProcess_sphPath hd hh x
  have hs : MemLp (fun ω => sphPath (h ω) x s) 2 P := (hG.hasGaussianLaw_eval s).memLp_two
  have ht : MemLp (fun ω => sphPath (h ω) x t) 2 P := (hG.hasGaussianLaw_eval t).memLp_two
  have e := variance_sub ht hs
  have e1 : (fun ω => sphPath (h ω) x t) - (fun ω => sphPath (h ω) x s) =
      fun ω => sphPath (h ω) x t - sphPath (h ω) x s := rfl
  rw [e1, variance_sphPath_sub hd hh x s t, variance_sphPath hd hh x t, variance_sphPath hd hh x s,
    covariance_comm] at e
  linarith

end LBMHigherDim
