import NonposCharge.Defs.S02
import NonposCharge.Proofs.S02BandKer

/-!
# Lemma 2.15 (`lem:bandsmooth`): the band fields are smooth
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem isBump_kernel (K : NoiseKernel d) : IsBump K.1 := ⟨K.2.contDiff, K.2.hasCompactSupport⟩

theorem two_rpow_pos (s : ℝ) : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) _

/-- `k_{s,t,x}` is the case `φ = K`, `r = -(d+1)/2` of `bandLp`. -/
theorem bandKer_eq_bandLp (K : NoiseKernel d) (s t : ℝ) :
    bandKer K s t = bandLp (two_rpow_pos (-t)) ((2 : ℝ) ^ (-s)) (-((d : ℝ) + 1) / 2) (isBump_kernel K) := by
  funext x
  rw [bandKer, HigherDimLFPP.bandVec_eq_toLp K.2 (two_rpow_pos (-t))]
  rfl

/-- `x ↦ k_{s,t,x}` is a smooth map into `L²`. -/
theorem contDiff_bandKer (K : NoiseKernel d) (s t : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bandKer K s t) := by
  rw [bandKer_eq_bandLp]; exact contDiff_bandLp _ _ _ _

/-- Its derivatives are the pointwise derivatives. -/
theorem iteratedFDeriv_bandKer (K : NoiseKernel d) (s t : ℝ) (n : ℕ) (x : Space d) (m : Fin n → Space d) :
    ((iteratedFDeriv ℝ n (bandKer K s t) x m : WhiteNoiseIndex d) : ℝ × Space d → ℝ) =ᵐ[volume]
      fun p => iteratedFDeriv ℝ n
        (fun x' => HigherDimLFPP.bandKernel K.1 ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-s)) x' p) x m := by
  rw [bandKer_eq_bandLp]; exact iteratedFDeriv_bandLp _ _ n _ _ x m

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Lemma 2.15** (`lem:bandsmooth`). -/
theorem band_field_smooth (hd : 3 ≤ d) (S : Setup K P) {s t r : ℝ} (hst : s < t) (htr : t < r) :
    (∀ᵐ ω ∂P, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => S.H s t x ω) ∧
    (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bandKer K s t) ∧
      ∀ (n : ℕ) (x : Space d) (m : Fin n → Space d),
        ((iteratedFDeriv ℝ n (bandKer K s t) x m : WhiteNoiseIndex d) : ℝ × Space d → ℝ) =ᵐ[volume]
            (fun p => iteratedFDeriv ℝ n
              (fun x' => HigherDimLFPP.bandKernel K.1 ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-s)) x' p) x m) ∧
          ∀ᵐ ω ∂P, iteratedFDeriv ℝ n (fun x' => S.H s t x' ω) x m =
            S.W (iteratedFDeriv ℝ n (bandKer K s t) x m) ω) ∧
    ∀ᵐ ω ∂P, ∀ x : Space d, S.H s r x ω = S.H s t x ω + S.H t r x ω := by
  have hv := S.band s t hst
  have hk := contDiff_bandKer K s t
  refine ⟨ae_contDiff_of_contDiff S.whiteNoise hk hv.continuous hv.ae_eq, ⟨hk, fun n x m =>
    ⟨iteratedFDeriv_bandKer K s t n x m, ae_iteratedFDeriv_eq S.whiteNoise n hk hv.continuous hv.ae_eq x m⟩⟩, ?_⟩
  have h1 := S.band t r htr
  have h2 := S.band s r (hst.trans htr)
  refine ae_forall_eq_of_continuous h2.continuous (fun ω => (hv.continuous ω).add (h1.continuous ω)) fun x => ?_
  have hle : ∀ {p q : ℝ}, p < q → (2 : ℝ) ^ (-q) ≤ (2 : ℝ) ^ (-p) := fun h =>
    Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h.le)
  have h3 := HigherDimLFPP.bandVec_add K.2 (two_rpow_pos (-r)) (hle htr) (hle hst) x
  have h4 := S.whiteNoise.add_ae (bandKer K t r x) (bandKer K s t x)
  rw [show bandKer K t r x + bandKer K s t x = _ from h3] at h4
  filter_upwards [h2.ae_eq x, hv.ae_eq x, h1.ae_eq x, h4] with ω e1 e2 e3 e4
  rw [e1, e2, e3, e4, add_comm]

end NonposCharge.Proofs
