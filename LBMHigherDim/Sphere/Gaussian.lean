import LBMHigherDim.Sphere.Linear
import GMCTilings.Field.MovingAverageLaw
import GMCTilings.Field.Discretize
import GMCTilings.Field.Moments
import Mathlib

/-!
# The stationary solution driven by a Brownian motion is Gaussian (blueprint L4, Lemmas L4.12, 3.12(b))

For a two-sided Brownian motion `W` and `λ > 0`, `J_λ(W)_t = ∫_0^∞ e^{−λu} (W_{t−u} − W_t) du` (`ouInt`) is the a.s. limit
of Riemann sums, finite linear combinations of increments of `W` (GMCTilings' `tendsto_sum_gridCell`), so
`(t, m) ↦ J_{λ_m}(W)_t` is a centred Gaussian process (`isGaussianProcess_ouInt`). Since
`Ξ♭(ω)_t = ∑_m κ_m (−λ_m)^{i+1} J_{λ_m}(ω)_t` (`xiFlat_eq_sum_ouInt`), `Ξ♭(W)` is a centred Gaussian process
(`isGaussianProcess_xiFlat`). No stochastic integral is used.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Real Set Matrix

namespace LBMHigherDim

/-- `J_λ(ω)_t = ∫_0^∞ e^{−λu} (ω(t − u) − ω(t)) du`. -/
noncomputable def ouInt (lam t : ℝ) (ω : C(ℝ, ℝ)) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.exp (-lam * u) * (ω (t - u) - ω t)

theorem measurable_ouInt (lam t : ℝ) : Measurable (ouInt lam t) := by
  have hcont : Continuous fun q : C(ℝ, ℝ) × ℝ => Real.exp (-lam * q.2) * (q.1 (t - q.2) - q.1 t) := by
    have he : Continuous fun q : C(ℝ, ℝ) × ℝ => q.1 (t - q.2) :=
      (continuous_eval (X := ℝ) (Y := ℝ) (F := C(ℝ, ℝ))).comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))
    have he' : Continuous fun q : C(ℝ, ℝ) × ℝ => q.1 t :=
      (continuous_eval (X := ℝ) (Y := ℝ) (F := C(ℝ, ℝ))).comp (continuous_fst.prodMk continuous_const)
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul (he.sub he')
  exact (hcont.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

theorem ouInt_eq {lam : ℝ} (hlam : 0 < lam) {ω : C(ℝ, ℝ)} (h : GMCTilings.PolyGrowth ω) (t : ℝ) :
    ouInt lam t ω = expAvg lam ω t - ω t * lam⁻¹ := by
  unfold ouInt expAvg
  have e : ∀ u, Real.exp (-lam * u) * (ω (t - u) - ω t) = Real.exp (-lam * u) * ω (t - u) -
      Real.exp (-lam * u) * ω t := fun u => by ring
  simp_rw [e]
  rw [integral_sub (integrableOn_exp_mul_path hlam ω.continuous h t) (integrableOn_exp_mul_const lam hlam _),
    integral_mul_const, integral_exp_neg_mul_Ioi hlam]
  ring

variable {d : ℕ}

/-- `Ξ♭(ω)_t = ∑_m κ_m (−λ_m)^{i+1} J_{λ_m}(ω)_t`. -/
theorem xiFlat_eq_sum_ouInt (hd : Even d) (hd4 : 4 ≤ d) {ω : C(ℝ, ℝ)} (h : GMCTilings.PolyGrowth ω) (t : ℝ)
    (i : Fin (cD d)) :
    xiFlat d ω t i = ∑ m : Fin (cD d), kapD d m * (-lamD m) ^ ((i : ℕ) + 1) * ouInt (lamD m) t ω := by
  rw [xiFlat_apply hd hd4 h, gK_zero]
  simp_rw [ouInt_eq (lamD_pos _) h]
  unfold tK
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have := (lamD_pos m).ne'
  rw [pow_succ]
  field_simp
  ring

/-! ### Gaussianity -/

section Gauss

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → C(ℝ, ℝ)}

theorem isGaussianProcess_incr (hW : GMCTilings.IsBMPath W P) :
    IsGaussianProcess (fun (p : ℝ × ℝ) ω => W ω p.1 - W ω p.2) P := by
  refine hW.gaussian.of_isGaussianProcess fun p => ?_
  let J : Finset ℝ := {p.1, p.2}
  exact ⟨J, { toFun := fun x => x ⟨p.1, by simp [J]⟩ - x ⟨p.2, by simp [J]⟩
              map_add' := fun x y => by simp only [Pi.add_apply]; ring
              map_smul' := fun c x => by
                simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
              cont := by fun_prop }, fun ω => rfl⟩

/-- The Riemann weights `∫_{cell} e^{−λx} dx`. -/
noncomputable def ouWeight (lam : ℝ) (n j : ℕ) : ℝ :=
  ∫ x in id ⁻¹' GMCTilings.gridCell n j, Real.exp (-lam * x) ∂(volume.restrict (Ioi (0 : ℝ)))

/-- The Riemann sums of `J_λ`. -/
noncomputable def ouApprox (lam t : ℝ) (n : ℕ) (ω : C(ℝ, ℝ)) : ℝ :=
  ∑ j ∈ Finset.range ((n + 1) ^ 2), ouWeight lam n j * (ω (t - GMCTilings.gridPt n j) - ω t)

theorem tendsto_ouApprox {lam : ℝ} (hlam : 0 < lam) {f : C(ℝ, ℝ)} (hf : GMCTilings.PolyGrowth f) (t : ℝ) :
    Tendsto (fun n => ouApprox lam t n f) atTop (𝓝 (ouInt lam t f)) := by
  obtain ⟨C, N, hC⟩ := hf
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa using this
  have hFc : Continuous fun u : ℝ => f (t - u) - f t := by fun_prop
  set G : ℝ → ℝ := fun u => 2 * C * (2 + |t|) ^ N * (1 + u) ^ N with hGdef
  have hbd : ∀ a τ u : ℝ, |a| ≤ |t| → 0 < u → u ≤ τ → τ ≤ u + 1 →
      |f (a - τ)| ≤ C * (2 + |t|) ^ N * (1 + u) ^ N := by
    intro a τ u ha hu h1 h2
    refine (hC _).trans ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) hC0
    have h3 : |a - τ| ≤ |a| + |τ| := abs_sub _ _
    rw [abs_of_pos (by linarith : 0 < τ)] at h3
    nlinarith [abs_nonneg t, abs_nonneg a]
  have hw : Integrable (fun u => Real.exp (-lam * u)) (volume.restrict (Ioi (0 : ℝ))) := by
    have := integrableOn_exp_mul_const lam hlam 1
    simp only [mul_one] at this
    exact this
  have hG : Integrable (fun u => Real.exp (-lam * u) * G u) (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_exp_mul hlam (Measurable.aestronglyMeasurable (by fun_prop)) (C := 2 * C * (2 + |t|) ^ N)
      (N := N) (fun u hu => by
        have hu0 : (0 : ℝ) < u := hu
        rw [abs_of_nonneg (by positivity)])
  have := GMCTilings.tendsto_sum_gridCell (μ := volume.restrict (Ioi (0 : ℝ))) (w := fun u => Real.exp (-lam * u))
    (r := id) (G := G) (F := fun u => f (t - u) - f t) measurable_id
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => hu)) hFc.continuousOn hw hG
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu _ τ h1 h2 => ?_))
  · exact this
  · have hu0 : (0 : ℝ) < u := hu
    simp only [id] at h1 h2
    have h3 := hbd t τ u le_rfl hu0 h1 h2
    have h4 : |f t| ≤ C * (2 + |t|) ^ N * (1 + u) ^ N := by
      refine (hC t).trans ?_
      have : (1 + |t|) ^ N ≤ (2 + |t|) ^ N * (1 + u) ^ N := by
        calc (1 + |t|) ^ N ≤ (2 + |t|) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
          _ ≤ (2 + |t|) ^ N * (1 + u) ^ N := le_mul_of_one_le_right (by positivity)
              (one_le_pow₀ (by linarith))
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hC0
    calc |f (t - τ) - f t| ≤ |f (t - τ)| + |f t| := abs_sub _ _
      _ ≤ _ := by simp only [hGdef]; linarith

theorem isGaussianProcess_ouApprox (hW : GMCTilings.IsBMPath W P) (lam : ℝ → ℝ) (n : ℕ) :
    IsGaussianProcess (fun (p : ℝ × ℝ) ω => ouApprox (lam p.2) p.1 n (W ω)) P :=
  GMCTilings.isGaussianProcess_finsetSum (isGaussianProcess_incr hW) (fun _ => Finset.range ((n + 1) ^ 2))
    (fun p j => ouWeight (lam p.2) n j) (fun p j => (p.1 - GMCTilings.gridPt n j, p.1)) (fun _ _ => rfl)

theorem integral_ouApprox (hW : GMCTilings.IsBMPath W P) (lam t : ℝ) (n : ℕ) :
    ∫ ω, ouApprox lam t n (W ω) ∂P = 0 := by
  have := hW.isProbabilityMeasure
  unfold ouApprox
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, hW.integral_incr, mul_zero]
  · exact fun j _ => ((hW.memLp_incr _ _).integrable one_le_two).const_mul _

/-- **`(t, μ) ↦ J_{lam μ}(W)_t` is a centred Gaussian process** (for any positive rates `lam`). -/
theorem isGaussianProcess_ouInt (hW : GMCTilings.IsBMPath W P) {lam : ℝ → ℝ} (hlam : ∀ x, 0 < lam x) :
    IsGaussianProcess (fun (p : ℝ × ℝ) ω => ouInt (lam p.2) p.1 (W ω)) P := by
  have := hW.isProbabilityMeasure
  exact LQGMetric.CircleAvgIndep.isGaussianProcess_of_ae_tendsto
    (Yn := fun n (p : ℝ × ℝ) ω => ouApprox (lam p.2) p.1 n (W ω))
    (fun n => isGaussianProcess_ouApprox hW lam n) (fun n p => integral_ouApprox hW _ _ n)
    (fun p => (measurable_ouInt _ _).comp hW.measurable)
    (fun p => by filter_upwards [hW.ae_polyGrowth] with ω hω using tendsto_ouApprox (hlam p.2) hω p.1)

theorem integral_ouInt (hW : GMCTilings.IsBMPath W P) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    ∫ ω, ouInt lam t (W ω) ∂P = 0 := by
  have := hW.isProbabilityMeasure
  have hG : ∀ n, HasGaussianLaw (fun ω => ouApprox lam t n (W ω)) P := fun n =>
    (isGaussianProcess_ouApprox hW (fun _ => lam) n).hasGaussianLaw_eval (t, 0)
  exact (LQGMetric.CircleAvgIndep.gaussian_of_ae_tendsto hG (fun n => integral_ouApprox hW lam t n)
    ((measurable_ouInt lam t).comp hW.measurable).aemeasurable
    (by filter_upwards [hW.ae_polyGrowth] with ω hω using tendsto_ouApprox hlam hω t)).2.1

theorem memLp_ouInt (hW : GMCTilings.IsBMPath W P) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    MemLp (fun ω => ouInt lam t (W ω)) 2 P :=
  ((isGaussianProcess_ouInt hW (lam := fun _ => lam) fun _ => hlam).hasGaussianLaw_eval (t, 0)).memLp_two

/-- **Lemma 3.12(b)**: `(t, i) ↦ Ξ♭(W)_{t,i}` is a Gaussian process. -/
theorem isGaussianProcess_xiFlat (hd : Even d) (hd4 : 4 ≤ d) (hW : GMCTilings.IsBMPath W P) :
    IsGaussianProcess (fun (p : ℝ × Fin (cD d)) ω => xiFlat d (W ω) p.1 p.2) P := by
  have hJ := isGaussianProcess_ouInt hW (lam := fun x => 2 * (|x| + 1)) fun x => by positivity
  have hJ' : IsGaussianProcess (fun (p : ℝ × Fin (cD d)) ω =>
      ∑ m : Fin (cD d), kapD d m * (-lamD m) ^ ((p.2 : ℕ) + 1) * ouInt (2 * (|((m : ℕ) : ℝ)| + 1)) p.1 (W ω)) P :=
    GMCTilings.isGaussianProcess_finsetSum hJ (fun _ => Finset.univ)
      (fun p m => kapD d m * (-lamD m) ^ ((p.2 : ℕ) + 1)) (fun p m => (p.1, ((m : ℕ) : ℝ))) (fun _ _ => rfl)
  refine hJ'.congr fun p => ?_
  filter_upwards [hW.ae_polyGrowth] with ω hω
  rw [xiFlat_eq_sum_ouInt hd hd4 hω]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  rfl

theorem integral_xiFlat (hd : Even d) (hd4 : 4 ≤ d) (hW : GMCTilings.IsBMPath W P) (t : ℝ) (i : Fin (cD d)) :
    ∫ ω, xiFlat d (W ω) t i ∂P = 0 := by
  have := hW.isProbabilityMeasure
  rw [integral_congr_ae (hW.ae_polyGrowth.mono fun ω hω => xiFlat_eq_sum_ouInt hd hd4 hω t i),
    integral_finsetSum]
  · refine Finset.sum_eq_zero fun m _ => ?_
    rw [integral_const_mul, integral_ouInt hW (lamD_pos m), mul_zero]
  · exact fun m _ => ((memLp_ouInt hW (lamD_pos m) t).integrable one_le_two).const_mul _

theorem memLp_xiFlat (hd : Even d) (hd4 : 4 ≤ d) (hW : GMCTilings.IsBMPath W P) (t : ℝ) (i : Fin (cD d)) :
    MemLp (fun ω => xiFlat d (W ω) t i) 2 P :=
  ((isGaussianProcess_xiFlat hd hd4 hW).hasGaussianLaw_eval (t, i)).memLp_two

end Gauss

end LBMHigherDim
