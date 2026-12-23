import NonposCharge.Defs.S13

/-!
# The noise kernel of `Ψ_t * h` (for Lemma 13.1)

`kap K z (u,y) = u^{-(d+1)/2} (K((z-y)/u) - 1_{u ≥ 1} K(-y/u))`, `u > 0`, is the kernel of `H_{0,∞} + g` at `z`, and `tfun K φ = ∫ φ(z) kap z dz` the one of its
pairing with `φ`. All `φ` with `|φ| ≤ A w`, `w z = (1+|z|)^{-(d+1/2)}`, have `|tfun K φ| ≤ A E` with one fixed `E ∈ L²` (`memLp_env`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP (scaleKernel)
open scoped ENNReal

namespace NonposCharge.Proofs.S13Res

variable {d : ℕ}

/-- The weight `(1+|z|)^{-(d+1/2)}`. -/
def wt (z : Space d) : ℝ := (1 + ‖z‖) ^ (-((d : ℝ) + 1 / 2))

theorem wt_pos (z : Space d) : 0 < wt z := Real.rpow_pos_of_pos (by positivity) _

theorem wt_le_one (z : Space d) : wt z ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)

theorem continuous_wt : Continuous (wt : Space d → ℝ) :=
  (continuous_const.add continuous_norm).rpow_const fun z => Or.inl (by have := norm_nonneg z; linarith : (0 : ℝ) < 1 + ‖z‖).ne'

theorem integrable_wt_mul {a : ℝ} (ha : a < 1 / 2) : Integrable fun z : Space d => wt z * (1 + ‖z‖) ^ a := by
  have h : (fun z : Space d => wt z * (1 + ‖z‖) ^ a) = fun z => (1 + ‖z‖) ^ (-((d : ℝ) + 1 / 2 - a)) := by
    funext z
    rw [wt, ← Real.rpow_add (by positivity)]
    congr 1; ring
  rw [h]
  exact integrable_one_add_norm (by rw [finrank_euclideanSpace, Fintype.card_fin]; linarith)

theorem integrable_wt : Integrable (wt : Space d → ℝ) := by
  simpa using integrable_wt_mul (d := d) (a := 0) (by norm_num)

/-- `w(z) ≤ (1+c)^{d+1/2} w(y)` for `|z-y| ≤ c`. -/
theorem wt_le_of_near {z y : Space d} {c : ℝ} (h : ‖z - y‖ ≤ c) : wt z ≤ (1 + c) ^ ((d : ℝ) + 1 / 2) * wt y := by
  have hc : 0 ≤ c := (norm_nonneg _).trans h
  have he : (0 : ℝ) ≤ (d : ℝ) + 1 / 2 := by positivity
  have h1 : 1 + ‖y‖ ≤ (1 + c) * (1 + ‖z‖) := by
    have := norm_sub_norm_le y z
    rw [norm_sub_rev] at this
    nlinarith [norm_nonneg z]
  have h2 := Real.rpow_le_rpow (by positivity) h1 he
  rw [Real.mul_rpow (by positivity) (by positivity)] at h2
  rw [wt, wt, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity), mul_comm]
  exact h2

variable (K : NoiseKernel d)

/-- The kernel of `H_{0,∞} + g` at `z`. -/
def kap (z : Space d) (p : ℝ × Space d) : ℝ :=
  (Ioi (0 : ℝ)).indicator (fun u => scaleKernel K.1 u (z - p.2)) p.1 - (Ici (1 : ℝ)).indicator (fun u => scaleKernel K.1 u (-p.2)) p.1

/-- The kernel of the pairing with `φ`. -/
def tfun (φ : Space d → ℝ) (p : ℝ × Space d) : ℝ := ∫ z, φ z * kap K z p

/-- The envelope. -/
def env (p : ℝ × Space d) : ℝ := ∫ z, wt z * |kap K z p|

theorem measurable_kap : Measurable fun q : Space d × (ℝ × Space d) => kap K q.1 q.2 := by
  have h1 : Measurable fun q : Space d × (ℝ × Space d) => scaleKernel K.1 q.2.1 (q.1 - q.2.2) := by
    unfold scaleKernel
    exact (measurable_snd.fst.pow_const _).mul (K.2.continuous.measurable.comp
      (measurable_snd.fst.inv.smul (measurable_fst.sub measurable_snd.snd)))
  have h2 : Measurable fun q : Space d × (ℝ × Space d) => scaleKernel K.1 q.2.1 (-q.2.2) := by
    unfold scaleKernel
    exact (measurable_snd.fst.pow_const _).mul (K.2.continuous.measurable.comp (measurable_snd.fst.inv.smul measurable_snd.snd.neg))
  simp only [kap, indicator_apply]
  exact (Measurable.ite (measurableSet_Ioi.preimage measurable_snd.fst) h1 measurable_const).sub
    (Measurable.ite (measurableSet_Ici.preimage measurable_snd.fst) h2 measurable_const)

theorem kap_bdd (p : ℝ × Space d) : ∃ C : ℝ, ∀ z, |kap K z p| ≤ C := by
  obtain ⟨A, hA⟩ := K.2.exists_bound
  have h : ∀ v : Space d, |scaleKernel K.1 p.1 v| ≤ |p.1 ^ (-((d : ℝ) + 1) / 2)| * A := fun v => HigherDimLFPP.abs_scaleKernel_le' hA _ v
  refine ⟨|p.1 ^ (-((d : ℝ) + 1) / 2)| * A + |p.1 ^ (-((d : ℝ) + 1) / 2)| * A, fun z => ?_⟩
  have h0 := (abs_nonneg _).trans (h 0)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · simp only [indicator_apply]; split_ifs
    · exact h _
    · simpa using h0
  · simp only [indicator_apply]; split_ifs
    · exact h _
    · simpa using h0

theorem measurable_kap_left (p : ℝ × Space d) : Measurable fun z => kap K z p :=
  Measurable.of_uncurry_right (f := fun z p => kap K z p) (measurable_kap K)

theorem integrable_mul_kap {φ : Space d → ℝ} (hφ : Integrable φ) (p : ℝ × Space d) : Integrable fun z => φ z * kap K z p := by
  obtain ⟨C, hC⟩ := kap_bdd K p
  exact hφ.mul_bdd (measurable_kap_left K p).aestronglyMeasurable (Eventually.of_forall hC)

theorem integrable_env (p : ℝ × Space d) : Integrable fun z => wt z * |kap K z p| := by
  refine (integrable_mul_kap K integrable_wt p).norm.congr (Eventually.of_forall fun z => ?_)
  simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (wt_pos z)]

theorem env_nonneg (p : ℝ × Space d) : 0 ≤ env K p := integral_nonneg fun z => mul_nonneg (wt_pos z).le (abs_nonneg _)

/-- `φ` is continuous with `|φ| ≤ A w`. -/
structure Adm (φ : Space d → ℝ) (A : ℝ) : Prop where
  cont : Continuous φ
  bound : ∀ z, |φ z| ≤ A * wt z

theorem Adm.integrable {φ : Space d → ℝ} {A : ℝ} (h : Adm φ A) : Integrable φ :=
  (integrable_wt.const_mul A).mono' h.cont.aestronglyMeasurable (Eventually.of_forall h.bound)

theorem abs_tfun_le {φ : Space d → ℝ} {A : ℝ} (h : Adm φ A) (p : ℝ × Space d) : |tfun K φ p| ≤ A * env K p := by
  rw [env, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (integrable_mul_kap K h.integrable p).norm
    ((integrable_env K p).const_mul A) fun z => ?_)
  simp only [abs_mul]
  exact (mul_le_mul_of_nonneg_right (h.bound z) (abs_nonneg _)).trans_eq (mul_assoc _ _ _)

theorem tfun_sub {φ ψ : Space d → ℝ} (hφ : Integrable φ) (hψ : Integrable ψ) (p : ℝ × Space d) :
    tfun K (fun z => φ z - ψ z) p = tfun K φ p - tfun K ψ p := by
  simp only [tfun, sub_mul]
  exact integral_sub (integrable_mul_kap K hφ p) (integrable_mul_kap K hψ p)

theorem tfun_add {φ ψ : Space d → ℝ} (hφ : Integrable φ) (hψ : Integrable ψ) (p : ℝ × Space d) :
    tfun K (fun z => φ z + ψ z) p = tfun K φ p + tfun K ψ p := by
  simp only [tfun, add_mul]
  exact integral_add (integrable_mul_kap K hφ p) (integrable_mul_kap K hψ p)

theorem tfun_const_mul (c : ℝ) (φ : Space d → ℝ) (p : ℝ × Space d) : tfun K (fun z => c * φ z) p = c * tfun K φ p := by
  simp only [tfun, mul_assoc]
  exact integral_const_mul _ _

theorem measurable_tfun {φ : Space d → ℝ} (hφ : Measurable φ) : Measurable (tfun K φ) := by
  have h : StronglyMeasurable fun q : (ℝ × Space d) × Space d => φ q.2 * kap K q.2 q.1 :=
    ((hφ.comp measurable_snd).mul ((measurable_kap K).comp (measurable_snd.prodMk measurable_fst))).stronglyMeasurable
  exact h.integral_prod_right'.measurable

theorem measurable_env : Measurable (env K) := by
  have h : StronglyMeasurable fun q : (ℝ × Space d) × Space d => wt q.2 * |kap K q.2 q.1| :=
    ((continuous_wt.measurable.comp measurable_snd).mul
      (((measurable_kap K).comp (measurable_snd.prodMk measurable_fst)).abs)).stronglyMeasurable
  exact h.integral_prod_right'.measurable

end NonposCharge.Proofs.S13Res
