import ParameterizedWalk.Capacity.FKEnergy
import ParameterizedWalk.Capacity.Subadditive

/-!
# Quasi-continuity of `y ↦ P_y(A_{T_B} = 0)` (packet PW2-C1, module C10b)

For `µ` with the decay condition, carried by `B̄_r(q)`, `r < R`, `B = B_R(q)`, `B̄ ⊆ D`, the Feynman–Kac functions
`u_n = E_·[e^{-n A_{T_B}}]` decrease to `fkLimit = inf_n u_n` (`= P_·(A_{T_B} = 0)`, see `FineSupportQuasiOpen`).

* `isOpen_fkGap`: `{y ∈ B : u_n(y) - fkLimit(y) > η}` is open (union of `{u_n - u_m > η}`);
* `brownianCapacity_fkGap_le`: its capacity is at most `(2(E_∞ - E_n) + ∫_B (u_n - fkLimit)²)/η²`
  (`compactCapacity_le_of_ball` applied to `(u_n - u_m)/η = (G_Bσ_m - G_Bσ_n)/η`, and the energy inequality
  `integral_norm_gradient_sub_sq_le`); the energies `E_n` increase to a finite limit (Caccioppoli mass bound);
* **`isQuasiOpen_fkLimit_gt`**: every set `{y ∈ B : c < fkLimit(y)}` is quasi-open (quasi-uniform convergence).
-/

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal Topology InnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- `inf_n u_n`, the limit of the Feynman–Kac functions. -/
noncomputable def fkLimit (μ : Measure (Euc d)) (D : Set (Euc d)) (g : Euc d → ℝ) (q : Euc d) (R : ℝ) (x : Euc d) : ℝ :=
  ⨅ n : ℕ, feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R) x

theorem gradient_sub_div_eq {V W : Euc d → ℝ} {η : ℝ} {x : Euc d} (hV : DifferentiableAt ℝ V x)
    (hW : DifferentiableAt ℝ W x) :
    gradient (fun y => η⁻¹ * (V y - W y)) x = η⁻¹ • (gradient V x - gradient W x) := by
  have hd' : DifferentiableAt ℝ (fun y => V y - W y) x := hV.sub hW
  rw [gradient_const_mul hd']
  congr 1
  rw [gradient, show fderiv ℝ (fun y => V y - W y) x = fderiv ℝ V x - fderiv ℝ W x from fderiv_sub hV hW,
    map_sub]
  rfl

section QC

variable {μ : Measure (Euc d)} {D : Set (Euc d)} {δ C : ℝ} {q : Euc d} {R r : ℝ} {g : Euc d → ℝ}
variable (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C)
  (hR : 0 < R) (hBD : closedBall q R ⊆ D) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
  (hg1 : ∀ y ∈ closedBall q R, g y = 1)
include hd hD hDb hμ h hR hBD hg hgc hg1

/-- On `B̄`, `u_n` decreases to `fkLimit`. -/
theorem tendsto_fkLimit {x : Euc d} (hx : x ∈ closedBall q R) :
    Tendsto (fun n : ℕ => feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R) x) atTop
      (𝓝 (fkLimit μ D g q R x)) := by
  have hd1 : 1 ≤ d := by omega
  refine tendsto_atTop_ciInf (fun m n hmn => ?_) ⟨0, ?_⟩
  · exact feynmanKacValue_anti hd hD hDb hμ h hR hBD hg hgc hg1 (Nat.cast_nonneg m)
      (by exact_mod_cast hmn) hx
  · rintro _ ⟨n, rfl⟩
    exact (feynmanKacValue_mem_Icc hd1 hR hg1 (Nat.cast_nonneg n) hx _).1

theorem fkLimit_le {x : Euc d} (hx : x ∈ closedBall q R) (n : ℕ) :
    fkLimit μ D g q R x ≤ feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R) x := by
  have hd1 : 1 ≤ d := by omega
  refine ciInf_le ⟨0, ?_⟩ n
  rintro _ ⟨m, rfl⟩
  exact (feynmanKacValue_mem_Icc hd1 hR hg1 (Nat.cast_nonneg m) hx _).1

theorem fkLimit_nonneg {x : Euc d} (hx : x ∈ closedBall q R) : 0 ≤ fkLimit μ D g q R x := by
  have hd1 : 1 ≤ d := by omega
  exact le_ciInf fun n => (feynmanKacValue_mem_Icc hd1 hR hg1 (Nat.cast_nonneg n) hx _).1

/-- The gap sets `{y ∈ B : u_n(y) - fkLimit(y) > η}` are open. -/
theorem isOpen_fkGap (n : ℕ) (η : ℝ) :
    IsOpen {x | x ∈ ball q R ∧ η < feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R) x - fkLimit μ D g q R x} := by
  have hset : {x | x ∈ ball q R ∧ η < feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R) x -
      fkLimit μ D g q R x} = ⋃ m : ℕ, (ball q R ∩ {x | η < feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R) x -
        feynmanKacValue (measurePCAF μ D) (m : ℝ) g (ball q R) x}) := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨hx, hη⟩
      have hlim := tendsto_fkLimit hd hD hDb hμ h hR hBD hg hgc hg1 (ball_subset_closedBall hx)
      have hev := hlim.eventually (gt_mem_nhds (show fkLimit μ D g q R x <
        feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R) x - η by linarith))
      obtain ⟨m, hm⟩ := hev.exists
      exact ⟨m, hx, by linarith⟩
    · rintro ⟨m, hx, hη⟩
      exact ⟨hx, by linarith [fkLimit_le hd hD hDb hμ h hR hBD hg hgc hg1 (ball_subset_closedBall hx) m]⟩
  rw [hset]
  refine isOpen_iUnion fun m => isOpen_ball.inter (isOpen_lt continuous_const ?_)
  exact (continuous_feynmanKacValue hd hD hDb hμ h (Nat.cast_nonneg n) hR hBD hg hgc).sub
    (continuous_feynmanKacValue hd hD hDb hμ h (Nat.cast_nonneg m) hR hBD hg hgc)

/-! ### Energies and the capacity of the gap sets -/

variable (hrR : r < R) (hμr : μ (closedBall q r)ᶜ = 0)
include hrR hμr

/-- The energies `E_n` are increasing. -/
theorem fkEnergy_mono {n m : ℕ} (hnm : n ≤ m) : fkEnergy μ D n g q R ≤ fkEnergy μ D m g q R := by
  have := integral_norm_gradient_sub_sq_le hd hD hDb hμ h hR hBD hg hgc hg1 hrR hμr (Nat.cast_nonneg n)
    (by exact_mod_cast hnm : (n : ℝ) ≤ m)
  have h0 : 0 ≤ ∫ x in ball q R, ‖gradient (measureBallGreenPotential d q R (fkRiesz μ D m g q R)) x -
      gradient (measureBallGreenPotential d q R (fkRiesz μ D n g q R)) x‖ ^ 2 :=
    integral_nonneg fun x => by positivity
  linarith

/-- The energies `E_n` are bounded (Caccioppoli mass bound). -/
theorem exists_fkEnergy_le : ∃ L : ℝ, ∀ n : ℕ, fkEnergy μ D n g q R ≤ L := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hfin, -⟩ := h.setup hd1 hDb hμ
  obtain ⟨χ, V, hχ, hχc, hχB, -, hKV, hχ1⟩ :=
    exists_cutoff_eq_one (isCompact_closedBall q r) isOpen_ball (closedBall_subset_ball hrR)
  refine ⟨4 * ∫ x, ‖gradient χ x‖ ^ 2, fun n => ?_⟩
  set u := feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hreg := isC1HolderOn_feynmanKacValue hd hD hDb hμ h hn hR hBD hg hgc (δ' := max δ (1 / 2))
    (lt_max_of_lt_right (by norm_num)) (max_lt h.2.1 (by norm_num)) (le_max_left _ _)
  have hIcc : ∀ x ∈ closedBall q R, 0 ≤ u x ∧ u x ≤ 1 := fun x hx =>
    feynmanKacValue_mem_Icc hd1 hR hg1 hn hx _
  have hmass := caccioppoli_mass (μ := μ) isOpen_ball hreg.1 (fun x hx => (hIcc x (ball_subset_closedBall hx)).1)
    (fun x hx => (hIcc x (ball_subset_closedBall hx)).2) hn
    (feynmanKacValue_weak_C1 hd hD hDb hμ h hR hBD hg hgc hn) hχ hχc hχB
  have hae : ∀ᵐ x ∂μ, x ∈ closedBall q r := by rw [ae_iff]; exact hμr
  -- `E_n = ∫ V_n dσ_n ≤ σ_n(ℝ^d) = n ∫ u_n dµ = n ∫ u_n χ² dµ`
  have hE := integral_inner_fk hd hD hDb hμ h hR hBD hg hgc hg1 hrR hμr hn hn
  simp only [real_inner_self_eq_norm_sq] at hE
  rw [fkEnergy, hE]
  have := isFiniteMeasure_fkRiesz hd h hR hBD hg1 hrR hμr hn
  have hσae : ∀ᵐ x ∂(fkRiesz μ D n g q R), x ∈ closedBall q r := by rw [ae_iff]; exact fkRiesz_compl hμr
  calc ∫ x, measureBallGreenPotential d q R (fkRiesz μ D n g q R) x ∂(fkRiesz μ D n g q R)
      ≤ ∫ _x, (1 : ℝ) ∂(fkRiesz μ D n g q R) := by
        refine integral_mono_ae (integrable_measureBallGreenPotential_fkRiesz hd hD hDb hμ h hR hBD hg hgc hg1
          hrR hμr hn hn) (integrable_const 1) ?_
        filter_upwards [hσae] with x hx
        have hxB : x ∈ ball q R := closedBall_subset_ball hrR hx
        rw [← one_sub_feynmanKacValue_eq hd hD hDb hμ h hR hBD hg hgc hg1 hn hxB]
        linarith [(hIcc x (ball_subset_closedBall hxB)).1]
    _ = (fkRiesz μ D n g q R).real univ := by simp
    _ = (n : ℝ) * ∫ x, u x * χ x ^ 2 ∂μ := by
        have hum : Measurable fun y => ENNReal.ofReal ((n : ℝ) * u y) :=
          (measurable_const.mul (continuous_feynmanKacValue hd hD hDb hμ h hn hR hBD hg hgc).measurable).ennreal_ofReal
        rw [Measure.real, fkRiesz, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal]
        · rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae (by
            filter_upwards [hae] with x hx
            exact mul_nonneg hn (hIcc x (closedBall_subset_closedBall hrR.le hx)).1)), ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [hae] with x hx
          rw [hχ1 (hKV hx), Pi.one_apply]
          ring
        · exact (Integrable.of_bound (C := n * 1) ((measurable_const.mul
            (continuous_feynmanKacValue hd hD hDb hμ h hn hR hBD hg hgc).measurable).aestronglyMeasurable)
            (by filter_upwards [hae] with x hx
                have := hIcc x (closedBall_subset_closedBall hrR.le hx)
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn this.1)]
                exact mul_le_mul_of_nonneg_left this.2 hn))
        · filter_upwards [hae] with x hx
          exact mul_nonneg hn (hIcc x (closedBall_subset_closedBall hrR.le hx)).1
    _ ≤ 4 * ∫ x, ‖gradient χ x‖ ^ 2 := hmass

/-- The bound on compact subsets of the gap `{u_n - u_m > η}`. -/
theorem compactCapacity_fkGap_le {n m : ℕ} (hnm : n ≤ m) {η : ℝ} (hη : 0 < η) {K : Set (Euc d)}
    (hK : IsCompact K) (hKB : K ⊆ ball q R)
    (hKη : ∀ x ∈ K, η < feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R) x -
      feynmanKacValue (measurePCAF μ D) (m : ℝ) g (ball q R) x) :
    compactCapacity D K ≤ ENNReal.ofReal ((2 * (fkEnergy μ D m g q R - fkEnergy μ D n g q R) +
      ∫ x in ball q R, (feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R) x -
        feynmanKacValue (measurePCAF μ D) (m : ℝ) g (ball q R) x) ^ 2) / η ^ 2) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpos := fkRiesz_decay_pos hd hD hDb hμ h hR hBD hg hgc hg1 hμr
  set A₀ := 2 ^ ((d : ℝ) - max δ (1 / 2)) * max C (μ (ball q R)).toReal
  have hA₀ : 0 ≤ A₀ := mul_nonneg (by positivity) ((h.2.2.1.le).trans (le_max_left _ _))
  set V := fun k : ℕ => measureBallGreenPotential d q R (fkRiesz μ D k g q R)
  have hV1 : ∀ k : ℕ, ContDiffOn ℝ 1 (V k) (ball q R) := fun k =>
    (isC1HolderOn_measureBallGreenPotential hd hR hpos.1 hpos.2 (mul_nonneg (Nat.cast_nonneg k) hA₀)
      (hasDecayBound_fkRiesz hd h hR hBD hg1 (Nat.cast_nonneg k))).1
  have hVgrad : ∀ k : ℕ, ∃ M, 0 ≤ M ∧ ∀ x ∈ ball q R, ‖gradient (V k) x‖ ≤ M := fun k =>
    exists_norm_gradient_measureBallGreenPotential_le hd hR hpos.1 hpos.2 (mul_nonneg (Nat.cast_nonneg k) hA₀)
      (hasDecayBound_fkRiesz hd h hR hBD hg1 (Nat.cast_nonneg k)) hrR (fkRiesz_compl hμr)
  have hVbd : ∀ k : ℕ, ∀ x ∈ ball q R, |V k x| ≤
      measureBallGreenConst d (max δ (1 / 2)) ((k : ℝ) * A₀) R * (R - ‖x - q‖) := fun k x hx =>
    abs_measureBallGreenPotential_le hd hR hpos.2 (mul_nonneg (Nat.cast_nonneg k) hA₀)
      (hasDecayBound_fkRiesz hd h hR hBD hg1 (Nat.cast_nonneg k)) (ball_subset_closedBall hx)
  have hKc : ∀ k : ℕ, 0 ≤ measureBallGreenConst d (max δ (1 / 2)) ((k : ℝ) * A₀) R := by
    intro k
    unfold measureBallGreenConst
    have : (2 : ℝ) ^ (-(1 - max δ (1 / 2))) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hpos.2])
    exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (div_nonneg (mul_nonneg
      (Real.rpow_nonneg (by norm_num) _) (mul_nonneg (Nat.cast_nonneg k) hA₀)) (by linarith))
      (Real.rpow_nonneg (by positivity) _)) (unitSphereArea_pos (by omega)).le)
  have hVu : ∀ k : ℕ, ∀ x ∈ ball q R, V k x = 1 - feynmanKacValue (measurePCAF μ D) (k : ℝ) g (ball q R) x :=
    fun k x hx => (one_sub_feynmanKacValue_eq hd hD hDb hμ h hR hBD hg hgc hg1 (Nat.cast_nonneg k) hx).symm
  obtain ⟨Mm, hMm0, hMm⟩ := hVgrad m
  obtain ⟨Mn, hMn0, hMn⟩ := hVgrad n
  set G : Euc d → ℝ := fun x => η⁻¹ * (V m x - V n x)
  have hG1 : ContDiffOn ℝ 1 G (ball q R) := contDiffOn_const.mul ((hV1 m).sub (hV1 n))
  have hdiff : ∀ k : ℕ, ∀ x ∈ ball q R, DifferentiableAt ℝ (V k) x := fun k x hx =>
    ((hV1 k).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero
  have hGgrad : ∀ x ∈ ball q R, gradient G x = η⁻¹ • (gradient (V m) x - gradient (V n) x) := fun x hx =>
    gradient_sub_div_eq (hdiff m x hx) (hdiff n x hx)
  have hcap := compactCapacity_le_of_ball hD hR (ball_subset_closedBall.trans hBD) hG1
    (Mg := η⁻¹ * (Mm + Mn))
    (Kg := η⁻¹ * (measureBallGreenConst d (max δ (1 / 2)) ((m : ℝ) * A₀) R +
      measureBallGreenConst d (max δ (1 / 2)) ((n : ℝ) * A₀) R))
    (by have := hKc m; have := hKc n; positivity)
    (fun x hx => by
      rw [hGgrad x hx, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hη)]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hMm x hx) (hMn x hx)))
        (inv_pos.2 hη).le)
    (fun x hx => by
      simp only [G]
      rw [abs_mul, abs_of_pos (inv_pos.2 hη), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hη).le
      refine (abs_sub _ _).trans ?_
      rw [add_mul]
      exact add_le_add (hVbd m x hx) (hVbd n x hx))
    hK hKB
    (fun x hx => by
      simp only [G]
      rw [hVu m x (hKB hx), hVu n x (hKB hx), show (1 - feynmanKacValue (measurePCAF μ D) (m : ℝ) g (ball q R) x) -
        (1 - feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R) x) =
          feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R) x -
            feynmanKacValue (measurePCAF μ D) (m : ℝ) g (ball q R) x by ring]
      rw [← div_eq_inv_mul, lt_div_iff₀ hη, one_mul]
      exact hKη x hx)
  refine hcap.trans (ENNReal.ofReal_le_ofReal ?_)
  -- compare the two energies
  have hgradeq : ∫ x in ball q R, ‖gradient G x‖ ^ 2 =
      η⁻¹ ^ 2 * ∫ x in ball q R, ‖gradient (V m) x - gradient (V n) x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun x hx => ?_
    rw [hGgrad x hx, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hη), mul_pow]
  have hvaleq : ∫ x in ball q R, G x ^ 2 = η⁻¹ ^ 2 * ∫ x in ball q R,
      (feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R) x -
        feynmanKacValue (measurePCAF μ D) (m : ℝ) g (ball q R) x) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun x hx => ?_
    simp only [G]
    rw [hVu m x hx, hVu n x hx]
    ring
  have henergy := integral_norm_gradient_sub_sq_le hd hD hDb hμ h hR hBD hg hgc hg1 hrR hμr hn
    (by exact_mod_cast hnm : (n : ℝ) ≤ m)
  rw [hgradeq, hvaleq, div_eq_mul_inv, inv_pow]
  have h1 := mul_le_mul_of_nonneg_left henergy (inv_nonneg.2 (sq_nonneg η))
  linarith

omit hrR hμr in
theorem measurable_fkLimit : Measurable (fkLimit μ D g q R) :=
  Measurable.iInf fun n => (continuous_feynmanKacValue hd hD hDb hμ h (Nat.cast_nonneg n) hR hBD hg hgc).measurable

/-- **The capacity of the gap sets.** -/
theorem brownianCapacity_fkGap_le (n : ℕ) {η : ℝ} (hη : 0 < η) :
    brownianCapacity D {x | x ∈ ball q R ∧ η < feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R) x -
      fkLimit μ D g q R x} ≤
      ENNReal.ofReal ((2 * ((⨆ k : ℕ, fkEnergy μ D k g q R) - fkEnergy μ D n g q R) +
        ∫ x in ball q R, (feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R) x - fkLimit μ D g q R x) ^ 2) /
          η ^ 2) := by
  set u := fun k : ℕ => feynmanKacValue (measurePCAF μ D) (k : ℝ) g (ball q R)
  obtain ⟨L, hL⟩ := exists_fkEnergy_le hd hD hDb hμ h hR hBD hg hgc hg1 hrR hμr
  have hbdd : BddAbove (range fun k : ℕ => fkEnergy μ D k g q R) := ⟨L, by rintro _ ⟨k, rfl⟩; exact hL k⟩
  have hGo := isOpen_fkGap hd hD hDb hμ h hR hBD hg hgc hg1 n η
  have hGD : {x | x ∈ ball q R ∧ η < u n x - fkLimit μ D g q R x} ⊆ D := fun x hx =>
    hBD (ball_subset_closedBall hx.1)
  rw [brownianCapacity_eq_openCapacity hGo hGD]
  refine openCapacity_le fun K hK hKG => ?_
  -- a single `m` works on `K`
  set U : ℕ → Set (Euc d) := fun m => ball q R ∩ {x | η < u n x - u m x}
  have hUo : ∀ m, IsOpen (U m) := fun m => isOpen_ball.inter (isOpen_lt continuous_const
    ((continuous_feynmanKacValue hd hD hDb hμ h (Nat.cast_nonneg n) hR hBD hg hgc).sub
      (continuous_feynmanKacValue hd hD hDb hμ h (Nat.cast_nonneg m) hR hBD hg hgc)))
  have hUmono : Monotone U := by
    intro m m' hmm' x hx
    refine ⟨hx.1, ?_⟩
    have := feynmanKacValue_anti hd hD hDb hμ h hR hBD hg hgc hg1 (Nat.cast_nonneg m)
      (by exact_mod_cast hmm' : (m : ℝ) ≤ m') (ball_subset_closedBall hx.1)
    have h2 : η < u n x - u m x := hx.2
    show η < u n x - u m' x
    linarith
  have hcover : K ⊆ ⋃ m, U m := by
    intro x hx
    obtain ⟨hxB, hxη⟩ := hKG hx
    have hlim := tendsto_fkLimit hd hD hDb hμ h hR hBD hg hgc hg1 (ball_subset_closedBall hxB)
    obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds (show fkLimit μ D g q R x < u n x - η by linarith))).exists
    exact mem_iUnion.2 ⟨m, hxB, by show η < u n x - u m x; linarith⟩
  obtain ⟨m₀, hm₀⟩ := hK.elim_directed_cover U hUo hcover (hUmono.directed_le)
  set m := max m₀ n
  have hKU : K ⊆ U m := hm₀.trans (hUmono (le_max_left _ _))
  have hbound := compactCapacity_fkGap_le hd hD hDb hμ h hR hBD hg hgc hg1 hrR hμr (le_max_right m₀ n) hη hK
    (fun x hx => (hKU hx).1) (fun x hx => (hKU hx).2)
  refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
  have hEm : fkEnergy μ D m g q R ≤ ⨆ k : ℕ, fkEnergy μ D k g q R := le_ciSup hbdd m
  have : IsFiniteMeasure (volume.restrict (ball q R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hd1 : 1 ≤ d := by omega
  have hIcc : ∀ k : ℕ, ∀ x ∈ ball q R, 0 ≤ u k x ∧ u k x ≤ 1 := fun k x hx =>
    feynmanKacValue_mem_Icc hd1 hR hg1 (Nat.cast_nonneg k) (ball_subset_closedBall hx) _
  have hI : ∫ x in ball q R, (u n x - u m x) ^ 2 ≤ ∫ x in ball q R, (u n x - fkLimit μ D g q R x) ^ 2 := by
    refine setIntegral_mono_on ?_ ?_ isOpen_ball.measurableSet fun x hx => ?_
    · refine Integrable.of_bound (C := 1)
        ((((continuous_feynmanKacValue hd hD hDb hμ h (Nat.cast_nonneg n) hR hBD hg hgc).sub
          (continuous_feynmanKacValue hd hD hDb hμ h (Nat.cast_nonneg m) hR hBD hg hgc)).pow 2).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      have h1 := hIcc n x hx
      have h2 := hIcc m x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    · refine Integrable.of_bound (C := 1)
        ((((continuous_feynmanKacValue hd hD hDb hμ h (Nat.cast_nonneg n) hR hBD hg hgc).measurable.sub
          (measurable_fkLimit hd hD hDb hμ h hR hBD hg hgc hg1)).pow_const 2).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      have h1 := hIcc n x hx
      have h2 := fkLimit_nonneg hd hD hDb hμ h hR hBD hg hgc hg1 (ball_subset_closedBall hx)
      have h3 := fkLimit_le hd hD hDb hμ h hR hBD hg hgc hg1 (ball_subset_closedBall hx) n
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    · have h1 := fkLimit_le hd hD hDb hμ h hR hBD hg hgc hg1 (ball_subset_closedBall hx) m
      have h2 := feynmanKacValue_anti hd hD hDb hμ h hR hBD hg hgc hg1 (Nat.cast_nonneg n)
        (by exact_mod_cast (le_max_right m₀ n) : (n : ℝ) ≤ m) (ball_subset_closedBall hx)
      have h0 : 0 ≤ u n x - u m x := by linarith
      exact pow_le_pow_left₀ h0 (by linarith) 2
  have hη2 : 0 < η ^ 2 := by positivity
  rw [div_le_div_iff_of_pos_right hη2]
  linarith

/-- The capacities of the gap sets tend to `0`. -/
theorem tendsto_brownianCapacity_fkGap {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => brownianCapacity D {x | x ∈ ball q R ∧
      η < feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R) x - fkLimit μ D g q R x}) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := exists_fkEnergy_le hd hD hDb hμ h hR hBD hg hgc hg1 hrR hμr
  have hbdd : BddAbove (range fun k : ℕ => fkEnergy μ D k g q R) := ⟨L, by rintro _ ⟨k, rfl⟩; exact hL k⟩
  have hE : Tendsto (fun n : ℕ => fkEnergy μ D n g q R) atTop (𝓝 (⨆ k : ℕ, fkEnergy μ D k g q R)) :=
    tendsto_atTop_ciSup (fun n m hnm => fkEnergy_mono hd hD hDb hμ h hR hBD hg hgc hg1 hrR hμr hnm) hbdd
  have : IsFiniteMeasure (volume.restrict (ball q R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hd1 : 1 ≤ d := by omega
  have hI : Tendsto (fun n : ℕ => ∫ x in ball q R, (feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R) x -
      fkLimit μ D g q R x) ^ 2) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict (ball q R))
      (F := fun n : ℕ => fun x => (feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R) x -
        fkLimit μ D g q R x) ^ 2) (f := fun _ => 0) (fun _ => 1)
      (fun n => (((continuous_feynmanKacValue hd hD hDb hμ h (Nat.cast_nonneg n) hR hBD hg hgc).measurable.sub
        (measurable_fkLimit hd hD hDb hμ h hR hBD hg hgc hg1)).pow_const 2).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · simpa using this
    · intro n
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      have h1 := feynmanKacValue_mem_Icc hd1 hR hg1 (Nat.cast_nonneg n) (ball_subset_closedBall hx) (measurePCAF μ D)
      have h2 := fkLimit_nonneg hd hD hDb hμ h hR hBD hg hgc hg1 (ball_subset_closedBall hx)
      have h3 := fkLimit_le hd hD hDb hμ h hR hBD hg hgc hg1 (ball_subset_closedBall hx) n
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      have hlim := tendsto_fkLimit hd hD hDb hμ h hR hBD hg hgc hg1 (ball_subset_closedBall hx)
      have := ((hlim.sub_const (fkLimit μ D g q R x)).pow 2)
      simpa using this
  have hbound : Tendsto (fun n : ℕ => ENNReal.ofReal ((2 * ((⨆ k : ℕ, fkEnergy μ D k g q R) - fkEnergy μ D n g q R) +
      ∫ x in ball q R, (feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R) x - fkLimit μ D g q R x) ^ 2) /
        η ^ 2)) atTop (𝓝 0) := by
    have h1 := ((((tendsto_const_nhds (x := ⨆ k : ℕ, fkEnergy μ D k g q R)).sub hE).const_mul 2).add hI).div_const
      (η ^ 2)
    simp only [sub_self, mul_zero, add_zero, zero_div] at h1
    simpa using ENNReal.tendsto_ofReal h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound (fun n => zero_le)
    (fun n => brownianCapacity_fkGap_le hd hD hDb hμ h hR hBD hg hgc hg1 hrR hμr n hη)

/-- **The level sets of `fkLimit` are quasi-open** (`fkLimit` is quasi-continuous on `B`). -/
theorem isQuasiOpen_fkLimit_gt (c : ℝ) : IsQuasiOpen D {x | x ∈ ball q R ∧ c < fkLimit μ D g q R x} := by
  refine ⟨fun x hx => hBD (ball_subset_closedBall hx.1), fun ε hε => ?_⟩
  obtain ⟨ε', hε'pos, hε'sum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  -- choose `n_j` with small gap capacity, `η_j = 1/(j+1)`
  have hchoose : ∀ j : ℕ, ∃ n : ℕ, brownianCapacity D {x | x ∈ ball q R ∧
      1 / ((j : ℝ) + 1) < feynmanKacValue (measurePCAF μ D) (n : ℝ) g (ball q R) x - fkLimit μ D g q R x} <
        ε' j := fun j =>
    ((tendsto_brownianCapacity_fkGap hd hD hDb hμ h hR hBD hg hgc hg1 hrR hμr
      (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1))).eventually (gt_mem_nhds (by simpa using hε'pos j))).exists
  choose n hn using hchoose
  set Gj := fun j : ℕ => {x | x ∈ ball q R ∧
    1 / ((j : ℝ) + 1) < feynmanKacValue (measurePCAF μ D) (n j : ℝ) g (ball q R) x - fkLimit μ D g q R x}
  set G := ⋃ j, Gj j
  have hGo : IsOpen G := isOpen_iUnion fun j => isOpen_fkGap hd hD hDb hμ h hR hBD hg hgc hg1 (n j) _
  have hGB : G ⊆ ball q R := iUnion_subset fun j x hx => hx.1
  refine ⟨G, hGo, hGB.trans (ball_subset_closedBall.trans hBD), ?_, ?_⟩
  · calc brownianCapacity D G ≤ ∑' j, brownianCapacity D (Gj j) := brownianCapacity_iUnion_le Gj
      _ ≤ ∑' j, (ε' j : ℝ≥0∞) := ENNReal.tsum_le_tsum fun j => (hn j).le
      _ < ε := hε'sum
  · -- `fkLimit` is continuous on `B \ G`
    set S := ball q R \ G
    have hunif : TendstoUniformlyOn (fun j x => feynmanKacValue (measurePCAF μ D) (n j : ℝ) g (ball q R) x)
        (fkLimit μ D g q R) atTop S := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε₁ hε₁
      obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hε₁
      filter_upwards [eventually_ge_atTop J] with j hj x hx
      have hxG : x ∉ Gj j := fun h' => hx.2 (mem_iUnion.2 ⟨j, h'⟩)
      have hle : feynmanKacValue (measurePCAF μ D) (n j : ℝ) g (ball q R) x - fkLimit μ D g q R x ≤
          1 / ((j : ℝ) + 1) := by
        by_contra hlt
        exact hxG ⟨hx.1, lt_of_not_ge hlt⟩
      have h0 := fkLimit_le hd hD hDb hμ h hR hBD hg hgc hg1 (ball_subset_closedBall hx.1) (n j)
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      calc _ ≤ 1 / ((j : ℝ) + 1) := hle
        _ ≤ 1 / ((J : ℝ) + 1) := by gcongr
        _ < ε₁ := hJ
    have hcont : ContinuousOn (fkLimit μ D g q R) S :=
      hunif.continuousOn (Frequently.of_forall fun j =>
        (continuous_feynmanKacValue hd hD hDb hμ h (Nat.cast_nonneg (n j)) hR hBD hg hgc).continuousOn)
    obtain ⟨O, hO, hOS⟩ := (_root_.continuousOn_iff'.1 hcont) (Ioi c) isOpen_Ioi
    have hset : {x | x ∈ ball q R ∧ c < fkLimit μ D g q R x} ∪ G = (O ∩ ball q R) ∪ G := by
      ext x
      constructor
      · rintro (⟨hxB, hxc⟩ | hxG)
        · by_cases hxG : x ∈ G
          · exact Or.inr hxG
          · have : x ∈ fkLimit μ D g q R ⁻¹' Ioi c ∩ S := ⟨hxc, hxB, hxG⟩
            rw [hOS] at this
            exact Or.inl ⟨this.1, hxB⟩
        · exact Or.inr hxG
      · rintro (⟨hxO, hxB⟩ | hxG)
        · by_cases hxG : x ∈ G
          · exact Or.inr hxG
          · have : x ∈ O ∩ S := ⟨hxO, hxB, hxG⟩
            rw [← hOS] at this
            exact Or.inl ⟨hxB, this.1⟩
        · exact Or.inr hxG
    rw [hset]
    exact (hO.inter isOpen_ball).union hGo

end QC

end ParameterizedWalk
