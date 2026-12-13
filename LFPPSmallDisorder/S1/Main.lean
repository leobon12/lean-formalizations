import LFPPSmallDisorder.S1.SF
import LFPPSmallDisorder.S1.Net
import HigherDimLFPP.Frozen.MainTheorem

/-!
# S1d — Route S1: `κ_d ≤ B` from a logarithmic bound on the smooth action

Packet P-LS-S1d of `planning/PACKETS-LS.md`; nodes `L2:S1-SCALE`, `L2:S1-MAIN`,
`L2:S1-MAIN#params`, `L2:S1-MAIN#seq-change`, `SD:eq1.8-upper#route-S1`
(LS-L2 §6 Steps 6–7; blueprint `blueprint/LS-L2.md` §6).

Headline `P_S1d_kappa_le_of_meanMaxAction`: if `K_1(C_ε) ≤ B log ε⁻¹ + c` for all `ε ∈ (0,1)`
(`K_1 = meanMaxAction (d − 1) 1`, `C_ε = heatLineCov (d − 1) ε`), then `κ_d ≤ B`.

* Pinned dyadic paths (`DyPath`): `S1d_dyPath_continuousOn` (continuous on `[0, T]`), hence
  `S1d_heat_psd` (PSD of `pathCov` of `C_ε` on every finite family, by U2); time rescaling
  `S1d_timeScale` (`g(s) = f(κ s)`, `DyPath m T → DyPath m (T/κ)`), with
  `pathCov_{T/κ}(g, g') = κ⁻¹ pathCov_T(f, f')` and `kin_a(g; T/κ) = κ kin_a(f; T)`.
* `L2:S1-SCALE`: `S1d_gEM_timeScale` / `S1d_actionSup_timeScale_le`
  (`Φ_a(C, T) ≤ s Φ_{a/s³}(C, T/s²)`), (K-def) `S1d_actionSup_le_mul_meanMaxAction`, and the
  equality `S1d_meanMaxAction_kinetic_scale` (`K_a(C) = a^{-1/3} K_1(C)`).
* `L2:S1-MAIN#params` (`S1d_kappa_le_of_theta`): at fixed `θ`, S1b's net `N_n`, `R_n = K₁ n`,
  `ε_n = (K₂ 2ⁿ n³)⁻¹`; S1c and SCALE give `A_n ≤ x^{-1/2} x^{-1/6} (B log ε_n⁻¹ + c) + O(√n)`,
  `x = 1 − θ/√(2π)`.
* `L2:S1-MAIN#seq-change` (`S1d_le_of_tendsto_div`, `S1d_err_le`): `log ε_n⁻¹ = n log 2 + O(log n)`
  and `A_n/(n log 2) → κ_d` (`HigherDimLFPP.theorem11`, part 3) give `κ_d ≤ x^{-2/3} B`.
* `L2:S1-MAIN`: `θ ↓ 0`.  `SD:eq1.8-upper#route-S1`: `S1d_kappa_upper_of` (U11 as hypothesis).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd A kappa Vg gCov energy)
open LQGDimension (gaussianExpectedMax PSDOn)

/-! ## Pinned dyadic paths: continuity and time rescaling -/

/-- A pinned dyadic path is continuous on `[0, j T / 2ⁿ]` for every `j ≤ 2ⁿ` (`n` its level). -/
theorem S1d_dyPath_continuousOn_aux {m : ℕ} {T : ℝ} (hT : 0 ≤ T) {n : ℕ} {f : ℝ → Rd m}
    (hpiece : ∀ k : ℕ, k < 2 ^ n → ∃ α β : Rd m,
      ∀ t ∈ Icc ((k : ℝ) * T / 2 ^ n) (((k : ℝ) + 1) * T / 2 ^ n), f t = t • α + β) :
    ∀ j : ℕ, j ≤ 2 ^ n → ContinuousOn f (Icc 0 ((j : ℝ) * T / 2 ^ n)) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 : (0 : ℝ) ≤ (j : ℝ) * T / 2 ^ n := by positivity
    have h2 : (j : ℝ) * T / 2 ^ n ≤ ((j : ℝ) + 1) * T / 2 ^ n := by gcongr; linarith
    rw [Nat.cast_succ, ← Icc_union_Icc_eq_Icc h1 h2]
    refine (ih (by omega)).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
    obtain ⟨α, β, h⟩ := hpiece j (by omega)
    exact ((continuous_id.smul continuous_const).add continuous_const).continuousOn.congr
      (fun x hx => h x hx)

/-- A pinned dyadic path is continuous on `[0, T]`. -/
theorem S1d_dyPath_continuousOn {m : ℕ} {T : ℝ} (hT : 0 ≤ T) {f : ℝ → Rd m}
    (hf : f ∈ DyPath m T) : ContinuousOn f (Icc 0 T) := by
  obtain ⟨-, -, -, n, hpiece⟩ := hf
  have := S1d_dyPath_continuousOn_aux hT hpiece (2 ^ n) le_rfl
  have hL : (0 : ℝ) < 2 ^ n := by positivity
  rwa [Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc, mul_div_cancel₀ T hL.ne'] at this

/-- PSD of the path covariance of `C_ε` on every finite family of pinned dyadic paths. -/
theorem S1d_heat_psd (m : ℕ) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {T : ℝ} (hT : 0 ≤ T)
    (F : Finset (DyPath m T)) :
    PSDOn F (fun f g => pathCov m (heatLineCov m ε) T (f : ℝ → Rd m) g) :=
  pathCov_psdOn_of_continuousOn m (P_U2_Beps_mixture hε).1 hT F (fun f => (f : ℝ → Rd m))
    (fun f _ => S1d_dyPath_continuousOn hT f.2)

/-- Time rescaling `g(s) = f(κ s)`. -/
def S1d_timeScale (m : ℕ) (κ : ℝ) (f : ℝ → Rd m) : ℝ → Rd m := fun s => f (κ * s)

/-- `DyPath m T` is mapped into `DyPath m (T / κ)` by the time rescaling `s ↦ κ s`. -/
theorem S1d_timeScale_mem {m : ℕ} {κ T : ℝ} (hκ : 0 < κ) {f : ℝ → Rd m} (hf : f ∈ DyPath m T) :
    S1d_timeScale m κ f ∈ DyPath m (T / κ) := by
  obtain ⟨h0, h1, hout, n, hpiece⟩ := hf
  refine ⟨by simp [S1d_timeScale, h0], ?_, fun s hs => ?_, ⟨n, fun k hk => ?_⟩⟩
  · show f (κ * (T / κ)) = 0
    rw [mul_div_cancel₀ T hκ.ne']
    exact h1
  · have : κ * s ∉ Icc (0 : ℝ) T := by
      intro h
      apply hs
      refine ⟨(mul_nonneg_iff_of_pos_left hκ).1 h.1, ?_⟩
      rw [le_div_iff₀ hκ, mul_comm]
      exact h.2
    exact hout _ this
  · obtain ⟨α, β, h⟩ := hpiece k hk
    refine ⟨κ • α, β, fun s hs => ?_⟩
    have hmem : κ * s ∈ Icc ((k : ℝ) * T / 2 ^ n) (((k : ℝ) + 1) * T / 2 ^ n) := by
      have e1 : κ * ((k : ℝ) * (T / κ) / 2 ^ n) = (k : ℝ) * T / 2 ^ n := by field_simp
      have e2 : κ * (((k : ℝ) + 1) * (T / κ) / 2 ^ n) = ((k : ℝ) + 1) * T / 2 ^ n := by
        field_simp
      constructor
      · rw [← e1]; exact mul_le_mul_of_nonneg_left hs.1 hκ.le
      · rw [← e2]; exact mul_le_mul_of_nonneg_left hs.2 hκ.le
    show f (κ * s) = _
    rw [h _ hmem, smul_smul, mul_comm κ s]

theorem S1d_pathCov_timeScale (m : ℕ) (C : Rd m → ℝ) {κ : ℝ} (hκ : 0 < κ) (T : ℝ)
    (f g : ℝ → Rd m) :
    pathCov m C (T / κ) (S1d_timeScale m κ f) (S1d_timeScale m κ g) = κ⁻¹ * pathCov m C T f g := by
  unfold pathCov S1d_timeScale
  rw [intervalIntegral.integral_comp_mul_left (fun t => C (f t - g t)) hκ.ne', mul_zero,
    mul_div_cancel₀ T hκ.ne', smul_eq_mul]

theorem S1d_deriv_timeScale (m : ℕ) (κ : ℝ) (f : ℝ → Rd m) (s : ℝ) :
    deriv (S1d_timeScale m κ f) s = κ • deriv f (κ * s) :=
  deriv_comp_mul_left κ f s

theorem S1d_kinetic_timeScale (m : ℕ) {κ : ℝ} (hκ : 0 < κ) (a T : ℝ) (f : ℝ → Rd m) :
    kinetic m a (T / κ) (S1d_timeScale m κ f) = κ * kinetic m a T f := by
  unfold kinetic
  have : ∀ s, ‖deriv (S1d_timeScale m κ f) s‖ ^ 2 = κ ^ 2 * ‖deriv f (κ * s)‖ ^ 2 := by
    intro s
    rw [S1d_deriv_timeScale, norm_smul, Real.norm_of_nonneg hκ.le, mul_pow]
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun t => ‖deriv f t‖ ^ 2) hκ.ne', mul_zero,
    mul_div_cancel₀ T hκ.ne', smul_eq_mul]
  field_simp

/-! ## `L2:S1-SCALE`: kinetic scaling of the smooth action -/

/-- **Time rescaling of one family** (`L2:S1-SCALE`): `t ↦ s² t` maps a family `F ⊆ DyPath m T` to
a family of `DyPath m (T / s²)` with `E max_F (Y_T − kin_a) = s · E max_{F'} (Y_{T/s²} − kin_{a/s³})`. -/
theorem S1d_gEM_timeScale (m : ℕ) (C : Rd m → ℝ)
    (hC : ∀ T : ℝ, 0 ≤ T → ∀ F : Finset (DyPath m T),
      PSDOn F (fun f g => pathCov m C T (f : ℝ → Rd m) g))
    {s T : ℝ} (hs : 0 < s) (hT : 0 < T) (a : ℝ) (F : Finset (DyPath m T)) :
    ((gaussianExpectedMax F (fun f g => pathCov m C T (f : ℝ → Rd m) g)
        (fun f => -kinetic m a T (f : ℝ → Rd m)) : ℝ) : EReal) ≤
      (s : EReal) * actionSup m C (a / s ^ 3) (T / s ^ 2) := by
  classical
  have hs2 : 0 < s ^ 2 := by positivity
  let φ : DyPath m T → DyPath m (T / s ^ 2) := fun f =>
    ⟨S1d_timeScale m (s ^ 2) f, S1d_timeScale_mem hs2 f.2⟩
  have hT' : 0 ≤ T / s ^ 2 := by positivity
  have key : gaussianExpectedMax F (fun f g => pathCov m C T (f : ℝ → Rd m) g)
        (fun f => -kinetic m a T (f : ℝ → Rd m)) =
      s * gaussianExpectedMax (F.image φ)
        (fun f g => pathCov m C (T / s ^ 2) (f : ℝ → Rd m) g)
        (fun f => -kinetic m (a / s ^ 3) (T / s ^ 2) (f : ℝ → Rd m)) := by
    rw [S1c_gEM_scale F _ (hC T hT.le F) _ hs,
      HigherDimLFPP.Var.gEM_image F φ _ _ (hC _ hT' _)]
    congr 1
    have hb : (fun f : DyPath m T => -kinetic m a T (f : ℝ → Rd m) / s) =
        fun f => -kinetic m (a / s ^ 3) (T / s ^ 2) ((φ f : DyPath m (T / s ^ 2)) : ℝ → Rd m) := by
      funext f
      change -kinetic m a T (f : ℝ → Rd m) / s =
        -kinetic m (a / s ^ 3) (T / s ^ 2) (S1d_timeScale m (s ^ 2) f)
      rw [S1d_kinetic_timeScale m hs2]
      unfold kinetic
      field_simp
    rw [hb]
    refine LQGDimension.gaussianExpectedMax_congr F _ (fun f _ g _ => ?_)
    change pathCov m C T (f : ℝ → Rd m) g / s ^ 2 =
      pathCov m C (T / s ^ 2) (S1d_timeScale m (s ^ 2) f) (S1d_timeScale m (s ^ 2) g)
    rw [S1d_pathCov_timeScale m C hs2]
    field_simp
  rw [key, EReal.coe_mul]
  refine mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.2 hs.le)
  exact le_iSup (fun F' : Finset (DyPath m (T / s ^ 2)) =>
    ((gaussianExpectedMax F' (fun f g => pathCov m C (T / s ^ 2) (f : ℝ → Rd m) g)
      (fun f => -kinetic m (a / s ^ 3) (T / s ^ 2) (f : ℝ → Rd m)) : ℝ) : EReal)) (F.image φ)

/-- `Φ_a(C, T) ≤ s · Φ_{a/s³}(C, T/s²)` (`L2:S1-SCALE`, one direction; equality follows by `s ↦ s⁻¹`). -/
theorem S1d_actionSup_timeScale_le (m : ℕ) (C : Rd m → ℝ)
    (hC : ∀ T : ℝ, 0 ≤ T → ∀ F : Finset (DyPath m T),
      PSDOn F (fun f g => pathCov m C T (f : ℝ → Rd m) g))
    {s T : ℝ} (hs : 0 < s) (hT : 0 < T) (a : ℝ) :
    actionSup m C a T ≤ (s : EReal) * actionSup m C (a / s ^ 3) (T / s ^ 2) :=
  iSup_le fun F => S1d_gEM_timeScale m C hC hs hT a F

/-- (K-def) at horizon `T`: `Φ_a(C, T) ≤ T · K_a(C)`. -/
theorem S1d_actionSup_le_mul_meanMaxAction (m : ℕ) (C : Rd m → ℝ) (a : ℝ) {T : ℝ} (hT : 0 < T) :
    actionSup m C a T ≤ (T : EReal) * meanMaxAction m a C := by
  have h : actionSup m C a T / (T : EReal) ≤ meanMaxAction m a C :=
    le_iSup₂ (f := fun (T : ℝ) (_ : 0 < T) => actionSup m C a T / (T : EReal)) T hT
  exact (EReal.div_le_iff_le_mul (EReal.coe_pos.2 hT) (EReal.coe_ne_top T)).1 h

/-- The bound used by `L2:S1-MAIN`: at stiffness `s³` and horizon `T`, a bound `K_1(C) ≤ M`
gives `Φ_{s³}(C, T) ≤ (T / s) M`. -/
theorem S1d_actionSup_cube_le (m : ℕ) (C : Rd m → ℝ)
    (hC : ∀ T : ℝ, 0 ≤ T → ∀ F : Finset (DyPath m T),
      PSDOn F (fun f g => pathCov m C T (f : ℝ → Rd m) g))
    {s T M : ℝ} (hs : 0 < s) (hT : 0 < T) (hM : meanMaxAction m 1 C ≤ (M : EReal)) :
    actionSup m C (s ^ 3) T ≤ ((T / s * M : ℝ) : EReal) := by
  have h1 := S1d_actionSup_timeScale_le m C hC hs hT (s ^ 3)
  rw [div_self (by positivity)] at h1
  have hT2 : 0 < T / s ^ 2 := by positivity
  have h2 := S1d_actionSup_le_mul_meanMaxAction m C 1 hT2
  have h3 : ((T / s ^ 2 : ℝ) : EReal) * meanMaxAction m 1 C ≤ ((T / s ^ 2 : ℝ) : EReal) * (M : EReal) :=
    mul_le_mul_of_nonneg_left hM (EReal.coe_nonneg.2 hT2.le)
  have h4 : (s : EReal) * actionSup m C 1 (T / s ^ 2) ≤
      (s : EReal) * (((T / s ^ 2 : ℝ) : EReal) * (M : EReal)) :=
    mul_le_mul_of_nonneg_left (h2.trans h3) (EReal.coe_nonneg.2 hs.le)
  refine h1.trans (h4.trans (le_of_eq ?_))
  rw [← EReal.coe_mul, ← EReal.coe_mul]
  congr 1
  field_simp

/-- **`L2:S1-SCALE`, cube form**: `K_{s³}(C) = s⁻¹ K_1(C)` in `EReal`. -/
theorem S1d_meanMaxAction_cube (m : ℕ) (C : Rd m → ℝ)
    (hC : ∀ T : ℝ, 0 ≤ T → ∀ F : Finset (DyPath m T),
      PSDOn F (fun f g => pathCov m C T (f : ℝ → Rd m) g))
    {s : ℝ} (hs : 0 < s) :
    meanMaxAction m (s ^ 3) C = ((s⁻¹ : ℝ) : EReal) * meanMaxAction m 1 C := by
  have hs0 : (0 : EReal) ≤ ((s⁻¹ : ℝ) : EReal) := EReal.coe_nonneg.2 (inv_pos.2 hs).le
  apply le_antisymm
  · refine iSup₂_le fun T hT => ?_
    rw [EReal.div_le_iff_le_mul (EReal.coe_pos.2 hT) (EReal.coe_ne_top T)]
    have h1 := S1d_actionSup_timeScale_le m C hC hs hT (s ^ 3)
    rw [div_self (by positivity)] at h1
    have hT2 : 0 < T / s ^ 2 := by positivity
    have h2 := S1d_actionSup_le_mul_meanMaxAction m C 1 hT2
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (EReal.coe_nonneg.2 hs.le)).trans (le_of_eq ?_))
    rw [← mul_assoc, ← mul_assoc, ← EReal.coe_mul, ← EReal.coe_mul]
    congr 2
    field_simp
  · have hM : meanMaxAction m 1 C ≤ (s : EReal) * meanMaxAction m (s ^ 3) C := by
      refine iSup₂_le fun T hT => ?_
      rw [EReal.div_le_iff_le_mul (EReal.coe_pos.2 hT) (EReal.coe_ne_top T)]
      have h1 := S1d_actionSup_timeScale_le m C hC (inv_pos.2 hs) hT 1
      have e1 : (1 : ℝ) / s⁻¹ ^ 3 = s ^ 3 := by field_simp
      have e2 : T / s⁻¹ ^ 2 = T * s ^ 2 := by field_simp
      rw [e1, e2] at h1
      have hT2 : 0 < T * s ^ 2 := by positivity
      have h2 := S1d_actionSup_le_mul_meanMaxAction m C (s ^ 3) hT2
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 hs0).trans (le_of_eq ?_))
      rw [← mul_assoc, ← mul_assoc, ← EReal.coe_mul, ← EReal.coe_mul]
      congr 2
      field_simp
    calc ((s⁻¹ : ℝ) : EReal) * meanMaxAction m 1 C
        ≤ ((s⁻¹ : ℝ) : EReal) * ((s : EReal) * meanMaxAction m (s ^ 3) C) :=
          mul_le_mul_of_nonneg_left hM hs0
      _ = meanMaxAction m (s ^ 3) C := by
          rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hs.ne', EReal.coe_one, one_mul]

/-- **`L2:S1-SCALE`** (kinetic scaling, time rescaling `t ↦ a^{2/3} t`):
`K_a(C) = a^{-1/3} K_1(C)` for `a > 0`, in `EReal`. -/
theorem S1d_meanMaxAction_kinetic_scale (m : ℕ) (C : Rd m → ℝ)
    (hC : ∀ T : ℝ, 0 ≤ T → ∀ F : Finset (DyPath m T),
      PSDOn F (fun f g => pathCov m C T (f : ℝ → Rd m) g))
    {a : ℝ} (ha : 0 < a) :
    meanMaxAction m a C = ((a ^ (-(1 / 3 : ℝ)) : ℝ) : EReal) * meanMaxAction m 1 C := by
  have hs : 0 < a ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ha _
  have h3 : (a ^ (1 / 3 : ℝ)) ^ 3 = a := by
    rw [← Real.rpow_mul_natCast ha.le]
    norm_num
  have hinv : (a ^ (1 / 3 : ℝ))⁻¹ = a ^ (-(1 / 3 : ℝ)) := (Real.rpow_neg ha.le _).symm
  have := S1d_meanMaxAction_cube m C hC hs
  rwa [h3, hinv] at this

/-! ## `L2:S1-MAIN#seq-change`: the limit step -/

/-- If `u_n ≤ L n log 2 + K √n` for `n ≥ 1` and `u_n / (n log 2) → κ`, then `κ ≤ L`. -/
theorem S1d_le_of_tendsto_div {u : ℕ → ℝ} {κ L K : ℝ}
    (hu : Tendsto (fun n : ℕ => u n / ((n : ℝ) * Real.log 2)) atTop (𝓝 κ))
    (hbd : ∀ n : ℕ, 1 ≤ n → u n ≤ L * ((n : ℝ) * Real.log 2) + K * Real.sqrt n) : κ ≤ L := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hv : Tendsto (fun n : ℕ => L + K / (Real.sqrt n * Real.log 2)) atTop (𝓝 L) := by
    have h1 : Tendsto (fun n : ℕ => Real.sqrt n * Real.log 2) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hlog
    have h2 := (tendsto_const_nhds (x := K)).div_atTop h1
    simpa using (tendsto_const_nhds (x := L)).add h2
  refine le_of_tendsto_of_tendsto hu hv ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hpos : 0 < (n : ℝ) * Real.log 2 := by positivity
  rw [div_le_iff₀ hpos]
  have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
  have e : (L + K / (Real.sqrt n * Real.log 2)) * ((n : ℝ) * Real.log 2) =
      L * ((n : ℝ) * Real.log 2) + K * Real.sqrt n := by
    have hnq : (n : ℝ) / Real.sqrt n = Real.sqrt n := by rw [div_eq_iff hsq.ne', hsn]
    have e1 : (L + K / (Real.sqrt n * Real.log 2)) * ((n : ℝ) * Real.log 2) =
        L * ((n : ℝ) * Real.log 2) + K * ((n : ℝ) / Real.sqrt n) := by
      field_simp
    rw [e1, hnq]
  rw [e]
  exact hbd n hn

/-- The error of `L2:S1-MAIN#params` is `O(√n)`: with `log ε_n⁻¹ = log K₂ + n log 2 + 3 log n`. -/
theorem S1d_err_le {n : ℕ} (hn : 1 ≤ n) (Λ B c lam C₀ : ℝ) {K₂ : ℝ} (hK₂ : 1 ≤ K₂) :
    Λ * (B * (Real.log K₂ + (n : ℝ) * Real.log 2 + 3 * Real.log n) + c) + lam + C₀ * Real.sqrt n ≤
      Λ * B * ((n : ℝ) * Real.log 2) +
        (|Λ * B| * (Real.log K₂ + 6) + |Λ * c| + |lam| + |C₀|) * Real.sqrt n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq1 : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hn'
  have hsq0 : 0 < Real.sqrt n := by linarith
  have hlogn0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlogn : Real.log n ≤ 2 * Real.sqrt n := by
    have h1 := Real.log_le_sub_one_of_pos hsq0
    rw [Real.log_sqrt (by linarith)] at h1
    linarith
  have hK : 0 ≤ Real.log K₂ := Real.log_nonneg hK₂
  have hX : Real.log K₂ + 3 * Real.log n ≤ (Real.log K₂ + 6) * Real.sqrt n := by
    have : Real.log K₂ ≤ Real.log K₂ * Real.sqrt n := le_mul_of_one_le_right hK hsq1
    nlinarith
  have t1 : Λ * B * (Real.log K₂ + 3 * Real.log n) ≤
      |Λ * B| * ((Real.log K₂ + 6) * Real.sqrt n) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hX (abs_nonneg _))
  have t2 : Λ * c ≤ |Λ * c| * Real.sqrt n :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hsq1)
  have t3 : lam ≤ |lam| * Real.sqrt n :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hsq1)
  have t4 : C₀ * Real.sqrt n ≤ |C₀| * Real.sqrt n :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hsq0.le
  have e : Λ * (B * (Real.log K₂ + (n : ℝ) * Real.log 2 + 3 * Real.log n) + c) =
      Λ * B * ((n : ℝ) * Real.log 2) + Λ * B * (Real.log K₂ + 3 * Real.log n) + Λ * c := by ring
  rw [e]
  nlinarith

/-! ## `L2:S1-MAIN#params`: the parameter choice at fixed `θ` -/

/-- `R_n = K₁ n` with `K₁ = 1 + 2√(2|B₀|)/θ` satisfies the premises `hR`, `hR1` of S1c. -/
theorem S1d_R_ok {θ : ℝ} (hθ : 0 < θ) (B₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    2 * Real.sqrt (2 * B₀ * n) / θ ≤ (1 + 2 * Real.sqrt (2 * |B₀|) / θ) * n ∧
      1 ≤ (1 + 2 * Real.sqrt (2 * |B₀|) / θ) * n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ 2 * Real.sqrt (2 * |B₀|) / θ := by positivity
  refine ⟨?_, by nlinarith⟩
  have hsn : Real.sqrt n ≤ n := Real.sqrt_le_self_iff.2 (Or.inr hn')
  have h1 : Real.sqrt (2 * B₀ * n) ≤ Real.sqrt (2 * |B₀|) * n :=
    calc Real.sqrt (2 * B₀ * n) ≤ Real.sqrt (2 * |B₀| * n) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith [le_abs_self B₀]) (by linarith))
      _ = Real.sqrt (2 * |B₀|) * Real.sqrt n := Real.sqrt_mul (by positivity) _
      _ ≤ Real.sqrt (2 * |B₀|) * n := mul_le_mul_of_nonneg_left hsn (Real.sqrt_nonneg _)
  have h2 : 2 * Real.sqrt (2 * B₀ * n) / θ ≤ 2 * Real.sqrt (2 * |B₀|) / θ * n := by
    have h3 : 2 * Real.sqrt (2 * B₀ * n) / θ ≤ 2 * (Real.sqrt (2 * |B₀|) * n) / θ :=
      div_le_div_of_nonneg_right (by linarith) hθ.le
    have e : 2 * (Real.sqrt (2 * |B₀|) * n) / θ = 2 * Real.sqrt (2 * |B₀|) / θ * n := by ring
    linarith
  nlinarith

/-- `ε_n = (K₂ 2ⁿ n³)⁻¹` lies in `(0, 1)` and `log ε_n⁻¹ = log K₂ + n log 2 + 3 log n`. -/
theorem S1d_eps_ok {K₂ : ℝ} (hK₂ : 1 ≤ K₂) {n : ℕ} (hn : 1 ≤ n) :
    (K₂ * 2 ^ n * (n : ℝ) ^ 3)⁻¹ ∈ Ioo (0 : ℝ) 1 ∧
      Real.log (K₂ * 2 ^ n * (n : ℝ) ^ 3)⁻¹⁻¹ =
        Real.log K₂ + (n : ℝ) * Real.log 2 + 3 * Real.log n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn'
  have hP : 1 < K₂ * 2 ^ n * (n : ℝ) ^ 3 := by
    have : (2 : ℝ) ≤ K₂ * 2 ^ n := by nlinarith
    nlinarith
  refine ⟨⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ hP⟩, ?_⟩
  rw [inv_inv, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- **`L2:S1-MAIN` at fixed `θ`** (`L2:S1-MAIN#params`): with `x = 1 − θ/√(2π)`,
`κ_d ≤ x^{-1/2} x^{-1/6} B`.  Witnesses: S1b's `B₀, C₀, N_n`; `R_n = K₁ n`,
`ε_n = (K₂ 2ⁿ n³)⁻¹` with `K₁ = 1 + 2√(2|B₀|)/θ`, `K₂ = 4√(2π) K₁ (|C₀| + 1) + 1`; S1c at
`(N_n, θ, R_n, ε_n)`; `L2:S1-SCALE` with `s = x^{1/6}` (so `s³ = x^{1/2}`). -/
theorem S1d_kappa_le_of_theta (d : ℕ) (hd : 2 ≤ d) (B c : ℝ)
    (h : ∀ ε ∈ Ioo (0 : ℝ) 1,
      meanMaxAction (d - 1) 1 (heatLineCov (d - 1) ε) ≤ ((B * Real.log ε⁻¹ + c : ℝ) : EReal))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    kappa d ≤ (1 - θ / Real.sqrt (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) /
      (1 - θ / Real.sqrt (2 * Real.pi)) ^ (1 / 6 : ℝ) * B := by
  obtain ⟨B₀, C₀, hS1b⟩ := P_S1b_net d hd
  have hsq1 : 1 < Real.sqrt (2 * Real.pi) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
  obtain ⟨x, hx_def⟩ : ∃ x : ℝ, x = 1 - θ / Real.sqrt (2 * Real.pi) := ⟨_, rfl⟩
  have hx : 0 < x := by
    rw [hx_def, sub_pos, div_lt_one (by linarith)]
    linarith [hθ.2]
  rw [← hx_def]
  obtain ⟨lam, hlam_def⟩ : ∃ lam : ℝ, lam = x ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = x ^ (1 / 6 : ℝ) := ⟨_, rfl⟩
  rw [← hlam_def, ← hs_def]
  have hlam : 0 < lam := hlam_def ▸ Real.rpow_pos_of_pos hx _
  have hs : 0 < s := hs_def ▸ Real.rpow_pos_of_pos hx _
  have hs3 : x ^ (1 / 2 : ℝ) = s ^ 3 := by
    rw [hs_def, ← Real.rpow_mul_natCast hx.le]
    norm_num
  set K₁ : ℝ := 1 + 2 * Real.sqrt (2 * |B₀|) / θ with hK₁_def
  have hK₁ : 1 ≤ K₁ := by
    have : 0 ≤ 2 * Real.sqrt (2 * |B₀|) / θ := div_nonneg (by positivity) hθ.1.le
    linarith
  set P : ℝ := 4 * Real.sqrt (2 * Real.pi) with hP_def
  have hP : 0 ≤ P := by positivity
  set K₂ : ℝ := P * K₁ * (|C₀| + 1) + 1 with hK₂_def
  have hK₂ : 1 ≤ K₂ := by
    have : 0 ≤ P * K₁ * (|C₀| + 1) := by positivity
    linarith
  refine S1d_le_of_tendsto_div (HigherDimLFPP.theorem11 d hd).2.2.1
    (K := |lam / s * B| * (Real.log K₂ + 6) + |lam / s * c| + |lam| + |C₀|) (fun n hn => ?_)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨N, hNE, hNcard, hA⟩ := hS1b n hn
  obtain ⟨hR, hR1⟩ := S1d_R_ok hθ.1 B₀ hn
  obtain ⟨hε, hlogε⟩ := S1d_eps_ok hK₂ hn
  set R : ℝ := K₁ * n with hR_def
  set ε : ℝ := (K₂ * 2 ^ n * (n : ℝ) ^ 3)⁻¹ with hε_def
  have hR0 : 0 < R := by linarith
  have hSF := P_S1c_rough_le_action d hd n N hNE hθ hR hR1 hε
  rw [← hx_def, ← hlam_def, hs3] at hSF
  have hact := S1d_actionSup_cube_le (d - 1) (heatLineCov (d - 1) ε)
    (fun T hT F => S1d_heat_psd (d - 1) hε hT F) hs (inv_pos.2 hR0) (h ε hε)
  have hpos : (0 : EReal) ≤ ((lam * R : ℝ) : EReal) := EReal.coe_nonneg.2 (by positivity)
  have hreal : gaussianExpectedMax N (fun f g => gCov (f : ℝ → Rd (d - 1)) g)
        (fun f => -energy (f : ℝ → Rd (d - 1))) ≤
      lam * R * (R⁻¹ / s * (B * Real.log ε⁻¹ + c)) +
        lam * Real.sqrt (4 * Real.sqrt (2 * Real.pi) * ε * R * Real.log N.card) := by
    have := hSF.trans (add_le_add_left (mul_le_mul_of_nonneg_left hact hpos) _)
    rw [← EReal.coe_mul, ← EReal.coe_add] at this
    exact EReal.coe_le_coe_iff.1 this
  have hL0 : 0 ≤ Real.log N.card := Real.log_natCast_nonneg _
  have hnoise : Real.sqrt (4 * Real.sqrt (2 * Real.pi) * ε * R * Real.log N.card) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have hε0 : 0 < ε := hε.1
    have h1 : Real.log N.card ≤ |C₀| * 2 ^ n * n := by
      have : C₀ * 2 ^ n * n ≤ |C₀| * 2 ^ n * n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
          (by positivity)
      linarith
    have h2 : P * ε * R * Real.log N.card ≤ P * ε * R * (|C₀| * 2 ^ n * n) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : P * ε * R * (|C₀| * 2 ^ n * n) = P * K₁ * |C₀| / (K₂ * n) := by
      rw [hε_def, hR_def]
      field_simp
    have h4 : P * K₁ * |C₀| / (K₂ * n) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : P * K₁ * |C₀| ≤ K₂ := by
        have : P * K₁ * |C₀| ≤ P * K₁ * (|C₀| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      nlinarith
    linarith
  have hmain : (A n d).toReal ≤
      lam / s * (B * (Real.log K₂ + (n : ℝ) * Real.log 2 + 3 * Real.log n) + c) + lam +
        C₀ * Real.sqrt n := by
    have e : lam * R * (R⁻¹ / s * (B * Real.log ε⁻¹ + c)) = lam / s * (B * Real.log ε⁻¹ + c) := by
      field_simp
    rw [e, hlogε] at hreal
    have : lam * Real.sqrt (4 * Real.sqrt (2 * Real.pi) * ε * R * Real.log N.card) ≤ lam :=
      mul_le_of_le_one_right hlam.le hnoise
    linarith
  exact hmain.trans (S1d_err_le hn (lam / s) B c lam C₀ hK₂)

/-! ## `L2:S1-MAIN`: the headline (`θ ↓ 0`) -/

/-- **S1d headline** (`L2:S1-MAIN`; probe `P_S1d_kappa_le_of_meanMaxAction`, verbatim). -/
theorem P_S1d_kappa_le_of_meanMaxAction (d : ℕ) (hd : 2 ≤ d) (B c : ℝ)
    (h : ∀ ε ∈ Ioo (0 : ℝ) 1,
      meanMaxAction (d - 1) 1 (heatLineCov (d - 1) ε) ≤ ((B * Real.log ε⁻¹ + c : ℝ) : EReal)) :
    kappa d ≤ B := by
  have hlim : Tendsto (fun θ : ℝ => (1 - θ / Real.sqrt (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) /
      (1 - θ / Real.sqrt (2 * Real.pi)) ^ (1 / 6 : ℝ) * B) (𝓝[>] 0) (𝓝 B) := by
    have hx : ContinuousAt (fun θ : ℝ => 1 - θ / Real.sqrt (2 * Real.pi)) 0 := by fun_prop
    have h1 : (1 - (0 : ℝ) / Real.sqrt (2 * Real.pi)) ≠ 0 := by simp
    have hc : ContinuousAt (fun θ : ℝ => (1 - θ / Real.sqrt (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) /
        (1 - θ / Real.sqrt (2 * Real.pi)) ^ (1 / 6 : ℝ) * B) 0 :=
      ((hx.rpow_const (Or.inl h1)).div (hx.rpow_const (Or.inl h1)) (by simp)).mul
        continuousAt_const
    have := hc.tendsto
    simp only [zero_div, sub_zero, Real.one_rpow, div_one, one_mul] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with θ hθ
  exact S1d_kappa_le_of_theta d hd B c h hθ

/-! ## `SD:eq1.8-upper#route-S1`: the route, with U11 (not landed) as a hypothesis -/

/-- **Route S1** (`SD:eq1.8-upper#route-S1`), early-start form: U11's probe statement
(`P_U11_meanMaxAction_heat_le`, verbatim) as a hypothesis.  `κ_d ≤ C∞ (d − 1)^{2/3}`. -/
theorem S1d_kappa_upper_of
    (hU11 : ∀ (m : ℕ) (_ : 1 ≤ m), ∃ c : ℝ, ∀ ε ∈ Ioo (0 : ℝ) 1,
      meanMaxAction m 1 (heatLineCov m ε) ≤
        ((((m : ℝ) ^ (2 / 3 : ℝ) * Cinf) * Real.log ε⁻¹ + c : ℝ) : EReal))
    (d : ℕ) (hd : 2 ≤ d) : kappa d ≤ Cinf * ((d : ℝ) - 1) ^ (2 / 3 : ℝ) := by
  obtain ⟨c, hc⟩ := hU11 (d - 1) (by omega)
  have h := P_S1d_kappa_le_of_meanMaxAction d hd _ c hc
  have hcast : (((d - 1 : ℕ) : ℝ)) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hcast] at h
  linarith [h]

end LFPPSmallDisorder
