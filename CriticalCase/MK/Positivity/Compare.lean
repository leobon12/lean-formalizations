import MinkowskiContent.Positivity.Compare
import CriticalCase.MK.Cube.Cubes
import CriticalCase.MK.Positivity.ProfChar

/-! # POS0 (δ = 0): the comparison and `c_ρ > 0` (MK §13.3, l. 2048–2150)

`cRhoCrit_pos` (**POS0 headline**, `s13.3-c-rho-positive`): `c_ρ > 0` at δ = 0 on the standard white noise, for every
measure family `M` with `CubeChaosFacts` and harmonic limit `H` with `BOccAt`. Copy of
`MinkowskiContent.Positivity.cRho_pos` with the δ = 0 changes of blueprint MK-A §5 step 2:

* `ψ₀`'s (12.1)–(12.2) and `c_{ψ₀} > 0` come from `profChar_psi0_crit` / `exists_cPhi_psi0_pos_crit` (fractional
  moments `hFrac`, not `√(2d) < Q`);
* B-OCC for `ψ₀` (`#occupation-application`) comes from `hOcc`, both conclusions taken at the barrier index `a + 1` of
  the sample (the absolute bound (i) holds only on `E_a(K)` at δ = 0);
* the right limit (13.5) is CUBE0's `ae_tendsto_average_crit`, (10.5) is `hM.eq105` (`b_γ = 1`, no `2δ`), (10.4) is
  `hM.barrier_ae`, and `P(M(w) > 0) > 0` is `hM.pos` (`g = ofReal ∘ wlim 1 0 1`);
* the sample is chosen by `Measure.exists_mem_of_measure_ne_zero_of_ae` (no measurability of `M` is available).

Reused δ-free (`s13.3-psi0`, `#clip-cutoff-choice`, `#deterministic-cube`, `#scaling`, `#scale-sum-domination`):
`Positivity.psi0`, `psiN`, `markLawF`, `fineMarkF`, `isLocalMarks_fineMarkF`, `ae_ae_psiN_le` (the a.e. scaling
inequality `ψ₀ ≤ Ψ̄_j`), `tsum_psiN_le` (the scale-sum domination by the smoothed counts), `measurable_psiN_uncurry`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric MinkowskiContent.Positivity
open MinkowskiContent.Endgame (cube tripleCube)
open MinkowskiContent.Profile (cPhi profLaw)
open MinkowskiContent.Cube (BTollStatement profR profR_pos IsRadDensity wn wlim scount)
open MinkowskiContent.Chaos (barrier)
open MinkowskiContent.Field (fieldX)

section Headlines

variable {d : ℕ} [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}

/-- POS0 headline (strict positivity `c_ρ > 0`, §13.3 l. 2048–2150), on the standard white noise. -/
theorem cRhoCrit_pos (hd : 2 ≤ d) (hξ : 0 < ξ) (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    (hD : IsStrongExpMetric d ξ γ D) {m : ℕ} (hm : 2 ≤ m)
    {M : (ℕ → ℝ) → Measure (Rd d)} {H : ℝ → (Rd d → ℝ) → (ℕ → ℝ) → ℝ}
    (hM : CubeChaosFacts LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) γ M H)
    (hOcc : BOccAt LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) γ (profR d) H)
    (hToll : BTollStatement d ξ γ D m)
    (hShr : ShrinkAt LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) D)
    (hFrac : FracHalfAt LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) D)
    {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu) : 0 < cRhoCrit ξ γ D ρ m := by
  have hW := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  have := hW.isProbabilityMeasure
  have hm0 : 0 < m := by omega
  have hvu : 0 < vu := hρ.pos.trans_le hρ.le
  -- `c_{ψ₀} > 0` and (12.1)–(12.2) for `ψ₀` from the fractional moments
  obtain ⟨K, -, hcpos⟩ := exists_cPhi_psi0_pos_crit hξ hD hFrac hm hγ.le
  obtain ⟨C, hC, hφ⟩ := profChar_psi0_crit (K := K) hξ hD hFrac (m := m) hm0 hγ.le zero_le_one
  -- B-OCC for `ψ₀`
  have ht₀ : 0 ≤ -Real.log (1 : ℝ) := by simp
  have hℓ : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hmk := isLocalMarks_fineMarkF (Q := γ) (D := D) (ξ := ξ) hD hW hm0 ht₀ hℓ.le
  have hKc : IsCompact (cube (0 : Fin d → ℝ) (1 + 1)) := Scale.isCompact_cube _ _
  have hwm := (Cube.continuous_wlim (d := d) 1 0 1).measurable
  have hw1 : ∀ x, |wlim 1 (0 : Fin d → ℝ) 1 x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (Cube.wlim_nonneg 1 0 1 x)]; exact Cube.wlim_le_one 1 0 le_rfl x
  have hws1 : ∀ n x, |wn m 1 (0 : Fin d → ℝ) 1 n x| ≤ 1 := fun n x => by
    rw [abs_of_nonneg (Cube.wn_nonneg m zero_le_one 0 1 n x)]; exact Cube.wn_le_one hm0 zero_le_one le_rfl 0 1 n x
  have hwK : ∀ x ∉ cube (0 : Fin d → ℝ) (1 + 1), wlim 1 0 1 x = 0 := fun x hx => Cube.wlim_eq_zero hx
  have hwsK : ∀ n, ∀ x ∉ cube (0 : Fin d → ℝ) (1 + 1), wn m 1 0 1 n x = 0 := fun n x hx =>
    Cube.wn_eq_zero zero_le_one n hx hm0
  have hconv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |wn m 1 (0 : Fin d → ℝ) 1 n x - wlim 1 0 1 x| ≤ ε := by
    intro ε hε
    have h0 : Tendsto (fun n : ℕ => (d : ℝ) * (2 * (1 / (m : ℝ) ^ n))) atTop (𝓝 0) := by
      simpa using ((Cube.tendsto_div_pow_atTop (L := 1) hm).const_mul 2).const_mul (d : ℝ)
    filter_upwards [h0.eventually (Iic_mem_nhds hε)] with n hn x
    exact (Cube.abs_wn_sub_wlim_le hm0 one_pos le_rfl 0 1 n x).trans hn
  have hocc := fun a : ℕ => hOcc (markLawF D ξ m)
    (fineMarkF LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) D ξ m (-Real.log 1) (Real.log m))
    (profR d + 2) (-Real.log 1) (Real.log m) (by linarith [profR_pos (d := d)]) ht₀ hℓ hmk (psi0 m K) 1 (1 / 2) C 2
    one_pos (by norm_num) hC (by norm_num) (hφ 1 (by norm_num)) (hφ 2 (by norm_num)) ((a : ℝ) + 1) ((a : ℝ) + 1)
    (by positivity) (cube 0 (1 + 1)) hKc (wlim 1 0 1) (wn m 1 0 1) 1 hwm (Cube.measurable_wn m 1 0 1) hw1 hws1 hwK
    hwsK hconv
  -- the events
  have hcc : HasCompactSupport (wlim (d := d) 1 0 1) := HasCompactSupport.intro hKc hwK
  have htsK : tsupport (wlim (d := d) 1 0 1) ⊆ cube 0 (1 + 1) :=
    closure_minimal (Function.support_subset_iff'.2 hwK) hKc.isClosed
  have E2 := ae_all_iff.2 hocc
  have E3 := ae_ae_psiN_le (Q := γ) hD hW hξ hm0 K
  have E4 := Field.ae_isLength_fieldX hD hW
  have E5 := ae_tendsto_average_crit hξ hγ hD hW hM hOcc hm hToll hShr hρ (L := 1) one_pos le_rfl 0 one_pos le_rfl
  have E6 := ae_all_iff.2 fun a : ℕ => hM.eq105 ((a : ℝ) + 1) (by positivity) _ hKc (wlim 1 0 1)
    (Cube.continuous_wlim 1 0 1) hcc htsK
  have E7 : ∀ᵐ ω ∂LQGDimension.ExistAsm.stdP,
      ω ∈ ⋃ a : ℕ, barrier LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) γ a (cube 0 (1 + 1)) :=
    measure_eq_zero_iff_ae_notMem.1 (hM.barrier_ae _ hKc) |>.mono fun ω hω => by simpa using hω
  -- a sample with `M(w) > 0` (`hM.pos`, `g = ofReal ∘ wlim 1 0 1`)
  set S : Set (ℕ → ℝ) := {ω | 0 < ∫⁻ x, ENNReal.ofReal (wlim 1 (0 : Fin d → ℝ) 1 x) ∂(M ω)}
  have hSpos : 0 < LQGDimension.ExistAsm.stdP S :=
    hM.pos (fun x : Rd d => ENNReal.ofReal (wlim 1 (0 : Fin d → ℝ) 1 x)) (cube 0 (1 + 1)) hKc
      hwm.ennreal_ofReal (fun x => ENNReal.ofReal_le_one.2 (Cube.wlim_le_one 1 0 le_rfl x))
      (fun x hx => by rw [Cube.wlim_eq_zero hx, ENNReal.ofReal_zero])
      (Cube.lintegral_wlim_volume_pos 1 one_pos 0 one_pos)
  obtain ⟨ω, hωS, h2, h3, h4, h5, h6, h7⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hSpos.ne'
    (ae_restrict_of_ae (E2.and (E3.and (E4.and (E5.and (E6.and E7))))))
  have := hM.locFin ω
  obtain ⟨a, ha⟩ := mem_iUnion.1 h7
  set A : ℝ := (a : ℝ) + 1
  have ha' : ω ∈ barrier LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) γ A (cube 0 (1 + 1)) :=
    Chaos.barrier_mono (by simp [A]) subset_rfl ha
  obtain ⟨h1, hlim⟩ := h2 a ha'
  simp only [Cube.height_sub_eq] at hlim h1
  -- the ψ₀ sums as `[0, ∞]` sums
  set Φ : ℕ → ℕ → Rd d → ℝ := fun n j x =>
    psiN LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) D ξ γ m K n j x ω with hΦdef
  have hΦ0 : ∀ n j x, 0 ≤ Φ n j x := fun n j x => psi0_nonneg _ _ _ _ _
  have hΦm : ∀ n j, Measurable (Φ n j) := fun n j =>
    (measurable_psiN_uncurry (P := LQGDimension.ExistAsm.stdP) (W := ConformalDimension.Field.stdWN d) hD hW hm0 K
      n j).comp (f := fun x : Rd d => (ω, x)) (measurable_const.prodMk measurable_id)
  set a_ : ℕ → ℕ → ℝ≥0∞ := fun j n => ∫⁻ x, ENNReal.ofReal (Real.exp (d * (-Real.log 1 + n * Real.log m)) *
    wn m 1 0 1 n x * Φ n j x) with ha_def
  have hA : ∀ j, ∑' n, a_ j n < ⊤ := by
    intro j
    refine lt_of_le_of_lt (le_of_eq (tsum_congr fun n => lintegral_congr fun x => ?_)) (h1 j)
    rw [abs_of_nonneg (Cube.wn_nonneg m zero_le_one 0 1 n x), abs_of_nonneg (psi0_nonneg _ _ _ _ _)]
    rfl
  have hSA : ∀ j, ENNReal.ofReal (∑' n : ℕ, Real.exp (d * (-Real.log 1 + n * Real.log m)) *
      ∫ x, wn m 1 0 1 n x * Φ n j x) = ∑' n, a_ j n := by
    intro j
    have hfin : ∀ n, a_ j n ≠ ⊤ := fun n => ne_top_of_le_ne_top (hA j).ne (ENNReal.le_tsum n)
    have hterm : ∀ n : ℕ, Real.exp (d * (-Real.log 1 + n * Real.log m)) * ∫ x, wn m 1 0 1 n x * Φ n j x =
        (a_ j n).toReal := by
      intro n
      rw [← integral_const_mul]
      have hnn : 0 ≤ᵐ[volume] fun x => Real.exp (d * (-Real.log 1 + n * Real.log m)) * (wn m 1 0 1 n x * Φ n j x) :=
        Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (Cube.wn_nonneg m zero_le_one 0 1 n x) (hΦ0 n j x))
      rw [integral_eq_lintegral_of_nonneg_ae hnn (((Cube.measurable_wn m 1 0 1 n).mul (hΦm n j)).const_mul
        _).aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun x => ?_
      rw [mul_assoc]
    rw [tsum_congr hterm, ← ENNReal.tsum_toReal_eq hfin, ENNReal.ofReal_toReal (hA j).ne]
  -- the left limit (B-OCC (ii) at the barrier index)
  have hlimE : Tendsto (fun j : ℕ => ENNReal.ofReal (Real.exp (-(γ * (Real.sqrt j + A)))) * ∑' n, a_ j n) atTop
      (𝓝 (ENNReal.ofReal (cPhi (Real.log m) γ (profLaw d (profR d) γ) (markLawF D ξ m) (psi0 m K) *
        H A (wlim 1 0 1) ω))) := by
    have h := (ENNReal.continuous_ofReal.tendsto _).comp hlim
    refine h.congr fun j => ?_
    show ENNReal.ofReal (Real.exp (-(γ * (Real.sqrt j + A))) * ∑' n : ℕ, Real.exp (d * (-Real.log 1 + n * Real.log m)) *
      ∫ x, wn m 1 0 1 n x * Φ n j x) = _
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, hSA j]
  -- the right limit (CUBE0's (13.5) along `ε_j = e^{−ξ√j}/v₊`)
  set ε : ℕ → ℝ := fun j => Real.exp (-(ξ * Real.sqrt j)) / vu with hεdef
  have hε : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j => div_pos (Real.exp_pos _) hvu⟩
    have hs : Tendsto (fun j : ℕ => Real.sqrt j) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have he : Tendsto (fun j : ℕ => Real.exp (-(ξ * Real.sqrt j))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hs.const_mul_atTop hξ))
    simpa using he.div_const vu
  have hlimB := h5.comp hε
  set c' : ℝ := Real.exp (-(γ * A)) * vu ^ (γ / ξ)
  have hkey : ∀ j : ℕ, Real.exp (-(γ * (Real.sqrt j + A))) = c' * (ε j) ^ (γ / ξ) := by
    intro j
    simp only [c', hεdef]
    rw [Real.div_rpow (Real.exp_pos _).le hvu.le, ← Real.exp_mul]
    have hvu' : vu ^ (γ / ξ) ≠ 0 := (Real.rpow_pos_of_pos hvu _).ne'
    field_simp
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hlimB' : Tendsto (fun j : ℕ => ENNReal.ofReal (Real.exp (-(γ * (Real.sqrt j + A)))) *
      ∫⁻ z in cube 0 1, scount ρ (D (fieldX LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) ω))
        (fun i => z i) 1 (ε j)) atTop
      (𝓝 (ENNReal.ofReal c' * (ENNReal.ofReal (cRhoCrit ξ γ D ρ m) *
        ∫⁻ z in cube 0 1, M ω (cube (fun i => z i) 1)))) := by
    have h := ENNReal.Tendsto.const_mul hlimB (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal c')
    refine h.congr fun j => ?_
    simp only [Function.comp]
    rw [hkey j]
    simp only [c']
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    ring
  have hle : ∀ j : ℕ, ENNReal.ofReal (Real.exp (-(γ * (Real.sqrt j + A)))) * ∑' n, a_ j n ≤
      ENNReal.ofReal (Real.exp (-(γ * (Real.sqrt j + A)))) *
        ∫⁻ z in cube 0 1, scount ρ (D (fieldX LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) ω))
          (fun i => z i) 1 (ε j) := by
    intro j
    gcongr
    exact tsum_psiN_le hρ hm0 hξ.le K h4 h3 j
  have hfinal := le_of_tendsto_of_tendsto' hlimE hlimB' hle
  -- `M(w) = e^{γA} H^A(w) > 0` ((10.5) with `b_γ = 1`)
  have hMeq : ∫⁻ z in cube 0 1, M ω (cube (fun i => z i) 1) =
      ENNReal.ofReal (∫ x, wlim 1 (0 : Fin d → ℝ) 1 x ∂(M ω)) :=
    (Cube.ofReal_integral_wlim _ 1 0 le_rfl).symm
  have hIpos : 0 < ∫ x, wlim 1 (0 : Fin d → ℝ) 1 x ∂(M ω) := by
    have h := hωS
    simp only [S, mem_ofPred_eq] at h
    rw [← ofReal_integral_eq_lintegral_ofReal (Cube.integrable_wlim _ 1 0 le_rfl)
      (Eventually.of_forall fun x => Cube.wlim_nonneg 1 0 1 x)] at h
    exact ENNReal.ofReal_pos.1 h
  have hH : 0 < H A (wlim 1 0 1) ω := by
    have h := h6 a ha'
    rw [h] at hIpos
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 hIpos
  have hLpos : 0 < ENNReal.ofReal (cPhi (Real.log m) γ (profLaw d (profR d) γ) (markLawF D ξ m) (psi0 m K) *
      H A (wlim 1 0 1) ω) := ENNReal.ofReal_pos.2 (mul_pos hcpos hH)
  have hR := hLpos.trans_le hfinal
  have hc0 : ENNReal.ofReal (cRhoCrit ξ γ D ρ m) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero] at hR
    exact lt_irrefl _ hR
  exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hc0)

end Headlines

end CriticalCase.MK.Crit
