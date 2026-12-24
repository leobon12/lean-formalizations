import AlmostSureLFPP.CubFld
import AlmostSureLFPP.CubNmd

/-!
# Step CUb, part 13: every world is a multi-level model

`kernel_mdl`: for each kernel there are constants `p₀, C₁, B, c₁`, which do not depend on `ψ`, `Λ`, `ρ₀`, such that the two cutoffs at the depth `v` are the case `t = n + 1` of a model `Mdl`, for all `i₀ ≥ c₁` with `2^{c₁} ρ₀ ≤ 2^{i₀}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open AlmostSureLFPP.Skel
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Cub
variable {d : ℕ} [NeZero d]

theorem oadm_of {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : World (d := d) P} {o : Option (Mollifier d)} {ρ₀ : ℝ} (h : W.Adm o ρ₀) : OAdm o ρ₀ := fun κ hκ => by
  subst hκ; cases W <;> exact h

theorem dep_le {n : ℕ} {v : ℝ} (h : (n : ℝ) ≤ v) : (dep v).1 ≤ rad n := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h)

theorem cut_noise {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {hd : 3 ≤ d} {K : NoiseKernel d} {S : Setup K P} {hS : HasJointSharpField S} (o : Option (Mollifier d)) {v : ℝ} (hv : 0 ≤ v) (ω : Ω) :
    (World.noise hd K S hS).cut o (dep v) ω = cutF o (dep v) (S.ht ⟨v, hv⟩ ω) := by
  have h : S.hcut .sphere (dep v).1 ω = S.ht ⟨v, hv⟩ ω := S.hcut_sphere ⟨v, hv⟩ ω
  cases o with
  | none => exact h
  | some κ =>
    change mollifiedField κ (dep v) (HigherDimLQGMetric.ofCont (S.hcut .sphere (dep v).1 ω)) = _
    rw [h]; rfl

theorem kernel_mdl (hd : 2 ≤ d) (k : Option (NoiseKernel d)) : ∃ (p₀ C₁ B : ℝ) (c₁ : ℕ), 0 < p₀ ∧ 0 ≤ C₁ ∧ 0 ≤ B ∧ ∀ {ψ Λ ρ₀ π₀ v : ℝ} {i₀ n : ℕ}, 0 < ψ → 0 ≤ Λ → 1 ≤ ρ₀ → 0 ≤ π₀ → c₁ ≤ i₀ → 2 ^ c₁ * ρ₀ ≤ 2 ^ i₀ → 0 ≤ v → (n : ℝ) ≤ v →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ o o' : Option (Mollifier d), W.Adm o ρ₀ → W.Adm o' ρ₀ →
      (∀ y s, i₀ ≤ s → s ≤ n → P {ω | ¬ Contact (pathMet ψ (W.cut o (dep v) ω)) y (rs (rad n) s) Λ} ≤ ENNReal.ofReal (p₀ / 4)) →
      (∀ z, P {ω | ∃ x ∈ cbox z ((rad n : ℝ) / 2), 1 / 2 < |W.cut o' (dep v) ω x - W.cut o (dep v) ω x|} ≤ ENNReal.ofReal (π₀ / 2)) →
      ∃ (φ U : ℕ → Ω → C(Space d, ℝ)) (G : ℕ → Space d → ℕ → Set Ω) (𝓛 : Space d → ℕ → MeasurableSpace Ω) (θ : ℝ),
        Mdl P ψ (rad n) i₀ (n + 1) φ U G 𝓛 (Λ * Real.exp (2 * ψ * (3 * B * √(d : ℝ)))) (5 * B * √(d : ℝ)) θ p₀ (16 * (d + 1)) C₁ π₀ ∧
        (∀ ω, φ (n + 1) ω = W.cut o (dep v) ω) ∧ ∀ ω, U (n + 1) ω = W.cut o' (dep v) ω - W.cut o (dep v) ω := by
  cases k with
  | none =>
    obtain ⟨p₀, hp₀, H⟩ := fld_count (d := d) (by omega) (A₀ := 16 * (d + 1)) (by positivity)
    refine ⟨p₀, 1, 0, 10, hp₀, zero_le_one, le_rfl, fun {ψ Λ ρ₀ π₀ v i₀ n} hψ hΛ hρ hπ hi hiρ hv hnv {Ω} _ {P} _ W hk o o' ho ho' hC hU => ?_⟩
    cases W with
    | noise => exact absurd hk (by simp [World.ker])
    | field h hh =>
      cases o with
      | none => exact ho.elim
      | some κ =>
      cases o' with
      | none => exact ho'.elim
      | some κ' =>
        have h1 := fld_mdl (T := n + 1) (ψ := ψ) (p₀ := p₀) (π₀ := π₀) (A₀ := 16 * (d + 1)) hh.1 (κ := κ) (κ' := κ') ho ho' (rad n).2 (dep_le hnv) (by linarith) hi (by linarith) hΛ (H P h hh.1 (rad n) (rad n).2)
          (fun y s hs hsT => (hC y s hs (by omega)).trans (ENNReal.ofReal_le_ofReal (by linarith)))
          (fun z => by
            refine (measure_mono ?_).trans ((hU z).trans (ENNReal.ofReal_le_ofReal (by linarith)))
            rintro ω ⟨x, hx, hu⟩
            exact ⟨x, hx, lt_trans (by norm_num) hu⟩)
        refine ⟨fun _ ω => mollifiedField κ (dep v) (h ω), fun _ ω => mollifiedField κ' (dep v) (h ω) - mollifiedField κ (dep v) (h ω), fun _ _ _ => univ, fLoc P h (rad n), 0, ?_, fun ω => rfl, fun ω => rfl⟩
        simpa only [mul_zero, zero_mul, Real.exp_zero, mul_one] using h1
  | some K =>
    by_cases hd3 : 3 ≤ d
    swap
    · refine ⟨1, 0, 0, 0, one_pos, le_rfl, le_rfl, fun {ψ Λ ρ₀ π₀ v i₀ n} _ _ _ _ _ _ _ _ {Ω} _ {P} _ W hk => ?_⟩
      cases W with
      | field => exact absurd hk (by simp [World.ker])
      | noise h => exact absurd h hd3
    obtain ⟨R, hR⟩ := Proofs.exists_isKernelRadius K
    obtain ⟨l₀, hl₀⟩ := pow_unbounded_of_one_lt (200 * R) (one_lt_two (α := ℝ))
    have hRl : R * rad (l₀ + 1) ≤ 1 / 200 := by
      rw [Mnw.rad_eq_inv, ← div_eq_mul_inv, div_le_iff₀ (by positivity), pow_succ]
      have : (0 : ℝ) < 2 ^ l₀ := by positivity
      linarith
    obtain ⟨B, C₁, hB, hC₁, H⟩ := noi_count hd3 K (l := l₀ + 1) (by omega) (A := 16 * (d + 1)) (by positivity)
    obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (32 * B) (one_lt_two (α := ℝ))
    refine ⟨(2 : ℝ) ^ (-(56 * (8 * (16 * ((d : ℝ) + 1)) + 1))), C₁, B, max (l₀ + 1) (max b 10), by positivity, hC₁, hB.le, fun {ψ Λ ρ₀ π₀ v i₀ n} hψ hΛ hρ hπ hi hiρ hv hnv {Ω} _ {P} _ W hk o o' ho ho' hC hU => ?_⟩
    cases W with
    | field => exact absurd hk (by simp [World.ker])
    | noise hd' K' S hS =>
      have hK : K' = K := by simpa [World.ker] using hk
      subst hK
      obtain ⟨half, hcount⟩ := H S hS B le_rfl
      set c := max (l₀ + 1) (max b 10)
      have hcl : l₀ + 1 ≤ c := le_max_left _ _
      have hcb : b ≤ c := (le_max_left _ _).trans (le_max_right _ _)
      have hc10 : 10 ≤ c := (le_max_right _ _).trans (le_max_right _ _)
      have h1 : (2 : ℝ) ^ b ≤ 2 ^ c := pow_le_pow_right₀ one_le_two hcb
      have h2 : (2 : ℝ) ^ 10 ≤ 2 ^ c := pow_le_pow_right₀ one_le_two hc10
      have h3 : 100 * ρ₀ ≤ 2 ^ c * ρ₀ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h4 : 32 * B * ρ₀ ≤ 2 ^ c * ρ₀ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      simp only [cut_noise _ hv] at hC hU
      have h5 := noi_mdl hR hRl hB.le S (n := n) (fun z s E => half z s n E) (hcount n) (by linarith : (0 : ℝ) ≤ ρ₀) (oadm_of ho) (oadm_of ho') hψ (v := ⟨v, hv⟩) (show ((n : ℝ≥0) : ℝ) ≤ v by rw [NNReal.coe_natCast]; exact hnv) (dep_le hnv)
        (hc10.trans hi) (hcl.trans hi) (h3.trans hiρ) (by linarith) hΛ hC hU
      have e : ∀ ω, nD S (l₀ + 1) n (n + 1) ω = 0 := fun ω => ite_eq_right (by omega)
      refine ⟨_, _, _, _, _, h5, fun ω => ?_, fun ω => ?_⟩
      · rw [e, sub_zero, cut_noise _ hv]
      · rw [e, sub_zero, cut_noise _ hv, cut_noise _ hv]

end AlmostSureLFPP.Cub
