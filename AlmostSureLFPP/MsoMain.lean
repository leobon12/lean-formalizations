import AlmostSureLFPP.MsoCurve
import AlmostSureLFPP.MsoMany
import AlmostSureLFPP.MsoRatio
import AlmostSureLFPP.SolMain

/-!
# Step B5, last part: lower bounds for the length of all curves

`core_l`: B1N and B5u give B5l. With `m = 2k`, `J = [k+2, 2k]` every curve of diameter `≥ 2^{-k}` crosses the shells of all levels of `J` at a mesh point near its start.
* For `D` the cost of the shells is bounded below at all but a third of the levels: `d_low_world` for ONE world with the package at some large depth. If there is no such world, there is nothing to prove; the bound passes to every other world because it is about the law of `h`.
* For `T` a good level at depth `v` gives `cost_T ≥ Λ⁻² κ_v(j) cost_D`, and `κ_v(j)` has polynomial bounds by B5u.
Two exceptional sets of at most a third of the levels leave a level which is good for both.

`main_a` is in `MsoRatio`. Here: `main_b`, and the forms in which B4a is replaced by its proof (`main_a'`, `main_b'`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (normLGFLaw sphereAvg)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Mso
variable {d : ℕ}

/-- `StB5l` with a side condition `Q ψ q` -/
def B5lP (d : ℕ) [NeZero d] (Q : ℝ → ℝ → Prop) : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), Q ψ q → IsLQGMetric ψ q D → ∀ Λ : ℝ, 1 ≤ Λ → ∃ A₀ c C v₁ : ℝ, 0 < A₀ ∧ 0 < c ∧ 0 < C ∧ 1 ≤ v₁ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v →
    ∀ (j : ℕ) (R : ℝ), 1 ≤ j → 4 * (j : ℝ) ≤ v → 1 ≤ R → P {ω | ¬ (LongGE (W.M D ω) R (rad j) ((2 : ℝ) ^ (-(A₀ * j))) ∧ LongGE (W.T o ψ a v ω) R (rad j) ((2 : ℝ) ^ (-(A₀ * j))))} ≤ ENNReal.ofReal (C * R ^ d * (2 : ℝ) ^ (-(c * j)))

theorem core_l (d : ℕ) [NeZero d] {Q : ℝ → ℝ → Prop} (hN : B1NP d Q) (hu : B5uP d Q) : B5lP d Q := by
  classical
  intro hd k₀
  obtain ⟨p₁, hp₁, HM⟩ := many_var hN hd k₀ (1 / 3) (1 / 4) 1 (by norm_num) (by norm_num)
  obtain ⟨p₂, hp₂, HU⟩ := hu hd k₀
  refine ⟨min p₁ p₂, lt_min hp₁ hp₂, fun ψ q D hQ hD Λ hΛ => ?_⟩
  have hψ := psi_pos hD
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨B, b, -, hb, HM⟩ := HM ψ hψ
  obtain ⟨v₀, C₁, hv₀, hC₁, HM⟩ := HM Λ hΛ
  obtain ⟨A₁, v₂, hA₁, hv₂, HU⟩ := HU ψ q D hQ hD Λ hΛ
  set Λ' : ℝ := Λ * Real.exp b with hΛ'
  have hΛ1 : 1 ≤ Λ' := one_le_mul_of_one_le_of_one_le hΛ (Real.one_le_exp hb)
  have hΛ'0 : 0 < Λ' := by linarith
  have hv₁ : 1 ≤ 2 * v₀ + v₂ := by linarith
  -- one world, or none
  by_cases hex : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (W : World (d := d) P) (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.ker = k₀ ∧ W.Fam o ψ a D ρ₀ Λ (min p₁ p₂) v ∧ (2 * v₀ + v₂) * vk ρ₀ ≤ v
  swap
  · refine ⟨1, 1, 1, 2 * v₀ + v₂, one_pos, one_pos, one_pos, hv₁, ?_⟩
    intro Ω _ P _ W hk o ρ₀ a v hW hv
    exact absurd ⟨Ω, ‹_›, P, ‹_›, W, o, ρ₀, a, v, hk, hW, hv⟩ hex
  obtain ⟨A₂, C₂, hA₂, hC₂, HD⟩ : ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ (R : ℝ) (m : ℕ) (J : Finset ℕ), 1 ≤ m → 1 ≤ R → R ≤ 2 ^ (m + 1) → (∀ j ∈ J, j ≤ m) → 1 / 4 * m ≤ (J.card : ℝ) →
      normLGFLaw d (Bad D m J R ((2 : ℝ) ^ (-(A * m)))) ≤ ENNReal.ofReal (C * R ^ d * ((2 : ℝ) ^ m)⁻¹) := by
    obtain ⟨Ω, _, P, _, W, o, ρ₀, a, v, hk, hW, hv⟩ := hex
    have h1 := four_le_vk ρ₀
    have h2 : vk ρ₀ ≤ v₀ * vk ρ₀ := le_mul_of_one_le_left (by linarith) hv₀
    have h3 : v₀ * vk ρ₀ ≤ v := le_trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hv
    refine d_low_world hd hD P W hW.adm hW.nrm (w₀ := v₀ * vk ρ₀) (Λ := Λ') (C₀ := C₁) (by linarith) hΛ'0 hC₁ fun R m J hR hJ hc => ?_
    refine HM q D hQ hD P W hk o ρ₀ hW.adm a hW.nrm (fun j => v₀ * vk ρ₀ + j) R m J hR (fun j hj => ⟨hJ j hj, by simp, ?_⟩) hc
    rw [add_sub_cancel_right]
    exact (hW.pkg _ ⟨h2, h3⟩).mono hΛ0 le_rfl (min_le_left _ _)
  obtain ⟨A₀, hA₀, hA₀'⟩ := exists_rate (x := Λ'⁻¹ * Λ'⁻¹ * A₁⁻¹ * (2 : ℝ) ^ (-(2 * A₁ + 2 * |ψ * q| + 2 * A₂))) (by positivity)
  refine ⟨A₀, 1, (C₁ + C₂) * 2 ^ d + 2, 2 * v₀ + v₂, hA₀, one_pos, by positivity, hv₁, ?_⟩
  intro Ω _ P _ W hk o ρ₀ a v hW hv k R hk1 hkv hR
  have hRd : (1 : ℝ) ≤ R ^ d := one_le_pow₀ hR
  have hC' : (0 : ℝ) ≤ (C₁ + C₂) * 2 ^ d * R ^ d := by positivity
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have e0 : (2 : ℝ) ^ (-(1 * (k : ℝ))) = ((2 : ℝ) ^ k)⁻¹ := by rw [one_mul, Real.rpow_neg two_pos.le, Real.rpow_natCast]
  rw [e0, show ((C₁ + C₂) * 2 ^ d + 2) * R ^ d * ((2 : ℝ) ^ k)⁻¹ = (C₁ + C₂) * 2 ^ d * R ^ d * ((2 : ℝ) ^ k)⁻¹ + 2 * R ^ d * ((2 : ℝ) ^ k)⁻¹ by ring]
  -- trivial cases
  by_cases htriv : k = 1 ∨ (2 : ℝ) ^ (2 * k) < R
  · refine prob_le_one.trans ?_
    rw [ENNReal.one_le_ofReal]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← div_eq_mul_inv, le_div_iff₀ hpk, one_mul]
    rcases htriv with rfl | h
    · linarith
    · have h1 : R ≤ R ^ d := le_self_pow₀ hR (by omega)
      have h2 : (2 : ℝ) ^ k ≤ 2 ^ (2 * k) := pow_le_pow_right₀ one_le_two (by omega)
      linarith
  rw [not_or, not_lt] at htriv
  obtain ⟨hk2, hRk⟩ := htriv
  have hk2' : 2 ≤ k := by omega
  have hk3 : (2 : ℝ) ≤ k := by exact_mod_cast hk2'
  -- the levels
  obtain ⟨J, hJe⟩ : ∃ J, J = Finset.Icc (k + 2) (2 * k) := ⟨_, rfl⟩
  have hJ : ∀ j ∈ J, j ≤ 2 * k := fun j hj => by rw [hJe] at hj; exact (Finset.mem_Icc.1 hj).2
  have hJc : (1 : ℝ) / 4 * ((2 * k : ℕ) : ℝ) ≤ J.card := by
    have h1 : J.card = k - 1 := by rw [hJe, Nat.card_Icc]; omega
    rw [h1, Nat.cast_sub hk1]; push_cast; linarith
  have hJ0 : (0 : ℝ) < J.card := lt_of_lt_of_le (by push_cast; linarith) hJc
  have hR1 : (1 : ℝ) ≤ R + 1 := by linarith
  have hR2 : R + 1 ≤ 2 ^ (2 * k + 1) := by have : (1 : ℝ) ≤ 2 ^ (2 * k) := one_le_pow₀ one_le_two; rw [pow_succ]; linarith
  have h4 := four_le_vk ρ₀
  have h6 : vk ρ₀ ≤ v₀ * vk ρ₀ := le_mul_of_one_le_left (by linarith) hv₀
  have hvv : 2 * (v₀ * vk ρ₀) ≤ v := by
    have : (2 * v₀) * vk ρ₀ ≤ (2 * v₀ + v₂) * vk ρ₀ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hvj : ∀ j ∈ J, 2 * (j : ℝ) ≤ v := fun j hj => by
    have : (j : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast hJ j hj
    push_cast at this
    linarith
  have P1 := HM q D hQ hD P W hk o ρ₀ hW.adm a hW.nrm (fun _ => v) (R + 1) (2 * k) J hR1 (fun j hj => by
    have h5 := hvj j hj
    have h7 : (0 : ℝ) ≤ j := j.cast_nonneg
    exact ⟨hJ j hj, by linarith, (hW.pkg _ ⟨by linarith, by linarith⟩).mono hΛ0 le_rfl (min_le_left _ _)⟩) hJc
  have P2 := HD (R + 1) (2 * k) J (by omega) hR1 hR2 hJ hJc
  have hUv := HU P W hk o ρ₀ a v (hW.mono hΛ0 le_rfl (min_le_right _ _) le_rfl) (le_trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hv)
  refine (l_world hd hD P W o hW.nrm v hΛ1 hA₁ hC₁ hC₂ hA₀' hk2' hR hJe hJ0 (fun j hj => (hUv j (hvj j hj)).1) P1 P2).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity)))

/-! ### The statements B5 (l), B5 (u) -/

/-- **B5l** from B1N and B5u -/
theorem main_b (d : ℕ) [NeZero d] (hN : Skel.StB1N d) (hu : Skel.StB5u d) : Skel.StB5l d := by
  have h := core_l d (b1np d hN) (Q := fun _ _ => True) fun hd k => let ⟨p, hp, h⟩ := hu hd k; ⟨p, hp, fun ψ q D _ hD => h ψ q D hD⟩
  exact fun hd k => let ⟨p, hp, h⟩ := h hd k; ⟨p, hp, fun ψ q D hD => h ψ q D trivial hD⟩

/-- **B5u from B1N** (B4a is proved from MANY, B1F and J7 are proved) -/
theorem main_a' (d : ℕ) [NeZero d] (hN : Skel.StB1N d) : Skel.StB5u d := main_a d (Sol.main d (many_of (Mnw.main d) (Evf.main d) hN))

/-- **B5l from B1N** -/
theorem main_b' (d : ℕ) [NeZero d] (hN : Skel.StB1N d) : Skel.StB5l d := main_b d hN (main_a' d hN)

/-- the plane, with no hypothesis -/
theorem main_a_two : Skel.StB5u 2 := main_a' 2 b1n_two

theorem main_b_two : Skel.StB5l 2 := main_b' 2 b1n_two

end AlmostSureLFPP.Mso
