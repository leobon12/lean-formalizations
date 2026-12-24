import AlmostSureLFPP.BdiGood
import AlmostSureLFPP.SkelB2

/-!
# Step B3b: the package on a bounded interval of depths

* `pkg_bounded`: the statement for one metric, `d = 2` or `q` the charge.
* `main_two : StB3b 2`: in the plane, every real `q`.
* `main_ch : StB3bc d`: every `d ≥ 2`, at the charge (`IsCh`), every sign.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Bdi
open AlmostSureLFPP.Skel
variable {d : ℕ}

theorem gap_anti {v V : ℝ} (h : v ≤ V) : gap V ≤ gap v := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-- the field with its constant, times `ψ`, is bounded -/
theorem abs_nfld_le {ψ a C B : ℝ} (hψ : 0 < ψ) (hC : 0 < C) (h1 : C⁻¹ ≤ a) (h2 : a ≤ C) {f : C(Space d, ℝ)} {x : Space d} (h : |f x| ≤ B) : |ψ * nfld ψ a f x| ≤ ψ * B + Real.log C := by
  have ha : 0 < a := (inv_pos.2 hC).trans_le h1
  have e : ψ * nfld ψ a f x = ψ * f x - Real.log a := by
    change ψ * (f x - Real.log a / ψ) = _
    field_simp
  have h3 : |Real.log a| ≤ Real.log C := abs_le.2 ⟨by rw [← Real.log_inv]; exact Real.log_le_log (inv_pos.2 hC) h1, Real.log_le_log ha h2⟩
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ?_ h3)
  rw [abs_mul, abs_of_pos hψ]; exact mul_le_mul_of_nonneg_left h hψ.le

/-- **The package on a bounded interval of depths**, for one metric. -/
theorem pkg_bounded [NeZero d] (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (hq : d = 2 ∨ IsCh d ψ q) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : World (d := d) P) (o : Option (Mollifier d)) (ρ₀ : ℝ) (ho : W.Adm o ρ₀) (a : Scale → ℝ) {V₀ V p : ℝ} (hV₀ : 0 ≤ V₀) (ha : NrmOn a V₀) (hp : 0 < p) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ v ∈ Icc V₀ V, W.Pkg o ψ a D Λ p v := by
  have hψ : 0 < ψ := psi_pos hD
  have hδ : 0 < gap V / 3 := div_pos (gap_pos V) (by norm_num)
  obtain ⟨N, hN, hN1, hN2⟩ := exists_net (d := d) hδ
  obtain ⟨L, hL⟩ := tight_good P hd hD hq W.isNormalizedLGF hN hN1 hδ (p / 2) (half_pos hp)
  obtain ⟨B, hB⟩ := tight_cut W ho V 3 (p / 2) (half_pos hp)
  obtain ⟨C, hC, hCa⟩ := ha V
  set Λ₀ := max L 1
  set B' := ψ * B + Real.log C
  obtain ⟨Λ₁, hΛ₁, hT⟩ := half_T hd ψ B'
  have h0 : 1 ≤ Λ₀ := le_max_right _ _
  set Λ := max Λ₁ (max Λ₀ ((Λ₀ + 1) * (Λ₀ + 1) / Real.exp (-B')))
  have g1 : Λ₁ ≤ Λ := le_max_left _ _
  have g2 : Λ₀ ≤ Λ := (le_max_left _ _).trans (le_max_right _ _)
  have g3 : (Λ₀ + 1) * (Λ₀ + 1) / Real.exp (-B') ≤ Λ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Λ, hΛ₁.trans g1, fun v hv => ?_⟩
  have h1 : {ω | ¬ PkgEv (W.M D ω) (W.T o ψ a v ω) Λ (gap v)} ⊆
      {ω | Good (D (W.h ω)).toExtMetric N (gap V / 3) Λ₀}ᶜ ∪ {ω | ∀ v ∈ Icc 0 V, ∀ x ∈ cbox (0 : Space d) 3, |W.cut o (dep v) ω x| ≤ B}ᶜ := by
    intro ω hω
    by_contra hn
    rw [mem_union, not_or, notMem_compl_iff, notMem_compl_iff] at hn
    obtain ⟨hG, hF⟩ := hn
    have hφ : ∀ x ∈ cbox (0 : Space d) 3, |ψ * W.φ o ψ a v ω x| ≤ B' := fun x hx => abs_nfld_le hψ hC (hCa v hv).1 (hCa v hv).2 (hF v ⟨hV₀.trans hv.1, hv.2⟩ x hx)
    obtain ⟨t1, t2⟩ := hT _ hφ Λ g1
    exact hω ⟨hG.half.mono (by linarith) g2, t1, t2 _ _ (gap_pos v).le, toD_of_good (by omega) hδ.le ((by linarith : 3 * (gap V / 3) ≤ gap V).trans (gap_anti hv.2)) hN1 hN2 (by linarith) hG hφ g2 g3⟩
  refine (measure_mono h1).trans ((measure_union_le _ _).trans ((add_le_add (hL Λ₀ (le_max_left _ _)) (hB B le_rfl)).trans ?_))
  rw [← ENNReal.ofReal_add (half_pos hp).le (half_pos hp).le, add_halves]

/-- **B3b in the plane**: every real `q`. -/
theorem main_two : StB3b 2 := fun hd _ _ _ hD _ _ P _ W o ρ₀ ho a _ _ _ _ hV₀ ha hp => pkg_bounded hd hD (Or.inl rfl) P W o ρ₀ ho a hV₀ ha hp

/-- B3b with the hypothesis that `q` is the charge -/
def StB3bc (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (W : World (d := d) P) (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) →
  ∀ V₀ V p : ℝ, 0 ≤ V₀ → NrmOn a V₀ → 0 < p → ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ v ∈ Icc V₀ V, W.Pkg o ψ a D Λ p v

/-- **B3b at the charge**, every dimension `d ≥ 2`, every sign. -/
theorem main_ch (d : ℕ) [NeZero d] : StB3bc d := fun hd _ _ _ hc hD _ _ P _ W o ρ₀ ho a _ _ _ _ hV₀ ha hp => pkg_bounded hd hD (Or.inr hc) P W o ρ₀ ho a hV₀ ha hp

end AlmostSureLFPP.Bdi
