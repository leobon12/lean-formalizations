import AlmostSureLFPP.PfbCmp
import AlmostSureLFPP.PfbNear
import AlmostSureLFPP.PfbClose

/-!
# C3 (`d = 2`), part 5: one canonical world; depths `v ≤ k`

`W₀` is the identity on `(𝓓', normLGFLaw)`. A bound for an (outer) probability there holds in every field world (`pkg_all`).
`Good`: bounded ratios of the medians, and the package without scale, at one depth. `good_of`: it follows from `Cmp` and the package without scale in ANY units. `heat_good`: it holds for `κ_k` at the depths `v₁ ≤ v ≤ k`: there `κ_k` is close to the heat kernel, for which B2 applies.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Pfb

instance instProbLaw : IsProbabilityMeasure (normLGFLaw 2) := (HigherDimLQGMetric.normLGFLaw_spec 2 le_rfl).1

/-- the canonical field world -/
def W₀ : World (d := 2) (normLGFLaw 2) := .field id Exq.isNormalizedLGF_id

/-- the median of `κ` -/
def md (ψ s : ℝ) (κ : Mollifier 2) : Scale → ℝ := W₀.med (some κ) ψ s

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem med_eq (W : World (d := 2) P) (hW : W.ker = none) (κ : Mollifier 2) (ψ s : ℝ) : W.med (some κ) ψ s = md ψ s κ := by
  cases W with
  | noise => cases hW
  | field h hh => exact funext fun ε => (med_field le_rfl h hh κ ψ s ε).trans (med_field le_rfl id Exq.isNormalizedLGF_id κ ψ s ε).symm

theorem md_pos {ψ s : ℝ} (hs : 0 < s) (κ : Mollifier 2) (ε : Scale) : 0 < md ψ s κ ε := by
  obtain ⟨r, hr⟩ := κ.1.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Space 2)
  exact (Mdn.main_a 2 le_rfl ψ s hs _ W₀ (some κ) r hr).1 ε

theorem pkg_all {κ : Mollifier 2} {ψ : ℝ} {a : Scale → ℝ} {D : Distribution 2 → LSCMetric (Space 2)} {Λ p v : ℝ} (h : W₀.Pkg (some κ) ψ a D Λ p v) (W : World (d := 2) P) (hW : W.ker = none) : W.Pkg (some κ) ψ a D Λ p v := by
  cases W with
  | noise => cases hW
  | field g hg =>
    refine le_trans ?_ h
    have h1 := Measure.le_map_apply (μ := P) hg.1.measurable.aemeasurable {ω | ¬ PkgEv (W₀.M D ω) (W₀.T (some κ) ψ a v ω) Λ (gap v)}
    rw [Exq.map_normLGF hg] at h1
    exact h1

/-- the two facts which the induction step needs at one depth -/
def Good (ψ q : ℝ) (D : Distribution 2 → LSCMetric (Space 2)) (κ : Mollifier 2) (a : Scale → ℝ) (B : ℝ) (J : ℕ) (C₁ δ p v : ℝ) : Prop :=
  RatB ψ q a B J v ∧ normLGFLaw 2 {ω | ¬ NearPkg (W₀.M D ω) (W₀.T (some κ) ψ a v ω) C₁ δ} ≤ ENNReal.ofReal p

/-- **`Good` in the unit `md`** from any units -/
theorem good_of {ψ q s : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} (hD : IsLQGMetric ψ q D) (hs : 0 < s) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ (κ : ℕ → Mollifier 2) (ρ : ℕ → ℝ) (a : ℕ → Scale → ℝ) (v : ℕ → ℝ), (∀ n, tsupport (κ n).1 ⊆ Metric.closedBall 0 (ρ n)) → (∀ n ε, 0 < a n ε) → Tendsto v atTop atTop →
      (∀ j : ℕ, Cmp2 (normLGFLaw 2) (fun ω => D (W₀.h ω)) ψ fun n => W₀.φ (some (κ n)) ψ (a n) (v n - j)) → ∀ (J : ℕ) (C₁ δ p : ℝ), 1 ≤ C₁ →
        (∀ᶠ n in atTop, normLGFLaw 2 {ω | ¬ NearPkg (W₀.M D ω) (W₀.T (some (κ n)) ψ (a n) (v n) ω) C₁ δ} ≤ ENNReal.ofReal p) →
          ∀ᶠ n in atTop, Good ψ q D (κ n) (md ψ s (κ n)) (1 + 2 * Real.log K) J (K ^ 2 * C₁) δ p (v n) := by
  have hψ := Dir.pos_of_isLQGMetric hD
  obtain ⟨K, hK, H⟩ := good_units le_rfl hD hs W₀
  refine ⟨K, hK, fun κ ρ a v hκ ha hv hc J C₁ δ p hC h => ?_⟩
  filter_upwards [H (fun n => some (κ n)) ρ a v hκ ha hv hc J, h] with n h1 h2
  exact ⟨h1.1, Mdn.out_le h2 fun ω h3 => near_change hK (bi_unit hψ hK (ha n _) h1.2.1 h1.2.2 _ _) (by linarith) h3⟩

theorem cmp2_of_near {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} (hD : IsLQGMetric ψ q D) {f : ℕ → C(Space 2, ℝ)} (hf : IsDir f) {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P) {φ : ℕ → Ω → C(Space 2, ℝ)}
    (H : Near P ψ 1 f (fun ω => D (h ω)) φ) : Cmp2 P (fun ω => D (h ω)) ψ φ := Kap.cmp_of_near (Dir.pos_of_isLQGMetric hD) le_rfl hf (Kap.ae_regular hD hh) H

theorem buf_sub : buf (0 : Space 2) 1 ⊆ cbox 0 3 := fun x hx i => by
  have h1 := (hx.1 i).le
  exact h1.trans (by norm_num)

theorem half_add {p : ℝ} (hp : 0 < p) : ENNReal.ofReal (p / 2) + ENNReal.ofReal (p / 2) = ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **Depths `v₁ ≤ v ≤ k`**: `κ_k` is as good as the heat kernel -/
theorem heat_good (h2 : StB2 2) {κ : ℕ → Mollifier 2} (hκ : NearHeat κ) {ψ q s : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} (hq : IsCh 2 ψ q) (hD : IsLQGMetric ψ q D) (hs : 0 < s) {p : ℝ} (hp : 0 < p) :
    ∃ B C₁ : ℝ, 0 ≤ B ∧ 1 ≤ C₁ ∧ ∀ (J : ℕ) (δ : ℝ), 0 < δ → ∃ v₁ : ℝ, ∀ v ≥ v₁, ∀ k : ℕ, v ≤ k → Good ψ q D (κ k) (md ψ s (κ k)) B J C₁ δ p v := by
  have hψ := Dir.pos_of_isLQGMetric hD
  obtain ⟨b, f, hb, hf, hN⟩ := heat_near hq hD
  obtain ⟨X, hX⟩ := Nzr.exists_isHeatConvolution (normLGFLaw 2) id Exq.isNormalizedLGF_id
  obtain ⟨C, hC, h2⟩ := h2 le_rfl ψ q D hD f hf 1 (p / 2) le_rfl (by positivity)
  obtain ⟨K, hK, H⟩ := good_of hD hs
  obtain ⟨C₀, -, hsupp⟩ := hκ.supp
  obtain ⟨c, C', hc, hC', hcl⟩ := close_heat hκ
  have he : 1 ≤ Real.exp (ψ * 1) := Real.one_le_exp (by positivity)
  have hCe : 1 ≤ Real.exp (ψ * 1) ^ 2 * C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ he) hC
  refine ⟨1 + 2 * Real.log K, K ^ 2 * (Real.exp (ψ * 1) ^ 2 * C), by have := Real.log_nonneg hK; positivity, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK) hCe, fun J δ hδ => ?_⟩
  by_contra hcon
  push Not at hcon
  choose v hv k hvk hbad using fun n : ℕ => hcon n
  have ht : Tendsto v atTop atTop := tendsto_atTop_mono hv tendsto_natCast_atTop_atTop
  have htj : ∀ j : ℕ, Tendsto (fun n => v n - j) atTop atTop := fun j => tendsto_atTop_add_const_right _ _ ht
  have hcls : ∀ j : ℕ, Cls (normLGFLaw 2) (fun n ω => nfld ψ (b (dep (v n - j))) (X (dep (v n - j)) ω)) fun n => W₀.φ (some (κ (k n))) ψ b (v n - j) := fun j R η hR hη => by
    refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
    obtain ⟨e', he', hee⟩ : ∃ e' : ℝ, 0 < e' ∧ ENNReal.ofReal e' ≤ e := by
      by_cases h : e = ∞
      · exact ⟨1, one_pos, h ▸ le_top⟩
      · exact ⟨e.toReal, ENNReal.toReal_pos he.ne' h, ENNReal.ofReal_toReal_le⟩
    obtain ⟨V, hV0, hV⟩ := small_large (c := c) (C := R ^ 2 * C') (η := η) hc (by positivity) hη he'
    filter_upwards [(htj j).eventually_ge_atTop V] with n hn
    refine le_trans (Mdn.out_le (hcl (normLGFLaw 2) id X Exq.isNormalizedLGF_id hX (k n) R η (v n - j) hR hη (hV0.trans hn)) fun ω h' x hx => ?_) ((ENNReal.ofReal_le_ofReal (hV _ hn _ ((sub_le_self _ j.cast_nonneg).trans (hvk n)))).trans hee)
    have e1 : (W₀.φ (some (κ (k n))) ψ b (v n - j) ω) x - nfld ψ (b (dep (v n - j))) (X (dep (v n - j)) ω) x = mollifiedField (κ (k n)) (dep (v n - j)) (id ω) x - X (dep (v n - j)) ω x := sub_sub_sub_cancel_right _ _ _
    rw [e1]; exact h' x hx
  have hcmp : ∀ j : ℕ, Cmp2 (normLGFLaw 2) (fun ω => D (W₀.h ω)) ψ fun n => W₀.φ (some (κ (k n))) ψ b (v n - j) := fun j =>
    cmp_close hψ (hcls j) (cmp2_of_near hD hf Exq.isNormalizedLGF_id (hN (normLGFLaw 2) id Exq.isNormalizedLGF_id X hX _ (htj j)))
  have hnear : ∀ᶠ n in atTop, normLGFLaw 2 {ω | ¬ NearPkg (W₀.M D ω) (W₀.T (some (κ (k n))) ψ b (v n) ω) (Real.exp (ψ * 1) ^ 2 * C) δ} ≤ ENNReal.ofReal p := by
    have h3 := hcls 0 3 1 (by norm_num) one_pos
    simp only [Nat.cast_zero, sub_zero] at h3
    filter_upwards [h2 δ hδ (normLGFLaw 2) id Exq.isNormalizedLGF_id _ (hN (normLGFLaw 2) id Exq.isNormalizedLGF_id X hX v ht), h3.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hp)))] with n h4 h5
    rw [← half_add hp]
    refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans (add_le_add h4 h5))
    by_contra hcon
    simp only [mem_union, not_or, mem_ofPred_eq, not_not] at hcon
    exact hω (near_change he (bi_path hψ fun x hx => hcon.2 x (buf_sub hx)) (by linarith) hcon.1)
  obtain ⟨n, hn⟩ := (H (fun n => κ (k n)) (fun n => C₀ * (k n + 1)) (fun _ => b) v (fun n => hsupp (k n)) (fun _ => hb) ht hcmp J _ δ p hCe hnear).exists
  exact hbad n hn

end AlmostSureLFPP.Pfb
