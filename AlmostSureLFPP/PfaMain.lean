import AlmostSureLFPP.PfaCell
import AlmostSureLFPP.PfaNear
import AlmostSureLFPP.KapMain
import AlmostSureLFPP.BctMain
import AlmostSureLFPP.BdiMain
import AlmostSureLFPP.SkelChSeamB

/-!
# C3 (`d ≥ 3`, `q ≤ 0`): the family `h_v ∗ ϱ_{2^{-v-k}}`, `k ≥ k₀`

`main : StC1 d → StB3s d → StC3a d` (`main_ch` from the weaker `StB3sc d`). Everything happens in the universal world `U`.
1. `base`: the sharp cutoff converges (Theorem A of `NonposCharge`), so it has the package at all depths `v ≥ 0` (B3, and B3b for small depths).
2. `start`: with one constant `Λ₁`, for every `V` the package holds at the depths `≤ V` for all `k ≥ k₀(V)`.
3. `step`: at the first failing depth the family converges (RIGID along `k → ∞`), and the induction step B3s contradicts the failure.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF ofCont addFun)
open scoped ENNReal

namespace AlmostSureLFPP.Pfa
open AlmostSureLFPP.Skel
variable {d : ℕ} [NeZero d]

theorem adm_none {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : World (d := d) P} {K : NoiseKernel d} (hW : W.ker = some K) (ρ₀ : ℝ) : W.Adm none ρ₀ := by
  cases W with
  | field h hh => simp [World.ker] at hW
  | noise _ _ _ _ => trivial

theorem adm_some {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (W : World (d := d) P) {κ : Mollifier d} {ρ₀ : ℝ} (h : tsupport κ.1 ⊆ Metric.closedBall 0 ρ₀) : W.Adm (some κ) ρ₀ := by
  cases W <;> exact h

omit [NeZero d] in
theorem s_le (hd : 2 ≤ d) {s : ℝ} (hs' : s < 1 / (100 * √d)) : s ≤ 1 := by
  have h1 : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
  have h2 : 1 / (100 * √d) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

/-- the sharp cutoff converges -/
theorem base_conv (hd : 3 ≤ d) {K : NoiseKernel d} {ψ q s : ℝ} {D : Distribution d → LSCMetric (Space d)} (hψ : 0 < ψ) (hc : IsCh d ψ q) (hq : q ≤ 0) (hD : IsLQGMetric ψ q D) (hs : 0 < s) (hs' : s < 1 / (100 * √d)) (hDN : IsNormalized s D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (hW : W.ker = some K) : ConvP P ψ (W.med none ψ s) (W.cut none) fun ω => D (W.h ω) := by
  have hqK : AllChargeCovariance.setCharge K ψ = q := by
    rcases hc with ⟨-, h⟩ | ⟨h, -⟩
    · exact h K
    · omega
  cases W with
  | field h hh => simp [World.ker] at hW
  | noise hd' K' S hS =>
    obtain rfl : K' = K := Option.some.inj hW
    exact sharp_start hd hψ (hqK ▸ hq) hs hs' P S (hqK ▸ hD) hDN

section
variable {E : Type} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

/-- **the package of the sharp cutoff at all depths** -/
theorem base (hB2 : StB2c d) (hB3s : StB3sc d) (hB3b : StB3bc d) (hd : 3 ≤ d) (K : NoiseKernel d) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ {ψ q s : ℝ} {D : Distribution d → LSCMetric (Space d)}, 0 < ψ → IsCh d ψ q → q ≤ 0 → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √d) → IsNormalized s D →
    ∀ U : World (d := d) μ, U.ker = some K → Univ U → ∀ p : ℝ, 0 < p → p ≤ p₀ → ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ v : ℝ, 0 ≤ v → U.Pkg none ψ (U.med none ψ s) D Λ p v := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨p₀, h0, -, h3⟩ := b3_of_ch hB2 (Kap.main d).c hB3s hB3b hd2 (some K)
  obtain ⟨f, hf⟩ := Dir.main_g d hd2 (some K)
  refine ⟨p₀, h0, fun {ψ q s D} hψ hc hq hD hs hs' hDN U hUk hU p hp hpp => ?_⟩
  obtain ⟨hpos, hnr⟩ := Mdn.main_a d hd2 ψ s hs μ U none 0 (adm_none hUk 0)
  have hsh := base_conv hd hψ hc hq hD hs hs' hDN μ U hUk
  obtain ⟨Λa, ha, hA⟩ := h3 ψ q D hc hD f hf.dir p 1 hp hpp le_rfl μ U hUk none 0 (adm_none hUk 0) _ hpos (fun V => let ⟨C, hC, h⟩ := hnr V; ⟨C, hC, fun v hv => h v ⟨by linarith [four_le_vk 0, hv.1], hv.2⟩⟩) fun v hv =>
    near_univ hd2 hU (hUk ▸ hf) hD (o := fun _ => none) (ρ₀ := 0) (fun _ => adm_none hUk 0) (a := fun _ => U.med none ψ s) hv (convSeq_of_convP hψ hpos hsh hv)
  obtain ⟨Λb, hb, hB⟩ := hB3b hd2 ψ q D hc hD μ U none 0 (adm_none hUk 0) _ hpos 0 (vk 0) p le_rfl hnr hp
  refine ⟨max Λa Λb, ha.trans (le_max_left _ _), fun v hv => ?_⟩
  rcases le_total v (vk 0) with h | h
  · exact (hB v ⟨hv, h⟩).mono (by linarith) (le_max_right _ _) le_rfl
  · exact ((hA v).pkg v ⟨h, le_rfl⟩).mono (by linarith) (le_max_left _ _) le_rfl

/-- **the start**: one constant, all depths `≤ V`, all `k ≥ k₀(V)` -/
theorem start (hd : 3 ≤ d) {K : NoiseKernel d} (ϱ : Mollifier d) {ψ q s : ℝ} {D : Distribution d → LSCMetric (Space d)} (hψ : 0 < ψ) (hD : IsLQGMetric ψ q D) (hs : 0 < s) (hs' : s < 1 / (100 * √d)) {U : World (d := d) μ} (hUk : U.ker = some K)
    (hsh : ConvP μ ψ (U.med none ψ s) (U.cut none) fun e => D (U.h e)) {p Λ : ℝ} (hp : 0 < p) (hΛ : 1 ≤ Λ) (hb : ∀ v : ℝ, 0 ≤ v → U.Pkg none ψ (U.med none ψ s) D Λ (p / 2) v) :
    ∃ Λ₁ : ℝ, 1 ≤ Λ₁ ∧ ∀ V : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ v ∈ Icc (0 : ℝ) V, U.Pkg (some (resc k ϱ)) ψ (U.med (some (resc k ϱ)) ψ s) D Λ₁ p v := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨ρ₀, hρ⟩ := exists_support ϱ
  obtain ⟨L, hL, h1⟩ := base_bounds hd2 hD hψ U (adm_none hUk 0) hs hsh
  have hpos := (Mdn.main_a d hd2 ψ s hs μ U none 0 (adm_none hUk 0)).1
  have hl := Real.log_nonneg hL
  refine ⟨Λ * Real.exp (2 * (2 + Real.log L)), one_le_mul_of_one_le_of_one_le hΛ (Real.one_le_exp (by linarith)), fun V => ?_⟩
  have hη : 0 < min (1 / ψ) (min (p / 2) (1 / 8)) := by positivity
  obtain ⟨k₀, hk₀⟩ := cell K ϱ V hη
  refine ⟨k₀, fun k hk v hv => ?_⟩
  have hpos' := (Mdn.main_a d hd2 ψ s hs μ U (some (resc k ϱ)) ρ₀ (adm_some U (support_resc ϱ hρ k))).1
  have h2 : μ {ω | ¬ Near1 ψ (U.cut (some (resc k ϱ)) (dep v) ω) (U.cut none (dep v) ω)} ≤ ENNReal.ofReal (min (p / 2) (1 / 8)) := by
    refine le_trans (measure_mono (t := {ω | ¬ ∀ x ∈ cbox (0 : Space d) 3, |U.cut (some (resc k ϱ)) (dep v) ω x - U.cut none (dep v) ω x| ≤ min (1 / ψ) (min (p / 2) (1 / 8))}) fun ω hω h => hω fun x hx => ?_) ((hk₀ k hk v hv μ U hUk).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    rw [← mul_sub, abs_mul, abs_of_pos hψ]
    exact (mul_le_mul_of_nonneg_left ((h x hx).trans (min_le_left _ _)) hψ.le).trans (mul_one_div_cancel hψ.ne').le
  have h8 : ENNReal.ofReal (1 / 8) = 8⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have h3 := med_near hψ hs (s_le hd2 hs') hL (hpos (dep v)) (hpos' (dep v)) (h1 v hv.1) (h2.trans (by rw [← h8]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  calc _ ≤ μ ({ω | ¬ PkgEv (U.M D ω) (U.T none ψ (U.med none ψ s) v ω) Λ (gap v)} ∪ {ω | ¬ Near1 ψ (U.cut (some (resc k ϱ)) (dep v) ω) (U.cut none (dep v) ω)}) := measure_mono fun ω hω => by
        by_contra hc
        simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
        exact hω (pkgEv_of (phi_near hψ h3 hc.2) (by linarith) hc.1)
    _ ≤ ENNReal.ofReal (p / 2) + ENNReal.ofReal (p / 2) := (measure_union_le _ _).trans (add_le_add (hb v hv.1) (h2.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))))
    _ = ENNReal.ofReal p := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **the first failing depth** -/
theorem step (h1 : StC1 d) (hB2 : StB2c d) (hB3s : StB3sc d) (hd : 3 ≤ d) (K : NoiseKernel d) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ϱ : Mollifier d) {ψ q s : ℝ} {D : Distribution d → LSCMetric (Space d)}, 0 < ψ → IsCh d ψ q → q ≤ 0 → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √d) → IsNormalized s D →
    ∀ U : World (d := d) μ, U.ker = some K → Univ U → ∀ p Λ₁ : ℝ, 0 < p → p ≤ p₀ → 1 ≤ Λ₁ → (∀ V : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ v ∈ Icc (0 : ℝ) V, U.Pkg (some (resc k ϱ)) ψ (U.med (some (resc k ϱ)) ψ s) D Λ₁ p v) →
      ∃ Λ : ℝ, 1 ≤ Λ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ v : ℝ, 0 ≤ v → U.Pkg (some (resc k ϱ)) ψ (U.med (some (resc k ϱ)) ψ s) D Λ p v := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨p₁, hp₁, hR⟩ := h1 hd hd2 (some K)
  obtain ⟨p₂, hp₂, -, hS⟩ := hB3s hd2 (some K)
  obtain ⟨f, hf⟩ := Dir.main_g d hd2 (some K)
  refine ⟨min p₁ p₂, lt_min hp₁ hp₂, fun ϱ {ψ q s D} hψ hc hq hD hs hs' hDN U hUk hU p Λ₁ hp hpp hΛ₁ hstart => ?_⟩
  obtain ⟨ρ₀, hρ⟩ := exists_support ϱ
  have hadm : ∀ k : ℕ, U.Adm (some (resc k ϱ)) ρ₀ := fun k => adm_some U (support_resc ϱ hρ k)
  have hpos : ∀ (k : ℕ) ε, 0 < U.med (some (resc k ϱ)) ψ s ε := fun k => (Mdn.main_a d hd2 ψ s hs μ U _ ρ₀ (hadm k)).1
  -- the constants
  obtain ⟨L, hL, hcost⟩ := conv_bounds hd2 hD U.isNormalizedLGF hs
  have hl := Real.log_nonneg hL
  obtain ⟨C₁, hC₁, h2⟩ := hB2 hd2 ψ q D hc hD f hf.dir 1 (p / 16) le_rfl (by positivity)
  have hC₁' : 1 ≤ C₁ * Real.exp (2 * (2 + Real.log L)) := one_le_mul_of_one_le_of_one_le hC₁ (Real.one_le_exp (by linarith))
  obtain ⟨J, δ₁, Λ₀, v₀, hJ, hδ₁, hΛ₀, hv₀, hS⟩ := hS ψ q D hc hD p (C₁ * Real.exp (2 * (2 + Real.log L))) (3 + 2 * Real.log L) hp (hpp.trans (min_le_right _ _)) hC₁' (by linarith)
  set Λ := max Λ₁ Λ₀ with hΛd
  have hΛ : 1 ≤ Λ := hΛ₁.trans (le_max_left _ _)
  refine ⟨Λ, hΛ, ?_⟩
  by_contra hcon
  push Not at hcon
  have hθ : (0 : ℝ≥0∞) < min 8⁻¹ (ENNReal.ofReal (p / 16)) := lt_min (by simp) (ENNReal.ofReal_pos.2 (by positivity))
  have hsel : ∀ n : ℕ, ∃ (k : ℕ) (u w : ℝ), (n : ℝ) + J + 1 ≤ u ∧ (n : ℝ) + J + 1 - 1 ≤ w ∧ ¬ U.Pkg (some (resc k ϱ)) ψ (U.med (some (resc k ϱ)) ψ s) D Λ p u ∧ (∀ v, 0 ≤ v → v ≤ w → U.Pkg (some (resc k ϱ)) ψ (U.med (some (resc k ϱ)) ψ s) D Λ p v) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ J → U.Pkg (some (resc k ϱ)) ψ (U.med (some (resc k ϱ)) ψ s) D Λ p (u - j)) ∧
      μ {ω | ¬ ∀ j ≤ J, Near1 ψ (U.cut (some (resc k ϱ)) (dep (u - j)) ω) (U.cut (some (resc k ϱ)) (dep (w - j)) ω)} ≤ min 8⁻¹ (ENNReal.ofReal (p / 16)) := fun n => by
    obtain ⟨k₀, hk₀⟩ := hstart ((n : ℝ) + J + 1)
    obtain ⟨k, hk, v, hv, hbad⟩ := hcon k₀
    obtain ⟨u, w, h⟩ := pick hd2 U (hadm k) ψ J hθ (G := fun v => U.Pkg (some (resc k ϱ)) ψ (U.med (some (resc k ϱ)) ψ s) D Λ p v) (T := (n : ℝ) + J + 1) (by linarith [n.cast_nonneg (α := ℝ)]) (fun v hv => (hk₀ k hk v hv).mono (by linarith) (le_max_left _ _) le_rfl) ⟨v, hv, hbad⟩
    exact ⟨k, u, w, h⟩
  choose k u w hu hw hbad hgood hprev hclose using hsel
  have hw' : Tendsto w atTop atTop := tendsto_atTop_mono (fun n => by linarith [hw n, J.cast_nonneg (α := ℝ)]) tendsto_natCast_atTop_atTop
  have hu' : Tendsto u atTop atTop := tendsto_atTop_mono (fun n => by linarith [hu n, J.cast_nonneg (α := ℝ)]) tendsto_natCast_atTop_atTop
  have hwj : ∀ j : ℕ, Tendsto (fun n => w n - j) atTop atTop := fun j => tendsto_atTop_add_const_right _ _ hw'
  have hrad : ∀ {v : ℕ → ℝ}, Tendsto v atTop atTop → Tendsto (fun n => vk ρ₀ / v n) atTop (𝓝 0) := fun hv => hv.const_div_atTop _
  -- the family converges at the depths `w_n - j`
  have hconv : ∀ j : ℕ, ConvSeq μ ψ (fun n => U.φ (some (resc (k n) ϱ)) ψ (U.med (some (resc (k n) ϱ)) ψ s) (w n - j)) fun ω => D (U.h ω) := fun j =>
    hR ψ q D s hψ hc (.inr hq) hD hs hs' hDN Λ hΛ μ U hUk (fun n => some (resc (k n) ϱ)) (fun _ => ρ₀) (fun n => w n - j) ⟨hwj j, hrad (hwj j), fun n => ⟨hadm _, hpos _, fun v hv =>
      (hgood n v (by linarith [hv.1, four_le_vk ρ₀]) (hv.2.trans (by linarith [j.cast_nonneg (α := ℝ)]))).mono (by linarith) le_rfl (hpp.trans (min_le_left _ _))⟩⟩
  have hnear : ∀ j : ℕ, Skel.Near μ ψ 1 f (fun ω => D (U.h ω)) fun n => U.φ (some (resc (k n) ϱ)) ψ (U.med (some (resc (k n) ϱ)) ψ s) (w n - j) := fun j =>
    near_univ hd2 hU (hUk ▸ hf) hD (o := fun n => some (resc (k n) ϱ)) (ρ₀ := ρ₀) (fun n => hadm _) (a := fun n => U.med (some (resc (k n) ϱ)) ψ s) (hwj j) (hconv j)
  have hnear0 : Skel.Near μ ψ 1 f (fun ω => D (U.h ω)) fun n => U.φ (some (resc (k n) ϱ)) ψ (U.med (some (resc (k n) ϱ)) ψ s) (w n) := by simpa using hnear 0
  have hkap : ∀ j ∈ Finset.range (J + 1), ∀ᶠ n in atTop, |Real.log (kap ψ q (U.med (some (resc (k n) ϱ)) ψ s) (w n) j)| ≤ 1 := fun j _ => by
    simpa using Kap.main d hd2 ψ q D hD f hf.dir 1 le_rfl μ U (fun n => some (resc (k n) ϱ)) (fun _ => ρ₀) (fun n => U.med (some (resc (k n) ϱ)) ψ s) w j (fun n => hadm _) (fun n => hpos _) hw' (hrad hw') hnear0 (hnear j)
  have hcst : ∀ j ∈ Finset.range (J + 1), ∀ᶠ n in atTop, μ {ω | ¬ In L (cost ψ s (U.φ (some (resc (k n) ϱ)) ψ (U.med (some (resc (k n) ϱ)) ψ s) (w n - j) ω))} ≤ 8⁻¹ := fun j _ =>
    hcost _ ((hwj j).eventually_ge_atTop 0 |>.mono fun n hn => aemeas_φ hd2 U (hadm _) ψ _ hn) (hconv j)
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := ((Finset.eventually_all _).2 hkap |>.and ((Finset.eventually_all _).2 hcst |>.and ((h2 δ₁ hδ₁ μ U.h U.isNormalizedLGF _ hnear0).and (hu'.eventually_ge_atTop (v₀ * vk ρ₀))))).exists
  -- units and fields at `u - j` against those at `w - j`
  have hc1 : ∀ j ≤ J, μ {ω | ¬ Near1 ψ (U.cut (some (resc (k n) ϱ)) (dep (u n - j)) ω) (U.cut (some (resc (k n) ϱ)) (dep (w n - j)) ω)} ≤ min 8⁻¹ (ENNReal.ofReal (p / 16)) := fun j hj =>
    le_trans (measure_mono (t := {ω | ¬ ∀ j ≤ J, Near1 ψ (U.cut (some (resc (k n) ϱ)) (dep (u n - j)) ω) (U.cut (some (resc (k n) ϱ)) (dep (w n - j)) ω)}) fun ω hω h => hω (h j hj)) (hclose n)
  have hmed : ∀ j ≤ J, |Real.log (U.med (some (resc (k n) ϱ)) ψ s (dep (u n - j))) - Real.log (U.med (some (resc (k n) ϱ)) ψ s (dep (w n - j)))| ≤ 1 + Real.log L := fun j hj =>
    med_near hψ hs (s_le hd2 hs') hL (hpos _ _) (hpos _ _) ((hn2 j (Finset.mem_range.2 (by omega))).trans (ENNReal.inv_le_inv.2 (by norm_num))) ((hc1 j hj).trans (min_le_left _ _))
  have hmed0 : |Real.log (U.med (some (resc (k n) ϱ)) ψ s (dep (u n))) - Real.log (U.med (some (resc (k n) ϱ)) ψ s (dep (w n)))| ≤ 1 + Real.log L := by simpa using hmed 0 (Nat.zero_le _)
  have hlogk : ∀ (v : ℝ) (j : ℕ), Real.log (kap ψ q (U.med (some (resc (k n) ϱ)) ψ s) v j) = Real.log ((rad j : ℝ) ^ (1 - ψ * q)) + (Real.log (U.med (some (resc (k n) ϱ)) ψ s (dep (v - j))) - Real.log (U.med (some (resc (k n) ϱ)) ψ s (dep v))) := fun v j => by
    rw [kap, Real.log_mul (Real.rpow_pos_of_pos (rad j).2 _).ne' (div_pos (hpos _ _) (hpos _ _)).ne', Real.log_div (hpos _ _).ne' (hpos _ _).ne']
  have hrat : RatB ψ q (U.med (some (resc (k n) ϱ)) ψ s) (3 + 2 * Real.log L) J (u n) := fun j hj _ => by
    have e1 := abs_le.1 (hn1 j (Finset.mem_range.2 (by omega)))
    have e2 := abs_le.1 (hmed j hj)
    have e3 := abs_le.1 hmed0
    rw [hlogk] at e1 ⊢
    rw [abs_le]; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  have hnp : μ {ω | ¬ NearPkg (U.M D ω) (U.T (some (resc (k n) ϱ)) ψ (U.med (some (resc (k n) ϱ)) ψ s) (u n) ω) (C₁ * Real.exp (2 * (2 + Real.log L))) δ₁} ≤ ENNReal.ofReal (p / 8) := by
    have hc0 := (hc1 0 (Nat.zero_le _)).trans (min_le_right _ _)
    simp only [Nat.cast_zero, sub_zero] at hc0
    calc _ ≤ μ ({ω | ¬ NearPkg (D (U.h ω)).toExtMetric (pathMet ψ (U.φ (some (resc (k n) ϱ)) ψ (U.med (some (resc (k n) ϱ)) ψ s) (w n) ω)) C₁ δ₁} ∪ {ω | ¬ Near1 ψ (U.cut (some (resc (k n) ϱ)) (dep (u n)) ω) (U.cut (some (resc (k n) ϱ)) (dep (w n)) ω)}) := measure_mono fun ω hω => by
          by_contra hc'
          simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc'
          exact hω (nearPkg_of (phi_near hψ hmed0 hc'.2) (by linarith) hc'.1)
      _ ≤ ENNReal.ofReal (p / 16) + ENNReal.ofReal (p / 16) := (measure_union_le _ _).trans (add_le_add hn3 hc0)
      _ = ENNReal.ofReal (p / 8) := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  refine hbad n ((hS μ U hUk (some (resc (k n) ϱ)) ρ₀ (hadm _) _ (hpos _) Λ (u n) (le_max_right _ _) hn4 hrat hnp fun j h1 h2 => (hprev n j h1 h2).mono (by linarith) (by linarith) (by linarith)).mono (by linarith) (by linarith) (by linarith))

end

/-- **C3, `d ≥ 3`, `q ≤ 0`.** Hypotheses: C1 (rigidity) and B3s with `q` the charge. -/
theorem main_ch (d : ℕ) [NeZero d] (h1 : Skel.StC1 d) (h3s : Skel.StB3sc d) : Skel.StC3a d := by
  have h2 : StB2c d := Bct.main_c d
  have h3b : StB3bc d := Bdi.main_ch d
  intro hd K ϱ ψ q D s hψ hc hq hD hs hs' hDN p hp
  have hd2 : 2 ≤ d := by omega
  obtain ⟨E, _, μ, _, U, hUk, hU⟩ := exists_univ hd K
  obtain ⟨p₁, hp₁, hb⟩ := base (μ := μ) h2 h3s h3b hd K
  obtain ⟨p₂, hp₂, hst⟩ := step (μ := μ) h1 h2 h3s hd K
  obtain ⟨p₃, hp₃, hR⟩ := h1 hd hd2 (some K)
  obtain ⟨p', hp', hpp, h4, h5, h6⟩ : ∃ p' : ℝ, 0 < p' ∧ p' ≤ p ∧ p' ≤ p₁ ∧ p' ≤ p₂ ∧ p' ≤ p₃ :=
    ⟨min p (min p₁ (min p₂ p₃)), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨Λb, hΛb, hb⟩ := hb hψ hc hq hD hs hs' hDN U hUk hU (p' / 2) (by positivity) (by linarith)
  obtain ⟨Λ₁, hΛ₁, hstart⟩ := start hd ϱ hψ hD hs hs' hUk (base_conv hd hψ hc hq hD hs hs' hDN μ U hUk) hp' hΛb hb
  obtain ⟨Λ, hΛ, k₀, hk⟩ := hst ϱ hψ hc hq hD hs hs' hDN U hUk hU p' Λ₁ hp' h5 hΛ₁ hstart
  obtain ⟨ρ₀, hρ⟩ := exists_support ϱ
  refine ⟨Λ, k₀, hΛ, fun k hkk {Ω} _ P _ W hW => ?_⟩
  have hadm : W.Adm (some (resc k ϱ)) ρ₀ := adm_some W (support_resc ϱ hρ k)
  have hpos := (Mdn.main_a d hd2 ψ s hs P W _ ρ₀ hadm).1
  have hpk : ∀ v : ℝ, 0 ≤ v → W.Pkg (some (resc k ϱ)) ψ (W.med (some (resc k ϱ)) ψ s) D Λ p' v := fun v hv => hU.pkg W (hW.trans hUk.symm) hd2 hadm hv (hk k hkk v hv)
  refine ⟨fun v hv => (hpk v hv).mono (by linarith) le_rfl hpp, convP_of_seq hψ hpos fun v hv => ?_⟩
  exact hR ψ q D s hψ hc (.inr hq) hD hs hs' hDN Λ hΛ P W hW (fun _ => some (resc k ϱ)) (fun _ => ρ₀) v ⟨hv, hv.const_div_atTop _, fun n => ⟨hadm, hpos, fun w hw => (hpk w (by linarith [hw.1, four_le_vk ρ₀])).mono (by linarith) le_rfl h6⟩⟩

/-- **C3, `d ≥ 3`, `q ≤ 0`**, from C1 and B3s -/
theorem main (d : ℕ) [NeZero d] (h1 : Skel.StC1 d) (h3s : Skel.StB3s d) : Skel.StC3a d := main_ch d h1 h3s.c

end AlmostSureLFPP.Pfa
