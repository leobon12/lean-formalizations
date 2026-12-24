import AlmostSureLFPP.SkelC7
import AlmostSureLFPP.BorCore
import AlmostSureLFPP.BorShell
import AlmostSureLFPP.DirGirs

/-!
# Step C11: in the plane the limit is a Borel function of the field

`main_of : StB6b 2 → StMANY 2 → StC11`. The sequence is moved to the canonical space by the law (`dat_of`), there `Dat.canon`; back by the pinned field `Tgt.pin (h ω)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLQGMetric (IsNormalizedLGF)
open LQGMetric (DistC normGFFLaw)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Bor

theorem measurable_pin : Measurable Tgt.pin :=
  LQGMetric.DFGPS.L219.measurable_addConst_of Nzr.measurable_toPlane ((LQGMetric.measurable_circleAvg_left 1 0).comp Nzr.measurable_toPlane).neg

/-- the field world on the canonical space -/
def W0 : World (d := 2) normGFFLaw := .field kk isNormalized_kk

/-- the hypotheses of `Dat` from `Near` and from the bound for the shells -/
theorem dat_of {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} (hψ : 0 < ψ) (hq : IsCh 2 ψ q) (hD : IsLQGMetric ψ q D) {f : ℕ → C(Space 2, ℝ)} (hf : IsDir f) (hb : ∀ i, ∃ B, ∀ x, |f i x| ≤ B)
    {κ : ℕ → Mollifier 2} {a : ℕ → Scale → ℝ} {ρ v : ℕ → ℝ} {Λ p CE Cs c₀ v₀ : ℝ} (hS : W0.Seq (fun n => some (κ n)) ψ a D Λ p ρ v) (hCE : 1 ≤ CE) (hCs : 0 ≤ Cs) (hv₀ : 1 ≤ v₀)
    (hN : Near normGFFLaw ψ CE f (fun g => D (kk g)) fun n => W0.φ (some (κ n)) ψ (a n) (v n))
    (hsh : ∀ n, ∀ R m : ℕ, 2 ≤ m → v₀ * vk (ρ n) + m ≤ v n → normGFFLaw {g | ¬ Prt.Shells (W0.T (some (κ n)) ψ (a n) (v n) g) m R Cs} ≤ ENNReal.ofReal (c₀ * ((R : ℝ) + 1) ^ 2 * rad m)) :
    Dat ψ q D f κ (fun n => dep (v n)) (fun n => a n (dep (v n))) (fun n => max (ρ n) 0) CE Cs where
  pos := hψ
  ch := hq
  lqg := hD
  a0 n := (hS.fam n).nrm _
  ρ0 _ := le_max_right _ _
  supp n := (show tsupport (κ n).1 ⊆ Metric.closedBall 0 (ρ n) from (hS.fam n).adm).trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  small := by
    refine Metric.tendsto_atTop'.2 fun η hη => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Lim.tendsto_rad hS.top hS.rad (half_pos hη))
    refine ⟨N, fun n hn => ?_⟩
    have h1 : 0 ≤ (dep (v n)).1 * (1 + max (ρ n) 0) := mul_nonneg (dep (v n)).2.le (by linarith [le_max_right (ρ n) 0])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h1]
    linarith [hN n hn.le]
  dir := hf
  bdd := hb
  C1 := hCE
  Cs0 := hCs
  near V hV hK := by
    have h1 := hN.near {x | x 0 ∈ V} (hV.preimage (continuous_apply 0)) fun x hx => hK (hx 0)
    refine h1.congr fun n => measure_congr ?_
    filter_upwards [ae_A0 hD (f 0)] with g hg
    refine propext (not_congr ?_)
    change (ewLSC ψ (f 0) (D (kk g)), _) ∈ V ↔ (A0 D (f 0) g, _) ∈ V
    rw [hg.2]; rfl
  sh := ⟨fun R => c₀ * ((R : ℝ) + 1) ^ 2, fun R m hm => by
    filter_upwards [Lim.eventually_mul_vk hS.top hS.rad (by linarith : 0 < 2 * v₀), hS.top.eventually (eventually_ge_atTop (2 * (m : ℝ)))] with n h1 h2
    exact hsh n R m hm (by linarith)⟩

/-- **Step C11** from B6b and MANY; without hypotheses in `BorFull`. -/
theorem main_of (h6 : Skel.StB6b 2) (hM : Skel.StMANY 2) : Skel.StC11 := by
  have : IsProbabilityMeasure normGFFLaw := isProb
  obtain ⟨p₁, hp₁, H1⟩ := Lim.main 2 h6 Shl.main_two le_rfl none
  obtain ⟨p₂, hp₂, H2⟩ := shell_bound hM
  refine ⟨min p₁ p₂, lt_min hp₁ hp₂, fun ψ q D hψ hq hD Λ hΛ => ?_⟩
  obtain ⟨f, hf⟩ := Dir.main_g 2 le_rfl none
  obtain ⟨CE, hCE, H1⟩ := H1 ψ q D hD f hf Λ hΛ
  obtain ⟨Cs, c₀, v₀, hCs, hv₀, H2⟩ := H2 ψ hψ Λ hΛ
  obtain ⟨B, hB⟩ := hf.bdd 0
  have hB' : ∀ x, |f 0 x| ≤ max B 0 := fun x => (hB x).trans (le_max_left _ _)
  have he : 1 ≤ Real.exp (ψ * max B 0) := Real.one_le_exp (mul_nonneg hψ.le (le_max_right _ _))
  refine ⟨Real.exp (ψ * max B 0) * CE * Real.exp (ψ * max B 0), one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le he hCE) he, ?_⟩
  intro Ω _ P _ h hh κ a ρ v hS u hu
  have hS := hS.subseq hu
  have hS0 : W0.Seq (fun n => some (κ (u n))) ψ (fun n => a (u n)) D Λ (min p₁ p₂) (fun n => ρ (u n)) fun n => v (u n) :=
    ⟨hS.top, hS.rad, fun n => ⟨Lim.adm_congr (W := World.field h hh) (W' := W0) rfl (hS.fam n).adm, (hS.fam n).nrm, fun w hw =>
      Lim.pkg_transfer le_rfl hD (W := World.field h hh) (W' := W0) rfl (hS.fam n).adm (by linarith [Skel.four_le_vk (ρ (u n)), hw.1]) ((hS.fam n).pkg w hw)⟩⟩
  have hd := dat_of hψ hq hD hf.dir hf.bdd hS0 hCE hCs hv₀
    (H1 normGFFLaw W0 rfl _ _ _ _ hS0.top hS0.rad fun n => (hS0.fam n).mono (by linarith) le_rfl (min_le_left _ _) le_rfl)
    fun n => H2 q D hD normGFFLaw W0 rfl _ _ _ _ ((hS0.fam n).mono (by linarith) le_rfl (min_le_right _ _) le_rfl)
  obtain ⟨t, ht, Φ, hΦ, hlim⟩ := hd.canon (le_max_right B 0) hB'
  refine ⟨t, fun g => Φ (Tgt.pin g), ht, hΦ.comp measurable_pin, ?_⟩
  rw [← map_pin hh] at hlim
  filter_upwards [ae_of_ae_map (Tgt.pin_normalized hh).1.measurable.aemeasurable hlim, ae_kk_pin hh] with ω h1 h2
  unfold fl at h1
  rw [h2] at h1
  exact h1

end AlmostSureLFPP.Bor
