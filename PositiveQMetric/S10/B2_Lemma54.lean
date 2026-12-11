import PositiveQMetric.S05.B_ConvUnconditional
import PositiveQMetric.S05.Lemma54

/-!
# §5's Lemma 5.4 with the envelope-slack threshold made explicit

Packet PR-SV-10-B2, round 2. §5's Lemma 5.4 (SV-05.13 with SV-05.9; `lemma54_conv_unconditional`,
input-free for the convolution field) states the envelope-slack threshold as `∃ η₀ > 0` after the
slab geometry. In every proof the threshold is the same explicit number
`η₀ = min((1+ξα−ξQ_a)/2, ξε/(8 log 2))/3` (`s10b2Eta0`): it is `δ/3` in
`simultaneous_shell_lower`, with `δ` chosen in `averaged_barrier_cheap_arms`. It does **not** depend
on the slab, the working cube or the shell radii. SV-10.6 needs this: the paper fixes the envelope
slack before the localization radius `δ` of SV-10.4 (text line 2034: "Fix the moment and all
envelope … slacks … Next fix δ").

The five theorems below are §5's proofs verbatim (`S05/ShellSimultaneous.lean`,
`AveragedBarrierEvents.lean`, `Lemma54.lean`, `B_ConvLemma54.lean`, `B_ConvUnconditional.lean`),
renamed with the prefix `s10b2_`, with the existential threshold replaced by `s10b2Eta0` (the
statement change is the only change; the `refine`/`obtain` of the threshold become `intro`/`have`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- The explicit envelope-slack threshold of Lemma 5.4:
`min((1+ξα−ξQ_a)/2, ξε/(8 log 2))/3`. -/
def s10b2Eta0 (xi alpha Qa eps : ℝ) : ℝ :=
  min ((1 + xi * alpha - xi * Qa) / 2) (xi * eps / (8 * Real.log 2)) / 3

theorem s10b2Eta0_pos {xi alpha Qa eps : ℝ} (hxi : 0 < xi) (hβ₀ : 0 < 1 + xi * alpha - xi * Qa)
    (heps : 0 < eps) : 0 < s10b2Eta0 xi alpha Qa eps := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold s10b2Eta0
  have : 0 < min ((1 + xi * alpha - xi * Qa) / 2) (xi * eps / (8 * Real.log 2)) :=
    lt_min (by positivity) (by positivity)
  positivity

set_option maxHeartbeats 1000000 in
/-- §5's `simultaneous_shell_lower` (SV-05.7) with the explicit threshold `δ/3`. -/
theorem s10b2_simultaneous_shell_lower {d : ℕ} (hd : 0 < d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : HigherDimLFPP.WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ n, Measurable (X n))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ)) {B : ℝ}
    (hsplit : FineSplitInput P W X G F B) (hbridge : FiniteCutoffDistanceInput d)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + B)⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M) (hcoarse : CoarseInfimumTailInput P X G (obox (0 : Space d) M))
    {a₁ a₂ κ : ℝ} (ha₁ : 0 ≤ a₁) (hκ : 0 < κ) (hgap : a₁ + κ < a₂ - κ)
    (hA : cbox (0 : Space d) (a₂ - κ) ⊆ obox (0 : Space d) M)
    (H : ℕ → Space d → Ω → ℝ) (Kc : Set (Space d)) {RK : ℝ} (hRK : 0 ≤ RK)
    (hKc : Kc ⊆ cbox (0 : Space d) RK) (Tpoly : ℕ → Space d → Set (Space d))
    (hshellosc : CoarseShellOscillationInput P H G Kc a₂ Tpoly)
    (Qa : ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    ∀ eta : ℝ, 0 < eta → eta ≤ delta / 3 →
      ∃ err : ℕ → ℝ, (∀ m, 0 ≤ err m) ∧ Tendsto err atTop (𝓝 0) ∧ ∀ m n : ℕ, m ≤ n →
        ∃ Gev : Set Ω, MeasurableSet Gev ∧ 1 - err m ≤ P.real Gev ∧
          ∀ ω ∈ Gev, ∀ k : ℕ, m ≤ k → k ≤ n →
            ShellChargeBound (weightedDistanceIn xi (X n ω) univ) Kc a₁ a₂ k
              (fun x => crossingEnvelope (lowCrossingQuantile P X xi p₀ R)
                  (1 - xi * Qa - eta) n *
                Real.exp (-(xi * Qa + delta) * k * Real.log 2) * Real.exp (xi * H k x ω)) ∧
            ∀ x ∈ Kc, ∀ y ∈ Tpoly k x, |H k y ω - H k x ω| ≤ delta * k := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = min (delta / 3) 1 := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβdef]; exact lt_min (by positivity) one_pos
  have hβ1 : β ≤ 1 := by rw [hβdef]; exact min_le_right _ _
  have hβδ : β ≤ delta / 3 := by rw [hβdef]; exact min_le_left _ _
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = min delta (delta * Real.log 2 / (3 * xi)) := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγdef]; exact lt_min hdelta (by positivity)
  have hγδ : γ ≤ delta := by rw [hγdef]; exact min_le_left _ _
  have hγξ : xi * γ ≤ delta * Real.log 2 / 3 := by
    have : γ ≤ delta * Real.log 2 / (3 * xi) := by rw [hγdef]; exact min_le_right _ _
    have h := mul_le_mul_of_nonneg_left this hxi.le
    rwa [show xi * (delta * Real.log 2 / (3 * xi)) = delta * Real.log 2 / 3 by
      field_simp] at h
  intro eta heta0 heta1
  set c := lowCrossingQuantile P X xi p₀ R with hcdef
  have hc : ∀ n, 0 < c n := fun n => lowCrossingQuantile_pos hd P X hX xi hp₀ hp₁ hR n
  set Cenv : ℕ → ℝ := fun n => crossingEnvelope c (1 - xi * Qa - eta) n with hCenv
  have hCpos : ∀ n, 0 < Cenv n := fun n => crossingEnvelope_pos hc _ n
  obtain ⟨CA, hCA, cA, hcA, tA, htA, htail⟩ := crossing_inverse_tail hd P hW X hX G F hsplit
    hbridge hxi hR hp₀ hp₁ htheta hcount hsmall hM hcoarse (0 : Space d) (ρi := a₁ + κ)
    (ρo := a₂ - κ) (by linarith) hgap hA (1 - xi * Qa) eta
  obtain ⟨Cco, cco, hCco, hcco, hEc⟩ := hshellosc γ hγ0
  have hmeshk : ∀ k : ℕ, ∃ σ : ℝ, 0 < σ ∧ ∃ N : ℕ,
      (∀ x ∈ cbox (0 : Space d) RK, ∃ z ∈ boxF (0 : Zd d) N,
        dist x (latPt σ z) ≤ 4 * κ * rscale k / 4) ∧
      (boxF (0 : Zd d) N).card = (2 * N + 1) ^ d ∧
      (N : ℝ) ≤ 2 * Real.sqrt d * RK / (4 * κ * rscale k) + 2 := fun k =>
    exists_finite_arm_mesh hd (by have := rscale_pos k; positivity) hRK
  choose σ hσ Nm hcov hcard hNb using hmeshk
  classical
  set V : ℕ → Finset (Space d) := fun k => (boxF (0 : Zd d) (Nm k)).image (latPt (σ k)) with hV
  set k₁ : ℕ := ⌈tA / (β * Real.log 2)⌉₊ with hk₁
  set Cmesh : ℝ := (Real.sqrt d * RK / κ + 5) ^ d with hCmesh
  have hCmesh0 : 0 ≤ Cmesh := by positivity
  set Cw : ℝ := Cmesh * CA + Cco with hCw
  have hCw0 : 0 ≤ Cw := by positivity
  set cw : ℝ := min (cA * (β * Real.log 2) ^ 2) cco with hcw
  have hcw0 : 0 < cw := lt_min (by positivity) hcco
  set w : ℕ → ℝ := fun k => if k < k₁ then 1 else shellFailureWeight d Cw cw k with hw
  have hw0 : ∀ k, 0 ≤ w k := by
    intro k; simp only [hw]; split_ifs
    · norm_num
    · unfold shellFailureWeight; positivity
  have hwsum : Summable w := summable_cutoff_weight d hCw0 hcw0 k₁
  -- the conclusion at one depth
  let concl : ℕ → ℕ → Ω → Prop := fun k n ω =>
    ShellChargeBound (weightedDistanceIn xi (X n ω) univ) Kc a₁ a₂ k
      (fun x => Cenv n * Real.exp (-(xi * Qa + delta) * k * Real.log 2) *
        Real.exp (xi * H k x ω)) ∧
    ∀ x ∈ Kc, ∀ y ∈ Tpoly k x, |H k y ω - H k x ω| ≤ delta * k
  have hdepth : ∀ k n : ℕ, ∃ E : Set Ω, MeasurableSet E ∧
      (k ≤ n → P.real Eᶜ ≤ w k ∧ ∀ ω ∈ E, concl k n ω) := by
    intro k n
    by_cases hkn : k ≤ n
    swap
    · exact ⟨univ, MeasurableSet.univ, fun h => absurd h hkn⟩
    obtain ⟨hae, hFm, hlaw, -⟩ := hsplit k n hkn
    obtain ⟨Ec, hEcm, hEcP, hEcgood⟩ := hEc k n hkn
    set t : ℝ := β * k * Real.log 2 with ht
    set q : ℝ := Real.exp (-t) * Cenv (n - k) with hq
    set Efine := ⋂ y ∈ V k, {ω | rscale k * q ≤
      acrossDist xi (F k n ω) y ((a₂ - κ) * rscale k) ((a₁ + κ) * rscale k)} with hEfine
    have hEfm : MeasurableSet Efine :=
      Finset.measurableSet_biInter _ fun y _ => measurableSet_le measurable_const
        (measurable_acrossDist (fun ω => (F k n ω).continuous)
          (fun x => (ContinuousMap.measurable_eval x).comp hFm) _ _ _ _)
    set Reg := (toMeasurable P {ω | X n ω ≠ G k n ω + F k n ω})ᶜ with hReg
    have hRegm : MeasurableSet Reg := (measurableSet_toMeasurable _ _).compl
    have hReg0 : P.real Regᶜ = 0 := by
      rw [hReg, compl_compl, measureReal_def, measure_toMeasurable, ae_iff.mp hae]
      rfl
    refine ⟨Efine ∩ Ec ∩ Reg, (hEfm.inter hEcm).inter hRegm, fun _ => ⟨?_, ?_⟩⟩
    · -- failure probability
      by_cases hsmallk : k < k₁
      · simp only [hw, hsmallk, ite_true]
        exact measureReal_le_one
      simp only [hw, hsmallk, ite_false]
      have htk : tA ≤ t := by
        push Not at hsmallk
        have h1 : tA / (β * Real.log 2) ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hsmallk)
        rw [div_le_iff₀ (by positivity)] at h1
        rw [ht]; linarith
      have hbadw : ∀ y ∈ V k, P.real {ω | acrossDist xi (F k n ω) y ((a₂ - κ) * rscale k)
          ((a₁ + κ) * rscale k) < rscale k * q} ≤ CA * Real.exp (-cA * t ^ 2 / Real.log (t + 2)) := by
        intro y _
        have h := fine_crossing_law_at P X (F k n) xi (k := k) (m := n - k) y (a₂ - κ) (a₁ + κ) q
          (hlaw y)
        rw [measureReal_def, h, ← measureReal_def]
        exact htail (n - k) t htk
      have hsub : (Efine ∩ Ec ∩ Reg)ᶜ ⊆ (⋃ y ∈ V k, {ω | acrossDist xi (F k n ω) y
          ((a₂ - κ) * rscale k) ((a₁ + κ) * rscale k) < rscale k * q}) ∪ Ecᶜ ∪ Regᶜ := by
        intro ω hω
        simp only [compl_inter, mem_union, mem_compl_iff] at hω
        rcases hω with (hω | hω) | hω
        · left; left
          simp only [hEfine, mem_iInter, not_forall, mem_ofPred_eq, not_le] at hω
          obtain ⟨y, hy, hlt⟩ := hω
          exact mem_iUnion₂.mpr ⟨y, hy, hlt⟩
        · left; right; exact hω
        · right; exact hω
      have hcardV : ((V k).card : ℝ) ≤ Cmesh * Real.exp ((d : ℝ) * k * Real.log 2) := by
        have h1 : (V k).card ≤ (2 * Nm k + 1) ^ d := (Finset.card_image_le).trans (hcard k).le
        exact (Nat.cast_le.mpr h1).trans (mesh_card_exp hRK hκ (hNb k))
      have hexpt : Real.exp (-cA * t ^ 2 / Real.log (t + 2)) ≤
          Real.exp (-(cA * (β * Real.log 2) ^ 2) * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) := by
        apply Real.exp_le_exp.mpr
        have h := depth_tail_exponent hβ0 hβ1 k
        rw [← ht] at h
        have h2 := mul_le_mul_of_nonneg_left h hcA.le
        rw [neg_mul, neg_div, neg_mul, neg_div, neg_le_neg_iff]
        calc cA * (β * Real.log 2) ^ 2 * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)
            = cA * ((β * Real.log 2) ^ 2 * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) := by ring
          _ ≤ cA * (t ^ 2 / Real.log (t + 2)) := h2
          _ = cA * t ^ 2 / Real.log (t + 2) := by ring
      have hk2 : 0 ≤ (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2) := by
        have : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by
          have := Nat.cast_nonneg (α := ℝ) k; linarith)
        positivity
      have hdk : 0 ≤ (d : ℝ) * k * Real.log 2 := by positivity
      calc P.real (Efine ∩ Ec ∩ Reg)ᶜ
          ≤ P.real ((⋃ y ∈ V k, {ω | acrossDist xi (F k n ω) y
              ((a₂ - κ) * rscale k) ((a₁ + κ) * rscale k) < rscale k * q}) ∪ Ecᶜ ∪ Regᶜ) :=
            measureReal_mono hsub
        _ ≤ P.real (⋃ y ∈ V k, {ω | acrossDist xi (F k n ω) y
              ((a₂ - κ) * rscale k) ((a₁ + κ) * rscale k) < rscale k * q}) + P.real Ecᶜ +
              P.real Regᶜ :=
            (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
        _ ≤ ∑ y ∈ V k, CA * Real.exp (-cA * t ^ 2 / Real.log (t + 2)) +
              Cco * Real.exp (-cco * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) + 0 := by
            rw [hReg0]
            gcongr
            exact (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum hbadw)
        _ = (V k).card * (CA * Real.exp (-cA * t ^ 2 / Real.log (t + 2))) +
              Cco * Real.exp (-cco * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul, add_zero]
        _ ≤ Cmesh * Real.exp ((d : ℝ) * k * Real.log 2) *
              (CA * Real.exp (-(cA * (β * Real.log 2) ^ 2) * (k : ℝ) ^ 2 /
                Real.log ((k : ℝ) + 2))) +
              Cco * Real.exp (-cco * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) := by
            gcongr
        _ ≤ shellFailureWeight d Cw cw k := by
            unfold shellFailureWeight
            have e1 : Cmesh * Real.exp ((d : ℝ) * k * Real.log 2) *
                (CA * Real.exp (-(cA * (β * Real.log 2) ^ 2) * (k : ℝ) ^ 2 /
                  Real.log ((k : ℝ) + 2))) ≤
                Cmesh * CA * Real.exp ((d : ℝ) * k * Real.log 2 -
                  cw * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) := by
              rw [show Cmesh * Real.exp ((d : ℝ) * k * Real.log 2) *
                  (CA * Real.exp (-(cA * (β * Real.log 2) ^ 2) * (k : ℝ) ^ 2 /
                    Real.log ((k : ℝ) + 2))) =
                  Cmesh * CA * Real.exp ((d : ℝ) * k * Real.log 2 +
                    -(cA * (β * Real.log 2) ^ 2) * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) by
                  rw [Real.exp_add]; ring]
              apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
              have : cw ≤ cA * (β * Real.log 2) ^ 2 := min_le_left _ _
              have h3 := mul_le_mul_of_nonneg_right this hk2
              rw [neg_mul, neg_div, ← sub_eq_add_neg, mul_div_assoc, mul_div_assoc]
              linarith
            have e2 : Cco * Real.exp (-cco * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) ≤
                Cco * Real.exp ((d : ℝ) * k * Real.log 2 -
                  cw * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) := by
              apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hCco.le
              have : cw ≤ cco := min_le_right _ _
              have h3 := mul_le_mul_of_nonneg_right this hk2
              rw [neg_mul, neg_div, mul_div_assoc, mul_div_assoc]
              linarith
            rw [hCw]
            linarith
    · -- pathwise conclusions
      rintro ω ⟨⟨hωf, hωc⟩, hωr⟩
      have hsplitω : X n ω = G k n ω + F k n ω := by
        by_contra hne
        exact hωr (subset_toMeasurable P _ hne)
      have hmesh' : ∀ x ∈ Kc, ∃ y ∈ (V k : Set (Space d)), ∀ i, |x i - y i| ≤ κ * rscale k := by
        intro x hx
        obtain ⟨z, hz, hdist⟩ := hcov k x (hKc hx)
        refine ⟨latPt (σ k) z, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz), fun i => ?_⟩
        have h1 := HigherDimLFPP.DGZ.abs_apply_le_norm (x - latPt (σ k) z) i
        rw [PiLp.sub_apply, ← dist_eq_norm] at h1
        linarith
      have hfine' : ∀ y ∈ (V k : Set (Space d)), rscale k * q ≤
          acrossDist xi (F k n ω) y ((a₂ - κ) * rscale k) ((a₁ + κ) * rscale k) := by
        intro y hy
        simp only [hEfine, mem_iInter, mem_ofPred_eq] at hωf
        exact hωf y (Finset.mem_coe.mp hy)
      have hgood := hEcgood ω hωc
      have hcb := shellChargeBound_of_mesh hbridge hxi.le (X n ω) (G k n ω) (F k n ω) hsplitω
        Kc (V k : Set (Space d)) hgap hmesh' hfine' (fun x => H k x ω - γ * k)
        (fun x hx y hy => (hgood x hx).1 y hy)
      refine ⟨hcb.mono fun x hx => ?_, fun x hx y hy => ((hgood x hx).2 y hy).trans
        (mul_le_mul_of_nonneg_right hγδ (Nat.cast_nonneg k))⟩
      -- the charge comparison
      have hratio : Cenv n * Real.exp ((1 - xi * Qa - eta) * k * Real.log 2) ≤ Cenv (n - k) := by
        have h := lowerEnvelope_ratio hc (1 - xi * Qa) eta hkn
        rwa [le_div_iff₀ (hCpos n), mul_comm] at h
      rw [hq, rscale_eq_exp]
      calc Cenv n * Real.exp (-(xi * Qa + delta) * k * Real.log 2) * Real.exp (xi * H k x ω)
          ≤ Cenv n * Real.exp (-(k : ℝ) * Real.log 2 + -t + (1 - xi * Qa - eta) * k * Real.log 2 +
              xi * (H k x ω - γ * k)) := by
            rw [mul_assoc, ← Real.exp_add]
            apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (hCpos n).le
            rw [ht]
            have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            have h1 : eta * k * Real.log 2 ≤ delta / 3 * k * Real.log 2 := by
              have := mul_le_mul_of_nonneg_right heta1 hk0
              nlinarith
            have h2 : β * k * Real.log 2 ≤ delta / 3 * k * Real.log 2 := by
              have := mul_le_mul_of_nonneg_right hβδ hk0
              nlinarith
            have h3 : xi * γ * k ≤ delta * Real.log 2 / 3 * k :=
              mul_le_mul_of_nonneg_right hγξ hk0
            nlinarith
        _ = Real.exp (-(k : ℝ) * Real.log 2) * Real.exp (-t) *
              (Cenv n * Real.exp ((1 - xi * Qa - eta) * k * Real.log 2)) *
              Real.exp (xi * (H k x ω - γ * k)) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
        _ ≤ Real.exp (-(k : ℝ) * Real.log 2) * Real.exp (-t) * Cenv (n - k) *
              Real.exp (xi * (H k x ω - γ * k)) := by
            gcongr
        _ = Real.exp (-(k : ℝ) * Real.log 2) * (Real.exp (-t) * Cenv (n - k)) *
              Real.exp (xi * (H k x ω - γ * k)) := by ring
  choose E hEm hEgood using hdepth
  obtain ⟨err, herr0, herr, hprob⟩ := uniform_depth_event_probability P E hEm w hw0 hwsum
    (fun k n hkn => (hEgood k n hkn).1)
  refine ⟨err, herr0, herr, fun m n hmn => ⟨finiteDepthEvent E m n,
    measurableSet_finiteDepthEvent hEm m n, (hprob m n hmn).1, fun ω hω k hmk hkn => ?_⟩⟩
  exact (hEgood k n hkn).2 ω ((hprob m n hmn).2 ω hω k hmk hkn)

theorem s10b2_averaged_barrier_cheap_arms {d : ℕ} (hd : 0 < d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : HigherDimLFPP.WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ n, Measurable (X n))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ)) {B : ℝ}
    (hsplit : FineSplitInput P W X G F B) (hbridge : FiniteCutoffDistanceInput d)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + B)⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M) (hcoarse : CoarseInfimumTailInput P X G (obox (0 : Space d) M))
    {a₁ a₂ κ : ℝ} (ha₁ : 0 ≤ a₁) (hκ : 0 < κ) (hgap : a₁ + κ < a₂ - κ)
    (hA : cbox (0 : Space d) (a₂ - κ) ⊆ obox (0 : Space d) M)
    (H : ℕ → Space d → Ω → ℝ) (hHc : ∀ k ω, Continuous (fun x => H k x ω))
    (Kc : Set (Space d)) {RK : ℝ} (hRK : 0 ≤ RK)
    (hKc : Kc ⊆ cbox (0 : Space d) RK) (Tpoly : ℕ → Space d → Set (Space d))
    (hshellosc : CoarseShellOscillationInput P H G Kc a₂ Tpoly)
    {mesh : ℕ → Finset (Space d)} {T : ℕ → Space d → Set (Space d)} {C0 : ℕ}
    (hcell : CellOscillationTailInput P H mesh T C0) {Cm : ℝ}
    (hmesh : ∀ m : ℕ, ((mesh m).card : ℝ) ≤ Cm * (2 : ℝ) ^ (d * m))
    {cI bI : ℝ} (hcI : 0 < cI) (hC0 : a₂ * rscale C0 < bI)
    {Qa alpha eps : ℝ} (halpha : 0 ≤ alpha) (hβ₀ : 0 < 1 + xi * alpha - xi * Qa)
    (heps : 0 < eps) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ zeta : ℝ, 0 < zeta ∧ ∀ L : ℝ, 0 ≤ L →
      ∀ eta : ℝ, 0 < eta → eta ≤ s10b2Eta0 xi alpha Qa eps → ∀ pe : ℝ, 0 < pe → ∃ Mm : ℕ, ∀ m : ℕ, Mm ≤ m →
        ∀ n : ℕ, m ≤ n → ∃ E : Set Ω, MeasurableSet E ∧ 1 - pe ≤ P.real E ∧
          ∀ ω ∈ E, ∀ z ∈ mesh m, ∀ (Pp : ℝ → Space d) (a b : ℝ),
            ContinuousOn Pp (Icc a b) → MapsTo Pp (Icc a b) Kc → MapsTo Pp (Icc a b) (T m z) →
            HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (X n ω) univ) Pp a b ≠ ⊤ →
            (HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (X n ω) univ) Pp a b).toReal ≤
              L * crossingEnvelope (lowCrossingQuantile P X xi p₀ R) (1 - xi * Qa - eta) n *
                Real.exp (-(xi * Qa) * m * Real.log 2 + xi * H m z ω) * Real.exp (zeta * m) →
            ∀ (i : Fin d) (t₀ t₁ : ℝ), cI * rscale m ≤ t₁ - t₀ →
              (∃ τ ∈ Icc a b, Pp τ i ≤ t₀ - bI * rscale m) →
              (∃ τ ∈ Icc a b, t₁ + bI * rscale m ≤ Pp τ i) →
              ∀ s : ℝ → Space d, AEMeasurable s (volume.restrict (Icc t₀ t₁)) →
                (∀ t ∈ Icc t₀ t₁, s t ∈ Pp '' Icc a b ∧ s t i = t) →
                (∫ t in Icc t₀ t₁, barrier alpha m n (fun k x => H k x ω) z (s t)) /
                  (t₁ - t₀) ≤ eps * m := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set beta0 := 1 + xi * alpha - xi * Qa with hbeta0
  set delta := min (beta0 / 2) (xi * eps / (8 * Real.log 2)) with hdelta
  have hdelta0 : 0 < delta := lt_min (by positivity) (by positivity)
  have hdβ : delta < beta0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδlog : delta * Real.log 2 ≤ xi * eps / 8 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (beta0 / 2) (xi * eps / (8 * Real.log 2)))
      hlog2.le
    rwa [show xi * eps / (8 * Real.log 2) * Real.log 2 = xi * eps / 8 by field_simp] at this
  set zeta := xi * eps / 8 with hzeta
  have hzeta0 : 0 < zeta := by positivity
  have hshell := s10b2_simultaneous_shell_lower hd P hW X hX G F hsplit hbridge hxi
    hR hp₀ hp₁ htheta hcount hsmall hM hcoarse ha₁ hκ hgap hA H Kc hRK hKc Tpoly hshellosc Qa
    hdelta0
  refine ⟨delta, hdelta0, zeta, hzeta0, fun L hL eta heta heta1 pe hpe => ?_⟩
  obtain ⟨err, -, herr, hevent⟩ := hshell eta heta heta1
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (herr.eventually_le_const (show 0 < pe / 2 by positivity))
  obtain ⟨M₂, hM₂⟩ := initial_barrier_scales_sublinear hcell hmesh (show 0 < eps / 4 by positivity)
    (pe / 2) (by positivity)
  set Ncol : ℕ := ⌈2 * a₂⌉₊ + 2
  obtain ⟨M₃, hM₃⟩ := averaged_barrier_slack_le (AL := cheapArmConst Ncol cI L beta0 delta)
    hxi heps hδlog (le_refl zeta)
  refine ⟨max (max M₁ M₂) M₃, fun m hm n hmn => ?_⟩
  have hm1 : M₁ ≤ m := le_trans (le_max_left _ _) (le_of_max_le_left hm)
  have hm2 : M₂ ≤ m := le_trans (le_max_right _ _) (le_of_max_le_left hm)
  have hm3 : M₃ ≤ m := le_of_max_le_right hm
  obtain ⟨Gev, hGm, hGP, hGgood⟩ := hevent m n hmn
  obtain ⟨Ei, hEim, hEiP, hEigood⟩ := hM₂ m hm2
  refine ⟨Gev ∩ Ei, hGm.inter hEim, ?_, ?_⟩
  · have h1 := hM₁ m hm1
    have hc : (Gev ∩ Ei)ᶜ = Gevᶜ ∪ Eiᶜ := compl_inter _ _
    have hle : P.real (Gev ∩ Ei)ᶜ ≤ P.real Gevᶜ + P.real Eiᶜ := hc ▸ measureReal_union_le _ _
    rw [probReal_compl_eq_one_sub (hGm.inter hEim), probReal_compl_eq_one_sub hGm,
      probReal_compl_eq_one_sub hEim] at hle
    linarith
  · rintro ω ⟨hωG, hωI⟩ z hz Pp a b hPp hPK hPT hfin hcheap i t₀ t₁ hI hbuf₁ hbuf₂ s hsm hs
    have hCn := crossingEnvelope_pos
      (fun n => lowCrossingQuantile_pos hd P X hX xi hp₀ hp₁ hR n) (1 - xi * Qa - eta) n
    have hbuf : ∀ j : ℕ, C0 ≤ j → a₂ * rscale (m + j) < bI * rscale m := by
      intro j hj
      have hmj : rscale (m + j) = rscale m * rscale j := by
        simp only [rscale, pow_add]
      have hj' : rscale j ≤ rscale C0 := rscale_antitone hj
      rw [hmj]
      have := rscale_pos m
      have hpos : 0 < a₂ := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hj' hpos.le]
    have hbound := averaged_barrier_arm_bound (weightedDistanceIn xi (X n ω) univ) Kc hPp hPK
      hfin i hcI hI hbuf₁ hbuf₂ s hsm hs ha₁ (by linarith) hbuf (fun k x => H k x ω)
      (fun k => hHc k ω) z hxi halpha hCn hL hzeta0.le hdelta0.le heps.le hdβ
      (fun j (_ : C0 ≤ j) (hjn : j ≤ n - m) =>
        (hGgood ω hωG (m + j) (Nat.le_add_right m j) (by omega)).1)
      (fun x hx j hj => (hEigood ω hωI z hz x (hPT.image_subset hx) j hj).trans
        (le_of_eq (by ring)))
      (by simpa only [mul_assoc] using hcheap)
    exact hbound.trans (hM₃ m hm3)

theorem s10b2_lemma54_cheap_arms_averaged_barrier {d : ℕ} (hd : 0 < d) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : HigherDimLFPP.WN d → Ω → ℝ} (hW : IsWhiteNoise P W)
    -- the chosen cutoff model, defining `D_n` and `C_n`
    (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ n, Measurable (X n))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ)) {B : ℝ}
    (hsplit : FineSplitInput P W X G F B) (hbridge : FiniteCutoffDistanceInput d)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + B)⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M) (hcoarse : CoarseInfimumTailInput P X G (obox (0 : Space d) M))
    {a₁ a₂ κ : ℝ} (ha₁ : 0 ≤ a₁) (hκ : 0 < κ) (hgap : a₁ + κ < a₂ - κ)
    (hA : cbox (0 : Space d) (a₂ - κ) ⊆ obox (0 : Space d) M)
    -- the sharp model of SV-05.9
    (Xsh : ℕ → Ω → C(Space d, ℝ)) (hXsh : ∀ n, Measurable (Xsh n))
    (Gsh Fsh : ℕ → ℕ → Ω → C(Space d, ℝ)) {Bsh : ℝ}
    (hsplitsh : FineSplitInput P W Xsh Gsh Fsh Bsh)
    (hsmallsh : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + Bsh)⌉₊ + 1) ^ d))
    {Msh : ℕ} (hMsh : 1 ≤ Msh)
    (hcoarsesh : CoarseInfimumTailInput P Xsh Gsh (obox (0 : Space d) Msh))
    {Qa : ℝ} (hrate : AnnularQuantileRateInput (lowCrossingQuantile P Xsh xi p₀ R) (1 - xi * Qa))
    (H : ℕ → Space d → Ω → ℝ) (hHX : ∀ m ω x, Xsh m ω x = H m x ω)
    (hHc : ∀ k ω, Continuous (fun x => H k x ω))
    {RW : ℝ} (hRW : 0 ≤ RW) {aT : ℝ} (Tsh : ℕ → Space d → Set (Space d))
    (hoscsh : CoarseShellOscillationInput P H Gsh (cbox (0 : Space d) RW) aT Tsh)
    (hTsh : ∀ k, ∀ x ∈ cbox (0 : Space d) RW, Metric.ball x (3 * rscale k) ⊆ Tsh k x)
    (i₀ : Fin d) {a b : ℝ} (hab : a < b)
    (hboxsh : cbox (0 : Space d) (RW + (b - a) / 2) ⊆ obox (0 : Space d) Msh)
    -- the shell oscillation for the chosen model, and the initial-scale cells
    (Tpoly : ℕ → Space d → Set (Space d))
    (hshellosc : CoarseShellOscillationInput P H G (cbox (0 : Space d) RW) a₂ Tpoly)
    {C0 : ℕ} (hcell : CellOscillationTailAllInput P H (cbox (0 : Space d) (RW + 1)) 2 C0)
    (hC0 : a₂ * rscale C0 < 1 / (100 * (d : ℝ)))
    {alpha eps : ℝ} (halpha : 0 ≤ alpha) (hβ₀ : 0 < 1 + xi * alpha - xi * Qa)
    (heps : 0 < eps) :
    ∃ Cmesh : ℝ, 0 < Cmesh ∧ ∃ σ : ℕ → ℝ, ∃ N : ℕ → ℕ,
      (∀ m, 0 < σ m ∧ ((boxF (0 : Zd d) (N m)).card : ℝ) ≤ Cmesh * (2 : ℝ) ^ (d * m)) ∧
      ∃ delta : ℝ, 0 < delta ∧ ∃ zeta : ℝ, 0 < zeta ∧ ∀ L : ℝ, 0 < L →
      ∀ eta : ℝ, 0 < eta → eta ≤ s10b2Eta0 xi alpha Qa eps → ∀ pe : ℝ, 0 < pe → ∃ Mm : ℕ, ∀ m : ℕ, Mm ≤ m →
        ∀ n : ℕ, m ≤ n → ∃ E : Set Ω, MeasurableSet E ∧ 1 - pe ≤ P.real E ∧
          ∀ ω ∈ E, ∀ (Pp : ℝ → Space d) (s t : ℝ), s ≤ t → ContinuousOn Pp (Icc s t) →
            MapsTo Pp (Icc s t) (cbox (0 : Space d) RW) → Pp s i₀ ≤ a → b ≤ Pp t i₀ →
            HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (X n ω) univ) Pp s t ≤
              ENNReal.ofReal (L * crossingEnvelope (lowCrossingQuantile P X xi p₀ R)
                (1 - xi * Qa - eta) n) →
            ∃ u v : ℝ, s ≤ u ∧ u < v ∧ v ≤ t ∧
              ∃ S : FiniteExitDecomposition Pp u v (rscale m),
                ∃ k < S.count, ∃ z ∈ boxF (0 : Zd d) (N m), SlabArmDataAt S (σ m) k z ∧
                  HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (X n ω) univ) Pp
                      (S.time k) (S.time (k + 1)) ≤
                    ENNReal.ofReal (L * crossingEnvelope (lowCrossingQuantile P X xi p₀ R)
                        (1 - xi * Qa - eta) n *
                      Real.exp (-(xi * Qa) * m * Real.log 2 + xi * H m (latPt (σ m) z) ω) *
                      Real.exp (zeta * m)) ∧
                  ∀ (j : Fin d) (g : ℤ),
                    min (Pp (S.time k) j) (Pp (S.time (k + 1)) j) + rscale m / (100 * (d : ℝ)) ≤
                        (g : ℝ) * (rscale m / (100 * (d : ℝ))) →
                    ((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ))) ≤
                        max (Pp (S.time k) j) (Pp (S.time (k + 1)) j) - rscale m / (100 * (d : ℝ)) →
                    ∀ sec : ℝ → Space d, AEMeasurable sec (volume.restrict (Icc
                        ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
                        (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))))) →
                      (∀ τ ∈ Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
                          (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))),
                        sec τ ∈ Pp '' Icc (S.time k) (S.time (k + 1)) ∧ sec τ j = τ) →
                      (∫ τ in Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
                          (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))),
                          barrier alpha m n (fun k x => H k x ω) (latPt (σ m) z) (sec τ)) /
                        (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ))) -
                          (g : ℝ) * (rscale m / (100 * (d : ℝ)))) ≤ eps * m := by
  classical
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  -- SV-05.9: the predetermined meshes
  obtain ⟨Cmesh, hCmesh, σ, N, hmeshp, h9⟩ := weighted_short_arms hd P hW Xsh hXsh Gsh Fsh
    hsplitsh hbridge hxi hR hp₀ hp₁ htheta hcount hsmallsh hMsh hcoarsesh hrate H hHX hRW Tsh
    hoscsh hTsh i₀ hab hboxsh
  -- the target mesh of SV-05.12: centers near the working cube
  set mesh : ℕ → Finset (Space d) := fun m =>
    ((boxF (0 : Zd d) (N m)).image (latPt (σ m))).filter (· ∈ cbox (0 : Space d) (RW + 1))
    with hmeshdef
  have hmeshK : ∀ m, ∀ z ∈ mesh m, z ∈ cbox (0 : Space d) (RW + 1) := fun m z hz =>
    (Finset.mem_filter.mp hz).2
  have hmeshcard : ∀ m : ℕ, ((mesh m).card : ℝ) ≤ Cmesh * (2 : ℝ) ^ (d * m) := by
    intro m
    have h1 : (mesh m).card ≤ (boxF (0 : Zd d) (N m)).card :=
      (Finset.card_filter_le _ _).trans Finset.card_image_le
    exact (Nat.cast_le.mpr h1).trans ((hmeshp m).2.trans (le_of_eq (by rw [rscale_inv_pow])))
  have hcell' := cellOscillationTail_of_all hcell mesh hmeshK
  -- SV-05.13
  have hcI : (0 : ℝ) < 1 / (100 * (d : ℝ)) := by positivity
  obtain ⟨delta, hdelta, zeta, hzeta, h13⟩ := s10b2_averaged_barrier_cheap_arms hd P hW X hX
    G F hsplit hbridge hxi hR hp₀ hp₁ htheta hcount hsmall hM hcoarse ha₁ hκ hgap hA H hHc
    (cbox (0 : Space d) RW) hRW subset_rfl Tpoly hshellosc hcell' hmeshcard hcI hC0
    halpha hβ₀ heps
  refine ⟨Cmesh, hCmesh, σ, N, fun m => ⟨(hmeshp m).1, (hmeshp m).2.trans
    (le_of_eq (by rw [rscale_inv_pow]))⟩, delta, hdelta, zeta, hzeta,
    fun L hL eta heta heta1 pe hpe => ?_⟩
  obtain ⟨M13, hM13⟩ := h13 L hL.le eta heta heta1 (pe / 2) (by positivity)
  obtain ⟨M9, hM9⟩ := h9 L hL zeta hzeta (pe / 2) (by positivity)
  refine ⟨max M13 M9, fun m hm n hmn => ?_⟩
  obtain ⟨E13, hE13m, hE13P, hE13⟩ := hM13 m (le_of_max_le_left hm) n hmn
  obtain ⟨E9, hE9m, hE9P, hE9⟩ := hM9 m (le_of_max_le_right hm)
  refine ⟨E13 ∩ E9, hE13m.inter hE9m, ?_, ?_⟩
  · have hc : (E13 ∩ E9)ᶜ = E13ᶜ ∪ E9ᶜ := compl_inter _ _
    have hle : P.real (E13 ∩ E9)ᶜ ≤ P.real E13ᶜ + P.real E9ᶜ := hc ▸ measureReal_union_le _ _
    rw [probReal_compl_eq_one_sub (hE13m.inter hE9m), probReal_compl_eq_one_sub hE13m,
      probReal_compl_eq_one_sub hE9m] at hle
    linarith
  · rintro ω ⟨hω13, hω9⟩ Pp s t hst hPp hbox hstart hstop hcost
    set Cn := crossingEnvelope (lowCrossingQuantile P X xi p₀ R) (1 - xi * Qa - eta) n
    have hCn : 0 < Cn := crossingEnvelope_pos
      (fun n => lowCrossingQuantile_pos hd P X hX xi hp₀ hp₁ hR n) _ n
    obtain ⟨u, v, hsu, huv, hvt, S, k, hk, z, hz, hdata, hlen⟩ :=
      hE9 ω hω9 (weightedDistanceIn xi (X n ω) univ) Cn hCn.le Pp s t hst hPp hbox hstart
        hstop hcost
    refine ⟨u, v, hsu, huv, hvt, S, k, hk, z, hz, hdata, hlen, ?_⟩
    intro j g hg₁ hg₂ sec hsecm hsec
    set h := rscale m / (100 * (d : ℝ)) with hh
    have hhpos : 0 < h := div_pos (rscale_pos m) (by positivity)
    set ta := S.time k
    set tb := S.time (k + 1)
    have hab' : ta ≤ tb := (S.completed k hk).1.le
    have hsub : Icc ta tb ⊆ Icc s t :=
      Icc_subset_Icc (hsu.trans (S.time_mem k).1) ((S.time_mem (k + 1)).2.trans hvt)
    have hzK : latPt (σ m) z ∈ mesh m := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hz, fun l => ?_⟩
      have hd1 := hdata.1
      have hc := HigherDimLFPP.DGZ.abs_apply_le_norm (Pp ta - latPt (σ m) z) l
      rw [PiLp.sub_apply, ← dist_eq_norm] at hc
      have hPa := hbox (hsub ⟨le_rfl, hab'⟩) l
      have hr1 : rscale m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      simp only [PiLp.zero_apply, sub_zero] at hPa ⊢
      have := abs_sub_abs_le_abs_sub (latPt (σ m) z l) (Pp ta l)
      rw [abs_sub_comm] at hc
      linarith
    have hfinite : HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (X n ω) univ) Pp
        ta tb ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlen
    have hcheap := ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (mul_nonneg (mul_nonneg hL.le hCn.le) (Real.exp_pos _).le) (Real.exp_pos _).le) hlen
    -- the two coordinate buffers from the grid interval
    have hbuf₁ : ∃ τ ∈ Icc ta tb, Pp τ j ≤ (g : ℝ) * h - 1 / (100 * (d : ℝ)) * rscale m := by
      have e : 1 / (100 * (d : ℝ)) * rscale m = h := by rw [hh]; ring
      rw [e]
      rcases le_total (Pp ta j) (Pp tb j) with hle | hle
      · exact ⟨ta, ⟨le_rfl, hab'⟩, by rw [min_eq_left hle] at hg₁; linarith⟩
      · exact ⟨tb, ⟨hab', le_rfl⟩, by rw [min_eq_right hle] at hg₁; linarith⟩
    have hbuf₂ : ∃ τ ∈ Icc ta tb, ((g : ℝ) + 1) * h + 1 / (100 * (d : ℝ)) * rscale m ≤ Pp τ j := by
      have e : 1 / (100 * (d : ℝ)) * rscale m = h := by rw [hh]; ring
      rw [e]
      rcases le_total (Pp ta j) (Pp tb j) with hle | hle
      · exact ⟨tb, ⟨hab', le_rfl⟩, by rw [max_eq_right hle] at hg₂; linarith⟩
      · exact ⟨ta, ⟨le_rfl, hab'⟩, by rw [max_eq_left hle] at hg₂; linarith⟩
    exact hE13 ω hω13 (latPt (σ m) z) hzK Pp ta tb (hPp.mono hsub) (hbox.mono_left hsub)
      (by
        have hmaps := hdata.2.1
        intro τ hτ
        have := hmaps hτ
        simpa [Metric.mem_ball] using this)
      hfinite hcheap j ((g : ℝ) * h) (((g : ℝ) + 1) * h)
      (le_of_eq (by rw [hh]; ring)) hbuf₁ hbuf₂ sec hsecm hsec

section Conv

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

theorem s10b2_lemma54_conv [NeZero d] (hd : 3 ≤ d) (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {R_K : ℝ} (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) {Rρ : ℝ}
    (hsplit : FineSplitInput P W (convField ρ Fd)
      (convCoarse ρ (fun m : ℕ => Hs (m : ℝ≥0)) fun k => hH (k : ℝ≥0))
      (convFine ρ Fd (fun m : ℕ => Hs (m : ℝ≥0)) fun k => hH (k : ℝ≥0)) (R_K + Rρ))
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + (R_K + Rρ))⌉₊ + 1) ^ d))
    (hsmallsh : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + R_K)⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M) (hfull : FullInfimumTailInput P (convField ρ Fd) (obox (0 : Space d) M))
    {a₁ a₂ κ : ℝ} (ha₁ : 0 ≤ a₁) (hκ : 0 < κ) (hgap : a₁ + κ < a₂ - κ)
    (hA : cbox (0 : Space d) (a₂ - κ) ⊆ obox (0 : Space d) M)
    {RW : ℝ} (hRW : 0 ≤ RW) (i₀ : Fin d) {a b : ℝ} (hab : a < b)
    (hboxsh : cbox (0 : Space d) (RW + (b - a) / 2) ⊆ obox (0 : Space d) M)
    {C0 : ℕ} (hC0 : a₂ * rscale C0 < 1 / (100 * (d : ℝ)))
    {alpha eps : ℝ} (halpha : 0 ≤ alpha) (hβ₀ : 0 < 1 + xi * alpha - xi * annularQ K xi)
    (heps : 0 < eps) :
    ∃ Cmesh : ℝ, 0 < Cmesh ∧ ∃ σ : ℕ → ℝ, ∃ N : ℕ → ℕ,
      (∀ m, 0 < σ m ∧ ((boxF (0 : Zd d) (N m)).card : ℝ) ≤ Cmesh * (2 : ℝ) ^ (d * m)) ∧
      ∃ delta : ℝ, 0 < delta ∧ ∃ zeta : ℝ, 0 < zeta ∧ ∀ L : ℝ, 0 < L →
      ∀ eta : ℝ, 0 < eta → eta ≤ s10b2Eta0 xi alpha (annularQ K xi) eps → ∀ pe : ℝ, 0 < pe → ∃ Mm : ℕ, ∀ m : ℕ, Mm ≤ m →
        ∀ n : ℕ, m ≤ n → ∃ E : Set Ω, MeasurableSet E ∧ 1 - pe ≤ P.real E ∧
          ∀ ω ∈ E, ∀ (Pp : ℝ → Space d) (s t : ℝ), s ≤ t → ContinuousOn Pp (Icc s t) →
            MapsTo Pp (Icc s t) (cbox (0 : Space d) RW) → Pp s i₀ ≤ a → b ≤ Pp t i₀ →
            HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (convField ρ Fd n ω) univ)
                Pp s t ≤
              ENNReal.ofReal (L * crossingEnvelope (lowCrossingQuantile P (convField ρ Fd) xi p₀ R)
                (1 - xi * annularQ K xi - eta) n) →
            ∃ u v : ℝ, s ≤ u ∧ u < v ∧ v ≤ t ∧
              ∃ S : FiniteExitDecomposition Pp u v (rscale m),
                ∃ k < S.count, ∃ z ∈ boxF (0 : Zd d) (N m), SlabArmDataAt S (σ m) k z ∧
                  HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (convField ρ Fd n ω) univ)
                      Pp (S.time k) (S.time (k + 1)) ≤
                    ENNReal.ofReal (L * crossingEnvelope
                        (lowCrossingQuantile P (convField ρ Fd) xi p₀ R)
                        (1 - xi * annularQ K xi - eta) n *
                      Real.exp (-(xi * annularQ K xi) * m * Real.log 2 +
                        xi * sharpX hH m ω (latPt (σ m) z)) *
                      Real.exp (zeta * m)) ∧
                  ∀ (j : Fin d) (g : ℤ),
                    min (Pp (S.time k) j) (Pp (S.time (k + 1)) j) + rscale m / (100 * (d : ℝ)) ≤
                        (g : ℝ) * (rscale m / (100 * (d : ℝ))) →
                    ((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ))) ≤
                        max (Pp (S.time k) j) (Pp (S.time (k + 1)) j) - rscale m / (100 * (d : ℝ)) →
                    ∀ sec : ℝ → Space d, AEMeasurable sec (volume.restrict (Icc
                        ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
                        (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))))) →
                      (∀ τ ∈ Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
                          (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))),
                        sec τ ∈ Pp '' Icc (S.time k) (S.time (k + 1)) ∧ sec τ j = τ) →
                      (∫ τ in Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
                          (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))),
                          barrier alpha m n (fun k x => sharpX hH k ω x) (latPt (σ m) z)
                            (sec τ)) /
                        (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ))) -
                          (g : ℝ) * (rscale m / (100 * (d : ℝ)))) ≤ eps * m  := by
  have hd0 : 0 < d := by omega
  have hHk : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) ((fun m : ℕ => Hs (m : ℝ≥0)) k) :=
    fun k => hH (k : ℝ≥0)
  -- the convolution model
  have hXm : ∀ n, Measurable (convField ρ Fd n) := fun n =>
    (measurable_mollifiedField ρ _).comp hF.measurable
  obtain ⟨K₁, hK₁, hG₁⟩ := convCoarse_infimum_tail hW K ρ _ hHk (obox (0 : Space d) M)
    (B_isBounded_obox 0 M)
  obtain ⟨K₂, hK₂, hX₂⟩ := hfull
  have hcoarse := coarseInfimumTail_of_parts (G := convCoarse ρ _ hHk) hK₁ hK₂ hG₁ hX₂
  have hshellosc := coarseShellOscillation_conv hW K ρ _ hHk (cbox (0 : Space d) RW) hRW
    (subset_refl _) (a := a₂) (by linarith) (by norm_num : (0 : ℝ) ≤ 3) (le_refl (0 : ℝ))
    (fun k x => cbox x (3 * rscale k))
    fun k x => by simp only [Real.rpow_zero, mul_one]; exact subset_refl _
  -- the sharp model of SV-05.9
  have hsplitsh := Bridges.FineSplitInput_holds_sharp hW K hH hK
  have hcoarsesh := coarseInfimumTail_sharp hW K (sharpX hH) (sharpX_isSharpVersion hH) _
    (B_isBounded_obox (0 : Space d) M)
  have hosc3 := coarseShellOscillation_sharp hW K (sharpX hH) (sharpX_isSharpVersion hH)
    (cbox (0 : Space d) RW) hRW (subset_refl _) (a := 3) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 3) (le_refl (0 : ℝ)) (fun k x => cbox x (3 * rscale k))
    fun k x => by simp only [Real.rpow_zero, mul_one]; exact subset_refl _
  exact s10b2_lemma54_cheap_arms_averaged_barrier hd0 P hW (convField ρ Fd) hXm
    (convCoarse ρ _ hHk) (convFine ρ Fd _ hHk)
    hsplit (finiteCutoffDistanceInput_holds d) hxi hR hp₀ hp₁ htheta hcount hsmall hM hcoarse
    ha₁ hκ hgap hA
    (sharpX hH) (measurable_sharpX hH)
    (fun ℓ _ => sharpX hH ℓ) (Bridges.natSharpFine Hs fun k => (hH k).continuous)
    hsplitsh hsmallsh hM hcoarsesh
    (annularQuantileRate_sharp hd hW K hH hxi hR hp₀ hp₁)
    (fun k x ω => sharpX hH k ω x) (fun _ _ _ => rfl) (fun k ω => (sharpX hH k ω).continuous)
    hRW (fun k x => cbox x (3 * rscale k)) hosc3
    (fun k x _ => B_ball_subset_cbox k x)
    i₀ hab hboxsh
    (fun k x => cbox x (3 * rscale k)) hshellosc
    (cellOscillationTailAll_sharp hW K (fun k x ω => sharpX hH k ω x)
      (sharpX_isSharpVersion hH) _ (by norm_num : (0 : ℝ) < 2) C0)
    hC0 halpha hβ₀ heps

theorem s10b2_lemma54_conv_unconditional [NeZero d] (hd : 3 ≤ d) (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {R_K : ℝ} (hRK0 : 0 ≤ R_K) (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0)
    {Rρ : ℝ} (hRρ0 : 0 ≤ Rρ) (hRρ : ∀ v, Rρ ≤ ‖v‖ → ρ.1 v = 0)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + (R_K + Rρ))⌉₊ + 1) ^ d))
    (hsmallsh : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + R_K)⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M)
    {a₁ a₂ κ : ℝ} (ha₁ : 0 ≤ a₁) (hκ : 0 < κ) (hgap : a₁ + κ < a₂ - κ)
    (hA : cbox (0 : Space d) (a₂ - κ) ⊆ obox (0 : Space d) M)
    {RW : ℝ} (hRW : 0 ≤ RW) (i₀ : Fin d) {a b : ℝ} (hab : a < b)
    (hboxsh : cbox (0 : Space d) (RW + (b - a) / 2) ⊆ obox (0 : Space d) M)
    {C0 : ℕ} (hC0 : a₂ * rscale C0 < 1 / (100 * (d : ℝ)))
    {alpha eps : ℝ} (halpha : 0 ≤ alpha) (hβ₀ : 0 < 1 + xi * alpha - xi * annularQ K xi)
    (heps : 0 < eps) :
    ∃ Cmesh : ℝ, 0 < Cmesh ∧ ∃ σ : ℕ → ℝ, ∃ N : ℕ → ℕ,
      (∀ m, 0 < σ m ∧ ((boxF (0 : Zd d) (N m)).card : ℝ) ≤ Cmesh * (2 : ℝ) ^ (d * m)) ∧
      ∃ delta : ℝ, 0 < delta ∧ ∃ zeta : ℝ, 0 < zeta ∧ ∀ L : ℝ, 0 < L →
      ∀ eta : ℝ, 0 < eta → eta ≤ s10b2Eta0 xi alpha (annularQ K xi) eps → ∀ pe : ℝ, 0 < pe → ∃ Mm : ℕ, ∀ m : ℕ, Mm ≤ m →
        ∀ n : ℕ, m ≤ n → ∃ E : Set Ω, MeasurableSet E ∧ 1 - pe ≤ P.real E ∧
          ∀ ω ∈ E, ∀ (Pp : ℝ → Space d) (s t : ℝ), s ≤ t → ContinuousOn Pp (Icc s t) →
            MapsTo Pp (Icc s t) (cbox (0 : Space d) RW) → Pp s i₀ ≤ a → b ≤ Pp t i₀ →
            HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (convField ρ Fd n ω) univ)
                Pp s t ≤
              ENNReal.ofReal (L * crossingEnvelope (lowCrossingQuantile P (convField ρ Fd) xi p₀ R)
                (1 - xi * annularQ K xi - eta) n) →
            ∃ u v : ℝ, s ≤ u ∧ u < v ∧ v ≤ t ∧
              ∃ S : FiniteExitDecomposition Pp u v (rscale m),
                ∃ k < S.count, ∃ z ∈ boxF (0 : Zd d) (N m), SlabArmDataAt S (σ m) k z ∧
                  HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (convField ρ Fd n ω) univ)
                      Pp (S.time k) (S.time (k + 1)) ≤
                    ENNReal.ofReal (L * crossingEnvelope
                        (lowCrossingQuantile P (convField ρ Fd) xi p₀ R)
                        (1 - xi * annularQ K xi - eta) n *
                      Real.exp (-(xi * annularQ K xi) * m * Real.log 2 +
                        xi * sharpX hH m ω (latPt (σ m) z)) *
                      Real.exp (zeta * m)) ∧
                  ∀ (j : Fin d) (g : ℤ),
                    min (Pp (S.time k) j) (Pp (S.time (k + 1)) j) + rscale m / (100 * (d : ℝ)) ≤
                        (g : ℝ) * (rscale m / (100 * (d : ℝ))) →
                    ((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ))) ≤
                        max (Pp (S.time k) j) (Pp (S.time (k + 1)) j) - rscale m / (100 * (d : ℝ)) →
                    ∀ sec : ℝ → Space d, AEMeasurable sec (volume.restrict (Icc
                        ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
                        (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))))) →
                      (∀ τ ∈ Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
                          (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))),
                        sec τ ∈ Pp '' Icc (S.time k) (S.time (k + 1)) ∧ sec τ j = τ) →
                      (∫ τ in Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
                          (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))),
                          barrier alpha m n (fun k x => sharpX hH k ω x) (latPt (σ m) z)
                            (sec τ)) /
                        (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ))) -
                          (g : ℝ) * (rscale m / (100 * (d : ℝ)))) ≤ eps * m  := by
  have hfull : FullInfimumTailInput P (convField ρ Fd) (obox (0 : Space d) M) :=
    fullInfimumTailInput_obox K ρ hW hF (M : ℝ)
  exact s10b2_lemma54_conv hd P hW K hH hF ρ hK
    (convSplit_holds hW K hH hF ρ hRK0 hK hRρ0 hRρ) hxi hR hp₀ hp₁ htheta hcount hsmall
    hsmallsh hM hfull ha₁ hκ hgap hA hRW i₀ hab hboxsh hC0 halpha hβ₀ heps

end Conv

end PositiveQMetric

#print axioms PositiveQMetric.s10b2_simultaneous_shell_lower
#print axioms PositiveQMetric.s10b2_averaged_barrier_cheap_arms
#print axioms PositiveQMetric.s10b2_lemma54_cheap_arms_averaged_barrier
#print axioms PositiveQMetric.s10b2_lemma54_conv
#print axioms PositiveQMetric.s10b2_lemma54_conv_unconditional
