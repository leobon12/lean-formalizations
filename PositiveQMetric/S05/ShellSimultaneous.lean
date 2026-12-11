import PositiveQMetric.S05.ShellLower

/-!
# Lemma 5.2: simultaneous shell charges, all locations and all depths

SV-05.7, (5.6) and the simultaneous assertion of Lemma 5.2, paper text lines
1250–1266 (PDF pp. 23–24). Fix `δ > 0`, a compact center region
`Kc ⊆ cbox 0 RK`, shell radii `0 ≤ a₁ < a₂` and a mesh buffer `κ > 0` with
`a₁ + κ < a₂ - κ`. There is `η₀ = δ/3` such that for every `0 < η ≤ η₀` there
are measurable events `G_(m,n)` and errors `err m → 0` with
`P(G_(m,n)) ≥ 1 - err m` uniformly in `n ≥ m`, on which for every
`m ≤ k ≤ n`:

1. every subpath completing the depth-`k` shell about any `x ∈ Kc` costs at
   least `C_n 2^{-(ξQ_a+δ)k} exp(ξH_k(x))` (`ShellChargeBound`);
2. the polynomial-neighborhood oscillation of `H_k` is at most `δk`.

At each depth: a deterministic mesh of spacing `≍ κ 2^-k` with `O(2^{dk})`
centers; SV-05.5 at cutoff `n-k` (exact fine scaling, `t = β k log 2`) for
every mesh-centered fine shell; the coarse comparison and oscillation events
(2.13)–(2.14); the envelope ratio (5.3). The terminal depth `k = n` is the
cutoff-zero case of SV-05.5, which has been proved (it includes `n = 0`).
The depth errors `C 2^{dk} exp(-c k²/log(k+2))` are summable.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal

namespace PositiveQMetric

theorem ShellChargeBound.mono {d : ℕ} {D : Space d → Space d → ℝ≥0∞} {Kc : Set (Space d)}
    {a₁ a₂ : ℝ} {k : ℕ} {c c' : Space d → ℝ} (h : ShellChargeBound D Kc a₁ a₂ k c)
    (hle : ∀ x ∈ Kc, c' x ≤ c x) : ShellChargeBound D Kc a₁ a₂ k c' :=
  fun x hx P u v huv hP hmaps hcross =>
    (ENNReal.ofReal_le_ofReal (hle x hx)).trans (h x hx P u v huv hP hmaps hcross)

/-- The tail exponent at `t = β k log 2` dominates `(β log 2)² k² / log(k+2)`. -/
theorem depth_tail_exponent {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (k : ℕ) :
    (β * Real.log 2) ^ 2 * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2) ≤
      (β * k * Real.log 2) ^ 2 / Real.log (β * k * Real.log 2 + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ht0 : 0 ≤ β * k * Real.log 2 := by positivity
  have htk : β * k * Real.log 2 ≤ k := by
    have : β * Real.log 2 ≤ 1 := by nlinarith
    nlinarith
  have hl1 : 0 < Real.log (β * k * Real.log 2 + 2) := Real.log_pos (by linarith)
  have hl2 : Real.log (β * k * Real.log 2 + 2) ≤ Real.log ((k : ℝ) + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [show (β * k * Real.log 2) ^ 2 = (β * Real.log 2) ^ 2 * (k : ℝ) ^ 2 by ring]
  exact div_le_div_of_nonneg_left (by positivity) hl1 hl2

/-- Mesh cardinality in exponential form. -/
theorem mesh_card_exp {d N : ℕ} {RK κ : ℝ} (hRK : 0 ≤ RK) (hκ : 0 < κ) {k : ℕ}
    (hN : (N : ℝ) ≤ 2 * Real.sqrt d * RK / (4 * κ * rscale k) + 2) :
    (((2 * N + 1) ^ d : ℕ) : ℝ) ≤
      (Real.sqrt d * RK / κ + 5) ^ d * Real.exp ((d : ℝ) * k * Real.log 2) := by
  have hs := rscale_pos k
  have h2k : rscale k * (2 : ℝ) ^ k = 1 := rscale_mul_two_pow k
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hinv : 1 / rscale k = (2 : ℝ) ^ k := by
    rw [div_eq_iff hs.ne']; linarith
  have hbase : 2 * (N : ℝ) + 1 ≤ (Real.sqrt d * RK / κ + 5) * (2 : ℝ) ^ k := by
    have e : 2 * Real.sqrt d * RK / (4 * κ * rscale k) =
        Real.sqrt d * RK / κ / 2 * (1 / rscale k) := by
      field_simp; ring
    rw [e, hinv] at hN
    have h0 : 0 ≤ Real.sqrt d * RK / κ := by positivity
    nlinarith
  have hexp : Real.exp ((d : ℝ) * k * Real.log 2) = ((2 : ℝ) ^ k) ^ d := by
    rw [show (d : ℝ) * k * Real.log 2 = ((k * d : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), pow_mul]
  rw [hexp, ← mul_pow]
  push_cast
  exact pow_le_pow_left₀ (by positivity) hbase d

/-- Finite modification of the summable depth weight. -/
theorem summable_cutoff_weight (d : ℕ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (k₁ : ℕ) :
    Summable (fun k : ℕ => if k < k₁ then (1 : ℝ) else shellFailureWeight d C c k) := by
  apply (summable_nat_add_iff k₁).mp
  refine ((summable_nat_add_iff k₁).mpr (summable_shellFailureWeight d hC hc)).congr fun k => ?_
  simp only [show ¬ (k + k₁ < k₁) by omega, ite_false]

/-- **SV-05.7 (Lemma 5.2, (5.6) and the simultaneous assertion).** -/
theorem simultaneous_shell_lower {d : ℕ} (hd : 0 < d) {Ω : Type} [MeasurableSpace Ω]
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
    ∃ eta0 : ℝ, 0 < eta0 ∧ ∀ eta : ℝ, 0 < eta → eta ≤ eta0 →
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
  refine ⟨delta / 3, by positivity, fun eta heta0 heta1 => ?_⟩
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

end PositiveQMetric

#print axioms PositiveQMetric.depth_tail_exponent
#print axioms PositiveQMetric.mesh_card_exp
#print axioms PositiveQMetric.simultaneous_shell_lower
