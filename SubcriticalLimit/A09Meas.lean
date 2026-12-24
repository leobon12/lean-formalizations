import SubcriticalLimit.A02Main
import SubcriticalLimit.A04Main
import SubcriticalLimit.MxOsc

/-!
# `StA09`, part 1: `Er n z` is a function of the noise of the scales `≤ e^{-n}`

* `measurable_dS`: `dS S J n z` is measurable for the noise of the scales `≤ e^{-n}` (no null set).
* `er_eq_iInf`: `Er = inf_j (j + dS_j if Jok j, ∞ if not)`, because `dS` increases with the index.
* `er_measurable`: up to a null set `Er n z` is measurable for the noise of the scales `≤ e^{-n}`.
* `er_indep`: `Er n z` is independent of `H_n(z)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (latPt cbox obox)
open HigherDimLFPP.Perc (Zd LAdj WithinInf IsClosedCluster)
open SubcriticalLimit.Skel
open scoped NNReal ENNReal

namespace SubcriticalLimit.A09

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

section Noise
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `H_{0,t}(x) - H_n(x)` is a function of the noise of the scales `≤ e^{-n}` -/
theorem measurable_diff (S : Setup K P) {n t : ℝ} (hn : 0 ≤ n) (ht : n / Real.log 2 ≤ t) (x : Space d) :
    Measurable[A02.fineSig S (Real.exp (-n))] fun ω => S.H 0 t x ω - Mx.Ht S n x ω := by
  obtain ⟨R, hR⟩ := Proofs.exists_isKernelRadius K
  have h0 : 0 ≤ n / Real.log 2 := div_nonneg hn (Real.log_nonneg one_le_two)
  have he : (fun ω => S.H 0 t x ω - Mx.Ht S n x ω) =ᵐ[P] S.W (bandKer K (n / Real.log 2) t x) := by
    filter_upwards [ae_band_add S h0 ht, (S.band_le ht).ae_eq x] with ω h1 h2
    rw [h1 x, Mx.Ht, add_sub_cancel_left, h2]
  have h := measurable_noiseBlockSigma ((S.measurable_H (h0.trans ht) x).sub (S.measurable_H h0 x)) (bandKer_supported hR (mem_univ x) _ t) he
  refine h.mono (noiseBlockSigma_mono fun p hp => ⟨⟨(Real.rpow_pos_of_pos two_pos _).trans hp.1.1, hp.1.2.trans ?_⟩, mem_univ _⟩) le_rfl
  rw [A02.two_rpow_div_log]

omit [NeZero d] in
theorem div_log_le (n i : ℕ) : (n : ℝ) / Real.log 2 ≤ ((lam n + i : ℕ) : ℝ) :=
  (le_lam n).trans (by exact_mod_cast Nat.le_add_right _ _)

theorem continuous_diff (S : Setup K P) (n i : ℕ) (ω : Ω) : Continuous fun x => |S.H 0 ((lam n + i : ℕ) : ℝ) x ω - Mx.Ht S n x ω| :=
  ((S.continuous_H (Nat.cast_nonneg _) ω).sub (Mx.continuous_Ht S n.cast_nonneg ω)).abs

omit [NeZero d] [MeasurableSpace Ω] in
theorem measurable_iSup_form {m : MeasurableSpace Ω} {Y : ℕ → ℕ → Ω → ℝ≥0∞} (h : ∀ i k, Measurable (Y i k)) (J : ℕ) :
    Measurable fun ω => ⨆ i ∈ Iic J, ⨆ k : ℕ, Y i k ω :=
  Measurable.iSup fun i => Measurable.iSup fun _ => Measurable.iSup fun k => h i k

open Classical in
omit [NeZero d] [MeasurableSpace Ω] in
theorem measurable_iInf_form {m : MeasurableSpace Ω} {G : ℕ → Set Ω} (hG : ∀ j, MeasurableSet (G j)) {Y : ℕ → Ω → ℝ≥0∞} (h : ∀ j, Measurable (Y j)) :
    Measurable fun ω => ⨅ j : ℕ, if ω ∈ G j then (j : ℝ≥0∞) + Y j ω else ∞ :=
  Measurable.iInf fun j => Measurable.ite (hG j) ((h j).const_add _) measurable_const

theorem measurable_dS (S : Setup K P) (J n : ℕ) (z : Space d) : Measurable[A02.fineSig S (Real.exp (-n))] (dS S J n z) := by
  have e : dS S J n z = fun ω => ⨆ i ∈ Iic J, ⨆ k : ℕ, ENNReal.ofReal
      |S.H 0 ((lam n + i : ℕ) : ℝ) (Mx.pts z (6 * Real.exp (-n)) k) ω - Mx.Ht S n (Mx.pts z (6 * Real.exp (-n)) k) ω| := by
    funext ω
    exact iSup_congr fun i => iSup_congr fun _ => Mx.iSup_cbox z (by positivity) (continuous_diff S n i ω)
  rw [e]
  refine measurable_iSup_form (fun i k => ?_) J
  exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_diff S n.cast_nonneg (div_log_le n i) _))

theorem dS_mono (S : Setup K P) {J J' : ℕ} (h : J ≤ J') (n : ℕ) (z : Space d) (ω : Ω) : dS S J n z ω ≤ dS S J' n z ω :=
  biSup_mono fun _ hi => le_trans hi h

variable {S : Setup K P} {D : ℝ → Distribution d → LSCMetric (Space d)} {Λ : Set ℝ} {A : ℝ} {n : ℕ} {z : Space d} {ω : Ω}

open Classical in
theorem er_eq_iInf : Er S D Λ A n z ω = ⨅ j : ℕ, if Jok S D Λ A n z j ω then (j : ℝ≥0∞) + dS S j n z ω else ∞ := by
  by_cases h : ∃ j, Jok S D Λ A n z j ω
  · rw [er_eq h]
    refine le_antisymm (le_iInf fun j => ?_) (iInf_le_of_le (Jd S D Λ A n z ω) (by rw [ite_eq_left (jok_jd h)]))
    split_ifs with hj
    · exact add_le_add (by exact_mod_cast jd_le hj) (dS_mono S (jd_le hj) n z ω)
    · exact le_top
  · rw [Er, ite_eq_right h]
    refine (iInf_eq_top.2 fun j => ?_).symm
    rw [ite_eq_right fun hj => h ⟨j, hj⟩]

end Noise

/-! ### The holes -/

omit [NeZero d] in
/-- a condition on the trace of a random set of vertices in a finite set is an event -/
theorem measurableSet_trace {Ω : Type*} {m : MeasurableSpace Ω} {F : Set (Zd d)} (hF : F.Finite) {B : Zd d → Set Ω} (hB : ∀ v, MeasurableSet (B v))
    (q : Set (Zd d) → Prop) : MeasurableSet {ω | q {v | v ∈ F → ω ∉ B v}} := by
  have := hF.to_subtype
  let f : Ω → Set F := fun ω => {v | ω ∈ B v}
  have hf : Measurable f := measurable_set_iff.2 fun v => measurable_mem.2 (hB v) |> fun h => h
  have hs : MeasurableSet {s : Set F | q {v | ∀ h : v ∈ F, (⟨v, h⟩ : F) ∉ s}} := (Set.toFinite _).measurableSet
  exact hf hs

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Measurability of `Er`**: up to a null set it is a function of the noise of the scales `≤ e^{-n}`. -/
theorem er_measurable (hd : 3 ≤ d) (S : Setup K P) {Λ : Set ℝ} {D : ℝ → Distribution d → LSCMetric (Space d)} (hD : IsFam Λ D) (A : ℝ) (n : ℕ) (z : Space d) :
    ∃ Y : Ω → ℝ≥0∞, Measurable[A02.fineSig S (Real.exp (-n))] Y ∧ Er S D Λ A n z =ᵐ[P] Y := by
  classical
  obtain ⟨R₀, -, hloc⟩ := A02.locality hd K
  obtain ⟨B, hBe, hB, -⟩ := hloc S Λ D hD A
  let F : ℕ → Set (Zd d) := fun l => {v | latPt (msh l) v ∈ cfgBox n z l}
  have hF : ∀ l, (F l).Finite := fun l => A04.finite_box (msh_pos l) z _
  let G : ℕ → Set Ω := fun j => {ω | 10 ≤ j ∧ ∀ i : ℕ, j ≤ i → SmallHoles {v | v ∈ F (lam n + i) → ω ∉ B (lam n + i) v} (2 ^ i / 1000)}
  have hG : ∀ j, MeasurableSet[A02.fineSig S (Real.exp (-n))] (G j) := fun j => by
    have e : G j = {ω | 10 ≤ j} ∩ ⋂ i : ℕ, ⋂ _ : j ≤ i, {ω | SmallHoles {v | v ∈ F (lam n + i) → ω ∉ B (lam n + i) v} (2 ^ i / 1000)} := by
      ext ω
      simp only [G, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [e]
    refine @MeasurableSet.inter _ (A02.fineSig S (Real.exp (-n))) _ _ (@MeasurableSet.const _ (A02.fineSig S (Real.exp (-n))) _) ?_
    refine @MeasurableSet.iInter _ _ (A02.fineSig S (Real.exp (-n))) _ _ fun i => @MeasurableSet.iInter _ _ (A02.fineSig S (Real.exp (-n))) _ _ fun _ => ?_
    exact measurableSet_trace (m := A02.fineSig S (Real.exp (-n))) (hF _)
      (fun v => A02.fineSig_mono S (A02.msh_le_exp (Nat.le_add_right _ _)) _ (hB (lam n + i) v)) fun T => SmallHoles T (2 ^ i / 1000)
  refine ⟨fun ω => ⨅ j : ℕ, if ω ∈ G j then (j : ℝ≥0∞) + dS S j n z ω else ∞, ?_, ?_⟩
  · convert measurable_iInf_form hG fun j => measurable_dS S j n z
  · filter_upwards [hBe] with ω h
    rw [er_eq_iInf]
    refine iInf_congr fun j => ?_
    have e : Jok S D Λ A n z j ω ↔ ω ∈ G j := by
      refine and_congr_right fun _ => forall₂_congr fun i _ => ?_
      have e1 : Tp S D Λ A n z (lam n + i) ω = {v | v ∈ F (lam n + i) → ω ∉ B (lam n + i) v} := by
        ext v
        simp only [Tp, F, mem_ofPred_eq, h, not_not]
      rw [e1]
    simp only [e]

/-- **`Er n z` is independent of `H_n(z)`.** -/
theorem er_indep (hd : 3 ≤ d) (S : Setup K P) {Λ : Set ℝ} {D : ℝ → Distribution d → LSCMetric (Space d)} (hD : IsFam Λ D) (A : ℝ) (n : ℕ) (z : Space d) :
    IndepFun (Er S D Λ A n z) (Mx.Ht S n z) P := by
  obtain ⟨Y, hY, hYe⟩ := er_measurable hd S hD A n z
  refine IndepFun.congr (f := Y) (g := Mx.Ht S n z) ?_ hYe.symm EventuallyEq.rfl
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right (A02.indep_fine_height S n) (A02.measurable_Ht S n.cast_nonneg le_rfl z).comap_le) hY.comap_le

end SubcriticalLimit.A09
