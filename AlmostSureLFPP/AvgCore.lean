import AlmostSureLFPP.AvgKb
import AlmostSureLFPP.AvgOne
import AlmostSureLFPP.AvgRig

/-!
# Step C9, seventh part: the averages

`core`: for a set `R` of limits of rows which is compact and metrizable, contains the limits of all rows at the depths `v_n - j`, `c v_n ≤ j ≤ c' v_n`, and carries a scale family with (S5), (S6): the averages of the probabilities that the local match fails tend to zero.
Krylov-Bogoliubov (`kb`) on the rows; `mult_of_system`; `bad`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open NonposCharge.Proofs.S10Lim NonposCharge.Proofs.S10Can NonposCharge.Proofs.S10Scl NonposCharge.Proofs.S10Loc
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Avg
variable {d : ℕ}

theorem metr_pi {X : Type*} [TopologicalSpace X] [CompactSpace X] (_ : MetrizableSpace X) : MetrizableSpace (ℕ → X) := by
  have := secondCountable_of_compact X
  exact metrizableSpace_of_t3_secondCountable _

/-- a point of `Env d` all whose laws have the first marginal `γ` -/
def lft {γ : Measure (Noise d)} (e : Env d) (h : ∀ j, e.2.2 j ∈ lawSet γ (FamLSC d × FamLSC d)) : EnvL γ := (e.1, e.2.1, fun j => ⟨e.2.2 j, h j⟩)

theorem toEnv_lft {γ : Measure (Noise d)} (e : Env d) (h : ∀ j, e.2.2 j ∈ lawSet γ (FamLSC d × FamLSC d)) : (lft e h).toEnv = e := rfl

/-- the shift on `EnvL γ` -/
def sh {γ : Measure (Noise d)} (e : EnvL γ) : EnvL γ := (fun j => e.1 (j + 1) * (e.1 1)⁻¹, fun j => e.2.1 (j + 1) * (e.2.1 1)⁻¹, fun j => e.2.2 (j + 1))

theorem toEnv_sh {γ : Measure (Noise d)} (e : EnvL γ) : (sh e).toEnv = envShift e.toEnv := rfl

theorem continuous_sh {γ : Measure (Noise d)} : Continuous (sh : EnvL γ → EnvL γ) :=
  isEmbedding_toEnv.continuous_iff.2 (continuous_envShift.comp isEmbedding_toEnv.continuous)

theorem tendsto_lft {γ : Measure (Noise d)} {ι : Type*} {l : Filter ι} {y : ι → EnvL γ} {x : EnvL γ} : Tendsto y l (𝓝 x) ↔ Tendsto (fun i => (y i).toEnv) l (𝓝 x.toEnv) :=
  isEmbedding_toEnv.tendsto_nhds_iff

theorem tendsto_law {ι : Type*} {l : Filter ι} {y : ι → Env d} {x : Env d} (h : Tendsto y l (𝓝 x)) (j : ℕ) : Tendsto (fun i => (y i).2.2 j) l (𝓝 (x.2.2 j)) :=
  (((continuous_apply j).comp (continuous_snd.comp continuous_snd)).tendsto x).comp h

/-- from averages over the length of the interval to averages over `v` -/
theorem real_avg {f : ℕ → ℕ → ℝ≥0∞} (hf : ∀ n j, f n j ≤ 1) {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) {c c' : ℝ} (hc' : c' < 1)
    (h : Tendsto (fun n => (∑ j ∈ Finset.Icc ⌈c * v n⌉₊ ⌊c' * v n⌋₊, f n j) / ((⌊c' * v n⌋₊ + 1 - ⌈c * v n⌉₊ : ℕ) : ℝ≥0∞)) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ j ∈ Finset.Icc ⌈c * v n⌉₊ ⌊c' * v n⌋₊, (f n j).toReal) / v n) atTop (𝓝 0) := by
  have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).const_mul 2
  rw [ENNReal.toReal_zero, mul_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [hv.eventually_gt_atTop 0] with n hn
    exact div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) hn.le
  · filter_upwards [hv.eventually_ge_atTop 1] with n hn
    set N := ⌊c' * v n⌋₊ + 1 - ⌈c * v n⌉₊ with hN
    set s := ∑ j ∈ Finset.Icc ⌈c * v n⌉₊ ⌊c' * v n⌋₊, (f n j).toReal with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have e1 : (∑ j ∈ Finset.Icc ⌈c * v n⌉₊ ⌊c' * v n⌋₊, f n j).toReal = s := ENNReal.toReal_sum fun j _ => ((hf n j).trans_lt ENNReal.one_lt_top).ne
    simp only [Function.comp_apply, ENNReal.toReal_div, e1, ENNReal.toReal_natCast]
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · have : s = 0 := by
        rw [hs, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      rw [this]; simp
    · have h2 : (N : ℝ) ≤ 2 * v n := by
        have h3 : (N : ℝ) ≤ ⌊c' * v n⌋₊ + 1 := by exact_mod_cast Nat.sub_le _ _
        have h4 : (⌊c' * v n⌋₊ : ℝ) ≤ v n := by
          rcases le_total 0 (c' * v n) with h5 | h5
          · exact (Nat.floor_le h5).trans (by nlinarith)
          · rw [Nat.floor_of_nonpos h5]; simp; linarith
        linarith
      have h5 : (0 : ℝ) < N := by exact_mod_cast h0
      rw [div_le_iff₀ (by linarith), mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ h5]
      nlinarith

theorem len_top {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) {c c' : ℝ} (hcc : c < c') (hc : 0 < c) : Tendsto (fun n => ⌊c' * v n⌋₊ + 1 - ⌈c * v n⌉₊) atTop atTop := by
  have h1 : Tendsto (fun n => (c' - c) * v n - 1) atTop atTop := tendsto_atTop_add_const_right _ _ (hv.const_mul_atTop (by linarith))
  refine tendsto_natCast_atTop_iff (R := ℝ).1 (tendsto_atTop_mono' _ ?_ h1)
  filter_upwards [hv.eventually_ge_atTop 0] with n hn
  have h2 := Nat.lt_floor_add_one (c' * v n)
  have h3 := Nat.ceil_lt_add_one (mul_nonneg hc.le hn)
  have h4 : ((⌊c' * v n⌋₊ + 1 : ℕ) : ℝ) ≤ ((⌊c' * v n⌋₊ + 1 - ⌈c * v n⌉₊ : ℕ) : ℝ) + ⌈c * v n⌉₊ := by exact_mod_cast le_tsub_add
  push_cast at h4
  linarith

/-- the depths `v_{m k} - j_k` -/
theorem depths {ρ v : ℕ → ℝ} (hv : Tendsto v atTop atTop) (hr : Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0)) {c c' : ℝ} (hc' : c' < 1) {m j : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hj : ∀ k, j k ∈ Finset.Icc ⌈c * v (m k)⌉₊ ⌊c' * v (m k)⌋₊) :
    (∀ᶠ k in atTop, 0 ≤ v (m k)) ∧ (∀ k, 0 ≤ v (m k) → (((v (m k)).toNNReal - (j k : ℝ≥0) : ℝ≥0) : ℝ) = v (m k) - j k) ∧ Tendsto (fun k => (v (m k)).toNNReal - (j k : ℝ≥0)) atTop atTop ∧
      Tendsto (fun k => vk (ρ (m k)) / ((v (m k)).toNNReal - (j k : ℝ≥0) : ℝ≥0)) atTop (𝓝 0) := by
  have hvm := hv.comp hm
  have h1 : ∀ k, 0 ≤ v (m k) → (j k : ℝ) ≤ c' * v (m k) ∨ (j k : ℝ) = 0 := fun k hk => by
    have h2 := (Finset.mem_Icc.1 (hj k)).2
    rcases le_total 0 (c' * v (m k)) with h3 | h3
    · exact Or.inl ((Nat.cast_le.2 h2).trans (Nat.floor_le h3))
    · rw [Nat.floor_of_nonpos h3] at h2
      exact Or.inr (by exact_mod_cast Nat.le_zero.1 h2)
  have h2 : ∀ k, 0 ≤ v (m k) → (j k : ℝ) ≤ v (m k) := fun k hk => by
    rcases h1 k hk with h | h
    · nlinarith
    · rw [h]; exact hk
  have h3 : ∀ k, 0 ≤ v (m k) → (((v (m k)).toNNReal - (j k : ℝ≥0) : ℝ≥0) : ℝ) = v (m k) - j k := fun k hk => by
    have h4 : (j k : ℝ≥0) ≤ (v (m k)).toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hk]; exact h2 k hk
    rw [NNReal.coe_sub h4, Real.coe_toNNReal _ hk]; rfl
  have hδ : 0 < min 1 (1 - c') := lt_min one_pos (by linarith)
  have h4 : ∀ k, 0 ≤ v (m k) → min 1 (1 - c') * v (m k) ≤ ((v (m k)).toNNReal - (j k : ℝ≥0) : ℝ≥0) := fun k hk => by
    rw [h3 k hk]
    rcases h1 k hk with h | h
    · nlinarith [mul_le_mul_of_nonneg_right (min_le_right 1 (1 - c')) hk]
    · nlinarith [mul_le_mul_of_nonneg_right (min_le_left 1 (1 - c')) hk]
  refine ⟨hvm.eventually_ge_atTop 0, h3, ?_, ?_⟩
  · refine NNReal.tendsto_coe_atTop.1 (tendsto_atTop_mono' _ ?_ (hvm.const_mul_atTop hδ))
    filter_upwards [hvm.eventually_ge_atTop 0] with k hk using h4 k hk
  · have h5 := (hr.comp hm).const_mul (min 1 (1 - c'))⁻¹
    rw [mul_zero] at h5
    refine squeeze_zero' (Eventually.of_forall fun k => div_nonneg (vk_nonneg _) (NNReal.coe_nonneg _)) ?_ h5
    filter_upwards [hvm.eventually_gt_atTop 0] with k hk
    have h6 : 0 < min 1 (1 - c') * v (m k) := mul_pos hδ hk
    calc vk (ρ (m k)) / _ ≤ vk (ρ (m k)) / (min 1 (1 - c') * v (m k)) := div_le_div_of_nonneg_left (vk_nonneg _) h6 (h4 k hk.le)
      _ = _ := by simp only [Function.comp_apply]; field_simp

variable [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem row_mem (S : Setup K P) (hd : 3 ≤ d) {ψ q : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (θ : Bool) (o : Option (Mollifier d)) (a : Scale → ℝ) (t : ℝ≥0) (j : ℕ) :
    (row S θ ψ D o a t).2.2 j ∈ lawSet (noiseLaw S) (FamLSC d × FamLSC d) := lawWith_mem S (measurable_pr S hd hψ hD θ o _ _)

theorem row_zero (S : Setup K P) (θ : Bool) (ψ : ℝ) (D : Distribution d → LSCMetric (Space d)) (o : Option (Mollifier d)) (a : Scale → ℝ) (t : ℝ≥0) : (row S θ ψ D o a t).2.2 0 = S.lawWith (pr S θ ψ D o (a (dep t)) t) := by
  simp only [row, Nat.cast_zero, tsub_zero]; rfl

theorem core (S : Setup K P) [IsProbabilityMeasure P] (hd : 3 ≤ d) (hS : HasJointSharpField S) {ψ q s : ℝ} (hψ : 0 < ψ) (hq : charge K ψ ≤ 0) {D : Distribution d → LSCMetric (Space d)} (hch : IsCh d ψ q) (hD : IsLQGMetric ψ q D) (hs : 0 < s) (hs' : s < 1 / (100 * √d)) (hN : IsNormalized s D)
    {θ : Bool} {o : ℕ → Option (Mollifier d)} {ρ v : ℕ → ℝ} (hA : ∀ n, (wld S hd hS θ).Adm (o n) (ρ n)) (hv : Tendsto v atTop atTop) (hr : Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0))
    {R : Set (Env d)} [CompactSpace R] [MetrizableSpace R] [BorelSpace R] (A : ScaleData d R) (hAs : ∀ e, (A.shift e : Env d) = envShift e) (hAl : ∀ e : R, A.law e = ((e : Env d).2.2 0).toMeasure.map Cpt.fmap)
    (hs1 : Continuous A.shift) (hk : ∀ j, Continuous (A.kD j) ∧ Continuous (A.kE j)) (hl : Measurable A.law) (hF : S5 K ψ A → S6 K ψ A → IsScaleFamily K ψ A) (h5 : S5 K ψ A) (h6 : S6 K ψ A)
    (hlim : ∀ e ∈ R, ∃ (m : ℕ → ℕ) (t : ℕ → ℝ≥0), Tendsto (fun n => row S θ ψ D (o (m n)) ((wld S hd hS θ).med (o (m n)) ψ s) (t n)) atTop (𝓝 e)) {C : ℝ} (hC : 1 ≤ C) (hcl : ∀ e ∈ R, Cl C (e.2.2 0))
    (hsub : ∀ (m : ℕ → ℕ) (t : ℕ → ℝ≥0), Tendsto m atTop atTop → Tendsto t atTop atTop → Tendsto (fun n => vk (ρ (m n)) / t n) atTop (𝓝 0) → (∀ n, (t n : ℝ) ≤ v (m n)) →
      ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ e ∈ R, Tendsto (fun n => row S θ ψ D (o (m (r n))) ((wld S hd hS θ).med (o (m (r n))) ψ s) (t (r n))) atTop (𝓝 e)) :
    (wld S hd hS θ).AvgLm o ψ (fun n => (wld S hd hS θ).med (o n) ψ s) D v := by
  intro B cap η ζ hB hcap hη hζ c c' hc hcc hc'
  obtain ⟨u, N, hcode⟩ := exists_isCoded S
  have : IsProbabilityMeasure (noiseLaw S) := (setup₀ S).isProbabilityMeasure
  have hLc : CompactSpace (LawL (noiseLaw S)) := (lawL_compact_metrizable hcode).1
  have hL : MetrizableSpace (LawL (noiseLaw S)) := (lawL_compact_metrizable hcode).2
  have hPR : MetrizableSpace PosReal := inferInstanceAs (MetrizableSpace {x : ℝ // 0 < x})
  have hY : MetrizableSpace (EnvL (noiseLaw S)) := by
    have h1 : MetrizableSpace (ℕ → PosReal) := inferInstance
    have h2 : MetrizableSpace (ℕ → LawL (noiseLaw S)) := metr_pi hL
    have h3 : MetrizableSpace ((ℕ → PosReal) × (ℕ → LawL (noiseLaw S))) := inferInstance
    exact inferInstanceAs (MetrizableSpace ((ℕ → PosReal) × ((ℕ → PosReal) × (ℕ → LawL (noiseLaw S)))))
  have hmem : ∀ e ∈ R, ∀ j, e.2.2 j ∈ lawSet (noiseLaw S) (FamLSC d × FamLSC d) := fun e he j => by
    have := compactSpace_famLSC (d := d)
    have := metrizableSpace_famLSC (d := d)
    have := borelSpace_famLSC (d := d)
    have := secondCountable_of_compact (FamLSC d)
    obtain ⟨m, t, h⟩ := hlim e he
    exact mem_lawSet_of_tendsto (fun n => row_mem S hd hψ hD θ _ _ _ j) (tendsto_law h j)
  let ι : R → EnvL (noiseLaw S) := fun e => lft e (hmem e e.2)
  have hι : Continuous ι := isEmbedding_toEnv.continuous_iff.2 continuous_subtype_val
  let y : ℕ → ℕ → EnvL (noiseLaw S) := fun n j => lft (row S θ ψ D (o n) ((wld S hd hS θ).med (o n) ψ s) ((v n).toNNReal - j)) fun i => row_mem S hd hψ hD θ _ _ _ i
  refine real_avg (f := fun n j => P ((wld S hd hS θ).badHyp (o n) ψ ((wld S hd hS θ).med (o n) ψ s) D (.lm cap η ζ) B (v n - j))) (fun _ _ => prob_le_one) hv hc' ?_
  refine kb hι (fun e e' h => Subtype.ext (congrArg EnvL.toEnv h)) continuous_sh hs1 (fun e => isEmbedding_toEnv.injective ?_) (y := y) (fun n j => isEmbedding_toEnv.injective ?_) (len_top hv hcc hc) (fun m j hm hj => ?_) (fun _ _ => prob_le_one) fun Pi hPi hinv hPl => ?_
  · exact hAs e
  · change row S θ ψ D (o n) _ ((v n).toNNReal - ((j + 1 : ℕ) : ℝ≥0)) = envShift (row S θ ψ D (o n) _ ((v n).toNNReal - (j : ℝ≥0)))
    rw [← row_shift, tsub_tsub, Nat.cast_add, Nat.cast_one]
  · obtain ⟨h1, h2, h3, h4⟩ := depths hv hr hc' hm hj
    obtain ⟨M, hM⟩ := eventually_atTop.1 h1
    have hsh := tendsto_add_atTop_nat M
    obtain ⟨r, hr1, e, he, h⟩ := hsub (fun k => m (k + M)) (fun k => (v (m (k + M))).toNNReal - (j (k + M) : ℝ≥0)) (hm.comp hsh) (h3.comp hsh) (h4.comp hsh) fun k => by
      rw [h2 _ (hM _ (Nat.le_add_left M k))]; linarith [(j (k + M)).cast_nonneg (α := ℝ)]
    exact ⟨fun k => r k + M, fun a b hab => Nat.add_lt_add_right (hr1 hab) M, ⟨e, he⟩, tendsto_lft.2 h⟩
  · have hsys := system_of hs1 hk hl hF h5 h6 Pi hinv.map_eq
    have hfacts : ∀ e : R, IsProbabilityMeasure (A.law e) ∧ ∀ᵐ p ∂A.law e, Cpt.Le p.2.2 C p.2.1 ∧ Cpt.Le p.2.1 C p.2.2 ∧ Fin1 p.2.1 := fun e => by
      obtain ⟨m, t, h⟩ := hlim e e.2
      have h7 := tendsto_law h 0
      simp only [row_zero] at h7
      rw [hAl]
      exact row_facts S hd hψ hD hC h7 (hcl e e.2)
    filter_upwards [mult_of_system hd hψ hq hsys (C₁ := C + 1) (by linarith) (Eventually.of_forall fun e => have := (hfacts e).1; cstar_mem A e hC (hfacts e).2)] with e he m j hm hj hy
    have hmul : Mult (Nor.cst A e) ((e : Env d).2.2 0) := by
      rw [hAl] at he
      filter_upwards [ae_of_ae_map (aemeas_fmap (hcl e e.2)) he, hcl e e.2] with p h8 h9
      exact ⟨h9.1, h9.2.1, h8⟩
    obtain ⟨h1, h2, h3, h4⟩ := depths hv hr hc' hm hj
    have h7 := tendsto_law (tendsto_lft.1 hy) 0
    have h8 : Tendsto (fun k => S.lawWith (pr S θ ψ D (o (m k)) ((wld S hd hS θ).med (o (m k)) ψ s (dep ((v (m k)).toNNReal - (j k : ℝ≥0) : ℝ≥0))) ((v (m k)).toNNReal - (j k : ℝ≥0)))) atTop (𝓝 ((e : Env d).2.2 0)) :=
      h7.congr fun k => row_zero S θ ψ D _ _ _
    have h9 := rad_small (ρ := fun k => max (ρ (m k)) 0) (v := fun k => (((v (m k)).toNNReal - (j k : ℝ≥0) : ℝ≥0) : ℝ)) (fun _ => le_max_right _ _) (NNReal.tendsto_coe_atTop.2 h3) (h4.congr fun k => by simp only [vk, max_assoc, max_self])
    refine (bad S hd hS hψ hch hD hs hs' hN (r := fun k => max (ρ (m k)) 0) (fun _ => le_max_right _ _) (fun k => (hA (m k)).mono (le_max_left _ _)) h3 h9 h8 hmul hB hcap hη hζ).congr' ?_
    filter_upwards [h1] with k hk
    rw [h2 k hk]

end AlmostSureLFPP.Avg
