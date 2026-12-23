import NonposCharge.Proofs.S11RigA
import NonposCharge.Proofs.S11RigB
import NonposCharge.Proofs.S10Den
import NonposCharge.Proofs.S10Sav
import NonposCharge.Proofs.S11Win
import NonposCharge.Proofs.S08OccOne

/-!
# Theorem 11.1 (`thm:rigidity`), rigidity of normalized scale systems

`rigidity` is the statement of the text. `contradiction` is the proof under (11.1); `reduce` (part A) gives (11.1).
In Step 2 the maximal inequality for `θ` is used instead of Fatou's lemma: with positive probability the bound for the number of bad depths holds for all `J ≥ 1`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} [MeasurableSpace O] {A : ScaleData d O} {Pi : Measure O}

namespace Rig
open NonposCharge.Proofs.Den

/-- Step 2: with positive probability few of the depths `j ∈ [J,2J]` are bad, for all `J ≥ 1`. -/
theorem exists_env [IsProbabilityMeasure Pi] {θ : O → O} (hθ : MeasurePreserving θ Pi Pi) {G : Set O} (hG : MeasurableSet G) (h : Pi Gᶜ ≤ ENNReal.ofReal (1 / 1200))
    {Q : O → Prop} (hQ : ∀ᵐ ω ∂Pi, Q ω) :
    ∃ ω, Q ω ∧ ∀ J : ℕ, 1 ≤ J → (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ θ^[j] ω ∉ G} : ℝ) ≤ 1 / 100 * J := by
  have h1 := (two_ergodic_facts Pi hθ hG.compl).1 (1 / 300) (by norm_num)
  have h2 : Pi {ω | ∃ n : ℕ, (1 / 300 : ℝ) * n < ({i | i < n ∧ θ^[i] ω ∈ Gᶜ} : Set ℕ).ncard} < 1 := by
    refine (h1.trans (mul_le_mul' le_rfl h)).trans_lt ?_
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)
  obtain ⟨ω, hω, hn⟩ : ∃ ω, Q ω ∧ ω ∉ {ω | ∃ n : ℕ, (1 / 300 : ℝ) * n < ({i | i < n ∧ θ^[i] ω ∈ Gᶜ} : Set ℕ).ncard} := by
    by_contra! hcon
    exact h2.ne ((measure_congr (eventuallyEqSet_univ.2 (hQ.mono hcon))).trans measure_univ)
  refine ⟨ω, hω, fun J hJ => ?_⟩
  have h3 : ((({i | i < 2 * J + 1 ∧ θ^[i] ω ∈ Gᶜ} : Set ℕ).ncard : ℕ) : ℝ) ≤ 1 / 300 * ((2 * J + 1 : ℕ) : ℝ) := not_lt.1 fun h => hn ⟨_, h⟩
  have h4 : Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ θ^[j] ω ∉ G} ≤ ({i | i < 2 * J + 1 ∧ θ^[i] ω ∈ Gᶜ} : Set ℕ).ncard :=
    Set.ncard_le_ncard (fun j hj => ⟨by have := hj.2.1; omega, hj.2.2⟩) ((finite_lt_nat (2 * J + 1)).subset fun _ hj => hj.1)
  have h5 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have h6 : (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ θ^[j] ω ∉ G} : ℝ) ≤ (({i | i < 2 * J + 1 ∧ θ^[i] ω ∈ Gᶜ} : Set ℕ).ncard : ℝ) := by exact_mod_cast h4
  push_cast at h3
  linarith

omit [NeZero d] in
theorem measurable_pair : Measurable fun s : ExtMetric (Space d) × ExtMetric (Space d) => (annPair s.1 s.2 : FamA d) :=
  measurable_pi_iff.2 fun F => (((measurable_pi_apply F.1).comp measurable_fam).comp measurable_fst).prodMk
    (((measurable_pi_apply F.1).comp measurable_fam).comp measurable_snd)

omit [MeasurableSpace O] in
/-- Step 3: the probability of `𝓑⁺` at the label `(0,b)` under `P_ω` is the one for a window of type `(b,θ^b ω)`. -/
theorem label_prob (hd : 3 ≤ d) (hξ : 0 < ξ) (hA : IsScaleFamily K ξ A) {δ a : ℝ} {S : Set (FamA d)} (hS : IsUniversallyMeasurable S)
    (hSi : ∀ D E, IsLocallyRegular D → IsLocallyRegular E → (annPair D E ∈ S ↔ NearExtremal δ a D E)) (ω : O) (b : ℕ) (V' : A.Field K ω)
    (V : A.Field K (A.shift^[b] ω)) :
    A.law ω {p | annPair (labelMet ξ (A.kD · ω) (V'.1.levels p) p.2.1 0 b) (labelMet ξ (A.kE · ω) (V'.1.levels p) p.2.2 0 b) ∈ S} =
      V.windowLaw b {p | NearExtremal δ a (V.winD ξ p) (V.winE ξ p)} := by
  have h := Win.transfer hd hξ.le hA b V' V (T := ((fun t : Win.TC d => annPair t.2.1 t.2.2) ⁻¹' S)ᶜ)
    (fun μ _ => (Win.um_preimage (measurable_pair.comp measurable_snd) (fun ν _ => hS ν) μ).compl)
    (Q := fun t => ¬ NearExtremal δ a t.2.1 t.2.2) fun t ht => not_congr (hSi _ _ ht.1 ht.2)
  simp only [not_not] at h
  refine Eq.trans (measure_congr ?_) h.symm
  filter_upwards [Win.ae_reg_lab (ξ := ξ) hA V' 0 b] with p hp
  exact propext (hSi _ _ hp.1 hp.2)

omit [NeZero d] in
theorem noSaving_near {a δ ϱ : ℝ} (hϱ : ϱ = 1) {D E : ExtMetric (Space d)} (h : NoSaving a ϱ 1 δ D E) : NearExtremal δ a D E := by
  subst hϱ
  obtain ⟨Q, s, t, hQ, hR, h4, h8, h1, h2⟩ := h
  refine ⟨Q, s, t, hQ, hR, h4, h8, h1, ?_⟩
  have h3 := (h2 s t le_rfl hQ.1 le_rfl).le
  rwa [ENNReal.ofReal_one, one_mul, one_mul] at h3

/-- The numbers of depths. -/
theorem count_good {J : ℕ} (hJ : 1 ≤ J) {P R : ℕ → Prop} (h : (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ P j} : ℝ) ≤ 4 * (1 / 100) * J)
    (hR : ∀ j, ¬ P j → R j) : (J : ℝ) / 4 ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ R j} := by
  have h1 : Set.ncard (Icc J (2 * J)) ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ P j} + Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ R j} := by
    refine le_trans (Set.ncard_le_ncard (fun j hj => ?_) (((finite_Icc J (2 * J)).subset fun j hj => ⟨hj.1, hj.2.1⟩).union
      ((finite_Icc J (2 * J)).subset fun j hj => ⟨hj.1, hj.2.1⟩))) (Set.ncard_union_le _ _)
    by_cases hP : P j
    exacts [Or.inl ⟨hj.1, hj.2, hP⟩, Or.inr ⟨hj.1, hj.2, hR j hP⟩]
  have h2 : Set.ncard (Icc J (2 * J)) = J + 1 := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_Icc, Nat.card_Icc]; omega
  rw [h2] at h1
  have h3 : (J : ℝ) + 1 ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ P j} + Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ R j} := by exact_mod_cast h1
  have h4 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  linarith

/-- Theorem 11.1 under the assumption (11.1): there is no such system. -/
theorem contradiction (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hS : IsScaleSystem K ξ A Pi) (hN : IsNormalized A Pi) (hne : IsUnequal A Pi) : False := by
  have hA := hS.toIsScaleFamily
  have := hS.probability
  obtain ⟨a, ha, hsav⟩ := savings_along_geodesics hd hξ hq A hA
  obtain ⟨Cb, hCb, hden⟩ := label_event_density hd K
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  obtain ⟨b₀, _, -, -, -, -, hb₀⟩ := NonposCharge.Proofs.Occ.exists_base hR 0
  -- Step 1
  set c : ℝ := 8 * (ξ + 1) * (a + 1) with hc
  have hc0 : 16 ≤ c := by nlinarith
  obtain ⟨δ₀, hδ₀, hcon⟩ := exists_consts (Cb * c * 100) b₀
  set k : ℝ := 4 * ((d : ℝ) + 1) with hk
  have hk0 : 0 ≤ k := by positivity
  obtain ⟨δ', hδ', G, hG, hGP, hrare⟩ := near_extremal_paths_rare hd hξ hq hS hN hne (AQ := a + 1) (K₀ := (4 * k + 1) / (1 / 100)) (ϑ₁ := 1 / 1200) (by linarith)
    (by rw [le_div_iff₀ (by norm_num)]; linarith) ⟨by norm_num, by norm_num⟩ hδ₀
  obtain ⟨b, hb, hb1, hb2⟩ := hcon δ' hδ'
  have hδ1 : δ' < 1 := hδ'.2.trans hδ₀.2
  have hδ0 : 0 < δ' := hδ'.1
  have hε : δ' / c ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩
  have hεδ : 4 * (ξ * (δ' / c)) * (a + 1) ≤ δ' / 2 := by
    have h1 : δ' / 2 = 4 * ((ξ + 1) * (δ' / c)) * (a + 1) := by
      rw [hc]; field_simp; ring
    rw [h1]
    have := hε.1.le
    gcongr
    linarith
  obtain ⟨T, -, hT⟩ := exists_neSet (d := d) (by omega) (δ' / 2) a
  obtain ⟨T', hT'u, hT'⟩ := exists_neSet (d := d) (by omega) δ' (a + 1)
  have V : ∀ ω, A.Field K ω := fun ω => (hA.nonempty_field ω).some
  -- Step 2
  obtain ⟨ω, hω, hJ⟩ := exists_env hS.invariant hG hGP hN
  -- Step 3
  have h3 := hden hξ hq A hA b₀ hb₀ (δ' / c) hε (1 / 100) ⟨by norm_num, by norm_num⟩ b hb (by
      refine le_trans (le_of_eq ?_) hb1
      field_simp) T T' hT'u (fun D' E' hD hE g hg hgT hs => by
      have hw : Continuous fun x => Real.exp (ξ * g x) := Real.continuous_exp.comp (continuous_const.mul hg.continuous)
      have hpos : ∀ x, 0 < Real.exp (ξ * g x) := fun _ => Real.exp_pos _
      have h1 := nearExtremal_tilt hξ hε.1.le (by linarith) ha hεδ hD hE hg.continuous hs
        ((hT _ _ (weylMet_isLocallyRegular hD hw hpos) (weylMet_isLocallyRegular hE hw hpos)).1 hgT)
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h1
      exact (hT' _ _ hD hE).2 h1) V ω
  have hprob : ∀ j : ℕ, b ≤ j → A.shift^[j] ω ∈ G → A.law (A.shift^[j - b] ω) {p' | annPair
      (labelMet ξ (A.kD · (A.shift^[j - b] ω)) ((V (A.shift^[j - b] ω)).1.levels p') p'.2.1 0 b)
      (labelMet ξ (A.kE · (A.shift^[j - b] ω)) ((V (A.shift^[j - b] ω)).1.levels p') p'.2.2 0 b) ∈ T'} ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-((4 * ((d : ℝ) + 1) * ((b : ℝ) + b₀) + 1) / (1 / 100)))) := fun j hj hjG => by
    have e : A.shift^[b] (A.shift^[j - b] ω) = A.shift^[j] ω := by rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hj]
    rw [label_prob hd hξ hA hT'u hT' _ b _ (V _)]
    exact (hrare _ (e ▸ hjG) _ b).trans (ENNReal.ofReal_le_ofReal (hb2 k (1 / 100) hk0 (by norm_num)))
  -- Step 4
  have hκ : ∀ j, (A.kE j ω : ℝ) / A.kD j ω = 1 := fun j => by rw [hω.1 j]; exact div_self (A.kD j ω).2.ne'
  obtain ⟨c', hc', hfin⟩ := hsav ω (V ω) 1 (δ' / 2) one_pos (by linarith) hω.2.1 (by
    filter_upwards [h3, hA.regular ω] with p hp hr R
    refine Eventually.frequently ?_
    filter_upwards [hp R, eventually_ge_atTop (2 * (b + b₀)), eventually_ge_atTop 1] with J h4 h5 h6 x hx
    refine count_good h6 (h4 h5 ?_ x hx) fun j hj => ⟨(hκ j).le, fun hns => hj ?_⟩
    · refine le_trans ?_ (hJ J h6)
      refine Nat.cast_le.2 (Set.ncard_le_ncard (fun j hj => ⟨hj.1, hj.2.1, fun hjG => ?_⟩) ((finite_Icc J (2 * J)).subset fun j hj => ⟨hj.1, hj.2.1⟩))
      exact absurd hj.2.2 (not_lt.2 (hprob j (by have := hj.1; omega) hjG))
    · exact (hT _ _ (affMet_isLocallyRegular hr.1 _ _ _) (affMet_isLocallyRegular hr.2 _ _ _)).2 (noSaving_near (hκ j) hns))
  exact hω.2.2 ((1 - c') * 1) (by linarith [hc'.1]) hfin

end Rig

/-- **Theorem 11.1** (`thm:rigidity`), rigidity, without the assumption (11.1). -/
theorem rigidity (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hS : IsScaleSystem K ξ A Pi) (hN : IsNormalized A Pi) :
    ∀ᵐ ω ∂Pi, ∀ᵐ p ∂A.law ω, p.2.1 = p.2.2 := by
  by_contra h
  obtain ⟨Pi', hS', hN', hne⟩ := Rig.reduce hS hN h
  exact Rig.contradiction hd hξ hq hS' hN' hne

end NonposCharge.Proofs
