import NonposCharge.Proofs.S10CanE
import NonposCharge.Proofs.S09Apx

/-!
# Proposition 10.5 (`prop:canonsystem`): (S5) and (S6) from the parts `PartKey` and `PartCert`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Can
open S10Loc S10Lim

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem tendsto_kap {S : Setup K P} {ω : S.limitSet ξ} {t s : ℕ → ℝ≥0} (h : Tendsto (fun n => S.env ξ (t n) (s n)) atTop (𝓝 ω.1)) (j : ℕ) :
    Tendsto (fun n => S.kap ξ (t n) j) atTop (𝓝 ((S.canon ξ).kD j ω)) ∧ Tendsto (fun n => S.kap ξ (s n) j) atTop (𝓝 ((S.canon ξ).kE j ω)) :=
  ⟨(((continuous_apply j).comp continuous_fst).tendsto ω.1).comp h, (((continuous_apply j).comp (continuous_fst.comp continuous_snd)).tendsto ω.1).comp h⟩

/-- `⌊t_{n_k}⌋ - b → ∞`. -/
theorem tendsto_floor_sub {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop) (b : ℕ) : Tendsto (fun n => ⌊t n⌋₊ - b) atTop atTop :=
  (tendsto_sub_atTop_nat b).comp (tendsto_nat_floor_atTop.comp ht)

/-- `P(A₁ᶜ ∪ A₂ᶜ ∪ A₃ᶜ)` with a null event `A₃ᶜ`. -/
theorem compl_inter_le {A₁ A₂ A₃ : Set Ω} {a : ℝ≥0∞} (h1 : P A₁ᶜ ≤ a) (h2 : P A₂ᶜ ≤ a) (h3 : ∀ᵐ o ∂P, o ∈ A₃) : P (A₁ ∩ A₂ ∩ A₃)ᶜ ≤ a + a := by
  rw [compl_inter, compl_inter]
  refine (measure_union_le _ _).trans ?_
  rw [show P A₃ᶜ = 0 from ae_iff.1 h3, add_zero]
  exact (measure_union_le _ _).trans (add_le_add h1 h2)

/-- The event for the levels of `V` is, up to a null set, the event for the levels which are computed from the noise. -/
theorem law_le_of_lev (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) (ω : S.limitSet ξ) (V : (S.canon ξ).Field K ω)
    (R : (ℕ → Space d → ℝ) → ExtMetric (Space d) → ExtMetric (Space d) → Prop) {ε : ℝ≥0∞}
    (h : (S.canon ξ).law ω {p | ¬ R (fun i => (lev S p.1 i : Space d → ℝ)) p.2.1 p.2.2} ≤ ε) :
    (S.canon ξ).law ω {p | ¬ R (V.1.levels p) p.2.1 p.2.2} ≤ ε := by
  refine (measure_mono_ae ?_).trans h
  filter_upwards [ae_lev_field hd hξ hq S ω V] with p hp hpR
  rw [← hp]; exact hpR

/-- **(S5)** from `PartKey` and `PartCert`. -/
theorem canon_certified.{u} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (hKey : PartKey.{u} K ξ) (hCert : PartCert d ξ) (hd : 3 ≤ d) (hξ : 0 < ξ)
    (hq : charge K ξ ≤ 0) (S : Setup K P) : ∀ p₀ : ℝ, 0 < p₀ → ∃ L : ℕ, ∀ (ω : S.limitSet ξ) (V : (S.canon ξ).Field K ω) (b : ℕ),
      (S.canon ξ).law ω {p | ¬ LabelCertified ξ (charge K ξ) ((S.canon ξ).kD · ω) ((S.canon ξ).kE · ω) (V.1.levels p) p.2.1 p.2.2 L ⊤ 0 b} ≤ ENNReal.ofReal p₀ := by
  intro p₀ hp₀
  obtain ⟨⟨Λ, -, hΛ⟩, -⟩ := certificate_approximations.{u, u} hd K hξ hq
  set p : ℝ := min (p₀ / 2) (1 / 2) with hp
  have hp1 : p ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (half_pos hp₀) one_half_pos, (min_le_right _ _).trans_lt one_half_lt_one⟩
  refine ⟨Λ p, fun ω V b => ?_⟩
  refine law_le_of_lev hd hξ hq S ω V (fun f D E => LabelCertified ξ (charge K ξ) ((S.canon ξ).kD · ω) ((S.canon ξ).kE · ω) f D E (Λ p) ⊤ 0 b) ?_
  obtain ⟨t, s, ht, hs, h⟩ := ω.2
  let A : (ℕ → ℝ≥0) → ℕ → Set Ω := fun t n => {o | LabelCertifiedM ξ (charge K ξ) (S.kap ξ (t n)) (S.kap ξ (t n)) (S.levels o) (S.dMet ξ (t n) o) (S.dMet ξ (t n) o) (Λ p)
    ((⌊t n⌋₊ - b : ℕ) : ℕ∞) 0 b}
  let N : Set Ω := {o | S.levels o = fun i => (lev S (fun v => S.W v o) i : Space d → ℝ)}
  have hA : ∀ t : ℕ → ℝ≥0, Tendsto t atTop atTop → ∀ᶠ n in atTop, P (A t n)ᶜ ≤ ENNReal.ofReal p := fun t ht => by
    filter_upwards [ht.eventually (eventually_ge_atTop ((b + Λ p : ℕ) : ℝ≥0))] with n hn
    exact hΛ p hp1 S 0 b (t n) hn
  refine hKey hd hξ hq S ω t s ht hs h (fun w => Psi ξ (charge K ξ) b (lev S w)) ((measurable_Psi _ _ _).comp (measurable_lev S)) _ (fun n => A t n ∩ A s n ∩ N) ?_
    (fun z D E => LabelCertified ξ (charge K ξ) ((S.canon ξ).kD · ω) ((S.canon ξ).kE · ω) (fun i => (z.1 i : Space d → ℝ)) D E (Λ p) ⊤ 0 b) ?_
  · refine Eventually.frequently ?_
    filter_upwards [hA t ht, hA s hs] with n h1 h2
    refine (compl_inter_le h1 h2 (ae_lev S)).trans ?_
    rw [← ENNReal.ofReal_add hp1.1.le hp1.1.le]
    exact ENNReal.ofReal_le_ofReal (by linarith [min_le_left (p₀ / 2) (1 / 2 : ℝ)])
  · intro n o w D E hn ho hΨ hD hE hlD hlE
    have hf : ∀ i, Tendsto (fun k => lev S (fun v => S.W v (o k)) i) atTop (𝓝 (lev S w i)) := fun i =>
      (((continuous_apply i).comp continuous_fst).tendsto _).comp hΨ
    refine hCert hd hξ (charge K ξ) (Λ p) b (fun k => S.kap ξ (t (n k))) (fun k => S.kap ξ (s (n k))) _ _ (fun k => lev S fun v => S.W v (o k)) (lev S w)
      (fun k => S.dMet ξ (t (n k)) (o k)) (fun k => S.dMet ξ (s (n k)) (o k)) D E (fun k => ⌊t (n k)⌋₊ - b) (fun k => ⌊s (n k)⌋₊ - b)
      ((tendsto_kap h b).1.comp hn) ((tendsto_kap h b).2.comp hn) hf (gRec_of_tendsto hΨ) (fun k => Apx.dMet_isLocallyRegular S ξ _ _)
      (fun k => Apx.dMet_isLocallyRegular S ξ _ _) hD hE hlD hlE ((tendsto_floor_sub ht b).comp hn) ((tendsto_floor_sub hs b).comp hn) (fun k => ?_) (fun k => ?_)
    · have h1 := (ho k).1.1
      have h2 : S.levels (o k) = _ := (ho k).2
      change LabelCertifiedM ξ _ _ _ _ _ _ _ _ _ _ at h1
      rwa [h2] at h1
    · have h1 := (ho k).1.2
      have h2 : S.levels (o k) = _ := (ho k).2
      change LabelCertifiedM ξ _ _ _ _ _ _ _ _ _ _ at h1
      rwa [h2] at h1

/-- **(S6)** from `PartKey`. -/
theorem canon_bounds.{u} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (hKey : PartKey.{u} K ξ) (hd : 3 ≤ d) (hξ : 0 < ξ)
    (hq : charge K ξ ≤ 0) (S : Setup K P) : ∃ Cs : ℝ, 0 < Cs ∧ ∀ K' : ℝ, 1 ≤ K' → ∃ C : ℝ, 0 < C ∧
      ∀ (ω : S.limitSet ξ) (V : (S.canon ξ).Field K ω) (b J : ℕ), 1 ≤ J →
      (S.canon ξ).law ω {p | ¬ ∀ l : ℕ, J ≤ l → FieldReg ξ (Cs * √K') (labelEta (V.1.levels p) 0 b) l ∧
      ∀ x ∈ cbox (0 : Space d) 16, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
        ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta (V.1.levels p) 0 b) l x) ≤
            labelMet ξ ((S.canon ξ).kD · ω) (V.1.levels p) p.2.1 0 b (x, y) ∧
          ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta (V.1.levels p) 0 b) l x) ≤
            labelMet ξ ((S.canon ξ).kE · ω) (V.1.levels p) p.2.2 0 b (x, y)} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(K' * J))) := by
  obtain ⟨-, Cs, hCs, hB⟩ := certificate_approximations.{u, u} hd K hξ hq
  refine ⟨Cs, hCs, fun K' hK' => ?_⟩
  obtain ⟨C, hC⟩ := hB K' hK'
  set C' : ℝ := max (2 * C) 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  refine ⟨C', by linarith, fun ω V b J hJ => ?_⟩
  refine law_le_of_lev hd hξ hq S ω V (fun f D E => ∀ l : ℕ, J ≤ l → FieldReg ξ (Cs * √K') (labelEta f 0 b) l ∧
      ∀ x ∈ cbox (0 : Space d) 16, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
        ENNReal.ofReal (C'⁻¹ * uFun ξ (charge K ξ) (labelEta f 0 b) l x) ≤ labelMet ξ ((S.canon ξ).kD · ω) f D 0 b (x, y) ∧
          ENNReal.ofReal (C'⁻¹ * uFun ξ (charge K ξ) (labelEta f 0 b) l x) ≤ labelMet ξ ((S.canon ξ).kE · ω) f E 0 b (x, y)) ?_
  obtain ⟨t, s, ht, hs, h⟩ := ω.2
  let A : (ℕ → ℝ≥0) → ℕ → Set Ω := fun t n => {ω | (∀ l : ℕ, J ≤ l → FieldReg ξ (Cs * √K') (labelEta (S.levels ω) 0 b) l) ∧
        ∀ l : ℕ, J ≤ l → ((b + l : ℕ) : ℝ≥0) ≤ t n → ∀ x ∈ cbox (0 : Space d) 17, ∀ y,
          y ∉ obox x (3 * (2 : ℝ) ^ (-(l : ℝ))) →
          ENNReal.ofReal ((2 : ℝ) ^ ((l : ℝ) / 100) * uFun ξ (charge K ξ) (labelEta (S.levels ω) 0 b) l x) ≤
            labelMet ξ (S.kap ξ (t n)) (S.levels ω) (S.dMet ξ (t n) ω) 0 b (x, y)}
  let N : Set Ω := {o | S.levels o = fun i => (lev S (fun v => S.W v o) i : Space d → ℝ)}
  have hA : ∀ t : ℕ → ℝ≥0, Tendsto t atTop atTop → ∀ᶠ n in atTop, P (A t n)ᶜ ≤ ENNReal.ofReal (C' / 2 * (2 : ℝ) ^ (-(K' * J))) := fun t ht => by
    filter_upwards [ht.eventually (eventually_ge_atTop ((b : ℕ) : ℝ≥0))] with n hn
    refine (hC S 0 b J (t n) hJ hn).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos two_pos _).le))
    linarith [le_max_left (2 * C) 1]
  refine hKey hd hξ hq S ω t s ht hs h (fun w => lev S w) (measurable_lev S) _ (fun n => A t n ∩ A s n ∩ N) ?_
    (fun z D E => ∀ l : ℕ, J ≤ l → FieldReg ξ (Cs * √K') (labelEta (fun i => (z i : Space d → ℝ)) 0 b) l ∧
      ∀ x ∈ cbox (0 : Space d) 16, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
        ENNReal.ofReal (C'⁻¹ * uFun ξ (charge K ξ) (labelEta (fun i => (z i : Space d → ℝ)) 0 b) l x) ≤ labelMet ξ ((S.canon ξ).kD · ω) (fun i => (z i : Space d → ℝ)) D 0 b (x, y) ∧
          ENNReal.ofReal (C'⁻¹ * uFun ξ (charge K ξ) (labelEta (fun i => (z i : Space d → ℝ)) 0 b) l x) ≤ labelMet ξ ((S.canon ξ).kE · ω) (fun i => (z i : Space d → ℝ)) E 0 b (x, y)) ?_
  · refine Eventually.frequently ?_
    filter_upwards [hA t ht, hA s hs] with n h1 h2
    refine (compl_inter_le h1 h2 (ae_lev S)).trans (le_of_eq ?_)
    have h3 : 0 ≤ C' / 2 * (2 : ℝ) ^ (-(K' * J)) := by positivity
    rw [← ENNReal.ofReal_add h3 h3]
    congr 1; ring
  · intro n o w D E hn ho hΨ hD hE hlD hlE l hl
    have hf : ∀ i, Tendsto (fun k => lev S (fun v => S.W v (o k)) i) atTop (𝓝 (lev S w i)) := tendsto_pi_nhds.1 hΨ
    have hN : ∀ k, S.levels (o k) = fun i => (lev S (fun v => S.W v (o k)) i : Space d → ℝ) := fun k => (ho k).2
    have hle : C'⁻¹ ≤ (2 : ℝ) ^ ((l : ℝ) / 100) := (inv_le_one_of_one_le₀ hC'1).trans (Real.one_le_rpow one_le_two (by positivity))
    have low : ∀ (r : ℕ → ℝ≥0) (κ₀ : ℕ → PosReal) (D₀ : ExtMetric (Space d)), Tendsto r atTop atTop → (∀ k, o k ∈ A r (n k)) →
        Tendsto (fun m => S.kap ξ (r m) b) atTop (𝓝 (κ₀ b)) → EpiLim (fun k => S.dMet ξ (r (n k)) (o k)) D₀ →
        ∀ x ∈ cbox (0 : Space d) 16, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
          ENNReal.ofReal (C'⁻¹ * uFun ξ (charge K ξ) (labelEta (fun i => (lev S w i : Space d → ℝ)) 0 b) l x) ≤
            labelMet ξ κ₀ (fun i => (lev S w i : Space d → ℝ)) D₀ 0 b (x, y) := fun r κ₀ D₀ hr hor hκ hlim => by
      refine lower_limit hf (κ := fun k => S.kap ξ (r (n k))) (hκ.comp hn) hlim ?_
      filter_upwards [(hr.comp hn).eventually (eventually_ge_atTop ((b + l : ℕ) : ℝ≥0))] with k hk x hx y hy
      have h1 := (hor k).2 l hl hk x hx y hy
      rw [hN k] at h1
      refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle ?_)) h1
      exact mul_nonneg (Real.rpow_pos_of_pos two_pos _).le (Real.exp_pos _).le
    refine ⟨fieldReg_limit hf fun k => ?_, fun x hx y hy => ⟨low t _ D ht (fun k => (ho k).1.1) (tendsto_kap h b).1 hlD x hx y hy,
      low s _ E hs (fun k => (ho k).1.2) (tendsto_kap h b).2 hlE x hx y hy⟩⟩
    have h1 := (ho k).1.1.1 l hl
    rwa [hN k] at h1

end NonposCharge.Proofs.S10Can
