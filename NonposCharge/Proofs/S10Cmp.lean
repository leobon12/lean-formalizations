import NonposCharge.Proofs.S10Canon
import NonposCharge.Proofs.S10One

/-!
# Proposition 10.9 (`prop:canoncomp`): bounds for the optimal constant of the canonical scale family

If `E ≤ c D` almost surely, then `𝖳_E ≤ c 𝖳_D`, and `E[1/𝖳_D] = E[1/𝖳_E] = 1` gives `1 ≤ c` (`one_le_of_le`). This is the lower bound for `C_*`.
For the upper bound take `R̄ = 2C₀`: if at least half of the ratios `κ'_j/κ_j`, `j ∈ [J,2J]`, were `≥ 2C₀` for arbitrarily large `J`, then Proposition 10.6 for the element with `D` and `E`
interchanged would give `D ≤ ½E`, which contradicts the first step. So Proposition 10.6 gives `E ≤ 2C₀² D`.
`C₀` is chosen for one setup; `limitSet_eq` shows that `𝔒_*` is the same set for all setups.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

namespace S10Cmp

/-! ### Comparison of the shell distances -/

theorem intDist_le_mul {D E : ExtMetric (Space d)} {c : ℝ} (hc : 0 < c) (h : ∀ x y, E (x, y) ≤ ENNReal.ofReal c * D (x, y))
    (U : Set (Space d)) (x y : Space d) : intDist E U x y ≤ ENNReal.ofReal c * intDist D U x y := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  rw [mul_comm, ← ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top]
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨l, P, hl, hPU, h0, h1, hla, hlip⟩ := exists_unit_path ha
  have hL : LipschitzOnWith c.toNNReal (E.pt ∘ P) (Icc 0 l) := fun s hs s' hs' => by
    rw [edist_dist s, Real.dist_eq]
    exact (h (P s) (P s')).trans (mul_le_mul' le_rfl (hlip s hs s' hs'))
  have hlen : E.len P 0 l ≤ ENNReal.ofReal c * ENNReal.ofReal l := by
    have h2 := hL.comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) l) (mapsTo_id _)
    rwa [eVariationOn_id_Icc, sub_zero] at h2
  rw [ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top, mul_comm]
  have h3 : intDist E U (P 0) (P l) ≤ E.len P 0 l := intDist_le_len ⟨hl, hL.continuousOn⟩ hPU
  rw [h0, h1] at h3
  exact h3.trans (hlen.trans (mul_le_mul' le_rfl hla.le))

theorem shellDist_le_mul {D E : ExtMetric (Space d)} {c : ℝ} (hc : 0 < c) (h : ∀ x y, E (x, y) ≤ ENNReal.ofReal c * D (x, y)) :
    shellDist E ≤ ENNReal.ofReal c * shellDist D := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  rw [mul_comm, ← ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
  rw [ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top, mul_comm]
  exact ((iInf₂_le x hx).trans (iInf₂_le y hy)).trans (intDist_le_mul hc h _ x y)

/-- `E ≤ c D` almost surely and `E[1/𝖳_D] = E[1/𝖳_E] = 1` give `1 ≤ c`. -/
theorem one_le_of_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {D E : Y → ExtMetric (Space d)} (hD : ∫⁻ p, (shellDist (D p))⁻¹ ∂μ = 1)
    (hE : ∫⁻ p, (shellDist (E p))⁻¹ ∂μ = 1) {c : ℝ} (hc : 0 < c) (h : ∀ᵐ p ∂μ, ∀ x y, E p (x, y) ≤ ENNReal.ofReal c * D p (x, y)) : 1 ≤ c := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have h1 : ∫⁻ p, (shellDist (D p))⁻¹ ∂μ ≤ ∫⁻ p, ENNReal.ofReal c * (shellDist (E p))⁻¹ ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [h] with p hp
    have h2 := ENNReal.inv_le_inv.2 (shellDist_le_mul hc hp)
    rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top)] at h2
    calc (shellDist (D p))⁻¹ = ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * (shellDist (D p))⁻¹) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl h2
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hD, hE, mul_one] at h1
  exact ENNReal.one_le_ofReal.1 h1

/-! ### `𝔒_*` does not depend on the setup -/

section Setups
open S10Lim S10Loc S10Can S10Scl

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}

theorem lawWith_eq (S : Setup K P) (S' : Setup K P') (hξ : 0 ≤ ξ) (t s : ℝ≥0) :
    S'.lawWith (fun ω => ((S'.dMet ξ t ω).fam, (S'.dMet ξ s ω).fam)) =
      ⟨(noiseLaw S).map fun w => (w, ((setup₀ S).dMet ξ t w).fam, ((setup₀ S).dMet ξ s w).fam)⟩ := by
  refine NoiseLaw.ext ?_
  have hm : Measurable fun w : Noise d => (w, ((setup₀ S).dMet ξ t w).fam, ((setup₀ S).dMet ξ s w).fam) :=
    measurable_id.prodMk ((measurable_dMet_fam (setup₀ S) hξ t).prodMk (measurable_dMet_fam (setup₀ S) hξ s))
  refine Eq.trans ?_ (congrArg (Measure.map fun w : Noise d => (w, ((setup₀ S).dMet ξ t w).fam, ((setup₀ S).dMet ξ s w).fam)) (noiseLaw_eq S S'))
  change _ = Measure.map _ (P'.map fun ω v => S'.W v ω)
  rw [Measure.map_map hm (measurable_noise S')]
  have hs : ∀ t : ℝ≥0, ∀ᵐ ω ∂P', S'.dMet ξ t ω = (setup₀ S).dMet ξ t fun v => S'.W v ω := fun t => by
    filter_upwards [ae_sharp S' (setup₀ S) (measurable_noise S').aemeasurable (noiseLaw_eq S S') (fun v ω => by rw [setup₀_W]) t] with ω h
    rw [Setup.dMet, Setup.dMet, h, S'.a_eq (setup₀ S)]
  refine Measure.map_congr ?_
  filter_upwards [hs t, hs s] with ω h1 h2
  simp only [Function.comp_apply, h1, h2]

theorem env_eq (S : Setup K P) (S' : Setup K P') (hξ : 0 ≤ ξ) (t s : ℝ≥0) : S'.env ξ t s = S.env ξ t s := by
  have hk : ∀ t, S'.kap ξ t = S.kap ξ t := fun t => funext fun j => by rw [Setup.kap, Setup.kap, S'.a_eq S, S'.a_eq S]
  refine Prod.ext (hk t) (Prod.ext (hk s) (funext fun j => ?_))
  exact (lawWith_eq S S' hξ _ _).trans (lawWith_eq S S hξ _ _).symm

theorem limitSet_eq (S : Setup K P) (S' : Setup K P') (hξ : 0 ≤ ξ) : S'.limitSet ξ = S.limitSet ξ := by
  simp only [Setup.limitSet, env_eq S S' hξ]

end Setups

/-! ### One setup -/

/-- Among the `j ∈ [J,2J]` a fourth at least has ratio `≤ r`, or a fourth at least has inverse ratio `≤ r⁻¹`. -/
theorem count_or (a b : ℕ → PosReal) {r : ℝ} (hr : 0 < r) (J : ℕ) :
    (J : ℝ) / 4 ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (b j : ℝ) / a j ≤ r} ∨
      (J : ℝ) / 4 ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (a j : ℝ) / b j ≤ r⁻¹} := by
  have hsub : Icc J (2 * J) ⊆ {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (b j : ℝ) / a j ≤ r} ∪ {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (a j : ℝ) / b j ≤ r⁻¹} := by
    intro j hj
    rcases le_total ((b j : ℝ) / a j) r with h | h
    · exact Or.inl ⟨hj.1, hj.2, h⟩
    · refine Or.inr ⟨hj.1, hj.2, ?_⟩
      rw [← inv_div]
      exact inv_anti₀ hr h
  have hfin : ({j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (b j : ℝ) / a j ≤ r} ∪ {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (a j : ℝ) / b j ≤ r⁻¹}).Finite :=
    (finite_Icc J (2 * J)).subset (union_subset (fun j h => ⟨h.1, h.2.1⟩) fun j h => ⟨h.1, h.2.1⟩)
  have h1 := (ncard_le_ncard hsub hfin).trans (ncard_union_le _ _)
  have h2 : (Icc J (2 * J)).ncard = J + 1 := by
    rw [← Finset.coe_Icc, ncard_coe_finset, Nat.card_Icc]; omega
  rw [h2] at h1
  have h3 : (J : ℝ) + 1 ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (b j : ℝ) / a j ≤ r} +
      Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (a j : ℝ) / b j ≤ r⁻¹} := by exact_mod_cast h1
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  by_contra! h4
  linarith [h4.1, h4.2]

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

theorem one_le_of_leMul (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (ω : S.limitSet ξ) {c : ℝ} (hc : 0 < c) (h : ∀ᵐ p ∂(S.canon ξ).law ω, LeMul c p) : 1 ≤ c := by
  have h2 := ((canonical_scaleFamily hd hξ hq S).2.2 ω).2
  exact one_le_of_le (D := fun p : Triple d => p.2.1) (E := fun p => p.2.2) (h2 _ (Or.inl rfl)).2 (h2 _ (Or.inr rfl)).2 hc h

theorem exists_leMul (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ω : S.limitSet ξ, ∀ᵐ p ∂(S.canon ξ).law ω, LeMul C p := by
  obtain ⟨C₀, hC₀, h⟩ := one_sided_comparison hd hξ hq (S.canon ξ) (canonical_scaleFamily hd hξ hq S).1
  refine ⟨C₀ * (2 * C₀), by positivity, fun ω => h ω (2 * C₀) (by positivity) ?_⟩
  have hor : ∃ᶠ J : ℕ in atTop, (J : ℝ) / 4 ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ((S.canon ξ).kE j ω : ℝ) / (S.canon ξ).kD j ω ≤ 2 * C₀} ∨
      (J : ℝ) / 4 ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ((S.canon ξ).kD j ω : ℝ) / (S.canon ξ).kE j ω ≤ (2 * C₀)⁻¹} :=
    Frequently.of_forall fun J => count_or (fun j => (S.canon ξ).kD j ω) (fun j => (S.canon ξ).kE j ω) (by positivity) J
  refine (frequently_or_distrib.1 hor).resolve_right fun hbad => ?_
  obtain ⟨ω', -, hk⟩ := ((canonical_scaleFamily hd hξ hq S).2.2 ω).1
  have h1 := one_le_of_leMul hd hξ hq S ω' (by positivity) (h ω' (2 * C₀)⁻¹ (by positivity) (by simpa only [(hk _).1, (hk _).2] using hbad))
  have h2 : C₀ * (2 * C₀)⁻¹ = 1 / 2 := by field_simp
  rw [h2] at h1
  norm_num at h1

end S10Cmp

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- **Proposition 10.9** (`prop:canoncomp`), bounds for the optimal constant of the canonical scale family. `C₁` does not depend on the setup. -/
theorem optimal_constant_bounds (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ω : S.limitSet ξ),
      (S.canon ξ).Cstar ω ∈ Icc (ENNReal.ofReal C₁⁻¹) (ENNReal.ofReal C₁) := by
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (by omega : 1 ≤ d) K
  obtain ⟨C, hC, h⟩ := S10Cmp.exists_leMul hd hξ hq S₀
  refine ⟨C + 1, by positivity, fun {Ω} _ {P} S ω => ⟨?_, ?_⟩⟩
  · refine le_iInf₂ fun c hc => le_iInf fun hle => ENNReal.ofReal_le_ofReal ?_
    exact (inv_le_one_of_one_le₀ (by linarith)).trans (S10Cmp.one_le_of_leMul hd hξ hq S ω (by exact_mod_cast hc) hle)
  · obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (lt_add_one C)
    have hω : ω.1 ∈ S₀.limitSet ξ := S10Cmp.limitSet_eq S₀ S hξ.le ▸ ω.2
    have hle : ∀ᵐ p ∂(S.canon ξ).law ω, LeMul c p := by
      have h1 : ∀ᵐ p ∂(S.canon ξ).law ω, LeMul C p := h ⟨ω.1, hω⟩
      filter_upwards [h1] with p hp x y
      exact (hp x y).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hc1.le) le_rfl)
    exact (iInf₂_le c (by exact_mod_cast hC.trans hc1)).trans ((iInf_le _ hle).trans (ENNReal.ofReal_le_ofReal hc2.le))

end NonposCharge.Proofs
