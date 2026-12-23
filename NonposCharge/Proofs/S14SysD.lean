import NonposCharge.Proofs.S14SysC
import NonposCharge.Proofs.S12Loc

/-!
# Proposition 14.4 (`prop:axsystem`), fourth part: (S5) and (S6) for `Ē` from the canonical family

* `exists_diag_bar`: there is `ω ∈ 𝔒_*` with `κ_j(ω) = κ'_j(ω) = 2^{χj}` such that `P_ω` is the law of `(W, Ē, Ē)`.
* `law_le`: a statement on the law of `(W, D̄, Ē)` and any version of the fields follows from the statement on the space of noises.
* `cert_noise`, `bounds_noise`: (S5) and (S6) for `(Ē, Ē)` on the space of noises.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Sys14
open S10Loc S10Lim S10Can S10Scl S10Lcl

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X D : Distribution d → LSCMetric (Space d)}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {B B' : Noise d → ExtMetric (Space d)}

/-- `κ_j(ω) = 2^{χj}` for all `ω ∈ 𝔒_*`, by (12.3). -/
theorem canon_kap (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) (ω : S.limitSet ξ) (j : ℕ) :
    (S.canon ξ).kD j ω = twoPow (chi K ξ * j) := by
  obtain ⟨t, ht, h⟩ := exists_kap_limit S _ (Or.inl rfl) ω
  have h1 := (continuous_subtype_val.tendsto _).comp (h j)
  have h2 := ((local_convergence hd hξ hq).2 S (-(j : ℝ))).comp (NNReal.tendsto_coe_atTop.2 ht)
  refine Subtype.ext (tendsto_nhds_unique h1 ?_)
  have e : (2 : ℝ) ^ (-(chi K ξ * -(j : ℝ))) = twoPow (chi K ξ * j) := by rw [mul_neg, neg_neg]; rfl
  rw [e] at h2
  refine h2.congr fun n => ?_
  have e1 : ((t n : ℝ) + -(j : ℝ)).toNNReal = t n - (j : ℝ≥0) := by
    refine NNReal.eq ?_
    rw [Real.coe_toNNReal', NNReal.coe_sub_def, NNReal.coe_natCast, sub_eq_add_neg]
  simp only [Function.comp_apply, e1, Real.toNNReal_coe]
  exact (S.coe_kap hξ _ _).symm

theorem exists_diag_bar (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hD : IsLimitMetric K ξ D) (hB' : IsBar S D B') :
    ∃ ω : S.limitSet ξ, (∀ j, (S.canon ξ).kD j ω = twoPow (chi K ξ * j) ∧ (S.canon ξ).kE j ω = twoPow (chi K ξ * j)) ∧
      (S.canon ξ).law ω = (noiseLaw S).map (trp B' B') := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  obtain ⟨ω₁⟩ := (limitSet_compact hd hξ hq S).1.to_subtype
  obtain ⟨ω, hω, hk⟩ := exists_diag hd hξ hq S ω₁
  refine ⟨ω, fun j => ⟨canon_kap hd hξ hq S ω j, by rw [(hk j).2, canon_kap hd hξ hq S ω₁ j]⟩, ?_⟩
  have hF := aemeasurable_canon hd hξ hq S ω₁.2
  have hfst := canon_fst hd hξ hq S ω₁
  obtain ⟨t, s, ht, hs, h⟩ := ω₁.2
  have h0 : Tendsto (fun n => S.lawWith fun ω => ((S.dMet ξ (t n) ω).fam, (S.dMet ξ (s n) ω).fam)) atTop (𝓝 (ω₁.1.2.2 0)) := by
    have h1 := (((continuous_apply 0).comp (continuous_snd.comp continuous_snd)).tendsto ω₁.1).comp h
    simpa only [Setup.env, Function.comp_def, Nat.cast_zero, tsub_zero] using h1
  have h2 : Tendsto (fun n => S.lawWith fun ω => (S.dMet ξ (t n) ω).fam) atTop (𝓝 ⟨(ω₁.1.2.2 0).toMeasure.map (Prod.map id Prod.fst)⟩) := by
    refine (tendsto_map h0 continuous_fst measurable_fst).congr fun n => ?_
    exact lawWith_map S ((measurable_dMet_fam S hξ.le (t n)).prodMk (measurable_dMet_fam S hξ.le (s n))) (g := Prod.fst) measurable_fst
  have h3 : ∀ᵐ p ∂(ω₁.1.2.2 0).toMeasure, famMet p.2.1 = B' p.1 :=
    ae_of_ae_map (measurable_id.prodMap measurable_fst).aemeasurable (ae_limit_bar hd hξ hq hD hB' ht h2)
  have hs : Measurable fun p : Triple d => ((p.1, p.2.1, p.2.1) : Triple d) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  change ((ω₁.1.2.2 0).toMeasure.map _).map _ = _ at hfst
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hF] at hfst
  rw [hω]
  change ((ω₁.1.2.2 0).toMeasure.map _).map _ = _
  rw [AEMeasurable.map_map_of_aemeasurable hs.aemeasurable hF, ← hfst]
  refine Eq.trans (Measure.map_congr ?_) (Measure.map_map (measurable_trp hB' hB') measurable_fst).symm
  filter_upwards [h3] with p hp
  change (p.1, famMet p.2.1, famMet p.2.1) = (p.1, B' p.1, B' p.1)
  rw [hp]

/-- From the space of noises to the law of `(W, D̄, Ē)`. -/
theorem law_le (hB : IsBar S X B) (hB' : IsBar S D B') (V : Setup K ((noiseLaw S).map (trp B B'))) (hV : V.W = fun v p => p.1 v)
    (R : (ℕ → Space d → ℝ) → ExtMetric (Space d) → ExtMetric (Space d) → Prop) {ε : ℝ≥0∞}
    (h : noiseLaw S {w | ¬ R (fun i => (lev S w i : Space d → ℝ)) (B w) (B' w)} ≤ ε) :
    (noiseLaw S).map (trp B B') {p | ¬ R (V.levels p) p.2.1 p.2.2} ≤ ε := by
  rw [← law_fst hB hB'] at h
  refine le_trans (measure_mono_ae ?_) ((Measure.le_map_apply measurable_fst.aemeasurable _).trans h)
  filter_upwards [ax_lev hB hB' V hV, ax_bar hB hB'] with p h1 h2 h3
  rw [h1, h2.1, h2.2] at h3
  exact h3

/-- From the canonical family to the space of noises. -/
theorem noise_le (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hB' : IsBar S D B') {ω : S.limitSet ξ} (hω : (S.canon ξ).law ω = (noiseLaw S).map (trp B' B'))
    (V : (S.canon ξ).Field K ω) (R : (ℕ → Space d → ℝ) → ExtMetric (Space d) → ExtMetric (Space d) → Prop) {ε : ℝ≥0∞}
    (h : (S.canon ξ).law ω {p | ¬ R (V.1.levels p) p.2.1 p.2.2} ≤ ε) :
    noiseLaw S {w | ¬ R (fun i => (lev S w i : Space d → ℝ)) (B' w) (B' w)} ≤ ε := by
  refine le_trans (Measure.le_map_apply (measurable_trp hB' hB').aemeasurable {p : Triple d | ¬ R (fun i => (lev S p.1 i : Space d → ℝ)) p.2.1 p.2.2}) ?_
  rw [← hω]
  refine (measure_mono_ae ?_).trans h
  filter_upwards [ae_lev_field hd hξ hq S ω V] with p hp hpR
  refine fun h' => hpR ?_
  rw [← hp]; exact h'

/-- **(S5)** for `(Ē, Ē)`. -/
theorem cert_noise (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hD : IsLimitMetric K ξ D) (hB' : IsBar S D B') {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∃ L : ℕ, ∀ b : ℕ, noiseLaw S {w | ¬ LabelCertified ξ (charge K ξ) (fun j => twoPow (chi K ξ * j)) (fun j => twoPow (chi K ξ * j))
      (fun i => (lev S w i : Space d → ℝ)) (B' w) (B' w) L ⊤ 0 b} ≤ ENNReal.ofReal p₀ := by
  obtain ⟨ω, hk, hω⟩ := exists_diag_bar hd hξ hq hD hB'
  have hc := (canonical_scaleFamily hd hξ hq S).1
  obtain ⟨L, hL⟩ := hc.certified p₀ hp₀
  obtain ⟨V, hV⟩ := Setup.exists_setup (hc.noise ω) K
  refine ⟨L, fun b => ?_⟩
  have h := hL ω ⟨V, hV⟩ b
  have e1 : (fun j => (S.canon ξ).kD j ω) = fun j : ℕ => twoPow (chi K ξ * j) := funext fun j => (hk j).1
  have e2 : (fun j => (S.canon ξ).kE j ω) = fun j : ℕ => twoPow (chi K ξ * j) := funext fun j => (hk j).2
  rw [e1, e2] at h
  exact noise_le hd hξ hq hB' hω ⟨V, hV⟩ (fun f D E => LabelCertified ξ (charge K ξ) _ _ f D E L ⊤ 0 b) h

/-- **(S6)** for `(Ē, Ē)`. -/
theorem bounds_noise (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hD : IsLimitMetric K ξ D) (hB' : IsBar S D B') :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ K' : ℝ, 1 ≤ K' → ∃ C : ℝ, 0 < C ∧ ∀ b J : ℕ, 1 ≤ J →
      noiseLaw S {w | ¬ ∀ l : ℕ, J ≤ l → FieldReg ξ (Cs * √K') (labelEta (fun i => (lev S w i : Space d → ℝ)) 0 b) l ∧
        ∀ x ∈ cbox (0 : Space d) 16, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
          ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta (fun i => (lev S w i : Space d → ℝ)) 0 b) l x) ≤
            labelMet ξ (fun j => twoPow (chi K ξ * j)) (fun i => (lev S w i : Space d → ℝ)) (B' w) 0 b (x, y)} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(K' * J))) := by
  obtain ⟨ω, hk, hω⟩ := exists_diag_bar hd hξ hq hD hB'
  have hc := (canonical_scaleFamily hd hξ hq S).1
  obtain ⟨Cs, hCs, hb⟩ := hc.bounds
  obtain ⟨V, hV⟩ := Setup.exists_setup (hc.noise ω) K
  refine ⟨Cs, hCs, fun K' hK' => ?_⟩
  obtain ⟨C, hC, hb⟩ := hb K' hK'
  refine ⟨C, hC, fun b J hJ => ?_⟩
  have h := hb ω ⟨V, hV⟩ b J hJ
  have e1 : (fun j => (S.canon ξ).kD j ω) = fun j : ℕ => twoPow (chi K ξ * j) := funext fun j => (hk j).1
  rw [e1] at h
  refine noise_le hd hξ hq hB' hω ⟨V, hV⟩ (fun f D _ => ∀ l : ℕ, J ≤ l → FieldReg ξ (Cs * √K') (labelEta f 0 b) l ∧
    ∀ x ∈ cbox (0 : Space d) 16, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
      ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta f 0 b) l x) ≤ labelMet ξ (fun j : ℕ => twoPow (chi K ξ * j)) f D 0 b (x, y)) (le_trans (measure_mono ?_) h)
  intro p hp h'
  exact hp fun l hl => ⟨(h' l hl).1, fun x hx y hy => ((h' l hl).2 x hx y hy).1⟩

end NonposCharge.Proofs.Sys14
