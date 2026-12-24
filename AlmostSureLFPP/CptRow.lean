import AlmostSureLFPP.CptDet
import AlmostSureLFPP.CptRat
import AlmostSureLFPP.RwsDef
import NonposCharge.Proofs.S14Unq
import NonposCharge.Proofs.S16Chn

/-!
# Step C8, third file: the laws and the numbers of the limits of rows

The rows are those of `RwsDef.lean` (`Rws.rowSet`): the depths `t n` satisfy `vk (ρ (m n)) / t n → 0`.
* `measurable_row`: the metrics of a row are random variables; `ae_first`: under a limit of the laws of `(W, D̄, N_n)` the first metric is `D̄(W)`.
* `ae_good`: under the law `P_e` of a limit `e` almost surely `p.2.1 = D̄(p.1)` and `C⁻¹D ≤ E ≤ CD`.
* `law_le`: from the space of noises to `P_e`.
* `ratio`: `κ^D_b(e) = 2^{χb}` and `κ^E_b(e)/2^{χb} ∈ [C₃⁻¹, C₃]`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Cpt
variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Laws -/

open S10Loc S10Lim S10Can S10Scl S10Lcl Sys14

theorem measurable_finF (S : Setup K P) (θ : Bool) (o : Option (Mollifier d)) (t : ℝ≥0) : Measurable (finF S θ o t) := by
  match θ, o with
  | false, none => exact S.measurable_sharp t
  | true, none => exact S.measurable_sharp t
  | false, some κ => exact (measurable_mollifiedField κ (dep t)).comp (HigherDimLQGMetric.measurable_ofCont.comp (S.measurable_sharp t))
  | true, some κ => exact (measurable_mollifiedField κ (dep t)).comp S.fine.measurable

/-- the cutoff metrics of a row are random variables -/
theorem measurable_row (S : Setup K P) (θ : Bool) (o : Option (Mollifier d)) (t : ℝ≥0) {ψ : ℝ} (hψ : 0 ≤ ψ) (a : ℝ) : Measurable fun ω => (pathMet ψ (nfld ψ a (finF S θ o t ω))).fam := by
  have e : ∀ φ : C(Space d, ℝ), smulMet 1 (pathMet ψ φ) = pathMet ψ φ := fun φ => ExtMetric.ext fun p => by
    rw [show p = (p.1, p.2) from rfl, smulMet_apply]; simp
  have h := (continuous_dMet_fam (d := d) 1 hψ).measurable
  simp only [e] at h
  exact h.comp ((measurable_finF S θ o t).sub_const _)

theorem aemeasurable_bar {D : Distribution d → LSCMetric (Space d)} {S : Setup K P} {B : Noise d → ExtMetric (Space d)} (hB : IsBar S D B) : AEMeasurable (fun ω => (S.barMet D ω).fam) P :=
  ⟨fun ω => (B fun v => S.W v ω).fam, measurable_fam.comp (hB.measurable.comp (measurable_noise S)), (hB.ae_setup S).mono fun _ h => congrArg ExtMetric.fam h⟩

/-- Under a limit of the laws of `(W, D̄, N_n)` the first metric is `D̄(W)`; the limit is a probability measure. -/
theorem ae_first {D : Distribution d → LSCMetric (Space d)} {S : Setup K P} {B : Noise d → ExtMetric (Space d)} (hB : IsBar S D B) {N : ℕ → Ω → FamLSC d} (hN : ∀ n, Measurable (N n)) {ν : NoiseLaw d (FamLSC d × FamLSC d)}
    (h : Tendsto (fun n => S.lawWith fun ω => ((S.barMet D ω).fam, N n ω)) atTop (𝓝 ν)) : IsProbabilityMeasure ν.toMeasure ∧ ∀ᵐ q ∂ν.toMeasure, q.2.1 = (B q.1).fam := by
  have := compactSpace_famLSC (d := d)
  have := metrizableSpace_famLSC (d := d)
  have := borelSpace_famLSC (d := d)
  have := secondCountable_of_compact (FamLSC d)
  have := S10Can.std (d := d)
  have := S.isProbabilityMeasure
  have hν : IsProbabilityMeasure ν.toMeasure := isProbabilityMeasure_of_tendsto (fun n => S.isProbabilityMeasure_lawWith ((aemeasurable_bar hB).prodMk (hN n).aemeasurable)) h
  refine ⟨hν, ?_⟩
  have hW := measurable_noise S
  have h1 := tendsto_map h continuous_fst measurable_fst
  have h2 : (fun n => (⟨(S.lawWith fun ω => ((S.barMet D ω).fam, N n ω)).toMeasure.map (Prod.map id Prod.fst)⟩ : NoiseLaw d (FamLSC d))) = fun _ => ⟨(noiseLaw S).map fun w => (w, (B w).fam)⟩ := by
    funext n
    have hm : AEMeasurable (fun ω => ((fun v => S.W v ω : Noise d), (S.barMet D ω).fam, N n ω)) P := hW.aemeasurable.prodMk ((aemeasurable_bar hB).prodMk (hN n).aemeasurable)
    refine NoiseLaw.ext ?_
    have e1 : (S.lawWith fun ω => ((S.barMet D ω).fam, N n ω)).toMeasure = P.map fun ω => ((fun v => S.W v ω : Noise d), (S.barMet D ω).fam, N n ω) := rfl
    have hg : Measurable fun w : Noise d => (w, (B w).fam) := measurable_id.prodMk (measurable_fam.comp hB.measurable)
    rw [e1, AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap measurable_fst).aemeasurable hm, noiseLaw, Measure.map_map hg hW]
    refine Measure.map_congr ?_
    filter_upwards [hB.ae_setup S] with ω hω
    simp only [Function.comp_apply, Prod.map_apply, id, hω]
  rw [h2] at h1
  have hg : Measurable fun w : Noise d => (w, (B w).fam) := measurable_id.prodMk (measurable_fam.comp hB.measurable)
  have h3 := limit_unique (ν := ⟨ν.toMeasure.map (Prod.map id Prod.fst)⟩) (ν' := ⟨(noiseLaw S).map fun w => (w, (B w).fam)⟩) h1 tendsto_const_nhds
  have h4 : ∀ᵐ q ∂(noiseLaw S).map fun w => (w, (B w).fam), q.2 = (B q.1).fam :=
    (ae_map_iff hg.aemeasurable (measurableSet_eq_fun measurable_snd (measurable_fam.comp (hB.measurable.comp measurable_fst)))).2 (Eventually.of_forall fun _ => rfl)
  change ν.toMeasure.map (Prod.map id Prod.fst) = (noiseLaw S).map fun w => (w, (B w).fam) at h3
  rw [← h3] at h4
  exact ae_of_ae_map (measurable_id.prodMap measurable_fst).aemeasurable h4

/-- the map which defines the laws of the canonical data -/
def fmap (p : Noise d × FamLSC d × FamLSC d) : Triple d := (p.1, famMet p.2.1, famMet p.2.2)

/-- Under `P_e` almost surely `D = D̄(W)` and `E` is comparable with `D`. -/
theorem ae_good {S : Setup K P} {D : Distribution d → LSCMetric (Space d)} {B : Noise d → ExtMetric (Space d)} (hB : IsBar S D B) {ν : NoiseLaw d (FamLSC d × FamLSC d)} {C : ℝ} (hC : 1 ≤ C)
    (h1 : ∀ᵐ q ∂ν.toMeasure, q.2.1 = (B q.1).fam)
    (h2 : ∀ᵐ q ∂ν.toMeasure, IsLocallyRegular (famMet q.2.1) ∧ IsLocallyRegular (famMet q.2.2) ∧ IsOuterLimit (famMet q.2.1) q.2.1 ∧ IsOuterLimit (famMet q.2.2) q.2.2 ∧
      ∀ x, famMet q.2.2 x ≤ ENNReal.ofReal C * famMet q.2.1 x ∧ famMet q.2.1 x ≤ ENNReal.ofReal C * famMet q.2.2 x) :
    ∀ᵐ p ∂ν.toMeasure.map fmap, p.2.1 = B p.1 ∧ Le p.2.2 C p.2.1 ∧ Le p.2.1 C p.2.2 := by
  have := S10Can.std (d := d)
  have hF : AEMeasurable (fmap (d := d)) ν.toMeasure := measurable_fst.aemeasurable.prodMk
    ((aemeasurable_famMet (measurable_fst.comp measurable_snd) (h2.mono fun q h => ⟨h.1, S10Loc.famMet_fam h.1 h.2.2.1⟩)).prodMk
      (aemeasurable_famMet (measurable_snd.comp measurable_snd) (h2.mono fun q h => ⟨h.2.1, S10Loc.famMet_fam h.2.1 h.2.2.2.1⟩)))
  let c : PosReal := ⟨C, by linarith⟩
  have m1 : Measurable fun p : Triple d => p.2.1 := measurable_fst.comp measurable_snd
  have m2 : Measurable fun p : Triple d => p.2.2 := measurable_snd.comp measurable_snd
  have hG : MeasurableSet {p : Triple d | (IsLocallyRegular p.2.1 ∧ IsLocallyRegular p.2.2) ∧ p.2.1.fam = (B p.1).fam ∧ (p.2.1, p.2.2) ∈ Nor.leSet d c ∧ (p.2.2, p.2.1) ∈ Nor.leSet d c} :=
    ((m1 measurableSet_isLocallyRegular).inter (m2 measurableSet_isLocallyRegular)).inter ((measurableSet_eq_fun (measurable_fam.comp m1) (measurable_fam.comp (hB.measurable.comp measurable_fst))).inter
      (((m1.prodMk m2) (Nor.measurableSet_leSet c)).inter ((m2.prodMk m1) (Nor.measurableSet_leSet c))))
  have h3 : ∀ᵐ p ∂ν.toMeasure.map fmap, (IsLocallyRegular p.2.1 ∧ IsLocallyRegular p.2.2) ∧ p.2.1.fam = (B p.1).fam ∧ (p.2.1, p.2.2) ∈ Nor.leSet d c ∧ (p.2.2, p.2.1) ∈ Nor.leSet d c := by
    refine (ae_map_iff hF hG).2 ?_
    filter_upwards [h1, h2] with q e1 e2
    refine ⟨⟨e2.1, e2.2.1⟩, ?_, (Nor.mem_leSet_iff e2.1 e2.2.1).2 fun x y => (e2.2.2.2.2 (x, y)).1, (Nor.mem_leSet_iff e2.2.1 e2.1).2 fun x y => (e2.2.2.2.2 (x, y)).2⟩
    change (famMet q.2.1).fam = (B q.1).fam
    rw [e1, NonposCharge.famMet_fam (hB.regular _)]
  filter_upwards [h3] with p hp
  obtain ⟨⟨r1, r2⟩, h5, h6, h7⟩ := hp
  refine ⟨?_, (Nor.mem_leSet_iff r1 r2).1 h6, (Nor.mem_leSet_iff r2 r1).1 h7⟩
  rw [← NonposCharge.famMet_fam r1, h5, NonposCharge.famMet_fam (hB.regular _)]

/-- From the space of noises to a law `μ` on triples with versions `V` of the fields. -/
theorem law_le (S : Setup K P) {μ : Measure (Triple d)} (V : Setup K μ) (hV : V.W = fun v p => p.1 v) (R₀ : (ℕ → Space d → ℝ) → Noise d → Prop) (R : (ℕ → Space d → ℝ) → Triple d → Prop) {G : Triple d → Prop} (hG : ∀ᵐ p ∂μ, G p) {G' : Noise d → Prop}
    (hG' : ∀ᵐ w ∂noiseLaw S, G' w) (hR : ∀ f p, G p → G' p.1 → R₀ f p.1 → R f p) {ε : ℝ≥0∞} (h : noiseLaw S {w | ¬ R₀ (fun i => (lev S w i : Space d → ℝ)) w} ≤ ε) : μ {p | ¬ R (V.levels p) p} ≤ ε := by
  have hf : μ.map Prod.fst = noiseLaw S := by
    rw [← noiseLaw_eq S V, noiseLaw]; congr 1; funext p v; rw [hV]
  rw [← hf] at h hG'
  refine le_trans (measure_mono_ae ?_) ((Measure.le_map_apply measurable_fst.aemeasurable _).trans h)
  filter_upwards [hG, ae_of_ae_map measurable_fst.aemeasurable hG', ae_levels V (setup₀ S) measurable_fst.aemeasurable hf fun v p => by rw [setup₀_W, hV]] with p h1 h2 h3 h4
  refine fun h5 => h4 (hR _ p h1 h2 ?_)
  have e : V.levels p = fun i => (lev S p.1 i : Space d → ℝ) := by
    funext i x
    exact congrArg (fun g : C(Space d, ℝ) => g x) (h3 i)
  rw [e]; exact h5

/-! ### The numbers -/

theorem ratio {S : Setup K P} {θ : Bool} {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} {o : ℕ → Option (Mollifier d)} {a : ℕ → Scale → ℝ} {ρ v : ℕ → ℝ} {Λ p₀ C₃ v₁ : ℝ} (hq : charge K ψ = q) (hΛ : 1 ≤ Λ) (hv₁ : 1 ≤ v₁) {W : World (d := d) P}
    (hF : ∀ n, W.Fam (o n) ψ (a n) D (ρ n) Λ p₀ (v n))
    (H : ∀ b : ℕ, ∃ v₂ : ℝ, ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v - b → v₂ ≤ v → kap ψ q a v b ≤ C₃ ∧ (kap ψ q a v b)⁻¹ ≤ C₃)
    {e : Env d} (he : e ∈ Rws.rowSet S θ ψ D o a ρ v) (b : ℕ) :
    e.1 b = twoPow (chi K ψ * b) ∧ (e.2.1 b : ℝ) ≤ C₃ * twoPow (chi K ψ * b) ∧ (twoPow (chi K ψ * b) : ℝ) ≤ C₃ * e.2.1 b := by
  obtain ⟨m, t, hm, ht, hρ, hv, h⟩ := he
  have hu : (0 : ℝ) < twoPow (chi K ψ * b) := (twoPow (chi K ψ * b)).2
  have l1 : Tendsto (fun n => (row S θ ψ D (o (m n)) (a (m n)) (t n)).1 b) atTop (𝓝 (e.1 b)) := (((continuous_apply b).comp continuous_fst).tendsto e).comp h
  have l2 : Tendsto (fun n => ((row S θ ψ D (o (m n)) (a (m n)) (t n)).2.1 b : ℝ)) atTop (𝓝 (e.2.1 b : ℝ)) := (continuous_subtype_val.tendsto _).comp ((((continuous_apply b).comp (continuous_fst.comp continuous_snd)).tendsto e).comp h)
  refine ⟨tendsto_nhds_unique l1 tendsto_const_nhds, ?_⟩
  obtain ⟨v₂, H⟩ := H b
  have ht' : Tendsto (fun n => (t n : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 ht
  have key : ∀ᶠ n in atTop, ((row S θ ψ D (o (m n)) (a (m n)) (t n)).2.1 b : ℝ) ≤ C₃ * twoPow (chi K ψ * b) ∧ (twoPow (chi K ψ * b) : ℝ) ≤ C₃ * ((row S θ ψ D (o (m n)) (a (m n)) (t n)).2.1 b : ℝ) := by
    filter_upwards [ht'.eventually (eventually_ge_atTop (max v₂ (2 * b + 1))), hρ.eventually (gt_mem_nhds (show 0 < 1 / (2 * v₁) by positivity))] with n h1 h2
    have h3 : v₂ ≤ t n := (le_max_left _ _).trans h1
    have h4 : 2 * (b : ℝ) + 1 ≤ t n := (le_max_right _ _).trans h1
    have hb : (0 : ℝ) ≤ b := b.cast_nonneg
    have ht0 : (0 : ℝ) < t n := by linarith
    rw [div_lt_div_iff₀ ht0 (by positivity)] at h2
    have hfam := (hF (m n)).mono (by linarith) le_rfl le_rfl (hv n)
    obtain ⟨g1, g2⟩ := H (o (m n)) (ρ (m n)) (a (m n)) (t n) hfam (by linarith) h3
    have ha := hfam.nrm
    have e1 : ((t n - b : ℝ≥0) : ℝ) = t n - b := by rw [NNReal.coe_sub (by exact_mod_cast (by linarith : (b : ℝ) ≤ t n))]; rfl
    have e2 : ((row S θ ψ D (o (m n)) (a (m n)) (t n)).2.1 b : ℝ) = kap ψ q (a (m n)) (t n) b * twoPow (chi K ψ * b) := by
      change (toPos (a (m n) (dep ((t n - b : ℝ≥0) : ℝ))) : ℝ) * ((toPos (a (m n) (dep (t n))) : PosReal) : ℝ)⁻¹ = _
      rw [coe_toPos (ha _), coe_toPos (ha _), e1, kap, ← div_eq_mul_inv]
      have e3 : ((rad b : ℝ) ^ (1 - ψ * q)) * (twoPow (chi K ψ * b) : ℝ) = 1 := by
        change ((2 : ℝ) ^ (-(b : ℝ))) ^ (1 - ψ * q) * (2 : ℝ) ^ (chi K ψ * b) = 1
        rw [← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos, chi, hq]
        convert Real.rpow_zero (2 : ℝ) using 2
        ring
      linear_combination (-(a (m n) (dep (t n - b)) / a (m n) (dep (t n)))) * e3
    have p1 := kap_pos (ψ := ψ) (q := q) (v := t n) ha b
    rw [e2]
    refine ⟨mul_le_mul_of_nonneg_right g1 hu.le, ?_⟩
    rw [inv_le_iff_one_le_mul₀' p1] at g2
    nlinarith
  exact ⟨le_of_tendsto l2 (key.mono fun _ h => h.1), ge_of_tendsto (l2.const_mul C₃) (key.mono fun _ h => h.2)⟩

end AlmostSureLFPP.Cpt
