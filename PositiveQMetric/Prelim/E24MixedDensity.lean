import PositiveQMetric.Prelim.E24CoarseFirst
import PositiveQMetric.S14.FineRestoration

/-!
# E-24 → SV-14.18: Lemma 2.9 for the fine mixed-success labels of §13.2

`AnnularMixedDensityInput` (`PositiveQMetric/S14/Inputs.lean`) is Lemma 2.9's
every-point prescribed-density conclusion for the mixed-success labels of
Proposition 13.8 / (13.10). It needs the coarse threshold `M` before the fine
coefficient: restoration (`S14.mixedSuccess_full_of_fine`) multiplies the fine
coefficients by `e^{2ξM}` (PR-SV-14 finding F1). With
`e24_many_good_annuli_every_point_coarse_first` it now follows from:

* the S14 hypotheses already used by `S14.exists_fine_mixedSuccess`
  (`FullMixedEventBound`, continuity, length metrics) and by
  `S14.mixedSuccess_full_of_fine`;
* `E24CoarseFieldInput`: `G r` is a continuous version of the actual coarse
  field deleted at scale `γr` (an object identification; such a `G` exists,
  `e24_exists_coarseField`). It implies S14's `CoarseOscillationInput`
  (`e24_coarseOscillationInput`), which is therefore not a hypothesis;
* `E24FineMixedIndependenceInput`: fine mixed-success labels of annuli with
  disjoint fine footprints are jointly independent (SV-12.16 + SV-14.16 locality).
  It follows from the permitted-label form `E24FineMixedPermittedInput`
  (`e24FineMixedIndependence_of_permitted`).

The final theorem is `e24_annularMixedDensityInput`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory HigherDimLFPP Set Classical Filter

namespace PositiveQMetric

/-- Object identification (F-0): for every radius `r`, `G r` is a continuous,
pointwise measurable version of the actual coarse field deleted at scale `γr`,
up to its pinning scalar: its increments are the white-noise integrals of the
coarse Dirac-difference kernel `1_{s≥γr}(k_s^x - k_s^z)`. -/
def E24CoarseFieldInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (W : WN d → Ω → ℝ) (K : NoiseKernel d) (γ : Scale)
    (G : ℝ → Ω → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ r : Scale, (∀ ω, Continuous (G r.1 ω)) ∧ (∀ x, Measurable (fun ω => G r.1 ω x)) ∧
    ∀ x z : Rd d, (fun ω => G r.1 ω (WithLp.ofLp x) - G r.1 ω (WithLp.ofLp z)) =ᵐ[P]
      W (e24CoarseVector K (e24SplitScale γ r) x z)

/-- The fine mixed-success failure event of the annulus `(z, r)`: the actual
fine metrics `e^{-ξ G_r}·D`, `e^{-ξ G_r}·E` fail mixed success (13.3)/(13.10)
with coefficients `(ε, A·R(r))` and seed range `3`. -/
def e24FineMixedBad {Ω : Type*} {d : ℕ} (D E : Ω → LSCMetric (Fin d → ℝ)) (ξ : ℝ)
    (G : ℝ → Ω → (Fin d → ℝ) → ℝ)
    (hGD : ∀ r ω, Continuous ((fun x => Real.exp (-ξ * G r ω x)) ∘ (D ω).toExtMetric.val))
    (hGE : ∀ r ω, Continuous ((fun x => Real.exp (-ξ * G r ω x)) ∘ (E ω).toExtMetric.val))
    (R : ℝ → ℝ) (ε A : ℝ) (r : ℝ) (z : Rd d) : Set Ω :=
  {ω | ¬ S14.MixedSuccess ((D ω).toExtMetric.weighted _ (hGD r ω) (fun _ => Real.exp_pos _))
      ((E ω).toExtMetric.weighted _ (hGE r ω) (fun _ => Real.exp_pos _))
      ε (A * R r) 3 (WithLp.ofLp z) r}

/-- Producing steps SV-12.16 (Proposition 12.17, local fine blocks) and
SV-14.16 (locality of mixed success): for every finite family of annuli whose
fine footprints `z_i + r_i U + B^Eucl_(δ r_i)` are pairwise disjoint, the fine
mixed-success failure events are jointly independent. -/
def E24FineMixedIndependenceInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (D E : Ω → LSCMetric (Fin d → ℝ)) (ξ : ℝ) (G : ℝ → Ω → (Fin d → ℝ) → ℝ)
    (hGD : ∀ r ω, Continuous ((fun x => Real.exp (-ξ * G r ω x)) ∘ (D ω).toExtMetric.val))
    (hGE : ∀ r ω, Continuous ((fun x => Real.exp (-ξ * G r ω x)) ∘ (E ω).toExtMetric.val))
    (R : ℝ → ℝ) (U : Set (Rd d)) (δ : ℝ) : Prop :=
  ∀ ε A : ℝ, 0 < ε → 0 < A → ∀ {N : ℕ} (r : Fin N → Scale) (z : Fin N → Rd d),
    Pairwise (fun i j => Disjoint (e24Footprint U δ (z i) (r i))
      (e24Footprint U δ (z j) (r j))) →
    iIndepSet (fun i => e24FineMixedBad D E ξ G hGD hGE R ε A (r i).1 (z i)) P

/-- The source's form of the same input (Lemma 2.9's "permitted" labels): the
fine mixed-success labels use only the white noise in
`footprint × (0, γr]`, or product local conditional kernels over it. -/
def E24FineMixedPermittedInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (W : WN d → Ω → ℝ)
    (D E : Ω → LSCMetric (Fin d → ℝ)) (ξ : ℝ) (G : ℝ → Ω → (Fin d → ℝ) → ℝ)
    (hGD : ∀ r ω, Continuous ((fun x => Real.exp (-ξ * G r ω x)) ∘ (D ω).toExtMetric.val))
    (hGE : ∀ r ω, Continuous ((fun x => Real.exp (-ξ * G r ω x)) ∘ (E ω).toExtMetric.val))
    (R : ℝ → ℝ) (γ : Scale) (U : Set (Rd d)) (δ : ℝ) : Prop :=
  ∀ ε A : ℝ, 0 < ε → 0 < A → ∀ {N : ℕ} (r : Fin N → Scale) (z : Fin N → Rd d),
    Pairwise (fun i j => Disjoint (e24Footprint U δ (z i) (r i))
      (e24Footprint U δ (z j) (r j))) →
    E24PermittedLabels P W (fun i => e24Footprint U δ (z i) (r i))
      (fun i => e24SplitScale γ (r i))
      (fun i => e24FineMixedBad D E ξ G hGD hGE R ε A (r i).1 (z i))

/-- Permitted fine mixed-success labels are independent on disjoint footprints. -/
theorem e24FineMixedIndependence_of_permitted {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {W : WN d → Ω → ℝ}
    (hW : HigherDimLFPP.IsWhiteNoise P W)
    {D E : Ω → LSCMetric (Fin d → ℝ)} {ξ : ℝ} {G : ℝ → Ω → (Fin d → ℝ) → ℝ}
    {hGD : ∀ r ω, Continuous ((fun x => Real.exp (-ξ * G r ω x)) ∘ (D ω).toExtMetric.val)}
    {hGE : ∀ r ω, Continuous ((fun x => Real.exp (-ξ * G r ω x)) ∘ (E ω).toExtMetric.val)}
    {R : ℝ → ℝ} {γ : Scale} {U : Set (Rd d)} {δ : ℝ}
    (h : E24FineMixedPermittedInput P W D E ξ G hGD hGE R γ U δ) :
    E24FineMixedIndependenceInput P D E ξ G hGD hGE R U δ :=
  fun ε A hε hA => fun r z hS =>
    e24_permitted_labels_independent hW _ _ hS _ (h ε A hε hA r z hS)

/-- The anchored coarse increment of `G r` at the center `z` is the actual
sharp coarse increment of E-24. -/
theorem e24_coarseIncrement_of_input {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : WN d → Ω → ℝ} {K : NoiseKernel d} {γ : Scale} {G : ℝ → Ω → (Fin d → ℝ) → ℝ}
    (hG : E24CoarseFieldInput P W K γ G) (r : Scale) (z : Rd d) :
    E24IsCoarseIncrement P W K (e24SplitScale γ r) (Measure.dirac 0).toProbabilityMeasure z
      (fun x ω => G r.1 ω (WithLp.ofLp x) - G r.1 ω (WithLp.ofLp z)) := by
  obtain ⟨hc, hm, he⟩ := hG r
  refine ⟨fun ω => ((hc ω).comp (PiLp.continuous_ofLp 2 _)).sub continuous_const,
    fun x => (hm _).sub (hm _), fun ω => sub_self _, fun x => ?_⟩
  rw [e24_averaged_sharp]
  exact he x z

/-- The object of `E24CoarseFieldInput` exists on every probability space
carrying the white noise: for each radius a continuous version of the coarse
field deleted at scale `γr`, anchored at the origin. -/
theorem e24_exists_coarseField {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : WN d → Ω → ℝ} (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale) :
    ∃ G : ℝ → Ω → (Fin d → ℝ) → ℝ, E24CoarseFieldInput P W K γ G := by
  obtain ⟨H, hH, hn⟩ := e24_coarse_norm_le K
  have hY (r : Scale) : ∃ Y : Rd d → Ω → ℝ, (∀ ω, Continuous fun x => Y x ω) ∧
      (∀ x, Measurable (Y x)) ∧
      ∀ x, (fun ω => Y x ω) =ᵐ[P] W (e24CoarseVector K (e24SplitScale γ r) x 0) := by
    have hc0 := (e24SplitScale γ r).2
    apply HigherDimLQGMetric.wns_exists_version hW (sq_nonneg (H / (e24SplitScale γ r).1))
    intro x y
    rw [e24_coarse_sub]
    have h := pow_le_pow_left₀ (norm_nonneg _) (hn (e24SplitScale γ r) x y) 2
    simpa only [div_pow, mul_pow, div_mul_eq_mul_div] using h
  choose Y hYc hYm hYW using hY
  refine ⟨fun r ω q => if hr : 0 < r then Y ⟨r, hr⟩ (WithLp.toLp 2 q) ω else 0,
    fun r => ⟨fun ω => ?_, fun q => ?_, fun x z => ?_⟩⟩
  · simp only [r.2, ↓reduceDIte]
    exact (hYc r ω).comp (PiLp.continuous_toLp 2 _)
  · simp only [r.2, ↓reduceDIte]
    exact hYm r _
  · simp only [r.2, ↓reduceDIte, WithLp.toLp_ofLp]
    filter_upwards [hYW r x, hYW r z, hW.sub_ae (e24CoarseVector K (e24SplitScale γ r) x 0)
      (e24CoarseVector K (e24SplitScale γ r) z 0)] with ω h1 h2 h3
    rw [h1, h2, ← h3, e24_coarse_sub]

/-- Lemma 2.5's rescaled oscillation bound (`S14.CoarseOscillationInput`) holds
for the actual coarse field: E-24's uniform mean of the anchored supremum over
`z + r[-3,3]^d` and Markov's inequality, with `M = C/p`. -/
theorem e24_coarseOscillationInput {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {W : WN d → Ω → ℝ} (hW : HigherDimLFPP.IsWhiteNoise P W)
    {K : NoiseKernel d} {γ : Scale} {G : ℝ → Ω → (Fin d → ℝ) → ℝ}
    (hG : E24CoarseFieldInput P W K γ G) : S14.CoarseOscillationInput P G := by
  obtain ⟨C, hC, hmean⟩ := e24_coarse_uniform_mean K γ (R := 3) (by norm_num)
  intro p hp
  refine ⟨C / p, by positivity, fun z r hr => ?_⟩
  let rs : Scale := ⟨r, hr⟩
  let zt : Rd d := WithLp.toLp 2 z
  obtain ⟨hI, hm⟩ := hmean P W hW rs _ zt _ (e24_coarseIncrement_of_input hG rs zt)
  let T := Osc.box (0 : Rd d) 3
  have : CompactSpace T := isCompact_iff_compactSpace.mp (Osc.isCompact_box 0 3)
  let S : Ω → ℝ := fun ω => ⨆ u : T,
    |G r ω (WithLp.ofLp (zt + r • (u : Rd d))) - G r ω (WithLp.ofLp zt)|
  have hS0 (ω : Ω) : 0 ≤ S ω := Real.iSup_nonneg fun _ => abs_nonneg _
  have hsub : {ω | ∀ x ∈ S14.workingAnnulus z r, |G r ω x - G r ω z| ≤ C / p}ᶜ ⊆
      {ω | C / p ≤ S ω} := by
    intro ω hω
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨x, hx, hlt⟩ := hω
    let u : Rd d := WithLp.toLp 2 (r⁻¹ • (x - z))
    have hu : u ∈ T := by
      intro j
      have hj : |x j - z j| ≤ ‖x - z‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - z) j
      have hlt3 := hx.2
      change |r⁻¹ * (x j - z j) - 0| ≤ 3
      rw [sub_zero, abs_mul, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr]
      linarith
    have hux : WithLp.ofLp (zt + r • u) = x := by
      simp only [u, zt, WithLp.ofLp_add, WithLp.ofLp_smul, smul_smul,
        mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
    have hcont : Continuous fun u : T =>
        |G r ω (WithLp.ofLp (zt + r • (u : Rd d))) - G r ω (WithLp.ofLp zt)| :=
      ((((hG rs).1 ω).comp ((PiLp.continuous_ofLp 2 _).comp
        (continuous_const.add (continuous_subtype_val.const_smul r)))).sub
          continuous_const).abs
    have hle := le_ciSup (isCompact_range hcont).bddAbove ⟨u, hu⟩
    change C / p ≤ S ω
    have hz : WithLp.ofLp zt = z := rfl
    simp only [hux, hz] at hle
    exact hlt.le.trans hle
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hS0) hI (C / p)
  have hreal : P.real {ω | C / p ≤ S ω} ≤ p := by
    have h1 : C / p * P.real {ω | C / p ≤ S ω} ≤ C := hmark.trans hm
    have hCp : 0 < C / p := by positivity
    calc P.real {ω | C / p ≤ S ω} ≤ C / (C / p) := (le_div_iff₀' hCp).2 h1
      _ = p := by field_simp
  calc P {ω | ∀ x ∈ S14.workingAnnulus z r, |G r ω x - G r ω z| ≤ C / p}ᶜ
      ≤ P {ω | C / p ≤ S ω} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | C / p ≤ S ω}) :=
        (ofReal_measureReal (measure_ne_top P _)).symm
    _ ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hreal

/-- The profile ratio `R_r = cE(r)/cD(r)` at dyadic radii is `dyadicProfileRatio`:
this discharges the hypothesis `hRm` of `e24_annularMixedDensityInput`. -/
theorem e24_profileRatio_dyadic (cD cE : ℝ → ℝ) (m : ℕ) :
    (fun r => cE r / cD r) ((2⁻¹ : ℝ) ^ m) = S14.dyadicProfileRatio cD cE m := by
  have h : (2⁻¹ : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  simp only [S14.dyadicProfileRatio, h]

/-- `AnnularMixedDensityInput` (Lemma 2.9 applied to the SV-14.17 labels),
proved from the coarse-first Lemma 2.9 (`e24_many_good_annuli_every_point_coarse_first`).
For each `ε, q`: take `M, p` from Lemma 2.9, the fine coefficient `ε e^{-2ξM}`
and its fine coefficient `K'` with failure `≤ p` from
`S14.exists_fine_mixedSuccess`; restoration gives full mixed success
`(ε, e^{2ξM} K' R_r)`. The annular template `U` must satisfy
`U ⊆ {a < ‖u‖∞ < b}` with `a ≤ 1`, and transfer uses the coarse buffer
`[-3,3]^d`, which contains the working annulus `{1/2 < ‖u‖∞ < 3}`. -/
theorem e24_annularMixedDensityInput {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (W : WN d → Ω → ℝ) (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale)
    {a b δ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hab : a < b) (hδ : 0 ≤ δ) (hsmall : δ < a/8)
    (U : Set (Rd d)) (hU : ∀ u ∈ U, a < ‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖ < b)
    (D E : Ω → LSCMetric (Fin d → ℝ)) (cD cE R : ℝ → ℝ)
    (hRm : ∀ m : ℕ, R ((2⁻¹ : ℝ) ^ m) = S14.dyadicProfileRatio cD cE m)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (G : ℝ → Ω → (Fin d → ℝ) → ℝ)
    (hGD : ∀ r ω, Continuous ((fun x => Real.exp (-ξ * G r ω x)) ∘ (D ω).toExtMetric.val))
    (hGE : ∀ r ω, Continuous ((fun x => Real.exp (-ξ * G r ω x)) ∘ (E ω).toExtMetric.val))
    (hGD' : ∀ r ω, Continuous ((fun x => Real.exp (ξ * G r ω x)) ∘ (D ω).toExtMetric.val))
    (hGE' : ∀ r ω, Continuous ((fun x => Real.exp (ξ * G r ω x)) ∘ (E ω).toExtMetric.val))
    (hDL : ∀ ω, (D ω).toExtMetric.IsLength) (hEL : ∀ ω, (E ω).toExtMetric.IsLength)
    (hR : ∀ r, 0 < r → 0 < R r)
    (hfull : S14.FullMixedEventBound P D E R)
    (hcoarse : E24CoarseFieldInput P W K γ G)
    (hind : E24FineMixedIndependenceInput P D E ξ G hGD hGE R U δ) :
    S14.AnnularMixedDensityInput P (fun ω => (D ω).toExtMetric) (fun ω => (E ω).toExtMetric)
      cD cE := by
  obtain ⟨L,κ,C,hL,hκ,hκa,-,-,hdens⟩ :=
    e24_many_good_annuli_every_point_coarse_first P W hW K γ (R := 3) (by norm_num)
      ha hab hδ hsmall U hU
  refine ⟨L, 1/8, hL, by norm_num, by norm_num, fun ε hε q hq => ?_⟩
  obtain ⟨M,p,hM,hp,ht⟩ := hdens q hq
  set c : ℝ := Real.exp (2 * (ξ * M)) with hc
  have hcpos : 0 < c := Real.exp_pos _
  obtain ⟨K',M',hK',-,hfine⟩ := S14.exists_fine_mixedSuccess P D E R hξ G hGD hGE hEL hR
    hfull (e24_coarseOscillationInput hW hcoarse) (ε / c) p (div_pos hε hcpos) hp
  refine ⟨c * K', 3, mul_pos hcpos hK', by norm_num, ?_⟩
  have hrad (s : ℕ) (i : Fin (s/L+1)) :
      (e24StageRadius L s i).1 = (2⁻¹ : ℝ) ^ (s + L * i.val) := by
    change (1/2 : ℝ) ^ _ = _
    rw [one_div]
  let bad : ∀ s (_z : Rd d) (_i : Fin (s/L+1)), Set Ω := fun s z i =>
    e24FineMixedBad D E ξ G hGD hGE R (ε / c) K' (e24StageRadius L s i).1 z
  let full : ∀ s (_z : Rd d) (_i : Fin (s/L+1)), Set Ω := fun s z i =>
    {ω | S14.MixedSuccess (D ω).toExtMetric (E ω).toExtMetric ε
      (c * K' * S14.dyadicProfileRatio cD cE (s + L * i.val)) 3 (WithLp.ofLp z)
      ((2⁻¹ : ℝ) ^ (s + L * i.val))}
  let Gs : ∀ s (_z : Rd d) (_i : Fin (s/L+1)), Rd d → Ω → ℝ := fun s z i x ω =>
    G (e24StageRadius L s i).1 ω (WithLp.ofLp x) - G (e24StageRadius L s i).1 ω (WithLp.ofLp z)
  have hver (s : ℕ) (z : Rd d) (i : Fin (s/L+1)) :
      E24IsCoarseIncrement P W K (e24SplitScale γ (e24StageRadius L s i))
        (Measure.dirac 0).toProbabilityMeasure z (Gs s z i) :=
    e24_coarseIncrement_of_input hcoarse _ z
  have hI (s : ℕ) (z : Rd d)
      (hS : Pairwise (fun i j => Disjoint (e24Footprint U δ z (e24StageRadius L s i))
        (e24Footprint U δ z (e24StageRadius L s j)))) : iIndepSet (bad s z) P :=
    hind (ε / c) K' (div_pos hε hcpos) hK' (e24StageRadius L s) (fun _ => z) hS
  have hb (s : ℕ) (z : Rd d) (i : Fin (s/L+1)) : P.real (bad s z i) ≤ p := by
    obtain ⟨event, hev, hω⟩ := hfine (WithLp.ofLp z) (e24StageRadius L s i).1
      (e24StageRadius L s i).2
    have hsub : bad s z i ⊆ eventᶜ := by
      intro ω hωb hωe
      exact hωb (hω ω hωe).2
    calc P.real (bad s z i) ≤ P.real eventᶜ := measureReal_mono hsub (measure_ne_top P _)
      _ ≤ p := ENNReal.toReal_le_of_le_ofReal hp.le hev
  have htr (s : ℕ) (z : Rd d) (i : Fin (s/L+1)) (ω : Ω) (hωb : ω ∉ bad s z i)
      (hosc' : ∀ u v : Osc.box (0 : Rd d) 3,
        |Gs s z i (z+(e24StageRadius L s i).1 • (u : Rd d)) ω -
          Gs s z i (z+(e24StageRadius L s i).1 • (v : Rd d)) ω| ≤ M) :
      ω ∈ full s z i := by
    set r := (e24StageRadius L s i).1 with hr
    have hr0 : 0 < r := (e24StageRadius L s i).2
    have hfs : S14.MixedSuccess
        ((D ω).toExtMetric.weighted _ (hGD r ω) (fun _ => Real.exp_pos _))
        ((E ω).toExtMetric.weighted _ (hGE r ω) (fun _ => Real.exp_pos _))
        (ε / c) (K' * R r) 3 (WithLp.ofLp z) r := not_not.mp hωb
    have hwa : ∀ x ∈ S14.workingAnnulus (WithLp.ofLp z) r,
        |G r ω x - G r ω (WithLp.ofLp z)| ≤ M := by
      intro x hx
      let u : Rd d := WithLp.toLp 2 (r⁻¹ • (x - WithLp.ofLp z))
      have hu : u ∈ Osc.box (0 : Rd d) 3 := by
        intro j
        have hj : |x j - WithLp.ofLp z j| ≤ ‖x - WithLp.ofLp z‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - WithLp.ofLp z) j
        have hlt := hx.2
        change |r⁻¹ * (x j - WithLp.ofLp z j) - 0| ≤ 3
        rw [sub_zero, abs_mul, abs_inv, abs_of_pos hr0, inv_mul_le_iff₀ hr0]
        linarith
      have h0 : (0 : Rd d) ∈ Osc.box (0 : Rd d) 3 := by
        intro j
        simp
      have hux : WithLp.ofLp (z + r • u) = x := by
        simp only [u, WithLp.ofLp_add, WithLp.ofLp_smul, smul_smul,
          mul_inv_cancel₀ hr0.ne', one_smul, add_sub_cancel]
      have h := hosc' ⟨u, hu⟩ ⟨0, h0⟩
      simp only [Gs, smul_zero, add_zero, sub_self, hux] at h
      simpa using h
    have hfull' := S14.mixedSuccess_full_of_fine (D ω).toExtMetric (E ω).toExtMetric
      (hDL ω) (hEL ω) hξ (G r ω) (hGD r ω) (hGE r ω) (hGD' r ω) (hGE' r ω) hr0
      (div_pos hε hcpos).le (mul_nonneg hK'.le (hR r hr0).le) hwa hfs
    have e1 : Real.exp (2 * (ξ * M)) * (ε / c) = ε := by
      rw [← hc]; field_simp
    have e2 : Real.exp (2 * (ξ * M)) * (K' * R r) =
        c * K' * S14.dyadicProfileRatio cD cE (s + L * i.val) := by
      rw [← hc, hr, hrad, hRm]; ring
    rw [e1, e2, hr, hrad] at hfull'
    exact hfull'
  have hae := ht (fun _ _ _ => (Measure.dirac 0).toProbabilityMeasure) Gs bad full
    hver hI hb htr
  filter_upwards [hae] with ω hω
  intro Rb
  filter_upwards [hω Rb] with s hs
  intro x hx
  have hxbox : WithLp.toLp 2 x ∈ Osc.box (0 : Rd d) Rb := by
    intro j
    have hj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
    change |x j - 0| ≤ (Rb : ℝ)
    rw [sub_zero]
    exact hj.trans hx
  obtain ⟨z, -, hclose, -, hcount⟩ := hs (WithLp.toLp 2 x) hxbox
  refine ⟨WithLp.ofLp z, fun i => ?_, ?_⟩
  · have h1 := (hclose i).1
    have he : ‖x - WithLp.ofLp z‖ = ‖WithLp.ofLp (z - WithLp.toLp 2 x)‖ := by
      rw [norm_sub_rev, WithLp.ofLp_sub, WithLp.ofLp_toLp]
    rw [he, ← hrad]
    have hr0 := (e24StageRadius L s i).2
    calc ‖WithLp.ofLp (z - WithLp.toLp 2 x)‖ ≤ κ * (e24StageRadius L s i).1 := h1
      _ < 1/8 * (e24StageRadius L s i).1 := by
        apply mul_lt_mul_of_pos_right _ hr0
        linarith
  · exact hcount

end PositiveQMetric
