import NonposCharge.Proofs.S10SysC
import NonposCharge.Proofs.S10SysD
import NonposCharge.Proofs.S10NorB

/-!
# Corollary 10.3 (`cor:certsystem`), part 5: the band metric at `(z,j)` has the law of the label `(0,b)` for `θ^{j-b} ω`

By (S3) the data of the band fields and band metrics have the law of the data of the label `(0,b)` under `P_{θ^c ω}`, `c = j - b` (`map_bandDat`). As `goodSet` is universally measurable, (S5) gives
`band_prob`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Sys

variable {d : ℕ}

theorem expPos_inv (x : ℝ) : (expPos x)⁻¹ = expPos (-x) := Subtype.ext (Real.exp_neg x).symm

theorem expPos_add (x y : ℝ) : expPos (x + y) = expPos x * expPos y := Subtype.ext (Real.exp_add x y)

theorem twoPow_add (x y : ℝ) : twoPow (x + y) = twoPow x * twoPow y := Subtype.ext (Real.rpow_add two_pos x y)

theorem twoPow_neg_inv (x : ℝ) : (twoPow (-x))⁻¹ = twoPow x :=
  Subtype.ext (by change ((2 : ℝ) ^ (-x))⁻¹ = _; rw [Real.rpow_neg two_pos.le, inv_inv]; rfl)

theorem measurable_expPos : Measurable expPos := (Real.continuous_exp.subtype_mk _).measurable

/-- The kernel of `H_{0,l}(x)` as a vector of the noise at the scales `(0,1]`. -/
def kv (K : NoiseKernel d) (l : ℝ) (x : Space d) : supportedNoiseVectors (d := d) (Ioc (0 : ℝ) 1 ×ˢ univ) :=
  ⟨bandKer K 0 l x, by
    obtain ⟨R, hR⟩ := exists_isKernelRadius K
    have h := bandKer_supported hR (mem_univ x) 0 l
    change ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ Ioc (0 : ℝ) 1 ×ˢ univ → bandKer K 0 l x p = 0
    filter_upwards [h] with p hp hn
    refine hp fun h1 => hn ⟨⟨(Real.rpow_pos_of_pos two_pos _).trans h1.1.1, ?_⟩, mem_univ _⟩
    simpa using h1.1.2⟩

/-- The values of the levels at countably many points, and the families. -/
def iota (y : ℕ → TA d) (e : Dat d) : (ℕ → ℕ → ℝ) × FamU d × FamU d := (fun i n => e.1 i (y n), e.2)

theorem iota_emb {y : ℕ → TA d} (hy : DenseRange y) : MeasurableEmbedding (iota y : Dat d → _) := by
  have hc : Continuous (iota y : Dat d → _) := by unfold iota; fun_prop
  refine hc.measurableEmbedding fun e e' h => ?_
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  refine Prod.ext (funext fun i => ?_) h2
  have h3 : (e.1 i : TA d → ℝ) = e'.1 i := (e.1 i).continuous.ext_on hy (e'.1 i).continuous (by
    rintro _ ⟨n, rfl⟩; exact congrFun (congrFun h1 i) n)
  exact ContinuousMap.ext fun x => congrFun h3 x

abbrev Low (d : ℕ) := LowNoise d × ExtMetric (Space d) × ExtMetric (Space d)

/-- The constant of the label `(0,b)`; `s = H_b(0)`. -/
def cst (ξ : ℝ) (κ : PosReal) (b : ℕ) (s : ℝ) : PosReal := twoPow (b : ℝ) * κ⁻¹ * expPos (-(ξ * s))

/-- The data of the label `(0,b)` as a Borel function of `(W|_{u ≤ 1}, D, E)`. -/
def psi (K : NoiseKernel d) (ξ : ℝ) (κ κ' : PosReal) (b : ℕ) (y : ℕ → TA d) (q : Low d) : (ℕ → ℕ → ℝ) × FamU d × FamU d :=
  (fun i n => q.1 (kv K ((b + i : ℕ) : ℝ) ((2 : ℝ) ^ (-(b : ℝ)) • (y n : Space d))) - q.1 (kv K b 0),
    affFam (twoPow (-(b : ℝ))) 0 (cst ξ κ b (q.1 (kv K b 0)), famO univ q.2.1),
    affFam (twoPow (-(b : ℝ))) 0 (cst ξ κ' b (q.1 (kv K b 0)), famO univ q.2.2))

theorem measurable_famO (U : Set (Space d)) : Measurable (famO U : ExtMetric (Space d) → Fam U) :=
  measurable_pi_iff.2 fun F => (measurable_pi_apply F.1).comp measurable_fam

theorem measurable_psi (K : NoiseKernel d) (ξ : ℝ) (κ κ' : PosReal) (b : ℕ) (y : ℕ → TA d) : Measurable (psi K ξ κ κ' b y) := by
  have h0 : Measurable fun q : Low d => q.1 (kv K b 0) := (measurable_pi_apply _).comp measurable_fst
  have hc : ∀ κ : PosReal, Measurable fun q : Low d => cst ξ κ b (q.1 (kv K b 0)) := fun κ =>
    (show Continuous fun x : PosReal => twoPow (b : ℝ) * κ⁻¹ * x from
      (continuous_const.mul continuous_subtype_val).subtype_mk _).measurable.comp
      (measurable_expPos.comp (h0.const_mul ξ).neg)
  refine Measurable.prodMk (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun n => ((measurable_pi_apply _).comp measurable_fst).sub h0)
    (Measurable.prodMk ?_ ?_)
  · exact (measurable_affFam _ _).comp ((hc κ).prodMk ((measurable_famO _).comp (measurable_fst.comp measurable_snd)))
  · exact (measurable_affFam _ _).comp ((hc κ').prodMk ((measurable_famO _).comp (measurable_snd.comp measurable_snd)))

theorem famU_cst {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (c r : PosReal) :
    famU (affMet c r 0 D) = affFam r 0 (c, famO univ D) := famU_affMet isOpen_univ hD c r 0 (subset_univ _)

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*}

/-- The band metric at `(z,c+b)`: `2^j κ_j^{-1} e^{-ξ H_{c,j}(z)} (e^{-ξ H_c} · D)(z + 2^{-j}·, z + 2^{-j}·)`; `κc = κ_c(ω)`, `κb = κ_b(θ^c ω)`. -/
def bandMet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ξ : ℝ) (κc κb : PosReal) (c b : ℕ) (z : Space d) (p : Ω)
    (D : ExtMetric (Space d)) : ExtMetric (Space d) :=
  affMet (cst ξ κb b (S.H (c : ℝ) ((c + b : ℕ) : ℝ) z p)) (twoPow (-(b : ℝ))) 0 (zoomMet ξ κc (fun x => S.H 0 c x p) z c D)

theorem bandMet_regular {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ξ : ℝ) (κc κb : PosReal) (c b : ℕ) (z : Space d) (p : Ω)
    {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) : IsLocallyRegular (bandMet S ξ κc κb c b z p D) :=
  affMet_isLocallyRegular (Nor.zoomMet_isLocallyRegular ξ _ (S.continuous_H (Nat.cast_nonneg c) p) z c hD) _ _ _

/-- The data of the band fields and band metrics. -/
def datB (A : ScaleData d O) (ξ : ℝ) (ω : O) (S : Setup K (A.law ω)) (c b : ℕ) (z : Space d) (p : Triple d) : Dat d :=
  (fun i => Cor.bfA S (Nat.le_add_right c b) z (i : ℝ≥0) p,
    famU (bandMet S ξ (A.kD c ω) (A.kD b (A.shift^[c] ω)) c b z p p.2.1), famU (bandMet S ξ (A.kE c ω) (A.kE b (A.shift^[c] ω)) c b z p p.2.2))

theorem continuous_labelEta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (p : Ω) (z : Space d) (b l : ℕ) :
    Continuous (labelEta (S.levels p) z b l) :=
  ((S.continuous_H (Nat.cast_nonneg _) p).comp (by fun_prop : Continuous fun x : Space d => z + (2 : ℝ) ^ (-(b : ℝ)) • x)).sub continuous_const

/-- The data of the label `(0,b)`. -/
def datL (A : ScaleData d O) (ξ : ℝ) (ω : O) (S : Setup K (A.law ω)) (b : ℕ) (p : Triple d) : Dat d :=
  (fun i => ContinuousMap.restrict annA ⟨_, continuous_labelEta S p 0 b i⟩,
    famU (labelMet ξ (A.kD · ω) (S.levels p) p.2.1 0 b), famU (labelMet ξ (A.kE · ω) (S.levels p) p.2.2 0 b))

omit [NeZero d] in
theorem labelMet_cst (ξ : ℝ) (κ : ℕ → PosReal) (f : ℕ → Space d → ℝ) (D : ExtMetric (Space d)) (b : ℕ) :
    labelMet ξ κ f D 0 b = affMet (cst ξ (κ b) b (f b 0)) (twoPow (-(b : ℝ))) 0 D := by
  rw [labelMet, unitAt, cst, mul_inv, mul_inv, twoPow_neg_inv, expPos_inv]

theorem iota_datL {A : ScaleData d O} (hA : IsScaleFamily K ξ A) (ω : O) (V : A.Field K ω) (b : ℕ) (y : ℕ → TA d) :
    (fun p => iota y (datL A ξ ω V.1 b p)) =ᵐ[A.law ω] fun p => psi K ξ (A.kD b ω) (A.kE b ω) b y (lowNoise p.1, p.2) := by
  have hW : ∀ (l : ℕ) (x : Space d), ∀ᵐ p ∂A.law ω, V.1.H 0 l x p = p.1 (kv K l x) := fun l x => by
    have h := (V.1.band_le (Nat.cast_nonneg l : (0 : ℝ) ≤ l)).ae_eq x
    rw [V.2] at h
    exact h
  filter_upwards [hA.regular ω, hW b 0, ae_all_iff.2 fun i : ℕ => ae_all_iff.2 fun n : ℕ => hW (b + i) ((2 : ℝ) ^ (-(b : ℝ)) • (y n : Space d))]
    with p hp h0 h1
  refine Prod.ext (funext fun i => funext fun n => ?_) (Prod.ext ?_ ?_)
  · change V.1.H 0 ((b + i : ℕ) : ℝ) (0 + (2 : ℝ) ^ (-(b : ℝ)) • (y n : Space d)) p - V.1.H 0 b 0 p = _
    rw [zero_add, h1, h0]; rfl
  · change famU (labelMet ξ (A.kD · ω) (V.1.levels p) p.2.1 0 b) = _
    rw [labelMet_cst, famU_cst hp.1]
    change affFam _ 0 (cst ξ _ b (V.1.H 0 b 0 p), _) = _
    rw [h0]; rfl
  · change famU (labelMet ξ (A.kE · ω) (V.1.levels p) p.2.2 0 b) = _
    rw [labelMet_cst, famU_cst hp.2]
    change affFam _ 0 (cst ξ _ b (V.1.H 0 b 0 p), _) = _
    rw [h0]; rfl

theorem iota_datB {A : ScaleData d O} (hA : IsScaleFamily K ξ A) (ω : O) (V : A.Field K ω) (c : ℕ) {b : ℕ} (hb : 1 ≤ b) (z : Space d) (y : ℕ → TA d) :
    (fun p => iota y (datB A ξ ω V.1 c b z p)) =ᵐ[A.law ω] fun p => psi K ξ (A.kD b (A.shift^[c] ω)) (A.kE b (A.shift^[c] ω)) b y
      (Nor.zoomX ξ (A.kD c ω) (A.kE c ω) (V.1.H 0 c) z c p) := by
  have hW : ∀ (l : ℕ) (_ : 1 ≤ l) (x : Space d), ∀ᵐ p ∂A.law ω, V.1.H c ((c : ℝ) + l) (z + (2 : ℝ) ^ (-(c : ℝ)) • x) p = zoomNoise z c p.1 (kv K l x) := fun l hl x => by
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have h := (isBandVersion_sim V.1 c z (LinearIsometryEquiv.refl ℝ (Space d)) (by linarith : (c : ℝ) < c + l)).ae_eq x
    rw [V.2, add_sub_cancel_left, sub_self] at h
    exact h
  have hx : ∀ x : Space d, z + (2 : ℝ) ^ (-(c : ℝ)) • ((2 : ℝ) ^ (-(b : ℝ)) • x) = z + (2 : ℝ) ^ (-((c + b : ℕ) : ℝ)) • x := fun x => by
    rw [smul_smul, ← Real.rpow_add two_pos, Nat.cast_add, neg_add]
  filter_upwards [hA.regular ω, hW b hb 0, ae_all_iff.2 fun i : ℕ => ae_all_iff.2 fun n : ℕ =>
    hW (b + i) (by omega) ((2 : ℝ) ^ (-(b : ℝ)) • (y n : Space d))] with p hp h0 h1
  rw [smul_zero, add_zero, ← Nat.cast_add] at h0
  have hc : Continuous fun x => V.1.H 0 c x p := V.1.continuous_H (Nat.cast_nonneg c) p
  refine Prod.ext (funext fun i => funext fun n => ?_) (Prod.ext ?_ ?_)
  · change V.1.H c (((c + b : ℕ) : ℝ) + (((i : ℝ≥0)) : ℝ)) (z + (2 : ℝ) ^ (-((c + b : ℕ) : ℝ)) • (y n : Space d)) p - V.1.H c ((c + b : ℕ) : ℝ) z p = _
    have h2 := h1 i n
    rw [hx] at h2
    rw [h0, NNReal.coe_natCast, show ((c + b : ℕ) : ℝ) + (i : ℝ) = (c : ℝ) + ((b + i : ℕ) : ℝ) by push_cast; ring, h2]; rfl
  · change famU (bandMet V.1 ξ _ _ c b z p p.2.1) = _
    rw [bandMet, famU_cst (Nor.zoomMet_isLocallyRegular ξ _ hc z c hp.1), h0]; rfl
  · change famU (bandMet V.1 ξ _ _ c b z p p.2.2) = _
    rw [bandMet, famU_cst (Nor.zoomMet_isLocallyRegular ξ _ hc z c hp.2), h0]; rfl

theorem band_law (hd : 2 ≤ d) {A : ScaleData d O} (hA : IsScaleFamily K ξ A) (ω : O) (V : A.Field K ω) (c : ℕ) {b : ℕ} (hb : 1 ≤ b) {z : Space d}
    (hz : IsDyadic z) (V' : A.Field K (A.shift^[c] ω)) :
    AEMeasurable (datB A ξ ω V.1 c b z) (A.law ω) ∧ AEMeasurable (datL A ξ (A.shift^[c] ω) V'.1 b) (A.law (A.shift^[c] ω)) ∧
      (A.law ω).map (datB A ξ ω V.1 c b z) = (A.law (A.shift^[c] ω)).map (datL A ξ (A.shift^[c] ω) V'.1 b) := by
  have : Nonempty (TA d) := (isConnected_annA hd).nonempty.to_subtype
  have hy : DenseRange (denseSeq (TA d)) := denseRange_denseSeq _
  have he := iota_emb hy
  have hB := iota_datB hA ω V c hb z (denseSeq (TA d))
  have hL := iota_datL hA (A.shift^[c] ω) V' b (denseSeq (TA d))
  have hpsi := measurable_psi K ξ (A.kD b (A.shift^[c] ω)) (A.kE b (A.shift^[c] ω)) b (denseSeq (TA d))
  have hX := Nor.aemeasurable_zoomX hA ω V c hz
  have hXl : (A.law ω).map (Nor.zoomX ξ (A.kD c ω) (A.kE c ω) (V.1.H 0 c) z c) = _ := (hA.scaling ω V c z hz).2
  have m1 : AEMeasurable (datB A ξ ω V.1 c b z) (A.law ω) :=
    he.aemeasurable_comp_iff.1 ((hpsi.comp_aemeasurable hX).congr hB.symm)
  have m2 : AEMeasurable (datL A ξ (A.shift^[c] ω) V'.1 b) (A.law (A.shift^[c] ω)) :=
    he.aemeasurable_comp_iff.1 ((hpsi.comp_aemeasurable Nor.measurable_low.aemeasurable).congr hL.symm)
  refine ⟨m1, m2, ?_⟩
  have h1 : ((A.law ω).map (datB A ξ ω V.1 c b z)).map (iota (denseSeq (TA d))) =
      ((A.law (A.shift^[c] ω)).map (datL A ξ (A.shift^[c] ω) V'.1 b)).map (iota (denseSeq (TA d))) := by
    rw [AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable m1, AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable m2]
    refine (Measure.map_congr hB).trans (Eq.trans ?_ (Measure.map_congr hL).symm)
    have h2 := AEMeasurable.map_map_of_aemeasurable hpsi.aemeasurable hX
    rw [hXl, AEMeasurable.map_map_of_aemeasurable hpsi.aemeasurable Nor.measurable_low.aemeasurable] at h2
    exact h2.symm
  have h3 := congrArg (Measure.comap (iota (denseSeq (TA d)))) h1
  rwa [he.comap_map, he.comap_map] at h3

omit [NeZero d] in
/-- The probability that the data are not good. -/
theorem prob_not_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → Dat d} (hX : AEMeasurable X P) (ξ q : ℝ) (L : ℕ) :
    P {p | X p ∉ goodSet ξ q L} = P.map X (goodSet ξ q L)ᶜ := by
  have := Measure.isFiniteMeasure_map P X
  exact (Measure.map_apply₀ hX (null_goodSet ξ q L _).compl).symm

/-- (S5) for the bands. -/
theorem band_prob (hd : 2 ≤ d) {A : ScaleData d O} (hA : IsScaleFamily K ξ A) {q : ℝ} {L : ℕ} (hL : 10 ≤ L) {p₀ : ℝ≥0∞}
    (h : ∀ (ω : O) (V : A.Field K ω) (b : ℕ),
      A.law ω {p | ¬ LabelCertified ξ q (A.kD · ω) (A.kE · ω) (V.1.levels p) p.2.1 p.2.2 L ⊤ 0 b} ≤ p₀)
    (ω : O) (V : A.Field K ω) (c : ℕ) {b : ℕ} (hb : 1 ≤ b) {z : Space d} (hz : IsDyadic z) :
    A.law ω {p | datB A ξ ω V.1 c b z p ∉ goodSet ξ q L} ≤ p₀ := by
  obtain ⟨V'⟩ := hA.nonempty_field (A.shift^[c] ω)
  obtain ⟨m1, m2, h1⟩ := band_law hd hA ω V c hb hz V'
  have := hA.isProbabilityMeasure ω
  have := hA.isProbabilityMeasure (A.shift^[c] ω)
  rw [prob_not_good m1, h1, ← prob_not_good m2]
  refine le_trans (measure_mono_ae ?_) (h _ V' b)
  filter_upwards [hA.regular (A.shift^[c] ω)] with p hp hn hc
  exact hn ((mem_goodSet_iff hd hL (affMet_isLocallyRegular hp.1 _ _ _) (affMet_isLocallyRegular hp.2 _ _ _) fun i x => rfl).2 hc)

end NonposCharge.Proofs.Sys
