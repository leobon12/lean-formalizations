import NonposCharge.Proofs.S10DenA
import NonposCharge.Proofs.S02Band

/-!
# Lemma 10.10 (`lem:labeldensity`), part 2: the event `𝓑_j^ε` for one label

`evB` is the event that the band metrics `(D̂', Ê')` at `(z, c+b)` are in `𝓑⁺`. It has the probability of the label `(0,b)` under `P_{θ^c ω}` (`evB_prob`), it is determined by the metrics of (S4) and the band
fields (`evB_determined`), and it contains the label event if `‖g_j‖_* ≤ ε₁` (`evB_label`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Den
open NonposCharge.Proofs.Sys

variable {d : ℕ}

/-- The internal metrics in `𝐀` as a function of the families for `𝐔`. -/
def toA (e : FamU d × FamU d) : FamA d := fun F => (e.1 ⟨F.1, F.2.trans annA_sub_annU⟩, e.2 ⟨F.1, F.2.trans annA_sub_annU⟩)

theorem measurable_toA : Measurable (toA : FamU d × FamU d → FamA d) :=
  measurable_pi_iff.2 fun _ => ((measurable_pi_apply _).comp measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_snd)

variable [NeZero d] {K : NoiseKernel d}

section Rel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem band_eq_weyl (hd : 3 ≤ d) (S : Setup K P) (ξ : ℝ) (c b b₁ : ℕ) (z : Space d) :
    ∀ᵐ p ∂P, ∀ (κc κb : PosReal) (D : ExtMetric (Space d)), IsLocallyRegular D →
      bandMet S ξ κc κb c b z p D =
        weylMet (zoomMet ξ (κc * κb) (fun x => S.H 0 ((c + b + b₁ : ℕ) : ℝ) x p) z (c + b) D) (wg ξ (Cor.bfC S (Nat.le_add_right c b) z (b₁ : ℝ≥0) p)) := by
  filter_upwards [zoom_eq_band hd S ξ c b b₁ z] with p hp κc κb D hD
  have hr := bandMet_regular S ξ κc κb c b z p hD
  have hc : Continuous fun x => Cor.bf S c (c + b) z b₁ x p := Cor.continuous_bf S (Nat.le_add_right c b) z (b₁ : ℝ≥0) p
  rw [hp κc κb D hD]
  refine Eq.trans ?_ (weyl_add hr ξ hc.neg hc).symm
  refine (weyl_zero hr ξ).symm.trans ?_
  congr 1; funext x
  change _ = Real.exp (ξ * (-Cor.bf S c (c + b) z b₁ x p + Cor.bf S c (c + b) z b₁ x p))
  rw [neg_add_cancel]

theorem label_eq_weyl (hd : 3 ≤ d) (S : Setup K P) (ξ : ℝ) (c b : ℕ) (z : Space d) :
    ∀ᵐ p ∂P, ∀ (κ : ℕ → PosReal) (κc κb : PosReal), κ (c + b) = κc * κb → ∀ D : ExtMetric (Space d), IsLocallyRegular D →
      labelMet ξ κ (S.levels p) D z (c + b) = weylMet (bandMet S ξ κc κb c b z p D) fun x => Real.exp (ξ * S.coarseIncr b z (c + b) p x) := by
  filter_upwards [zoom_eq_band hd S ξ c b 0 z, Cor.label_eq_bf hd S b z (c + b) ((c + b : ℕ) : ℝ≥0) le_rfl] with p hp h1 κ κc κb hκ D hD
  have h5 := h1.1 0
  rw [Nat.add_sub_cancel] at h5
  have hr := bandMet_regular S ξ κc κb c b z p hD
  have hc : Continuous fun x => Cor.bf S c (c + b) z (0 : ℕ) x p := Cor.continuous_bf S (Nat.le_add_right c b) z ((0 : ℕ) : ℝ≥0) p
  rw [label_eq_zoom S ξ κ z (c + b) 0 p hD, hκ, hp κc κb D hD]
  refine (weyl_add hr ξ hc.neg (continuous_labelEta S p z _ _)).trans ?_
  congr 1; funext x
  rw [h5]; congr 2
  change -Cor.bf S c (c + b) z (0 : ℕ) x p + (Cor.bf S c (c + b) z (0 : ℕ) x p + S.coarseIncr b z (c + b) p x) = _
  ring

theorem ae_contDiff_coarseIncr (hd : 3 ≤ d) (S : Setup K P) (b : ℕ) (z : Space d) (j : ℕ) : ∀ᵐ p ∂P, ContDiff ℝ 1 (S.coarseIncr b z j p) := by
  have h : ∀ᵐ p ∂P, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => S.H 0 ((j - b : ℕ) : ℝ) x p := by
    rcases Nat.eq_zero_or_pos (j - b) with h0 | h0
    · refine Eventually.of_forall fun p => ?_
      have : (fun x => S.H 0 ((j - b : ℕ) : ℝ) x p) = fun _ => 0 := funext fun x => by rw [h0, Nat.cast_zero]; exact S.band_self 0 x p
      rw [this]; exact contDiff_const
    · exact (band_field_smooth hd S (Nat.cast_pos.2 h0) (lt_add_one ((j - b : ℕ) : ℝ))).1
  filter_upwards [h] with p hp
  unfold Setup.coarseIncr
  exact ((hp.of_le (by exact_mod_cast le_top)).comp (contDiff_const.add (contDiff_id.const_smul _))).sub contDiff_const

end Rel

variable {ξ : ℝ} {O : Type*}

/-- The pair of the band metrics at `(z, c+b)`, on `𝐀`. -/
def bandPair (A : ScaleData d O) (ξ : ℝ) (ω : O) (S : Setup K (A.law ω)) (c b : ℕ) (z : Space d) (p : Triple d) : FamA d :=
  annPair (bandMet S ξ (A.kD c ω) (A.kD b (A.shift^[c] ω)) c b z p p.2.1) (bandMet S ξ (A.kE c ω) (A.kE b (A.shift^[c] ω)) c b z p p.2.2)

/-- The pair of the metrics of the label `(0,b)`, on `𝐀`. -/
def labPair (A : ScaleData d O) (ξ : ℝ) (ω : O) (S : Setup K (A.law ω)) (z : Space d) (j : ℕ) (p : Triple d) : FamA d :=
  annPair (labelMet ξ (A.kD · ω) (S.levels p) p.2.1 z j) (labelMet ξ (A.kE · ω) (S.levels p) p.2.2 z j)

/-- The event `𝓑_j^ε`. -/
def evB (A : ScaleData d O) (ξ : ℝ) (ω : O) (S : Setup K (A.law ω)) (c b : ℕ) (z : Space d) (T' : Set (FamA d)) : Set (Triple d) :=
  {p | bandPair A ξ ω S c b z p ∈ T'}

theorem aemeasurable_bandPair (hd : 2 ≤ d) {A : ScaleData d O} (hA : IsScaleFamily K ξ A) (ω : O) (V : A.Field K ω) (c : ℕ) {b : ℕ} (hb : 1 ≤ b)
    {z : Space d} (hz : IsDyadic z) : AEMeasurable (bandPair A ξ ω V.1 c b z) (A.law ω) := by
  obtain ⟨V'⟩ := hA.nonempty_field (A.shift^[c] ω)
  exact (measurable_toA.comp measurable_snd).comp_aemeasurable (band_law hd hA ω V c hb hz V').1

theorem evB_prob (hd : 2 ≤ d) {A : ScaleData d O} (hA : IsScaleFamily K ξ A) {T' : Set (FamA d)} (hT : IsUniversallyMeasurable T')
    (ω : O) (V : A.Field K ω) (c : ℕ) {b : ℕ} (hb : 1 ≤ b) {z : Space d} (hz : IsDyadic z) (V' : A.Field K (A.shift^[c] ω)) :
    A.law ω (evB A ξ ω V.1 c b z T') = A.law (A.shift^[c] ω) {p | labPair A ξ (A.shift^[c] ω) V'.1 0 b p ∈ T'} := by
  obtain ⟨m1, m2, h⟩ := band_law hd hA ω V c hb hz V'
  have := hA.isProbabilityMeasure ω
  have := hA.isProbabilityMeasure (A.shift^[c] ω)
  have hr : Measurable fun e : Dat d => toA e.2 := measurable_toA.comp measurable_snd
  have n1 := hr.comp_aemeasurable m1
  have n2 := hr.comp_aemeasurable m2
  have h1 := congrArg (Measure.map fun e : Dat d => toA e.2) h
  rw [AEMeasurable.map_map_of_aemeasurable hr.aemeasurable m1, AEMeasurable.map_map_of_aemeasurable hr.aemeasurable m2] at h1
  have := Measure.isFiniteMeasure_map (A.law ω) ((fun e : Dat d => toA e.2) ∘ datB A ξ ω V.1 c b z)
  have := Measure.isFiniteMeasure_map (A.law (A.shift^[c] ω)) ((fun e : Dat d => toA e.2) ∘ datL A ξ (A.shift^[c] ω) V'.1 b)
  exact (Measure.map_apply₀ n1 (hT _)).symm.trans ((congrArg (fun μ => μ T') h1).trans (Measure.map_apply₀ n2 (hT _)))

/-- The data `(Ĥ'_{b₁}, D⁰, E⁰)` have a version which is measurable for the `σ`-algebra of Lemma 9.10. -/
theorem exists_version {A : ScaleData d O} (hA : IsScaleFamily K ξ A) (ω : O) (V : A.Field K ω) (c b b₁ : ℕ) (z : Space d) :
    ∃ T : Triple d → DatW d, Measurable[sigY ξ V.1 z (c + b) b₁ ⊔ Cor.sig V.1 c (c + b) z] T ∧
      (fun p => ((Cor.bfC V.1 (Nat.le_add_right c b) z (b₁ : ℝ≥0) p).restrict annA,
        famU (zoomMet ξ (A.kD (c + b) ω) (fun x => V.1.H 0 ((c + b + b₁ : ℕ) : ℝ) x p) z (c + b) p.2.1),
        famU (zoomMet ξ (A.kE (c + b) ω) (fun x => V.1.H 0 ((c + b + b₁ : ℕ) : ℝ) x p) z (c + b) p.2.2))) =ᵐ[A.law ω] T := by
  have hcb := Nat.le_add_right c b
  obtain ⟨k, hk⟩ : ∃ k, k = c + b + b₁ := ⟨_, rfl⟩
  have hc : ∀ p, Continuous fun x => V.1.H 0 (k : ℝ) x p := fun p => V.1.continuous_H (Nat.cast_nonneg _) p
  have hX := Nor.aemeasurable_zoomX hA ω V k Nor.isDyadic_zero
  have a1 := aemeasurable_raw (D := fun p : Triple d => p.2.1) hc k ((hA.regular ω).mono fun p h => h.1) ((measurable_fst.comp measurable_snd).comp_aemeasurable hX) (zU z (c + b))
  have a2 := aemeasurable_raw (D := fun p : Triple d => p.2.2) hc k ((hA.regular ω).mono fun p h => h.2) ((measurable_snd.comp measurable_snd).comp_aemeasurable hX) (zU z (c + b))
  have m1 : Measurable[wnsComplete (rawSig ξ V.1 (zU z (c + b)) k) (A.law ω)] _ := mk_measurable a1 (@measurable_pi_iff _ _ _ (rawSig ξ V.1 (zU z (c + b)) k) _ _ |>.2 fun F => Measurable.of_comap_le
    (le_iSup₂_of_le (f := fun (F : Polycube d) (_ : (F : Set (Space d)) ⊆ zU z (c + b)) => _) F.1 F.2 le_sup_left))
  have m2 : Measurable[wnsComplete (rawSig ξ V.1 (zU z (c + b)) k) (A.law ω)] _ := mk_measurable a2 (@measurable_pi_iff _ _ _ (rawSig ξ V.1 (zU z (c + b)) k) _ _ |>.2 fun F => Measurable.of_comap_le
    (le_iSup₂_of_le (f := fun (F : Polycube d) (_ : (F : Set (Space d)) ⊆ zU z (c + b)) => _) F.1 F.2 le_sup_right))
  subst hk
  refine ⟨fun p => (Cor.bfA V.1 hcb z (b₁ : ℝ≥0) p,
    affFam (twoPow (-((c + b : ℕ) : ℝ))) z (twoPow ((c + b : ℕ) : ℝ) * (A.kD (c + b) ω)⁻¹, a1.mk _ p),
    affFam (twoPow (-((c + b : ℕ) : ℝ))) z (twoPow ((c + b : ℕ) : ℝ) * (A.kE (c + b) ω)⁻¹, a2.mk _ p)), ?_, ?_⟩
  · refine Measurable.prodMk ((Cor.measurable_bfA V.1 hcb z (b₁ : ℝ≥0)).mono le_sup_right le_rfl) (Measurable.prodMk ?_ ?_)
    · exact (measurable_affFam _ z).comp (measurable_const.prodMk (m1.mono le_sup_left le_rfl))
    · exact (measurable_affFam _ z).comp (measurable_const.prodMk (m2.mono le_sup_left le_rfl))
  · filter_upwards [hA.regular ω, a1.ae_eq_mk, a2.ae_eq_mk] with p hp e1 e2
    exact congrArg (Prod.mk _) (congrArg₂ Prod.mk ((famU_zoom hp.1 ξ _ (hc p) z (c + b)).trans (congrArg (fun m => affFam _ z (_, m)) e1))
      ((famU_zoom hp.2 ξ _ (hc p) z (c + b)).trans (congrArg (fun m => affFam _ z (_, m)) e2)))

theorem evB_determined (hd : 3 ≤ d) (hξ : 0 < ξ) {A : ScaleData d O} (hA : IsScaleFamily K ξ A) {T' : Set (FamA d)} (hT : IsUniversallyMeasurable T')
    (ω : O) (V : A.Field K ω) (c : ℕ) {b : ℕ} (hb : 1 ≤ b) (b₁ : ℕ) {z : Space d} (hz : IsDyadic z) :
    DeterminedBy (A.law ω) (sigY ξ V.1 z (c + b) b₁ ⊔ Cor.sig V.1 c (c + b) z) (evB A ξ ω V.1 c b z T') := by
  have := hA.isProbabilityMeasure ω
  have hX := aemeasurable_bandPair (by omega) hA ω V c hb hz
  have := Measure.isFiniteMeasure_map (A.law ω) (bandPair A ξ ω V.1 c b z)
  obtain ⟨B, hB, hBe⟩ := (hT ((A.law ω).map (bandPair A ξ ω V.1 c b z))).exists_measurable_superset_ae_eq |>.imp fun G h => h.2
  obtain ⟨B', hB', hiff⟩ := exists_borel (d := d) (by omega) hξ.le hB
  obtain ⟨T, hTm, hTe⟩ := exists_version hA ω V c b b₁ z
  refine ⟨T ⁻¹' B', hTm hB', ?_⟩
  have h1 : bandPair A ξ ω V.1 c b z ⁻¹' B =ᵐ[A.law ω] bandPair A ξ ω V.1 c b z ⁻¹' T' :=
    ae_of_ae_map hX hBe
  refine EventuallyEq.trans h1.symm ?_
  filter_upwards [hA.regular ω, band_eq_weyl hd V.1 ξ c b b₁ z, hTe] with p hp h2 h3
  have hc : Continuous fun x => V.1.H 0 ((c + b + b₁ : ℕ) : ℝ) x p := V.1.continuous_H (Nat.cast_nonneg _) p
  have h4 := hiff (Cor.bfC V.1 (Nat.le_add_right c b) z (b₁ : ℝ≥0) p) _ _ (Nor.zoomMet_isLocallyRegular ξ (A.kD (c + b) ω) hc z (c + b) hp.1)
    (Nor.zoomMet_isLocallyRegular ξ (A.kE (c + b) ω) hc z (c + b) hp.2)
  rw [h3] at h4
  refine propext (Iff.trans ?_ h4)
  change bandPair A ξ ω V.1 c b z p ∈ B ↔ _
  rw [bandPair, h2 _ _ _ hp.1, h2 _ _ _ hp.2, ← (hA.cocycle _ (Or.inl rfl)).2.1, ← (hA.cocycle _ (Or.inr rfl)).2.1]

theorem evB_label (hd : 3 ≤ d) {A : ScaleData d O} (hA : IsScaleFamily K ξ A) {ε₁ : ℝ} {T T' : Set (FamA d)}
    (h : ∀ D' E' : ExtMetric (Space d), IsLocallyRegular D' → IsLocallyRegular E' → ∀ g : Space d → ℝ, ContDiff ℝ 1 g →
        annPair (weylMet D' fun x => Real.exp (ξ * g x)) (weylMet E' fun x => Real.exp (ξ * g x)) ∈ T →
        starNorm g ≤ ENNReal.ofReal ε₁ → annPair D' E' ∈ T')
    (ω : O) (V : A.Field K ω) (c b : ℕ) (z : Space d) :
    ∀ᵐ p ∂A.law ω, labPair A ξ ω V.1 z (c + b) p ∈ T → starNorm (V.1.coarseIncr b z (c + b) p) ≤ ENNReal.ofReal ε₁ → p ∈ evB A ξ ω V.1 c b z T' := by
  filter_upwards [hA.regular ω, label_eq_weyl hd V.1 ξ c b z, ae_contDiff_coarseIncr hd V.1 b z (c + b)] with p hp h1 h2 h3 h4
  refine h _ _ (bandMet_regular V.1 ξ _ _ c b z p hp.1) (bandMet_regular V.1 ξ _ _ c b z p hp.2) _ h2 ?_ h4
  rw [← h1 (A.kD · ω) _ _ ((hA.cocycle _ (Or.inl rfl)).2.1 c b ω) _ hp.1, ← h1 (A.kE · ω) _ _ ((hA.cocycle _ (Or.inr rfl)).2.1 c b ω) _ hp.2]
  exact h3

/-- The event for the label `(z,j)`. -/
theorem label_pack (hd : 3 ≤ d) (hξ : 0 < ξ) {A : ScaleData d O} (hA : IsScaleFamily K ξ A) {ε₁ : ℝ} {T T' : Set (FamA d)} (hT : IsUniversallyMeasurable T')
    (h : ∀ D' E' : ExtMetric (Space d), IsLocallyRegular D' → IsLocallyRegular E' → ∀ g : Space d → ℝ, ContDiff ℝ 1 g →
        annPair (weylMet D' fun x => Real.exp (ξ * g x)) (weylMet E' fun x => Real.exp (ξ * g x)) ∈ T →
        starNorm g ≤ ENNReal.ofReal ε₁ → annPair D' E' ∈ T')
    (V : ∀ ω, A.Field K ω) (ω : O) {b j : ℕ} (b₁ : ℕ) (hb : 1 ≤ b) (hbj : b ≤ j) {z : Space d} (hz : IsDyadic z) :
    ∃ Ev : Set (Triple d), DeterminedBy (A.law ω) (sigY ξ (V ω).1 z j b₁ ⊔ Cor.sig (V ω).1 (j - b) j z) Ev ∧
      A.law ω Ev = A.law (A.shift^[j - b] ω) {p | labPair A ξ (A.shift^[j - b] ω) (V (A.shift^[j - b] ω)).1 0 b p ∈ T'} ∧
      ∀ᵐ p ∂A.law ω, labPair A ξ ω (V ω).1 z j p ∈ T → starNorm ((V ω).1.coarseIncr b z j p) ≤ ENNReal.ofReal ε₁ → p ∈ Ev := by
  obtain ⟨c, rfl⟩ : ∃ c, j = c + b := ⟨j - b, by omega⟩
  rw [Nat.add_sub_cancel]
  exact ⟨evB A ξ ω (V ω).1 c b z T', evB_determined hd hξ hA hT ω (V ω) c hb b₁ hz, evB_prob (by omega) hA hT ω (V ω) c hb hz _,
    evB_label hd hA h ω (V ω) c b z⟩

end NonposCharge.Proofs.Den
