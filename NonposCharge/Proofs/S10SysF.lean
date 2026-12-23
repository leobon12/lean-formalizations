import NonposCharge.Proofs.S10SysE
import NonposCharge.Proofs.S10SysG

/-!
# Corollary 10.3 (`cor:certsystem`), part 6: the events for one label

`D⁰ = 2^j κ_j^{-1} (e^{-ξ H_{j+b₁}} · D)(z + 2^{-j}·, z + 2^{-j}·)` is a function of the metrics in (S4). It is `e^{-ξ Ĥ'_{b₁}} · (band metric)` (`zoom_eq_band`), and the label metric is
`e^{ξ Ĥ_{b₁}} · D⁰` (`label_eq_zoom`). `exists_event`: the event that `D⁰, E⁰` and the band field are certified and `|Ĥ'_{b₁}| ≤ M` on `𝐀`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Sys

variable {d : ℕ}

theorem expPos_zero : expPos 0 = 1 := Subtype.ext Real.exp_zero

theorem weyl_zero {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (ξ : ℝ) : (weylMet D fun _ => Real.exp (ξ * 0)) = D := by
  have h := Nor.weylMet_const hD (expPos (ξ * 0))
  rw [mul_zero, expPos_zero, Nor.smulMet_one, Positive.val_one] at h
  rw [mul_zero, Real.exp_zero]
  exact h

theorem neg_weight (ξ : ℝ) (f : Space d → ℝ) : (fun x => Real.exp (-ξ * f x)) = fun x => Real.exp (ξ * (-f x)) := by
  funext x; congr 1; ring

variable [NeZero d] {K : NoiseKernel d}

section Rel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem label_eq_zoom (S : Setup K P) (ξ : ℝ) (κ : ℕ → PosReal) (z : Space d) (j b₁ : ℕ) (p : Ω) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) :
    labelMet ξ κ (S.levels p) D z j = weylMet (zoomMet ξ (κ j) (fun x => S.H 0 ((j + b₁ : ℕ) : ℝ) x p) z j D)
      fun x => Real.exp (ξ * labelEta (S.levels p) z j b₁ x) := by
  have hc : Continuous fun x => S.H 0 ((j + b₁ : ℕ) : ℝ) x p := S.continuous_H (Nat.cast_nonneg _) p
  rw [zoomMet, neg_weight, weyl_aff_exp hD _ _ z ξ (-S.H 0 j z p) (f := fun x => -S.H 0 ((j + b₁ : ℕ) : ℝ) x p) (f' := fun _ => 0) hc.neg continuous_const (fun x => ?_), weyl_zero hD, labelMet, unitAt]
  · congr 1
    rw [mul_inv, mul_inv, twoPow_neg_inv, expPos_inv, mul_neg]; rfl
  · change -S.H 0 ((j + b₁ : ℕ) : ℝ) (z + (2 : ℝ) ^ (-(j : ℝ)) • x) p + (S.H 0 ((j + b₁ : ℕ) : ℝ) (z + (2 : ℝ) ^ (-(j : ℝ)) • x) p - S.H 0 j z p) = 0 + -S.H 0 j z p
    ring

theorem zoom_eq_band (hd : 3 ≤ d) (S : Setup K P) (ξ : ℝ) (c b b₁ : ℕ) (z : Space d) :
    ∀ᵐ p ∂P, ∀ (κc κb : PosReal) (D : ExtMetric (Space d)), IsLocallyRegular D →
      zoomMet ξ (κc * κb) (fun x => S.H 0 ((c + b + b₁ : ℕ) : ℝ) x p) z (c + b) D =
        weylMet (bandMet S ξ κc κb c b z p D) fun x => Real.exp (ξ * -Cor.bf S c (c + b) z b₁ x p) := by
  filter_upwards [ae_band_split hd S ((c + b + b₁ : ℕ) : ℝ≥0)] with p hp κc κb D hD
  have hc : Continuous fun x => S.H 0 c x p := S.continuous_H (Nat.cast_nonneg _) p
  have hk : Continuous fun x => S.H 0 ((c + b + b₁ : ℕ) : ℝ) x p := S.continuous_H (Nat.cast_nonneg _) p
  have e : twoPow (-(c : ℝ)) * twoPow (-(b : ℝ)) = twoPow (-((c + b : ℕ) : ℝ)) := by
    rw [← twoPow_add]; congr 1; push_cast; ring
  rw [bandMet, zoomMet, zoomMet, affMet_affMet, neg_weight, neg_weight, e,
    weyl_aff_exp hD _ _ z ξ (S.H c ((c + b : ℕ) : ℝ) z p) (f := fun x => -S.H 0 c x p) (f' := fun x => -S.H 0 ((c + b + b₁ : ℕ) : ℝ) x p) hc.neg hk.neg fun x => ?_]
  · congr 1
    rw [cst, Nat.cast_add, twoPow_add, ← expPos_inv]
    generalize twoPow (c : ℝ) = A; generalize twoPow (b : ℝ) = B; generalize expPos (ξ * S.H c ((c : ℝ) + b) z p) = E
    rw [mul_inv]
    calc A * B * (κc⁻¹ * κb⁻¹) = B * κb⁻¹ * A * κc⁻¹ * (E⁻¹ * E) := by rw [inv_mul_cancel, mul_one]; ac_rfl
      _ = _ := by ac_rfl
  · have h1 := hp c (Nat.cast_le.2 (by omega)) (z + (2 : ℝ) ^ (-((c + b : ℕ) : ℝ)) • x)
    rw [NNReal.coe_natCast] at h1
    change -S.H 0 c (z + (2 : ℝ) ^ (-((c + b : ℕ) : ℝ)) • x) p + -(S.H c (((c + b : ℕ) : ℝ) + b₁) (z + (2 : ℝ) ^ (-((c + b : ℕ) : ℝ)) • x) p - S.H c ((c + b : ℕ) : ℝ) z p) = -S.H 0 ((c + b + b₁ : ℕ) : ℝ) (z + (2 : ℝ) ^ (-((c + b : ℕ) : ℝ)) • x) p + S.H c ((c + b : ℕ) : ℝ) z p
    rw [h1, Nat.cast_add (c + b) b₁]; ring

theorem sig_le (S : Setup K P) {c j : ℕ} (h : c ≤ j) (z : Space d) : Cor.sig S c j z ≤ ‹MeasurableSpace Ω› := by
  have h' : (c : ℝ) ≤ j := Nat.cast_le.2 h
  exact sup_le (iSup_le fun l => iSup_le fun hl => iSup₂_le fun x _ => (S.measurable_H (by linarith) _).comap_le)
    (iSup₂_le fun x _ => (S.measurable_H h' _).comap_le)

end Rel

variable {ξ : ℝ} {O : Type*}

/-- The data `(Ĥ', D⁰, E⁰)`. -/
def dat0 (A : ScaleData d O) (ξ : ℝ) (ω : O) (S : Setup K (A.law ω)) (c b b₁ : ℕ) (z : Space d) (p : Triple d) : Dat d :=
  (fun i => Cor.bfA S (Nat.le_add_right c b) z (i : ℝ≥0) p,
    famU (zoomMet ξ (A.kD (c + b) ω) (fun x => S.H 0 ((c + b + b₁ : ℕ) : ℝ) x p) z (c + b) p.2.1),
    famU (zoomMet ξ (A.kE (c + b) ω) (fun x => S.H 0 ((c + b + b₁ : ℕ) : ℝ) x p) z (c + b) p.2.2))

/-- The event for one label. -/
def ev (A : ScaleData d O) (ξ q M : ℝ) (L₁ : ℕ) (ω : O) (S : Setup K (A.law ω)) (c b b₁ : ℕ) (z : Space d) : Set (Triple d) :=
  {p | dat0 A ξ ω S c b b₁ z p ∈ goodSet ξ q L₁ ∧ Cor.bfA S (Nat.le_add_right c b) z (b₁ : ℝ≥0) p ∈ Metric.closedBall 0 M}

theorem mem_ball_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {c j : ℕ} (h : c ≤ j) (z : Space d) (b₁ : ℕ) {M : ℝ} (hM : 0 ≤ M) (p : Ω) :
    Cor.bfA S h z (b₁ : ℝ≥0) p ∈ Metric.closedBall 0 M ↔ ∀ x ∈ (annA : Set (Space d)), |Cor.bf S c j z b₁ x p| ≤ M := by
  rw [mem_closedBall_zero_iff, ContinuousMap.norm_le _ hM]
  exact ⟨fun h1 x hx => h1 ⟨x, hx⟩, fun h1 x => h1 x x.2⟩

theorem ev_prob (hd : 3 ≤ d) (hξ : 0 < ξ) {A : ScaleData d O} (hA : IsScaleFamily K ξ A) {q : ℝ} {L b₁ : ℕ} (hL : 10 ≤ L) (hLb : L ≤ b₁) {p₀ : ℝ≥0∞}
    (h : ∀ (ω : O) (V : A.Field K ω) (b : ℕ),
      A.law ω {p | ¬ LabelCertified ξ q (A.kD · ω) (A.kE · ω) (V.1.levels p) p.2.1 p.2.2 L ⊤ 0 b} ≤ p₀)
    (ω : O) (V : A.Field K ω) (c : ℕ) {b : ℕ} (hb : 1 ≤ b) {z : Space d} (hz : IsDyadic z) :
    A.law ω (ev A ξ q (L * b₁) (lam ξ (L * b₁) L) ω V.1 c b b₁ z)ᶜ ≤ p₀ := by
  have hM : (0 : ℝ) ≤ L * b₁ := by positivity
  refine le_trans (measure_mono_ae ?_) (band_prob (by omega) hA hL h ω V c hb hz)
  filter_upwards [hA.regular ω, zoom_eq_band hd V.1 ξ c b b₁ z] with p hp hz hn hg
  refine hn ?_
  have h1 := (mem_goodSet_iff (by omega) hL (bandMet_regular V.1 ξ _ _ c b z p hp.1) (bandMet_regular V.1 ξ _ _ c b z p hp.2)
    (η := fun (i : ℕ) x => Cor.bf V.1 c (c + b) z i x p) fun i x => rfl).1 hg
  have h2 : ∀ x ∈ (annA : Set (Space d)), |Cor.bf V.1 c (c + b) z b₁ x p| ≤ L * b₁ := h1.bound b₁ hLb
  have hbc : Continuous fun x => -Cor.bf V.1 c (c + b) z b₁ x p := (Cor.continuous_bf V.1 (Nat.le_add_right c b) z (b₁ : ℝ≥0) p).neg
  have h3 := cert_weyl (η' := fun (i : ℕ) x => Cor.bf V.1 c (c + b) z i x p) hξ hM (bandMet_regular V.1 ξ _ _ c b z p hp.1)
    (bandMet_regular V.1 ξ _ _ c b z p hp.2) hbc (fun x hx => by rw [abs_neg]; exact h2 x hx) (fun i x _ => by rw [sub_self, abs_zero]; exact hM) h1
  rw [← hz _ _ _ hp.1, ← hz _ _ _ hp.2, ← (hA.cocycle _ (Or.inl rfl)).2.1, ← (hA.cocycle _ (Or.inr rfl)).2.1] at h3
  have hc : Continuous fun x => V.1.H 0 ((c + b + b₁ : ℕ) : ℝ) x p := V.1.continuous_H (Nat.cast_nonneg _) p
  exact ⟨(mem_goodSet_iff (by omega) (hL.trans (le_lam hξ hM L)) (Nor.zoomMet_isLocallyRegular ξ _ hc z _ hp.1) (Nor.zoomMet_isLocallyRegular ξ _ hc z _ hp.2)
    fun i x => rfl).2 h3, (mem_ball_iff V.1 _ z b₁ hM p).2 h2⟩

theorem ev_label (hd : 3 ≤ d) (hξ : 0 < ξ) {A : ScaleData d O} (hA : IsScaleFamily K ξ A) {q M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) {L₁ : ℕ} (hL : 10 ≤ L₁)
    (ω : O) (V : A.Field K ω) (c b b₁ : ℕ) (z : Space d) :
    ∀ᵐ p ∂A.law ω, p ∈ ev A ξ q M L₁ ω V.1 c b b₁ z → starNorm (V.1.coarseIncr b z (c + b) p) ≤ ENNReal.ofReal ε →
      LabelCertified ξ q (A.kD · ω) (A.kE · ω) (V.1.levels p) p.2.1 p.2.2 (lam ξ (M + ε) L₁) ⊤ z (c + b) := by
  filter_upwards [hA.regular ω, Cor.label_eq_bf hd V.1 b z (c + b) ((c + b : ℕ) : ℝ≥0) le_rfl] with p hp h1 hev hstar
  have hc : Continuous fun x => V.1.H 0 ((c + b + b₁ : ℕ) : ℝ) x p := V.1.continuous_H (Nat.cast_nonneg _) p
  have r1 := Nor.zoomMet_isLocallyRegular ξ (A.kD (c + b) ω) hc z (c + b) hp.1
  have r2 := Nor.zoomMet_isLocallyRegular ξ (A.kE (c + b) ω) hc z (c + b) hp.2
  have h2 := (mem_goodSet_iff (by omega) hL r1 r2 (η := fun (i : ℕ) x => Cor.bf V.1 c (c + b) z i x p) fun i x => rfl).1 hev.1
  have h3 := (mem_ball_iff V.1 _ z b₁ hM p).1 hev.2
  have hg : ∀ x ∈ (annA : Set (Space d)), |V.1.coarseIncr b z (c + b) p x| ≤ ε := fun x hx => by
    have h4 : ENNReal.ofReal |V.1.coarseIncr b z (c + b) p x| ≤ ENNReal.ofReal ε :=
      ((le_max_left _ _).trans (le_iSup₂ (f := fun x (_ : x ∈ cbox (0 : Space d) 17) =>
        max (ENNReal.ofReal |V.1.coarseIncr b z (c + b) p x|) (ENNReal.ofReal ‖fderiv ℝ (V.1.coarseIncr b z (c + b) p) x‖)) x (annA_subset hx))).trans hstar
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).1 h4
  have h5 := h1.1
  rw [Nat.add_sub_cancel] at h5
  rw [LabelCertified, label_eq_zoom V.1 ξ _ z (c + b) b₁ p hp.1, label_eq_zoom V.1 ξ _ z (c + b) b₁ p hp.2]
  refine cert_weyl hξ (by linarith) r1 r2 (continuous_labelEta V.1 p z _ _) (fun x hx => ?_) (fun i x hx => ?_) h2
  · rw [h5]; exact (abs_add_le _ _).trans (add_le_add (h3 x hx) (hg x hx))
  · rw [h5, add_sub_cancel_left]; exact (hg x hx).trans (by linarith)

/-! ### The event is a function of the metrics in (S4) and the band fields -/

omit [NeZero d] in
theorem fam_affMet {U : Set (Space d)} (hU : IsOpen U) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (c r : PosReal) (z : Space d) (F : Polycube d)
    (h : affE r z '' F ⊆ U) : (affMet c r z D).fam F = Nor.smulLSC c (pullF r z F (famO U D)) := by
  refine Appendix.EpigraphFun.ext fun p => ?_
  change (affMet c r z D).fam F p = ENNReal.ofReal c * outD (famO U D) (affE r z '' F) (affE r z p.1) (affE r z p.2)
  rw [(affMet_isLocallyRegular hD c r z).fam_apply, affMet_intDist, outD_famO hU hD (F.isCompact.image (continuous_affE r z))
    ((polycube_isConnected F).image _ (continuous_affE r z).continuousOn) h]

omit [NeZero d] in
theorem aemeasurable_raw {P : Measure (Triple d)} {D : Triple d → ExtMetric (Space d)} {κ : PosReal} {f : Triple d → Space d → ℝ} (hf : ∀ p, Continuous (f p)) (k : ℕ)
    (hD : ∀ᵐ p ∂P, IsLocallyRegular (D p)) (h : AEMeasurable (fun p => zoomMet ξ κ (f p) 0 k (D p)) P) (U : Set (Space d)) :
    AEMeasurable (fun p => famO U (weylMet (D p) fun x => Real.exp (-ξ * f p x))) P := by
  refine aemeasurable_pi_iff.2 fun F => ?_
  have h1 : AEMeasurable (fun p => famO univ (zoomMet ξ κ (f p) 0 k (D p))) P := (measurable_famO univ).comp_aemeasurable h
  refine (((Nor.continuous_smulLSC F.1.1).measurable.comp (measurable_const.prodMk (measurable_pullF (twoPow (-(k : ℝ)))⁻¹
    (-(((twoPow (-(k : ℝ)))⁻¹ : PosReal) : ℝ) • (0 : Space d)) F.1))).comp_aemeasurable (f := fun p => famO univ (zoomMet ξ κ (f p) 0 k (D p)))
      (g := fun m => Nor.smulLSC (twoPow (k : ℝ) * κ⁻¹)⁻¹ (pullF (twoPow (-(k : ℝ)))⁻¹ (-(((twoPow (-(k : ℝ)))⁻¹ : PosReal) : ℝ) • (0 : Space d)) F.1 m)) h1).congr ?_
  filter_upwards [hD] with p hp
  have h2 := fam_affMet isOpen_univ (Nor.zoomMet_isLocallyRegular ξ κ (hf p) 0 k hp) (twoPow (k : ℝ) * κ⁻¹)⁻¹ (twoPow (-(k : ℝ)))⁻¹
    (-(((twoPow (-(k : ℝ)))⁻¹ : PosReal) : ℝ) • (0 : Space d)) F.1 (subset_univ _)
  refine h2.symm.trans ?_
  rw [zoomMet, affMet_back]; rfl

omit [NeZero d] in
theorem famU_zoom {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (ξ : ℝ) (κ : PosReal) {f : Space d → ℝ} (hf : Continuous f) (z : Space d) (j : ℕ) :
    famU (zoomMet ξ κ f z j D) = affFam (twoPow (-(j : ℝ))) z (twoPow (j : ℝ) * κ⁻¹, famO (zU z j) (weylMet D fun x => Real.exp (-ξ * f x))) :=
  famU_affMet (isOpen_zU z j) (weylMet_isLocallyRegular hD (continuous_expf (-ξ) hf) fun _ => Real.exp_pos _) _ _ z Subset.rfl

/-- A version of `X`, `X` measurable for `m`, is measurable for the completion of `m`. -/
theorem mk_measurable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω} {X : Ω → E} (hX : AEMeasurable X P) (hm : Measurable[m] X) :
    Measurable[wnsComplete m P] (hX.mk X) := fun B hB => ⟨hX.measurable_mk hB, X ⁻¹' B, hm hB, hX.ae_eq_mk.symm.preimage B⟩

/-- The `σ`-algebra `𝓨_j` of Lemma 9.10. -/
@[reducible] def sigY {P : Measure (Triple d)} (ξ : ℝ) (S : Setup K P) (z : Space d) (j b₁ : ℕ) : MeasurableSpace (Triple d) :=
  wnsComplete (rawSig ξ S (zU z j) (j + b₁)) P

theorem ev_determined {A : ScaleData d O} (hA : IsScaleFamily K ξ A) (q M : ℝ) (L₁ : ℕ)
    (ω : O) (V : A.Field K ω) (c b b₁ : ℕ) (z : Space d) :
    DeterminedBy (A.law ω) (sigY ξ V.1 z (c + b) b₁ ⊔ Cor.sig V.1 c (c + b) z)
      (ev A ξ q M L₁ ω V.1 c b b₁ z) := by
  have := hA.isProbabilityMeasure ω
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
  let T : Triple d → Dat d := fun p => (fun i => Cor.bfA V.1 hcb z (i : ℝ≥0) p,
    affFam (twoPow (-((c + b : ℕ) : ℝ))) z (twoPow ((c + b : ℕ) : ℝ) * (A.kD (c + b) ω)⁻¹, a1.mk _ p),
    affFam (twoPow (-((c + b : ℕ) : ℝ))) z (twoPow ((c + b : ℕ) : ℝ) * (A.kE (c + b) ω)⁻¹, a2.mk _ p))
  have hbf : ∀ i : ℕ, Measurable[sigY ξ V.1 z (c + b) b₁ ⊔ Cor.sig V.1 c (c + b) z] (Cor.bfA V.1 hcb z (i : ℝ≥0)) := fun i =>
    (Cor.measurable_bfA V.1 hcb z (i : ℝ≥0)).mono le_sup_right le_rfl
  have hT : Measurable[sigY ξ V.1 z (c + b) b₁ ⊔ Cor.sig V.1 c (c + b) z] T := by
    refine Measurable.prodMk (@measurable_pi_iff _ _ _ (sigY ξ V.1 z (c + b) b₁ ⊔ Cor.sig V.1 c (c + b) z) _ _ |>.2 hbf) (Measurable.prodMk ?_ ?_)
    · exact (measurable_affFam _ z).comp (measurable_const.prodMk (m1.mono le_sup_left le_rfl))
    · exact (measurable_affFam _ z).comp (measurable_const.prodMk (m2.mono le_sup_left le_rfl))
  have hT' : Measurable T := hT.mono (sup_le (wnsComplete_le _ _) (sig_le V.1 hcb z)) le_rfl
  have hTd : dat0 A ξ ω V.1 c b b₁ z =ᵐ[A.law ω] T := by
    filter_upwards [hA.regular ω, a1.ae_eq_mk, a2.ae_eq_mk] with p hp e1 e2
    exact congrArg (Prod.mk _) (congrArg₂ Prod.mk ((famU_zoom hp.1 ξ _ (hc p) z (c + b)).trans (congrArg (fun m => affFam _ z (_, m)) e1))
      ((famU_zoom hp.2 ξ _ (hc p) z (c + b)).trans (congrArg (fun m => affFam _ z (_, m)) e2)))
  have := Measure.isFiniteMeasure_map (A.law ω) T
  obtain ⟨G, hG, hGe⟩ := (null_goodSet ξ q L₁ ((A.law ω).map T)).exists_measurable_superset_ae_eq |>.imp fun G h => h.2
  refine ⟨T ⁻¹' G ∩ Cor.bfA V.1 hcb z (b₁ : ℝ≥0) ⁻¹' Metric.closedBall 0 M,
    @MeasurableSet.inter _ (sigY ξ V.1 z (c + b) b₁ ⊔ Cor.sig V.1 c (c + b) z) _ _ (hT hG) (hbf b₁ Metric.isClosed_closedBall.measurableSet), ?_⟩
  have h1 : T ⁻¹' G =ᵐ[A.law ω] T ⁻¹' goodSet ξ q L₁ := Measure.QuasiMeasurePreserving.preimage_ae_eq ⟨hT', Measure.AbsolutelyContinuous.rfl⟩ hGe
  have h2 : dat0 A ξ ω V.1 c b b₁ z ⁻¹' goodSet ξ q L₁ =ᵐ[A.law ω] T ⁻¹' goodSet ξ q L₁ := hTd.preimage _
  exact (h2.trans h1.symm).inter EventuallyEq.rfl

end NonposCharge.Proofs.Sys
