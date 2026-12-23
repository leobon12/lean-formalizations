import NonposCharge.Proofs.S11WinB

/-!
# Lemma 11.3 (`lem:windows`), part 3: the first statement of (a)

`TC d` is the space of triples `((η_ℓ)_ℓ, D, E)` with continuous `η_ℓ`; `labC` and `winC` are the triples of a label and of a window in this space. `law_win`: under `P_ω` the data of the label `(z,b)`, `z` dyadic, have the law of
the triple of a window of type `(b, θ^b ω)`. Both triples are the same Borel function (`Fw`) of the pairs in `law_pair`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Win
open NonposCharge.Proofs.Sys

variable {d : ℕ}

theorem exists_tiltB {ξ : ℝ} (hξ : 0 ≤ ξ) : ∃ Φ : DatT d → FamLSC d, Measurable Φ ∧
    ∀ (g : Ct d) (D : ExtMetric (Space d)), IsLocallyRegular D → (tiltMet ξ g D).fam = Φ (g, famO univ D) := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  let _ := metrizableSpaceMetric (FamLSC d)
  have : PolishSpace (FamLSC d) := inferInstance
  have : Nonempty (FamLSC d) := ⟨(pathMet 1 0).fam⟩
  obtain ⟨Φ, hΦ, h⟩ := (measurable_tilt_datT (d := d) hξ).exists_eq_measurable_comp
  exact ⟨Φ, hΦ, fun g D hD => congrFun h ⟨(g, D), hD⟩⟩

/-- The Borel function of `exists_tiltB`. -/
def tiltB (d : ℕ) (ξ : ℝ) : DatT d → FamLSC d := if h : 0 ≤ ξ then (exists_tiltB (d := d) h).choose else fun _ => (pathMet 1 0).fam

theorem measurable_tiltB (ξ : ℝ) : Measurable (tiltB d ξ) := by
  unfold tiltB
  split_ifs with h
  · exact (exists_tiltB (d := d) h).choose_spec.1
  · exact measurable_const

theorem tiltB_eq {ξ : ℝ} (hξ : 0 ≤ ξ) (g : Ct d) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) :
    (tiltMet ξ g D).fam = tiltB d ξ (g, famO univ D) := by
  rw [tiltB, dite_eq_left hξ]
  exact (exists_tiltB (d := d) hξ).choose_spec.2 g D hD

/-! ### Triples with continuous fields -/

abbrev TC (d : ℕ) := (ℕ → Ct d) × ExtMetric (Space d) × ExtMetric (Space d)

/-- Triples with continuous fields as triples of the text. -/
def co3 (t : TC d) : (ℕ → Space d → ℝ) × ExtMetric (Space d) × ExtMetric (Space d) := (fun l => t.1 l, t.2)

theorem measurable_co3 : Measurable (co3 : TC d → _) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun x => ?_) measurable_snd
  exact (ContinuousMap.measurable_iff_eval.1 measurable_id x).comp ((measurable_pi_apply l).comp measurable_fst)

/-- Countably many values of the fields, and the families of the metrics. -/
def iT (t : TC d) : (ℕ → ℕ → ℝ) × FamLSC d × FamLSC d := (fun l => evC (t.1 l), t.2.1.fam, t.2.2.fam)

theorem evCs_emb : MeasurableEmbedding (fun (e : ℕ → Ct d) (l : ℕ) => evC (e l)) := by
  have hc : Continuous (fun (e : ℕ → Ct d) (l : ℕ) => evC (e l)) := by unfold evC; fun_prop
  exact hc.measurableEmbedding fun f g h => funext fun l => evC_emb.injective (congrFun h l)

theorem measurable_iT : Measurable (iT : TC d → _) :=
  (evCs_emb.measurable.comp measurable_fst).prodMk ((measurable_fam.comp (measurable_fst.comp measurable_snd)).prodMk
    (measurable_fam.comp (measurable_snd.comp measurable_snd)))

/-- The coordinates `iT` and the regularity of the metrics; they generate the `σ`-algebra. -/
def iR (t : TC d) : (ℕ → ℕ → ℝ) × (FamLSC d × Prop) × (FamLSC d × Prop) :=
  (fun l => evC (t.1 l), (t.2.1.fam, IsLocallyRegular t.2.1), (t.2.2.fam, IsLocallyRegular t.2.2))

theorem comap_iR : MeasurableSpace.comap (iR : TC d → _) inferInstance = (inferInstance : MeasurableSpace (TC d)) := by
  have h : (iR : TC d → _) = Prod.map (fun (e : ℕ → Ct d) (l : ℕ) => evC (e l)) (Prod.map (fun D : ExtMetric (Space d) => (D.fam, IsLocallyRegular D))
    fun D : ExtMetric (Space d) => (D.fam, IsLocallyRegular D)) := rfl
  rw [h, Prod.instMeasurableSpace, Prod.instMeasurableSpace, MeasurableSpace.comap_prodMap, MeasurableSpace.comap_prodMap, evCs_emb.comap_eq]
  rfl

theorem aemeasurable_of_iT {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f : Y → TC d} (h : AEMeasurable (fun y => iT (f y)) μ)
    (hr : ∀ᵐ y ∂μ, IsLocallyRegular (f y).2.1 ∧ IsLocallyRegular (f y).2.2) : AEMeasurable f μ := by
  have h1 : AEMeasurable (fun y => (f y).1) μ := evCs_emb.aemeasurable_comp_iff.1 (measurable_fst.comp_aemeasurable h)
  have h2 : AEMeasurable (fun y => (f y).2.1) μ := S10Loc.aemeasurable_of_fam ((measurable_fst.comp measurable_snd).comp_aemeasurable h) (hr.mono fun _ h => h.1)
  have h3 : AEMeasurable (fun y => (f y).2.2) μ := S10Loc.aemeasurable_of_fam ((measurable_snd.comp measurable_snd).comp_aemeasurable h) (hr.mono fun _ h => h.2)
  exact h1.prodMk (h2.prodMk h3)

theorem map_eq_of_iT {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure Y} {ν : Measure Z} {f : Y → TC d} {g : Z → TC d}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) (hrf : ∀ᵐ y ∂μ, IsLocallyRegular (f y).2.1 ∧ IsLocallyRegular (f y).2.2)
    (hrg : ∀ᵐ z ∂ν, IsLocallyRegular (g z).2.1 ∧ IsLocallyRegular (g z).2.2) (h : μ.map (fun y => iT (f y)) = ν.map fun z => iT (g z)) : μ.map f = ν.map g := by
  let J : (ℕ → ℕ → ℝ) × FamLSC d × FamLSC d → (ℕ → ℕ → ℝ) × (FamLSC d × Prop) × (FamLSC d × Prop) := fun q => (q.1, (q.2.1, True), (q.2.2, True))
  have hJ : Measurable J := measurable_fst.prodMk (((measurable_fst.comp measurable_snd).prodMk measurable_const).prodMk
    ((measurable_snd.comp measurable_snd).prodMk measurable_const))
  have key : ∀ t : TC d, IsLocallyRegular t.2.1 ∧ IsLocallyRegular t.2.2 → iR t = J (iT t) := fun t ht => by simp only [iR, iT, J, ht.1, ht.2]
  ext s hs
  obtain ⟨s', hs', rfl⟩ : ∃ s', MeasurableSet s' ∧ iR ⁻¹' s' = s := comap_iR.ge s hs
  rw [Measure.map_apply_of_aemeasurable hf hs, Measure.map_apply_of_aemeasurable hg hs]
  have h1 := congrArg (fun ρ => ρ (J ⁻¹' s')) h
  simp only [Measure.map_apply_of_aemeasurable (measurable_iT.comp_aemeasurable' hf) (hJ hs'), Measure.map_apply_of_aemeasurable (measurable_iT.comp_aemeasurable' hg) (hJ hs')] at h1
  refine Eq.trans (measure_congr (hrf.mono fun y hy => ?_)) (h1.trans (measure_congr (hrg.mono fun z hz => ?_)))
  · exact propext (by change iR (f y) ∈ s' ↔ J (iT (f y)) ∈ s'; rw [key _ hy])
  · exact propext (by change J (iT (g z)) ∈ s' ↔ iR (g z) ∈ s'; rw [key _ hz])

/-! ### The triples of labels and windows -/

/-- Both metrics are locally regular. -/
def Reg (t : TC d) : Prop := IsLocallyRegular t.2.1 ∧ IsLocallyRegular t.2.2

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} {A : ScaleData d O} {ω : O}

/-- The data of the label `(z,b)`. -/
def labC (V : A.Field K ω) (ξ : ℝ) (z : Space d) (b : ℕ) (p : Triple d) : TC d :=
  (fun l => ⟨labelEta (V.1.levels p) z b l, continuous_labelEta V.1 p z b l⟩, labelMet ξ (A.kD · ω) (V.1.levels p) p.2.1 z b,
    labelMet ξ (A.kE · ω) (V.1.levels p) p.2.2 z b)

theorem co3_labC (V : A.Field K ω) (ξ : ℝ) (z : Space d) (b : ℕ) (p : Triple d) : co3 (labC V ξ z b p) = V.labelTriple ξ p z b := rfl

theorem continuous_winEta (V : A.Field K ω) (p : Ct d × Triple d) (l : ℕ) : Continuous (V.winEta p l) :=
  p.1.continuous.add (V.1.continuous_H (Nat.cast_nonneg l) p.2)

/-- The triple of a window. -/
def winC (V : A.Field K ω) (ξ : ℝ) (p : Ct d × Triple d) : TC d := (fun l => ⟨V.winEta p l, continuous_winEta V p l⟩, V.winD ξ p, V.winE ξ p)

theorem co3_winC (V : A.Field K ω) (ξ : ℝ) (p : Ct d × Triple d) : co3 (winC V ξ p) = V.winTriple ξ p := rfl

/-- The triple as a Borel function of `(c, (W|_{u ≤ 1}, D°, E°))`. -/
def Fw (K : NoiseKernel d) (ξ : ℝ) (q : Ct d × Low d) : (ℕ → ℕ → ℝ) × FamLSC d × FamLSC d :=
  (fun l n => q.1 (sq d n) + q.2.1 (kv K l (sq d n)), tiltB d ξ (q.1, famO univ q.2.2.1), tiltB d ξ (q.1, famO univ q.2.2.2))

omit [NeZero d] in
theorem measurable_Fw (K : NoiseKernel d) (ξ : ℝ) : Measurable (Fw K ξ) := by
  have h1 : Measurable fun q : Ct d × Low d => famO univ q.2.2.1 := (measurable_famO univ).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have h2 : Measurable fun q : Ct d × Low d => famO univ q.2.2.2 := (measurable_famO univ).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  refine Measurable.prodMk (measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun n => ?_)
    (((measurable_tiltB ξ).comp (measurable_fst.prodMk h1)).prodMk ((measurable_tiltB ξ).comp (measurable_fst.prodMk h2)))
  exact ((ContinuousMap.measurable_iff_eval.1 measurable_id (sq d n)).comp measurable_fst).add
    ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))

theorem ae_window (hA : IsScaleFamily K ξ A) (V : A.Field K ω) (b : ℕ) {Q : Triple d → Prop} (h : ∀ᵐ p ∂A.law ω, Q p) :
    ∀ᵐ p ∂V.windowLaw b, Q p.2 := by
  have := hA.isProbabilityMeasure ω
  exact Measure.quasiMeasurePreserving_snd.ae h

theorem isProbabilityMeasure_window (hA : IsScaleFamily K ξ A) (V : A.Field K ω) (b : ℕ) : IsProbabilityMeasure (V.windowLaw b) := by
  have := hA.isProbabilityMeasure ω
  have h : AEMeasurable (V.coarseC b) (A.law ω) := by rw [coarseC_eq]; exact (measurable_incr V.1 b 0).aemeasurable
  have := (Measure.isProbabilityMeasure_map_iff h).2 inferInstance
  rw [ScaleData.Field.windowLaw]; infer_instance

theorem iT_win (hξ : 0 ≤ ξ) (hA : IsScaleFamily K ξ A) (V : A.Field K ω) (b : ℕ) :
    ∀ᵐ p ∂V.windowLaw b, iT (winC V ξ p) = Fw K ξ (lowP p) := by
  have hW : ∀ (l : ℕ) (x : Space d), ∀ᵐ p ∂A.law ω, V.1.H 0 l x p = p.1 (kv K l x) := fun l x => by
    have h := (V.1.band_le (Nat.cast_nonneg l : (0 : ℝ) ≤ l)).ae_eq x
    rw [V.2] at h
    exact h
  filter_upwards [ae_window hA V b (hA.regular ω), ae_window hA V b (ae_all_iff.2 fun l : ℕ => ae_all_iff.2 fun n : ℕ => hW l (sq d n))] with p hp h1
  refine Prod.ext (funext fun l => funext fun n => ?_) (Prod.ext (tiltB_eq hξ p.1 hp.1) (tiltB_eq hξ p.1 hp.2))
  change p.1 (sq d n) + V.1.H 0 l (sq d n) p.2 = _
  rw [h1]; rfl

omit [NeZero d] in
theorem bandKer_self (K : NoiseKernel d) (x : Space d) : bandKer K 0 0 x = 0 := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(0 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hh := HigherDimLFPP.norm_bandVec_sq K.2 h2 le_rfl x
  rw [div_self h2.ne', Real.log_one, sq_eq_zero_iff, norm_eq_zero] at hh
  exact hh

theorem ae_zoom_band (hA : IsScaleFamily K ξ A) (V : A.Field K ω) (b l : ℕ) (z x : Space d) :
    ∀ᵐ p ∂A.law ω, V.1.H b ((b + l : ℕ) : ℝ) (z + (2 : ℝ) ^ (-(b : ℝ)) • x) p = zoomNoise z b p.1 (kv K l x) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · filter_upwards [(hA.noise ω).sub_ae 0 0] with p hp
    rw [add_zero, V.1.band_self, zoomNoise]
    have h : (kv K ((0 : ℕ) : ℝ) x : WhiteNoiseIndex d) = 0 := by
      change bandKer K 0 ((0 : ℕ) : ℝ) x = 0
      rw [Nat.cast_zero, bandKer_self]
    rw [h, map_zero]
    rw [sub_zero, sub_self] at hp
    exact hp.symm
  · have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have h := (isBandVersion_sim V.1 b z (LinearIsometryEquiv.refl ℝ (Space d)) (by linarith : (b : ℝ) < b + l)).ae_eq x
    rw [V.2, add_sub_cancel_left, sub_self] at h
    rw [Nat.cast_add]
    exact h

theorem label_tilt (V : A.Field K ω) (ξ : ℝ) (κ : ℕ → PosReal) (z : Space d) (b : ℕ) (p : Triple d) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) :
    labelMet ξ κ (V.1.levels p) D z b = tiltMet ξ (incr V.1 b z p) (zoomMet ξ (κ b) (fun x => V.1.H 0 b x p) z b D) :=
  label_eq_zoom V.1 ξ κ z b 0 p hD

theorem iT_lab (hd : 3 ≤ d) (hξ : 0 ≤ ξ) (hA : IsScaleFamily K ξ A) (V : A.Field K ω) (b : ℕ) (z : Space d) :
    ∀ᵐ p ∂A.law ω, iT (labC V ξ z b p) = Fw K ξ (incr V.1 b z p, Nor.zoomX ξ (A.kD b ω) (A.kE b ω) (V.1.H 0 b) z b p) := by
  filter_upwards [hA.regular ω, ae_all_iff.2 fun l : ℕ => ae_band_split hd V.1 ((b + l : ℕ) : ℝ≥0),
    ae_all_iff.2 fun l : ℕ => ae_all_iff.2 fun n : ℕ => ae_zoom_band hA V b l z (sq d n)] with p hp h1 h2
  have hc : Continuous fun x => V.1.H 0 b x p := V.1.continuous_H (Nat.cast_nonneg b) p
  refine Prod.ext (funext fun l => funext fun n => ?_) (Prod.ext ?_ ?_)
  · have h3 := h1 l b (Nat.cast_le.2 (Nat.le_add_right b l)) (z + (2 : ℝ) ^ (-(b : ℝ)) • sq d n)
    rw [NNReal.coe_natCast] at h3
    change V.1.H 0 ((b + l : ℕ) : ℝ) (z + (2 : ℝ) ^ (-(b : ℝ)) • sq d n) p - V.1.H 0 b z p =
      (V.1.H 0 b (z + (2 : ℝ) ^ (-(b : ℝ)) • sq d n) p - V.1.H 0 b z p) + zoomNoise z b p.1 (kv K l (sq d n))
    rw [h3, h2]; ring
  · change (labelMet ξ (A.kD · ω) (V.1.levels p) p.2.1 z b).fam = _
    rw [label_tilt V ξ _ z b p hp.1]
    exact tiltB_eq hξ _ (Nor.zoomMet_isLocallyRegular ξ _ hc z b hp.1)
  · change (labelMet ξ (A.kE · ω) (V.1.levels p) p.2.2 z b).fam = _
    rw [label_tilt V ξ _ z b p hp.2]
    exact tiltB_eq hξ _ (Nor.zoomMet_isLocallyRegular ξ _ hc z b hp.2)

theorem ae_reg_lab (hA : IsScaleFamily K ξ A) {ω : O} (V : A.Field K ω) (z : Space d) (b : ℕ) : ∀ᵐ p ∂A.law ω, Reg (labC V ξ z b p) :=
  (hA.regular ω).mono fun _ h => ⟨affMet_isLocallyRegular h.1 _ _ _, affMet_isLocallyRegular h.2 _ _ _⟩

theorem ae_reg_win (hA : IsScaleFamily K ξ A) {ω : O} (V : A.Field K ω) (b : ℕ) : ∀ᵐ p ∂V.windowLaw b, Reg (winC V ξ p) :=
  (ae_window hA V b (hA.regular ω)).mono fun p h =>
    ⟨weylMet_isLocallyRegular h.1 (continuous_expf ξ p.1.continuous) fun _ => Real.exp_pos _,
      weylMet_isLocallyRegular h.2 (continuous_expf ξ p.1.continuous) fun _ => Real.exp_pos _⟩

theorem aemeasurable_winC (hξ : 0 ≤ ξ) (hA : IsScaleFamily K ξ A) (V : A.Field K ω) (b : ℕ) : AEMeasurable (winC V ξ) (V.windowLaw b) :=
  aemeasurable_of_iT (((measurable_Fw K ξ).comp measurable_lowP).aemeasurable.congr ((iT_win hξ hA V b).mono fun _ h => h.symm)) (ae_reg_win hA V b)

/-- The first statement of (a). -/
theorem law_win (hd : 3 ≤ d) (hξ : 0 ≤ ξ) (hA : IsScaleFamily K ξ A) (V' : A.Field K ω) (b : ℕ) {z : Space d} (hz : IsDyadic z)
    (V : A.Field K (A.shift^[b] ω)) :
    AEMeasurable (labC V' ξ z b) (A.law ω) ∧ (A.law ω).map (labC V' ξ z b) = (V.windowLaw b).map (winC V ξ) := by
  obtain ⟨h1, h2⟩ := law_pair hA ω V' b hz V
  have hF := measurable_Fw K ξ
  have h3 := iT_lab hd hξ hA V' b z
  have h4 := iT_win hξ hA V b
  have m1 : AEMeasurable (labC V' ξ z b) (A.law ω) := aemeasurable_of_iT ((hF.comp_aemeasurable h1).congr (h3.mono fun _ h => h.symm)) (ae_reg_lab hA V' z b)
  refine ⟨m1, map_eq_of_iT m1 (aemeasurable_winC hξ hA V b) (ae_reg_lab hA V' z b) (ae_reg_win hA V b) ?_⟩
  rw [Measure.map_congr h3, Measure.map_congr h4]
  have e1 := AEMeasurable.map_map_of_aemeasurable (g := Fw K ξ) hF.aemeasurable h1
  have e2 := Measure.map_map (μ := V.windowLaw b) hF (measurable_lowP (d := d))
  rw [h2, e2] at e1
  exact e1.symm

end NonposCharge.Proofs.Win
