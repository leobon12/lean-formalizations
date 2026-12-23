import NonposCharge.Proofs.S11CntD

/-!
# Proposition 11.17 (`prop:count`), part A5: failing contracts are universally measurable

`exists_ncSet`: "there is `g ∈ 𝔹_a` such that `(D^g,E^g)` is not `M`-contracted" is a universally measurable condition on `annPair D E`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Den NonposCharge.Proofs.Con

variable {d : ℕ}

section Paths

variable {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]

theorem mp {p : T → Prop} (h : IsClosed {t | p t}) : Measurable p := measurableSet_setOfPred.1 h.measurableSet

theorem mo {p : T → Prop} (h : IsOpen {t | p t}) : Measurable p := measurableSet_setOfPred.1 h.measurableSet

omit [MeasurableSpace T] [BorelSpace T] in
theorem ev_const {P : T → C(ℝ, Space d)} (hP : Continuous P) (s : ℝ) : Continuous fun t => P t s := (continuous_eval_const s).comp hP

omit [MeasurableSpace T] [BorelSpace T] in
theorem ev_var {P : T → C(ℝ, Space d)} (hP : Continuous P) {l : T → ℝ} (hl : Continuous l) : Continuous fun t => P t (l t) := by
  have h : Continuous fun q : C(ℝ, Space d) × ℝ => q.1 q.2 := ContinuousEval.continuous_eval
  exact h.comp (hP.prodMk hl)

theorem meas_meet {P : T → C(ℝ, Space d)} (hP : Continuous P) {l : T → ℝ} (hl : Continuous l) {F : Set (Space d)} (hF : IsClosed F) :
    Measurable fun t => ∃ s, 0 ≤ s ∧ s ≤ l t ∧ P t s ∈ F := by
  have hC : IsClosed {q : T × ℝ | 0 ≤ q.2 ∧ q.2 ≤ l q.1 ∧ P q.1 q.2 ∈ F} :=
    IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) (IsClosed.and (isClosed_le (by fun_prop) (by fun_prop))
      (hF.preimage (ev_var (T := T × ℝ) (hP.comp continuous_fst) continuous_snd)))
  refine measurableSet_setOfPred.1 ?_
  convert meas_ex (C := fun _ => {q : T × ℝ | 0 ≤ q.2 ∧ q.2 ≤ l q.1 ∧ P q.1 q.2 ∈ F}) (fun _ => hC) using 1
  ext t
  constructor
  · rintro ⟨s, h⟩
    obtain ⟨m, hm⟩ := mem_iUnion.1 ((iUnion_compactCovering ℝ).ge (mem_univ s))
    exact ⟨m, s, hm, h⟩
  · rintro ⟨n, s, -, h⟩
    exact ⟨s, h⟩

variable {X : T → ExtMetric (Space d)}

theorem meas_par (hX : LowerSemicontinuous fun p : T × (Space d × Space d) => intDist (X p.1) annA p.2.1 p.2.2) {P : T → C(ℝ, Space d)} (hP : Continuous P)
    {l : T → ℝ} (hl : Continuous l) : Measurable fun t => ParB (X t) (P t) (l t) := by
  unfold ParB
  refine Measurable.forall fun r => Measurable.forall fun r' => measurable_const.imp (measurable_const.imp ((mp (isClosed_le continuous_const hl)).imp (Measurable.imp ?_ (Measurable.and ?_ ?_))))
  · refine mp ?_
    have h : {t | ∀ s ∈ Icc (r : ℝ) r', P t s ∈ (cbox 0 16 \ obox 0 1 : Set (Space d))} = ⋂ s ∈ Icc (r : ℝ) r', {t | P t s ∈ (cbox 0 16 \ obox 0 1 : Set (Space d))} := by
      ext t; simp
    rw [h]
    exact isClosed_biInter fun s _ => (isClosed_shell' 16 1).preimage (ev_const hP s)
  · exact mp (isClosed_lsc_le (hX.comp (g := fun t => (t, P t r, P t r')) (continuous_id.prodMk ((ev_const hP _).prodMk (ev_const hP _)))) continuous_const)
  · have h := (lsc_len hP hX (r : ℝ) r').measurable
    exact measurableSet_setOfPred.1 (measurableSet_le measurable_const h)

theorem meas_ilc (hX : LowerSemicontinuous fun p : T × (Space d × Space d) => intDist (X p.1) annA p.2.1 p.2.2) {P : T → C(ℝ, Space d)} (hP : Continuous P)
    {l : T → ℝ} (hl : Continuous l) (AP : ℝ) : Measurable fun t => IlcB (X t) AP (l t) (P t) := by
  have hs : ∀ r : ℝ, IsClosed (lsph 0 r : Set (Space d)) := fun r => isClosed_shell' r r
  refine Measurable.and ((mo (isOpen_lt continuous_const hl)).and ((mp (isClosed_le hl continuous_const)).and
    ((mp ((hs 5).preimage (ev_const hP 0))).and (mp ((hs 6).preimage (ev_var hP hl)))))) (Measurable.and ?_ ?_)
  · exact Measurable.forall fun r => measurable_const.imp ((mp (isClosed_le continuous_const hl)).imp (mp ((isClosed_shell' 6 5).preimage (ev_const hP _))))
  · refine Measurable.forall fun r => Measurable.forall fun r' => measurable_const.imp (measurable_const.imp ((mp (isClosed_le continuous_const hl)).imp ?_))
    exact mp (isClosed_lsc_le (hX.comp (g := fun t => (t, P t r, P t r')) (continuous_id.prodMk ((ev_const hP _).prodMk (ev_const hP _)))) continuous_const)

end Paths

/-! ### The set of pairs -/

/-- `-f` for a bump, as a continuous function. -/
def nf {f : Space d → ℝ} (hf : NonposCharge.IsBump f) : C(Space d, ℝ) := ⟨fun x => -f x, hf.continuous.neg⟩

theorem disc_tilt_eq {ξ : ℝ} {f : Space d → ℝ} (hf : NonposCharge.IsBump f) (g : C(Space d, ℝ)) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) :
    discMet ξ f (tiltMet ξ g D) = tiltMet ξ (g + nf hf : C(Space d, ℝ)) D := by
  rw [discMet, neg_weight]
  exact tilt_tilt g.continuous (h := fun x => -f x) hf.continuous.neg hD

/-- Witnesses: `(g, T, P, (T_i,P_i,t_i⁻,t_i⁺)_i)`. -/
abbrev WitN (d : ℕ) := C(Space d, ℝ) × ℝ × C(ℝ, Space d) × (ℕ → Wit d)

instance : IsCompletelyMetrizableSpace (Wit d) := inferInstance
instance : SecondCountableTopology (Wit d) := inferInstance
instance : IsCompletelyMetrizableSpace (ℕ → Wit d) := inferInstance
instance : SecondCountableTopology (ℕ → Wit d) := inferInstance
instance : BorelSpace (ℕ → Wit d) := inferInstance
instance : IsCompletelyMetrizableSpace (WitN d) := inferInstance
instance : SecondCountableTopology (WitN d) := inferInstance
instance : SeparableSpace (WitN d) := inferInstance
instance : PolishSpace (WitN d) := inferInstance
instance : BorelSpace (WitN d) := inferInstance
instance : BorelSpace (RP d × WitN d) := inferInstance

theorem continuous_gn (ξ : ℝ) {f : Space d → ℝ} (hf : NonposCharge.IsBump f) : Continuous fun t : ℝ × C(ℝ, Space d) => gn ξ f t.2 t.1 := by
  have h : Continuous fun q : (ℝ × C(ℝ, Space d)) × ℝ => 1 - Real.exp (-ξ * f (q.1.2 q.2)) := by
    have h1 : Continuous fun q : (ℝ × C(ℝ, Space d)) × ℝ => q.1.2 q.2 := ev_var (T := (ℝ × C(ℝ, Space d)) × ℝ) (continuous_snd.comp continuous_fst) continuous_snd
    have h2 := hf.continuous.comp h1
    exact continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul h2))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun (q : ℝ × C(ℝ, Space d)) s => 1 - Real.exp (-ξ * f (q.2 s))) h continuous_fst

theorem meas_gn {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] (ξ : ℝ) {f : Space d → ℝ} (hf : NonposCharge.IsBump f) {l : T → ℝ} {P : T → C(ℝ, Space d)}
    (hl : Continuous l) (hP : Continuous P) (c : ℝ) : Measurable fun t => gn ξ f (P t) (l t) < c := by
  have h1 : Continuous fun t => ((l t, P t) : ℝ × C(ℝ, Space d)) := hl.prodMk hP
  have h2 : Continuous fun t => gn ξ f (P t) (l t) := (continuous_gn ξ hf).comp h1
  exact mo (isOpen_lt h2 continuous_const)

theorem ringR_closed : IsClosed (ringR : Set (Space d)) := isClosed_shell' 8 4

theorem ringR_sub_annA : (ringR : Set (Space d)) ⊆ annA := Bind.ringR_sub.trans shell_sub_annA

section Rel

variable {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] {D E : T → ExtMetric (Space d)}

theorem meas_nb (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 ≤ ξ) {f : Space d → ℝ} (hf : NonposCharge.IsBump f) (c b ε : ℝ) (hDr : ∀ t, IsLocallyRegular (D t)) (hEr : ∀ t, IsLocallyRegular (E t))
    (hDf : Continuous fun t => famA (D t)) (hEf : Continuous fun t => famA (E t)) {G : T → C(Space d, ℝ)} (hG : Continuous G) {l tm tp : T → ℝ} {P : T → C(ℝ, Space d)}
    (hl : Continuous l) (hP : Continuous P) (hm : Continuous tm) (hp : Continuous tp) :
    Measurable fun t => NbB ξ f c b ε (tiltMet ξ (G t) (D t)) (tiltMet ξ (G t) (E t)) (l t) (P t) (tm t) (tp t) := by
  have hAc : IsClosed (annA : Set (Space d)) := Cor.isCompact_annA.isClosed
  have hGi : Continuous fun t => (G t + nf hf : C(Space d, ℝ)) := hG.add continuous_const
  have hc8 : IsClosed (cbox (0 : Space d) 8) := HigherDimLFPP.DGZ.isClosed_cbox _ _
  have h1 := lscA hd hDr hDf hξ hGi hAc subset_rfl
  have h2 := lscA hd hEr hEf hξ hGi ringR_closed ringR_sub_annA
  have h3 := lscA hd hEr hEf hξ hG ringR_closed ringR_sub_annA
  have e : ∀ t, NbB ξ f c b ε (tiltMet ξ (G t) (D t)) (tiltMet ξ (G t) (E t)) (l t) (P t) (tm t) (tp t) ↔
      ((P t 0 ∉ cbox (0 : Space d) 8 ∧ P t (l t) ∉ cbox (0 : Space d) 8 ∧ (∃ s, 0 ≤ s ∧ s ≤ l t ∧ P t s ∈ cbox (0 : Space d) 6.5)) ∧
        ParB (tiltMet ξ (G t + nf hf : C(Space d, ℝ)) (D t)) (P t) (l t)) ∧ (0 ≤ tm t ∧ tm t ≤ l t ∧ P t (tm t) ∈ tsupport f) ∧ (0 ≤ tp t ∧ tp t ≤ l t ∧ P t (tp t) ∈ tsupport f) ∧
        ¬ ActB (tiltMet ξ (G t + nf hf : C(Space d, ℝ)) (E t)) ringR c (ENNReal.ofReal b) (P t) (l t) ∧ ¬ BypB (tiltMet ξ (G t) (E t)) ε (P t) (l t) (tm t) (tp t) := fun t => by
    rw [NbB, adm_iff hd hf (tilt_regular (hDr t) (G t).continuous), disc_tilt_eq hf (G t) (hDr t), disc_tilt_eq hf (G t) (hEr t)]
  simp only [funext fun t => propext (e t)]
  refine Measurable.and (Measurable.and ((mp (hc8.preimage (ev_const hP 0))).not.and ((mp (hc8.preimage (ev_var hP hl))).not.and
    (meas_meet hP hl (HigherDimLFPP.DGZ.isClosed_cbox _ _)))) (meas_par (X := fun t => tiltMet ξ (G t + nf hf : C(Space d, ℝ)) (D t)) h1 hP hl)) (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ ?_)))
  · exact (mp (isClosed_le continuous_const hm)).and ((mp (isClosed_le hm hl)).and (mp ((isClosed_tsupport _).preimage (ev_var hP hm))))
  · exact (mp (isClosed_le continuous_const hp)).and ((mp (isClosed_le hp hl)).and (mp ((isClosed_tsupport _).preimage (ev_var hP hp))))
  · exact (measurableSet_setOfPred.1 (meas_act hP hl h2 ringR_closed c (ENNReal.ofReal b))).not
  · exact (measurableSet_setOfPred.1 (meas_byp hP hl hm hp h3 (ENNReal.ofReal ε))).not

theorem meas_cls (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 ≤ ξ) (AP : ℝ) (hDr : ∀ t, IsLocallyRegular (D t)) (hDf : Continuous fun t => famA (D t)) {G : T → C(Space d, ℝ)} (hG : Continuous G)
    {l : T → ℝ} {P : T → C(ℝ, Space d)} (hl : Continuous l) (hP : Continuous P) : Measurable fun t => InLevelClass (tiltMet ξ (G t) (D t)) AP (l t) (P t) := by
  simp only [ilc_iff hd (tilt_regular (hDr _) (G _).continuous)]
  have h1 := lscA hd hDr hDf hξ hG (Cor.isCompact_annA (d := d)).isClosed subset_rfl
  exact meas_ilc (X := fun t => tiltMet ξ (G t) (D t)) h1 hP hl AP

theorem meas_coarse (a : ℝ) {G : T → C(Space d, ℝ)} (hG : Continuous G) : Measurable fun t => IsCoarseFn a (G t) := by
  refine mp ?_
  have hev : ∀ x : Space d, Continuous fun t => G t x := fun x => (continuous_eval_const x).comp hG
  refine IsClosed.and ?_ (IsClosed.and ?_ ?_)
  · simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le (hev x).abs continuous_const
  · simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun r => isClosed_iInter fun _ =>
      isClosed_le ((hev x).sub (hev y)).abs continuous_const
  · simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (hev x) (hev _)

end Rel

/-- **Failing contracts** are a universally measurable condition on the internal metrics in `𝐀`. -/
theorem exists_ncSet (hd : 2 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 ≤ ξ) {v : ℕ → TestNoise d} (hv : ∀ i, NonposCharge.IsBump ((v i).T K)) {AP ℓ₀ ε₀ : ℝ} (hε : 0 < ε₀) {M : ℕ}
    (hM : 2 ≤ M) {a : ℝ} (ha : 0 ≤ a) : ∃ S : Set (FamA d), IsUniversallyMeasurable S ∧ ∀ D E : ExtMetric (Space d), IsLocallyRegular D → IsLocallyRegular E →
      (annPair D E ∈ S ↔ ∃ g, IsCoarseFn a g ∧ ¬ IsContracted K ξ v AP ℓ₀ ε₀ M (tiltMet ξ g D) (tiltMet ξ g E)) := by
  let G : RP d × WitN d → C(Space d, ℝ) := fun q => q.2.1
  have hG : Continuous G := continuous_fst.comp continuous_snd
  have hDf : Continuous fun q : RP d × WitN d => famA q.1.1.1 := continuous_famA_fst.comp continuous_fst
  have hEf : Continuous fun q : RP d × WitN d => famA q.1.1.2 := continuous_famA_snd.comp continuous_fst
  have hDr : ∀ q : RP d × WitN d, IsLocallyRegular q.1.1.1 := fun q => q.1.2.1
  have hEr : ∀ q : RP d × WitN d, IsLocallyRegular q.1.1.2 := fun q => q.1.2.2
  have hP : Continuous fun q : RP d × WitN d => q.2.2.2.1 := continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hT : Continuous fun q : RP d × WitN d => q.2.2.1 := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hw : ∀ i, Continuous fun q : RP d × WitN d => q.2.2.2.2 i := fun i =>
    (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hQ : Measurable fun q : RP d × WitN d => IsCoarseFn a (G q) ∧ InLevelClass (tiltMet ξ (G q) q.1.1.1) AP q.2.2.1 q.2.2.2.1 ∧ ∀ i : ℕ, i ≤ M →
      gn ξ ((v i).T K) q.2.2.2.1 q.2.2.1 < 1 / 2 * ℓ₀ ∨ NbB ξ ((v i).T K) (1 - 1 / (M : ℝ)) (1 / (M : ℝ)) ε₀ (tiltMet ξ (G q) q.1.1.1) (tiltMet ξ (G q) q.1.1.2)
        (q.2.2.2.2 i).1 (q.2.2.2.2 i).2.1 (q.2.2.2.2 i).2.2.1 (q.2.2.2.2 i).2.2.2 := by
    refine (meas_coarse a hG).and ((meas_cls hd hξ AP hDr hDf hG hT hP).and (Measurable.forall fun i => measurable_const.imp (Measurable.or ?_ ?_)))
    · exact meas_gn ξ (hv i) hT hP _
    · exact meas_nb hd hξ (hv i) _ _ _ hDr hEr hDf hEf hG (continuous_fst.comp (hw i)) (continuous_fst.comp (continuous_snd.comp (hw i)))
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (hw i)))) (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (hw i))))
  obtain ⟨S, hS, hSQ⟩ := um_proj (measurableSet_setOfPred.2 hQ)
  refine ⟨S, hS, fun D E hD hE => (hSQ ⟨(D, E), hD, hE⟩).trans ⟨?_, ?_⟩⟩
  · rintro ⟨⟨g, Tr, P, w⟩, h1, h2⟩
    exact ⟨g, h1, (nc_iff hε hM hv _ _ (tilt_regular hD g.continuous)).2 ⟨Tr, P, w, h2⟩⟩
  · rintro ⟨g, h1, h2⟩
    have hg := coarse_continuous ha h1
    obtain ⟨Tr, P, w, h3⟩ := (nc_iff hε hM hv _ _ (tilt_regular hD hg)).1 h2
    exact ⟨(⟨g, hg⟩, Tr, P, w), h1, h3⟩

end NonposCharge.Proofs.Cnt
