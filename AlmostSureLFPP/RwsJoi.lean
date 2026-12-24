import AlmostSureLFPP.RwsCpt

/-!
# C7: joint limits of the metrics and of the tilted metrics

`IsJnt`: a limit law `μ` of `(W, codes of the weights, (D,E), (e^{w_i}·D, e^{w_i}·E)_{i<m})` for `m` levels `j_i`. `exists_joint`: it exists for every scheme.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open NonposCharge.Proofs.S10Loc NonposCharge.Proofs.S10Scl NonposCharge.Proofs.S10Lcl NonposCharge.Proofs.S10Lim
open scoped NNReal ENNReal unitInterval BoundedContinuousFunction

namespace AlmostSureLFPP.Rws
variable {d : ℕ}

/-- the space of the joint limit -/
abbrev XJ (d m : ℕ) := (Fin m → (ℕ → I) × (ℕ → I)) × (FamLSC d × FamLSC d) × (Fin m → FamLSC d × FamLSC d)

instance topCC {m : ℕ} : TopologicalSpace (Fin m → (ℕ → I) × (ℕ → I)) := Pi.topologicalSpace
instance topXJ {m : ℕ} : TopologicalSpace (XJ d m) := instTopologicalSpaceProd

variable [NeZero d] {K : NoiseKernel d} {γ : Measure (Noise d)}

structure IsJnt (S₀ : Setup K γ) (ξ : ℝ) (κ₁ κ₂ : ℕ → PosReal) (ν : ℕ → NoiseLaw d (FamLSC d × FamLSC d)) {m : ℕ} (j : Fin m → ℕ) (f : ℕ → Noise d → XJ d m) (μ : NoiseLaw d (XJ d m)) : Prop where
  meas : ∀ n, Measurable (f n)
  prob : IsProbabilityMeasure μ.toMeasure
  lim : Tendsto (fun n => S₀.lawWith (f n)) atTop (𝓝 μ)
  marg : (ν 0).toMeasure = μ.toMeasure.map fun p => (p.1, p.2.2.1)
  pull : ∀ (i : Fin m) (z : Space d) (hz : IsDyadic z), μ.toMeasure.map (Prod.map (noiseR (simN z (j i))) fun x : XJ d m => (pullFam (-(j i : ℤ)) hz (x.2.2 i).1, pullFam (-(j i : ℤ)) hz (x.2.2 i).2)) = (ν (j i)).toMeasure
  w₁ : ∀ i, ∀ᵐ p ∂μ.toMeasure, famMet (p.2.2.2 i).1 = weylMet (famMet p.2.2.1.1) (ew (wt ξ (j i) (κ₁ (j i)) (S₀.sharp (j i) p.1))) ∧
    ∀ (U : Set (Space d)) (F : Polycube d), IsOpen U → (F : Set (Space d)) ⊆ U → (famMet (p.2.2.2 i).1).fam F = resPsi U F fun G => (p.2.2.2 i).1 G.1
  w₂ : ∀ i, ∀ᵐ p ∂μ.toMeasure, famMet (p.2.2.2 i).2 = weylMet (famMet p.2.2.1.2) (ew (wt ξ (j i) (κ₂ (j i)) (S₀.sharp (j i) p.1))) ∧
    ∀ (U : Set (Space d)) (F : Polycube d), IsOpen U → (F : Set (Space d)) ⊆ U → (famMet (p.2.2.2 i).2).fam F = resPsi U F fun G => (p.2.2.2 i).2 G.1
  lo : ∀ i, ∀ᵐ p ∂μ.toMeasure, LimO (p.2.2.2 i).1 ∧ LimO (p.2.2.2 i).2
  loc₁ : ∀ i (R : ℝ), IsKernelRadius K R → ∀ (U : Set (Space d)), IsOpen U → Bornology.IsBounded U → ∀ F : Polycube d, (F : Set (Space d)) ⊆ U →
    ∀ᶠ n in atTop, Measurable[noiseBlockSigma γ S₀.W (noiseBox U (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ))))] fun w => ((f n w).2.2 i).1 F
  loc₂ : ∀ i (R : ℝ), IsKernelRadius K R → ∀ (U : Set (Space d)), IsOpen U → Bornology.IsBounded U → ∀ F : Polycube d, (F : Set (Space d)) ⊆ U →
    ∀ᶠ n in atTop, Measurable[noiseBlockSigma γ S₀.W (noiseBox U (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ))))] fun w => ((f n w).2.2 i).2 F

omit [NeZero d] in
theorem isDyadic_zero : IsDyadic (0 : Space d) := ⟨0, 0, by ext i; simp [HigherDimLFPP.DGZ.latPt]⟩

theorem isProb {S₀ : Setup K γ} {ξ : ℝ} {e₁ e₂ : ℕ → ℕ → Noise d → ExtMetric (Space d)} {k₁ k₂ : ℕ → ℕ → PosReal} {κ₁ κ₂ : ℕ → PosReal} {ν : ℕ → NoiseLaw d (FamLSC d × FamLSC d)}
    (H : IsSch S₀ ξ e₁ e₂ k₁ k₂ κ₁ κ₂ ν) (j : ℕ) : IsProbabilityMeasure (ν j).toMeasure :=
  isProbabilityMeasure_of_tendsto (fun n => S₀.isProbabilityMeasure_lawWith ((H.c₁.meas n j).prodMk (H.c₂.meas n j)).aemeasurable) (H.lim j)

/-- the weight rule for one component -/
theorem tilt_one {S₀ : Setup K γ} (hW : S₀.W = fun v w => w v) {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {f : ℕ → Noise d → X} (hf : ∀ n, Measurable (f n)) {μ : NoiseLaw d X}
    (hlim : Tendsto (fun n => S₀.lawWith (f n)) atTop (𝓝 μ)) {c : X → ℕ → I} {a b : X → FamLSC d} (hc : Continuous c) (hcm : Measurable c)
    (ha : Continuous a) (ham : Measurable a) (hb : Continuous b) (hbm : Measurable b) {E : ℕ → Noise d → ExtMetric (Space d)} (hE : ∀ n w, IsLocallyRegular (E n w))
    {ξ : ℝ} {j : ℕ} {k : ℕ → PosReal} {κ : PosReal} (hk : Tendsto k atTop (𝓝 κ)) {g : ℕ → Noise d → C(Space d, ℝ)} (hg : ∀ n, Measurable (g n))
    (hgt : ∀ᵐ w ∂γ, Tendsto (fun n => g n w) atTop (𝓝 (S₀.sharp j w))) (hcf : ∀ n w, c (f n w) = eH d (wt ξ j (k n) (g n w))) (haf : ∀ n w, a (f n w) = (E n w).fam)
    (hbf : ∀ n w, b (f n w) = (weylMet (E n w) (ew (wt ξ j (k n) (g n w)))).fam) (hLa : ∀ᵐ p ∂μ.toMeasure, LimO (a p.2)) (hLb : ∀ᵐ p ∂μ.toMeasure, LimO (b p.2)) :
    ∀ᵐ p ∂μ.toMeasure, famMet (b p.2) = weylMet (famMet (a p.2)) (ew (wt ξ j κ (S₀.sharp j p.1))) ∧
      ∀ (U : Set (Space d)) (F : Polycube d), IsOpen U → (F : Set (Space d)) ⊆ U → (famMet (b p.2)).fam F = resPsi U F fun G => b p.2 G.1 := by
  have hs : ∀ (κ : PosReal), Continuous fun f : C(Space d, ℝ) => wt ξ j κ f := fun κ => (continuous_wt ξ j).comp (Continuous.prodMk_right κ)
  refine ae_weyl S₀ hf hlim hc hcm ha ham hb hbm hE (h := fun n w => wt ξ j (k n) (g n w)) (h₀ := fun w => wt ξ j κ (S₀.sharp j w)) hcf haf hbf ?_ hLa hLb
  refine ae_code S₀ hf hlim hc hcm hcf (fun n => (hs _).measurable.comp (hg n)) ((hs κ).measurable.comp (S₀.measurable_sharp _)) ?_
  filter_upwards [hgt] with w hw
  have e : (fun v => S₀.W v w) = w := by rw [hW]
  rw [e]
  exact tendsto_wt ξ j hk hw

/-- the zoom of the tilted metrics has the law of the metrics `j` steps above -/
theorem pull_one {S₀ : Setup K γ} (hW : S₀.W = fun v w => w v) {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {f : ℕ → Noise d → X} (hf : ∀ n, Measurable (f n)) {μ : NoiseLaw d X}
    (hlim : Tendsto (fun n => S₀.lawWith (f n)) atTop (𝓝 μ)) {q : ℕ → Noise d → FamLSC d × FamLSC d} (hq : ∀ n, Measurable (q n)) {ρ : NoiseLaw d (FamLSC d × FamLSC d)}
    (hρ : Tendsto (fun n => S₀.lawWith (q n)) atTop (𝓝 ρ)) {g : X → FamLSC d × FamLSC d} (hg : Continuous g) (hgm : Measurable g) (z : Space d) (j : ℕ)
    (h : ∀ᶠ n in atTop, ∀ᵐ w ∂γ, g (f n w) = q n (noiseR (simN z j) w)) : μ.toMeasure.map (Prod.map (noiseR (simN z j)) g) = ρ.toMeasure := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  have e1 := tendsto_noiseR (S10Loc.tendsto_map hlim hg hgm) (simN z j)
  have hR : Measurable (noiseR (simN z j) : Noise d → Noise d) := measurable_noiseR _
  have e2 : ∀ᶠ n in atTop, (⟨((⟨(S₀.lawWith (f n)).toMeasure.map (Prod.map id g)⟩ : NoiseLaw d _)).toMeasure.map (Prod.map (noiseR (simN z j)) id)⟩ : NoiseLaw d (FamLSC d × FamLSC d)) =
      S₀.lawWith (q n) := by
    filter_upwards [h] with n h1
    refine NoiseLaw.ext ?_
    rw [lawWith_self hW, lawWith_self hW]
    have hA' : Measurable fun w => (w, f n w) := measurable_id.prodMk (hf _)
    have hP : Measurable fun w => (w, q n w) := measurable_id.prodMk (hq _)
    rw [Measure.map_map (measurable_id.prodMap hgm) hA', Measure.map_map (hR.prodMap measurable_id) ((measurable_id.prodMap hgm).comp hA')]
    conv_rhs => rw [← noise_sim hW z j]
    rw [Measure.map_map hP hR]
    refine Measure.map_congr ?_
    filter_upwards [h1] with w h3
    exact Prod.ext rfl h3
  have e3 := e1.congr' e2
  have hp1 := isProbabilityMeasure_of_tendsto (fun n => S₀.isProbabilityMeasure_lawWith (hq n).aemeasurable) hρ
  have hp2 := isProbabilityMeasure_of_tendsto (fun n => S₀.isProbabilityMeasure_lawWith (hq n).aemeasurable) e3
  have e4 : (⟨((⟨μ.toMeasure.map (Prod.map id g)⟩ : NoiseLaw d _)).toMeasure.map (Prod.map (noiseR (simN z j)) id)⟩ : NoiseLaw d (FamLSC d × FamLSC d)).toMeasure =
      μ.toMeasure.map (Prod.map (noiseR (simN z j)) g) := Measure.map_map (hR.prodMap measurable_id) (measurable_id.prodMap hgm)
  exact e4.symm.trans (limit_unique e3 hρ)

theorem exists_joint {S₀ : Setup K γ} {ξ : ℝ} (hξ : 0 < ξ) {e₁ e₂ : ℕ → ℕ → Noise d → ExtMetric (Space d)} {k₁ k₂ : ℕ → ℕ → PosReal} {κ₁ κ₂ : ℕ → PosReal} {ν : ℕ → NoiseLaw d (FamLSC d × FamLSC d)}
    (H : IsSch S₀ ξ e₁ e₂ k₁ k₂ κ₁ κ₂ ν) {m : ℕ} (j : Fin m → ℕ) : ∃ (f : ℕ → Noise d → XJ d m) (μ : NoiseLaw d (XJ d m)), IsJnt S₀ ξ κ₁ κ₂ ν j f μ := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  choose g₁ gm₁ gt₁ gz₁ gl₁ using fun i => H.c₁.zoom (j i)
  choose g₂ gm₂ gt₂ gz₂ gl₂ using fun i => H.c₂.zoom (j i)
  let h₁ : Fin m → ℕ → Noise d → C(Space d, ℝ) := fun i n w => wt ξ (j i) (k₁ n (j i)) (g₁ i n w)
  let h₂ : Fin m → ℕ → Noise d → C(Space d, ℝ) := fun i n w => wt ξ (j i) (k₂ n (j i)) (g₂ i n w)
  have hm₁ : ∀ i n, Measurable (h₁ i n) := fun i n => ((continuous_wt ξ (j i)).comp (Continuous.prodMk_right (k₁ n (j i)))).measurable.comp (gm₁ i n)
  have hm₂ : ∀ i n, Measurable (h₂ i n) := fun i n => ((continuous_wt ξ (j i)).comp (Continuous.prodMk_right (k₂ n (j i)))).measurable.comp (gm₂ i n)
  let A : ℕ → Noise d → XJ d m := fun n w =>
    (fun i => (eH d (h₁ i n w), eH d (h₂ i n w)), pr e₁ e₂ n 0 w, fun i => ((weylMet (e₁ n 0 w) (ew (h₁ i n w))).fam, (weylMet (e₂ n 0 w) (ew (h₂ i n w))).fam))
  have he : Measurable (eH d) := isEmbedding_eH.continuous.measurable
  have hpr : ∀ n i, Measurable (pr e₁ e₂ n i) := fun n i => (H.c₁.meas n i).prodMk (H.c₂.meas n i)
  have hA : ∀ n, Measurable (A n) := fun n => (measurable_pi_iff.2 fun i => (he.comp (hm₁ i n)).prodMk (he.comp (hm₂ i n))).prodMk ((hpr n 0).prodMk
    (measurable_pi_iff.2 fun i => (measurable_weyl (H.c₁.reg n 0) (H.c₁.meas n 0) (hm₁ i n)).prodMk (measurable_weyl (H.c₂.reg n 0) (H.c₂.meas n 0) (hm₂ i n))))
  obtain ⟨φ, hφ, μ, hμm, hμ⟩ := exists_subseq S₀ hA
  have hφ' := hφ.tendsto_atTop
  have hμP := isProbabilityMeasure_of_mem hμm
  have c0 : Continuous fun x : XJ d m => x.2.1 := by fun_prop
  have hmarg : (ν 0).toMeasure = μ.toMeasure.map fun p => (p.1, p.2.2.1) :=
    (marg_eq S₀ (fun n => hA (φ n)) hμ c0 c0.measurable ((H.lim 0).comp hφ')).symm
  -- the tilted metrics
  have hpull : ∀ (i : Fin m) (z : Space d) (hz : IsDyadic z), μ.toMeasure.map (Prod.map (noiseR (simN z (j i)))
      fun x : XJ d m => (pullFam (-(j i : ℤ)) hz (x.2.2 i).1, pullFam (-(j i : ℤ)) hz (x.2.2 i).2)) = (ν (j i)).toMeasure := fun i z hz => by
    have hg : Continuous fun x : XJ d m => (pullFam (-(j i : ℤ)) hz (x.2.2 i).1, pullFam (-(j i : ℤ)) hz (x.2.2 i).2) :=
      ((continuous_pullFam _ hz).comp (by fun_prop)).prodMk ((continuous_pullFam _ hz).comp (by fun_prop))
    refine pull_one H.W (fun n => hA (φ n)) hμ (fun n => hpr (φ n) (j i)) ((H.lim (j i)).comp hφ') hg hg.measurable z (j i) ?_
    filter_upwards [hφ'.eventually (gz₁ i z hz), hφ'.eventually (gz₂ i z hz)] with n h1 h2
    filter_upwards [h1, h2] with w h3 h4
    refine Prod.ext ?_ ?_
    · change pullFam _ hz (weylMet (e₁ (φ n) 0 w) (ew (h₁ i (φ n) w))).fam = (e₁ (φ n) (j i) (noiseR (simN z (j i)) w)).fam
      rw [← h3, fam_zoom hξ _ _ hz _ (H.c₁.reg _ _ _)]
    · change pullFam _ hz (weylMet (e₂ (φ n) 0 w) (ew (h₂ i (φ n) w))).fam = (e₂ (φ n) (j i) (noiseR (simN z (j i)) w)).fam
      rw [← h4, fam_zoom hξ _ _ hz _ (H.c₂.reg _ _ _)]
  have hlo : ∀ i, ∀ᵐ p ∂μ.toMeasure, LimO (p.2.2.2 i).1 ∧ LimO (p.2.2.2 i).2 := fun i => by
    have h1 := H.lo (j i)
    rw [← hpull i 0 isDyadic_zero] at h1
    have hG : Measurable (Prod.map (noiseR (simN (0 : Space d) (j i))) fun x : XJ d m => (pullFam (-(j i : ℤ)) isDyadic_zero (x.2.2 i).1, pullFam (-(j i : ℤ)) isDyadic_zero (x.2.2 i).2)) :=
      (measurable_noiseR _).prodMap (((continuous_pullFam _ _).measurable.comp (by fun_prop)).prodMk ((continuous_pullFam _ _).measurable.comp (by fun_prop)))
    exact (ae_of_ae_map hG.aemeasurable h1).mono fun p hp => ⟨limO_pull _ _ hp.1, limO_pull _ _ hp.2⟩
  have hla : ∀ᵐ p ∂μ.toMeasure, LimO p.2.2.1.1 ∧ LimO p.2.2.1.2 := by
    have h1 := H.lo 0
    rw [hmarg] at h1
    exact ae_of_ae_map (measurable_fst.prodMk (c0.measurable.comp measurable_snd)).aemeasurable h1
  have d1 : ∀ i, Continuous fun x : XJ d m => (x.1 i).1 := fun i => by fun_prop
  have d2 : ∀ i, Continuous fun x : XJ d m => (x.1 i).2 := fun i => by fun_prop
  have a1 : Continuous fun x : XJ d m => x.2.1.1 := by fun_prop
  have a2 : Continuous fun x : XJ d m => x.2.1.2 := by fun_prop
  have b1 : ∀ i, Continuous fun x : XJ d m => (x.2.2 i).1 := fun i => by fun_prop
  have b2 : ∀ i, Continuous fun x : XJ d m => (x.2.2 i).2 := fun i => by fun_prop
  have t₁ : ∀ i, _ := fun i => tilt_one H.W (fun n => hA (φ n)) hμ (d1 i) (d1 i).measurable a1 a1.measurable (b1 i) (b1 i).measurable (E := fun n => e₁ (φ n) 0) (fun n => H.c₁.reg _ _)
    ((H.t₁ (j i)).comp hφ') (g := fun n => g₁ i (φ n)) (fun n => gm₁ i _) ((gt₁ i).mono fun w hw => hw.comp hφ') (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (hla.mono fun p hp => hp.1) ((hlo i).mono fun p hp => hp.1)
  have t₂ : ∀ i, _ := fun i => tilt_one H.W (fun n => hA (φ n)) hμ (d2 i) (d2 i).measurable a2 a2.measurable (b2 i) (b2 i).measurable (E := fun n => e₂ (φ n) 0) (fun n => H.c₂.reg _ _)
    ((H.t₂ (j i)).comp hφ') (g := fun n => g₂ i (φ n)) (fun n => gm₂ i _) ((gt₂ i).mono fun w hw => hw.comp hφ') (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (hla.mono fun p hp => hp.2) ((hlo i).mono fun p hp => hp.2)
  exact ⟨fun n => A (φ n), μ, fun n => hA _, hμP, hμ, hmarg, hpull, t₁, t₂, hlo,
    fun i R hR U hU hU' F hF => hφ'.eventually (gl₁ i R hR U hU hU' F hF), fun i R hR U hU hU' F hF => hφ'.eventually (gl₂ i R hR U hU hU' F hF)⟩

end AlmostSureLFPP.Rws
