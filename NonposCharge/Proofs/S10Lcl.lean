import NonposCharge.Proofs.S10LclC

/-!
# Proposition 10.5 (`prop:canonsystem`): the field (S4) for the canonical family, `PartLocal`

Under the joint limit law the noise in the block of `i` and the functions `(e^{-ξH_{j_i}}·d_{t_n})^G`, `(e^{-ξH_{j_i}}·d_{s_n})^G`, `G ⊂ U_i`, are independent for different `i` (`iIndepFun_limit`), and the internal metrics
of `e^{-ξH_{j_i}}·D`, `e^{-ξH_{j_i}}·E` on polycubes in `U_i` are Borel functions of the limits of the latter (`exists_joint`). `iIndep_transfer` gives the assertion for `P_ω`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace unitInterval
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Lcl
open S10Loc S10Lim S10Can Sys

variable {d : ℕ}

/-- The indices of the coordinates which belong to the block `o`. -/
abbrev Kap {m : ℕ} (U : Fin m → Set (Space d)) (o : Option (Fin m)) := Σ i : {i : Fin m // o = some i}, Idx (U i.1) × Bool × ℕ

/-- The value of the family with the index `β`. -/
def sel (β : Bool) (q : FamLSC d × FamLSC d) : FamLSC d := cond β q.1 q.2

theorem continuous_sel (β : Bool) : Continuous (sel β : FamLSC d × FamLSC d → FamLSC d) := by
  cases β
  · exact continuous_snd
  · exact continuous_fst

/-- The coordinates of the limits of `(e^{-ξH_{j_i}}·d_{t_n})^G`, `(e^{-ξH_{j_i}}·d_{s_n})^G`, `G ⊂ U_i`. -/
def coord {m : ℕ} (U : Fin m → Set (Space d)) (o : Option (Fin m)) (k : Kap U o) : C(XX d m, ℝ) where
  toFun x := eL k.2.1.1 (sel k.2.2.1 (x.2.2 k.1.1) k.2.1.1) k.2.2.2
  continuous_toFun := by
    have h1 : Continuous fun x : XX d m => sel k.2.2.1 (x.2.2 k.1.1) := (continuous_sel _).comp ((continuous_apply k.1.1).comp (continuous_snd.comp continuous_snd))
    exact continuous_subtype_val.comp ((continuous_apply k.2.2.2).comp ((isEmbedding_eL k.2.1.1).continuous.comp ((continuous_apply k.2.1.1).comp h1)))

/-- A function in `LSC(F)` is measurable if its coordinates are. -/
theorem measurable_of_eL {A : Type*} {mA : MeasurableSpace A} (F : Polycube d) {r : A → LSCOn F.1} (h : ∀ n, Measurable fun a => (eL F (r a) n : ℝ)) : Measurable r :=
  (measurableEmbedding_eL F).measurable_comp_iff.1 (measurable_pi_iff.2 fun n => (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurable_comp_iff.1 (h n))

/-! The transfer lemmas for a law `μ` which is equal to an image law. (The versions of the fields depend on the law, so it cannot be rewritten.) -/

theorem iIndep_of_eq {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {ρ : Measure A} {f : A → B} {μ : Measure B} (hμ : μ = ρ.map f) {ι : Type*}
    (hf : AEMeasurable f ρ) {m : ι → MeasurableSpace A} (h : iIndep m ρ) {m' : ι → MeasurableSpace B} (hle : ∀ i, m' i ≤ pushSigma (m i) ρ f) : iIndep m' μ := by
  subst hμ; exact iIndep_transfer hf h hle

theorem comap_le_of_eq {A B G : Type*} (m : MeasurableSpace A) [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace G] {ρ : Measure A} {f : A → B}
    {μ : Measure B} (hμ : μ = ρ.map f) {g : B → G} (hg : AEMeasurable g μ) {r : A → G} (hr : Measurable[m] r) (h : ∀ᵐ a ∂ρ, g (f a) = r a) :
    MeasurableSpace.comap g inferInstance ≤ pushSigma m ρ f := by
  subst hμ; exact comap_le_pushSigma m hg hr h

theorem noise_le_of_eq {A B : Type*} (m : MeasurableSpace A) [MeasurableSpace A] [MeasurableSpace B] {ρ : Measure A} {f : A → B} {μ : Measure B}
    (hμ : μ = ρ.map f) (hf : AEMeasurable f ρ) {W : WhiteNoiseIndex d → B → ℝ} {E : Set (ℝ × Space d)}
    (hr : ∀ v : supportedNoiseVectors E, Measurable[m] fun a => W v (f a)) : noiseBlockSigma μ W E ≤ pushSigma m ρ f := by
  subst hμ; exact noise_le_pushSigma m hf hr

theorem ae_of_eq {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {ρ : Measure A} {f : A → B} {μ : Measure B} (hμ : μ = ρ.map f)
    (hf : AEMeasurable f ρ) {Q : B → Prop} (h : ∀ᵐ b ∂μ, Q b) : ∀ᵐ a ∂ρ, Q (f a) := by
  subst hμ; exact ae_of_ae_map hf h

end NonposCharge.Proofs.S10Lcl

namespace NonposCharge.Proofs.S10Can
open S10Loc S10Lim Sys S10Lcl

/-- **Part `PartLocal`**: the field (S4) for the canonical family. -/
theorem part_local.{u} {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} : PartLocal.{u} K ξ := by
  intro hd hξ hq Ω _ P S ω V R hR m U j hU hdis
  obtain ⟨t, s, ν, ht, hs, hνP, hν, hmarg, hT⟩ := exists_joint hd hξ hq S ω j
  set E₀ : Set (ℝ × Space d) := (Ioi (0 : ℝ) ×ˢ univ) \ ⋃ i, noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ))) with hE₀
  let E : Option (Fin m) → Set (ℝ × Space d) := fun o => o.elim E₀ fun i => noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ)))
  have hE : Pairwise fun o o' => Disjoint (E o) (E o') := by
    have h1 : ∀ i, Disjoint E₀ (E (some i)) := fun i => disjoint_left.2 fun x hx hx' => hx.2 (mem_iUnion.2 ⟨i, hx'⟩)
    rintro (_ | i) (_ | i') h
    · exact absurd rfl h
    · exact h1 i'
    · exact (h1 i).symm
    · exact hdis fun h' => h (congrArg some h')
  have hind := iIndepFun_limit S (fun n => measurable_app S hξ.le j (t n) (s n)) hν hE (coord U) fun o k => by
    obtain ⟨⟨i, rfl⟩, G, β, n⟩ := k
    have h2 : Measurable fun q : LSCOn G.1.1 => (eL G.1 q n : ℝ) :=
      measurable_subtype_coe.comp ((measurable_pi_apply n).comp (isEmbedding_eL G.1).continuous.measurable)
    filter_upwards [ht.eventually (eventually_ge_atTop (j i : ℝ≥0)), hs.eventually (eventually_ge_atTop (j i : ℝ≥0))] with n' h3 h4
    cases β
    · exact h2.comp (measurable_tilt_local hd S hξ.le hR (hU i).1 h4 G.1 G.2)
    · exact h2.comp (measurable_tilt_local hd S hξ.le hR (hU i).1 h3 G.1 G.2)
  -- the map to `(W,D,E)`
  have hc : Measurable fun p : Noise d × XX d m => (p.1, p.2.2.1) := measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hf0 := aemeasurable_canon hd hξ hq S ω.2
  let T : Noise d × XX d m → Triple d := fun p => (p.1, famMet p.2.2.1.1, famMet p.2.2.1.2)
  have hTm : AEMeasurable T ν.toMeasure := by
    rw [hmarg] at hf0
    exact hf0.comp_measurable hc
  have hlaw : (S.canon ξ).law ω = ν.toMeasure.map T := by
    change (ω.1.2.2 0).toMeasure.map _ = _
    rw [hmarg] at hf0 ⊢
    exact AEMeasurable.map_map_of_aemeasurable hf0 hc.aemeasurable
  have hreg := canon_regular hd hξ hq S ω
  have hlevV := ae_lev_field hd hξ hq S ω V
  -- measurability of the tilted metrics
  have hsh : ∀ i, Measurable fun p => -V.1.sharp (j i : ℝ≥0) p := fun i => ContinuousMap.measurable_iff_eval.2 fun x =>
    ((ContinuousMap.measurable_iff_eval.1 (V.1.measurable_sharp _)) x).neg
  have hexp : ∀ i p, (fun x => Real.exp (ξ * (-V.1.sharp (j i : ℝ≥0) p) x)) = fun x => Real.exp (-ξ * V.1.H 0 (j i) x p) := fun i p =>
    funext fun x => congrArg Real.exp (by change ξ * -V.1.H 0 (j i) x p = _; ring)
  have hmD : ∀ i (F : Polycube d), AEMeasurable (fun p : Triple d => (weylMet p.2.1 fun x => Real.exp (-ξ * V.1.H 0 (j i) x p)).fam F) ((S.canon ξ).law ω) := fun i F => by
    have h := (measurable_pi_apply F).comp_aemeasurable (measurable_fam.comp_aemeasurable
      (Win.aemeasurable_tilt hξ.le (hsh i).aemeasurable (measurable_fst.comp measurable_snd).aemeasurable (hreg.mono fun p hp => hp.1)))
    refine h.congr (Eventually.of_forall fun p => ?_)
    exact congrArg (fun w => (weylMet p.2.1 w).fam F) (hexp i p)
  have hmE : ∀ i (F : Polycube d), AEMeasurable (fun p : Triple d => (weylMet p.2.2 fun x => Real.exp (-ξ * V.1.H 0 (j i) x p)).fam F) ((S.canon ξ).law ω) := fun i F => by
    have h := (measurable_pi_apply F).comp_aemeasurable (measurable_fam.comp_aemeasurable
      (Win.aemeasurable_tilt hξ.le (hsh i).aemeasurable (measurable_snd.comp measurable_snd).aemeasurable (hreg.mono fun p hp => hp.2)))
    refine h.congr (Eventually.of_forall fun p => ?_)
    exact congrArg (fun w => (weylMet p.2.2 w).fam F) (hexp i p)
  have hlevT : ∀ᵐ p ∂ν.toMeasure, ∀ i x, V.1.H 0 (j i) x (T p) = lev S p.1 (j i) x := by
    filter_upwards [ae_of_eq hlaw hTm hlevV] with p hp i x
    exact congrFun (congrFun hp (j i)) x
  -- the noise
  have hnoise : ∀ o, noiseBlockSigma ((S.canon ξ).law ω) V.1.W (E o) ≤ pushSigma (MeasurableSpace.comap (vec (E o) (coord U o)) inferInstance) ν.toMeasure T := fun o =>
    noise_le_of_eq _ hlaw hTm fun v => by
      have h1 : (fun p => V.1.W v (T p)) = fun p => vec (E o) (coord U o) p (Sum.inl v) := by rw [V.2]; rfl
      rw [h1]
      exact (measurable_pi_apply (Sum.inl v)).comp (comap_measurable (vec (E o) (coord U o)))
  -- the metrics
  have hlim : ∀ i β (F : Polycube d), Measurable[MeasurableSpace.comap (vec (E (some i)) (coord U (some i))) inferInstance]
      fun p : Noise d × XX d m => resPsi (U i) F fun G => sel β (p.2.2.2 i) G.1 := fun i β F => by
    refine (measurable_resPsi (U i) F).comp ((@measurable_pi_iff _ _ _ (_) _ _).2 fun G => ?_)
    refine @measurable_of_eL d _ (_) G.1 _ fun n => ?_
    exact (measurable_pi_apply (Sum.inr ⟨⟨i, rfl⟩, G, β, n⟩)).comp (comap_measurable (vec (E (some i)) (coord U (some i))))
  refine iIndep_of_eq hlaw hTm hind fun o => ?_
  rcases o with _ | i
  · exact hnoise none
  · refine sup_le (hnoise (some i)) (iSup₂_le fun F hF => sup_le ?_ ?_)
    · refine comap_le_of_eq _ hlaw (hmD i F) (hlim i true F) ?_
      filter_upwards [hT i, hlevT] with p h1 h2
      simp only [h2]
      exact (h1 (U i) F (hU i).1 hF).1
    · refine comap_le_of_eq _ hlaw (hmE i F) (hlim i false F) ?_
      filter_upwards [hT i, hlevT] with p h1 h2
      simp only [h2]
      exact (h1 (U i) F (hU i).1 hF).2

end NonposCharge.Proofs.S10Can
