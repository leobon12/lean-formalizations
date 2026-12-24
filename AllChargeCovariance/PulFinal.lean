import AllChargeCovariance.PulZoom
import AllChargeCovariance.PulWeyl

/-!
# The pulled-back metric: the theorem

`pullTheory`: for `d ≥ 3` and a strong metric `D` at the charge `setCharge K ψ` all fields of `PullTheory ψ (setCharge K ψ) D` hold.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped Distributions ENNReal

namespace AllChargeCovariance.Pul

attribute [local instance] cylinder

variable {d : ℕ}

section Base
variable {U V : Opens (Space d)} {q : ℝ} {φ : ConformalDiffeo U V} {W : Set (Space d)} {D : Distribution d → LSCMetric (Space d)}

theorem contOn (φ : ConformalDiffeo U V) (hWU : W ⊆ U) : ContinuousOn φ.toFun W := φ.smooth.continuousOn.mono hWU

/-- One `Φ` for countably many laws. -/
theorem functional (hd : 3 ≤ d) (hD : Plane.NiceRule (E := Space d) D) (hDm : Measurable D) (q : ℝ) (φ : ConformalDiffeo U V) (hU : IsPreconnected (U : Set (Space d))) (hW : IsCompact W)
    (hWU : W ⊆ U) {ι : Type} [Countable ι] {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)] (η : ∀ i, Ω i → Distribution d)
    (hη : ∀ i, IsAdmissible (E := Space d) (η i) (P i)) :
    ∃ Φ : 𝓓'(U, ℝ) → ExtMetric (Space d), Measurable Φ ∧ (∀ T, IsLocallyRegular (Φ T)) ∧ ∀ i, IsPullMet D q φ W (P i) (η i) fun ω => Φ (restr U (η i ω)) := by
  have hc := contOn φ hWU
  have hφ := injOn_of_sub φ hWU
  have hci : ContinuousOn (id : Space d → Space d) W := continuousOn_id
  have hii : InjOn (id : Space d → Space d) W := injOn_id W
  rcases isEmpty_or_nonempty ι with he | hne
  · exact ⟨fun _ => pull id W (D 0).toExtMetric, measurable_const, fun _ => pull_isLocallyRegular hW hci hii _, fun i => he.elim i⟩
  obtain ⟨N, χ, hWN, hN, hχ, h1⟩ := exists_cut φ hW hWU
  choose Q f hQ hDes hG hf hR using fun i => rep_adm hd q φ hU hχ h1 (P i) (η i) (hη i)
  have hdat : ∀ i, Dat q φ N (Q i) (fun ω : Ω i × Distribution d => restr U (η i ω.1)) (fun ω => ω.2 + Distribution.ofFun ⊤ (f i ω) volume ⊤) (f i) := fun i =>
    ⟨(ST.measurable_restr U (hη i).1).comp measurable_fst, (hR i).adm.1, hf i, by simpa only [add_sub_cancel_right] using hG i, (hR i).eq⟩
  obtain ⟨μ, hμ, hμi, hmix⟩ := exists_mix hdat
  obtain ⟨G, hGm, hGe⟩ := hmix.exists_functional hD hDm hW hWN hN hc hφ
  refine ⟨fun T => pull id W (G T).toExtMetric, (measurable_pull hW hci hii).comp hGm, fun T => pull_isLocallyRegular hW hci hii _, fun i N' hWN' hN' Ω' _ P' π g' hg' => ?_⟩
  have hP' : IsProbabilityMeasure P' := Plane.isProb_of_mp hg'.mp
  have hYm := ST.measurable_restr U (hη i).1
  have hlaw : P'.map (fun ω => restr U (η i (π ω))) = (Q i).map fun ω : Ω i × Distribution d => restr U (η i ω.1) := by
    rw [← Function.comp_def (fun ω => restr U (η i ω)) π, ← Function.comp_def (fun ω => restr U (η i ω)) Prod.fst,
      ← Measure.map_map hYm hg'.mp.measurable, ← Measure.map_map hYm measurable_fst, hg'.mp.map_eq, (hDes i).1.map_eq]
  have h2 := (hdat i).transfer hD hDm hW hWN hN hc hφ hGm (hμi _ hGe i) (hYm.comp hg'.mp.measurable) hlaw hWN' hg'.adm hg'.eq
  filter_upwards [h2] with ω hω
  rw [show (G (restr U (η i (π ω)))).toExtMetric = _ from hω, pull_id_pull hφ _ subset_rfl]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {η : Ω → Distribution d}

theorem unique (hd : 3 ≤ d) (hU : IsPreconnected (U : Set (Space d))) (hW : IsCompact W) (hWU : W ⊆ U) (hη : IsAdmissible (E := Space d) η P) (M M' : Ω → ExtMetric (Space d))
    (hM : IsPullMet D q φ W P η M) (hM' : IsPullMet D q φ W P η M') : ∀ᵐ ω ∂P, M ω = M' ω := by
  obtain ⟨N, hWN, hN, Q, f, -, hDes, -, -, hR⟩ := exists_rep hd q φ hU hW hWU P η hη
  refine hDes.2 _ ?_
  filter_upwards [hM N hWN hN Q _ _ hR, hM' N hWN hN Q _ _ hR] with ω h1 h2
  rw [h1, h2]

theorem regular (hd : 3 ≤ d) (hU : IsPreconnected (U : Set (Space d))) (hW : IsCompact W) (hWU : W ⊆ U) (hη : IsAdmissible (E := Space d) η P) (M : Ω → ExtMetric (Space d))
    (hM : IsPullMet D q φ W P η M) : ∀ᵐ ω ∂P, IsLocallyRegular (M ω) := by
  obtain ⟨N, hWN, hN, Q, f, -, hDes, -, -, hR⟩ := exists_rep hd q φ hU hW hWU P η hη
  refine hDes.2 _ ?_
  filter_upwards [hM N hWN hN Q _ _ hR] with ω h1
  rw [h1]
  exact pull_isLocallyRegular hW (contOn φ hWU) (injOn_of_sub φ hWU) _

theorem mono (hd : 3 ≤ d) (hD : Plane.NiceRule (E := Space d) D) (hU : IsPreconnected (U : Set (Space d))) (hW : IsCompact W) (hWU : W ⊆ U) (O : Opens (Space d)) (hO : O ≤ U)
    {F : Set (Space d)} (hFW : F ⊆ W) (hη : IsAdmissible (E := Space d) η P) (M : Ω → ExtMetric (Space d)) (hM : IsPullMet D q φ W P η M) :
    IsPullMet D q (Glu.res φ O hO) F P η fun ω => pull id F (M ω) := by
  intro N hFN hN Ω' _ P' π g' hg'
  have hP' : IsProbabilityMeasure P' := Plane.isProb_of_mp hg'.mp
  obtain ⟨N₁, hWN₁, hN₁, Q, f, hQ, hDes, -, -, hR⟩ := exists_rep hd q φ hU hW hWU P' (fun ω' => η (π ω')) (ST.IsAdmissible.comp hg'.mp hη)
  have hR' : IsRep q φ N₁ P η Q (fun ω => π ω.1) fun ω => ω.2 + Distribution.ofFun ⊤ (f ω) volume ⊤ := ⟨hg'.mp.comp hR.mp, hR.adm, hR.eq⟩
  have he : ∀ᵐ ω ∂Q, restr (Glu.img φ N) (g' ω.1) = restr (Glu.img φ N) (confPush q φ (restr U (η (π ω.1)))) := by
    filter_upwards [hDes.1.quasiMeasurePreserving.ae hg'.eq] with ω h
    exact (rep_res q φ hO hN _ _).2 h
  refine hDes.2 (fun ω' => pull id F (M (π ω')) = pull φ.toFun F (D (g' ω')).toExtMetric) ?_
  filter_upwards [hM N₁ hWN₁ hN₁ Q _ _ hR', pull_eq_of_rep (Y := fun ω : Ω' × Distribution d => restr U (η (π ω.1))) hD (hFW.trans hWN₁) hN₁ hFN hR.adm
    (ST.IsAdmissible.comp hDes.1 hg'.adm) hR.eq he] with ω h1 h2
  rw [h1, pull_id_pull (injOn_of_sub φ hWU) _ hFW, h2]

end Base

section Weyl
variable (hd : 3 ≤ d) {ψ q : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ψ q D)
include hd hψ hD

theorem weyl {U V : Opens (Space d)} (φ : ConformalDiffeo U V) {W : Set (Space d)} (hW : IsCompact W) (hWU : W ⊆ U) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Ω → Distribution d} (f : Ω → C(Space d, ℝ)) (hf : Measurable f) (M : Ω → ExtMetric (Space d)) (hM : IsPullMet D q φ W P η M) :
    IsPullMet D q φ W P (fun ω => addFun (η ω) (f ω)) fun ω => weylMet (M ω) fun x => Real.exp (ψ * f ω x) := by
  intro N hWN hN Ω' _ P' π g'' hg''
  have hP' : IsProbabilityMeasure P' := Plane.isProb_of_mp hg''.mp
  obtain ⟨N₁, χ, hWN₁, -, hχ, h1⟩ := exists_cut φ hW hWU
  let k : Ω' → C(Space d, ℝ) := fun ω' => pushCont φ χ hχ (f (π ω'))
  have hk : Measurable k := (measurable_pushCont φ χ hχ).comp (hf.comp hg''.mp.measurable)
  have hk1 : ∀ ω', ∀ y ∈ Glu.img φ (N ⊓ N₁), k ω' y = f (π ω') (φ.invFun y) := fun ω' y hy => pushCont_apply φ hχ _ hy.1 (h1 y ⟨hy.1, hy.2.2⟩)
  have hR := (hg''.mono (inf_le_left : N ⊓ N₁ ≤ N)).add_cont (f := fun ω => -f ω) (f' := fun ω' => -k ω') hk.neg fun ω' y hy => congrArg Neg.neg (hk1 ω' y hy)
  have hneg : ∀ (T : Distribution d) (u : C(Space d, ℝ)), T + Distribution.ofFun ⊤ u volume ⊤ + Distribution.ofFun ⊤ (-u : C(Space d, ℝ)) volume ⊤ = T := fun T u => by
    rw [add_assoc, ← dist_add, add_neg_cancel, show (Distribution.ofFun ⊤ (0 : C(Space d, ℝ)) volume ⊤ : Distribution d) = 0 from Distribution.ofFun_zero .., add_zero]
  have hR' : IsRep q φ (N ⊓ N₁) P η P' π fun ω' => g'' ω' + Distribution.ofFun ⊤ (-k ω' : C(Space d, ℝ)) volume ⊤ := ⟨hR.mp, hR.adm, by
    filter_upwards [hR.eq] with ω' h
    rw [h, show addFun (η (π ω')) (f (π ω')) + Distribution.ofFun ⊤ (-f (π ω') : C(Space d, ℝ)) volume ⊤ = η (π ω') from hneg _ _]⟩
  have hL := (ST.isAdmissible_iff_LGF _ P').1 hR'.adm
  filter_upwards [hM (N ⊓ N₁) (fun x hx => ⟨hWN hx, hWN₁ hx⟩) (inf_le_left.trans hN) P' π _ hR', hD.strong.weyl P' _ hL, NonposCharge.Proofs.axioms_locallyRegular hd hψ hD.strong P' _ hL] with ω' h2 h3 h4
  have hpos : ∀ u : C(Space d, ℝ), Continuous (fun x => Real.exp (ψ * u x)) ∧ ∀ x, 0 < Real.exp (ψ * u x) := fun u => ⟨by fun_prop, fun x => Real.exp_pos _⟩
  have h5 : (D (g'' ω')).toExtMetric = weylMet (D (g'' ω' + Distribution.ofFun ⊤ (-k ω' : C(Space d, ℝ)) volume ⊤)).toExtMetric fun x => Real.exp (ψ * k ω' x) := by
    refine ExtMetric.ext fun ⟨x, y⟩ => ?_
    rw [h4.weylMet_apply (hpos (k ω')).1 (hpos (k ω')).2]
    refine Eq.trans ?_ (h3 (k ω') x y)
    have h6 : addFun (g'' ω' + Distribution.ofFun ⊤ (-k ω' : C(Space d, ℝ)) volume ⊤) (k ω') = g'' ω' := by
      have h7 := hneg (g'' ω') (-k ω')
      rwa [neg_neg] at h7
    rw [h6]; rfl
  rw [h2, h5]
  refine weylMet_pull hW (contOn φ hWU) (injOn_of_sub φ hWU) _ h4 (hpos _).1 (hpos _).2 (hpos _).1 (hpos _).2 fun x hx => ?_
  have h8 := hk1 ω' (φ.toFun x) (Glu.mem_img φ (inf_le_left.trans hN) ⟨hWN hx, hWN₁ hx⟩)
  rw [φ.left_inv x (hWU hx)] at h8
  rw [h8]

end Weyl

/-- **The properties of the pulled-back metric**, for `d ≥ 3` and every strong metric. -/
theorem pullTheory (hd : 3 ≤ d) (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ψ (setCharge K ψ) D) :
    PullTheory ψ (setCharge K ψ) D where
  exists_rep φ hU _ hW hWU _ _ P _ η hη := exists_rep hd _ φ hU hW hWU P η hη
  exists_rep_whole φ hU _ hW hWU := exists_rep_whole hd _ φ hU hW hWU
  unique _ hU _ hW hWU _ _ _ _ _ hη M M' hM hM' := unique hd hU hW hWU hη M M' hM hM'
  functional φ hU _ hW hWU _ _ _ _ P _ η hη := functional hd (Glu.niceRule hd hψ hD) hD.strong.measurable _ φ hU hW hWU P η hη
  regular _ hU _ hW hWU _ _ _ _ _ hη M hM := regular hd hU hW hWU hη M hM
  mono _ hU _ hW hWU O hO _ _ hFW _ _ _ _ _ _ hη M hM := mono hd (Glu.niceRule hd hψ hD) hU hW hWU O hO hFW hη M hM
  weyl φ _ _ hW hWU _ _ _ _ _ _ f hf M hM := weyl hd hψ hD φ hW hWU f hf M hM
  zoom φ φ' z b r s O _ h _ _ hWU _ _ _ P _ η _ M hM := isPullMet_zoom hd K hψ hD φ φ' z b r s O h hWU P η M hM
  swap φ _ _ _ _ _ _ P _ η hη N hN hWN _ _ P' π g' hg' := isPullMet_swap (Glu.niceRule hd hψ hD) φ P η hη N hN hWN P' π g' hg'

end AllChargeCovariance.Pul
