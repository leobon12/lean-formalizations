import NonposCharge.Proofs.S13ExiA
import NonposCharge.Proofs.S13ExiB
import NonposCharge.Proofs.S13ExiC

/-!
# Theorem 13.8 (`thm:exist`): existence and convergence

`exists_strongExpMetric`. An admissible input is `η = h' + f`, and `D_η = e^{ξf} · D_{h'}` for `h'` in the Borel set of Proposition 13.7. A property which holds almost surely for the field `h` of every setup holds almost surely for `h'`
(`input_ae`, Lemma 16.1); it need not be measurable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs
namespace Exi13
open S10Loc

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- `η = h' + f`, where `h'` has every almost sure property of `h`. -/
theorem input_ae (hd : 3 ≤ d) (p : Distribution d → Prop) (hp : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, p (S.h ω))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (η : Ω → Distribution d) (hη : IsLGFPlusCont η P) :
    ∀ᵐ ω ∂P, ∃ (h' : Distribution d) (f : C(Space d, ℝ)), η ω = addFun h' f ∧ p h' := by
  obtain ⟨Ω₀, _, P₀, ⟨S⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  obtain ⟨h', f, hh, hlaw, hf, he⟩ := (isLGFPlusCont_iff hd S η).1 hη
  filter_upwards [ae_mem_of_noise hd (K := K) {q | p q} (fun S => hp S) S P h' hh hlaw] with ω hω
  exact ⟨h' ω, f ω, he ω, hω⟩

/-- `H` is a set of good fields: the part of Proposition 13.7 on weights, for the map `D`. -/
def Tilts (ξ : ℝ) (D : Distribution d → LSCMetric (Space d)) (h' : Distribution d) : Prop :=
  IsLocallyRegular (D h').toExtMetric ∧ ∀ f : C(Space d, ℝ), (D (addFun h' f)).toExtMetric = weylMet (D h').toExtMetric fun x => Real.exp (ξ * f x)

omit [NeZero d] in
theorem ew_cont' (ξ : ℝ) (f : C(Space d, ℝ)) : Continuous fun x => Real.exp (ξ * f x) := ew_cont (ξ • f)

omit [NeZero d] in
theorem Tilts.regular {D : Distribution d → LSCMetric (Space d)} {h' : Distribution d} (h : Tilts ξ D h') (f : C(Space d, ℝ)) :
    IsLocallyRegular (D (addFun h' f)).toExtMetric := by
  rw [h.2]
  exact weylMet_isLocallyRegular h.1 (ew_cont' ξ f) fun _ => Real.exp_pos _

omit [NeZero d] in
/-- (A3) for one outcome. -/
theorem Tilts.weyl {D : Distribution d → LSCMetric (Space d)} {h' : Distribution d} (h : Tilts ξ D h') (f f' : C(Space d, ℝ)) (p : Space d × Space d) :
    D (addFun (addFun h' f) f') p = NonposCharge.weyl (D (addFun h' f)).toExtMetric (fun x => Real.exp (ξ * f' x)) p := by
  rw [← (h.regular f).weylMet_apply (ew_cont' ξ f') (fun _ => Real.exp_pos _) p, h.2 f, weylMet_weylMet h.1 (ew_cont' ξ f) (fun _ => Real.exp_pos _) (ew_cont' ξ f') fun _ => Real.exp_pos _,
    addFun_addFun]
  refine (congrArg (fun E : ExtMetric (Space d) => E p) (h.2 (f + f'))).trans (congrArg (fun w => weylMet (D h').toExtMetric w p) (funext fun x => ?_))
  rw [← Real.exp_add, ContinuousMap.add_apply]
  congr 1; ring

omit [NeZero d] in
/-- (A4) for one outcome. -/
theorem Tilts.covariance {D : Distribution d → LSCMetric (Space d)} {h' h'' : Distribution d} (h : Tilts ξ D h') (hs : Tilts ξ D h'') {q m : ℝ} {r : PosReal} {z : Space d}
    (e1 : affineComp (r : ℝ) z h' = HigherDimLQGMetric.addConst h'' m)
    (e2 : affMet 1 r z (D h').toExtMetric = smulMet (expPos (ξ * (m + q * Real.log r))) (D h'').toExtMetric) (f : C(Space d, ℝ)) (u v : Space d) :
    D (addFun h' f) ((r : ℝ) • u + z, (r : ℝ) • v + z) =
      D (HigherDimLQGMetric.addConst (affineComp (r : ℝ) z (addFun h' f)) (q * Real.log r)) (u, v) := by
  let g : C(Space d, ℝ) := ContinuousMap.const _ m + (f.comp (affinePt r z) + ContinuousMap.const _ (q * Real.log r))
  have e3 : HigherDimLQGMetric.addConst (affineComp (r : ℝ) z (addFun h' f)) (q * Real.log r) = addFun h'' g := by
    rw [affineComp_addFun r.2, e1, ← addFun_const, ← addFun_const, addFun_addFun, addFun_addFun]
  have e4 : affMet 1 r z (D (addFun h' f)).toExtMetric = (D (addFun h'' g)).toExtMetric := by
    have hc := ew_cont' ξ f
    rw [h.2 f, ← Sys.weyl_affMet h.1 1 r z hc fun _ => Real.exp_pos _, e2, ← Nor.weylMet_const hs.1,
      weylMet_weylMet hs.1 continuous_const (fun _ => (expPos _).2) (hc.comp (Clo12.continuous_affE r z)) fun _ => Real.exp_pos _, hs.2 g]
    refine congrArg (weylMet (D h'').toExtMetric) (funext fun x => ?_)
    change Real.exp (ξ * f (z + (r : ℝ) • x)) * Real.exp (ξ * (m + q * Real.log r)) = Real.exp (ξ * (m + (f ((r : ℝ) • x + z) + q * Real.log r)))
    rw [← Real.exp_add, add_comm z]
    congr 1; ring
  rw [e3]
  have h5 := congrArg (fun E : ExtMetric (Space d) => E (u, v)) e4
  simp only [affMet_apply, Positive.val_one, ENNReal.ofReal_one, one_mul] at h5
  rw [add_comm _ z, add_comm _ z]
  exact h5

/-- The limit in probability is `D_h`. -/
theorem converges (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Dinf : Noise d → ExtMetric (Space d)} (hD : IsLocalLimitMetric K ξ Dinf)
    {D : Distribution d → LSCMetric (Space d)} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (h : ∀ᵐ ω ∂P, ∀ p, D (S.h ω) p = S.metD ξ Dinf ω p) :
    TendstoInProb P (fun t : ℝ≥0 => S.approx ξ t) atTop fun ω => (D (S.h ω)).toEpigraph := by
  obtain ⟨Y, hY, hlim⟩ := (global_convergence hd hξ hq Dinf hD S).1
  intro U hU hdiag
  refine (hlim U hU hdiag).congr fun t => measure_congr ?_
  filter_upwards [hY, h] with ω h1 h2
  have e : Y ω = (D (S.h ω)).toEpigraph := Appendix.EpigraphFun.ext fun p => (h1 p).trans (h2 p).symm
  exact congrArg (fun y => (S.approx ξ t ω, y) ∉ U) e

end Exi13

open Exi13

variable {d : ℕ} [NeZero d]

/-- **Theorem 13.8** (`thm:exist`). -/
theorem exists_strongExpMetric (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {Dinf : Noise d → ExtMetric (Space d)} (hD : IsLocalLimitMetric K ξ Dinf) {C₃ : ℝ≥0} (A : EtaData K)
    {Φ₀ : Distribution d → LSC d} (hA : A.Good ξ Dinf C₃ Φ₀) :
    IsLimitMetric K ξ (A.map ξ) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (η : Ω → Distribution d),
      IsLGFPlusCont η P → ∀ᵐ ω ∂P, IsLocallyRegular (A.map ξ (η ω)).toExtMetric ∧
        HasContactProperty (A.map ξ (η ω)).toExtMetric := by
  obtain ⟨⟨H, -, hHS, hH⟩, hself⟩ := good_fields hd K hξ hq hD A hA
  have hT : ∀ η₀ ∈ H, Tilts ξ (A.map ξ) η₀ := fun η₀ h0 => ⟨(hH η₀ h0).1, fun f => ExtMetric.ext fun p =>
    (((hH η₀ h0).2.2 f).2.1 p).trans ((hH η₀ h0).1.weylMet_apply (ew_cont' ξ f) (fun _ => Real.exp_pos _) p).symm⟩
  have hconv : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      TendstoInProb P (fun t : ℝ≥0 => S.approx ξ t) atTop fun ω => (A.map ξ (S.h ω)).toEpigraph := fun S => converges hd hξ hq hD S (hself S)
  refine ⟨⟨⟨measurable_map hξ A, ?_, ?_, ?_, ?_, ?_⟩, hconv⟩, ?_⟩
  · intro Ω _ P _ η hη
    filter_upwards [input_ae hd (· ∈ H) hHS P η hη] with ω ⟨h', f, he, hh⟩
    rw [he]
    exact ((hT h' hh).regular f).isLength
  · intro Ω _ P _ η hη U
    obtain ⟨G, hG, hG'⟩ := exists_local hξ A hA.cutoff (Gdf13.le_seq hA.seq) U
    refine ⟨G, hG, ?_⟩
    filter_upwards [input_ae hd (· ∈ H) hHS P η hη] with ω ⟨h', f, he, hh⟩ p
    rw [hG', he]
    exact ((hH h' hh).2.2 f).2.2 U U.2 p.1 p.1.2 p.2 p.2.2
  · intro Ω _ P _ η hη
    filter_upwards [input_ae hd (· ∈ H) hHS P η hη] with ω ⟨h', f, he, hh⟩ f' x y
    rw [he]
    exact (hT h' hh).weyl f f' (x, y)
  · intro Ω _ P _ η hη r hr z
    filter_upwards [input_ae hd (fun q => q ∈ H ∧ ∃ h'' ∈ H, ∃ m : ℝ, affineComp r z q = HigherDimLQGMetric.addConst h'' m ∧
      affMet 1 ⟨r, hr⟩ z (A.map ξ q).toExtMetric = smulMet (expPos (ξ * (m + charge K ξ * Real.log r))) (A.map ξ h'').toExtMetric) (fun S => by
        obtain ⟨S', h⟩ := h_scaling hd hξ hq hconv S ⟨r, hr⟩ z
        filter_upwards [hHS S, hHS S', h] with ω h1 h2 ⟨m, h3, h4⟩
        exact ⟨h1, _, h2, m, h3, h4⟩) P η hη] with ω ⟨h', f, he, hh, h'', hh'', m, e1, e2⟩ u v
    rw [he]
    exact (hT h' hh).covariance (hT h'' hh'') (r := ⟨r, hr⟩) e1 e2 f u v
  · intro Ω _ P _ η hη U hU z₁ z₂ r₁ r₂ h₁ h₂ hs₁ hs₂ _
    filter_upwards [input_ae hd (fun q => q ∈ H ∧ IsBallFinite (A.map ξ q).toExtMetric) (fun S => by
        filter_upwards [hHS S, hself S, S16Lnk.Dinf_of_labels (Pr := IsBallFinite) (fun L κ f D _ hD hg => ballFinite_of_labels hd hξ hD hg) hd hξ hq hD S] with ω k1 k2 k3
        refine ⟨k1, ?_⟩
        rw [show (A.map ξ (S.h ω)).toExtMetric = S.metD ξ Dinf ω from ExtMetric.ext k2]
        exact k3.weyl hd (hD.regular _) (ew_cont' ξ (S.G ω)) fun _ => Real.exp_pos _) P η hη] with ω ⟨h', f, he, hh, hb⟩
    obtain ⟨ϱ₁, hϱ₁, k1⟩ := exists_obox_sub (d := d) h₁
    obtain ⟨ϱ₂, hϱ₂, k2⟩ := exists_obox_sub (d := d) h₂
    have hb' := hb.weyl hd (hT h' hh).1 (ew_cont' ξ f) fun _ => Real.exp_pos _
    rw [← (hT h' hh).2 f] at hb'
    obtain ⟨x, hx, y, hy, hlt⟩ := hb' U U.2 hU z₁ (hs₁ (Metric.mem_closedBall_self h₁.le)) z₂ (hs₂ (Metric.mem_closedBall_self h₂.le)) (min ϱ₁ ϱ₂) (lt_min hϱ₁ hϱ₂)
    rw [he]
    refine lt_of_le_of_lt ((iInf₂_le x ?_).trans (iInf₂_le y ?_)) hlt
    · exact Metric.mem_closedBall.2 (k1 z₁ x fun i => (hx i).trans_le (min_le_left _ _)).le
    · exact Metric.mem_closedBall.2 (k2 z₂ y fun i => (hy i).trans_le (min_le_right _ _)).le
  · intro Ω _ P _ η hη
    filter_upwards [input_ae hd (· ∈ H) hHS P η hη] with ω ⟨h', f, he, hh⟩
    rw [he]
    refine ⟨(hT h' hh).regular f, ?_⟩
    rw [(hT h' hh).2 f]
    exact (contact_property (K := K) hd hξ hq).2.1 _ (hH h' hh).1 (hH h' hh).2.1 _ (ew_cont' ξ f) fun _ => Real.exp_pos _

end NonposCharge.Proofs
