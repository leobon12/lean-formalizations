import NonposCharge.Proofs.S13GdfA
import NonposCharge.Proofs.S08Smo

/-!
# Proposition 13.7 (`prop:goodfields`): good fields

`IsGoodField A ξ Φ₀ η₀`: the deterministic conditions on `η₀`. They hold almost surely for `h` (`ae_isGoodField`), and imply all assertions for `η₀ + f` (`map_addFun`). The set of these `η₀` is not known to be Borel; Lemma 16.1 moves it
to the law of `h`, and there it contains a Borel set of full measure.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs
namespace Gdf13
open S10Loc S10Lim Glo12 Hme13

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- The fields `w n` stand for `Ψ_{t_n}*η₀ - S_nη₀`; this avoids the convolution of `Ψ_{t_n}` with a general distribution. -/
def IsGoodField (A : EtaData K) (ξ : ℝ) (Φ₀ : Distribution d → LSC d) (η₀ : Distribution d) : Prop :=
  ∃ D : ExtMetric (Space d), IsLocallyRegular D ∧ HasContactProperty D ∧ (∀ p, D p = Φ₀ η₀ p) ∧
    (∀ f : C(Space d, ℝ), TendstoLocallyUniformly (fun n => ⇑(smoothC (A.Ψ.cut A.θ (A.t n)) (ofCont f))) f atTop) ∧
    ∃ w : ℕ → C(Space d, ℝ), TendstoLocallyUniformly (fun n => ⇑(w n)) (fun _ => (0 : ℝ)) atTop ∧
      TendstoSandwich ξ (fun n => smulMet (A.c n) (pathMet ξ (smoothC (A.Ψ.cut A.θ (A.t n)) η₀ + w n + A.e n))) D

theorem le_seq {Dinf : Noise d → ExtMetric (Space d)} {C₃ : ℝ≥0} {t : ℕ → ℝ≥0} (ht : IsGoodSeq K ξ Dinf C₃ t) (n : ℕ) : (n : ℝ≥0) ≤ t n := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine le_trans ?_ (ht.gap n)
    push_cast
    exact add_le_add (ih.trans le_self_add) le_rfl

theorem ae_isGoodField (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Dinf : Noise d → ExtMetric (Space d)} (hD : IsLocalLimitMetric K ξ Dinf) {C₃ : ℝ≥0}
    (A : EtaData K) {Φ₀ : Distribution d → LSC d} (hA : A.Good ξ Dinf C₃ Φ₀) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    ∀ᵐ ω ∂P, IsGoodField A ξ Φ₀ (S.h ω) := by
  obtain ⟨-, hres, -⟩ := residual_projection hd K
  obtain ⟨Y, hY⟩ := (hres A.Ψ S).1
  obtain ⟨hs1, hs2⟩ := local_smoothing hd K A.Ψ hA.cutoff (le_seq hA.seq)
  obtain ⟨h1, h2, -⟩ := contact_property (K := K) hd hξ hq
  have hc : ∀ n, (toPos (S.a ξ (A.t n)))⁻¹ = A.c n := fun n => Subtype.ext (by
    rw [hA.norm S n]
    change ((toPos (S.a ξ (A.t n)) : PosReal) : ℝ)⁻¹ = _
    rw [coe_toPos (S.a_pos hξ _)])
  filter_upwards [h1 Dinf hD S, hA.data.ae_eq S, hs2 S Y hY, hA.data.ae_tendsto A.Ψ S Y hY] with ω h3 h4 h5 h6
  refine ⟨S.metD ξ Dinf ω, weyl_Dinf_regular hD S (S.G ω) ω, h2 _ (hD.regular _) h3 _ (ew_cont (ξ • S.G ω)) (ew_pos (ξ • S.G ω)), h4, hs1,
    fun n => Y (A.t n) ω - smoothC (A.Ψ.cut A.θ (A.t n)) (S.h ω), ?_, ?_⟩
  · refine Metric.tendstoLocallyUniformly_iff.2 fun ε hε x => ?_
    obtain ⟨U, hU, h7⟩ := Metric.tendstoLocallyUniformly_iff.1 h5 ε hε x
    refine ⟨U, hU, h7.mono fun n hn y hy => ?_⟩
    have h8 := hn y hy
    rw [Real.dist_eq, zero_sub, abs_neg] at h8 ⊢
    rw [ContinuousMap.sub_apply, abs_sub_comm] at h8
    exact h8
  · simp only [add_sub_cancel, ← hc]
    exact h6

/-- `D_η = E` if the limit points of `(d_n^F[η])_F` are in `𝒦(E)`, for locally regular lsc `E`. -/
theorem map_eq (A : EtaData K) {η : Distribution d} {E : ExtMetric (Space d)} (hE : IsLocallyRegular E)
    (hl : LowerSemicontinuous fun p : Space d × Space d => E p) (h : ∀ M : FamLSC d, MapClusterPt M atTop (A.fam ξ η) → M ∈ sandwichSet E) :
    (A.map ξ η).toExtMetric = E := by
  have h1 : (dSharp (lowerLim (A.fam ξ η)) : Space d × Space d → ℝ≥0∞) = E.dist := funext fun p => dSharp_of_mem hE hl (sandwich_lowerLim h) p
  refine ExtMetric.ext fun p => ?_
  exact (A.map_apply ξ η (h1 ▸ E.isExtMetric) p).trans (congrFun h1 p)

/-- All assertions for `η₀ + f`, in terms of `D = Φ₀(η₀)`. -/
theorem map_addFun (hd : 3 ≤ d) (hξ : 0 < ξ) (A : EtaData K) {η₀ : Distribution d} {D : ExtMetric (Space d)} (hD : IsLocallyRegular D)
    (hc : HasContactProperty D) (hs : ∀ f : C(Space d, ℝ), TendstoLocallyUniformly (fun n => ⇑(smoothC (A.Ψ.cut A.θ (A.t n)) (ofCont f))) f atTop)
    {w : ℕ → C(Space d, ℝ)} (hw : TendstoLocallyUniformly (fun n => ⇑(w n)) (fun _ => (0 : ℝ)) atTop)
    (hlim : TendstoSandwich ξ (fun n => smulMet (A.c n) (pathMet ξ (smoothC (A.Ψ.cut A.θ (A.t n)) η₀ + w n + A.e n))) D) (f : C(Space d, ℝ)) :
    (∀ M : FamLSC d, MapClusterPt M atTop (A.fam ξ (addFun η₀ f)) → M ∈ sandwichSet (tiltMet ξ f D)) ∧
      (A.map ξ (addFun η₀ f)).toExtMetric = tiltMet ξ f D := by
  have hreg : IsLocallyRegular (tiltMet ξ f D) := weylMet_isLocallyRegular hD (ew_cont (ξ • f)) (ew_pos (ξ • f))
  have hv : TendstoLocallyUniformly (fun n => ⇑((smoothC (A.Ψ.cut A.θ (A.t n)) (addFun η₀ f) + A.e n) -
      (smoothC (A.Ψ.cut A.θ (A.t n)) η₀ + w n + A.e n))) f atTop := by
    refine Metric.tendstoLocallyUniformly_iff.2 fun ε hε x => ?_
    obtain ⟨U, hU, h1⟩ := Metric.tendstoLocallyUniformly_iff.1 (hs f) (ε / 2) (half_pos hε) x
    obtain ⟨V, hV, h2⟩ := Metric.tendstoLocallyUniformly_iff.1 hw (ε / 2) (half_pos hε) x
    refine ⟨U ∩ V, inter_mem hU hV, (h1.and h2).mono fun n hn y hy => ?_⟩
    have h3 := hn.1 y hy.1
    have h4 := hn.2 y hy.2
    have e : smoothC (A.Ψ.cut A.θ (A.t n)) (addFun η₀ f) y = smoothC (A.Ψ.cut A.θ (A.t n)) η₀ y + smoothC (A.Ψ.cut A.θ (A.t n)) (ofCont f) y := rfl
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, Real.dist_eq, e] at h3 h4 ⊢
    rw [abs_lt] at h3 h4 ⊢
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have hM : ∀ M : FamLSC d, MapClusterPt M atTop (A.fam ξ (addFun η₀ f)) → M ∈ sandwichSet (tiltMet ξ f D) := fun M h => limit_mem hξ.le hD hlim hv h
  refine ⟨hM, map_eq A hreg ?_ hM⟩
  exact Con12.lsc_of_contact hreg (Con12.weyl_contact hd hD hc (ew_cont (ξ • f)) (ew_pos (ξ • f)))

omit [NeZero d] in
theorem addFun_zero' (η : Distribution d) : addFun η 0 = η := by
  ext φ
  rw [addFun_apply]
  simp

/-- `D_{η₀} = Φ₀(η₀)`. -/
theorem map_self (hd : 3 ≤ d) (hξ : 0 < ξ) (A : EtaData K) {η₀ : Distribution d} {D : ExtMetric (Space d)} (hD : IsLocallyRegular D)
    (hc : HasContactProperty D) (hs : ∀ f : C(Space d, ℝ), TendstoLocallyUniformly (fun n => ⇑(smoothC (A.Ψ.cut A.θ (A.t n)) (ofCont f))) f atTop)
    {w : ℕ → C(Space d, ℝ)} (hw : TendstoLocallyUniformly (fun n => ⇑(w n)) (fun _ => (0 : ℝ)) atTop)
    (hlim : TendstoSandwich ξ (fun n => smulMet (A.c n) (pathMet ξ (smoothC (A.Ψ.cut A.θ (A.t n)) η₀ + w n + A.e n))) D) :
    (A.map ξ η₀).toExtMetric = D := by
  have h := (map_addFun hd hξ A hD hc hs hw hlim 0).2
  rw [addFun_zero'] at h
  rw [h]
  have e : tiltMet ξ (0 : C(Space d, ℝ)) D = weylMet D fun _ => ((1 : PosReal) : ℝ) := congrArg (weylMet D) (funext fun x => by simp)
  rw [e, Nor.weylMet_const hD, Nor.smulMet_one]

end Gdf13

open Gdf13 Hme13

variable {d : ℕ} [NeZero d]

/-- **Proposition 13.7** (`prop:goodfields`). -/
theorem good_fields (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {Dinf : Noise d → ExtMetric (Space d)} (hD : IsLocalLimitMetric K ξ Dinf) {C₃ : ℝ≥0} (A : EtaData K)
    {Φ₀ : Distribution d → LSC d} (hA : A.Good ξ Dinf C₃ Φ₀) :
    (∃ H : Set (Distribution d), MeasurableSet H ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, S.h ω ∈ H) ∧
      ∀ η₀ ∈ H, IsLocallyRegular (A.map ξ η₀).toExtMetric ∧ HasContactProperty (A.map ξ η₀).toExtMetric ∧
        ∀ f : C(Space d, ℝ),
          (∀ M : FamLSC d, MapClusterPt M atTop (A.fam ξ (addFun η₀ f)) →
            M ∈ sandwichSet (weylMet (A.map ξ η₀).toExtMetric fun x => Real.exp (ξ * f x))) ∧
          (∀ p, A.map ξ (addFun η₀ f) p = weyl (A.map ξ η₀).toExtMetric (fun x => Real.exp (ξ * f x)) p) ∧
          ∀ U : Set (Space d), IsOpen U → ∀ x ∈ U, ∀ y ∈ U, intDist (A.map ξ (addFun η₀ f)).toExtMetric U x y =
            ⨅ (F : Polycube d) (_ : (F : Set (Space d)) ⊆ U) (h₁ : x ∈ F.1) (h₂ : y ∈ F.1),
              lowerLim (A.fam ξ (addFun η₀ f)) F (⟨x, h₁⟩, ⟨y, h₂⟩)) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      ∀ᵐ ω ∂P, ∀ p, A.map ξ (S.h ω) p = S.metD ξ Dinf ω p := by
  refine ⟨?_, fun {Ω _ P} S => ?_⟩
  · obtain ⟨Ω₁, _, P₁, ⟨S₁⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
    let S₀ : Setup K (S10Lim.noiseLaw S₁) := S10Can.setup₀ S₁
    have hW : S₀.W = fun v w => w v := S10Can.setup₀_W S₁
    have hh : Measurable S₀.h := (S₀.isNormalizedLGF_h hd).1.measurable
    have h1 : ∀ᵐ q ∂((S10Lim.noiseLaw S₁).map S₀.h), q ∈ {q | IsGoodField A ξ Φ₀ q} :=
      ae_law_of_ae hd S₀ hW (ae_isGoodField hd hξ hq hD A hA S₀)
    obtain ⟨B, hB, hBm, hB0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
    refine ⟨Bᶜ, hBm.compl, fun {Ω _ P} S => ?_, fun η₀ hη => ?_⟩
    · have h2 : ∀ᵐ w ∂(P.map fun ω v => S.W v ω), S₀.h w ∈ Bᶜ := by
        rw [map_noise_eq S₀ hW S]
        exact ae_of_ae_map hh.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hB0)
      have hT := S10Lim.measurable_noise S
      filter_upwards [ae_of_ae_map hT.aemeasurable h2, ae_transfer hT S S₀ (map_noise_eq S₀ hW S) fun f ω => by rw [hW]] with ω h3 h4
      rw [← h4.2]; exact h3
    · obtain ⟨D, hr, hc, -, hs, w, hw, hlim⟩ : IsGoodField A ξ Φ₀ η₀ := not_not.1 fun h => hη (hB h)
      have e := map_self hd hξ A hr hc hs hw hlim
      rw [e]
      refine ⟨hr, hc, fun f => ?_⟩
      obtain ⟨h2, h3⟩ := map_addFun hd hξ A hr hc hs hw hlim f
      have hcont : Continuous fun x => Real.exp (ξ * f x) := S10Loc.ew_cont (ξ • f)
      refine ⟨h2, fun p => ?_, fun U hU x _ y _ => ?_⟩
      · rw [← hr.weylMet_apply hcont (fun _ => Real.exp_pos _) p]
        exact congrArg (fun E : ExtMetric (Space d) => E p) h3
      · rw [h3]
        exact (sandwich_iInf (weylMet_isLocallyRegular hr hcont fun _ => Real.exp_pos _) (sandwich_lowerLim h2) hU x y).symm
  · filter_upwards [ae_isGoodField hd hξ hq hD A hA S, hA.data.ae_eq S] with ω h1 h2 p
    obtain ⟨D, hr, hc, h3, hs, w, hw, hlim⟩ := h1
    rw [h2 p, ← h3 p]
    exact congrArg (fun E : ExtMetric (Space d) => E p) (map_self hd hξ A hr hc hs hw hlim)

end NonposCharge.Proofs
