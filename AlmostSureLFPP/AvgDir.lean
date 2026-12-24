import AlmostSureLFPP.AvgPr
import AlmostSureLFPP.AcvMain
import AlmostSureLFPP.LczArm
import AlmostSureLFPP.ShlMain
import AlmostSureLFPP.DirDense
import AlmostSureLFPP.EvnCut
import NonposCharge.Proofs.S15Sca

/-!
# Step C9, fourth part: all directions, and convergence of the metrics

`ae_epi`: if the rows of a sequence of members and depths tend to a law under which `E = c·D`, then along a subsequence, almost surely `e^{ψ u_j}·T_k → c·e^{ψ u_j}·D(h)` in the lsc topology for all `j`, `u_j` given bounded functions.
Proof: `base` for the setups of the shifted noises `W + v_i`, where `T v_i` is dense; one diagonal sequence; the coarse field of the sample is approximated by one of these directions (`loc_of_dirs`); then `S_∞` for `D` (B11) and `Acv.lower`, `Acv.recovery`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF addFun ofCont)
open scoped ENNReal NNReal RealInnerProductSpace

namespace AlmostSureLFPP.Avg
open Lcz (W)
variable {d : ℕ}

theorem smul_W (c : PosReal) (ψ : ℝ) (E : ExtMetric (Space d)) (g : C(Space d, ℝ)) : W ψ (smulMet c E) g = smulMet c (W ψ E g) := Nor.weylMet_smulMet c E _

theorem nfld_add (ψ a : ℝ) (φ g : C(Space d, ℝ)) : nfld ψ a (φ + g) = nfld ψ a φ + g := by rw [nfld, nfld]; abel

/-- `S_∞` under bounded weights and multiples -/
theorem sInf_smul_W {ψ : ℝ} (hψ : 0 < ψ) {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) (h : SInf E) (c : PosReal) {g : C(Space d, ℝ)} {B : ℝ} (hg : ∀ x, |g x| ≤ B) : SInf (smulMet c (W ψ E g)) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨_, hC.mono fun j hj => contact_smul.2 (Lcz.contact_W hψ hE hg (le_max_right C 0) (hj.mono (le_max_left _ _)))⟩

/-- the comparison of all curves gives convergence -/
theorem epi_of_loc {ψ : ℝ} {D : LSCMetric (Space d)} (hD : IsLocallyRegular D.toExtMetric) (hS : SInf D.toExtMetric) {φ : ℕ → C(Space d, ℝ)} (H : Acv.Loc ψ D φ) : Assembly.EpiConverges (fun k p => lfppDist ψ (φ k) p) D := by
  have hc := Cpt.eucCont hD
  refine ⟨fun z x hz => ?_, fun x => ?_⟩
  · exact Acv.lower Jon.main_a hc hS H ((continuous_fst.tendsto _).comp hz) ((continuous_snd.tendsto _).comp hz)
  · obtain ⟨xs, ys, h1, h2, h3⟩ := Acv.recovery Jon.main_a hD.isLength hc hS H x.1 x.2
    exact ⟨fun k => (xs k, ys k), h1.prodMk_nhds h2, h3⟩

variable [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- the cutoffs of the row of the shifted noise, for small cutoffs -/
theorem finF_sh (S : Setup K P) (v : TestNoise d) (hv : ∀ p : ℝ × Space d, 1 ≤ p.1 → v.toFun p = 0) {P' : Measure Ω} (hac : P' ≪ P) (hW : IsWhiteNoise P' fun u ω => S.W u ω + ⟪v.toL2, u⟫) : ∃ t₀ : ℝ, ∀ t : ℝ≥0, t₀ ≤ t → ∀ (θ : Bool) (o : Option (Mollifier d)) (ω : Ω),
    finF (Dir.sh S v hv hac hW) θ o t ω = finF S θ o t ω + cutF o (dep t) (shiftC v K) := by
  obtain ⟨t₀, ht₀⟩ := v.exists_scale
  refine ⟨t₀, fun t ht θ o ω => ?_⟩
  have h1 : (Dir.sh S v hv hac hW).sharp t ω = S.sharp t ω + shiftC v K := by
    rw [Dir.sh_sharp, Dir.TS_eq v K t fun p hp => ht₀ p (hp.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ht)))]
  match θ, o with
  | false, none => exact h1
  | true, none => exact h1
  | false, some κ =>
    change mollifiedField κ (dep t) (ofCont ((Dir.sh S v hv hac hW).sharp t ω)) = _
    rw [h1, HigherDimLQGMetric.ofCont_add]
    exact Rwl.mollifiedField_add _ _ _ _
  | true, some κ => exact Rwl.mollifiedField_add _ _ _ _

omit [NeZero d] in
theorem cutF_unif {f : C(Space d, ℝ)} (hc : HasCompactSupport f) {o : ℕ → Option (Mollifier d)} {ε : ℕ → Scale} {r : ℕ → ℝ} (h0 : ∀ k, 0 ≤ r k) (ho : ∀ k, Evn.Sp (o k) (r k)) (hr : Tendsto (fun k => r k * (ε k).1) atTop (𝓝 0)) (hε : Tendsto (fun k => (ε k).1) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ k in atTop, ∀ x, |cutF (o k) (ε k) f x - f x| ≤ η := by
  obtain ⟨δ, hδ, h⟩ := Dir.exists_rate hc hη
  have h1 := hε.add hr
  rw [add_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hδ)] with k hk x
  rcases e : o k with _ | κ
  · change |f x - f x| ≤ η
    rw [sub_self, abs_zero]; exact hη.le
  · exact h κ (r k) (h0 k) (ho k κ e) (ε k) (by rw [mul_add, mul_one, mul_comm _ (r k)]; exact hk.le) x

theorem ae_epi (S : Setup K P) [IsProbabilityMeasure P] (hd : 3 ≤ d) (hS : HasJointSharpField S) {ψ q : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hch : IsCh d ψ q) (hD : IsLQGMetric ψ q D) {θ : Bool} {o : ℕ → Option (Mollifier d)} {a : ℕ → ℝ} {t : ℕ → ℝ≥0} {r : ℕ → ℝ}
    (h0 : ∀ k, 0 ≤ r k) (hA : ∀ k, (wld S hd hS θ).Adm (o k) (r k)) (ht : Tendsto t atTop atTop) (hr : Tendsto (fun k => r k * (dep (t k)).1) atTop (𝓝 0))
    {ν : NoiseLaw d (FamLSC d × FamLSC d)} (hlim : Tendsto (fun k => S.lawWith (pr S θ ψ D (o k) (a k) (t k))) atTop (𝓝 ν)) {c : PosReal} (hν : Mult c ν) {u : ℕ → C(Space d, ℝ)} (hu : ∀ j, ∃ B, ∀ x, |u j x| ≤ B) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂P, ∀ j, Assembly.EpiConverges (fun k p => lfppDist ψ (nfld ψ (a (s k)) ((wld S hd hS θ).cut (o (s k)) (dep (t (s k))) ω) + u j) p) fun p => ENNReal.ofReal c * expWeight ψ (u j) (D ((wld S hd hS θ).h ω)) p := by
  obtain ⟨f, hf, hdir⟩ := (Dir.dns_tnm K).exists_seq
  choose hc v hv hfv using hf
  have hfi : ∀ i, f i = shiftC (v i) K := fun i => ContinuousMap.ext (hfv i)
  choose Q hQ1 hQ2 hQ3 hQ4 using fun i => Dir.exists_noise_shift S (v i)
  let S' : ∀ i, Setup K (Q i) := fun i => Dir.sh S (v i) (hv i) (hQ2 i) (hQ4 i)
  let e := (Denumerable.eqv (ℕ × ℕ × ℕ × ℕ)).symm
  obtain ⟨s, hs, h1⟩ := exists_ae_seq (P := P) (Q := fun j => Q (e j).1) (fun j => hQ3 _)
    (E := fun j k => {ω | ¬ Cp (pathMet ψ (nfld ψ (a k) (finF (S' (e j).1) θ (o k) (t k) ω))) (smulMet c ((S' (e j).1).barMet D ω)) (e j).2.1 (e j).2.2.1 (e j).2.2.2})
    fun j => base S hd hψ hD hlim hν (S' (e j).1) _ _ _
  refine ⟨s, hs, ?_⟩
  have hst := ht.comp hs.tendsto_atTop
  have hε : Tendsto (fun k => (dep (t (s k))).1) atTop (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp (NNReal.tendsto_coe_atTop.2 hst))
  have hrs : Tendsto (fun k => r (s k) * (dep (t (s k))).1) atTop (𝓝 0) := hr.comp hs.tendsto_atTop
  have hSp : ∀ k, Evn.Sp (o (s k)) (r (s k)) := fun k => Evn.sp_of (hA _)
  have hstrong := Rwl.strong_of hd hD
  filter_upwards [h1, ae_weylMet hd hψ hstrong S, ae_isLocallyRegular_barMet hd hψ hstrong S, Shl.main_ch d (by omega) ψ q D hch hD P _ (S.isNormalizedLGF_h hd)] with ω h2 h3 h4 h5 j
  have h2' : ∀ x : ℕ × ℕ × ℕ × ℕ, ∀ᶠ k in atTop, Cp (pathMet ψ (nfld ψ (a (s k)) (finF (S' x.1) θ (o (s k)) (t (s k)) ω))) (smulMet c ((S' x.1).barMet D ω)) x.2.1 x.2.2.1 x.2.2.2 := fun x => by
    obtain ⟨j, rfl⟩ := e.surjective x
    exact (h2 j).mono fun k hk => not_not.1 hk
  have hcB := Nor.isLocallyRegular_smulMet h4 c
  have hG : Tendsto (fun k => cutF (o (s k)) (dep (t (s k))) (S.G ω)) atTop (𝓝 (S.G ω)) := Rwl.cutF_tendsto (fun k => hSp k) hrs tendsto_const_nhds
  have hloc := loc_of_dirs hψ hcB (φ := fun k => nfld ψ (a (s k)) (finF S θ (o (s k)) (t (s k)) ω)) hG hdir (F := fun i k => cutF (o (s k)) (dep (t (s k))) (f i))
    (fun i η hη => cutF_unif (hc i) (fun k => h0 _) hSp hrs hε hη) (fun i N m n => by
      obtain ⟨t₀, ht₀⟩ := finF_sh S (v i) (hv i) (hQ2 i) (hQ4 i)
      have h6 := h2' (i, N, m, n)
      filter_upwards [h6, (NNReal.tendsto_coe_atTop.2 hst).eventually_ge_atTop t₀] with k h7 h8
      have e1 : finF (S' i) θ (o (s k)) (t (s k)) ω = finF S θ (o (s k)) (t (s k)) ω + cutF (o (s k)) (dep (t (s k))) (f i) := by rw [hfi]; exact ht₀ _ h8 θ _ ω
      have e2 : (S' i).barMet D ω = W ψ (S.barMet D ω) (f i) := by rw [hfi]; exact h3 (shiftC (v i) K)
      rw [e1, e2, nfld_add, ← smul_W] at h7
      exact h7)
  -- the limit metric
  have hh : (wld S hd hS θ).h ω = addFun (S.Hfine ω) (S.G ω) := by cases θ <;> rfl
  have hMr : IsLocallyRegular (D ((wld S hd hS θ).h ω)).toExtMetric := by rw [hh, h3]; exact Lcz.W_reg h4 _
  have hM : ∀ g : C(Space d, ℝ), (D (addFun (S.Hfine ω) (S.G ω + g))).toExtMetric = W ψ (D ((wld S hd hS θ).h ω)).toExtMetric g := fun g => by
    rw [hh, h3, h3]; exact (Lcz.W_W h4 _ _).symm
  have h5' : SInf (D ((wld S hd hS θ).h ω)).toExtMetric := by rw [hh]; exact h5
  obtain ⟨B, hB⟩ := hu j
  have hD' : (smulLSCMet c (D (addFun (S.Hfine ω) (S.G ω + u j)))).toExtMetric = smulMet c (W ψ (D ((wld S hd hS θ).h ω)).toExtMetric (u j)) := by rw [smulLSCMet_toExtMetric, hM]
  have key := epi_of_loc (ψ := ψ) (D := smulLSCMet c (D (addFun (S.Hfine ω) (S.G ω + u j)))) (φ := fun k => nfld ψ (a (s k)) ((wld S hd hS θ).cut (o (s k)) (dep (t (s k))) ω) + u j)
    (by rw [hD']; exact Nor.isLocallyRegular_smulMet (Lcz.W_reg hMr _) c) (by rw [hD']; exact sInf_smul_W hψ hMr h5' c hB) fun R M ρ hρ => by
      filter_upwards [hloc (u j) R M hρ] with k hk
      have e3 : (smulLSCMet c (D (addFun (S.Hfine ω) (S.G ω + u j)))).toExtMetric = W ψ (smulMet c (S.barMet D ω)) (S.G ω + u j) := by rw [smulLSCMet_toExtMetric, smul_W, h3]; rfl
      rw [e3, Rwl.cut_eq S hd hS (hA (s k)), nfld_add]
      exact hk
  have e4 : (smulLSCMet c (D (addFun (S.Hfine ω) (S.G ω + u j))) : Space d × Space d → ℝ≥0∞) = fun p => ENNReal.ofReal c * expWeight ψ (u j) (D ((wld S hd hS θ).h ω)) p := funext fun p => by
    rw [← Lcz.W_apply _ hMr]
    change (smulLSCMet c (D (addFun (S.Hfine ω) (S.G ω + u j)))).toExtMetric p = _
    rw [hD']; exact smulMet_apply c _ p.1 p.2
  rwa [e4] at key

end AlmostSureLFPP.Avg
