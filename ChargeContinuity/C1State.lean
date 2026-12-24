import ChargeContinuity.SkelC
import ChargeContinuity.A2Field
import StrongConfluence.GbdTail

/-!
# `StC1`, part 1: the noise as a random state (`StC1n`)

* `stX_eq`: the state `(X, (H_j)_j)` is a fixed measurable function of the family `Noi.all` of all fields; so its law, also jointly with the coordinates `ξ_i = W(e_i)`, is the same for every noise (`map_xi_stX_eq`, `map_stX_eq`).
* `measurable_shSt2`: `(v,x) ↦ shSt v x` is jointly measurable; `map_shSt`: every `shSt v` preserves the law.
* `measurable_noise`: the state is a function of the (completed) noise.
* `map_split_st`: the split of the noise, by the white noise `Mean.W2` with prescribed coordinates.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence NonposCharge
open NonposCharge.Proofs.Mean (Fld lev kf sh bk xi Vb W2)
open HigherDimLQGMetric (affineComp ofCont testAffinePull measurable_distOn_iff measurable_distOn_apply)
open HigherDimLFPP (IsWhiteNoise)
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped Distributions ENNReal NNReal RealInnerProductSpace

namespace ChargeContinuity.C1

variable {d : ℕ}

/-! ### Adding a continuous field to the state -/

theorem kf_smul (K : NoiseKernel d) (c : ℝ) (v : WhiteNoiseIndex d) : kf K (c • v) = c • kf K v := by
  funext j; ext x; exact real_inner_smul_left v _ c

theorem kf_neg (K : NoiseKernel d) (v : WhiteNoiseIndex d) : kf K (-v) = -kf K v := by
  funext j; ext x; exact inner_neg_left v _

theorem kf_zero (K : NoiseKernel d) : kf K 0 = 0 := by
  funext j; ext x; exact (inner_zero_left (bandKer K 0 (j : ℝ) x) : ⟪(0 : WhiteNoiseIndex d), bandKer K 0 (j : ℝ) x⟫ = 0)

/-- `shift by v, then by v'` = `shift by v + v'` -/
theorem addSt_addSt (K : NoiseKernel d) (v v' : WhiteNoiseIndex d) (L : ℕ) (x : St d) : addSt K v' L (addSt K v L x) = addSt K (v + v') L x := by
  have h : kf K (v + v') = kf K v + kf K v' := NonposCharge.Proofs.Mean.kf_add K v v'
  refine Prod.ext ?_ ?_
  · change x.1 + ofCont (kf K v L) + ofCont (kf K v' L) = x.1 + ofCont (kf K (v + v') L)
    rw [h, Pi.add_apply, HigherDimLQGMetric.ofCont_add, add_assoc]
  · change x.2 + kf K v + kf K v' = x.2 + kf K (v + v')
    rw [h, add_assoc]

theorem addSt_zero (K : NoiseKernel d) (L : ℕ) (x : St d) : addSt K 0 L x = x := by
  refine Prod.ext ?_ ?_
  · change x.1 + ofCont (kf K 0 L) = x.1
    rw [kf_zero, Pi.zero_apply, HigherDimLQGMetric.ofCont_zero, add_zero]
  · change x.2 + kf K 0 = x.2
    rw [kf_zero, add_zero]

theorem measurable_addSt_Vb (K : NoiseKernel d) {N : ℕ} (e : Fin N → WhiteNoiseIndex d) (L : ℕ) : Measurable fun p : GSpace N × St d => addSt K (Vb e p.1) L p.2 := by
  have hc : Continuous fun x : GSpace N => kf K (Vb e x) := (NonposCharge.Proofs.Mean.continuous_kf K).comp (Vb e).continuous
  have h1 : Measurable fun p : GSpace N × St d => kf K (Vb e p.1) L := (((continuous_apply L).comp hc).measurable).comp measurable_fst
  have h2 : Measurable fun p : GSpace N × St d => p.2.1 + ofCont (kf K (Vb e p.1) L) := measurable_snd.fst.add (HigherDimLQGMetric.Measurable.ofCont h1)
  exact h2.prodMk ((NonposCharge.Proofs.Mean.measurable_addV e).comp (measurable_fst.prodMk measurable_snd.snd))

/-! ### Joint measurability of the translations -/

/-- `v ↦ ⟨g(· + v), φ⟩` is continuous. (`A2.continuous_pair_tst`, for every test function.) -/
theorem continuous_transl (φ : Test d) (g : Distribution d) : Continuous fun y : Space d => affineComp 1 y g φ := by
  have h0 : ∀ y, affineComp 1 y g φ = g (testAffinePull 1 y φ) := fun y => HigherDimLQGMetric.affineComp_one_apply y g φ
  simp only [h0]
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  let φ₀ : Test d := testAffinePull 1 y₀ φ
  obtain ⟨R, -, hR⟩ := Gbd.exists_supp φ₀
  have h1 : Continuous fun y : Space d => g (testAffinePull 1 (HigherDimLQGMetric.l2b_unitProj (y - y₀)) φ₀) :=
    g.continuous.comp ((HigherDimLQGMetric.l2b_continuous_projected_translate φ₀ R hR).comp (continuous_id.sub continuous_const))
  refine h1.continuousAt.congr ?_
  filter_upwards [Metric.closedBall_mem_nhds y₀ one_pos] with y hy
  have h2 : ‖y - y₀‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
  rw [HigherDimLQGMetric.l2b_unitProj_eq_self h2]
  congr 1
  ext x
  rw [HigherDimLQGMetric.testAffinePull_one_apply, HigherDimLQGMetric.testAffinePull_one_apply]
  rw [HigherDimLQGMetric.testAffinePull_one_apply]
  congr 1; abel

theorem measurable_shSt2 : Measurable fun p : Space d × St d => shSt p.1 p.2 := by
  have h1 : Measurable fun p : Space d × Distr d => affineComp 1 p.1 p.2 := measurable_distOn_iff.2 fun φ =>
    measurable_uncurry_of_continuous_of_measurable (u := fun (y : Space d) (g : Distr d) => affineComp 1 y g φ) (fun g => continuous_transl φ g)
      fun y => (measurable_distOn_apply φ).comp (HigherDimLQGMetric.measurable_affineComp 1 y)
  have h2 : Measurable fun p : Space d × St d => affineComp 1 p.1 p.2.1 := h1.comp (measurable_fst.prodMk measurable_snd.fst)
  have h3 : Measurable fun p : Space d × Fld d => sh p.1 p.2 := NonposCharge.Proofs.Mean.continuous_sh.measurable
  exact h2.prodMk (h3.comp (measurable_fst.prodMk measurable_snd.snd))

theorem measurable_shSt (v : Space d) : Measurable (shSt v : St d → St d) := measurable_shSt2.comp (measurable_const.prodMk measurable_id)

/-! ### The state as a function of all fields -/

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- the state, read off from all fields -/
def ofAll (p : Noi.All d) : St d := (p.2.2.2 ⟨1, one_pos⟩, fun j => p.2.2.1 ⟨2⁻¹ ^ j, by positivity⟩ - p.2.2.1 ⟨1, one_pos⟩)

omit [NeZero d] in
theorem measurable_ofAll : Measurable (ofAll (d := d)) := by
  have h1 : ∀ r : Scale, Measurable fun p : Noi.All d => p.2.2.1 r := fun r => (measurable_pi_apply r).comp measurable_snd.snd.fst
  exact ((measurable_pi_apply (⟨1, one_pos⟩ : Scale)).comp measurable_snd.snd.snd).prodMk (measurable_pi_iff.2 fun j => (h1 _).sub (h1 _))

theorem stX_eq (S : Setup K P) (ω : Ω) : stX S ω = ofAll (Noi.all S ω) := by
  refine Prod.ext (Noi.X_one S ω).symm (funext fun j => ContinuousMap.ext fun x => ?_)
  change S.bandC 0 j ω x = Noi.H S (2⁻¹ ^ j) ω x - Noi.H S 1 ω x
  rw [Noi.H_dyadic, Noi.H_one, S.bandC_apply (Nat.cast_nonneg j)]
  ring

/-- **(i), with coordinates**: the joint law of `ξ` and of the state is the same for every noise. -/
theorem map_xi_stX_eq (S : Setup K P) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} (S' : Setup K P') {N : ℕ} (e : Fin N → WhiteNoiseIndex d) :
    P'.map (fun ω => (xi S'.W e ω, stX S' ω)) = P.map fun ω => (xi S.W e ω, stX S ω) := by
  let Ψ : Noi.All d → GSpace N × St d := fun p => (WithLp.toLp 2 fun i => p.1 (e i), ofAll p)
  have hΨ : Measurable Ψ := ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => (measurable_pi_apply (e i)).comp measurable_fst)).prodMk measurable_ofAll
  have h : ∀ {Ω : Type _} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), P.map (fun ω => (xi S.W e ω, stX S ω)) = (P.map (Noi.all S)).map Ψ := fun S => by
    rw [Measure.map_map hΨ (Noi.measurable_all S)]
    congr 1; funext ω; exact Prod.ext rfl (stX_eq S ω)
  have h' : P'.map (fun ω => (xi S'.W e ω, stX S' ω)) = (P'.map (Noi.all S')).map Ψ := by
    rw [Measure.map_map hΨ (Noi.measurable_all S')]
    congr 1; funext ω; exact Prod.ext rfl (stX_eq S' ω)
  rw [h S, h', Noi.map_all_eq S S']

/-- **(i)** -/
theorem map_stX_eq (S : Setup K P) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} (S' : Setup K P') : P'.map (stX S') = P.map (stX S) := by
  have h' : P'.map (stX S') = (P'.map (Noi.all S')).map ofAll := by
    rw [Measure.map_map measurable_ofAll (Noi.measurable_all S')]; congr 1; funext ω; exact stX_eq S' ω
  have h : P.map (stX S) = (P.map (Noi.all S)).map ofAll := by
    rw [Measure.map_map measurable_ofAll (Noi.measurable_all S)]; congr 1; funext ω; exact stX_eq S ω
  rw [h, h', Noi.map_all_eq S S']

/-- the state seen from `v` is the state of the translated noise, for every `ω` -/
theorem stX_zoom (S : Setup K P) (v : Space d) (ω : Ω) : stX (Noi.zoom S v one_pos) ω = shSt v (stX S ω) := by
  refine Prod.ext ?_ (funext fun j => ContinuousMap.ext fun x => ?_)
  · change affineComp 1 v (Noi.X S 1 ω) = affineComp 1 v (S.Hfine ω)
    rw [Noi.X_one]
  · change (Noi.zoom S v one_pos).bandC 0 j ω x = S.bandC 0 j ω (x + v)
    rw [Setup.bandC_apply _ (Nat.cast_nonneg j), S.bandC_apply (Nat.cast_nonneg j)]
    change S.H (0 + Noi.lev 1) (j + Noi.lev 1) (v + (1 : ℝ) • x) ω = _
    rw [Noi.lev_one, add_zero, add_zero, one_smul, add_comm v]

/-- **(ii)** -/
theorem map_shSt (S : Setup K P) (v : Space d) : P.map (fun ω => shSt v (stX S ω)) = P.map (stX S) := by
  have h : (fun ω => shSt v (stX S ω)) = stX (Noi.zoom S v one_pos) := funext fun ω => (stX_zoom S v ω).symm
  rw [h, map_stX_eq S]

theorem measurePreserving_shSt (S : Setup K P) (v : Space d) : MeasurePreserving (shSt v) (P.map (stX S)) (P.map (stX S)) :=
  ⟨measurable_shSt v, by rw [Measure.map_map (measurable_shSt v) (measurable_stX S)]; exact map_shSt S v⟩

/-! ### (iii) -/

omit [MeasurableSpace Ω] in
theorem measurable_prodMk_of {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] (m : MeasurableSpace Ω) {f : Ω → β} {g : Ω → γ} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] fun ω => (f ω, g ω) := hf.prodMk hg

theorem measurable_noise (S : Setup K P) : Measurable[noiseBlockSigma P S.W univ] (stX S) := by
  have hW : ∀ v : WhiteNoiseIndex d, Measurable[MeasurableSpace.comap (fullNoiseRestriction S.W univ) MeasurableSpace.pi] (S.W v) := fun v =>
    (measurable_pi_apply (⟨v, ae_of_all _ fun p hp => (hp (mem_univ p)).elim⟩ : supportedNoiseVectors (univ : Set (ℝ × Space d)))).comp (comap_measurable (fullNoiseRestriction S.W univ))
  have h1 : Measurable[noiseBlockSigma P S.W univ] S.Hfine := (@measurable_distOn_iff _ _ _ (noiseBlockSigma P S.W univ) _).2 fun φ =>
    HigherDimLQGMetric.measurable_wnsComplete_of_ae_eq ((measurable_distOn_apply φ).comp S.fine.measurable) (hW _) (S.fine.ae_pairing φ)
  have h2 : Measurable[noiseBlockSigma P S.W univ] (lev S) := (@measurable_pi_iff _ _ _ (noiseBlockSigma P S.W univ) _ _).2 fun j =>
    (@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _ (noiseBlockSigma P S.W univ) _).2 fun x =>
      HigherDimLQGMetric.measurable_wnsComplete_of_ae_eq ((ContinuousMap.measurable_iff_eval.1 (S.measurable_bandC 0 j)) x) (hW _) (Noi.bandC_ae S 0 j x)
  exact measurable_prodMk_of _ h1 h2

/-! ### (iv) -/

omit [NeZero d] in
theorem BandL.add {L : ℕ} {v w : WhiteNoiseIndex d} (hv : BandL L v) (hw : BandL L w) : BandL L (v + w) := by
  filter_upwards [hv, hw, Lp.coeFn_add v w] with q h1 h2 h3 a b
  rw [h3, Pi.add_apply, h1 a b, h2 a b, add_zero]

omit [NeZero d] in
theorem BandL.smul {L : ℕ} {v : WhiteNoiseIndex d} (hv : BandL L v) (c : ℝ) : BandL L (c • v) := by
  filter_upwards [hv, Lp.coeFn_smul c v] with q h1 h3 a b
  rw [h3, Pi.smul_apply, h1 a b, smul_zero]

omit [NeZero d] in
theorem BandL.zero (L : ℕ) : BandL L (0 : WhiteNoiseIndex d) := by
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × Space d))] with q h1 _ _
  exact h1

omit [NeZero d] in
theorem BandL.neg {L : ℕ} {v : WhiteNoiseIndex d} (hv : BandL L v) : BandL L (-v) := by simpa using BandL.smul hv (-1)

omit [NeZero d] in
theorem bandL_Vb {L N : ℕ} {e : Fin N → WhiteNoiseIndex d} (he : ∀ i, BandL L (e i)) (x : GSpace N) : BandL L (Vb e x) := by
  rw [NonposCharge.Proofs.Mean.Vb_apply]
  exact Finset.sum_induction _ (BandL L) (fun _ _ => BandL.add) (BandL.zero L) fun i _ => BandL.smul (he i) _

omit [NeZero d] in
theorem msh_eq (L : ℕ) : msh L = (2 : ℝ) ^ (-(L : ℝ)) := by rw [msh, Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]

/-- **`v_X = v_L`** for `v ∈ 𝓗_L`: the pairing of `X` with `φ` changes by `∫ φ v_L`. -/
theorem inner_fine (K : NoiseKernel d) {L : ℕ} {v : WhiteNoiseIndex d} (hv : BandL L v) (φ : Test d) : ⟪fineVector K ⟨1, zero_lt_one⟩ φ, v⟫ = ofCont (kf K v L) φ := by
  have h1 := Noi.integral_mul_inner_bandVec K (a := ⟨msh L, msh_pos L⟩) (b := ⟨1, zero_lt_one⟩) (msh_le_one L) φ v
  have h2 : ⟪fineVector K ⟨msh L, msh_pos L⟩ φ, v⟫ = 0 := by
    rw [Noi.inner_eq_integral]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hv, NonposCharge.Proofs.coeFn_fineVector K ⟨msh L, msh_pos L⟩ φ] with p h3 h4
    by_cases h5 : p.1 ∈ Ioo 0 (msh L)
    · rw [h3 h5.1 h5.2.le, mul_zero]; rfl
    · rw [h4, KernelBand.wnsFn, indicator_of_notMem h5, zero_mul]; rfl
  rw [inner_sub_left, h2, sub_zero] at h1
  rw [← h1, HigherDimLQGMetric.ofCont_apply]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change φ x * _ = φ x * ⟪v, bandKer K 0 (L : ℝ) x⟫
  rw [bandKer, neg_zero, Real.rpow_zero, ← msh_eq, real_inner_comm]

theorem measurable_perpSt (S : Setup K P) {N : ℕ} (e : Fin N → WhiteNoiseIndex d) (L : ℕ) : Measurable (perpSt S e L) := by
  have h := (measurable_addSt_Vb K e L).comp ((NonposCharge.Proofs.Mean.measurable_xi S.whiteNoise e).neg.prodMk (measurable_stX S))
  have h2 : perpSt S e L = (fun p : GSpace N × St d => addSt K (Vb e p.1) L p.2) ∘ fun ω => (-xi S.W e ω, stX S ω) := funext fun ω => by
    change addSt K (-Vb e (xi S.W e ω)) L (stX S ω) = addSt K (Vb e (-xi S.W e ω)) L (stX S ω)
    rw [map_neg]
  rw [h2]; exact h

/-- **(iv)** -/
theorem map_split_st (S : Setup K P) (L : ℕ) {N : ℕ} {e : Fin N → WhiteNoiseIndex d} (he : Orthonormal ℝ e) (hL : ∀ i, BandL L (e i)) :
    ((stdGaussian (GSpace N)).prod P).map (fun p => (p.1, addSt K (Vb e p.1) L (perpSt S e L p.2))) = P.map fun ω => (xi S.W e ω, stX S ω) := by
  have hW := S.whiteNoise
  have := hW.isProbabilityMeasure
  have hW2 := NonposCharge.Proofs.Mean.isWhiteNoise_W2 hW he
  obtain ⟨S₂, hS₂⟩ := Setup.exists_setup hW2 K
  rw [← map_xi_stX_eq S S₂ e]
  have hadd : ∀ p : GSpace N × Ω, addSt K (Vb e p.1) L (perpSt S e L p.2) = addSt K (Vb e p.1 - Vb e (xi S.W e p.2)) L (stX S p.2) := fun p => by
    rw [perpSt, addSt_addSt, neg_add_eq_sub]
  have hband : ∀ p : GSpace N × Ω, BandL L (Vb e p.1 - Vb e (xi S.W e p.2)) := fun p => by
    rw [← map_sub]; exact bandL_Vb hL _
  have hmeas : Measurable fun p : GSpace N × Ω => addSt K (Vb e p.1) L (perpSt S e L p.2) := (measurable_addSt_Vb K e L).comp (measurable_fst.prodMk ((measurable_perpSt S e L).comp measurable_snd))
  have hW2' : ∀ (v : WhiteNoiseIndex d) (p : GSpace N × Ω), S₂.W v p = S.W v p.2 + ⟪v, Vb e p.1 - Vb e (xi S.W e p.2)⟫ := fun v p => by
    rw [hS₂, W2, inner_sub_right]; ring
  -- the coordinates
  have h1 : ∀ p, xi S₂.W e p = p.1 := fun p => by
    ext i
    change S₂.W (e i) p = p.1 i
    have h2 : ∀ x : GSpace N, ⟪e i, Vb e x⟫ = x i := fun x => by rw [NonposCharge.Proofs.Mean.Vb_apply, he.inner_right_fintype]
    rw [hW2', inner_sub_right, h2, h2]
    change S.W (e i) p.2 + (p.1 i - S.W (e i) p.2) = p.1 i
    ring
  -- `X`
  have h2 : ∀ᵐ p ∂(stdGaussian (GSpace N)).prod P, (addSt K (Vb e p.1) L (perpSt S e L p.2)).1 = S₂.Hfine p := by
    refine S01.fineVersion_ae_eq (W := S₂.W) (K := K) (b := ⟨1, zero_lt_one⟩) ⟨measurable_fst.comp hmeas, fun φ => ?_⟩ S₂.fine
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (S.fine.ae_pairing φ)] with p hp
    rw [hadd, hW2', inner_fine K (hband p) φ, ← hp]
    rfl
  -- the levels
  have h3 : ∀ᵐ p ∂(stdGaussian (GSpace N)).prod P, ∀ j : ℕ, ∀ x, (addSt K (Vb e p.1) L (perpSt S e L p.2)).2 j x = lev S₂ p j x := by
    refine ae_all_iff.2 fun j => NonposCharge.Proofs.ae_forall_eq_of_continuous (X := fun x p => (addSt K (Vb e p.1) L (perpSt S e L p.2)).2 j x) (Y := fun x p => lev S₂ p j x)
      (fun p => ContinuousMap.continuous _) (fun p => ContinuousMap.continuous _) fun x => ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Noi.bandC_ae S 0 j x), Noi.bandC_ae S₂ 0 j x] with p a b
    rw [hadd]
    change S.bandC 0 j p.2 x + ⟪Vb e p.1 - Vb e (xi S.W e p.2), bandKer K 0 (j : ℝ) x⟫ = S₂.bandC 0 j p x
    rw [b, hW2', a, real_inner_comm]
  refine Measure.map_congr ?_
  filter_upwards [h2, h3] with p a b
  exact Prod.ext (h1 p).symm (Prod.ext a (funext fun j => ContinuousMap.ext (b j)))

/-- **`StC1`, the noise as a random state.** -/
theorem main_n (d : ℕ) [NeZero d] : StC1n d := fun _ {_ _ _} S =>
  ⟨fun S' => map_stX_eq S S', fun v => ⟨measurable_shSt v, map_shSt S v⟩, fun A hA => ⟨stX S ⁻¹' A, measurable_noise S hA, Filter.EventuallyEq.rfl⟩,
    fun L _ e he hL => ⟨measurable_perpSt S e L, map_split_st S L he hL⟩⟩

end ChargeContinuity.C1
