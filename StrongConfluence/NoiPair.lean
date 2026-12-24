import StrongConfluence.NoiDefs
import NonposCharge.Proofs.S02Band
import NonposCharge.Proofs.S02Ind
import NonposCharge.Proofs.S14StrNoise

/-!
# The noise set-up: `X_r` and `H_r` are integrals of the noise, for every `r > 0`

* `X_ae`: `(X_r, φ) = W(1_{t<r} K_t * φ)`, for every test function `φ`
* `H_ae`: `H_r(x) = W(hvec r x)`, `hvec r x (t,y) = 1_{t ≥ r} K_t(x-y) - 1_{t ≥ 1} K_t(-y)`
* `ae_contDiff_H`: `H_r` is smooth
* `ae_H_eq_add`: `H_r = H_s + ` band `(r,s)` for `r ≤ s`

`fineVector_sub_rep'` and `integral_band_ae_eq'` are `fineVector_sub_rep` and `integral_band_ae_eq` of `NonposCharge/Proofs/S02IndLocal.lean`, copied with a general upper scale instead of `1`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs HigherDimLQGMetric
open HigherDimLFPP (scaleKernel bandVec bandKernel coeFn_bandVec ae_fst_ne)
open scoped NNReal ENNReal RealInnerProductSpace

namespace StrongConfluence.Noi

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem fineVector_sub_rep' (K : NoiseKernel d) {a b : Scale} (hab : a.1 ≤ b.1) (φ : Test d) :
    ((fineVector K b φ - fineVector K a φ : WhiteNoiseIndex d) : ℝ × Space d → ℝ) =ᵐ[volume] fun p => ∫ x, φ x * bandKernel K.1 a.1 b.1 x p := by
  filter_upwards [Lp.coeFn_sub (fineVector K b φ) (fineVector K a φ), coeFn_fineVector K a φ, coeFn_fineVector K b φ, ae_fst_ne (d := d) a.1] with p h1 h2 h3 hne
  rw [h1, Pi.sub_apply, h2, h3]
  simp only [KernelBand.wnsFn, bandKernel, indicator_apply, mem_Ioo]
  by_cases h0 : 0 < p.1
  · rcases lt_or_gt_of_ne hne with h | h
    · simp [h0, h, h.trans_le hab, not_lt.2 h.le]
    · by_cases h4 : p.1 < b.1
      · simp only [h0, h, h4, not_lt.2 h.le, and_true, and_false, ite_true, ite_false, sub_zero, KernelBand.wnsConv]
        exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
      · simp [h4, not_lt.2 h.le]
  · have : ¬ a.1 < p.1 := fun h => h0 (a.2.trans h)
    simp [h0, this]

/-- `∫ φ(x) ⟨k_{a,b,x}, g⟩ dx = ⟨fineVector b φ - fineVector a φ, g⟩` -/
theorem integral_mul_inner_bandVec (K : NoiseKernel d) {a b : Scale} (hab : a.1 ≤ b.1) (φ : Test d) (g : WhiteNoiseIndex d) :
    ∫ x, φ x * ⟪bandVec K.1 a.1 b.1 x, g⟫ = ⟪fineVector K b φ - fineVector K a φ, g⟫ := by
  have hUm : Measurable fun q : Space d × (ℝ × Space d) => bandKernel K.1 a.1 b.1 q.1 q.2 := by
    simp only [bandKernel, indicator_apply, scaleKernel]
    apply Measurable.ite (measurableSet_Ioo.preimage measurable_snd.fst)
    · exact (measurable_snd.fst.pow_const _).mul (K.2.continuous.measurable.comp (measurable_snd.fst.inv.smul (measurable_fst.sub measurable_snd.snd)))
    · exact measurable_const
  exact wns_integral_mul_inner hUm (fun u => coeFn_bandVec K.2 a.2 b.1 u) (fun _ => ⟨Real.log (b.1 / a.1), fun u _ => (HigherDimLFPP.norm_bandVec_sq K.2 a.2 hab u).le⟩)
    φ.continuous φ.hasCompactSupport (fineVector_sub_rep' K hab φ) g

theorem integral_band_ae_eq' {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) {a b : Scale} (hab : a.1 ≤ b.1) {Y : Space d → Ω → ℝ}
    (hc : ∀ ω, Continuous fun x => Y x ω) (hm : ∀ x, Measurable (Y x)) (he : ∀ x, Y x =ᵐ[P] W (bandVec K.1 a.1 b.1 x)) (φ : Test d) :
    (fun ω => ∫ x, φ x * Y x ω) =ᵐ[P] W (fineVector K b φ - fineVector K a φ) :=
  wns_ae_integral_mul_eq hW hc hm he (fun _ => ⟨Real.log (b.1 / a.1), fun u _ => (HigherDimLFPP.norm_bandVec_sq K.2 a.2 hab u).le⟩)
    φ.continuous φ.hasCompactSupport (integral_mul_inner_bandVec K hab φ)

omit [NeZero d] in
theorem bandVec_of_le (K : NoiseKernel d) {a b : ℝ} (ha : 0 < a) (h : b ≤ a) (x : Space d) : bandVec K.1 a b x = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_bandVec K.2 ha b x, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure (ℝ × Space d)))] with p h1 h2
  rw [h1, h2, bandKernel, Ioo_eq_empty (not_lt.2 h), indicator_empty]; rfl

theorem bandC_ae (S : Setup K P) (s t : ℝ) (x : Space d) : (fun ω => S.bandC s t ω x) =ᵐ[P] S.W (bandKer K s t x) := by
  rcases le_or_gt s t with h | h
  · filter_upwards [(S.band_le h).ae_eq x] with ω hω
    rw [S.bandC_apply h, hω]
  · have h2 : bandKer K s t x = 0 := bandVec_of_le K (Real.rpow_pos_of_pos two_pos _) (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h.le)) x
    filter_upwards [whiteNoise_zero S.whiteNoise] with ω hω
    rw [h2, hω, bandC_of_lt S h]; rfl

/-! ### `H_r` -/

/-- the vector of `H_r(x)` -/
def hvec (K : NoiseKernel d) (r : ℝ) (x : Space d) : WhiteNoiseIndex d := coarseVector K ⟨1, zero_lt_one⟩ x + bandVec K.1 r 1 x - bandVec K.1 1 r x

omit [NeZero d] in
/-- `1_{t ≥ r} K_t(x-y) - 1_{t ≥ 1} K_t(-y)` -/
theorem coeFn_hvec (K : NoiseKernel d) {r : ℝ} (hr : 0 < r) (x : Space d) : (hvec K r x : ℝ × Space d → ℝ) =ᵐ[volume] fun p =>
    (Ici r).indicator (fun t => scaleKernel K.1 t (x - p.2)) p.1 - (Ici 1).indicator (fun t => scaleKernel K.1 t (0 - p.2)) p.1 := by
  filter_upwards [Lp.coeFn_sub (coarseVector K ⟨1, zero_lt_one⟩ x + bandVec K.1 r 1 x) (bandVec K.1 1 r x), Lp.coeFn_add (coarseVector K ⟨1, zero_lt_one⟩ x) (bandVec K.1 r 1 x),
    coeFn_coarseVector K ⟨1, zero_lt_one⟩ x, coeFn_bandVec K.2 hr 1 x, coeFn_bandVec K.2 one_pos r x, ae_fst_ne (d := d) r, ae_fst_ne (d := d) 1] with p h1 h2 h3 h4 h5 h6 h7
  rw [hvec, h1, Pi.sub_apply, h2, Pi.add_apply, h3, h4, h5]
  simp only [coarseRepresentative, bandKernel, indicator_apply, mem_Ici, mem_Ioo, zero_sub]
  rcases lt_or_gt_of_ne h6 with a | a <;> rcases lt_or_gt_of_ne h7 with b | b <;> simp [a, b, a.le, b.le, a.not_ge, b.not_ge, a.not_gt, b.not_gt]

theorem H_ae (S : Setup K P) {r : ℝ} (hr : 0 < r) (x : Space d) : (fun ω => H S r ω x) =ᵐ[P] S.W (hvec K r x) := by
  have e : ∀ s t, bandKer K s t x = bandVec K.1 ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-s)) x := fun _ _ => rfl
  have h1 := bandC_ae S 0 (lev r) x
  have h2 := bandC_ae S (lev r) 0 x
  rw [e, two_rpow_lev hr, neg_zero, Real.rpow_zero] at h1 h2
  filter_upwards [h1, h2, S.coarse.ae_eq x, S.whiteNoise.sub_ae (coarseVector K ⟨1, zero_lt_one⟩ x + bandVec K.1 r 1 x) (bandVec K.1 1 r x),
    S.whiteNoise.add_ae (coarseVector K ⟨1, zero_lt_one⟩ x) (bandVec K.1 r 1 x)] with ω a1 a2 a3 a4 a5
  change S.g ω x + _ - _ = _
  rw [hvec, a4, a5, a1, a2, show S.g ω x = _ from a3]; rfl

theorem ae_contDiff_band (S : Setup K P) (s t : ℝ) : ∀ᵐ ω ∂P, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (S.bandC s t ω) :=
  ae_contDiff_of_contDiff S.whiteNoise (contDiff_bandKer K s t) (fun ω => (S.bandC s t ω).continuous) (bandC_ae S s t)

/-- `H_r` is smooth. -/
theorem ae_contDiff_H (S : Setup K P) (r : ℝ) : ∀ᵐ ω ∂P, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (H S r ω) := by
  filter_upwards [S.ae_contDiff_g, ae_contDiff_band S 0 (lev r), ae_contDiff_band S (lev r) 0] with ω h1 h2 h3
  exact (h1.add h2).sub h3

omit [NeZero d] in
theorem hvec_sub (K : NoiseKernel d) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (x : Space d) : hvec K r x - hvec K s x = bandVec K.1 r s x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (hvec K r x) (hvec K s x), coeFn_hvec K hr x, coeFn_hvec K (hr.trans_le hrs) x, coeFn_bandVec K.2 hr s x, ae_fst_ne (d := d) r] with p h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4]
  simp only [bandKernel, indicator_apply, mem_Ici, mem_Ioo, sub_sub_sub_cancel_right]
  rcases lt_or_gt_of_ne h5 with a | a
  · simp [a.not_ge, a.not_gt, (a.trans_le hrs).not_ge]
  · rcases lt_or_ge p.1 s with b | b
    · simp [a, a.le, b, b.not_ge]
    · simp [a, a.le, b, b.not_gt]

/-- For `r ≤ s`: `H_r = H_s + ` (scales in `(r,s)`). -/
theorem ae_H_eq_add (S : Setup K P) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) : ∀ᵐ ω ∂P, H S r ω = H S s ω + S.bandC (lev s) (lev r) ω := by
  have h := ae_forall_eq_of_continuous (P := P) (X := fun x ω => H S r ω x) (Y := fun x ω => H S s ω x + S.bandC (lev s) (lev r) ω x)
    (fun ω => (H S r ω).continuous) (fun ω => (H S s ω).continuous.add (S.bandC (lev s) (lev r) ω).continuous) fun x => ?_
  · filter_upwards [h] with ω hω using ContinuousMap.ext hω
  · have h1 := bandC_ae S (lev s) (lev r) x
    have e : bandKer K (lev s) (lev r) x = bandVec K.1 ((2 : ℝ) ^ (-lev r)) ((2 : ℝ) ^ (-lev s)) x := rfl
    rw [e, two_rpow_lev hr, two_rpow_lev (hr.trans_le hrs), ← hvec_sub K hr hrs] at h1
    filter_upwards [h1, H_ae S hr x, H_ae S (hr.trans_le hrs) x, S.whiteNoise.sub_ae (hvec K r x) (hvec K s x)] with ω a1 a2 a3 a4
    rw [a1, a2, a3, a4]; ring

/-! ### `X_r` -/

theorem integral_bandC_ae (S : Setup K P) {a b : Scale} (hab : a.1 ≤ b.1) (φ : Test d) :
    (fun ω => ofCont (S.bandC (lev b.1) (lev a.1) ω) φ) =ᵐ[P] S.W (fineVector K b φ - fineVector K a φ) := by
  have h := integral_band_ae_eq' (K := K) S.whiteNoise hab (Y := fun x ω => S.bandC (lev b.1) (lev a.1) ω x) (fun ω => (S.bandC _ _ ω).continuous)
    (fun x => (ContinuousMap.measurable_iff_eval.1 (S.measurable_bandC _ _)) x) (fun x => ?_) φ
  · simpa only [ofCont_apply] using h
  · have := bandC_ae S (lev b.1) (lev a.1) x
    have e : bandKer K (lev b.1) (lev a.1) x = bandVec K.1 ((2 : ℝ) ^ (-lev a.1)) ((2 : ℝ) ^ (-lev b.1)) x := rfl
    rwa [e, two_rpow_lev a.2, two_rpow_lev b.2] at this

theorem X_eq (S : Setup K P) (r : ℝ) (ω : Ω) : X S r ω = S.Hfine ω - ofCont (S.bandC 0 (lev r) ω) + ofCont (S.bandC (lev r) 0 ω) := by
  rw [X, field, fineCoarseSum, H, ofCont_sub, ofCont_add]; abel

/-- `(X_r, φ) = W(1_{t<r} K_t * φ)` -/
theorem X_ae (S : Setup K P) (r : Scale) (φ : Test d) : (fun ω => X S r.1 ω φ) =ᵐ[P] S.W (fineVector K r φ) := by
  have e : ∀ ω, X S r.1 ω φ = S.Hfine ω φ - ofCont (S.bandC 0 (lev r.1) ω) φ + ofCont (S.bandC (lev r.1) 0 ω) φ := fun ω => by rw [X_eq]; rfl
  rcases le_total r.1 1 with h | h
  · have h1 := integral_bandC_ae S (a := r) (b := ⟨1, one_pos⟩) h φ
    rw [lev_one] at h1
    have h0 := lev_le_lev r.2 h
    rw [lev_one] at h0
    filter_upwards [h1, S.fine.ae_pairing φ, S.whiteNoise.sub_ae (fineVector K ⟨1, one_pos⟩ φ) (fineVector K r φ)] with ω a1 a2 a3
    have : S.bandC (lev r.1) 0 ω = 0 := h0.eq_or_lt.elim (fun h1 => by rw [← h1, bandC_self]) fun h1 => bandC_of_lt S h1 ω
    rw [e, this, ofCont_zero, a1, a2, a3]
    change _ - _ + (0 : ℝ) = _
    ring
  · have h1 := integral_bandC_ae S (a := ⟨1, one_pos⟩) (b := r) h φ
    rw [lev_one] at h1
    have h0 := lev_le_lev one_pos h
    rw [lev_one] at h0
    filter_upwards [h1, S.fine.ae_pairing φ, S.whiteNoise.sub_ae (fineVector K r φ) (fineVector K ⟨1, one_pos⟩ φ)] with ω a1 a2 a3
    have : S.bandC 0 (lev r.1) ω = 0 := h0.eq_or_lt.elim (fun h1 => by rw [h1, bandC_self]) fun h1 => bandC_of_lt S h1 ω
    rw [e, this, ofCont_zero, a1, a2, a3]
    change _ - (0 : ℝ) + _ = _
    ring

/-! ### Locality -/

/-- `X_r` on an open set `U` is a function of the noise in the cones below the points of `U`. -/
theorem measurable_X_restrict (S : Setup K P) {c : ℝ} (hc : IsKernelRadius K c) (U : TopologicalSpace.Opens (Space d)) (r : Scale) :
    Measurable[noiseBlockSigma P S.W (region c U r.1)] fun ω => restrictTo U (X S r.1 ω) := by
  refine (@measurable_distOn_iff d U Ω (noiseBlockSigma P S.W _) _).2 fun φ => ?_
  refine measurable_noiseBlockSigma ((measurable_distOn_apply (testIncl U φ)).comp (measurable_X S r.1)) ?_ (X_ae S r (testIncl U φ))
  filter_upwards [coeFn_fineVector K r (testIncl U φ)] with p hp hpn
  rw [hp, KernelBand.wnsFn]
  by_cases ht : p.1 ∈ Ioo 0 r.1
  · rw [indicator_of_mem ht, KernelBand.wnsConv]
    refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
    change scaleKernel K.1 p.1 (z - p.2) * testIncl U φ z = 0
    by_cases hz : z ∈ U
    · have h2 : c < ‖p.1⁻¹ • (z - p.2)‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.1.le, inv_mul_eq_div, lt_div_iff₀ ht.1]
        exact not_le.1 fun h => hpn ⟨ht, z, hz, h⟩
      rw [scaleKernel, hc.2 _ h2, mul_zero, zero_mul]
    · have : testIncl U φ z = 0 := by
        rw [testIncl_apply]
        exact image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
      rw [this, mul_zero]
  · exact indicator_of_notMem ht _

/-- Noise on disjoint sets is independent. -/
theorem iIndep_noise (S : Setup K P) {ι : Type*} (E : ι → Set (ℝ × Space d)) (hE : Pairwise fun i j => Disjoint (E i) (E j)) :
    iIndep (fun i => noiseBlockSigma P S.W (E i)) P := iIndep_noiseBlockSigma S.whiteNoise E hE

end StrongConfluence.Noi
