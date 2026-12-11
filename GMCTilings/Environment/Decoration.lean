import GMCTilings.Environment.Assembly

/-!
# The Poisson decoration (T5 Lemma 6.0, decoration clause): Lemma 6.2 from its intensity form

T5's environment is `ω = (h, 𝒫)`, and the rerooting input (6.D) is stated for the field and its measures only. The decoration is
handled here by averaging over the Poisson process *before* rerooting: for `Φ` a function of the decorated environment, put
`Φ̄(ν, M, x, y) = ∫ Φ((ν, N), x, y) Π_M(dN)` (`avgPhi`). By the mapping theorem for a *fixed* similarity, `Φ̄` is covariant whenever
`Φ` is (`isCovariantInt_avgPhi`), and by `IsCoxGiven` and Tonelli the decorated mass transport (6.7) is the undecorated one for `Φ̄`
(`homogeneousMassTransport_of_intensity`). So the rerooting is only ever applied to `(ν_h, M_h, X)`, as `RerootingInput` gives it.

* `IntPair`, `simInt`: intensity environments `(ν, M)` and `S_{z,r}(ν, M) = (r^{2-d} ν(z + r·), M(z + r·))` ((6.Q));
* `intGood`: a similarity-invariant set of good intensity environments (`simInt_mem_intGood`), containing `(ν_h, M_h)` a.s.;
* `IntensityMassTransport`: (6.7) for functions of `(ν, M)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi GMCTilings.Limit BouRabeeGwynne HigherDimLQGMetric

variable {d : ℕ}

/-- Intensity environments: the speed measure and the sampling intensity. -/
abbrev IntPair (d : ℕ) := Measure (Euc d) × Measure (Euc d)

/-- `S_{z,r}` on intensity environments ((6.Q): `M` has degree `0`, `ν` degree `2 - d`). -/
noncomputable def simInt (z : Euc d) (r : ℝ) (q : IntPair d) : IntPair d :=
  (simMeasure z r q.1, q.2.map (simPt z r))

/-- Good intensity environments: `ν` finite on balls without atoms; `M` locally finite, without atoms, null on spheres, of infinite
mass on every cone with vertex `0` (T1 Lemma 3.1, Lemma 3.2(i)). -/
def intGood (d : ℕ) : Set (IntPair d) :=
  {q | (∀ R : ℕ, q.1 (closedBall 0 (R : ℝ)) ≠ ⊤) ∧ (∀ x, q.1 {x} = 0) ∧ IsLocallyFiniteMeasure q.2 ∧
    ConeInfiniteMass q.2 ∧ (∀ (y : Euc d) (r : ℝ), 0 < r → q.2 (sphere y r) = 0) ∧ (∀ x, q.2 {x} = 0)}

lemma preimage_simPt_closedBall {z : Euc d} {r : ℝ} (hr : 0 < r) (y : Euc d) (s : ℝ) :
    simPt z r ⁻¹' closedBall y s = closedBall (z + r • y) (r * s) := by
  ext x
  simp only [mem_preimage, mem_closedBall, dist_eq_norm, simPt]
  have : x - (z + r • y) = r • (r⁻¹ • (x - z) - y) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel
  rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  constructor
  · intro h; exact mul_le_mul_of_nonneg_left h hr.le
  · intro h; exact le_of_mul_le_mul_left h hr

lemma preimage_simPt_sphere {z : Euc d} {r : ℝ} (hr : 0 < r) (y : Euc d) (s : ℝ) :
    simPt z r ⁻¹' sphere y s = sphere (z + r • y) (r * s) := by
  ext x
  simp only [mem_preimage, mem_sphere, dist_eq_norm, simPt]
  have : x - (z + r • y) = r • (r⁻¹ • (x - z) - y) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel
  rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  constructor
  · intro h; rw [h]
  · intro h; exact (mul_left_cancel₀ hr.ne' h)

lemma preimage_simPt_singleton {z : Euc d} {r : ℝ} (hr : 0 < r) (y : Euc d) :
    simPt z r ⁻¹' {y} = {z + r • y} := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, simPt]
  constructor
  · intro h; rw [← h, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel
  · intro h; rw [h]; simp [smul_smul, inv_mul_cancel₀ hr.ne']

lemma closedBall_subset_closedBall_zero (y : Euc d) (s : ℝ) : ∃ R : ℕ, closedBall y s ⊆ closedBall 0 (R : ℝ) := by
  obtain ⟨R, hR⟩ := exists_nat_ge (‖y‖ + s)
  refine ⟨R, fun x hx => ?_⟩
  rw [mem_closedBall, dist_zero_right]
  rw [mem_closedBall, dist_eq_norm] at hx
  calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
    _ ≤ R := by linarith

/-- Infinite mass on cones is preserved by translations (T1 Lemma 3.C(a)): a translated cone contains a thinner cone minus a ball. -/
lemma coneInfiniteMass_map_simPt {M : Measure (Euc d)} [IsLocallyFiniteMeasure M] (hM : ConeInfiniteMass M) {z : Euc d}
    {r : ℝ} (hr : 0 < r) : ConeInfiniteMass (M.map (simPt z r)) := by
  intro u hu ε hε
  rw [Measure.map_apply (measurable_simPt z r) (measurableSet_dirCone u ε)]
  set R₀ : ℝ := 4 * ‖z‖ / ε + ‖z‖ + 1
  have hsub : dirCone u (ε / 2) \ closedBall 0 R₀ ⊆ simPt z r ⁻¹' dirCone u ε := by
    rintro x ⟨⟨hx0, hxu⟩, hxR⟩
    have hxR' : R₀ < ‖x‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hxR
    have hxz : x - z ≠ 0 := by
      intro h
      have : x = z := sub_eq_zero.1 h
      rw [this] at hxR'
      have h4 : 0 ≤ 4 * ‖z‖ / ε := by positivity
      have : ‖z‖ < R₀ := by simp only [R₀]; linarith
      linarith
    refine ⟨?_, ?_⟩
    · simp only [simPt]
      exact smul_ne_zero (inv_ne_zero hr.ne') hxz
    · have hdir : dir (simPt z r x) = dir (x - z) := by
        simp only [simPt, dir, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, smul_smul]
        congr 1
        field_simp
      rw [hdir]
      have h1 := norm_dir_sub_dir_le hxz hx0
      have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have h2 : 2 * ‖x - z - x‖ / ‖x‖ < ε / 2 := by
        rw [show x - z - x = -z by abel, norm_neg, div_lt_iff₀ hxpos]
        have : 4 * ‖z‖ < ε * ‖x‖ := by
          have h3 : 4 * ‖z‖ / ε < ‖x‖ := by simp only [R₀] at hxR'; linarith [norm_nonneg z]
          rw [div_lt_iff₀ hε] at h3
          linarith
        linarith
      calc ‖dir (x - z) - u‖ ≤ ‖dir (x - z) - dir x‖ + ‖dir x - u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h1 h2) hxu
        _ = ε := by ring
  have hball : M (closedBall 0 R₀) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hcone := hM u hu (ε / 2) (by positivity)
  have hle : ⊤ ≤ M (simPt z r ⁻¹' dirCone u ε) + M (closedBall 0 R₀) :=
    calc ⊤ = M (dirCone u (ε / 2)) := hcone.symm
      _ ≤ M (dirCone u (ε / 2) \ closedBall 0 R₀) + M (closedBall 0 R₀) := by
          refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
          by_cases hxb : x ∈ closedBall 0 R₀
          · exact Or.inr hxb
          · exact Or.inl ⟨hx, hxb⟩
      _ ≤ M (simPt z r ⁻¹' dirCone u ε) + M (closedBall 0 R₀) := by gcongr
  by_contra hne
  exact (ENNReal.add_ne_top.2 ⟨hne, hball⟩) (top_unique hle)

lemma preimage_simPt_eq_image {z : Euc d} {r : ℝ} (hr : 0 < r) (K : Set (Euc d)) :
    simPt z r ⁻¹' K = (fun y => r • y + z) '' K := by
  ext x
  simp only [mem_preimage, mem_image]
  constructor
  · intro hx
    refine ⟨simPt z r x, hx, ?_⟩
    simp [simPt, smul_smul, mul_inv_cancel₀ hr.ne']
  · rintro ⟨y, hy, rfl⟩
    rwa [simPt_simPt_inv hr.ne']

lemma isLocallyFiniteMeasure_map_simPt {M : Measure (Euc d)} [IsLocallyFiniteMeasure M] {z : Euc d} {r : ℝ}
    (hr : 0 < r) : IsLocallyFiniteMeasure (M.map (simPt z r)) := by
  haveI : IsFiniteMeasureOnCompacts (M.map (simPt z r)) := ⟨fun K hK => by
    rw [Measure.map_apply (measurable_simPt z r) hK.measurableSet, preimage_simPt_eq_image hr]
    exact (hK.image (by fun_prop)).measure_lt_top⟩
  infer_instance

/-- **`intGood` is invariant under the similarities.** -/
lemma simInt_mem_intGood {q : IntPair d} (hq : q ∈ intGood d) {z : Euc d} {r : ℝ} (hr : 0 < r) :
    simInt z r q ∈ intGood d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
  haveI := h3
  refine ⟨fun R => ?_, fun x => ?_, isLocallyFiniteMeasure_map_simPt hr, coneInfiniteMass_map_simPt h4 hr,
    fun y s hs => ?_, fun x => ?_⟩
  · simp only [simInt, simMeasure, Measure.smul_apply, smul_eq_mul]
    rw [Measure.map_apply (measurable_simPt z r) isClosed_closedBall.measurableSet, preimage_simPt_closedBall hr]
    obtain ⟨R', hR'⟩ := closedBall_subset_closedBall_zero (z + r • (0 : Euc d)) (r * R)
    exact ENNReal.mul_ne_top (simFactor_ne_top r) (ne_top_of_le_ne_top (h1 R') (measure_mono hR'))
  · simp only [simInt, simMeasure, Measure.smul_apply, smul_eq_mul]
    rw [Measure.map_apply (measurable_simPt z r) (measurableSet_singleton x), preimage_simPt_singleton hr, h2, mul_zero]
  · simp only [simInt]
    rw [Measure.map_apply (measurable_simPt z r) isClosed_sphere.measurableSet, preimage_simPt_sphere hr]
    exact h5 _ _ (mul_pos hr hs)
  · simp only [simInt]
    rw [Measure.map_apply (measurable_simPt z r) (measurableSet_singleton x), preimage_simPt_singleton hr, h6]

/-- Covariance of degree `k` for functions of intensity environments (always between good ones, which `intGood` preserves). -/
def IsCovariantInt (k : ℝ) (Ψ : IntPair d → Euc d → Euc d → ℝ≥0∞) : Prop :=
  ∀ q ∈ intGood d, ∀ (z : Euc d) (r : ℝ), 0 < r → ∀ x y : Euc d,
    Ψ (simInt z r q) (simPt z r x) (simPt z r y) = ENNReal.ofReal (r ^ k) * Ψ q x y

open Classical in
/-- The intensity, cut to `0` when it is not finite on balls: always σ-finite. -/
noncomputable def lfCut (M : Measure (Euc d)) : Measure (Euc d) :=
  if ∀ R : ℕ, M (closedBall 0 (R : ℝ)) ≠ ⊤ then M else 0

lemma lfCut_of_ne_top {M : Measure (Euc d)} (h : ∀ R : ℕ, M (closedBall 0 (R : ℝ)) ≠ ⊤) : lfCut M = M := by
  simp [lfCut, h]

lemma measurable_lfCut : Measurable (lfCut (d := d)) := by
  classical
  have hm : MeasurableSet {M : Measure (Euc d) | ∀ R : ℕ, M (closedBall 0 (R : ℝ)) ≠ ⊤} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun R =>
      Measure.measurable_coe isClosed_closedBall.measurableSet (measurableSet_singleton ⊤).compl
  exact Measurable.ite hm measurable_id measurable_const

instance sigmaFinite_lfCut (M : Measure (Euc d)) : SigmaFinite (lfCut M) := by
  classical
  by_cases h : ∀ R : ℕ, M (closedBall 0 (R : ℝ)) ≠ ⊤
  · rw [lfCut_of_ne_top h]
    refine ⟨⟨⟨fun n => closedBall 0 (n : ℝ), fun _ => trivial, fun n => (h n).lt_top, ?_⟩⟩⟩
    ext x
    simp only [mem_iUnion, mem_closedBall, dist_zero_right, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    exact ⟨n, hn⟩
  · simp only [lfCut, h, ↓reduceIte]
    infer_instance

/-- The averaged transport function `Φ̄(ν, M, x, y) = ∫ Φ((ν, N), x, y) Π_M(dN)`. -/
noncomputable def avgPhi (Φ : EnvPair d → Euc d → Euc d → ℝ≥0∞) (q : IntPair d) (x y : Euc d) : ℝ≥0∞ :=
  ∫⁻ N, Φ (q.1, N) x y ∂(pppLaw (lfCut q.2))

lemma measurable_pppLaw_lfCut (hpois : PoissonInput) : Measurable fun M : Measure (Euc d) => pppLaw (lfCut M) :=
  Measure.measurable_of_measurable_coe _ fun _ hB =>
    hpois.measurable_apply hB measurable_lfCut fun M => sigmaFinite_lfCut M

lemma measurable_avgPhi (hpois : PoissonInput) {Φ : EnvPair d → Euc d → Euc d → ℝ≥0∞}
    (hΦ : Measurable (fun q : EnvPair d × Euc d × Euc d => Φ q.1 q.2.1 q.2.2)) :
    Measurable (fun q : IntPair d × Euc d × Euc d => avgPhi Φ q.1 q.2.1 q.2.2) := by
  let κ : Kernel (IntPair d × Euc d × Euc d) (Config (Euc d)) :=
    ⟨fun q => pppLaw (lfCut q.1.2), (measurable_pppLaw_lfCut hpois).comp (measurable_snd.comp measurable_fst)⟩
  haveI : IsMarkovKernel κ := ⟨fun q => (hpois.spec (lfCut q.1.2)).1.prob⟩
  have hint : Measurable fun p : (IntPair d × Euc d × Euc d) × Config (Euc d) => Φ (p.1.1.1, p.2) p.1.2.1 p.1.2.2 :=
    hΦ.comp (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst))))
  exact Measurable.lintegral_kernel_prod_right' (κ := κ) hint

lemma lfCut_of_locallyFinite (M : Measure (Euc d)) [IsLocallyFiniteMeasure M] : lfCut M = M :=
  lfCut_of_ne_top fun _ => measure_closedBall_lt_top.ne

/-- **The averaged function is covariant** (mapping theorem at a fixed similarity, and T1 Lemma 3.2 at both intensities). -/
lemma isCovariantInt_avgPhi (hpois : PoissonInput) {Φ : EnvPair d → Euc d → Euc d → ℝ≥0∞}
    (hΦm : Measurable (fun q : EnvPair d × Euc d × Euc d => Φ q.1 q.2.1 q.2.2)) (hΦ : IsCovariant ((d : ℝ) - 2) Φ) :
    IsCovariantInt ((d : ℝ) - 2) (avgPhi Φ) := by
  intro q hq z r hr x y
  have hq' := simInt_mem_intGood hq (z := z) hr
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hq'
  haveI := h3
  haveI : IsLocallyFiniteMeasure (q.2.map (simPt z r)) := h3'
  simp only [avgPhi, simInt]
  rw [lfCut_of_locallyFinite q.2, lfCut_of_locallyFinite (q.2.map (simPt z r)),
    pppLaw_map_of_spec hpois (measurable_simPt z r)]
  have hmN : Measurable fun N : Config (Euc d) => N.map (simPt z r) := Measure.measurable_map _ (measurable_simPt z r)
  have hpair : ∀ (a : Measure (Euc d)) (u v : Euc d),
      Measurable fun N : Config (Euc d) => ((((a, N) : EnvPair d), u, v) : EnvPair d × Euc d × Euc d) :=
    fun a u v => (measurable_const.prodMk measurable_id).prodMk measurable_const
  have hmΦ : Measurable fun N : Config (Euc d) => Φ (simMeasure z r q.1, N) (simPt z r x) (simPt z r y) :=
    hΦm.comp (hpair _ _ _)
  have hmΦ0 : Measurable fun N : Config (Euc d) => Φ (q.1, N) x y := hΦm.comp (hpair _ _ _)
  rw [lintegral_map hmΦ hmN, ← lintegral_const_mul _ hmΦ0]
  have hg1 : ∀ᵐ N ∂pppLaw q.2, N ∈ goodSet d := by
    have := pppLaw_goodSet_compl q.2 h4 (fun s hs => h5 0 s hs) h6
    exact measure_eq_zero_iff_ae_notMem.1 this |>.mono fun N hN => by simpa using hN
  have hg2 : ∀ᵐ N ∂pppLaw q.2, N.map (simPt z r) ∈ goodSet d := by
    have := pppLaw_goodSet_compl (q.2.map (simPt z r)) h4' (fun s hs => h5' 0 s hs) h6'
    rw [pppLaw_map_of_spec hpois (measurable_simPt z r), Measure.map_apply hmN measurableSet_goodSet.compl] at this
    exact measure_eq_zero_iff_ae_notMem.1 this |>.mono fun N hN => by simpa using hN
  refine lintegral_congr_ae ?_
  filter_upwards [hg1, hg2] with N hN1 hN2
  exact hΦ (q.1, N) ⟨hN1, h1⟩ z r hr ⟨hN2, h1'⟩ x y

section Cone

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Lemma 6.2 in intensity form**: (6.7) for functions of `(ν_h, M_h)`, covariant of degree `d - 2`. -/
def IntensityMassTransport (γ : ℝ) (P : Measure Ω) (h : Ω → DistRd d) : Prop :=
  ∀ Ψ : IntPair d → Euc d → Euc d → ℝ≥0∞, Measurable (fun q : IntPair d × Euc d × Euc d => Ψ q.1 q.2.1 q.2.2) →
    IsCovariantInt ((d : ℝ) - 2) Ψ →
    ∫⁻ ω, ∫⁻ y, Ψ (gmc (alpha d γ) (h ω), gmc γ (h ω)) 0 y ∂(gmc (alpha d γ) (h ω)) ∂P =
      ∫⁻ ω, ∫⁻ y, Ψ (gmc (alpha d γ) (h ω), gmc γ (h ω)) y 0 ∂(gmc (alpha d γ) (h ω)) ∂P

/-- The speed measure as an s-finite kernel of the field (through W5's `locKernel`). -/
noncomputable def speedKernel (γ : ℝ) (hgmc : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d))) :
    Kernel (DistRd d × Config (Euc d)) (Euc d) :=
  locKernel.comap (fun p => gmc (alpha d γ) p.1) (hgmc.comp measurable_fst)

instance (γ : ℝ) (hgmc : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d))) :
    IsSFiniteKernel (speedKernel γ hgmc) := by
  unfold speedKernel; infer_instance

lemma speedKernel_apply (γ : ℝ) (hgmc : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d)))
    (p : DistRd d × Config (Euc d)) : speedKernel γ hgmc p = gmc (alpha d γ) p.1 := by
  rw [speedKernel, Kernel.comap_apply, locKernel_apply, locPart_eq fun R => gmc_closedBall_ne_top _ _ R]

/-- Averaging over the Poisson process: the decorated integrals are the averaged ones. -/
lemma lintegral_decorated_eq (hgmcI : GMCInput) (hpois : PoissonInput) {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ}
    {h : Ω → DistRd d} {N : Ω → Config (Euc d)} (hh : Measurable h) (hcox : IsCoxGiven h N (gmc γ) P)
    {Φ : EnvPair d → Euc d → Euc d → ℝ≥0∞} (hΦm : Measurable (fun q : EnvPair d × Euc d × Euc d => Φ q.1 q.2.1 q.2.2))
    {a b : Euc d → Euc d} (ha : Measurable a) (hb : Measurable b) :
    ∫⁻ ω, ∫⁻ y, Φ (gmc (alpha d γ) (h ω), N ω) (a y) (b y) ∂(gmc (alpha d γ) (h ω)) ∂P =
      ∫⁻ ω, ∫⁻ y, avgPhi Φ (gmc (alpha d γ) (h ω), gmc γ (h ω)) (a y) (b y) ∂(gmc (alpha d γ) (h ω)) ∂P := by
  have hgmc := hgmcI.measurable_gmc d (alpha d γ)
  have hgmcγ := hgmcI.measurable_gmc d γ
  have hker : Measurable fun f : DistRd d => pppLaw (gmc γ f) :=
    Measure.measurable_of_measurable_coe _ fun _ hB => hpois.measurable_apply hB hgmcγ fun _ => inferInstance
  have hprob : ∀ f : DistRd d, IsProbabilityMeasure (pppLaw (gmc γ f)) := fun f => (hpois.spec (gmc γ f)).1.prob
  set g : DistRd d × Config (Euc d) → ℝ≥0∞ := fun p => ∫⁻ y, Φ (gmc (alpha d γ) p.1, p.2) (a y) (b y) ∂(gmc (alpha d γ) p.1)
    with hgdef
  have hgm : Measurable g := by
    have hint : Measurable fun q : (DistRd d × Config (Euc d)) × Euc d =>
        Φ (gmc (alpha d γ) q.1.1, q.1.2) (a q.2) (b q.2) :=
      hΦm.comp (((hgmc.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk
        ((ha.comp measurable_snd).prodMk (hb.comp measurable_snd)))
    have := Measurable.lintegral_kernel_prod_right' (κ := speedKernel γ hgmc) hint
    simpa only [speedKernel_apply] using this
  have e1 := hcox.lintegral_eq hh hker hprob hgm
  simp only [hgdef] at e1
  rw [e1]
  refine lintegral_congr fun ω => ?_
  have hjoint : Measurable fun p : Config (Euc d) × Euc d => Φ (gmc (alpha d γ) (h ω), p.1) (a p.2) (b p.2) :=
    hΦm.comp ((measurable_const.prodMk measurable_fst).prodMk ((ha.comp measurable_snd).prodMk (hb.comp measurable_snd)))
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  refine lintegral_congr fun y => ?_
  simp only [avgPhi, lfCut_of_locallyFinite]

/-- **(6.7) for the decorated environment, from its intensity form.** -/
theorem homogeneousMassTransport_of_intensity (hgmcI : GMCInput) (hpois : PoissonInput) {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ} {h : Ω → DistRd d} {N : Ω → Config (Euc d)} (hh : Measurable h)
    (hcox : IsCoxGiven h N (gmc γ) P) (hIMT : IntensityMassTransport γ P h) : HomogeneousMassTransport γ P h N := by
  intro Φ hΦm hΦ
  have e1 := lintegral_decorated_eq hgmcI hpois hh hcox hΦm (a := fun _ => (0 : Euc d)) (b := fun y => y)
    measurable_const measurable_id
  have e2 := lintegral_decorated_eq hgmcI hpois hh hcox hΦm (a := fun y => y) (b := fun _ => (0 : Euc d))
    measurable_id measurable_const
  rw [e1, e2]
  exact hIMT (avgPhi Φ) (measurable_avgPhi hpois hΦm) (isCovariantInt_avgPhi hpois hΦm hΦ)

end Cone

end GMCTilings.Environment
