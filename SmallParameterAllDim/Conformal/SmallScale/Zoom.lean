import SmallParameterAllDim.Conformal.SmallScale.Core
import SmallParameterAllDim.Conformal.SmallScale.Exhaust
import SmallParameterAllDim.Conformal.Coupling
import HigherDimLQGMetric.Sphere.Scaling

/-!
# Zooming in: the sequential small-scale comparison in original coordinates (packet C9; [C] Cor 3.5, p. 10)

`zoom_seq`: for `ϕ` in the class on `V`, centres `z_n → z₀ ∈ V`, radii `r_n ↓ 0` and couplings `(h_n, h̄_n, f_n)` for `ϕ`
on `V` (any probability spaces), with `V_n = z_n + r_n A` (`A` bounded open, `K ⊆ A` compact):

  `P_n(∃ u, v ∈ K : D^ϕ(z_n + r_n u, z_n + r_n v; V_n) > D_{h_n}(z_n + r_n u, z_n + r_n v; V_n) + δ s_n) → 0`,

`s_n = r_n^{ξQ} e^{ξ h_{n, r_n}(z_n)}`.

**Proof.** The zoom bundle of PR-C5 (`mobZoom_bundle`, applied on `V_n`, whose zoomed set is `A`) turns the event into the
event of `core_seq` for the zoomed maps `ϕ_{z_n, r_n}` (→ the similarity `Dϕ(z₀) = σ(z₀) O`, C1), zoomed scales
(→ `σ(z₀)`), and the zoomed fields `h^{z_n, r_n} = h_n(z_n + r_n ·) − h_{n, r_n}(z_n)` (normalized: HDM
`isNormalizedLGF_recentAff`, `ae_sphereAvg_affineComp`), with the comparison domain `B = exhaustSet A m`; the passage from
`B` back to `A` is `exists_exhaust_prob`. The cover hypothesis of `core_seq` comes from the inverse zooms (C1
`tendstoLocallyUniformly_mobZoom_leftInverse`, `mobZoom_mobZoom_leftInverse`) through PR-C8's
`eventually_subset_image_of_inv`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {ξ Q : ℝ} {D : DistRd d → ContMetric d}

/-! ## `core_seq` with eventual hypotheses -/

theorem tendstoUniformlyOn_shift {α β : Type*} [PseudoMetricSpace β] {F : ℕ → α → β} {g : α → β} {s : Set α}
    (hF : TendstoUniformlyOn F g atTop s) (N : ℕ) : TendstoUniformlyOn (fun n => F (n + N)) g atTop s :=
  Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
    (tendsto_add_atTop_nat N).eventually (Metric.tendstoUniformlyOn_iff.1 hF ε hε)

/-- `core_seq` with all hypotheses on the maps, the cover and the couplings only eventual. -/
theorem core_seq_ev (hd : 2 ≤ d) (hD : IsStrongExpMetric d ξ Q D) (hsim : SimCovRd d ξ Q D) {lam : ℝ}
    (hlam : 0 < lam) (O : Rd d ≃ₗᵢ[ℝ] Rd d) {A B K : Set (Rd d)} (hA : IsOpen A)
    (hAb : Bornology.IsBounded A) (hB : IsOpen B) (hBA : closure B ⊆ A) (hK : IsCompact K) (hKB : K ⊆ B)
    {ϕ : ℕ → Rd d → Rd d} {σ : ℕ → Rd d → ℝ} {W : ℕ → Set (Rd d)}
    (hϕ : ∀ᶠ n in atTop, IsMobNbhd (ϕ n) (σ n) (W n) A)
    (hconv : TendstoUniformlyOn ϕ (simS lam O) atTop A) (hσ : TendstoUniformlyOn σ (fun _ => lam) atTop A)
    (hcov : ∀ᶠ n in atTop, simS lam O '' closure B ⊆ ϕ n '' A)
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {h hbar : ∀ n, Ω n → DistRd d} {f : ∀ n, Ω n → C(Rd d, ℝ)} (hh : ∀ n, IsNormalizedLGF (h n) (P n))
    (hhb : ∀ n, IsWholeSpaceLGF (hbar n) (P n)) (hf : ∀ n, Measurable (f n))
    (hc : ∀ᶠ n in atTop, ∀ᵐ ω ∂(P n), IsMobCoupling Q (ϕ n) (σ n) (W n) A (h n ω) (hbar n ω) (f n ω))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => P n {ω | ¬ ∀ u ∈ K, ∀ v ∈ K,
      mobMetric D (ϕ n) A (hbar n ω) (f n ω) u v ≤ (D (h n ω)).internal B u v + ENNReal.ofReal δ})
      atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hϕ.and (hcov.and hc))
  rw [← tendsto_add_atTop_iff_nat N]
  exact core_seq (Ω := fun n => Ω (n + N)) (P := fun n => P (n + N)) (h := fun n => h (n + N))
    (hbar := fun n => hbar (n + N)) (f := fun n => f (n + N)) (ϕ := fun n => ϕ (n + N))
    (σ := fun n => σ (n + N)) (W := fun n => W (n + N)) hd hD hsim hlam O hA hAb hB hBA hK hKB
    (fun n => (hN (n + N) (by omega)).1) (tendstoUniformlyOn_shift hconv N) (tendstoUniformlyOn_shift hσ N)
    (fun n => (hN (n + N) (by omega)).2.1) (fun n => hh (n + N)) (fun n => hhb (n + N)) (fun n => hf (n + N))
    (fun n => (hN (n + N) (by omega)).2.2) hδ

/-! ## Deterministic zoom facts -/

/-- `u ↦ z + r u` maps `A ⊆ B̄_R(0)` into `B̄_{rR}(z)`. -/
theorem image_affine_subset_closedBall {A : Set (Rd d)} {R : ℝ} (hR : A ⊆ closedBall 0 R) (z : Rd d) {r : ℝ}
    (hr : 0 ≤ r) : (fun a => z + r • a) '' A ⊆ closedBall z (r * R) := by
  rintro _ ⟨a, ha, rfl⟩
  have h1 := hR ha
  rw [mem_closedBall, dist_zero_right] at h1
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left h1 hr

theorem isOpen_image_affine {A : Set (Rd d)} (hA : IsOpen A) (z : Rd d) {r : ℝ} (hr : r ≠ 0) :
    IsOpen ((fun a => z + r • a) '' A) := by
  let e : Rd d ≃ₜ Rd d := (Homeomorph.smulOfNeZero r hr).trans (Homeomorph.addLeft z)
  exact e.isOpenMap A hA

theorem zoomSet_image_affine (A : Set (Rd d)) (z : Rd d) {r : ℝ} (hr : r ≠ 0) :
    zoomSet z r ((fun a => z + r • a) '' A) = A :=
  preimage_image_eq A ((add_right_injective z).comp (smul_right_injective _ hr))

/-- Eventually the zoomed domains `z_n + r_n A` lie in `V` (with their closures). -/
theorem eventually_closure_image_affine_subset {V : Set (Rd d)} (hV : IsOpen V) {z₀ : Rd d} (hz₀ : z₀ ∈ V)
    {A : Set (Rd d)} (hAb : Bornology.IsBounded A) {zs : ℕ → Rd d} (hzs : Tendsto zs atTop (𝓝 z₀))
    {rs : ℕ → ℝ} (hrs0 : ∀ n, 0 < rs n) (hrs : Tendsto rs atTop (𝓝 0)) :
    ∀ᶠ n in atTop, closure ((fun a => zs n + rs n • a) '' A) ⊆ V := by
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV z₀ hz₀
  obtain ⟨R, hR⟩ := hAb.subset_closedBall 0
  set R' : ℝ := max R 1
  have hR' : A ⊆ closedBall 0 R' := hR.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hR'0 : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h1 : ∀ᶠ n in atTop, dist (zs n) z₀ < ε / 2 := hzs (ball_mem_nhds z₀ (half_pos hε))
  have h2 : ∀ᶠ n in atTop, rs n < ε / 2 / R' := by
    have := hrs (Iio_mem_nhds (div_pos (half_pos hε) hR'0))
    exact this
  filter_upwards [h1, h2] with n hn1 hn2
  refine (closure_minimal (image_affine_subset_closedBall hR' (zs n) (hrs0 n).le) isClosed_closedBall).trans ?_
  intro x hx
  apply hεV
  rw [mem_closedBall] at hx
  rw [mem_ball]
  have : rs n * R' < ε / 2 := by rwa [lt_div_iff₀ hR'0] at hn2
  calc dist x z₀ ≤ dist x (zs n) + dist (zs n) z₀ := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- **The cover from inverse zooms**: every compact subset of `S(A)` (`S = Dϕ(z₀) = σ(z₀) O`) is eventually covered by
the zoomed images `ϕ_{z_n, r_n}(A)`. -/
theorem eventually_subset_mobZoom_image {ϕ : Rd d → Rd d} {σ : Rd d → ℝ} {W V : Set (Rd d)}
    (hϕ : IsMobNbhd ϕ σ W V) {z₀ : Rd d} (hz₀W : z₀ ∈ W) {O : Rd d ≃ₗᵢ[ℝ] Rd d}
    (hO : fderiv ℝ ϕ z₀ = σ z₀ • O.toLinearIsometry.toContinuousLinearMap) {zs : ℕ → Rd d} {rs : ℕ → ℝ}
    (hzs : Tendsto zs atTop (𝓝 z₀)) (hrs : Tendsto rs atTop (𝓝[≠] 0)) {A : Set (Rd d)} (hA : IsOpen A)
    (hAb : Bornology.IsBounded A) {L : Set (Rd d)} (hL : IsCompact L) (hLA : L ⊆ simS (σ z₀) O '' A) :
    ∀ᶠ n in atTop, L ⊆ mobZoom ϕ (zs n) (rs n) '' A := by
  obtain ⟨ψ, hψ⟩ := hϕ.exists_leftInverse
  obtain ⟨E, hE⟩ := hϕ.exists_fderiv_equiv hz₀W
  set lam : ℝ := σ z₀ with hlamdef
  have hlam : 0 < lam := hϕ.scale_pos z₀ hz₀W
  have hlam0 : lam ≠ 0 := hlam.ne'
  let S : Rd d ≃ₜ Rd d :=
    { toEquiv := simSEquiv hlam0 O
      continuous_toFun := continuous_simS lam O
      continuous_invFun := continuous_simSInv lam O }
  have hEapp : ∀ x, E x = simS lam O x := fun x => by
    have : E x = fderiv ℝ ϕ z₀ x := by rw [← hE]; rfl
    rw [this, hO]
    rfl
  have hEsymm : (⇑E.symm : Rd d → Rd d) = ⇑S.symm := by
    funext y
    apply E.injective
    rw [E.apply_symm_apply, hEapp]
    exact (simS_simSInv hlam0 O y).symm
  have hφ : TendstoLocallyUniformlyOn (fun n => mobZoom ψ (ϕ (zs n)) (rs n)) S.symm atTop (S '' A) := by
    have := (hϕ.tendstoLocallyUniformly_mobZoom_leftInverse hψ hz₀W hE hzs hrs).tendstoLocallyUniformlyOn
      (s := S '' A)
    rwa [hEsymm] at this
  -- the right-inverse identity, eventually
  obtain ⟨R, hR⟩ := hAb.subset_closedBall 0
  set R' : ℝ := max R 1
  have hR'0 : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hSA : ∀ x ∈ S '' A, ‖x‖ ≤ lam * R' := by
    rintro _ ⟨a, ha, rfl⟩
    have h1 := hR ha
    rw [mem_closedBall, dist_zero_right] at h1
    show ‖lam • O a‖ ≤ lam * R'
    rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) hlam.le
  have himgW : IsOpen (ϕ '' W) := hϕ.isOpen_image hϕ.isOpen_W subset_rfl
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 himgW (ϕ z₀) (mem_image_of_mem ϕ hz₀W)
  have hϕc : Tendsto (fun n => ϕ (zs n)) atTop (𝓝 (ϕ z₀)) :=
    (hϕ.contDiffAt hz₀W).continuousAt.tendsto.comp hzs
  have hrs0 : Tendsto rs atTop (𝓝 0) := hrs.mono_right nhdsWithin_le_nhds
  have e1 : ∀ᶠ n in atTop, dist (ϕ (zs n)) (ϕ z₀) < ε / 2 := hϕc (ball_mem_nhds _ (half_pos hε))
  have e2 : ∀ᶠ n in atTop, |rs n| < ε / 2 / (lam * R') := by
    have := hrs0 (ball_mem_nhds 0 (div_pos (half_pos hε) (mul_pos hlam hR'0)))
    filter_upwards [this] with n hn
    simpa [Real.dist_eq] using hn
  have e3 : ∀ᶠ n in atTop, zs n ∈ W := hzs (hϕ.isOpen_W.mem_nhds hz₀W)
  have e4 : ∀ᶠ n in atTop, rs n ≠ 0 := hrs self_mem_nhdsWithin
  have hinv : ∀ᶠ n in atTop, ∀ x ∈ S '' A, mobZoom ϕ (zs n) (rs n) (mobZoom ψ (ϕ (zs n)) (rs n) x) = x := by
    filter_upwards [e1, e2, e3, e4] with n hn1 hn2 hn3 hn4 x hx
    refine hϕ.mobZoom_mobZoom_leftInverse hψ hn3 hn4 (hεW ?_)
    rw [mem_ball]
    have hx' := hSA x hx
    have h1 : ‖rs n • x‖ < ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have h2 : |rs n| * (lam * R') < ε / 2 := by rwa [lt_div_iff₀ (mul_pos hlam hR'0)] at hn2
      calc |rs n| * ‖x‖ ≤ |rs n| * (lam * R') := mul_le_mul_of_nonneg_left hx' (abs_nonneg _)
        _ < ε / 2 := h2
    calc dist (ϕ (zs n) + rs n • x) (ϕ z₀) ≤ dist (ϕ (zs n) + rs n • x) (ϕ (zs n)) + dist (ϕ (zs n)) (ϕ z₀) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          rw [dist_eq_norm, add_sub_cancel_left]
          exact add_lt_add h1 hn1
      _ = ε := by ring
  exact eventually_subset_image_of_inv hA S (fun n => mobZoom ϕ (zs n) (rs n))
    (fun n => mobZoom ψ (ϕ (zs n)) (rs n)) hinv hφ L hL hLA

/-- The zoomed field `h(z + r ·) − h_r(z)` is a normalized whole-space LGF. -/
theorem isNormalizedLGF_zoomField (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) {r : ℝ} (hr : 0 < r) (z : Rd d)
    (hz : IsWholeSpaceLGF (fun ω => HigherDimLQGMetric.addConst (affineComp r z (h ω)) (-sphereAvg (h ω) r z)) P) :
    IsNormalizedLGF (fun ω => HigherDimLQGMetric.addConst (affineComp r z (h ω)) (-sphereAvg (h ω) r z)) P := by
  refine ⟨hz, ?_⟩
  filter_upwards [(isNormalizedLGF_recentAff hd hh hr z).2, hh.ae_sphereAvg_affineComp hd hr z one_pos 0]
    with ω h1 h2
  simp only [mul_one, smul_zero, zero_add] at h2
  simp only [recentAff, h2] at h1
  exact h1

/-- the deterministic rescaling step of the zoom identity -/
theorem le_of_zoom_identity {a : ℝ} (ha : 0 < a) {Xm XD Ym YD : ℝ≥0∞} (hm : Ym = ENNReal.ofReal a * Xm)
    (hD : YD = ENNReal.ofReal a * XD) {δ : ℝ} (h : Ym ≤ YD + ENNReal.ofReal δ) :
    Xm ≤ XD + ENNReal.ofReal (δ * a⁻¹) := by
  have hc0 : ENNReal.ofReal a ≠ 0 := by simpa using ha
  have hct : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← ENNReal.mul_le_mul_iff_right hc0 hct, mul_add, ← ENNReal.ofReal_mul ha.le, ← hm, ← hD]
  convert h using 3
  field_simp

theorem zoom_factor_inv {r : ℝ} (hr : 0 < r) (x s : ℝ) :
    (r ^ (-x) * Real.exp (-s))⁻¹ = r ^ x * Real.exp s := by
  rw [mul_inv, Real.rpow_neg hr.le, inv_inv, Real.exp_neg, inv_inv]

/-! ## The sequential statement in original coordinates -/

set_option maxHeartbeats 800000 in
/-- **[C] Cor 3.5, one-sided, along sequences** `z_n → z₀ ∈ V`, `r_n ↓ 0`, uniformly over couplings. -/
theorem zoom_seq (hd : 2 ≤ d) (hD : IsStrongExpMetric d ξ Q D) (hsim : SimCovRd d ξ Q D)
    {ϕ : Rd d → Rd d} {σ : Rd d → ℝ} {W V : Set (Rd d)} (hϕ : IsMobNbhd ϕ σ W V)
    {A K : Set (Rd d)} (hA : IsOpen A) (hAb : Bornology.IsBounded A) (hK : IsCompact K) (hKA : K ⊆ A)
    {z₀ : Rd d} (hz₀ : z₀ ∈ V) {zs : ℕ → Rd d} (hzs : Tendsto zs atTop (𝓝 z₀))
    {rs : ℕ → ℝ} (hrs0 : ∀ n, 0 < rs n) (hrs : Tendsto rs atTop (𝓝 0))
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {h hbar : ∀ n, Ω n → DistRd d} {f : ∀ n, Ω n → C(Rd d, ℝ)}
    (hh : ∀ n, IsWholeSpaceLGF (h n) (P n)) (hhb : ∀ n, IsWholeSpaceLGF (hbar n) (P n))
    (hf : ∀ n, Measurable (f n)) (hc : ∀ n, ∀ᵐ ω ∂(P n), IsMobCoupling Q ϕ σ W V (h n ω) (hbar n ω) (f n ω))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => P n {ω | ¬ ∀ u ∈ K, ∀ v ∈ K,
      mobMetric D ϕ ((fun a => zs n + rs n • a) '' A) (hbar n ω) (f n ω) (zs n + rs n • u) (zs n + rs n • v) ≤
        (D (h n ω)).internal ((fun a => zs n + rs n • a) '' A) (zs n + rs n • u) (zs n + rs n • v) +
          ENNReal.ofReal (δ * (rs n ^ (ξ * Q) * Real.exp (ξ * sphereAvg (h n ω) (rs n) (zs n))))})
      atTop (𝓝 0) := by
  have hz₀W : z₀ ∈ W := hϕ.subset hz₀
  set lam : ℝ := σ z₀ with hlamdef
  have hlam : 0 < lam := hϕ.scale_pos z₀ hz₀W
  obtain ⟨O, hO⟩ := hϕ.exists_linearIsometryEquiv hz₀W
  have hrs' : Tendsto rs atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hrs, Eventually.of_forall fun n => (hrs0 n).ne'⟩
  -- the zoomed objects
  obtain ⟨V', hV'def⟩ : ∃ V' : ℕ → Set (Rd d), V' = fun n => (fun a => zs n + rs n • a) '' A := ⟨_, rfl⟩
  have hV'o : ∀ n, IsOpen (V' n) := fun n => by rw [hV'def]; exact isOpen_image_affine hA (zs n) (hrs0 n).ne'
  have hzA : ∀ n, zoomSet (zs n) (rs n) (V' n) = A := fun n => by
    rw [hV'def]; exact zoomSet_image_affine A (zs n) (hrs0 n).ne'
  have hsubV : ∀ᶠ n in atTop, V' n ⊆ V := by
    filter_upwards [eventually_closure_image_affine_subset hϕ.isOpen_V hz₀ hAb hzs hrs0 hrs] with n hn
    rw [hV'def]
    exact subset_closure.trans hn
  have hcV' : ∀ n, V' n ⊆ V → ∀ᵐ ω ∂(P n), IsMobCoupling Q ϕ σ W (V' n) (h n ω) (hbar n ω) (f n ω) :=
    fun n hn => (hc n).mono fun ω hω g τg hg hτ => hω g τg (hg.trans (image_mono hn)) hτ
  -- the zoomed fields on every `n` (bundle on `V`)
  have hbV := fun n => mobZoom_bundle hD hϕ (hh n) (hhb n) (hf n) (hc n) (zs n) (hrs0 n)
  have hhz : ∀ n, IsNormalizedLGF (fun ω => HigherDimLQGMetric.addConst (affineComp (rs n) (zs n) (h n ω))
      (-sphereAvg (h n ω) (rs n) (zs n))) (P n) := fun n =>
    isNormalizedLGF_zoomField hd (hh n) (hrs0 n) (zs n) (hbV n).2.1
  -- convergence of the zoomed maps and scales
  have hconv : TendstoUniformlyOn (fun n => mobZoom ϕ (zs n) (rs n)) (simS lam O) atTop A := by
    have e : simS lam O = ⇑(σ z₀ • O.toLinearIsometry.toContinuousLinearMap) := by ext1 u; rfl
    rw [e, ← hO]
    exact hϕ.tendstoUniformlyOn_mobZoom hz₀W hzs hrs' hAb
  have hσc : TendstoUniformlyOn (fun n u => σ (zs n + rs n • u)) (fun _ => lam) atTop A :=
    hϕ.tendstoUniformlyOn_zoomScale hz₀W hzs hrs hAb
  -- the estimate
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨m, hKm, hexh⟩ := exists_exhaust_prob hd hD hA hK hKA (half_pos hδ) (ENNReal.half_pos hη.ne')
  set B : Set (Rd d) := exhaustSet A m with hBdef
  have hBo : IsOpen B := isOpen_exhaustSet A m
  have hBA : closure B ⊆ A := closure_exhaustSet_subset A m
  have hclB : IsCompact (closure B) := Metric.isCompact_of_isClosed_isBounded isClosed_closure (hAb.subset hBA)
  have hcov : ∀ᶠ n in atTop, simS lam O '' closure B ⊆ mobZoom ϕ (zs n) (rs n) '' A :=
    eventually_subset_mobZoom_image hϕ hz₀W hO hzs hrs' hA hAb (hclB.image (continuous_simS lam O))
      (image_mono hBA)
  have hcore := core_seq_ev (ϕ := fun n => mobZoom ϕ (zs n) (rs n)) (σ := fun n u => σ (zs n + rs n • u))
    (W := fun n => zoomSet (zs n) (rs n) W) (P := P)
    (h := fun n ω => HigherDimLQGMetric.addConst (affineComp (rs n) (zs n) (h n ω)) (-sphereAvg (h n ω) (rs n) (zs n)))
    (hbar := fun n ω => affineComp (rs n) (ϕ (zs n)) (hbar n ω))
    (f := fun n ω => zoomCont (f n ω) (ϕ (zs n)) (rs n) (-sphereAvg (h n ω) (rs n) (zs n)))
    hd hD hsim hlam O hA hAb hBo hBA hK hKm
    (hsubV.mono fun n hn => by
      have := (mobZoom_bundle hD (hϕ.mono (hV'o n) hn) (hh n) (hhb n) (hf n) (hcV' n hn) (zs n) (hrs0 n)).1
      rwa [hzA n] at this)
    hconv hσc hcov hhz (fun n => (hbV n).2.2.1) (fun n => (hbV n).2.2.2.1)
    (hsubV.mono fun n hn => by
      have := (mobZoom_bundle hD (hϕ.mono (hV'o n) hn) (hh n) (hhb n) (hf n) (hcV' n hn) (zs n) (hrs0 n)).2.2.2.2.1
      rwa [hzA n] at this)
    (half_pos hδ)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hcore (η / 2) (ENNReal.half_pos hη.ne'), hsubV] with n hn1 hnV
  obtain ⟨-, -, -, -, -, hmob, hint⟩ :=
    mobZoom_bundle hD (hϕ.mono (hV'o n) hnV) (hh n) (hhb n) (hf n) (hcV' n hnV) (zs n) (hrs0 n)
  rw [hzA n] at hmob
  have hincl : {ω | ¬ ∀ u ∈ K, ∀ v ∈ K,
      mobMetric D ϕ ((fun a => zs n + rs n • a) '' A) (hbar n ω) (f n ω) (zs n + rs n • u) (zs n + rs n • v) ≤
        (D (h n ω)).internal ((fun a => zs n + rs n • a) '' A) (zs n + rs n • u) (zs n + rs n • v) +
          ENNReal.ofReal (δ * (rs n ^ (ξ * Q) * Real.exp (ξ * sphereAvg (h n ω) (rs n) (zs n))))} ≤ᵐ[P n]
      {ω | ¬ ∀ u ∈ K, ∀ v ∈ K,
        mobMetric D (mobZoom ϕ (zs n) (rs n)) A (affineComp (rs n) (ϕ (zs n)) (hbar n ω))
          (zoomCont (f n ω) (ϕ (zs n)) (rs n) (-sphereAvg (h n ω) (rs n) (zs n))) u v ≤
        (D (HigherDimLQGMetric.addConst (affineComp (rs n) (zs n) (h n ω))
          (-sphereAvg (h n ω) (rs n) (zs n)))).internal B u v + ENNReal.ofReal (δ / 2)} ∪
      {ω | ¬ ∀ u ∈ K, ∀ v ∈ K,
        (D (HigherDimLQGMetric.addConst (affineComp (rs n) (zs n) (h n ω))
          (-sphereAvg (h n ω) (rs n) (zs n)))).internal B u v ≤
        (D (HigherDimLQGMetric.addConst (affineComp (rs n) (zs n) (h n ω))
          (-sphereAvg (h n ω) (rs n) (zs n)))).internal A u v + ENNReal.ofReal (δ / 2)} := by
    filter_upwards [hmob, hint] with ω hmobω hintω hbad
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
    obtain ⟨hgood1, hgood2⟩ := hnot
    apply hbad
    intro u hu v hv
    have ha : 0 < rs n ^ (-(ξ * Q)) * Real.exp (-(ξ * sphereAvg (h n ω) (rs n) (zs n))) :=
      mul_pos (Real.rpow_pos_of_pos (hrs0 n) _) (Real.exp_pos _)
    have hint' := hintω (V' n) u v
    rw [hzA n] at hint'
    simp only [hV'def] at hint'
    have hmob' := hmobω u v
    simp only [hV'def] at hmob'
    have hsum := (hgood1 u hu v hv).trans (add_le_add (hgood2 u hu v hv) le_rfl)
    rw [add_assoc, ← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves] at hsum
    have key := le_of_zoom_identity ha hmob' hint' hsum
    rw [zoom_factor_inv (hrs0 n)] at key
    exact key
  calc P n _ ≤ P n (_ ∪ _) := measure_mono_ae hincl
    _ ≤ _ + _ := measure_union_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add hn1 (hexh (hhz n)).le
    _ = η := ENNReal.add_halves η

end SmallParameterAllDim.Mob
