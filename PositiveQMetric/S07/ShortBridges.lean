import PositiveQMetric.S07.BridgeMoments
import PositiveQMetric.S07.ShortBridgeAssembly
import PositiveQMetric.S07.BufferedPairs
import PositiveQMetric.S07.NormalizedPointMoments

/-!
# SV-07.14–15: deterministic short bridges, Lemma 7.5 / (7.7)

Paper §7, Lemma 7.5 and (7.7), text lines 1624–1646 (PDF pp. 30–31).

* `bridge_moment_ge_cutoff_of_point` (SV-07.14): for `n ≥ k ≥ k₀` and
  deterministic `x,y ∈ V₀` with `2^{-k} ≤ |x-y| < 2^{-k+1}`,
  `E[(Dₙ(x,y;B₂)/Bₙ)^p] ≤ C 2^{-κk}`, `κ = p(ξQ-δ₀) - p²ξ²/2`.
  The fine distance is the radial template `(0,v;B_L)` at scale `2^{-k}`,
  whose normalized `p`-moment is SV-07.7; the coarse local supremum uses
  the fixed-enlargement Gaussian estimate (Lemma 2.5); independence and
  the B ratio of SV-07.5 give the product.
* `bridge_below_cutoff` (first case of SV-07.15): for `|x-y| ≤ 2^{-n}`,
  the straight segment in `B₂` gives `C |x-y|^p 2^{(p-κ)n}`, using the
  fixed-radius terminal Gaussian bound for `Xₙ` and the ratio at `t = 0`.
* `deterministic_short_bridges_of_point` (SV-07.15): `≤ M |x-y|^β`,
  `β = min(p,κ)`, given the point moments of SV-07.7 on the radial
  template and on the separated compact pair family.
* `deterministic_short_bridges` and `bridge_moment_ge_cutoff`: the same
  with SV-07.7 (`normalized_point_moment_of_ratio`) discharging both
  point-moment premises.

Here `B₂ = HigherDimLFPP.cube d = (-2,2)^d`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric

/-- The rescaled displacement `v = 2^k (y-x)` of a dyadic pair. -/
private theorem dyadic_displacement {d : ℕ} {x y : Space d} {k : ℕ}
    (hlo : pow2 (-(k:ℝ)) ≤ dist x y) (hhi : dist x y < pow2 (-(k:ℝ)+1)) :
    let v : Space d := pow2 (k:ℝ) • (y - x)
    x + rscale k • v = y ∧ 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 := by
  intro v
  have hk : pow2 (-(k:ℝ)) * pow2 (k:ℝ) = 1 := by
    rw [← pow2_add]; simp
  have hnorm : ‖v‖ = pow2 (k:ℝ) * dist x y := by
    simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos (pow2_pos _), dist_eq_norm,
      norm_sub_rev]
  refine ⟨?_, ?_, ?_⟩
  · simp only [v, smul_smul, rscale_eq_pow2_neg, hk, one_smul, add_sub_cancel]
  · rw [hnorm]
    calc (1:ℝ) = pow2 (k:ℝ) * pow2 (-(k:ℝ)) := by rw [mul_comm, hk]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (pow2_pos _).le
  · rw [hnorm]
    have h2 : pow2 (k:ℝ) * pow2 (-(k:ℝ)+1) = 2 := by
      rw [← pow2_add]; norm_num [pow2]
    calc pow2 (k:ℝ) * dist x y ≤ pow2 (k:ℝ) * pow2 (-(k:ℝ)+1) :=
          mul_le_mul_of_nonneg_left hhi.le (pow2_pos _).le
      _ = 2 := h2

/-- **SV-07.14** given the radial-template point moment of SV-07.7. -/
theorem bridge_moment_ge_cutoff_of_point
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (X : ℕ → Space d → Ω → ℝ) (hX : ∀ n ω, Continuous (fun z => X n z ω))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hSplit : S02ExactIndependentSplitInput P X hX G F)
    (hLocal : S02FixedCutoffLocalMomentInput P X G)
    {ξ p Q δ L K H : ℝ} (hξ : 0 < ξ) (hp : 0 < p) (hL : 4 < L)
    (hK : 1 ≤ K) (hH : 0 < H)
    (B : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    (hratio : ∀ j k : ℕ, B j/B (j+k) ≤ K*pow2 ((1-ξ*Q+δ)*k))
    (hPoint : ∀ j : ℕ, ∀ v : Space d, 1 ≤ ‖v‖ → ‖v‖ ≤ 2 →
      Integrable (fun ω =>
        (HigherDimLFPP.lfppDistOn ξ (fun z => X j z ω)
          (HigherDimLFPP.DGZ.obox 0 L) 0 v / B j)^p) P ∧
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (fun z => X j z ω)
        (HigherDimLFPP.DGZ.obox 0 L) 0 v / B j)^p ∂P) ≤ H)
    {V0 : Set (Space d)} (hcompact : IsCompact V0)
    (hinside : V0 ⊆ HigherDimLFPP.cube d) :
    ∃ k0 : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, k ≤ n → k0 ≤ k →
      ∀ x ∈ V0, ∀ y ∈ V0,
      pow2 (-(k:ℝ)) ≤ dist x y → dist x y < pow2 (-(k:ℝ)+1) →
      Integrable (fun ω => (HigherDimLFPP.lfppDistOn ξ (fun z => X n z ω)
        (HigherDimLFPP.cube d) x y / B n)^p) P ∧
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (fun z => X n z ω)
        (HigherDimLFPP.cube d) x y / B n)^p ∂P) ≤
          C*pow2 (-(p*(ξ*Q-δ)-p^2*ξ^2/2)*k) := by
  obtain ⟨C, hC, hscale⟩ := short_bridge_scale_moment X hX G F hSplit hLocal hξ hp hL
    hK hH B hB hratio hPoint
  obtain ⟨k0, hk0⟩ := compact_local_cubes_inside hcompact hinside
    (show 0 < L by linarith)
  refine ⟨k0, C, hC, ?_⟩
  intro n k hkn hk0k x hx y hy hlo hhi
  obtain ⟨hrv, hv1, hv2⟩ := dyadic_displacement hlo hhi
  have hVU : (fun z => x+rscale k • z) '' HigherDimLFPP.DGZ.obox (0 : Space d) L ⊆
      HigherDimLFPP.cube d := by
    refine (bridge_local_image_subset x k).trans ?_
    rw [rscale_eq_pow2_neg]
    exact hk0 k hk0k x hx
  have h := hscale (n-k) k x _ hv1 hv2 (HigherDimLFPP.cube d)
    (HigherDimLFPP.isOpen_cube d) hVU
  rw [Nat.sub_add_cancel hkn, hrv] at h
  exact h

/-- **SV-07.15, below the cutoff.** If `|x-y| ≤ 2^{-n}`, the straight
segment in the convex cube `B₂` and the fixed-radius terminal Gaussian
estimate for `Xₙ` give `C |x-y|^p 2^{(p-κ)n}`, using the B ratio at `t=0`. -/
theorem bridge_below_cutoff
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (X : ℕ → Ω → C(Space d, ℝ)) (hXm : ∀ n, Measurable (X n))
    (G : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hLocal : S02FixedCutoffLocalMomentInput P (fun n x ω => X n ω x) G)
    {ξ p Q δ K : ℝ} (hξ : 0 < ξ) (hp : 0 < p) (hK : 0 ≤ K)
    (B : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    (hratio : ∀ j k : ℕ, B j/B (j+k) ≤ K*pow2 ((1-ξ*Q+δ)*k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ x ∈ HigherDimLFPP.cube d,
      ∀ y ∈ HigherDimLFPP.cube d, dist x y ≤ pow2 (-(n:ℝ)) →
      Integrable (fun ω => (HigherDimLFPP.lfppDistOn ξ (X n ω)
        (HigherDimLFPP.cube d) x y / B n)^p) P ∧
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (X n ω)
        (HigherDimLFPP.cube d) x y / B n)^p ∂P) ≤
          C * (dist x y)^p * pow2 ((p - (p*(ξ*Q-δ)-p^2*ξ^2/2))*n) := by
  obtain ⟨Cg, hCg, _, hTerm⟩ := hLocal (p*ξ) 1 (mul_pos hp hξ) one_pos
  have hB0 : 0 < B 0 := hB 0
  refine ⟨Cg*(K/B 0)^p + 1, by positivity, ?_⟩
  intro n x hx y hy hxy
  set S : Ω → ℝ := fun ω => ⨆ z : HigherDimLFPP.Osc.box x (1 * rscale n), X n ω z with hS
  obtain ⟨hSi, hSb⟩ := hTerm n x
  have hSmeas : Measurable S := by
    have := measurable_bridgeLocalSup x one_pos n
    exact this.comp (hXm n)
  -- the segment lies in the local cutoff box and in the cube
  have hseg : MapsTo (HigherDimLFPP.segPath x y) (Icc 0 1) (HigherDimLFPP.cube d) :=
    HigherDimLFPP.mapsTo_segPath (HigherDimLFPP.convex_cube d) hx hy
  have hsegbox : ∀ t ∈ Icc (0:ℝ) 1,
      HigherDimLFPP.segPath x y t ∈ HigherDimLFPP.Osc.box x (1 * rscale n) := by
    intro t ht i
    simp only [HigherDimLFPP.segPath, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1, one_mul]
    have hi : |y i - x i| ≤ ‖y - x‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i
    have hyx : ‖y - x‖ ≤ rscale n := by
      rw [← dist_eq_norm, dist_comm, rscale_eq_pow2_neg]; exact hxy
    nlinarith [abs_nonneg (y i - x i), ht.2]
  have hpath : ∀ ω, HigherDimLFPP.lfppDistOn ξ (X n ω) (HigherDimLFPP.cube d) x y ≤
      Real.exp (ξ * S ω) * dist x y := by
    intro ω
    exact internal_distance_le_segment_sup hξ.le (X n ω).continuous hseg
      (fun t ht => le_bridgeLocalSup (A := 1) n (X n ω) (hsegbox t ht))
  -- inverse envelope at the cutoff
  have hinv : (B n)⁻¹ ≤ (K/B 0)*pow2 ((1-ξ*Q+δ)*n) := by
    have hr := hratio 0 n
    rw [Nat.zero_add] at hr
    calc (B n)⁻¹ = (B 0/B n)/B 0 := by field_simp [(hB 0).ne', (hB n).ne']
      _ ≤ (K*pow2 ((1-ξ*Q+δ)*n))/B 0 := div_le_div_of_nonneg_right hr (hB 0).le
      _ = _ := by ring
  set D : Ω → ℝ := fun ω =>
    HigherDimLFPP.lfppDistOn ξ (X n ω) (HigherDimLFPP.cube d) x y / B n with hD
  have hD0 : ∀ ω, 0 ≤ D ω := fun ω =>
    div_nonneg (HigherDimLFPP.lfppDistOn_nonneg _ _ _ _ _) (hB n).le
  have hDm : Measurable D :=
    ((HigherDimLFPP.measurable_lfppDistOn_continuousMap (HigherDimLFPP.isOpen_cube d) ξ
      x y).comp (hXm n)).div_const _
  set c : ℝ := (dist x y)^p * ((K/B 0)*pow2 ((1-ξ*Q+δ)*n))^p with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hpow : ∀ ω, (D ω)^p ≤ c * Real.exp (p*ξ*S ω) := by
    intro ω
    have h1 : D ω ≤ dist x y * ((K/B 0)*pow2 ((1-ξ*Q+δ)*n)) * Real.exp (ξ * S ω) := by
      calc D ω = HigherDimLFPP.lfppDistOn ξ (X n ω) (HigherDimLFPP.cube d) x y *
            (B n)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (Real.exp (ξ * S ω) * dist x y) * ((K/B 0)*pow2 ((1-ξ*Q+δ)*n)) :=
          mul_le_mul (hpath ω) hinv (inv_pos.mpr (hB n)).le (by positivity)
        _ = _ := by ring
    calc (D ω)^p ≤ (dist x y * ((K/B 0)*pow2 ((1-ξ*Q+δ)*n)) * Real.exp (ξ * S ω))^p :=
          Real.rpow_le_rpow (hD0 ω) h1 hp.le
      _ = c * Real.exp (p*ξ*S ω) := by
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
            Real.mul_rpow dist_nonneg (by positivity), ← Real.exp_mul, hc]
          congr 2; ring
  have hmaj : Integrable (fun ω => c * Real.exp (p*ξ*S ω)) P := hSi.const_mul c
  have hDi : Integrable (fun ω => (D ω)^p) P := hmaj.mono'
    (hDm.pow_const p).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hD0 ω) _)]
      exact hpow ω)
  refine ⟨hDi, ?_⟩
  have hexp : Cg * (2:ℝ)^((p*ξ)^2*n/2) = Cg * pow2 (p^2*ξ^2*n/2) := by
    rw [pow2]; congr 2; ring
  calc (∫ ω, (D ω)^p ∂P) ≤ ∫ ω, c * Real.exp (p*ξ*S ω) ∂P :=
        integral_mono_ae hDi hmaj (Filter.Eventually.of_forall hpow)
    _ = c * ∫ ω, Real.exp (p*ξ*S ω) ∂P := integral_const_mul _ _
    _ ≤ c * (Cg * pow2 (p^2*ξ^2*n/2)) := by
        rw [← hexp]; exact mul_le_mul_of_nonneg_left hSb hc0
    _ = Cg*(K/B 0)^p * (dist x y)^p *
          (pow2 ((1-ξ*Q+δ)*n))^p * pow2 (p^2*ξ^2*n/2) := by
        rw [hc, Real.mul_rpow (div_nonneg hK (hB 0).le) (pow2_pos _).le]; ring
    _ = Cg*(K/B 0)^p * (dist x y)^p *
          pow2 ((p - (p*(ξ*Q-δ)-p^2*ξ^2/2))*n) := by
        rw [pow2_rpow, mul_assoc _ (pow2 _), ← pow2_add]
        congr 2; ring
    _ ≤ (Cg*(K/B 0)^p + 1) * (dist x y)^p *
          pow2 ((p - (p*(ξ*Q-δ)-p^2*ξ^2/2))*n) := by
        gcongr; linarith

/-- **SV-07.15, (7.7)**, given the two point-moment inputs of SV-07.7:
the radial template `(0,v;B_L)` and the separated compact pair family in
`B₂`. Here `β = min(p,κ)`. -/
theorem deterministic_short_bridges_of_point
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (X : ℕ → Ω → C(Space d, ℝ)) (hXm : ∀ n, Measurable (X n))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hSplit : S02ExactIndependentSplitInput P (fun n x ω => X n ω x)
      (fun n ω => (X n ω).continuous) G F)
    (hLocal : S02FixedCutoffLocalMomentInput P (fun n x ω => X n ω x) G)
    {ξ p Q δ L K H : ℝ} (hξ : 0 < ξ) (hp : 0 < p) (hL : 4 < L)
    (hK : 1 ≤ K) (hH : 0 < H) (hκ : 0 < p*(ξ*Q-δ)-p^2*ξ^2/2)
    (B : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    (hratio : ∀ j k : ℕ, B j/B (j+k) ≤ K*pow2 ((1-ξ*Q+δ)*k))
    (hPoint : ∀ j : ℕ, ∀ v : Space d, 1 ≤ ‖v‖ → ‖v‖ ≤ 2 →
      Integrable (fun ω =>
        (HigherDimLFPP.lfppDistOn ξ (X j ω)
          (HigherDimLFPP.DGZ.obox 0 L) 0 v / B j)^p) P ∧
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (X j ω)
        (HigherDimLFPP.DGZ.obox 0 L) 0 v / B j)^p ∂P) ≤ H)
    {V0 : Set (Space d)} (hcompact : IsCompact V0)
    (hinside : V0 ⊆ HigherDimLFPP.cube d)
    (hFar : ∀ s : ℝ, 0 < s → ∃ Hs : ℝ, ∀ n : ℕ, ∀ x ∈ V0, ∀ y ∈ V0, s ≤ dist x y →
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (X n ω)
        (HigherDimLFPP.cube d) x y / B n)^p ∂P) ≤ Hs) :
    ∃ β M : ℝ, 0 < β ∧ 0 < M ∧ β = min p (p*(ξ*Q-δ)-p^2*ξ^2/2) ∧
      ∀ n : ℕ, ∀ x ∈ V0, ∀ y ∈ V0,
        (∫ ω, (HigherDimLFPP.lfppDistOn ξ (X n ω)
          (HigherDimLFPP.cube d) x y / B n)^p ∂P) ≤ M * (dist x y)^β := by
  set κ : ℝ := p*(ξ*Q-δ)-p^2*ξ^2/2 with hκdef
  obtain ⟨k0, C1, hC1, hnear⟩ := bridge_moment_ge_cutoff_of_point
    (fun n x ω => X n ω x) (fun n ω => (X n ω).continuous) G F hSplit hLocal hξ hp hL
    hK hH B hB hratio hPoint hcompact hinside
  obtain ⟨C2, hC2, hbelow⟩ := bridge_below_cutoff X hXm G hLocal hξ hp
    (by linarith : (0:ℝ) ≤ K) B hB hratio
  obtain ⟨Hs, hHs⟩ := hFar (pow2 (-(k0:ℝ))) (pow2_pos _)
  obtain ⟨M, hM, hbound⟩ := deterministic_short_bridges_of_scale_bounds P
    (fun n x ω => X n ω x) ξ B (V0 := V0) hp hκ (add_pos hC1 hC2)
    (lt_of_lt_of_le one_pos (le_max_left 1 Hs)) k0
    (fun n x _ => by
      simp only [HigherDimLFPP.lfppDistOn_self, zero_div, Real.zero_rpow hp.ne',
        integral_zero])
    (fun n k hk0k hkn x hx y hy hlo hhi =>
      ((hnear n k hkn hk0k x hx y hy hlo hhi).2).trans
        (mul_le_mul_of_nonneg_right (by linarith) (pow2_pos _).le))
    (fun n x hx y hy hxy =>
      ((hbelow n x (hinside hx) y (hinside hy) hxy).2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
          (Real.rpow_nonneg dist_nonneg _)) (pow2_pos _).le))
    (fun n x hx y hy hfar => (hHs n x hx y hy hfar).trans (le_max_right _ _))
  exact ⟨min p κ, M, lt_min hp hκ, hM, rfl, hbound⟩

/-- The separated compact pair family inherits the uniform `p`-moment of
SV-07.7 (`normalized_point_moment_of_ratio`). -/
theorem separated_pair_point_moment
    {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (H X : ℕ → Ω → C(Space d, ℝ)) (hHm : ∀ r, Measurable (H r))
    (hXm : ∀ r, Measurable (X r))
    {ξ Q p δ K : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hp : 0 < p) (hp8 : p < 1/8)
    (hδ : δ < ξ*Q - 2*p*ξ^2) (hK : 0 ≤ K)
    (hLocalSup : E21LocalSupMomentInput P (fun k x ω => H k ω x) (fun k x ω => X k ω x))
    (hSup : S02GlobalSupMomentInput P H X)
    (hRaw : S04RawCoreConstructionInput P H X ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => X n ω x) ξ p Q)
    (C : ℕ → ℝ) (hC : ∀ n, 0 < C n)
    (hratio : ∀ t k : ℕ,
      combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C t /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C (t+k) ≤
          K * pow2 ((1-ξ*Q+δ)*k))
    (u : ℝ) (hu : u = p ∨ u = 2*p ∨ u = 4*p)
    {V0 : Set (Space d)} (hcompact : IsCompact V0)
    (hinside : V0 ⊆ HigherDimLFPP.cube d) {s : ℝ} (hs : 0 < s) :
    ∃ Hs : ℝ, 0 < Hs ∧ ∀ n : ℕ, ∀ x ∈ V0, ∀ y ∈ V0, s ≤ dist x y →
      Integrable (fun ω => (HigherDimLFPP.lfppDistOn ξ (X n ω)
        (HigherDimLFPP.cube d) x y /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C n)^u) P ∧
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (X n ω)
        (HigherDimLFPP.cube d) x y /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C n)^u ∂P)
          ≤ Hs := by
  obtain ⟨Γ, hΓ⟩ := compact_separated_pair_family hcompact hinside hs
  obtain ⟨M, hM, hmom⟩ := normalized_point_moment_of_ratio hd Γ H X hHm hXm hξ hQ hp hp8
    hδ hK hLocalSup hSup hRaw hMoment C hC hratio u hu
  refine ⟨M, hM, fun n x hx y hy hxy => ?_⟩
  have h := hmom n ⟨(x, y), hx, hy, hxy⟩
  obtain ⟨h1, h2, h3⟩ := hΓ ⟨(x, y), hx, hy, hxy⟩
  rw [h1, h2, h3] at h
  exact h

/-- The fixed radial template `(0,v;B_L)`, `1 ≤ |v| ≤ 2`, inherits the
uniform moments of SV-07.7. -/
theorem radial_point_moment
    {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (H X : ℕ → Ω → C(Space d, ℝ)) (hHm : ∀ r, Measurable (H r))
    (hXm : ∀ r, Measurable (X r))
    {ξ Q p δ K L : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hp : 0 < p) (hp8 : p < 1/8)
    (hδ : δ < ξ*Q - 2*p*ξ^2) (hK : 0 ≤ K) (hL : 4 < L)
    (hLocalSup : E21LocalSupMomentInput P (fun k x ω => H k ω x) (fun k x ω => X k ω x))
    (hSup : S02GlobalSupMomentInput P H X)
    (hRaw : S04RawCoreConstructionInput P H X ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => X n ω x) ξ p Q)
    (C : ℕ → ℝ) (hC : ∀ n, 0 < C n)
    (hratio : ∀ t k : ℕ,
      combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C t /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C (t+k) ≤
          K * pow2 ((1-ξ*Q+δ)*k))
    (u : ℝ) (hu : u = p ∨ u = 2*p ∨ u = 4*p) :
    ∃ Hr : ℝ, 0 < Hr ∧ ∀ j : ℕ, ∀ v : Space d, 1 ≤ ‖v‖ → ‖v‖ ≤ 2 →
      Integrable (fun ω => (HigherDimLFPP.lfppDistOn ξ (X j ω)
        (HigherDimLFPP.DGZ.obox 0 L) 0 v /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C j)^u) P ∧
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (X j ω)
        (HigherDimLFPP.DGZ.obox 0 L) 0 v /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C j)^u ∂P)
          ≤ Hr := by
  obtain ⟨Γ, hΓ⟩ := radial_buffered_pair_family (d := d) hL
  obtain ⟨M, hM, hmom⟩ := normalized_point_moment_of_ratio hd Γ H X hHm hXm hξ hQ hp hp8
    hδ hK hLocalSup hSup hRaw hMoment C hC hratio u hu
  refine ⟨M, hM, fun j v hv1 hv2 => ?_⟩
  have h := hmom j ⟨v, hv1, hv2⟩
  obtain ⟨h1, h2, h3⟩ := hΓ ⟨v, hv1, hv2⟩
  rw [h1, h2, h3] at h
  exact h

/-- **SV-07.14, (7.7) at or above the cutoff**, with SV-07.7 discharging
the radial point moment. Constants depend only on the fixed data. -/
theorem bridge_moment_ge_cutoff
    {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (H X : ℕ → Ω → C(Space d, ℝ)) (hHm : ∀ r, Measurable (H r))
    (hXm : ∀ r, Measurable (X r))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hSplit : S02ExactIndependentSplitInput P (fun n x ω => X n ω x)
      (fun n ω => (X n ω).continuous) G F)
    (hLocal : S02FixedCutoffLocalMomentInput P (fun n x ω => X n ω x) G)
    {ξ Q p δ K L : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hp : 0 < p) (hp8 : p < 1/8)
    (hδ : δ < ξ*Q - 2*p*ξ^2) (hK : 1 ≤ K) (hL : 4 < L)
    (hLocalSup : E21LocalSupMomentInput P (fun k x ω => H k ω x) (fun k x ω => X k ω x))
    (hSup : S02GlobalSupMomentInput P H X)
    (hRaw : S04RawCoreConstructionInput P H X ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => X n ω x) ξ p Q)
    (C : ℕ → ℝ) (hC : ∀ n, 0 < C n)
    (hratio : ∀ t k : ℕ,
      combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C t /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C (t+k) ≤
          K * pow2 ((1-ξ*Q+δ)*k))
    {V0 : Set (Space d)} (hcompact : IsCompact V0)
    (hinside : V0 ⊆ HigherDimLFPP.cube d) :
    ∃ k0 : ℕ, ∃ Cb : ℝ, 0 < Cb ∧ ∀ n k : ℕ, k ≤ n → k0 ≤ k →
      ∀ x ∈ V0, ∀ y ∈ V0,
      pow2 (-(k:ℝ)) ≤ dist x y → dist x y < pow2 (-(k:ℝ)+1) →
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (X n ω) (HigherDimLFPP.cube d) x y /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C n)^p ∂P) ≤
          Cb*pow2 (-(p*(ξ*Q-δ)-p^2*ξ^2/2)*k) := by
  obtain ⟨Hr, hHr, hrad⟩ := radial_point_moment hd H X hHm hXm hξ hQ hp hp8 hδ
    (by linarith) hL hLocalSup hSup hRaw hMoment C hC hratio p (Or.inl rfl)
  obtain ⟨k0, Cb, hCb, h⟩ := bridge_moment_ge_cutoff_of_point
    (fun n x ω => X n ω x) (fun n ω => (X n ω).continuous) G F hSplit hLocal hξ hp hL
    hK hHr _ (combinedEnvelope_pos hC) hratio hrad hcompact hinside
  exact ⟨k0, Cb, hCb, fun n k hkn hk0 x hx y hy hlo hhi =>
    (h n k hkn hk0 x hx y hy hlo hhi).2⟩

/-- **SV-07.15, Lemma 7.5 / (7.7)**: for a compact `V₀ ⊆ B₂` there are
`β = min(p,κ) > 0` and `M > 0` with `E[(Dₙ(x,y;B₂)/Bₙ)^p] ≤ M|x-y|^β`
for every cutoff and all deterministic `x,y ∈ V₀`. -/
theorem deterministic_short_bridges
    {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (H X : ℕ → Ω → C(Space d, ℝ)) (hHm : ∀ r, Measurable (H r))
    (hXm : ∀ r, Measurable (X r))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hSplit : S02ExactIndependentSplitInput P (fun n x ω => X n ω x)
      (fun n ω => (X n ω).continuous) G F)
    (hLocal : S02FixedCutoffLocalMomentInput P (fun n x ω => X n ω x) G)
    {ξ Q p δ K : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hp : 0 < p) (hp8 : p < 1/8)
    (hδ : δ < ξ*Q - 2*p*ξ^2) (hK : 1 ≤ K)
    (hLocalSup : E21LocalSupMomentInput P (fun k x ω => H k ω x) (fun k x ω => X k ω x))
    (hSup : S02GlobalSupMomentInput P H X)
    (hRaw : S04RawCoreConstructionInput P H X ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => X n ω x) ξ p Q)
    (C : ℕ → ℝ) (hC : ∀ n, 0 < C n)
    (hratio : ∀ t k : ℕ,
      combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C t /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C (t+k) ≤
          K * pow2 ((1-ξ*Q+δ)*k))
    {V0 : Set (Space d)} (hcompact : IsCompact V0)
    (hinside : V0 ⊆ HigherDimLFPP.cube d) :
    ∃ β M : ℝ, 0 < β ∧ 0 < M ∧
      ∀ n : ℕ, ∀ x ∈ V0, ∀ y ∈ V0,
        (∫ ω, (HigherDimLFPP.lfppDistOn ξ (X n ω) (HigherDimLFPP.cube d) x y /
          combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C n)^p ∂P)
            ≤ M * (dist x y)^β := by
  have hκ : 0 < p*(ξ*Q-δ)-p^2*ξ^2/2 := by
    have := pointMomentDecay_pos (u := p) hδ hp (by linarith)
    simpa [pointMomentDecay] using this
  obtain ⟨Hr, hHr, hrad⟩ := radial_point_moment hd H X hHm hXm hξ hQ hp hp8 hδ
    (by linarith) (show (4:ℝ) < 5 by norm_num) hLocalSup hSup hRaw hMoment C hC hratio p
    (Or.inl rfl)
  obtain ⟨β, M, hβ, hM, _, h⟩ := deterministic_short_bridges_of_point X hXm G F hSplit
    hLocal hξ hp (show (4:ℝ) < 5 by norm_num) hK hHr hκ _ (combinedEnvelope_pos hC)
    hratio hrad hcompact hinside
    (fun s hs => by
      obtain ⟨Hs, _, hHs⟩ := separated_pair_point_moment hd H X hHm hXm hξ hQ hp hp8 hδ
        (by linarith) hLocalSup hSup hRaw hMoment C hC hratio p (Or.inl rfl) hcompact
        hinside hs
      exact ⟨Hs, fun n x hx y hy hxy => (hHs n x hx y hy hxy).2⟩)
  exact ⟨β, M, hβ, hM, h⟩

end PositiveQMetric

#print axioms PositiveQMetric.bridge_moment_ge_cutoff_of_point
#print axioms PositiveQMetric.bridge_below_cutoff
#print axioms PositiveQMetric.deterministic_short_bridges_of_point
#print axioms PositiveQMetric.bridge_moment_ge_cutoff
#print axioms PositiveQMetric.deterministic_short_bridges
