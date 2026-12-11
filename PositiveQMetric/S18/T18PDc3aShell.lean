import PositiveQMetric.S18.T18PDc3a
import PositiveQMetric.S15.T13ACM
import PositiveQMetric.S15.BridgedShellDensity
import PositiveQMetric.S09.R7Consumers
import PositiveQMetric.S08.VertexUnits

/-!
# D3a-Shell: the good-shell density at radius `R` (D3a's shell-count events, field 4)

Target `t18pdc3a_shellDensity_R`: the probability of the failure event of the hypotheses
`hshell₁`/`hshell₂` of `t18pdc3a_labelGeometry` (`S18/T18PDc3a.lean`) — at every `w` with
`R ≤ |w|_∞ ≤ 2R`, at least `n` of the first `N` nested all-arm shells
`t18pdc3aShellGood (i11Metric E' h) K_{0,R} C b r₀ w` succeed, with `r₀ = r₁ R`, `b r₁ ≤ 1/16`
(so `b r₀ ≤ R/16`) — is at most `q` for all `N ≥ N₀(q)` with `n = ⌈θ N⌉ − k₀`,
`k₀ = ⌈log_b 8⌉`, uniformly in `R > 0` and over canonical `PreStrong` rules, under `0 < Q p`.
`t18pdc3a_shellDensity_R_two` is the two-depth form (QAUDIT-9 §H2.4's `t18ExShell`).

Route (D3a-Geometry §4; Prop. 13.31, text 4411–4416, "Lemma 13.13 at all points"):
* radius one: `S15.I11UniformShellDensityInput p`, proved from `0 < Q p` by
  `S15.i11UniformShellDensity_of_local` (Lemma 2.9 over the local Lemma 12.9),
  `S01.s09_localShell_holds` and `S11.t08vu_stdCappedInput` (field 2's `S11StdCappedInput` from
  Theorem 11.1 only);
* radius `R`: for a canonical `PreStrong` `E'`, Proposition 13.11's affine rule
  `F = i12cAffineRule p E' R 0 b_R⁻¹` is canonical (`S15.t13acm_canonical_affine_lim`, normalizer
  ratio limit `b_R` from Theorem 11.1(1), `S15.t13acm_exists_ratio_lim`) and `PreStrong`
  (`Interfaces.i12c_preStrong_affine`), and almost surely
  `E'_h(R u, R v) = κ(h) F_{T h}(u, v)` with `κ(h) > 0` and `T h = h(R·) − h_R(0)`
  (`S15.t13acm_affineRule_ae`), where `T h` has the law of `h` (`Interfaces.i12c_map_normAffine`).
  The all-arm property is invariant under positive scalars and moves along the dilation
  (`t18pdc3aSh_allArm_transport`), so a good radius-one shell of `F_{T h}` about `w/R` is a good
  radius-`R` shell of `E'_h` about `w` (`t18pdc3aSh_shellGood_of_unit`);
* the radius-one input has `b R₀ ≤ 1/2`; with `r₁ = R₀ b^{-k₀}`, `b^{k₀} ≥ 8`, one has
  `b r₁ ≤ 1/16`, and shell `k` at `r₁` is shell `k + k₀` at `R₀`; dropping the first `k₀`
  radius-one shells costs `k₀` in the count (`t18pdc3aSh_card_filter_shift`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

/-! ## Deterministic transport of the all-arm property -/

/-- **The all-arm property moves along a homeomorphism and a positive scalar.** If
`A(x, y) = κ · B(ψ x, ψ y)` with `κ > 0`, a successful all-arm annulus of `B` with sets
`H', O', U', K'` gives one of `A` with sets `H, O, U, K` as soon as `ψ` maps `H` into `H'`,
`ψ⁻¹ O' ⊆ O`, `ψ⁻¹ U' ⊆ U` and `K = ψ⁻¹ K'`. -/
theorem t18pdc3aSh_allArm_transport {X : Type*} [TopologicalSpace X] (A B : ExtMetric X)
    (ψ : X ≃ₜ X) {κ : ℝ} (hκ : 0 < κ)
    (hAB : ∀ x y : X, A (x, y) = ENNReal.ofReal κ * B (ψ x, ψ y))
    {H O U K H' O' U' K' : Set X} {C : ℝ}
    (hH : ∀ x ∈ H, ψ x ∈ H') (hO : ∀ x, ψ x ∈ O' → x ∈ O) (hU : ∀ x, ψ x ∈ U' → x ∈ U)
    (hK : ∀ x, ψ x ∈ K' ↔ x ∈ K)
    (h : S15.AllArmAnnulus B H' O' U' K' C) : S15.AllArmAnnulus A H O U K C := by
  set f : A.Space → B.Space := fun x => B.pt (ψ (A.val x)) with hf
  set g : B.Space → A.Space := fun y => A.pt (ψ.symm (B.val y)) with hg
  have hfd : ∀ x y, edist (f x) (f y) = ENNReal.ofReal κ⁻¹ * edist x y := by
    intro x y
    change B (ψ (A.val x), ψ (A.val y)) = ENNReal.ofReal κ⁻¹ * A (A.val x, A.val y)
    rw [hAB (A.val x) (A.val y), ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hκ.le), inv_mul_cancel₀ hκ.ne',
      ENNReal.ofReal_one, one_mul]
  have hgd : ∀ x y, edist (g x) (g y) = ENNReal.ofReal κ * edist x y := by
    intro x y
    change A (ψ.symm (B.val x), ψ.symm (B.val y)) = ENNReal.ofReal κ * B (B.val x, B.val y)
    rw [hAB (ψ.symm (B.val x)) (ψ.symm (B.val y)), ψ.apply_symm_apply, ψ.apply_symm_apply]
  have hfL : LipschitzWith (Real.toNNReal κ⁻¹) f := fun x y => (hfd x y).le
  have hgL : LipschitzWith (Real.toNNReal κ) g := fun x y => (hgd x y).le
  have hfc : Continuous f := hfL.continuous
  have hgc : Continuous g := hgL.continuous
  have hlen : ∀ (P : ℝ → X) (a b : ℝ),
      B.len (ψ ∘ P) a b = ENNReal.ofReal κ⁻¹ * A.len P a b := fun P a b =>
    LQGMetric.MetricGeometry.curveLength_comp_of_edist_eq hfd (A.pt ∘ P) a b
  have hlen' : ∀ (γ : ℝ → X) (a b : ℝ),
      A.len (ψ.symm ∘ γ) a b = ENNReal.ofReal κ * B.len γ a b := fun γ a b =>
    LQGMetric.MetricGeometry.curveLength_comp_of_edist_eq hgd (B.pt ∘ γ) a b
  intro P Q a b c e hP hQ hPc hQc hPf hQf hPK hQK hPa hPb hQa hQb
  have hcurve : ∀ (P : ℝ → X) (a b : ℝ), A.IsCurve P a b → B.IsCurve (ψ ∘ P) a b :=
    fun P a b hP => ⟨hP.1, hfc.comp_continuousOn hP.2⟩
  have hfin : ∀ (P : ℝ → X) (a b : ℝ), A.len P a b < ∞ → B.len (ψ ∘ P) a b < ∞ :=
    fun P a b hPf => by
      rw [hlen]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hPf
  obtain ⟨u, hu, v, hv, γ, s, t, hγ, hγK, h1, h2, h3⟩ := h (ψ ∘ P) (ψ ∘ Q) a b c e
    (hcurve P a b hP) (hcurve Q c e hQ)
    (ψ.continuous.comp_continuousOn hPc) (ψ.continuous.comp_continuousOn hQc)
    (hfin P a b hPf) (hfin Q c e hQf)
    (fun τ hτ => (hK _).mpr (hPK hτ)) (fun τ hτ => (hK _).mpr (hQK hτ))
    (hH _ hPa) (fun hx => hPb (hO _ hx)) (hH _ hQa) (fun hx => hQb (hO _ hx))
  refine ⟨u, hu, v, hv, ψ.symm ∘ γ, s, t, ⟨hγ.1, hgc.comp_continuousOn hγ.2⟩,
    fun τ hτ => ?_, ?_, ?_, ?_⟩
  · have hm := hγK hτ
    refine ⟨hU _ ?_, (hK _).mp ?_⟩
    · simpa only [Function.comp_apply, ψ.apply_symm_apply] using hm.1
    · simpa only [Function.comp_apply, ψ.apply_symm_apply] using hm.2
  · simp only [Function.comp_apply, h1, ψ.symm_apply_apply]
  · simp only [Function.comp_apply, h2, ψ.symm_apply_apply]
  · have hk1 : ENNReal.ofReal κ * ENNReal.ofReal κ⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul hκ.le, mul_inv_cancel₀ hκ.ne', ENNReal.ofReal_one]
    rw [hlen' γ s t]
    calc ENNReal.ofReal κ * B.len γ s t
        ≤ ENNReal.ofReal κ * (ENNReal.ofReal C * (B.len (ψ ∘ P) a b + B.len (ψ ∘ Q) c e)) :=
          by gcongr
      _ = ENNReal.ofReal C * ((ENNReal.ofReal κ * ENNReal.ofReal κ⁻¹) *
            (A.len P a b + A.len Q c e)) := by
          rw [hlen P a b, hlen Q c e]
          ring
      _ = ENNReal.ofReal C * (A.len P a b + A.len Q c e) := by rw [hk1, one_mul]

/-- The cubical radius is homogeneous. -/
theorem t18pdc3aSh_cubicalRadius_smul {d : ℕ} (c : ℝ) (x : Space d) :
    cubicalRadius (c • x) = |c| * cubicalRadius x := by
  unfold cubicalRadius
  have : (fun i : Fin d => (c • x) i) = c • (fun i : Fin d => x i) := by
    funext i; simp
  rw [this, norm_smul, Real.norm_eq_abs]

/-- The inverse of the dilation `x ↦ R x` (as `t21r4Dil R 0`) is `x ↦ R⁻¹ x`. -/
theorem t18pdc3aSh_dil_symm_apply {d : ℕ} (r : Scale) (x : Space d) :
    (t21r4Dil r (0 : Space d)).symm x = r.1⁻¹ • x := by
  rw [Homeomorph.symm_apply_eq, t21r4Dil_apply, zero_add, smul_smul,
    mul_inv_cancel₀ r.2.ne', one_smul]

/-- **A good radius-one shell gives a good radius-`R` shell.** If `A(x, y) = κ · B(x/R, y/R)`
(`κ > 0`) for all `x, y`, the `k`-th nested shell of radius `r₁ R b^{-k}` about `w` with
connectors in `K_{0,R}` succeeds for `A` whenever the `k`-th shell of radius `r₁ b^{-k}` about
`w/R` with connectors in `K_{0,1}` succeeds for `B`. -/
theorem t18pdc3aSh_allArm_of_unit {d : ℕ} (A B : ExtMetric (Space d)) (r : Scale)
    {κ : ℝ} (hκ : 0 < κ)
    (hAB : ∀ x y : Space d, A (x, y) = ENNReal.ofReal κ * B (r.1⁻¹ • x, r.1⁻¹ • y))
    {C b ρ : ℝ} (w : Space d)
    (h : S15.AllArmAnnulus B (HigherDimLFPP.DGZ.cbox (r.1⁻¹ • w) ρ)
      (HigherDimLFPP.DGZ.obox (r.1⁻¹ • w) (b * ρ)) univ (cappedConstraint (0 : Space d) 1) C) :
    S15.AllArmAnnulus A (HigherDimLFPP.DGZ.cbox w (ρ * r.1))
      (HigherDimLFPP.DGZ.obox w (b * (ρ * r.1))) univ (cappedConstraint (0 : Space d) r.1) C := by
  set ψ := (t21r4Dil r (0 : Space d)).symm with hψ
  have hψa : ∀ x, ψ x = r.1⁻¹ • x := t18pdc3aSh_dil_symm_apply r
  have hr := r.2
  have hri : 0 < r.1⁻¹ := inv_pos.mpr hr
  have hcoord : ∀ x y : Space d, ∀ i, (ψ x) i - (ψ y) i = r.1⁻¹ * (x i - y i) := by
    intro x y i
    rw [hψa, hψa]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  refine t18pdc3aSh_allArm_transport A B ψ hκ (fun x y => by rw [hAB, hψa, hψa]) ?_ ?_ ?_ ?_ h
  · intro x hx i
    rw [← hψa w, hcoord, abs_mul, abs_of_pos hri]
    have := hx i
    calc r.1⁻¹ * |x i - w i| ≤ r.1⁻¹ * (ρ * r.1) := mul_le_mul_of_nonneg_left this hri.le
      _ = ρ := by field_simp
  · intro x hx i
    have h1 := hx i
    rw [← hψa w, hcoord, abs_mul, abs_of_pos hri] at h1
    have h2 : |x i - w i| < r.1 * (b * ρ) := by
      have := mul_lt_mul_of_pos_left h1 hr
      rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at this
    calc |x i - w i| < r.1 * (b * ρ) := h2
      _ = b * (ρ * r.1) := by ring
  · intro x _
    exact mem_univ x
  · intro x
    have e : cubicalRadius (ψ x - 0) = cubicalRadius (x - 0) / r.1 := by
      rw [sub_zero, sub_zero, hψa, t18pdc3aSh_cubicalRadius_smul, abs_of_pos hri, inv_mul_eq_div]
    show (1 / 4 ≤ cubicalRadius (ψ x - 0) ∧ cubicalRadius (ψ x - 0) ≤ 4 * 1) ↔
      (r.1 / 4 ≤ cubicalRadius (x - 0) ∧ cubicalRadius (x - 0) ≤ 4 * r.1)
    rw [e, le_div_iff₀ hr, div_le_iff₀ hr]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      constructor <;> linarith

open Classical in
/-- The shell indicator form: the `(k + k₀)`-th radius-one shell of `S15.shellGood` about `w/R`
(radii `R₀ b^{-k-k₀}`) gives the `k`-th radius-`R` shell of `t18pdc3aShellGood` with
`r₀ = (R₀ / b^{k₀}) R`. -/
theorem t18pdc3aSh_shellGood_of_unit {d : ℕ} (A B : ExtMetric (Space d)) (r : Scale)
    {κ : ℝ} (hκ : 0 < κ)
    (hAB : ∀ x y : Space d, A (x, y) = ENNReal.ofReal κ * B (r.1⁻¹ • x, r.1⁻¹ • y))
    {C b R₀ : ℝ} (hb : 0 < b) (k₀ : ℕ) (w : Space d) (k : ℕ)
    (h : S15.shellGood B C b R₀ (r.1⁻¹ • w) (k + k₀) = true) :
    t18pdc3aShellGood A (cappedConstraint (0 : Space d) r.1) C b (R₀ / b ^ k₀ * r.1) w k =
      true := by
  have hrad : R₀ / b ^ k₀ * r.1 / b ^ k = R₀ / b ^ (k + k₀) * r.1 := by
    rw [pow_add]
    have h1 : b ^ k ≠ 0 := (pow_pos hb k).ne'
    have h2 : b ^ k₀ ≠ 0 := (pow_pos hb k₀).ne'
    field_simp
  unfold t18pdc3aShellGood
  rw [hrad]
  exact decide_eq_true (t18pdc3aSh_allArm_of_unit A B r hκ hAB w (of_decide_eq_true h))

/-! ## Counting: dropping the first `k₀` shells -/

/-- Dropping the first `k₀` indices costs at most `k₀` in a filtered count. -/
theorem t18pdc3aSh_card_filter_shift (f : ℕ → Bool) (N k₀ : ℕ) :
    ((Finset.range N).filter fun k => f k).card ≤
      k₀ + ((Finset.range N).filter fun k => f (k + k₀)).card := by
  classical
  have hsub : ((Finset.range N).filter fun k => f k) ⊆
      Finset.range k₀ ∪ ((Finset.range N).filter fun k => f (k + k₀)).map (addRightEmbedding k₀) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_map]
    by_cases hjk : j < k₀
    · exact Or.inl hjk
    · refine Or.inr ⟨j - k₀, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range, Nat.sub_add_cancel (not_lt.mp hjk)]
        exact ⟨by omega, hj.2⟩
      · simp only [addRightEmbedding_apply]
        omega
  calc ((Finset.range N).filter fun k => f k).card
      ≤ (Finset.range k₀ ∪ ((Finset.range N).filter fun k => f (k + k₀)).map
          (addRightEmbedding k₀)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range k₀).card + (((Finset.range N).filter fun k => f (k + k₀)).map
          (addRightEmbedding k₀)).card := Finset.card_union_le _ _
    _ = k₀ + ((Finset.range N).filter fun k => f (k + k₀)).card := by
          rw [Finset.card_range, Finset.card_map]

/-- `b^{⌈log_b 8⌉} ≥ 8` for `b > 1`. -/
theorem t18pdc3aSh_eight_le_pow {b : ℝ} (hb : 1 < b) : 8 ≤ b ^ ⌈Real.logb b 8⌉₊ := by
  have hb0 : 0 < b := by linarith
  calc (8 : ℝ) = b ^ Real.logb b 8 := (Real.rpow_logb hb0 hb.ne' (by norm_num)).symm
    _ ≤ b ^ ((⌈Real.logb b 8⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hb.le (Nat.le_ceil _)
    _ = b ^ ⌈Real.logb b 8⌉₊ := Real.rpow_natCast b _

/-! ## The radius-one input from `0 < Q` -/

/-- **The radius-one all-point shell density from `0 < Q p` alone**: Lemma 2.9 over the local
Lemma 12.9 (`S15.i11UniformShellDensity_of_local`, `S01.s09_localShell_holds`), with field 2's
`S11StdCappedInput` from Theorem 11.1 (`S11.t08vu_stdCappedInput`, `s09_uniformEstimates_holds`). -/
theorem t18pdc3aSh_unitShellDensity (p : Parameters) (hQ : 0 < Q p) :
    S15.I11UniformShellDensityInput p :=
  S15.i11UniformShellDensity_of_local
    (S01.s09_localShell_holds p hQ
      (S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)))

/-! ## The radius-`R` shell density -/

open Classical in
/-- **D3a-Shell: good-shell density at radius `R`** (D3a's shell-count events `hshell₁`/`hshell₂` of
`t18pdc3a_labelGeometry`, copied verbatim; Prop. 13.31 text 4411–4416 with Lemma 13.12 at all points,
Lemma 12.9 + Lemma 2.9, scaled by Lemma 2.7 / Proposition 13.11). Under `0 < Q p` there are
constants `C ≥ 0`, `b > 1`, `r₁ > 0` with `b r₁ ≤ 1/16`, `θ > 0` and `k₀ = ⌈log_b 8⌉` such that for
every `q > 0` there is `N₀` with: for every depth `N ≥ N₀`, every canonical `PreStrong` rule `E'` and
every radius `R > 0`, the probability that some `w` with `R ≤ |w|_∞ ≤ 2R` has fewer than
`⌈θ N⌉ − k₀` successful shells among the first `N` nested all-arm shells
`t18pdc3aShellGood (i11Metric E' h) K_{0,R} C b (r₁ R) w` is at most `q`. Since `b (r₁ R) ≤ R/16`
(`t18pdc3aSh_hbr₀`), the event is exactly the complement of D3a's `hshell` hypothesis with
`r₀ = r₁ R`, `n = ⌈θ N⌉ − k₀`; `N₀` depends on `q` only, so both depths of D3a (and a second depth
growing with `ε`) are covered. -/
theorem t18pdc3a_shellDensity_R (p : Parameters) (hQ : 0 < Q p) :
    ∃ C b r₁ θ : ℝ, ∃ k₀ : ℕ, 0 ≤ C ∧ 1 < b ∧ 0 < r₁ ∧ b * r₁ ≤ 1 / 16 ∧ 0 < θ ∧
      k₀ = ⌈Real.logb b 8⌉₊ ∧
      ∀ q : ℝ, 0 < q → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ E' : Rule p, Canonical p E' → PreStrong p E' → ∀ R : ℝ, 0 < R →
          i11Law p {h | ¬ ∀ w : Space p.d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
            ⌈θ * N⌉₊ - k₀ ≤ ((Finset.range N).filter fun k =>
              t18pdc3aShellGood (i11Metric E' h) (cappedConstraint (0 : Space p.d) R) C b
                (r₁ * R) w k).card} ≤ ENNReal.ofReal q := by
  obtain ⟨C, b, R₀, θ, hC, hb, hR₀, hbR₀, hθ, hdens⟩ := t18pdc3aSh_unitShellDensity p hQ
  have hb0 : 0 < b := by linarith
  set k₀ : ℕ := ⌈Real.logb b 8⌉₊ with hk₀
  have h8 : (8 : ℝ) ≤ b ^ k₀ := t18pdc3aSh_eight_le_pow hb
  have hbk : 0 < b ^ k₀ := pow_pos hb0 k₀
  refine ⟨C, b, R₀ / b ^ k₀, θ, k₀, hC, hb, div_pos hR₀ hbk, ?_, hθ, rfl, fun q hq => ?_⟩
  · rw [mul_div_assoc', div_le_iff₀ hbk]
    nlinarith
  obtain ⟨N₀, hN₀⟩ := hdens q hq
  refine ⟨N₀, fun N hN E' hE' hE'pre R hR => ?_⟩
  have est : UniformEstimates p := s09_uniformEstimates_holds p hQ
  set r : Scale := ⟨R, hR⟩ with hr
  obtain ⟨hB, ε, Cpl, hCpl, hae⟩ := hE'
  -- Proposition 13.11's rescaled rule at scale `R`: canonical and `PreStrong`
  obtain ⟨φ₀, bR, hφ₀, hlim⟩ := S15.t13acm_exists_ratio_lim p est r hCpl.1
  set cR : Scale := ⟨bR.1⁻¹, inv_pos.mpr bR.2⟩ with hcR
  set F : Rule p := i12cAffineRule p E' r 0 cR with hF
  have hFcan : Canonical p F :=
    S15.t13acm_canonical_affine_lim p E' hB hE'pre hCpl hae r hφ₀ bR hlim 0
  have hFpre : PreStrong p F := i12c_preStrong_affine p E' hE'pre r 0 cR
  set T := i12cNormAffine (d := p.d) r 0 with hT
  -- the radius-one failure event of `F`
  set S : Set (Distribution p.d) := {g | ¬ ∀ x : Space p.d, 1 ≤ cubicalRadius (x - 0) →
      cubicalRadius (x - 0) ≤ 2 → θ * N ≤ ((Finset.range N).filter fun k =>
        S15.shellGood (i11Metric F g) C b R₀ x k).card} with hS
  have hSbound : i11Law p S ≤ ENNReal.ofReal (q / 8) := hN₀ N hN F hFcan hFpre
  -- the affine identity, almost surely
  set Gd : Set (Distribution p.d) := {h | ∀ u v : Space p.d,
      E' h (t21r4Dil r 0 u, t21r4Dil r 0 v) =
        ENNReal.ofReal (cR.1⁻¹ * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 0)) *
          F (T h) (u, v)} with hGd
  have hGdae : ∀ᵐ h ∂i11Law p, h ∈ Gd := S15.t13acm_affineRule_ae p E' hE'pre r 0 cR
  have hnull : i11Law p Gdᶜ = 0 := ae_iff.mp hGdae
  have hsub : {h : Distribution p.d | ¬ ∀ w : Space p.d, R ≤ cubicalRadius w →
      cubicalRadius w ≤ 2 * R →
        ⌈θ * N⌉₊ - k₀ ≤ ((Finset.range N).filter fun k =>
          t18pdc3aShellGood (i11Metric E' h) (cappedConstraint (0 : Space p.d) R) C b
            (R₀ / b ^ k₀ * R) w k).card} ⊆ T ⁻¹' S ∪ Gdᶜ := by
    intro h hh
    by_contra hcon
    rw [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hcon
    obtain ⟨hTS, hGh⟩ := hcon
    have hall : ∀ x : Space p.d, 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ 2 →
        θ * N ≤ ((Finset.range N).filter fun k =>
          S15.shellGood (i11Metric F (T h)) C b R₀ x k).card := not_not.mp hTS
    apply hh
    intro w hw1 hw2
    set κ := cR.1⁻¹ * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 0) with hκdef
    have hκ : 0 < κ := mul_pos (inv_pos.mpr cR.2) (Real.exp_pos _)
    have hAB : ∀ x y : Space p.d, (i11Metric E' h) (x, y) =
        ENNReal.ofReal κ * (i11Metric F (T h)) (r.1⁻¹ • x, r.1⁻¹ • y) := by
      intro x y
      have := hGh (r.1⁻¹ • x) (r.1⁻¹ • y)
      simp only [t21r4Dil_apply, zero_add, smul_smul, mul_inv_cancel₀ r.2.ne', one_smul] at this
      exact this
    have hR' : r.1 = R := rfl
    have hcr : cubicalRadius (r.1⁻¹ • w - 0) = cubicalRadius w / R := by
      rw [sub_zero, t18pdc3aSh_cubicalRadius_smul, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div]
    have hx1 : 1 ≤ cubicalRadius (r.1⁻¹ • w - 0) := by
      rw [hcr, le_div_iff₀ hR]
      linarith
    have hx2 : cubicalRadius (r.1⁻¹ • w - 0) ≤ 2 := by
      rw [hcr, div_le_iff₀ hR]
      linarith
    have hcnt := hall (r.1⁻¹ • w) hx1 hx2
    have h1 : ⌈θ * N⌉₊ ≤ ((Finset.range N).filter fun k =>
        S15.shellGood (i11Metric F (T h)) C b R₀ (r.1⁻¹ • w) k).card := Nat.ceil_le.mpr hcnt
    have h2 := t18pdc3aSh_card_filter_shift
      (fun k => S15.shellGood (i11Metric F (T h)) C b R₀ (r.1⁻¹ • w) k) N k₀
    have h3 : ((Finset.range N).filter fun k =>
        S15.shellGood (i11Metric F (T h)) C b R₀ (r.1⁻¹ • w) (k + k₀)).card ≤
        ((Finset.range N).filter fun k =>
          t18pdc3aShellGood (i11Metric E' h) (cappedConstraint (0 : Space p.d) R) C b
            (R₀ / b ^ k₀ * R) w k).card := by
      refine Finset.card_le_card fun k hk => ?_
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, t18pdc3aSh_shellGood_of_unit (i11Metric E' h) (i11Metric F (T h)) r hκ hAB
        hb0 k₀ w k hk.2⟩
    omega
  calc i11Law p {h : Distribution p.d | ¬ ∀ w : Space p.d, R ≤ cubicalRadius w →
        cubicalRadius w ≤ 2 * R →
          ⌈θ * N⌉₊ - k₀ ≤ ((Finset.range N).filter fun k =>
            t18pdc3aShellGood (i11Metric E' h) (cappedConstraint (0 : Space p.d) R) C b
              (R₀ / b ^ k₀ * R) w k).card}
      ≤ i11Law p (T ⁻¹' S ∪ Gdᶜ) := measure_mono hsub
    _ ≤ i11Law p (T ⁻¹' S) + i11Law p Gdᶜ := measure_union_le _ _
    _ = i11Law p (T ⁻¹' S) := by rw [hnull, add_zero]
    _ ≤ (i11Law p).map T S :=
        Measure.le_map_apply (i12c_measurable_normAffine r 0).aemeasurable S
    _ = i11Law p S := by rw [show (i11Law p).map T = i11Law p from i12c_map_normAffine p r 0]
    _ ≤ ENNReal.ofReal (q / 8) := hSbound
    _ ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal (by linarith)

/-- The constraint `b r₀ ≤ R/16` of `t18pdc3a_labelGeometry` for `r₀ = r₁ R`. -/
theorem t18pdc3aSh_hbr₀ {b r₁ R : ℝ} (h : b * r₁ ≤ 1 / 16) (hR : 0 < R) :
    b * (r₁ * R) ≤ R / 16 := by
  have := mul_le_mul_of_nonneg_right h hR.le
  linarith

open Classical in
/-- **Both depths at once** (QAUDIT-9 §H2.4's `t18ExShell` body with `nᵢ = ⌈θ Nᵢ⌉ − k₀`): for
`N₁, N₂ ≥ N₀(q)` the probability that some `w` with `R ≤ |w|_∞ ≤ 2R` fails either shell count
is at most `q`, uniformly in `R > 0` and over canonical `PreStrong` rules. -/
theorem t18pdc3a_shellDensity_R_two (p : Parameters) (hQ : 0 < Q p) :
    ∃ C b r₁ θ : ℝ, ∃ k₀ : ℕ, 0 ≤ C ∧ 1 < b ∧ 0 < r₁ ∧ b * r₁ ≤ 1 / 16 ∧ 0 < θ ∧
      k₀ = ⌈Real.logb b 8⌉₊ ∧
      ∀ q : ℝ, 0 < q → ∃ N₀ : ℕ, ∀ N₁ N₂ : ℕ, N₀ ≤ N₁ → N₀ ≤ N₂ →
        ∀ E' : Rule p, Canonical p E' → PreStrong p E' → ∀ R : ℝ, 0 < R →
          i11Law p {h | ¬ ∀ w : Space p.d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
            ⌈θ * N₁⌉₊ - k₀ ≤ ((Finset.range N₁).filter
              (fun k => t18pdc3aShellGood (E' h).toExtMetric (cappedConstraint 0 R) C b
                (r₁ * R) w k)).card ∧
            ⌈θ * N₂⌉₊ - k₀ ≤ ((Finset.range N₂).filter
              (fun k => t18pdc3aShellGood (E' h).toExtMetric (cappedConstraint 0 R) C b
                (r₁ * R) w k)).card} ≤ ENNReal.ofReal q := by
  obtain ⟨C, b, r₁, θ, k₀, hC, hb, hr₁, hbr₁, hθ, hk₀, hmain⟩ := t18pdc3a_shellDensity_R p hQ
  refine ⟨C, b, r₁, θ, k₀, hC, hb, hr₁, hbr₁, hθ, hk₀, fun q hq => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hmain (q / 2) (by linarith)
  refine ⟨N₀, fun N₁ N₂ hN₁ hN₂ E' hE' hE'pre R hR => ?_⟩
  calc _ ≤ i11Law p ({h | ¬ ∀ w : Space p.d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
            ⌈θ * N₁⌉₊ - k₀ ≤ ((Finset.range N₁).filter fun k =>
              t18pdc3aShellGood (i11Metric E' h) (cappedConstraint (0 : Space p.d) R) C b
                (r₁ * R) w k).card} ∪
          {h | ¬ ∀ w : Space p.d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
            ⌈θ * N₂⌉₊ - k₀ ≤ ((Finset.range N₂).filter fun k =>
              t18pdc3aShellGood (i11Metric E' h) (cappedConstraint (0 : Space p.d) R) C b
                (r₁ * R) w k).card}) := by
        refine measure_mono fun h hh => ?_
        by_contra hcon
        rw [mem_union, not_or, mem_ofPred_eq, mem_ofPred_eq, not_not, not_not] at hcon
        exact hh fun w hw1 hw2 => ⟨hcon.1 w hw1 hw2, hcon.2 w hw1 hw2⟩
    _ ≤ _ + _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (q / 2) + ENNReal.ofReal (q / 2) :=
        add_le_add (hN₀ N₁ hN₁ E' hE' hE'pre R hR) (hN₀ N₂ hN₂ E' hE' hE'pre R hR)
    _ = ENNReal.ofReal q := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1
        ring

end PositiveQMetric

#print axioms PositiveQMetric.t18pdc3aSh_allArm_transport
#print axioms PositiveQMetric.t18pdc3aSh_allArm_of_unit
#print axioms PositiveQMetric.t18pdc3aSh_shellGood_of_unit
#print axioms PositiveQMetric.t18pdc3aSh_card_filter_shift
#print axioms PositiveQMetric.t18pdc3aSh_unitShellDensity
#print axioms PositiveQMetric.t18pdc3a_shellDensity_R
#print axioms PositiveQMetric.t18pdc3a_shellDensity_R_two
