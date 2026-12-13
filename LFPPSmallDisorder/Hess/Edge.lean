import LFPPSmallDisorder.Cycle.Resolvent
import LFPPSmallDisorder.Profile.Mixture
import Mathlib.Analysis.Convex.Continuous

/-!
# H1 — The edge function (`HESS:lemD2`, `HESS:lemD3`)

Packet P-LS-H1 of `planning/PACKETS-LS.md` (LS-HESS §2, §9 HD1–HD3; blueprint `blueprint/LS-HESS.md` L135–L167).

* **Lemma D3 (a)** (headline `P_H1_edgeFn_eq`): `𝖾(g) = inf_{v>0} [v + g R(v)] = inf_{s>0} [K(s) + g s]`. The substitution
  `s = R(v)` is a bijection of `(0, ∞)` with inverse `K` (U1: `Rres_pos`, `Kres_pos`, `Kres_Rres`, `Rres_Kres`), so the two
  families have the same range (`range_edgeFn_eq_range_Kres`); this needs neither `g > 0` nor `M ≥ 3`. The infimum is
  attained for `g > 0` (`exists_edgeFn_eq`), and `0 < 𝖾(g)`.
* **Lemma D3 (b)**: `edgeFn_monotoneOn`, `edgeFn_concaveOn` (on `[0, ∞)`: an infimum of affine nondecreasing functions),
  `edgeFn_continuousOn` (on `(0, ∞)`: concavity), `edgeFn_continuousOn_Ici` (also at `0`, from `0 ≤ 𝖾(g) ≤ 2 √g`),
  `two_sqrt_le_edgeFn` (`𝖾(g) ≥ 2 √(g/M)`).
* **Lemma D3 (c)**: `integrand_eq_edgeFn` — SD's integrand
  `I(z) = inf_{s>0} [K(s)/(2h) + 2 s B_ε''(2z)] = 𝖾(4h B_ε''(2z))/(2h)`; `integrand_edgeFn_continuous`, `integrand_edgeFn_pos`
  (from `Bpp_continuous`, `Bpp_pos`).
* **Lemma D2 / HD3**: the complex resolvent trace `RresC M t w = M⁻¹ tr (w − D)⁻¹` (`D = −tL`), its spectral form
  `RresC_eq_sum`, `RresC_ofReal`, and for `Re w, Re w' ≥ c > 0`: `norm_RresC_sub_le` (`‖R(w) − R(w')‖ ≤ ‖w − w'‖/c²`) and
  `norm_RresC_le` (`‖R(w)‖ ≤ 1/c`).

Every infimum is over the subtype `Set.Ioi 0` (ruling LS7 / AUD-HESS R1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Matrix Filter Topology

namespace LFPPSmallDisorder

/-! ### Lemma D3 (a): the change of variables `s = R(v)` -/

/-- The families `v ↦ v + g R(v)` and `s ↦ K(s) + g s` on `(0, ∞)` have the same range (`s = R(v)`, `v = K(s)`). -/
theorem range_edgeFn_eq_range_Kres (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) (g : ℝ) :
    range (fun v : Ioi (0 : ℝ) => (v : ℝ) + g * Rres M t v)
      = range (fun s : Ioi (0 : ℝ) => Kres M t s + g * (s : ℝ)) := by
  ext x
  constructor
  · rintro ⟨⟨v, hv⟩, rfl⟩
    exact ⟨⟨Rres M t v, Rres_pos M hM ht hv⟩, by simp only [Kres_Rres M hM ht hv]⟩
  · rintro ⟨⟨s, hs⟩, rfl⟩
    exact ⟨⟨Kres M t s, Kres_pos M hM ht hs⟩, by simp only [Rres_Kres M hM ht hs]⟩

/-- `𝖾(g) = inf_{s>0} [K(s) + g s]`, for every `g` (`M ≥ 1`, `t ≥ 0`). -/
theorem edgeFn_eq_iInf_Kres (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) (g : ℝ) :
    edgeFn M t g = ⨅ s : Ioi (0 : ℝ), Kres M t s + g * (s : ℝ) := by
  unfold edgeFn
  rw [iInf, iInf, range_edgeFn_eq_range_Kres M hM ht g]

/-- **H1** (`HESS:lemD3`(a)): the edge function in the `K`-form, `𝖾(g) = inf_{s>0} [K(s) + g s]`. -/
theorem P_H1_edgeFn_eq (M : ℕ) (hM : 3 ≤ M) {t g : ℝ} (ht : 0 < t) (hg : 0 < g) :
    edgeFn M t g = ⨅ s : Set.Ioi (0 : ℝ), Kres M t s + g * (s : ℝ) := by
  -- `g > 0` is not needed: the identity is a change of variables, valid for every `g`.
  have _ := hg
  exact edgeFn_eq_iInf_Kres M (by omega) ht.le g

/-! ### Elementary bounds and attainment -/

/-- For `g ≥ 0` the family `v ↦ v + g R(v)` is bounded below by `0`. -/
theorem bddBelow_edgeFn (M : ℕ) (hM : 0 < M) {t g : ℝ} (ht : 0 ≤ t) (hg : 0 ≤ g) :
    BddBelow (range fun v : Ioi (0 : ℝ) => (v : ℝ) + g * Rres M t v) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨⟨v, hv⟩, rfl⟩
  have hv' : (0 : ℝ) < v := hv
  have := Rres_pos M hM ht hv'
  dsimp only
  positivity

/-- `𝖾(g) ≤ v + g R(v)` for every `v > 0` (`g ≥ 0`). -/
theorem edgeFn_le (M : ℕ) (hM : 0 < M) {t g v : ℝ} (ht : 0 ≤ t) (hg : 0 ≤ g) (hv : 0 < v) :
    edgeFn M t g ≤ v + g * Rres M t v :=
  ciInf_le (bddBelow_edgeFn M hM ht hg) (⟨v, hv⟩ : Ioi (0 : ℝ))

/-- A lower bound for every term is a lower bound for `𝖾(g)`. -/
theorem le_edgeFn (M : ℕ) {t g x : ℝ} (h : ∀ v : ℝ, 0 < v → x ≤ v + g * Rres M t v) : x ≤ edgeFn M t g :=
  le_ciInf fun v => h v v.2

/-- `𝖾(g) ≥ 0` for `g ≥ 0`. -/
theorem edgeFn_nonneg (M : ℕ) (hM : 0 < M) {t g : ℝ} (ht : 0 ≤ t) (hg : 0 ≤ g) : 0 ≤ edgeFn M t g :=
  le_edgeFn M fun v hv => by have := Rres_pos M hM ht hv; positivity

/-- **Lemma D3 (b)**: `𝖾(g) ≥ 2 √(g/M)` (from `R(v) ≥ 1/(M v)` and `v + c/v ≥ 2 √c`). -/
theorem two_sqrt_le_edgeFn (M : ℕ) (hM : 0 < M) {t g : ℝ} (ht : 0 ≤ t) (hg : 0 ≤ g) :
    2 * Real.sqrt (g / M) ≤ edgeFn M t g := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hc : 0 ≤ g / M := by positivity
  set s := Real.sqrt (g / M) with hs_def
  have hs : s ^ 2 = g / M := Real.sq_sqrt hc
  refine le_edgeFn M fun v hv => ?_
  have hR := inv_le_Rres M hM ht hv
  have h1 : g / M / v ≤ g * Rres M t v := by
    calc g / M / v = g * (M * v)⁻¹ := by field_simp
      _ ≤ g * Rres M t v := mul_le_mul_of_nonneg_left hR hg
  have h2 : 2 * s * v ≤ v ^ 2 + g / M := by nlinarith [sq_nonneg (v - s)]
  have h3 : 2 * s ≤ v + g / M / v := by
    rw [← sub_nonneg]
    have : v + g / M / v - 2 * s = (v ^ 2 + g / M - 2 * s * v) / v := by field_simp
    rw [this]
    exact div_nonneg (by linarith) hv.le
  linarith

/-- **Lemma D3 (a)**: for `g > 0` the infimum defining `𝖾(g)` is attained at some `v₀ > 0`. -/
theorem exists_edgeFn_eq (M : ℕ) (hM : 0 < M) {t g : ℝ} (ht : 0 ≤ t) (hg : 0 < g) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ edgeFn M t g = v₀ + g * Rres M t v₀ := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set f : ℝ → ℝ := fun v => v + g * Rres M t v with hf
  set A := f 1 with hA_def
  have hR1 := inv_le_Rres M hM ht one_pos
  have hR1pos := Rres_pos M hM ht one_pos
  have hA : A = 1 + g * Rres M t 1 := rfl
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith
  have hApos : 0 < A := by linarith
  have hgA : g ≤ M * A := by
    have : g * ((M : ℝ) * 1)⁻¹ ≤ g * Rres M t 1 := mul_le_mul_of_nonneg_left hR1 hg.le
    rw [mul_one] at this
    have h' : g * (M : ℝ)⁻¹ * M = g := by field_simp
    nlinarith
  set lo := g / (M * A) with hlo_def
  have hlo : 0 < lo := by positivity
  have hlo1 : lo ≤ 1 := by rw [hlo_def, div_le_one (by positivity)]; exact hgA
  have hcont : ContinuousOn f (Icc lo A) :=
    (continuousOn_id.add (continuousOn_const.mul (Rres_continuousOn M ht))).mono
      (fun v hv => lt_of_lt_of_le hlo hv.1)
  obtain ⟨v₀, hv₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1, hlo1, hA1⟩ hcont
  have hv₀pos : 0 < v₀ := lt_of_lt_of_le hlo hv₀.1
  have hf1 : f v₀ ≤ A := hmin ⟨hlo1, hA1⟩
  have hall : ∀ v : ℝ, 0 < v → f v₀ ≤ f v := by
    intro v hv
    have hRv := inv_le_Rres M hM ht hv
    have hRpos := Rres_pos M hM ht hv
    by_cases h1 : v < lo
    · have hAeq : A = g * (M * lo)⁻¹ := by rw [hlo_def]; field_simp
      have : A ≤ g * (M * v)⁻¹ := by
        rw [hAeq]
        gcongr
      have : g * (M * v)⁻¹ ≤ g * Rres M t v := mul_le_mul_of_nonneg_left hRv hg.le
      simp only [hf]
      linarith
    by_cases h2 : A < v
    · simp only [hf]
      have : 0 ≤ g * Rres M t v := by positivity
      linarith
    · exact hmin ⟨le_of_not_gt h1, le_of_not_gt h2⟩
  exact ⟨v₀, hv₀pos, le_antisymm (edgeFn_le M hM ht hg.le hv₀pos) (le_edgeFn M hall)⟩

/-- **Lemma D3 (a)**: `0 < 𝖾(g) < ∞` for `g > 0` (finiteness is automatic for a real number). -/
theorem edgeFn_pos (M : ℕ) (hM : 0 < M) {t g : ℝ} (ht : 0 ≤ t) (hg : 0 < g) : 0 < edgeFn M t g := by
  obtain ⟨v₀, hv₀, h⟩ := exists_edgeFn_eq M hM ht hg
  have := Rres_pos M hM ht hv₀
  rw [h]
  positivity

/-! ### Lemma D3 (b): monotonicity, concavity, continuity -/

/-- **Lemma D3 (b)**: `𝖾` is nondecreasing on `[0, ∞)`. -/
theorem edgeFn_monotoneOn (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) : MonotoneOn (edgeFn M t) (Ici 0) := by
  intro g hg g' _ hgg'
  exact ciInf_mono (bddBelow_edgeFn M hM ht hg) fun v =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hgg' (Rres_pos M hM ht v.2).le)

/-- **Lemma D3 (b)**: `𝖾` is concave on `[0, ∞)` (an infimum of affine functions of `g`). -/
theorem edgeFn_concaveOn (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) : ConcaveOn ℝ (Ici 0) (edgeFn M t) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab
  simp only [smul_eq_mul]
  refine le_edgeFn M fun v hv => ?_
  have h1 := edgeFn_le M hM ht (mem_Ici.mp hg₁) hv
  have h2 := edgeFn_le M hM ht (mem_Ici.mp hg₂) hv
  calc a * edgeFn M t g₁ + b * edgeFn M t g₂
      ≤ a * (v + g₁ * Rres M t v) + b * (v + g₂ * Rres M t v) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = v + (a * g₁ + b * g₂) * Rres M t v := by linear_combination v * hab

/-- **Lemma D3 (b)**: `𝖾` is continuous on `(0, ∞)` (concavity). -/
theorem edgeFn_continuousOn (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (edgeFn M t) (Ioi 0) := by
  have := (edgeFn_concaveOn M hM ht).continuousOn_interior
  rwa [interior_Ici] at this

/-- `𝖾(0) = 0`. -/
theorem edgeFn_zero (M : ℕ) (t : ℝ) : edgeFn M t 0 = 0 := by
  unfold edgeFn
  simp only [zero_mul, add_zero]
  rw [iInf, Subtype.range_coe]
  exact csInf_Ioi

/-- `𝖾(g) ≤ 2 √g` for `g ≥ 0` (take `v = √g` and `R(v) ≤ 1/v`). -/
theorem edgeFn_le_two_sqrt (M : ℕ) (hM : 0 < M) {t g : ℝ} (ht : 0 ≤ t) (hg : 0 ≤ g) :
    edgeFn M t g ≤ 2 * Real.sqrt g := by
  rcases hg.eq_or_lt with rfl | hg'
  · rw [edgeFn_zero]; simp
  have hs : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg'
  refine (edgeFn_le M hM ht hg hs).trans ?_
  have hR := Rres_le_inv M hM ht hs
  have : g * Rres M t (Real.sqrt g) ≤ g * (Real.sqrt g)⁻¹ := mul_le_mul_of_nonneg_left hR hg
  have h2 : g * (Real.sqrt g)⁻¹ = Real.sqrt g := by
    field_simp
    exact (Real.sq_sqrt hg).symm
  linarith

/-- `𝖾` is continuous on `[0, ∞)` (at `0` from `0 ≤ 𝖾(g) ≤ 2 √g`). -/
theorem edgeFn_continuousOn_Ici (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (edgeFn M t) (Ici 0) := by
  intro g hg
  rcases (mem_Ici.mp hg).eq_or_lt with rfl | hg'
  · rw [ContinuousWithinAt, edgeFn_zero]
    have hup : Tendsto (fun g : ℝ => 2 * Real.sqrt g) (𝓝[Ici 0] 0) (𝓝 0) := by
      have : Tendsto (fun g : ℝ => 2 * Real.sqrt g) (𝓝 0) (𝓝 (2 * Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).const_mul 2
      rw [Real.sqrt_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx using edgeFn_nonneg M hM ht hx
    · filter_upwards [self_mem_nhdsWithin] with x hx using edgeFn_le_two_sqrt M hM ht hx
  · exact ((edgeFn_continuousOn M hM ht).continuousAt (Ioi_mem_nhds hg')).continuousWithinAt

/-! ### Lemma D3 (c): SD's integrand -/

/-- `inf_{s>0} [K(s)/(2h) + 2 s b] = 𝖾(4 h b)/(2h)` for `h > 0` and every real `b`. -/
theorem iInf_Kres_div_add_eq_edgeFn (M : ℕ) (hM : 0 < M) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) (b : ℝ) :
    (⨅ s : Ioi (0 : ℝ), Kres M t s / (2 * h) + 2 * (s : ℝ) * b) = edgeFn M t (4 * h * b) / (2 * h) := by
  rw [edgeFn_eq_iInf_Kres M hM ht, div_eq_mul_inv, Real.iInf_mul_of_nonneg (by positivity)]
  congr 1
  funext s
  field_simp
  ring

/-- **Lemma D3 (c)** (`integrand_eq_edgeFn`, LS-HESS HD2): SD's integrand
`I(z) = inf_{s>0} [K_h(s)/(2h) + 2 s B_ε''(2z)]` equals `𝖾(4 h B_ε''(2z))/(2h)` (`t = a/h`). -/
theorem integrand_eq_edgeFn (M : ℕ) (hM : 3 ≤ M) {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (ε z : ℝ) :
    (⨅ s : Ioi (0 : ℝ), Kres M (a / h) s / (2 * h) + 2 * (s : ℝ) * Bpp ε (2 * z))
      = edgeFn M (a / h) (4 * h * Bpp ε (2 * z)) / (2 * h) :=
  iInf_Kres_div_add_eq_edgeFn M (by omega) (div_pos ha hh).le hh _

/-- SD (2.16): `B_ε''(s) > 0` for `ε ∈ (0, 1)` and every real `s`. -/
theorem Bpp_pos {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (s : ℝ) : 0 < Bpp ε s := by
  have he2 : 0 < ε ^ 2 := by have := hε.1; positivity
  have he21 : ε ^ 2 < 1 := by
    have h0 := hε.1; have h1 := hε.2
    nlinarith
  unfold Bpp
  refine mul_pos (by positivity) (intervalIntegral.intervalIntegral_pos_of_pos_on ?_ ?_ he21)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le he21.le]
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le he2 hu.1
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul (Real.continuousAt_rpow_const _ _ (Or.inl hu0.ne')) ?_
    refine Real.continuous_exp.continuousAt.comp ?_
    exact continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity)
  · intro u hu
    have hu0 : 0 < u := lt_trans he2 hu.1
    positivity

/-- SD (2.16): `B_ε''` is continuous for `ε ∈ (0, 1)` (it is `iteratedDeriv 2 B_ε`, U2). -/
theorem Bpp_continuous {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) : Continuous (Bpp ε) := by
  obtain ⟨hB, hpp⟩ := P_U2_Beps_mixture hε
  have : Bpp ε = iteratedDeriv 2 (Beps ε) := funext fun s => (hpp s).symm
  rw [this]
  exact hB.contDiff.continuous_iteratedDeriv 2 (WithTop.coe_le_coe.mpr le_top)

/-- **Lemma D3 (c)**: SD's integrand `z ↦ 𝖾(4 h B_ε''(2z))/(2h)` is positive. -/
theorem integrand_edgeFn_pos (M : ℕ) (hM : 3 ≤ M) {a h ε : ℝ} (ha : 0 < a) (hh : 0 < h) (hε : ε ∈ Ioo (0 : ℝ) 1) (z : ℝ) :
    0 < edgeFn M (a / h) (4 * h * Bpp ε (2 * z)) / (2 * h) := by
  have := Bpp_pos hε (2 * z)
  exact div_pos (edgeFn_pos M (by omega) (div_pos ha hh).le (by positivity)) (by positivity)

/-- **Lemma D3 (c)**: SD's integrand `z ↦ 𝖾(4 h B_ε''(2z))/(2h)` is continuous on `ℝ`. -/
theorem integrand_edgeFn_continuous (M : ℕ) (hM : 3 ≤ M) {a h ε : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Continuous fun z : ℝ => edgeFn M (a / h) (4 * h * Bpp ε (2 * z)) / (2 * h) := by
  have hc : Continuous fun z : ℝ => 4 * h * Bpp ε (2 * z) :=
    continuous_const.mul ((Bpp_continuous hε).comp (continuous_const.mul continuous_id))
  refine Continuous.div_const ?_ _
  refine (edgeFn_continuousOn M (by omega) (div_pos ha hh).le).comp_continuous hc fun z => ?_
  have := Bpp_pos hε (2 * z)
  exact mem_Ioi.mpr (by positivity)

/-! ### Lemma D2 (HD3): the complex resolvent trace -/

/-- HD3: the complex resolvent trace `R(w) = M⁻¹ tr (w − D)⁻¹` with `D = −tL` (`w ∈ ℂ`). -/
def RresC (M : ℕ) (t : ℝ) (w : ℂ) : ℂ :=
  (M : ℂ)⁻¹ * ((w • (1 : Matrix (Fin M) (Fin M) ℂ) + (t : ℂ) • (cycleLap M).map Complex.ofReal)⁻¹).trace

/-- Orthogonal diagonalization over `ℂ`: `w I + t L = U diag(w + t l_k) V` with `V U = U V = 1`. -/
theorem cycleLap_diagC (M : ℕ) : ∃ U V : Matrix (Fin M) (Fin M) ℂ, V * U = 1 ∧ U * V = 1 ∧
    ∀ (w : ℂ) (t : ℝ), w • (1 : Matrix (Fin M) (Fin M) ℂ) + (t : ℂ) • (cycleLap M).map Complex.ofReal
      = U * diagonal (fun k => w + (t : ℂ) * (cycleEig M k : ℂ)) * V := by
  obtain ⟨U, h1, h2, hd⟩ := cycleLap_diag M
  have hmul : ∀ A B : Matrix (Fin M) (Fin M) ℝ,
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
    fun A B => Matrix.map_mul (f := Complex.ofRealHom)
  have hone : (1 : Matrix (Fin M) (Fin M) ℝ).map Complex.ofReal = 1 :=
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  refine ⟨U.map Complex.ofReal, (star U).map Complex.ofReal, ?_, ?_, ?_⟩
  · rw [← hmul, h1, hone]
  · rw [← hmul, h2, hone]
  · intro w t
    have hL : (cycleLap M).map Complex.ofReal = U.map Complex.ofReal
        * diagonal (fun k => (cycleEig M k : ℂ)) * (star U).map Complex.ofReal := by
      have := hd 0 1
      simp only [zero_smul, one_smul, zero_add, one_mul] at this
      rw [this, hmul, hmul, Matrix.diagonal_map Complex.ofReal_zero]
    have hd' : diagonal (fun k => w + (t : ℂ) * (cycleEig M k : ℂ))
        = w • (1 : Matrix (Fin M) (Fin M) ℂ) + (t : ℂ) • diagonal (fun k => (cycleEig M k : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have h2' : U.map Complex.ofReal * (star U).map Complex.ofReal = 1 := by rw [← hmul, h2, hone]
    rw [hd', hL, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h2',
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Spectral form: `R(w) = M⁻¹ Σ_k (w + t l_k)⁻¹` whenever no factor vanishes. -/
theorem RresC_eq_sum (M : ℕ) {t : ℝ} {w : ℂ} (h : ∀ k, w + (t : ℂ) * (cycleEig M k : ℂ) ≠ 0) :
    RresC M t w = (M : ℂ)⁻¹ * ∑ k, (w + (t : ℂ) * (cycleEig M k : ℂ))⁻¹ := by
  obtain ⟨U, V, h1, h2, hd⟩ := cycleLap_diagC M
  unfold RresC
  congr 1
  set D := diagonal (fun k => w + (t : ℂ) * (cycleEig M k : ℂ))
  have hDi : D⁻¹ = diagonal (fun k => (w + (t : ℂ) * (cycleEig M k : ℂ))⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun k => inv_mul_cancel₀ (h k))
  rw [hd w t, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv h2, Matrix.inv_eq_left_inv h1,
    hDi, Matrix.trace_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_one, trace_diagonal]

/-- `‖w + t l_k‖ ≥ Re w` for `t ≥ 0` (`l_k ≥ 0`). -/
theorem le_norm_add_mul_cycleEig (M : ℕ) {t c : ℝ} (ht : 0 ≤ t) {w : ℂ} (hw : c ≤ w.re) (k : Fin M) :
    c ≤ ‖w + (t : ℂ) * (cycleEig M k : ℂ)‖ := by
  have hk := cycleEig_nonneg M k
  have hre : (w + (t : ℂ) * (cycleEig M k : ℂ)).re = w.re + t * cycleEig M k := by simp
  calc c ≤ w.re + t * cycleEig M k := by nlinarith
    _ = (w + (t : ℂ) * (cycleEig M k : ℂ)).re := hre.symm
    _ ≤ _ := Complex.re_le_norm _

/-- No factor `w + t l_k` vanishes when `Re w > 0` and `t ≥ 0`. -/
theorem add_mul_cycleEig_ne_zero (M : ℕ) {t : ℝ} (ht : 0 ≤ t) {w : ℂ} (hw : 0 < w.re) (k : Fin M) :
    w + (t : ℂ) * (cycleEig M k : ℂ) ≠ 0 := by
  intro h0
  have := le_norm_add_mul_cycleEig M ht (le_refl w.re) k
  rw [h0, norm_zero] at this
  linarith

/-- For real `v > 0`, `R(v) = R_h(v)` (SD (2.5)). -/
theorem RresC_ofReal (M : ℕ) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 < v) : RresC M t (v : ℂ) = (Rres M t v : ℂ) := by
  rw [RresC_eq_sum M (add_mul_cycleEig_ne_zero M ht (by simpa using hv)),
    Rres_eq_sum M (fun k => (add_mul_cycleEig_pos M ht hv k).ne')]
  push_cast
  rfl

/-- **Lemma D2**: `‖R(w)‖ ≤ 1/c` when `Re w ≥ c > 0` (`t ≥ 0`). -/
theorem norm_RresC_le (M : ℕ) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) {w : ℂ} (hw : c ≤ w.re) :
    ‖RresC M t w‖ ≤ 1 / c := by
  rw [RresC_eq_sum M (add_mul_cycleEig_ne_zero M ht (lt_of_lt_of_le hc hw))]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp; positivity
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have term : ∀ k, ‖(w + (t : ℂ) * (cycleEig M k : ℂ))⁻¹‖ ≤ 1 / c := fun k => by
    rw [norm_inv, one_div]
    exact inv_anti₀ hc (le_norm_add_mul_cycleEig M ht hw k)
  calc ‖(M : ℂ)⁻¹ * ∑ k, (w + (t : ℂ) * (cycleEig M k : ℂ))⁻¹‖
      = (M : ℝ)⁻¹ * ‖∑ k, (w + (t : ℂ) * (cycleEig M k : ℂ))⁻¹‖ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
    _ ≤ (M : ℝ)⁻¹ * ∑ _k : Fin M, 1 / c :=
        mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun k _ => term k) (by positivity)
    _ = 1 / c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- **Lemma D2** (`norm_RresC_sub_le`): `‖R(w) − R(w')‖ ≤ ‖w − w'‖/c²` when `Re w, Re w' ≥ c > 0` (`t ≥ 0`). -/
theorem norm_RresC_sub_le (M : ℕ) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) {w w' : ℂ} (hw : c ≤ w.re)
    (hw' : c ≤ w'.re) : ‖RresC M t w - RresC M t w'‖ ≤ ‖w - w'‖ / c ^ 2 := by
  have hne := add_mul_cycleEig_ne_zero M ht (lt_of_lt_of_le hc hw)
  have hne' := add_mul_cycleEig_ne_zero M ht (lt_of_lt_of_le hc hw')
  rw [RresC_eq_sum M hne, RresC_eq_sum M hne', ← mul_sub, ← Finset.sum_sub_distrib]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp; positivity
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have term : ∀ k, ‖(w + (t : ℂ) * (cycleEig M k : ℂ))⁻¹ - (w' + (t : ℂ) * (cycleEig M k : ℂ))⁻¹‖
      ≤ ‖w - w'‖ / c ^ 2 := fun k => by
    have ha := le_norm_add_mul_cycleEig M ht hw k
    have hb := le_norm_add_mul_cycleEig M ht hw' k
    rw [inv_sub_inv (hne k) (hne' k), norm_div, norm_mul]
    have hsub : (w' + (t : ℂ) * (cycleEig M k : ℂ)) - (w + (t : ℂ) * (cycleEig M k : ℂ)) = -(w - w') := by ring
    rw [hsub, norm_neg]
    have hcc : c ^ 2 ≤ ‖w + (t : ℂ) * (cycleEig M k : ℂ)‖ * ‖w' + (t : ℂ) * (cycleEig M k : ℂ)‖ := by
      rw [sq]; exact mul_le_mul ha hb hc.le (by linarith)
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hcc
  calc ‖(M : ℂ)⁻¹ * ∑ k, ((w + (t : ℂ) * (cycleEig M k : ℂ))⁻¹ - (w' + (t : ℂ) * (cycleEig M k : ℂ))⁻¹)‖
      = (M : ℝ)⁻¹ * ‖∑ k, ((w + (t : ℂ) * (cycleEig M k : ℂ))⁻¹ - (w' + (t : ℂ) * (cycleEig M k : ℂ))⁻¹)‖ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
    _ ≤ (M : ℝ)⁻¹ * ∑ _k : Fin M, ‖w - w'‖ / c ^ 2 :=
        mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun k _ => term k) (by positivity)
    _ = ‖w - w'‖ / c ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

end LFPPSmallDisorder
