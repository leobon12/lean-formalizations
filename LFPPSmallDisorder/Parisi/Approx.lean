import LFPPSmallDisorder.Parisi.Pointwise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# U6 (part 2) — `k`-level approximation of the Parisi functional

Packet P-LS-U6 of `planning/PACKETS-LS.md`.  Nodes: `RU:U8#k-level-approx` and `RU:U2-continuity`
(`P_U6_klevel_approx`, `klevel_approx_bound`), `RU:qstar-indep` (`parisiPfun_cut_indep`), `RU:U8`
(`exists_Afull2_le_parisiPfun`).

Given a nondecreasing `x : [0, r] → [0, 1]` with `x = 1` on `[qs, r]`, `qs < r`, and `θ > 0`, there is
a `k`-level `ζ` with `|δ_ζ(0) − ∫₀^r x| ≤ θ` and `2P_r(ζ) ≤ 2P_r(x) + θ` (`P_U6_klevel_approx`).

**Proof.**  For any `k`-level with `q_k = qs` and `x(q_l) ≤ m_l` (`klevel_approx_bound`):
* the `Λ`-terms: by the envelope inequality `Λ(δ_{l−1}) − Λ(δ_l) ≤ (δ_{l−1} − δ_l) K(δ_l)` (U1), the
  `l`-th term is at most `(q_l − q_{l−1}) K(δ_l)`; since `δ_l ≥ δ_x(q_l)` and `K` is decreasing and
  Lipschitz on `[r − qs, ∞)`, `K(δ_l) ≤ K(δ_x(q_{l−1})) + M (q_l − q_{l−1}) / (r − qs)²`, and
  `u ↦ K(δ_x(u))` is nondecreasing, so `(q_l − q_{l−1}) K(δ_x(q_{l−1})) ≤ ∫_{q_{l−1}}^{q_l} K(δ_x)`;
* the `ξ̄`-terms: `ξ̄(q_l) − ξ̄(q_{l−1}) = ∫ c` (FTC, `ξ̄' = c`), and `0 ≤ c ≤ c(r)` on `[0, r]`;
* `δ₀ − ∫₀^r x = Σ_l (m_l (q_l − q_{l−1}) − ∫_{q_{l−1}}^{q_l} x) ∈ [0, Σ_l (q_l − q_{l−1})(m_l − x(q_{l−1}))]`.
With the uniform mesh `q_l = l qs / N` and `m_l = max(x(q_l), 1/N)` all errors are `O(1/N)`.
No Riemann-sum limit, no continuity modulus of `x`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory

namespace LFPPSmallDisorder

namespace U6

/-! ## Elementary facts about the trial `x` -/

section Trial

variable {r qs : ℝ} {x : ℝ → ℝ}

theorem x_le_one (hqs : qs < r) (hx : MonotoneOn x (Icc 0 r)) (hx1 : ∀ u ∈ Icc qs r, x u = 1)
    {u : ℝ} (hu : u ∈ Icc 0 r) : x u ≤ 1 := by
  have hr : r ∈ Icc 0 r := ⟨hu.1.trans hu.2, le_rfl⟩
  rw [← hx1 r ⟨hqs.le, le_rfl⟩]
  exact hx hu hr hu.2

theorem x_intervalIntegrable (hx : MonotoneOn x (Icc 0 r)) {a b : ℝ} (ha : a ∈ Icc 0 r)
    (hb : b ∈ Icc 0 r) : IntervalIntegrable x volume a b :=
  (hx.mono (uIcc_subset_Icc ha hb)).intervalIntegrable

/-- `(b − a) x(a) ≤ ∫_a^b x ≤ (b − a) x(b)`. -/
theorem integral_x_bounds (hx : MonotoneOn x (Icc 0 r)) {a b : ℝ} (hab : a ≤ b) (ha : a ∈ Icc 0 r)
    (hb : b ∈ Icc 0 r) :
    (b - a) * x a ≤ ∫ v in a..b, x v ∧ ∫ v in a..b, x v ≤ (b - a) * x b := by
  have hii := x_intervalIntegrable hx ha hb
  have hsub : Icc a b ⊆ Icc 0 r := Icc_subset_Icc ha.1 hb.2
  constructor
  · have := intervalIntegral.integral_mono_on hab intervalIntegrable_const hii
      (fun u hu => hx ha (hsub hu) hu.1)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using this
  · have := intervalIntegral.integral_mono_on hab hii intervalIntegrable_const
      (fun u hu => hx (hsub hu) hb hu.2)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using this

theorem integral_x_tail (hqs : qs < r) (hx1 : ∀ u ∈ Icc qs r, x u = 1) :
    ∫ v in qs..r, x v = r - qs := by
  rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))
    (fun u hu => hx1 u (by rwa [uIcc_of_le hqs.le] at hu))]
  simp

/-- `∫_a^r x = ∫_a^b x + ∫_b^r x`. -/
theorem integral_x_split (hx : MonotoneOn x (Icc 0 r)) {a b : ℝ} (ha : a ∈ Icc 0 r)
    (hb : b ∈ Icc 0 r) : ∫ v in a..r, x v = (∫ v in a..b, x v) + ∫ v in b..r, x v := by
  have hr : r ∈ Icc 0 r := ⟨ha.1.trans ha.2, le_rfl⟩
  exact (intervalIntegral.integral_add_adjacent_intervals (x_intervalIntegrable hx ha hb)
    (x_intervalIntegrable hx hb hr)).symm

/-- `δ_x(u) = ∫_u^r x ≥ r − qs` on `[0, qs]`. -/
theorem integral_x_ge (hqs0 : 0 ≤ qs) (hqs : qs < r) (hx : MonotoneOn x (Icc 0 r))
    (hx0 : ∀ u ∈ Icc 0 r, 0 ≤ x u) (hx1 : ∀ u ∈ Icc qs r, x u = 1) {u : ℝ} (hu : u ∈ Icc 0 qs) :
    r - qs ≤ ∫ v in u..r, x v := by
  have hu' : u ∈ Icc 0 r := ⟨hu.1, hu.2.trans hqs.le⟩
  rw [integral_x_split hx hu' ⟨hqs0, hqs.le⟩, integral_x_tail hqs hx1]
  have := (integral_x_bounds hx hu.2 hu' ⟨hqs0, hqs.le⟩).1
  have h0 := hx0 u hu'
  nlinarith [sub_nonneg.2 hu.2]

/-- `δ_x` is nonincreasing on `[0, r]`. -/
theorem integral_x_anti (hx : MonotoneOn x (Icc 0 r)) (hx0 : ∀ u ∈ Icc 0 r, 0 ≤ x u) {u u' : ℝ}
    (hu : u ∈ Icc 0 r) (hu' : u' ∈ Icc 0 r) (huu' : u ≤ u') :
    ∫ v in u'..r, x v ≤ ∫ v in u..r, x v := by
  rw [integral_x_split hx hu hu']
  have := (integral_x_bounds hx huu' hu hu').1
  have h0 := hx0 u hu
  nlinarith [sub_nonneg.2 huu']

/-- `u ↦ K(δ_x(u))` is nondecreasing on `[0, qs]`. -/
theorem Kres_integral_x_mono (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) (hqs0 : 0 ≤ qs)
    (hqs : qs < r) (hx : MonotoneOn x (Icc 0 r)) (hx0 : ∀ u ∈ Icc 0 r, 0 ≤ x u)
    (hx1 : ∀ u ∈ Icc qs r, x u = 1) :
    MonotoneOn (fun u => Kres M t (∫ v in u..r, x v)) (Icc 0 qs) := by
  intro u hu u' hu' huu'
  have hpos : ∀ w ∈ Icc 0 qs, 0 < ∫ v in w..r, x v := fun w hw =>
    (sub_pos.2 hqs).trans_le (integral_x_ge hqs0 hqs hx hx0 hx1 hw)
  exact (Kres_strictAntiOn M hM ht).antitoneOn (hpos u' hu') (hpos u hu)
    (integral_x_anti hx hx0 ⟨hu.1, hu.2.trans hqs.le⟩ ⟨hu'.1, hu'.2.trans hqs.le⟩ huu')

end Trial

/-! ## `ξ̄' = c` -/

theorem xiBar_hasDerivAt {Bt : ℝ → ℝ} (hBt : IsCompactMixture Bt) (r u : ℝ) :
    HasDerivAt (xiBar Bt r) (cLev Bt r u) u := by
  have h1 : HasDerivAt (fun u : ℝ => 2 * r - 2 * u) (-2) u := by
    simpa using ((hasDerivAt_id u).const_mul 2).const_sub (2 * r)
  have h2 := (hBt.differentiable (2 * r - 2 * u)).hasDerivAt.comp u h1
  show HasDerivAt (fun R => Bt (2 * r - 2 * R)) (-2 * deriv Bt (2 * r - 2 * u)) u
  exact h2.congr_deriv (by ring)

theorem cLev_continuous {Bt : ℝ → ℝ} (hBt : IsCompactMixture Bt) (r : ℝ) : Continuous (cLev Bt r) := by
  have hd : Continuous (deriv Bt) := by
    have := hBt.differentiable_iteratedDeriv 1
    rw [iteratedDeriv_one] at this
    exact this.continuous
  unfold cLev
  fun_prop

theorem cLev_nonneg {Bt : ℝ → ℝ} (hBt : IsCompactMixture Bt) (r u : ℝ) : 0 ≤ cLev Bt r u := by
  unfold cLev
  have := hBt.deriv_nonpos (2 * r - 2 * u)
  linarith

/-- `∫_a^b c = ξ̄(b) − ξ̄(a)`. -/
theorem integral_cLev {Bt : ℝ → ℝ} (hBt : IsCompactMixture Bt) (r a b : ℝ) :
    ∫ u in a..b, cLev Bt r u = xiBar Bt r b - xiBar Bt r a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => xiBar_hasDerivAt hBt r u)
    ((cLev_continuous hBt r).intervalIntegrable a b)

/-! ## A `k`-level with cut `q_k = qs` and `x(q_l) ≤ m_l` -/

section KLevelTrial

variable {k : ℕ} {r qs : ℝ} {q mm : ℕ → ℝ} {x : ℝ → ℝ}

theorem klevel_q_mem (hk : IsKLevel k r q mm) (hqk : q k = qs) {l : ℕ} (hl : l ≤ k) :
    q l ∈ Icc 0 qs :=
  ⟨by simpa [hk.1] using klevel_q_mono hk (Nat.zero_le l) hl,
    by simpa [hqk] using klevel_q_mono hk hl le_rfl⟩

/-- `δ_l ≥ δ_x(q_l) = ∫_{q_l}^r x` (downward induction from `δ_k = r − qs = δ_x(qs)`). -/
theorem integral_x_le_deltaLev (hqs : qs < r) (hx : MonotoneOn x (Icc 0 r))
    (hx1 : ∀ u ∈ Icc qs r, x u = 1) (hk : IsKLevel k r q mm) (hqk : q k = qs)
    (hxm : ∀ l, 1 ≤ l → l ≤ k → x (q l) ≤ mm l) {l : ℕ} (hl : l ≤ k) :
    ∫ v in q l..r, x v ≤ deltaLev k r q mm l := by
  have hmem : ∀ j, j ≤ k → q j ∈ Icc 0 r := fun j hj =>
    ⟨(klevel_q_mem hk hqk hj).1, (klevel_q_mem hk hqk hj).2.trans hqs.le⟩
  have key : ∀ n l, l + n = k → ∫ v in q l..r, x v ≤ deltaLev k r q mm l := by
    intro n
    induction n with
    | zero =>
      intro l hl
      rw [add_zero] at hl
      rw [hl, deltaLev_top, hqk, integral_x_tail hqs hx1]
    | succ n ih =>
      intro l hl
      have hl1 : l + 1 ≤ k := by omega
      have h1 := ih (l + 1) (by omega)
      have hδr : deltaLev k r q mm l = deltaLev k r q mm (l + 1) + mm (l + 1) * (q (l + 1) - q l) :=
        deltaLev_pred k r q mm (l := l + 1) (by omega) hl1
      have hab := klevel_q_mono hk (Nat.le_succ l) hl1
      rw [integral_x_split hx (hmem l (by omega)) (hmem (l + 1) hl1), hδr]
      have hb := (integral_x_bounds hx hab (hmem l (by omega)) (hmem (l + 1) hl1)).2
      have hxm1 := hxm (l + 1) (by omega) hl1
      have := mul_le_mul_of_nonneg_left hxm1 (sub_nonneg.2 hab)
      linarith
  exact key (k - l) l (by omega)

/-- The `Λ`-term of one level: `m_l⁻¹ (Λ(δ_{l−1}) − Λ(δ_l)) ≤ ∫_{q_{l−1}}^{q_l} K(δ_x) + M (q_l − q_{l−1})² / (r − qs)²`. -/
theorem piece_K (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) (hqs0 : 0 ≤ qs) (hqs : qs < r)
    (hx : MonotoneOn x (Icc 0 r)) (hx0 : ∀ u ∈ Icc 0 r, 0 ≤ x u) (hx1 : ∀ u ∈ Icc qs r, x u = 1)
    (hk : IsKLevel k r q mm) (hqk : q k = qs) (hxm : ∀ l, 1 ≤ l → l ≤ k → x (q l) ≤ mm l)
    {i : ℕ} (hi : i + 1 ≤ k) :
    (mm (i + 1))⁻¹ * (LamFn M t (deltaLev k r q mm i) - LamFn M t (deltaLev k r q mm (i + 1)))
      ≤ (∫ u in q i..q (i + 1), Kres M t (∫ v in u..r, x v))
        + M / (r - qs) ^ 2 * (q (i + 1) - q i) ^ 2 := by
  have hab : q i ≤ q (i + 1) := klevel_q_mono hk (Nat.le_succ i) hi
  have ha : q i ∈ Icc 0 qs := klevel_q_mem hk hqk (by omega)
  have hb : q (i + 1) ∈ Icc 0 qs := klevel_q_mem hk hqk hi
  have ha' : q i ∈ Icc 0 r := ⟨ha.1, ha.2.trans hqs.le⟩
  have hb' : q (i + 1) ∈ Icc 0 r := ⟨hb.1, hb.2.trans hqs.le⟩
  have hm := klevel_mm_pos hk (by omega : 1 ≤ i + 1)
  have hrq : 0 < r - qs := sub_pos.2 hqs
  have hδ1ge : r - qs ≤ deltaLev k r q mm (i + 1) := by
    simpa [hqk] using deltaLev_ge hk (i + 1)
  have hδ1pos : 0 < deltaLev k r q mm (i + 1) := hrq.trans_le hδ1ge
  have hδipos : 0 < deltaLev k r q mm i := deltaLev_pos hk i
  have hδr : deltaLev k r q mm i - deltaLev k r q mm (i + 1) = mm (i + 1) * (q (i + 1) - q i) := by
    have := deltaLev_pred k r q mm (l := i + 1) (by omega) hi
    simp only [Nat.add_sub_cancel] at this
    linarith
  -- envelope inequality (U1)
  have henv := LamFn_sub_le M hM ht hδ1pos hδipos
  rw [hδr] at henv
  have hstep1 : (mm (i + 1))⁻¹ * (LamFn M t (deltaLev k r q mm i) - LamFn M t (deltaLev k r q mm (i + 1)))
      ≤ (q (i + 1) - q i) * Kres M t (deltaLev k r q mm (i + 1)) := by
    calc (mm (i + 1))⁻¹ * (LamFn M t (deltaLev k r q mm i) - LamFn M t (deltaLev k r q mm (i + 1)))
        ≤ (mm (i + 1))⁻¹ * (mm (i + 1) * (q (i + 1) - q i) * Kres M t (deltaLev k r q mm (i + 1))) :=
          mul_le_mul_of_nonneg_left henv (inv_nonneg.2 hm.le)
      _ = (q (i + 1) - q i) * Kres M t (deltaLev k r q mm (i + 1)) := by field_simp
  -- comparison of `K(δ_l)` with `K(δ_x(q_{l−1}))`
  have hBv_ge : r - qs ≤ ∫ v in q i..r, x v := integral_x_ge hqs0 hqs hx hx0 hx1 ha
  have hBv_pos : 0 < ∫ v in q i..r, x v := hrq.trans_le hBv_ge
  have hδ1_ge_int := integral_x_le_deltaLev hqs hx hx1 hk hqk hxm hi
  have hBv_le : (∫ v in q i..r, x v) ≤ (q (i + 1) - q i) + deltaLev k r q mm (i + 1) := by
    rw [integral_x_split hx ha' hb']
    have h1 := (integral_x_bounds hx hab ha' hb').2
    have hxb := x_le_one hqs hx hx1 hb'
    have := mul_le_mul_of_nonneg_left hxb (sub_nonneg.2 hab)
    linarith
  have hKcmp : Kres M t (deltaLev k r q mm (i + 1))
      ≤ Kres M t (∫ v in q i..r, x v) + M * (q (i + 1) - q i) / (r - qs) ^ 2 := by
    have hnn : 0 ≤ (M : ℝ) * (q (i + 1) - q i) / (r - qs) ^ 2 := by
      have := sub_nonneg.2 hab
      positivity
    rcases le_or_gt (∫ v in q i..r, x v) (deltaLev k r q mm (i + 1)) with h | h
    · have := (Kres_strictAntiOn M hM ht).antitoneOn hBv_pos hδ1pos h
      linarith
    · have hL := Kres_lipschitz M hM ht hδ1pos hBv_pos
      rw [min_eq_left h.le, abs_sub_comm (deltaLev k r q mm (i + 1)), abs_of_pos (sub_pos.2 h)] at hL
      have h2 : (M : ℝ) * ((∫ v in q i..r, x v) - deltaLev k r q mm (i + 1)) / deltaLev k r q mm (i + 1) ^ 2
          ≤ M * (q (i + 1) - q i) / (r - qs) ^ 2 := by
        apply div_le_div₀ (by have := sub_nonneg.2 hab; positivity) _ (by positivity)
          (pow_le_pow_left₀ hrq.le hδ1ge 2)
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg M)
      have := le_abs_self (Kres M t (deltaLev k r q mm (i + 1)) - Kres M t (∫ v in q i..r, x v))
      linarith
  -- `u ↦ K(δ_x(u))` is nondecreasing, so its integral dominates the left Riemann value
  have hgmono := Kres_integral_x_mono M hM ht hqs0 hqs hx hx0 hx1
  have hg_ii : IntervalIntegrable (fun u => Kres M t (∫ v in u..r, x v)) volume (q i) (q (i + 1)) :=
    (hgmono.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hint : (q (i + 1) - q i) * Kres M t (∫ v in q i..r, x v)
      ≤ ∫ u in q i..q (i + 1), Kres M t (∫ v in u..r, x v) := by
    have := intervalIntegral.integral_mono_on hab intervalIntegrable_const hg_ii
      (fun u hu => hgmono ha ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩ hu.1)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using this
  calc (mm (i + 1))⁻¹ * (LamFn M t (deltaLev k r q mm i) - LamFn M t (deltaLev k r q mm (i + 1)))
      ≤ (q (i + 1) - q i) * Kres M t (deltaLev k r q mm (i + 1)) := hstep1
    _ ≤ (q (i + 1) - q i) * (Kres M t (∫ v in q i..r, x v) + M * (q (i + 1) - q i) / (r - qs) ^ 2) :=
        mul_le_mul_of_nonneg_left hKcmp (sub_nonneg.2 hab)
    _ = (q (i + 1) - q i) * Kres M t (∫ v in q i..r, x v) + M / (r - qs) ^ 2 * (q (i + 1) - q i) ^ 2 := by
        ring
    _ ≤ _ := by linarith

/-- The `ξ̄`-term of one level: `m_l (ξ̄(q_l) − ξ̄(q_{l−1})) ≤ ∫_{q_{l−1}}^{q_l} x c + c(r) (q_l − q_{l−1}) (m_l − x(q_{l−1}))`. -/
theorem piece_c {Bt : ℝ → ℝ} (hBt : IsCompactMixture Bt) (hqs : qs < r) (hx : MonotoneOn x (Icc 0 r))
    (hk : IsKLevel k r q mm) (hqk : q k = qs) (hxm : ∀ l, 1 ≤ l → l ≤ k → x (q l) ≤ mm l)
    {i : ℕ} (hi : i + 1 ≤ k) :
    mm (i + 1) * (xiBar Bt r (q (i + 1)) - xiBar Bt r (q i))
      ≤ (∫ u in q i..q (i + 1), x u * cLev Bt r u)
        + cLev Bt r r * ((q (i + 1) - q i) * (mm (i + 1) - x (q i))) := by
  have hab : q i ≤ q (i + 1) := klevel_q_mono hk (Nat.le_succ i) hi
  have ha : q i ∈ Icc 0 qs := klevel_q_mem hk hqk (by omega)
  have hb : q (i + 1) ∈ Icc 0 qs := klevel_q_mem hk hqk hi
  have ha' : q i ∈ Icc 0 r := ⟨ha.1, ha.2.trans hqs.le⟩
  have hb' : q (i + 1) ∈ Icc 0 r := ⟨hb.1, hb.2.trans hqs.le⟩
  have hsub : Icc (q i) (q (i + 1)) ⊆ Icc 0 r := Icc_subset_Icc ha'.1 hb'.2
  have hxam : x (q i) ≤ mm (i + 1) := (hx ha' hb' hab).trans (hxm (i + 1) (by omega) hi)
  have hc := cLev_continuous hBt r
  rw [← integral_cLev hBt r, ← intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable (fun u => mm (i + 1) * cLev Bt r u) volume (q i) (q (i + 1)) :=
    (continuous_const.mul hc).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun u => x u * cLev Bt r u) volume (q i) (q (i + 1)) :=
    (x_intervalIntegrable hx ha' hb').mul_continuousOn hc.continuousOn
  have hdiff : (∫ u in q i..q (i + 1), mm (i + 1) * cLev Bt r u) - ∫ u in q i..q (i + 1), x u * cLev Bt r u
      ≤ (q (i + 1) - q i) * ((mm (i + 1) - x (q i)) * cLev Bt r r) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have := intervalIntegral.integral_mono_on hab (hi1.sub hi2) intervalIntegrable_const
      (g := fun _ => (mm (i + 1) - x (q i)) * cLev Bt r r) (fun u hu => by
        have hxu : x (q i) ≤ x u := hx ha' (hsub hu) hu.1
        have hcu0 := cLev_nonneg hBt r u
        have hcur : cLev Bt r u ≤ cLev Bt r r := cLev_mono hBt r (hu.2.trans hb'.2)
        calc mm (i + 1) * cLev Bt r u - x u * cLev Bt r u = (mm (i + 1) - x u) * cLev Bt r u := by ring
          _ ≤ (mm (i + 1) - x (q i)) * cLev Bt r u := mul_le_mul_of_nonneg_right (by linarith) hcu0
          _ ≤ (mm (i + 1) - x (q i)) * cLev Bt r r := mul_le_mul_of_nonneg_left hcur (by linarith))
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have e : (q (i + 1) - q i) * ((mm (i + 1) - x (q i)) * cLev Bt r r)
      = cLev Bt r r * ((q (i + 1) - q i) * (mm (i + 1) - x (q i))) := by ring
  linarith

/-- **The approximation bound for a given `k`-level** with cut `q_k = qs` and `x(q_l) ≤ m_l`
(`RU:U2-continuity` in the one-sided form used): with `Δ_i = q_{i+1} − q_i`,
`0 ≤ δ₀ − ∫₀^r x ≤ Σ_i Δ_i (m_{i+1} − x(q_i))` and
`2P_r(ζ) ≤ 2P_r(x) + M (r − qs)⁻² Σ_i Δ_i² + c(r) Σ_i Δ_i (m_{i+1} − x(q_i))`. -/
theorem klevel_approx_bound (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) (μ' : ℝ) {Bt : ℝ → ℝ}
    (hBt : IsCompactMixture Bt) {r qs : ℝ} (hqs0 : 0 ≤ qs) (hqs : qs < r) {x : ℝ → ℝ}
    (hx : MonotoneOn x (Icc 0 r)) (hx0 : ∀ u ∈ Icc 0 r, 0 ≤ x u) (hx1 : ∀ u ∈ Icc qs r, x u = 1)
    {k : ℕ} {q mm : ℕ → ℝ} (hk : IsKLevel k r q mm) (hqk : q k = qs)
    (hxm : ∀ l, 1 ≤ l → l ≤ k → x (q l) ≤ mm l) :
    (0 ≤ deltaLev k r q mm 0 - ∫ v in (0 : ℝ)..r, x v ∧
      deltaLev k r q mm 0 - ∫ v in (0 : ℝ)..r, x v
        ≤ ∑ i ∈ Finset.range k, (q (i + 1) - q i) * (mm (i + 1) - x (q i))) ∧
    parisiP2 M t μ' Bt r k q mm ≤ parisiPfun M t μ' Bt r x qs
      + M / (r - qs) ^ 2 * ∑ i ∈ Finset.range k, (q (i + 1) - q i) ^ 2
      + cLev Bt r r * ∑ i ∈ Finset.range k, (q (i + 1) - q i) * (mm (i + 1) - x (q i)) := by
  have hq0 : q 0 = 0 := hk.1
  have hmem : ∀ j, j ≤ k → q j ∈ Icc 0 r := fun j hj =>
    ⟨(klevel_q_mem hk hqk hj).1, (klevel_q_mem hk hqk hj).2.trans hqs.le⟩
  have hqsr : qs ∈ Icc 0 r := ⟨hqs0, hqs.le⟩
  have h0r : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hqs0.trans hqs.le⟩
  have hrr : r ∈ Icc 0 r := ⟨hqs0.trans hqs.le, le_rfl⟩
  have hsplit : ∀ f : ℝ → ℝ, (∀ i < k, IntervalIntegrable f volume (q i) (q (i + 1))) →
      ∑ i ∈ Finset.range k, ∫ u in q i..q (i + 1), f u = ∫ u in (0 : ℝ)..qs, f u := by
    intro f hf
    rw [intervalIntegral.sum_integral_adjacent_intervals hf, hq0, hqk]
  have hxii : ∀ i < k, IntervalIntegrable x volume (q i) (q (i + 1)) := fun i hi =>
    x_intervalIntegrable hx (hmem i (by omega)) (hmem (i + 1) hi)
  -- the `δ`-part
  have hδ0 : deltaLev k r q mm 0 = r - qs + ∑ i ∈ Finset.range k, mm (i + 1) * (q (i + 1) - q i) := by
    unfold deltaLev
    rw [zero_add, sum_Icc_one_eq, hqk]
    simp only [Nat.add_sub_cancel]
  have hx0r : ∫ v in (0 : ℝ)..r, x v
      = (∑ i ∈ Finset.range k, ∫ v in q i..q (i + 1), x v) + (r - qs) := by
    rw [hsplit x hxii, ← integral_x_tail hqs hx1]
    exact (intervalIntegral.integral_add_adjacent_intervals (x_intervalIntegrable hx h0r hqsr)
      (x_intervalIntegrable hx hqsr hrr)).symm
  have hpiece_x : ∀ i ∈ Finset.range k,
      (q (i + 1) - q i) * x (q i) ≤ ∫ v in q i..q (i + 1), x v ∧
        ∫ v in q i..q (i + 1), x v ≤ mm (i + 1) * (q (i + 1) - q i) := by
    intro i hi
    have hi' : i + 1 ≤ k := Finset.mem_range.1 hi
    have hab := klevel_q_mono hk (Nat.le_succ i) hi'
    obtain ⟨h1, h2⟩ := integral_x_bounds hx hab (hmem i (by omega)) (hmem (i + 1) hi')
    refine ⟨h1, h2.trans ?_⟩
    have := mul_le_mul_of_nonneg_left (hxm (i + 1) (by omega) hi') (sub_nonneg.2 hab)
    linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hδ0, hx0r]
    have := Finset.sum_le_sum (fun i hi => (hpiece_x i hi).2)
    linarith
  · rw [hδ0, hx0r]
    have := Finset.sum_le_sum (fun i hi => (hpiece_x i hi).1)
    have e : ∑ i ∈ Finset.range k, (q (i + 1) - q i) * (mm (i + 1) - x (q i))
        = ∑ i ∈ Finset.range k, mm (i + 1) * (q (i + 1) - q i)
          - ∑ i ∈ Finset.range k, (q (i + 1) - q i) * x (q i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  · unfold parisiP2 parisiPfun
    simp only [sum_Icc_one_eq _ k, Nat.add_sub_cancel]
    rw [deltaLev_top, hqk]
    have hgmono := Kres_integral_x_mono M hM ht hqs0 hqs hx hx0 hx1
    have hgii : ∀ i < k, IntervalIntegrable (fun u => Kres M t (∫ v in u..r, x v)) volume
        (q i) (q (i + 1)) := fun i hi =>
      (hgmono.mono (uIcc_subset_Icc (klevel_q_mem hk hqk (by omega))
        (klevel_q_mem hk hqk hi))).intervalIntegrable
    have hxc : ∀ a ∈ Icc 0 r, ∀ b ∈ Icc 0 r,
        IntervalIntegrable (fun u => x u * cLev Bt r u) volume a b := fun a ha b hb =>
      (x_intervalIntegrable hx ha hb).mul_continuousOn (cLev_continuous hBt r).continuousOn
    have hxcii : ∀ i < k, IntervalIntegrable (fun u => x u * cLev Bt r u) volume (q i) (q (i + 1)) :=
      fun i hi => hxc _ (hmem i (by omega)) _ (hmem (i + 1) hi)
    have hK := Finset.sum_le_sum (fun i (hi : i ∈ Finset.range k) =>
      piece_K M hM ht hqs0 hqs hx hx0 hx1 hk hqk hxm (Finset.mem_range.1 hi))
    rw [Finset.sum_add_distrib, hsplit _ hgii, ← Finset.mul_sum] at hK
    have hC := Finset.sum_le_sum (fun i (hi : i ∈ Finset.range k) =>
      piece_c hBt hqs hx hk hqk hxm (Finset.mem_range.1 hi))
    rw [Finset.sum_add_distrib, hsplit _ hxcii, ← Finset.mul_sum] at hC
    have htailc : xiBar Bt r r - xiBar Bt r qs = ∫ u in qs..r, x u * cLev Bt r u := by
      rw [← integral_cLev hBt r]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hqs.le] at hu
      simp [hx1 u hu]
    have hxc_split : ∫ u in (0 : ℝ)..r, x u * cLev Bt r u
        = (∫ u in (0 : ℝ)..qs, x u * cLev Bt r u) + ∫ u in qs..r, x u * cLev Bt r u :=
      (intervalIntegral.integral_add_adjacent_intervals (hxc 0 h0r qs hqsr) (hxc qs hqsr r hrr)).symm
    rw [hxc_split]
    linarith

end KLevelTrial

/-- **RU:qstar-indep** (`SD:eq2.8`): `2P_r(x)` does not depend on the cut.  For `qs ≤ qs' < r` and
`x = 1` on `[qs, r]`, `parisiPfun x qs' = parisiPfun x qs`, because `δ_x(u) = r − u` on `[qs, qs']`
and `∫_{qs}^{qs'} K(r − u) du = Λ(r − qs) − Λ(r − qs')` (`Λ' = K`, U1). -/
theorem parisiPfun_cut_indep (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) (μ' : ℝ) (Bt : ℝ → ℝ)
    {r qs qs' : ℝ} (hqs0 : 0 ≤ qs) (hqq : qs ≤ qs') (hqs' : qs' < r) {x : ℝ → ℝ}
    (hx : MonotoneOn x (Icc 0 r)) (hx0 : ∀ u ∈ Icc 0 r, 0 ≤ x u) (hx1 : ∀ u ∈ Icc qs r, x u = 1) :
    parisiPfun M t μ' Bt r x qs' = parisiPfun M t μ' Bt r x qs := by
  have hx1' : ∀ u ∈ Icc qs' r, x u = 1 := fun u hu => hx1 u ⟨hqq.trans hu.1, hu.2⟩
  have hgmono := Kres_integral_x_mono M hM ht (hqs0.trans hqq) hqs' hx hx0 hx1'
  have h0 : (0 : ℝ) ∈ Icc 0 qs' := ⟨le_rfl, hqs0.trans hqq⟩
  have hq : qs ∈ Icc 0 qs' := ⟨hqs0, hqq⟩
  have hq' : qs' ∈ Icc 0 qs' := ⟨hqs0.trans hqq, le_rfl⟩
  have hg1 : IntervalIntegrable (fun u => Kres M t (∫ v in u..r, x v)) volume 0 qs :=
    (hgmono.mono (uIcc_subset_Icc h0 hq)).intervalIntegrable
  have hg2 : IntervalIntegrable (fun u => Kres M t (∫ v in u..r, x v)) volume qs qs' :=
    (hgmono.mono (uIcc_subset_Icc hq hq')).intervalIntegrable
  have hcongr : ∫ u in qs..qs', Kres M t (∫ v in u..r, x v) = ∫ u in qs..qs', Kres M t (r - u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hqq] at hu
    simp only
    rw [integral_x_tail (hu.2.trans_lt hqs') (fun v hv => hx1 v ⟨hu.1.trans hv.1, hv.2⟩)]
  have hFTC : ∫ u in qs..qs', Kres M t (r - u) = LamFn M t (r - qs) - LamFn M t (r - qs') := by
    have hd : ∀ u ∈ uIcc qs qs', HasDerivAt (fun u => -LamFn M t (r - u)) (Kres M t (r - u)) u := by
      intro u hu
      rw [uIcc_of_le hqq] at hu
      have hpos : 0 < r - u := by linarith [hu.2]
      have h1 : HasDerivAt (fun u : ℝ => r - u) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub r
      exact ((LamFn_hasDerivAt M hM ht hpos).comp u h1).neg.congr_deriv (by ring)
    have hcont : ContinuousOn (fun u => Kres M t (r - u)) (uIcc qs qs') := by
      refine (Kres_continuousOn M hM ht).comp (continuousOn_const.sub continuousOn_id) ?_
      intro u hu
      rw [uIcc_of_le hqq] at hu
      exact mem_Ioi.2 (by show 0 < r - u; linarith [hu.2])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    ring
  unfold parisiPfun
  rw [← intervalIntegral.integral_add_adjacent_intervals hg1 hg2, hcongr, hFTC]
  ring

/-! ## The uniform mesh -/

/-- The uniform `N`-level trial for `x` with cut `qs > 0`: `q_l = l qs / N`, `m_l = max(x(q_l), 1/N)`
for `1 ≤ l ≤ N`. -/
theorem uniform_klevel {r qs : ℝ} (hqs : 0 < qs) (hqsr : qs < r) {x : ℝ → ℝ}
    (hx : MonotoneOn x (Icc 0 r)) (hx0 : ∀ u ∈ Icc 0 r, 0 ≤ x u) (hx1 : ∀ u ∈ Icc qs r, x u = 1)
    {N : ℕ} (hN : 1 ≤ N) :
    let q : ℕ → ℝ := fun l => l * qs / N
    let mm : ℕ → ℝ := fun l => if l = 0 then 0 else if l ≤ N then max (x (q l)) (N : ℝ)⁻¹ else 1
    IsKLevel N r q mm ∧ q N = qs ∧ (∀ l, 1 ≤ l → l ≤ N → x (q l) ≤ mm l) ∧
      ∑ i ∈ Finset.range N, (q (i + 1) - q i) ^ 2 = qs ^ 2 / N ∧
      ∑ i ∈ Finset.range N, (q (i + 1) - q i) * (mm (i + 1) - x (q i)) ≤ 2 * qs / N := by
  intro q mm
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  have hΔ : ∀ i : ℕ, q (i + 1) - q i = qs / N := by
    intro i
    simp only [q]
    push_cast
    ring
  have hqN : q N = qs := by
    simp only [q]
    field_simp
  have hqmem : ∀ l, l ≤ N → q l ∈ Icc 0 r := by
    intro l hl
    refine ⟨by positivity, ?_⟩
    have : q l ≤ qs := by
      simp only [q]
      rw [div_le_iff₀ hNpos]
      have : (l : ℝ) ≤ N := by exact_mod_cast hl
      nlinarith
    linarith
  have hq_mono : ∀ i j, i ≤ j → q i ≤ q j := by
    intro i j hij
    simp only [q]
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    gcongr
  have hmm_ge : ∀ l, 1 ≤ l → l ≤ N → mm l = max (x (q l)) (N : ℝ)⁻¹ := by
    intro l hl1 hl2
    simp only [mm, ite_eq_right (by omega : l ≠ 0), ite_eq_left hl2]
  have hxN : x (q N) = 1 := by rw [hqN]; exact hx1 qs ⟨le_rfl, hqsr.le⟩
  refine ⟨⟨by simp [q], fun l hl => ?_, by rw [hqN]; exact hqsr, by simp [mm], fun l hl => ?_,
    fun l hl => ?_, ?_⟩, hqN, fun l hl1 hl2 => ?_, ?_, ?_⟩
  · have := hΔ l
    have : 0 < qs / N := by positivity
    linarith
  · by_cases hlN : l ≤ N
    · rw [hmm_ge l hl hlN]
      exact lt_max_of_lt_right (inv_pos.2 hNpos)
    · simp only [mm, ite_eq_right (by omega : l ≠ 0), ite_eq_right hlN]
      exact one_pos
  · rcases Nat.eq_zero_or_pos l with rfl | hl0
    · simp only [mm, ite_eq_left rfl, zero_add, ite_eq_right one_ne_zero, ite_eq_left hN]
      exact le_max_of_le_right (inv_pos.2 hNpos).le
    · rcases hl.lt_or_eq with hlt | rfl
      · rw [hmm_ge l hl0 hl, hmm_ge (l + 1) (by omega) hlt]
        exact max_le_max (hx (hqmem l hl) (hqmem (l + 1) hlt) (hq_mono l (l + 1) (by omega))) le_rfl
      · rw [hmm_ge l hl0 le_rfl, hxN, max_eq_left hNinv]
        simp [mm]
  · simp [mm]
  · rw [hmm_ge l hl1 hl2]
    exact le_max_left _ _
  · simp only [hΔ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  · have hle : ∀ i ∈ Finset.range N, (q (i + 1) - q i) * (mm (i + 1) - x (q i))
        ≤ qs / N * ((x (q (i + 1)) - x (q i)) + (N : ℝ)⁻¹) := by
      intro i hi
      have hi' : i + 1 ≤ N := Finset.mem_range.1 hi
      rw [hΔ, hmm_ge (i + 1) (by omega) hi']
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := max_le_add_of_nonneg (hx0 _ (hqmem (i + 1) hi')) (inv_pos.2 hNpos).le
      linarith
    refine (Finset.sum_le_sum hle).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub (fun i => x (q i)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, hxN]
    have hx00 : 0 ≤ x (q 0) := hx0 _ (hqmem 0 (Nat.zero_le N))
    have e : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hNpos.ne'
    rw [e]
    have : qs / N * (1 - x (q 0) + 1) ≤ qs / N * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [show qs / N * 2 = 2 * qs / N by ring]

end U6

-- `hμ` (and `hr`) are part of the plan's statement; the proof does not need them.
set_option linter.unusedVariables false in
/-- **U6** (`RU:U8#k-level-approx`, `RU:U2-continuity`): every admissible `x` (nondecreasing,
`0 ≤ x`, `x = 1` on `[qs, r]`, `qs < r`) is approximated by a `k`-level `ζ` with `δ_ζ(0)` within `θ`
of `∫₀^r x` and `2P_r(ζ) ≤ 2P_r(x) + θ`. -/
theorem P_U6_klevel_approx (M : ℕ) (hM : 3 ≤ M) (Bt : ℝ → ℝ) (hBt : IsCompactMixture Bt) {t μ' r qs : ℝ}
    (ht : 0 < t) (hμ : 0 < μ') (hqs0 : 0 ≤ qs) (hqs : qs < r) (x : ℝ → ℝ) (hx : MonotoneOn x (Set.Icc 0 r))
    (hx0 : ∀ u ∈ Set.Icc 0 r, 0 ≤ x u) (hx1 : ∀ u ∈ Set.Icc qs r, x u = 1) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (k : ℕ) (q mm : ℕ → ℝ), IsKLevel k r q mm ∧ |deltaLev k r q mm 0 - ∫ v in (0 : ℝ)..r, x v| ≤ θ ∧
      parisiP2 M t μ' Bt r k q mm ≤ parisiPfun M t μ' Bt r x qs + θ := by
  have hM0 : 0 < M := by omega
  rcases hqs0.eq_or_lt with hqs00 | hqspos
  · -- `qs = 0`: the `0`-level `x ≡ 1`
    subst hqs00
    have hk : IsKLevel 0 r (fun _ => 0) (fun l => if l = 0 then 0 else 1) :=
      ⟨rfl, fun l hl => absurd hl (Nat.not_lt_zero l), hqs, by simp,
        fun l hl => by simp [show l ≠ 0 by omega], fun l hl => by simp [show l = 0 by omega], by simp⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := U6.klevel_approx_bound M hM0 ht.le μ' hBt le_rfl hqs hx hx0 hx1 hk rfl
      (fun l hl1 hl2 => by omega)
    rw [Finset.sum_range_zero] at h2 h3
    rw [Finset.sum_range_zero, mul_zero, mul_zero, add_zero, add_zero] at h3
    refine ⟨0, fun _ => 0, fun l => if l = 0 then 0 else 1, hk, ?_, by linarith⟩
    rw [abs_le]
    constructor <;> linarith
  · -- `qs > 0`: the uniform mesh with `N` levels
    set A : ℝ := M * qs ^ 2 / (r - qs) ^ 2 + 2 * qs * cLev Bt r r + 2 * qs with hA
    have hrq : 0 < r - qs := sub_pos.2 hqs
    have hcr := U6.cLev_nonneg hBt r r
    have hA1 : 0 ≤ M * qs ^ 2 / (r - qs) ^ 2 := by positivity
    have hA2 : 0 ≤ 2 * qs * cLev Bt r r := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (A / θ)
    have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (by positivity) hθ.le) hN
    have hN1 : 1 ≤ N := by exact_mod_cast hNpos
    have hAN : A < θ * N := by rwa [div_lt_iff₀ hθ, mul_comm] at hN
    obtain ⟨hk, hqN, hxm, hS2, hE⟩ := U6.uniform_klevel hqspos hqs hx hx0 hx1 hN1
    obtain ⟨⟨h1, h2⟩, h3⟩ := U6.klevel_approx_bound M hM0 ht.le μ' hBt hqs0 hqs hx hx0 hx1 hk hqN hxm
    refine ⟨N, _, _, hk, ?_, ?_⟩
    · rw [abs_le]
      have : 2 * qs / N ≤ θ := by
        rw [div_le_iff₀ hNpos]
        linarith
      constructor <;> linarith
    · rw [hS2] at h3
      have hcE := mul_le_mul_of_nonneg_left hE hcr
      have key : M / (r - qs) ^ 2 * (qs ^ 2 / N) + cLev Bt r r * (2 * qs / N) ≤ θ := by
        have e : M / (r - qs) ^ 2 * (qs ^ 2 / N) + cLev Bt r r * (2 * qs / N)
            = (M * qs ^ 2 / (r - qs) ^ 2 + 2 * qs * cLev Bt r r) / N := by
          field_simp
        rw [e, div_le_iff₀ hNpos]
        linarith
      linarith

namespace U6

/-- **RU:U8** (with amendment A-2): for every admissible `x` and `θ > 0` some `k`-level `ζ` has
Guerra bound at the explicit multiplier `λ₀(ζ)` at most `2P_r(x) + θ`. -/
theorem exists_Afull2_le_parisiPfun (M : ℕ) (hM : 3 ≤ M) (Bt : ℝ → ℝ) (hBt : IsCompactMixture Bt)
    {t μ' r qs : ℝ} (ht : 0 < t) (hμ : 0 < μ') (hqs0 : 0 ≤ qs) (hqs : qs < r) (x : ℝ → ℝ)
    (hx : MonotoneOn x (Set.Icc 0 r)) (hx0 : ∀ u ∈ Set.Icc 0 r, 0 ≤ x u)
    (hx1 : ∀ u ∈ Set.Icc qs r, x u = 1) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (k : ℕ) (q mm : ℕ → ℝ), IsKLevel k r q mm ∧
      |deltaLev k r q mm 0 - ∫ v in (0 : ℝ)..r, x v| ≤ θ ∧
      Afull2 M t μ' Bt r k q mm
          (Kres M t (deltaLev k r q mm 0) + dLev k (fun l => cLev Bt r (q l)) mm 1 - μ')
        ≤ parisiPfun M t μ' Bt r x qs + θ := by
  obtain ⟨k, q, mm, hk, hδ, hP⟩ := P_U6_klevel_approx M hM Bt hBt ht hμ hqs0 hqs x hx hx0 hx1 hθ
  exact ⟨k, q, mm, hk, hδ,
    (P_U6_parisi_ge_Afull M hM Bt hBt ht hμ (hqs0.trans_lt hqs) k q mm hk).trans hP⟩

end U6

end LFPPSmallDisorder
