import PositiveQMetric.S15.Span
import PositiveQMetric.S15.Affine

/-!
# Interior and endpoint span power laws (SV-15.12, SV-15.13)

Lemma 13.13, paper text lines 3398–3422.

* `interior_span_index_bound`: on any center, along nested successful shells
  with good-shell density at least `θ` in every block of length `≥ N₀`
  (the all-point good-annulus density of 2.9/12.1, kept as an explicit
  hypothesis), the weighted visit span of the closed cube at scale
  `R₀ b^{-(n+N)}` is at most `q^{θN} L` for every continuous weight in
  `[λ, Λ]` and every weighted geodesic whose endpoints avoid the outer box of
  shell `n`. Bad shells only use monotonicity.
* `span_power_law_of_interior_and_endpoint`: the deterministic assembly of
  13.13: interior bounds away from both endpoints and endpoint prefix bounds
  near them give one power law with the minimum exponent.
All constants depend only on the displayed parameters, never on the weight
or on the geodesic: the shell event connects all crossing arms.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

/-- SV-15.12, index form of the interior estimate. -/
theorem interior_span_index_bound {d : ℕ} (D : ExtMetric (Space d))
    (w : Space d → ℝ) (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x)
    {lower upper C L q θd : ℝ} (hlower : 0 < lower)
    (hupper : 0 ≤ upper) (hC : 0 ≤ C)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hcontract : shellContraction lower upper C ≤ q)
    (hlo : ∀ x, lower ≤ w x) (hhi : ∀ x, w x ≤ upper)
    (x : Space d) (radius : ℕ → ℝ) (hradius : ∀ k, 0 ≤ radius k)
    {b : ℝ} (hb : 1 ≤ b) (hnested : ∀ k, b * radius (k + 1) ≤ radius k)
    (good : ℕ → Bool) (buffer : ℕ → Set (Space d))
    (hsuccess : ∀ k, good k → AllArmAnnulus D
      (HigherDimLFPP.DGZ.cbox x (radius k))
      (HigherDimLFPP.DGZ.obox x (b * radius k)) (buffer k) univ C)
    {N₀ : ℕ} (hdens : ∀ n N : ℕ, N₀ ≤ N →
      θd * N ≤ (((Finset.range N).filter (fun k => good (n + k))).card : ℝ))
    (P : ℝ → Space d) (hP : D.IsCurve P 0 L)
    (hambient : ContinuousOn P (Icc 0 L)) (hfinite : D.len P 0 L < ∞)
    (hspeed : ∀ i ∈ Icc 0 L, ∀ j ∈ Icc 0 L,
      D.weighted w hw hpos (P i, P j) = ENNReal.ofReal |i - j|)
    (hL : 0 ≤ L) (n N : ℕ) (hN : N₀ ≤ N)
    (hend : P 0 ∉ HigherDimLFPP.DGZ.obox x (b * radius n) ∧
      P L ∉ HigherDimLFPP.DGZ.obox x (b * radius n)) :
    visitSpan P L (HigherDimLFPP.DGZ.cbox x (radius (n + N))) ≤ q ^ (θd * N) * L := by
  have hmono : Antitone radius := antitone_nat_of_succ_le fun k =>
    le_trans (le_mul_of_one_le_left (hradius (k + 1)) hb) (hnested k)
  have hbound := nested_shell_span_bound D w hw hpos hlower hupper hC hb hq0.le hcontract
    hlo hhi x (fun k => radius (n + k)) (fun k => hradius _)
    (fun k => by simpa [Nat.add_assoc] using hnested (n + k))
    (fun k => good (n + k)) (fun k => buffer (n + k))
    (fun k hk => hsuccess (n + k) hk) P hP hambient hfinite
    (fun k => ⟨fun h => hend.1 (HigherDimLQGMetric.DGZ.obox_mono
        (mul_le_mul_of_nonneg_left (hmono (Nat.le_add_right n k)) (by linarith)) h),
      fun h => hend.2 (HigherDimLQGMetric.DGZ.obox_mono
        (mul_le_mul_of_nonneg_left (hmono (Nat.le_add_right n k)) (by linarith)) h)⟩)
    hspeed 0 N
  simp only [zero_add] at hbound
  refine hbound.trans (mul_le_mul_of_nonneg_right ?_ hL)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (hdens n N hN)

/-- SV-15.13, deterministic assembly: if every closed cube whose center is at
distance at least `c √r` (sup norm) from both endpoints has span at most
`A r^β`, and the cubes around the endpoints have spans at most `H s^γ`, then
every closed cube of small radius has span at most `max A (H (2c)^γ) r^{min β (γ/2)}`.
`P 0 = p`, `P L = q`; the cube `cbox x r` lies in `cbox p (2c√r)` when `p`
is within `c √r` of `x` and `r ≤ c √r`. -/
theorem span_power_law_of_interior_and_endpoint {d : ℕ} (P : ℝ → Space d) (L : ℝ)
    (K : Set (Space d)) {A H β γ c r₀ : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) (hβ : 0 < β) (hγ : 0 < γ) (hc : 0 < c)
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hr₀c : ∀ r, 0 < r → r ≤ r₀ → r ≤ c * Real.sqrt r)
    (hinterior : ∀ x ∈ K, ∀ r, 0 < r → r ≤ r₀ →
      P 0 ∉ HigherDimLFPP.DGZ.obox x (c * Real.sqrt r) →
      P L ∉ HigherDimLFPP.DGZ.obox x (c * Real.sqrt r) →
      visitSpan P L (HigherDimLFPP.DGZ.cbox x r) ≤ A * r ^ β)
    (hendpoint : ∀ s, 0 < s → s ≤ 2 * c * Real.sqrt r₀ →
      visitSpan P L (HigherDimLFPP.DGZ.cbox (P 0) s) ≤ H * s ^ γ ∧
      visitSpan P L (HigherDimLFPP.DGZ.cbox (P L) s) ≤ H * s ^ γ) :
    ∀ x ∈ K, ∀ r, 0 < r → r ≤ r₀ →
      visitSpan P L (HigherDimLFPP.DGZ.cbox x r) ≤
        max A (H * (2 * c) ^ γ) * r ^ (min β (γ / 2)) := by
  intro x hxK r hr hrr₀
  have hr1 : r ≤ 1 := hrr₀.trans hr₀1
  have hsq : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hpow : ∀ e : ℝ, min β (γ / 2) ≤ e → r ^ e ≤ r ^ (min β (γ / 2)) := fun e he =>
    Real.rpow_le_rpow_of_exponent_ge hr hr1 he
  have hmaxA : A ≤ max A (H * (2 * c) ^ γ) := le_max_left _ _
  have hmaxH : H * (2 * c) ^ γ ≤ max A (H * (2 * c) ^ γ) := le_max_right _ _
  have hrpos : 0 ≤ r ^ (min β (γ / 2)) := Real.rpow_nonneg hr.le _
  -- an endpoint near the center
  have hnear : ∀ z : Space d, z ∈ HigherDimLFPP.DGZ.obox x (c * Real.sqrt r) →
      (visitSpan P L (HigherDimLFPP.DGZ.cbox z (2 * c * Real.sqrt r)) ≤
        H * (2 * c * Real.sqrt r) ^ γ) →
      visitSpan P L (HigherDimLFPP.DGZ.cbox x r) ≤
        max A (H * (2 * c) ^ γ) * r ^ (min β (γ / 2)) := by
    intro z hz hspan
    have hsub : HigherDimLFPP.DGZ.cbox x r ⊆ HigherDimLFPP.DGZ.cbox z (2 * c * Real.sqrt r) := by
      intro y hy i
      have h1 := hy i
      have h2 := hz i
      have h3 := hr₀c r hr hrr₀
      calc |y i - z i| = |(y i - x i) + (x i - z i)| := by ring_nf
        _ ≤ |y i - x i| + |x i - z i| := abs_add_le _ _
        _ ≤ r + c * Real.sqrt r := by
            have : |x i - z i| = |z i - x i| := abs_sub_comm _ _
            linarith
        _ ≤ 2 * c * Real.sqrt r := by linarith
    have hm := (visitSpan_mono P L hsub).trans hspan
    have heq : (2 * c * Real.sqrt r) ^ γ = (2 * c) ^ γ * r ^ (γ / 2) := by
      rw [Real.mul_rpow (by positivity) hsq.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
      ring_nf
    rw [heq] at hm
    calc visitSpan P L (HigherDimLFPP.DGZ.cbox x r)
        ≤ H * ((2 * c) ^ γ * r ^ (γ / 2)) := hm
      _ = (H * (2 * c) ^ γ) * r ^ (γ / 2) := by ring
      _ ≤ max A (H * (2 * c) ^ γ) * r ^ (min β (γ / 2)) :=
          mul_le_mul hmaxH (hpow _ (min_le_right _ _)) (Real.rpow_nonneg hr.le _)
            (le_trans (by positivity) hmaxH)
  have hsmall : 2 * c * Real.sqrt r ≤ 2 * c * Real.sqrt r₀ := by
    have := Real.sqrt_le_sqrt hrr₀
    nlinarith
  by_cases h0 : P 0 ∈ HigherDimLFPP.DGZ.obox x (c * Real.sqrt r)
  · exact hnear _ h0 (hendpoint _ (by positivity) hsmall).1
  by_cases h1 : P L ∈ HigherDimLFPP.DGZ.obox x (c * Real.sqrt r)
  · exact hnear _ h1 (hendpoint _ (by positivity) hsmall).2
  calc visitSpan P L (HigherDimLFPP.DGZ.cbox x r) ≤ A * r ^ β := hinterior x hxK r hr hrr₀ h0 h1
    _ ≤ max A (H * (2 * c) ^ γ) * r ^ (min β (γ / 2)) :=
        mul_le_mul hmaxA (hpow _ (min_le_left _ _)) (Real.rpow_nonneg hr.le _)
          (le_trans hA hmaxA)


/-- Scale selection: for `0 < r ≤ R₀` and `b > 1` there is `m` with
`R₀ / b^(m+1) < r ≤ R₀ / b^m`. -/
theorem exists_scale_index {R₀ b r : ℝ} (hR₀ : 0 < R₀) (hb : 1 < b) (hr : 0 < r)
    (hrR : r ≤ R₀) : ∃ m : ℕ, R₀ / b ^ (m + 1) < r ∧ r ≤ R₀ / b ^ m := by
  classical
  have hex : ∃ m : ℕ, R₀ / b ^ (m + 1) < r := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (R₀ / r) hb
    refine ⟨m, ?_⟩
    have hbpos : 0 < b ^ (m + 1) := pow_pos (by linarith) _
    rw [div_lt_iff₀ hbpos]
    have : R₀ / r < b ^ (m + 1) := hm.trans (pow_lt_pow_right₀ hb (Nat.lt_succ_self m))
    rw [div_lt_iff₀ hr] at this
    linarith
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero, div_one]; exact hrR
  · have hmin := Nat.find_min hex (Nat.sub_lt hpos one_pos)
    push Not at hmin
    have he : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    rwa [he] at hmin

/-- SV-15.12, radius form of the interior estimate: with shells at
`R₀ b^{-k}` and good density `θ`, every closed cube of radius `r ≤ r₀` whose
center is at sup-distance at least `b² √R₀ √r` from both endpoints has span
at most `(b/R₀)^β L r^β`, `β = θ |log q| / (2 log b)`. -/
theorem interior_span_power_law {d : ℕ} (D : ExtMetric (Space d))
    (w : Space d → ℝ) (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x)
    {lower upper C L q θd R₀ b : ℝ} (hlower : 0 < lower)
    (hupper : 0 ≤ upper) (hC : 0 ≤ C)
    (hq0 : 0 < q) (hq1 : q < 1) (hcontract : shellContraction lower upper C ≤ q)
    (hθ : 0 < θd) (hR₀ : 0 < R₀) (hb : 1 < b)
    (hlo : ∀ x, lower ≤ w x) (hhi : ∀ x, w x ≤ upper)
    (x : Space d) (good : ℕ → Bool) (buffer : ℕ → Set (Space d))
    (hsuccess : ∀ k, good k → AllArmAnnulus D
      (HigherDimLFPP.DGZ.cbox x (R₀ / b ^ k))
      (HigherDimLFPP.DGZ.obox x (b * (R₀ / b ^ k))) (buffer k) univ C)
    {N₀ : ℕ} (hdens : ∀ n N : ℕ, N₀ ≤ N →
      θd * N ≤ (((Finset.range N).filter (fun k => good (n + k))).card : ℝ))
    (P : ℝ → Space d) (hP : D.IsCurve P 0 L)
    (hambient : ContinuousOn P (Icc 0 L)) (hfinite : D.len P 0 L < ∞)
    (hspeed : ∀ i ∈ Icc 0 L, ∀ j ∈ Icc 0 L,
      D.weighted w hw hpos (P i, P j) = ENNReal.ofReal |i - j|)
    (hL : 0 ≤ L) (r : ℝ) (hr : 0 < r) (hrr₀ : r ≤ R₀ / b ^ (2 * N₀ + 1))
    (hend : P 0 ∉ HigherDimLFPP.DGZ.obox x (b ^ 2 * Real.sqrt R₀ * Real.sqrt r) ∧
      P L ∉ HigherDimLFPP.DGZ.obox x (b ^ 2 * Real.sqrt R₀ * Real.sqrt r)) :
    visitSpan P L (HigherDimLFPP.DGZ.cbox x r) ≤
      (b / R₀) ^ (θd * (-Real.log q) / (2 * Real.log b)) * L *
        r ^ (θd * (-Real.log q) / (2 * Real.log b)) := by
  set β := θd * (-Real.log q) / (2 * Real.log b) with hβdef
  have hb0 : 0 < b := by linarith
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hbpow : ∀ k : ℕ, 0 < b ^ k := fun k => pow_pos hb0 k
  have hrR : r ≤ R₀ := hrr₀.trans (div_le_self hR₀.le (one_le_pow₀ hb.le))
  obtain ⟨m, hm1, hm2⟩ := exists_scale_index hR₀ hb hr hrR
  -- m is at least 2 N₀ + 1
  have hmN : 2 * N₀ + 1 ≤ m := by
    by_contra hlt
    push Not at hlt
    have : R₀ / b ^ (2 * N₀ + 1) ≤ R₀ / b ^ (m + 1) :=
      div_le_div_of_nonneg_left hR₀.le (hbpow _) (pow_le_pow_right₀ hb.le (by omega))
    linarith
  set n := m / 2 with hn
  set N := m - m / 2 with hNdef
  have hnN : n + N = m := by omega
  have hN₀ : N₀ ≤ N := by omega
  have hNreal : (m : ℝ) / 2 ≤ N := by
    have : m ≤ 2 * N := by omega
    have h' : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast this
    linarith
  -- endpoint condition for shell n
  have hradn : b * (R₀ / b ^ n) ≤ b ^ 2 * Real.sqrt R₀ * Real.sqrt r := by
    -- b^(2n+2) ≥ b^(m+1) > R₀ / r
    have h2 : (R₀ / r) < b ^ (2 * n + 2) := by
      have hlt : R₀ / r < b ^ (m + 1) := by
        rw [div_lt_iff₀ hr]; rw [div_lt_iff₀ (hbpow _)] at hm1; linarith
      exact hlt.trans_le (pow_le_pow_right₀ hb.le (by omega))
    have hsq : Real.sqrt (R₀ / r) < b ^ (n + 1) := by
      rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul'] at h2
      calc Real.sqrt (R₀ / r) < Real.sqrt ((b ^ (n + 1)) ^ 2) :=
            Real.sqrt_lt_sqrt (div_nonneg hR₀.le hr.le) h2
        _ = b ^ (n + 1) := Real.sqrt_sq (hbpow _).le
    have hsR : Real.sqrt (R₀ / r) = Real.sqrt R₀ / Real.sqrt r := Real.sqrt_div' _ hr.le
    rw [hsR, div_lt_iff₀ (Real.sqrt_pos.mpr hr)] at hsq
    have hR : R₀ = Real.sqrt R₀ * Real.sqrt R₀ := (Real.mul_self_sqrt hR₀.le).symm
    have he : b * (R₀ / b ^ n) = b * R₀ / b ^ n := by ring
    rw [he, div_le_iff₀ (hbpow n)]
    have hbn : b ^ (n + 1) = b ^ n * b := pow_succ b n
    rw [hbn] at hsq
    have hsqR : 0 < Real.sqrt R₀ := Real.sqrt_pos.mpr hR₀
    have hkey : Real.sqrt R₀ * Real.sqrt R₀ ≤ Real.sqrt R₀ * (b ^ n * b * Real.sqrt r) :=
      mul_le_mul_of_nonneg_left hsq.le hsqR.le
    calc b * R₀ = b * (Real.sqrt R₀ * Real.sqrt R₀) := by rw [← hR]
      _ ≤ b * (Real.sqrt R₀ * (b ^ n * b * Real.sqrt r)) :=
          mul_le_mul_of_nonneg_left hkey hb0.le
      _ = b ^ 2 * Real.sqrt R₀ * Real.sqrt r * b ^ n := by ring
  have hendn : P 0 ∉ HigherDimLFPP.DGZ.obox x (b * (R₀ / b ^ n)) ∧
      P L ∉ HigherDimLFPP.DGZ.obox x (b * (R₀ / b ^ n)) :=
    ⟨fun h => hend.1 (HigherDimLQGMetric.DGZ.obox_mono hradn h),
      fun h => hend.2 (HigherDimLQGMetric.DGZ.obox_mono hradn h)⟩
  have hidx := interior_span_index_bound D w hw hpos hlower hupper hC hq0 hq1.le hcontract
    hlo hhi x (fun k => R₀ / b ^ k) (fun k => (div_pos hR₀ (hbpow k)).le) hb.le
    (fun k => by
      rw [pow_succ]
      field_simp
      exact le_rfl) good buffer hsuccess hdens P hP hambient hfinite hspeed hL n N hN₀ hendn
  rw [hnN] at hidx
  -- span monotonicity down to radius r
  have hmono := visitSpan_mono P L (HigherDimLQGMetric.DGZ.cbox_mono (c := x) hm2)
  refine hmono.trans (hidx.trans ?_)
  -- q^(θ N) ≤ (b/R₀)^β r^β
  have hqθ : q ^ (θd * N) ≤ q ^ (θd * ((m : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (mul_le_mul_of_nonneg_left hNreal hθ.le)
  have hqb : q ^ (θd * ((m : ℝ) / 2)) = (b ^ m) ^ (-β) := by
    have hq : q = b ^ (Real.logb b q) := (Real.rpow_logb hb0 hb.ne' hq0).symm
    rw [hq, ← Real.rpow_mul hb0.le, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    congr 1
    rw [Real.logb, hβdef]
    field_simp
  have hbm : R₀ / (b * r) ≤ b ^ m := by
    rw [div_le_iff₀ (mul_pos hb0 hr)]
    rw [div_lt_iff₀ (hbpow _)] at hm1
    rw [pow_succ] at hm1
    nlinarith [hbpow m]
  have hβ : 0 ≤ β := by
    rw [hβdef]
    apply div_nonneg (mul_nonneg hθ.le (neg_nonneg.mpr (Real.log_nonpos hq0.le hq1.le)))
    linarith
  have hfinal : (b ^ m) ^ (-β) ≤ (b / R₀) ^ β * r ^ β := by
    calc (b ^ m : ℝ) ^ (-β) ≤ (R₀ / (b * r)) ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos (div_pos hR₀ (mul_pos hb0 hr)) hbm
            (neg_nonpos.mpr hβ)
      _ = (b / R₀) ^ β * r ^ β := by
          rw [Real.rpow_neg (div_pos hR₀ (mul_pos hb0 hr)).le, ← Real.inv_rpow
            (div_pos hR₀ (mul_pos hb0 hr)).le, inv_div]
          rw [show b * r / R₀ = b / R₀ * r by ring,
            Real.mul_rpow (div_pos hb0 hR₀).le hr.le]
  calc q ^ (θd * (N : ℝ)) * L ≤ (b ^ m) ^ (-β) * L :=
        mul_le_mul_of_nonneg_right (hqθ.trans hqb.le) hL
    _ ≤ (b / R₀) ^ β * r ^ β * L := mul_le_mul_of_nonneg_right hfinal hL
    _ = (b / R₀) ^ β * L * r ^ β := by ring


/-- When the path starts in the closed region, the visit span is the last
visit time. -/
theorem visitSpan_eq_sSup_of_start {X : Type*} {P : ℝ → X} {L : ℝ} {K : Set X}
    (hL : 0 ≤ L) (hp : P 0 ∈ K) :
    visitSpan P L K = sSup (visitTimes P L K) := by
  have h0 : (0 : ℝ) ∈ visitTimes P L K := ⟨⟨le_rfl, hL⟩, hp⟩
  have hne : (visitTimes P L K).Nonempty := ⟨0, h0⟩
  have hinf : sInf (visitTimes P L K) = 0 :=
    le_antisymm (csInf_le (visitTimes_bddBelow P L K) h0) (le_csInf hne fun _ ht => ht.1.1)
  simp only [visitSpan, if_pos hne, hinf, sub_zero]

/-- SV-15.13, endpoint shell step: for a weighted-arclength geodesic starting
at the endpoint `P 0` inside the closed hole `K`, an actual weighted shortcut
from `P 0` to a point `P u` after the last visit of `K`, of weighted cost at
most `κ (T_out − T_in) + H` (the menu attachment plus core connector of
(13.1)), gives the affine endpoint recurrence `T_in ≤ q T_out + (1-q) H`. -/
theorem endpoint_span_affine_of_shortcut {X : Type*} (G : ExtMetric X)
    {P : ℝ → X} {L : ℝ} (hL : 0 ≤ L)
    (hspeed : ∀ i ∈ Icc 0 L, ∀ j ∈ Icc 0 L, G (P i, P j) = ENNReal.ofReal |i - j|)
    {K : Set X} (hp : P 0 ∈ K) {Tout κ H u : ℝ} (hκ : 0 ≤ κ) (hH : 0 ≤ H)
    (hTT : visitSpan P L K ≤ Tout)
    (hu : sSup (visitTimes P L K) ≤ u) (huL : u ≤ L)
    {γ : ℝ → X} {e f : ℝ} (hγ : G.IsCurve γ e f) (hγe : γ e = P 0) (hγf : γ f = P u)
    (hγlen : G.len γ e f ≤ ENNReal.ofReal (κ * (Tout - visitSpan P L K) + H)) :
    visitSpan P L K ≤ (κ / (1 + κ)) * Tout + (1 - κ / (1 + κ)) * H := by
  apply affine_of_shortcut hκ
  have hu0 : 0 ≤ u := le_trans (by
    rw [← visitSpan_eq_sSup_of_start hL hp]; exact visitSpan_nonneg P L K) hu
  have hdist : G (P 0, P u) = ENNReal.ofReal u := by
    rw [hspeed 0 ⟨le_rfl, hL⟩ u ⟨hu0, huL⟩, zero_sub, abs_neg, abs_of_nonneg hu0]
  have hle : G (γ e, γ f) ≤ G.len γ e f := G.le_len γ hγ.1
  rw [hγe, hγf, hdist] at hle
  have hrhs : 0 ≤ κ * (Tout - visitSpan P L K) + H :=
    add_nonneg (mul_nonneg hκ (sub_nonneg.mpr hTT)) hH
  have hureal : u ≤ κ * (Tout - visitSpan P L K) + H :=
    (ENNReal.ofReal_le_ofReal_iff hrhs).mp (hle.trans hγlen)
  rw [visitSpan_eq_sSup_of_start hL hp] at hureal ⊢
  linarith


/-- SV-15.13, deterministic assembly of Lemma 13.13 on the good event: for a
weighted geodesic `P` (weight in `[λ, Λ]`), with successful nested shells and
good density `θ` (threshold `N₀`) around every center of the confinement
compact `K`, and endpoint prefix bounds `H s^γ`, every closed cube of radius
`r ≤ r₀` centered in `K` has span at most `C' r^{β'}` with
`β' = min β (γ/2)`, `β = θ|log q|/(2 log b)`. The constants depend only on
the displayed parameters and on `L`, never on the weight or geodesic. -/
theorem lemma_13_13_deterministic {d : ℕ} (D : ExtMetric (Space d))
    (w : Space d → ℝ) (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x)
    {lower upper C L q θd R₀ b H γ r₀ : ℝ} (hlower : 0 < lower)
    (hupper : 0 ≤ upper) (hC : 0 ≤ C)
    (hq0 : 0 < q) (hq1 : q < 1) (hcontract : shellContraction lower upper C ≤ q)
    (hθ : 0 < θd) (hR₀ : 0 < R₀) (hb : 1 < b) (hH : 0 ≤ H) (hγ : 0 < γ)
    (hlo : ∀ x, lower ≤ w x) (hhi : ∀ x, w x ≤ upper)
    (K : Set (Space d)) (good : Space d → ℕ → Bool) (buffer : Space d → ℕ → Set (Space d))
    (hsuccess : ∀ x ∈ K, ∀ k, good x k → AllArmAnnulus D
      (HigherDimLFPP.DGZ.cbox x (R₀ / b ^ k))
      (HigherDimLFPP.DGZ.obox x (b * (R₀ / b ^ k))) (buffer x k) univ C)
    {N₀ : ℕ} (hdens : ∀ x ∈ K, ∀ n N : ℕ, N₀ ≤ N →
      θd * N ≤ (((Finset.range N).filter (fun k => good x (n + k))).card : ℝ))
    (P : ℝ → Space d) (hP : D.IsCurve P 0 L)
    (hambient : ContinuousOn P (Icc 0 L)) (hfinite : D.len P 0 L < ∞)
    (hspeed : ∀ i ∈ Icc 0 L, ∀ j ∈ Icc 0 L,
      D.weighted w hw hpos (P i, P j) = ENNReal.ofReal |i - j|)
    (hL : 0 ≤ L) (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hr₀N : r₀ ≤ R₀ / b ^ (2 * N₀ + 1))
    (hr₀c : r₀ ≤ (b ^ 2 * Real.sqrt R₀) ^ 2)
    (hendpoint : ∀ s, 0 < s → s ≤ 2 * (b ^ 2 * Real.sqrt R₀) * Real.sqrt r₀ →
      visitSpan P L (HigherDimLFPP.DGZ.cbox (P 0) s) ≤ H * s ^ γ ∧
      visitSpan P L (HigherDimLFPP.DGZ.cbox (P L) s) ≤ H * s ^ γ) :
    ∀ x ∈ K, ∀ r, 0 < r → r ≤ r₀ →
      visitSpan P L (HigherDimLFPP.DGZ.cbox x r) ≤
        max ((b / R₀) ^ (θd * (-Real.log q) / (2 * Real.log b)) * L)
            (H * (2 * (b ^ 2 * Real.sqrt R₀)) ^ γ) *
          r ^ (min (θd * (-Real.log q) / (2 * Real.log b)) (γ / 2)) := by
  have hβ : 0 < θd * (-Real.log q) / (2 * Real.log b) := by
    apply div_pos (mul_pos hθ (neg_pos.mpr (Real.log_neg hq0 hq1)))
    linarith [Real.log_pos hb]
  have hc : 0 < b ^ 2 * Real.sqrt R₀ := by
    have := Real.sqrt_pos.mpr hR₀; positivity
  apply span_power_law_of_interior_and_endpoint P L K
    (mul_nonneg (Real.rpow_nonneg (div_pos (by linarith) hR₀).le _) hL) hH hβ hγ hc hr₀ hr₀1
  · intro r hr hrr
    have hsr : Real.sqrt r ≤ b ^ 2 * Real.sqrt R₀ := by
      calc Real.sqrt r ≤ Real.sqrt ((b ^ 2 * Real.sqrt R₀) ^ 2) :=
            Real.sqrt_le_sqrt (hrr.trans hr₀c)
        _ = b ^ 2 * Real.sqrt R₀ := Real.sqrt_sq hc.le
    calc r = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt hr.le).symm
      _ ≤ (b ^ 2 * Real.sqrt R₀) * Real.sqrt r :=
          mul_le_mul_of_nonneg_right hsr (Real.sqrt_nonneg r)
  · intro x hxK r hr hrr h0 h1
    exact interior_span_power_law D w hw hpos hlower hupper hC hq0 hq1 hcontract hθ hR₀ hb
      hlo hhi x (good x) (buffer x) (hsuccess x hxK) (hdens x hxK) P hP hambient hfinite
      hspeed hL r hr (hrr.trans hr₀N) ⟨h0, h1⟩
  · exact hendpoint

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.interior_span_index_bound
#print axioms PositiveQMetric.S15.span_power_law_of_interior_and_endpoint
#print axioms PositiveQMetric.S15.interior_span_power_law
#print axioms PositiveQMetric.S15.endpoint_span_affine_of_shortcut
#print axioms PositiveQMetric.S15.lemma_13_13_deterministic
