import PositiveQMetric.S20.B2_Replacements
import PositiveQMetric.S20.B2_Caterpillar
import HigherDimLFPP.Exist.Discretize

/-!
# SV-20.9: cheap detours at every geodesic point — the deterministic deduction

Paper p. 90–91, text lines 4800–4815 (first paragraph of the proof of Proposition 13.40);
blueprint SV-20.9.

On one sample, three families of facts are assumed (their almost-sure validity is the
probabilistic half, `B2_09Event`):

* (H1) `S20GridDetours`: for every bounded cube, from some stage `n` on, every common grid
  center `w` of mesh `2^{-2n}/16` has a successful radius `r = 2^{-m}`, `n ≤ m ≤ 2n`, i.e. the
  conclusion of SV-20.8 holds at `(w, r)` (`S20LocalDetours`: every finite canonical geodesic
  through the inner test cube `B_r(w)` with endpoints outside the outer buffer `B_{4r}(w)` has a
  protected replacement inside the buffer, straddling the given time, of cost `≤ K s_r(w)`);
* (H2) `S20GridCrossings`: for every rational `η > 0`, eventually every grid center and every
  candidate radius has crossing distance `X_r(w) ≥ r^η s_r(w)` across the test shell;
* (H3) `S20GeodesicOccupation` (Lemma 13.13): visits of a geodesic to a small cube of side `ρ`
  around an interior point have `E`-diameter `≤ C ρ^β`.

`s20_09_smallReplacements_of_grid` deduces the conclusion of SV-20.9, `S20SmallReplacements`:
at the nearest grid center `w` of an interior point `x = J(t)`, a subarm of `J` crosses the test
shell, so `r^η s_r(w) ≤ X_r(w) ≤ C (3r)^β`; with `η < β` the detour cost `K s_r(w)` tends to
zero, its image lies in `B_{4r}(w) ⊆ B_{5r}(x)`, and its contact times tend to `t` by
continuity of the inverse of `J`. No law is recentered at the random point `x`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric
open LQGMetric.MetricGeometry
open scoped ENNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

variable {d : ℕ}

/-- Conclusion of SV-20.8 at the center `w` and scale `r`, with scale unit `s` (the scaling of
Lemma 13.39: cost `≤ K s_r(w)`). -/
def S20LocalDetours (E D : ExtMetric (Space d)) (c₀ K s : ℝ) (w : Space d) (r : ℝ) : Prop :=
  ∀ (J : ℝ → Space d) (c e : ℝ), S20GeodesicPiece E J c e → ∀ t ∈ Ioo c e, J t ∈ obox w r →
    J c ∉ obox w (4 * r) → J e ∉ obox w (4 * r) →
    ∃ (R : ℝ → Space d) (sm sp u v a : ℝ), c ≤ sm ∧ sm < t ∧ t < sp ∧ sp ≤ e ∧
      E.IsCurve R 0 1 ∧ ContinuousOn R (Icc 0 1) ∧ InjOn R (Icc 0 1) ∧
      R 0 = J sm ∧ R 1 = J sp ∧ (∀ σ ∈ Ioo (0 : ℝ) 1, R σ ∉ J '' Icc c e) ∧
      MapsTo R (Icc 0 1) (obox w (4 * r)) ∧ E.len R 0 1 ≤ ENNReal.ofReal (K * s) ∧
      0 < u ∧ u < v ∧ v < 1 ∧ 0 < a ∧
      E.len R u v < ENNReal.ofReal (c₀ * a) ∧ ENNReal.ofReal a < D (R u, R v)

/-- The crossing distance of the test shell `B_{2r}(w) \ B_r(w)` is at least `X`. -/
def S20ShellCrossing (E : ExtMetric (Space d)) (X : ℝ) (w : Space d) (r : ℝ) : Prop :=
  ∀ y z, y ∈ obox w r → z ∉ obox w (2 * r) → ENNReal.ofReal X ≤ E (y, z)

/-- Lemma 13.13 in the form used here: positive-power occupation of canonical geodesics. -/
def S20GeodesicOccupation (E : ExtMetric (Space d)) : Prop :=
  ∀ (J : ℝ → Space d) (c e : ℝ), S20GeodesicPiece E J c e → ∀ t ∈ Ioo c e,
    ∃ C β ρ₀ : ℝ, 0 ≤ C ∧ 0 < β ∧ 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ < ρ₀ →
      ∀ σ ∈ Icc c e, ∀ σ' ∈ Icc c e, J σ ∈ obox (J t) ρ → J σ' ∈ obox (J t) ρ →
        E (J σ, J σ') ≤ ENNReal.ofReal (C * ρ ^ β)

/-- The common grid mesh `2^{-2n}/16`. -/
def s20mesh (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (2 * n) / 16

/-- The common grid at stage `n`. -/
def s20Grid (n : ℕ) : Set (Space d) := {w | ∀ i, ∃ k : ℤ, w i = s20mesh n * k}

/-- Candidate radius `2^{-m}`. -/
def s20rad (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ m

/-- (H1) Eventually successful local detours at every grid center of every bounded cube. -/
def S20GridDetours (E D : ExtMetric (Space d)) (c₀ K : ℝ) (sc : ℝ → Space d → ℝ) : Prop :=
  ∀ R : ℕ, ∀ᶠ n in atTop, ∀ w ∈ s20Grid (d := d) n, (∀ i, |w i| ≤ R) →
    ∃ m, n ≤ m ∧ m ≤ 2 * n ∧ S20LocalDetours E D c₀ K (sc (s20rad m) w) w (s20rad m)

/-- (H2) Eventually `X_r(w) ≥ r^η s_r(w)` at every grid center and candidate radius. -/
def S20GridCrossings (E : ExtMetric (Space d)) (sc : ℝ → Space d → ℝ) : Prop :=
  ∀ η : ℚ, 0 < η → ∀ R : ℕ, ∀ᶠ n in atTop, ∀ w ∈ s20Grid (d := d) n, (∀ i, |w i| ≤ R) →
    ∀ m, n ≤ m → m ≤ 2 * n →
      S20ShellCrossing E (s20rad m ^ (η : ℝ) * sc (s20rad m) w) w (s20rad m)

/-- A sup-norm box lies in a Euclidean ball. -/
theorem s20b2_dist_le_of_mem_obox {x c : Space d} {θ : ℝ} (hθ : 0 ≤ θ)
    (hx : x ∈ obox c θ) : dist x c ≤ ((d : ℝ) + 1) * θ := by
  rw [EuclideanSpace.dist_eq]
  rw [Real.sqrt_le_left (by positivity)]
  have hterm : ∀ i, dist (x i) (c i) ^ 2 ≤ θ ^ 2 := fun i => by
    rw [Real.dist_eq]
    have := hx i
    have h0 := abs_nonneg (x i - c i)
    nlinarith
  calc ∑ i, dist (x i) (c i) ^ 2 ≤ ∑ _i : Fin d, θ ^ 2 := Finset.sum_le_sum fun i _ => hterm i
    _ = (d : ℝ) * θ ^ 2 := by simp
    _ ≤ (((d : ℝ) + 1) * θ) ^ 2 := by nlinarith [sq_nonneg θ, sq_nonneg ((d : ℝ) * θ)]

/-- Boxes around nearby centers. -/
theorem s20_obox_shift {w x z : Space d} {a b : ℝ} (hwx : ∀ i, |x i - w i| ≤ b)
    (hz : z ∈ obox w a) : z ∈ obox x (a + b) := fun i => by
  have h1 := hz i
  have h2 := hwx i
  calc |z i - x i| = |(z i - w i) - (x i - w i)| := by ring_nf
    _ ≤ |z i - w i| + |x i - w i| := abs_sub _ _
    _ < a + b := by linarith

/-- The scale estimate `r^η s ≤ C (3r)^β ⇒ s ≤ C 3^β r^{β-η}`. -/
theorem s20_scale_bound {r s C β η : ℝ} (hr : 0 < r) (h : r ^ η * s ≤ C * (3 * r) ^ β) :
    s ≤ C * 3 ^ β * r ^ (β - η) := by
  have hrη : 0 < r ^ η := Real.rpow_pos_of_pos hr _
  have e1 : (3 * r) ^ β = 3 ^ β * r ^ β := Real.mul_rpow (by norm_num) hr.le
  have e2 : r ^ β = r ^ (β - η) * r ^ η := by
    rw [← Real.rpow_add hr]
    ring_nf
  rw [e1, e2] at h
  have : r ^ η * s ≤ r ^ η * (C * 3 ^ β * r ^ (β - η)) := by
    calc r ^ η * s ≤ C * (3 ^ β * (r ^ (β - η) * r ^ η)) := h
      _ = r ^ η * (C * 3 ^ β * r ^ (β - η)) := by ring
  exact le_of_mul_le_mul_left this hrη

/-- Smallness of `A r^γ`. -/
theorem s20_cost_small {A γ εL : ℝ} (hA : 0 ≤ A) (hγ : 0 < γ) (hεL : 0 < εL) :
    ∃ ρe > 0, ∀ r, 0 < r → r ≤ ρe → A * r ^ γ < εL := by
  refine ⟨(εL / (2 * (A + 1))) ^ γ⁻¹, Real.rpow_pos_of_pos (by positivity) _, fun r hr hre => ?_⟩
  have h1 : r ^ γ ≤ ((εL / (2 * (A + 1))) ^ γ⁻¹) ^ γ := Real.rpow_le_rpow hr.le hre hγ.le
  rw [Real.rpow_inv_rpow (by positivity) hγ.ne'] at h1
  have h2 : A * r ^ γ ≤ A * (εL / (2 * (A + 1))) := mul_le_mul_of_nonneg_left h1 hA
  have h3 : A * (εL / (2 * (A + 1))) < εL := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- The nearest grid point. -/
theorem s20_grid_point (n : ℕ) (x : Space d) :
    ∃ w ∈ s20Grid (d := d) n, ∀ i, |x i - w i| ≤ s20mesh n / 2 := by
  set h := s20mesh n with hh
  have hhpos : 0 < h := by rw [hh, s20mesh]; positivity
  refine ⟨WithLp.toLp 2 (fun i => h * round (x i / h)), fun i => ⟨round (x i / h), rfl⟩,
    fun i => ?_⟩
  change |x i - h * round (x i / h)| ≤ h / 2
  have := abs_sub_round (x i / h)
  calc |x i - h * round (x i / h)| = h * |x i / h - round (x i / h)| := by
        rw [← abs_of_pos hhpos, ← abs_mul, abs_of_pos hhpos]
        congr 1
        field_simp
    _ ≤ h * (1 / 2) := mul_le_mul_of_nonneg_left this hhpos.le
    _ = h / 2 := by ring

/-- A crossing time of the test shell before `t`. -/
theorem s20_crossing_time {J : ℝ → Space d} {c t : ℝ} {w : Space d} {r : ℝ} (hr : 0 < r)
    (hct : c ≤ t) (hJc : ContinuousOn J (Icc c t)) (hJt : J t ∈ obox w r)
    (hJcout : J c ∉ obox w (4 * r)) :
    ∃ c' ∈ Icc c t, J c' ∉ obox w (2 * r) ∧ ∀ i, |J c' i - w i| ≤ 2 * r := by
  set f : ℝ → ℝ := fun σ => ‖WithLp.ofLp (J σ - w)‖ with hf
  have hfc : ContinuousOn f (Icc c t) :=
    ((PiLp.continuous_ofLp 2 _).norm.comp (continuous_id.sub continuous_const)).comp_continuousOn
      hJc
  have hcoord : ∀ σ i, |J σ i - w i| ≤ f σ := fun σ i => by
    have h1 := norm_le_pi_norm (WithLp.ofLp (J σ - w)) i
    rw [Real.norm_eq_abs] at h1
    exact h1
  have hfc_ge : 2 * r ≤ f c := by
    have : ¬ ∀ i, |J c i - w i| < 4 * r := hJcout
    push Not at this
    obtain ⟨i, hi⟩ := this
    have := hcoord c i
    linarith
  have hft_le : f t ≤ 2 * r := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    have := hJt i
    change |J t i - w i| ≤ 2 * r
    linarith
  obtain ⟨c', hc', hfc'⟩ := intermediate_value_Icc' hct hfc ⟨hft_le, hfc_ge⟩
  refine ⟨c', hc', fun hin => ?_, fun i => (hcoord c' i).trans hfc'.le⟩
  have : f c' < 2 * r := (pi_norm_lt_iff (by positivity)).mpr fun i => by
    rw [Real.norm_eq_abs]
    exact hin i
  linarith

/-- **SV-20.9, deterministic half.** Grid detours, crossing lower bounds and geodesic
occupation give arbitrarily small protected replacements at every geodesic point. -/
theorem s20_09_smallReplacements_of_grid {E D : ExtMetric (Space d)} {c₀ K : ℝ} (hK : 0 ≤ K)
    {sc : ℝ → Space d → ℝ} (hdet : S20GridDetours E D c₀ K sc)
    (hcross : S20GridCrossings E sc) (hocc : S20GeodesicOccupation E) :
    S20SmallReplacements E D c₀ := by
  intro J c e hJ t ht εx εt εL hεx hεt hεL
  have hJc := hJ.2.2.1
  have hJi := hJ.2.2.2.1
  have htce : t ∈ Icc c e := Ioo_subset_Icc_self ht
  obtain ⟨C, β, ρ₀, hC, hβ, hρ₀, hoccJ⟩ := hocc J c e hJ t ht
  obtain ⟨η, hη0, hηβ⟩ := exists_rat_btwn hβ
  have hηQ : (0 : ℚ) < η := by exact_mod_cast hη0
  have hγpos : 0 < β - (η : ℝ) := by linarith
  have hxc : 0 < dist (J c) (J t) := dist_pos.mpr fun h =>
    (ne_of_lt ht.1) (hJi ⟨le_rfl, hJ.1.le⟩ htce h)
  have hxe : 0 < dist (J e) (J t) := dist_pos.mpr fun h =>
    (ne_of_lt ht.2).symm (hJi ⟨hJ.1.le, le_rfl⟩ htce h)
  obtain ⟨θt, hθt, hinv⟩ := s20_inverse_near hJc hJi htce hεt
  obtain ⟨ρe, hρe, hcostρ⟩ := s20_cost_small (A := K * C * 3 ^ β) (by positivity) hγpos hεL
  obtain ⟨ρ₁, hρ₁pos, hρ₁a, hρ₁e, hρ₁c, hρ₁d, hρ₁x, hρ₁t⟩ : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ ρ₀ / 6 ∧
      ρ₁ ≤ ρe ∧ 6 * ((d : ℝ) + 1) * ρ₁ ≤ dist (J c) (J t) ∧
      6 * ((d : ℝ) + 1) * ρ₁ ≤ dist (J e) (J t) ∧
      6 * ((d : ℝ) + 1) * ρ₁ ≤ εx ∧ 6 * ((d : ℝ) + 1) * ρ₁ ≤ θt := by
    set k := 6 * ((d : ℝ) + 1) with hk
    have hk0 : 0 < k := by positivity
    refine ⟨min (min (ρ₀ / 6) ρe) (min (dist (J c) (J t) / k) (min (dist (J e) (J t) / k)
      (min (εx / k) (θt / k)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (by positivity) hρe) (lt_min (by positivity) (lt_min (by positivity)
        (lt_min (by positivity) (by positivity))))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · calc k * _ ≤ k * (dist (J c) (J t) / k) := mul_le_mul_of_nonneg_left
            ((min_le_right _ _).trans (min_le_left _ _)) hk0.le
        _ = dist (J c) (J t) := mul_div_cancel₀ _ hk0.ne'
    · calc k * _ ≤ k * (dist (J e) (J t) / k) := mul_le_mul_of_nonneg_left
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hk0.le
        _ = dist (J e) (J t) := mul_div_cancel₀ _ hk0.ne'
    · calc k * _ ≤ k * (εx / k) := mul_le_mul_of_nonneg_left
            ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
              (min_le_left _ _)))) hk0.le
        _ = εx := mul_div_cancel₀ _ hk0.ne'
    · calc k * _ ≤ k * (θt / k) := mul_le_mul_of_nonneg_left
            ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
              (min_le_right _ _)))) hk0.le
        _ = θt := mul_div_cancel₀ _ hk0.ne'
  -- the stage
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hdet (⌈‖J t‖⌉₊ + 1))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hcross η hηQ (⌈‖J t‖⌉₊ + 1))
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hρ₁pos (by norm_num : (1 / 2 : ℝ) < 1)
  set n := max (max N₁ N₂) n₀ with hn
  have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hnN₂ : N₂ ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hrn : (1 / 2 : ℝ) ^ n < ρ₁ :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)) hn₀
  -- the nearest grid center
  obtain ⟨w, hwgrid, hwx⟩ := s20_grid_point n (J t)
  have hmesh : s20mesh n / 2 ≤ 1 := by
    have : (1 / 2 : ℝ) ^ (2 * n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [s20mesh]
    linarith
  have hwR : ∀ i, |w i| ≤ ((⌈‖J t‖⌉₊ + 1 : ℕ) : ℝ) := by
    intro i
    have h1 : |J t i| ≤ ‖J t‖ := by
      have := PiLp.norm_apply_le (J t) i
      simpa [Real.norm_eq_abs] using this
    have h2 : ‖J t‖ ≤ ⌈‖J t‖⌉₊ := Nat.le_ceil _
    have h3 := hwx i
    have h4 : |w i| ≤ |J t i| + |J t i - w i| := by
      calc |w i| = |J t i - (J t i - w i)| := by ring_nf
        _ ≤ |J t i| + |J t i - w i| := abs_sub _ _
    push_cast
    linarith
  obtain ⟨m, hnm, hm2n, hloc⟩ := hN₁ n hnN₁ w hwgrid hwR
  have hcr := hN₂ n hnN₂ w hwgrid hwR m hnm hm2n
  set r := s20rad m with hr
  have hrpos : 0 < r := by rw [hr, s20rad]; positivity
  have hr_lt : r < ρ₁ :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm) hrn
  have hr_ge : (1 / 2 : ℝ) ^ (2 * n) ≤ r := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm2n
  have hwx' : ∀ i, |J t i - w i| ≤ r / 32 := fun i => by
    have := hwx i
    rw [s20mesh] at this
    linarith
  have hxw : J t ∈ obox w r := fun i => by
    have := hwx' i
    linarith
  -- boxes around `w` lie in boxes around `x`
  have h5 : ∀ z ∈ obox w (4 * r), dist z (J t) < 6 * ((d : ℝ) + 1) * ρ₁ := by
    intro z hz
    have hz' : z ∈ obox (J t) (5 * r) := fun i => by
      have := s20_obox_shift hwx' hz i
      linarith
    have := s20b2_dist_le_of_mem_obox (by positivity) hz'
    have : ((d : ℝ) + 1) * (5 * r) < 6 * ((d : ℝ) + 1) * ρ₁ := by nlinarith
    linarith
  have hJcout : J c ∉ obox w (4 * r) := fun hz => by
    have := h5 _ hz
    linarith
  have hJeout : J e ∉ obox w (4 * r) := fun hz => by
    have := h5 _ hz
    linarith
  obtain ⟨R, sm, sp, u, v, a, hcsm, hsmt, htsp, hspe, hRc, hRcont, hRi, hR0, hR1, hRoff, hRbox,
    hRlen, hu, huv, hv, ha, hlen, hlow⟩ := hloc J c e hJ t ht hxw hJcout hJeout
  -- crossing and occupation
  obtain ⟨c', hc', hc'out, hc'w⟩ := s20_crossing_time hrpos ht.1.le
    (hJc.mono (Icc_subset_Icc le_rfl ht.2.le)) hxw hJcout
  have hc'x : J c' ∈ obox (J t) (3 * r) := fun i => by
    have h3 := hwx' i
    have h4 : |J c' i - J t i| ≤ |J c' i - w i| + |J t i - w i| := by
      calc |J c' i - J t i| = |(J c' i - w i) - (J t i - w i)| := by ring_nf
        _ ≤ |J c' i - w i| + |J t i - w i| := abs_sub _ _
    linarith [hc'w i]
  have hxx : J t ∈ obox (J t) (3 * r) := fun i => by simp; positivity
  have hocc' := hoccJ (3 * r) (by positivity) (by linarith) t htce c'
    ⟨hc'.1, hc'.2.trans ht.2.le⟩ hxx hc'x
  have hlow' : r ^ (η : ℝ) * sc r w ≤ C * (3 * r) ^ β :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ((hcr (J t) (J c') hxw hc'out).trans hocc')
  have hs_le := s20_scale_bound hrpos hlow'
  have hcost : K * sc r w < εL := by
    have h1 : K * sc r w ≤ K * C * 3 ^ β * r ^ (β - η) := by
      have := mul_le_mul_of_nonneg_left hs_le hK
      calc K * sc r w ≤ K * (C * 3 ^ β * r ^ (β - η)) := this
        _ = K * C * 3 ^ β * r ^ (β - η) := by ring
    exact lt_of_le_of_lt h1 (hcostρ r hrpos (hr_lt.le.trans hρ₁e))
  -- assemble the small protected replacement
  have hsm_box : J sm ∈ obox w (4 * r) := hR0 ▸ hRbox ⟨le_rfl, zero_le_one⟩
  have hsp_box : J sp ∈ obox w (4 * r) := hR1 ▸ hRbox ⟨zero_le_one, le_rfl⟩
  have hsmt' := hinv sm ⟨hcsm, hsmt.le.trans htce.2⟩ ((h5 _ hsm_box).trans_le hρ₁t)
  have hspt' := hinv sp ⟨htce.1.trans htsp.le, hspe⟩ ((h5 _ hsp_box).trans_le hρ₁t)
  refine ⟨R, sm, sp, u, v, a, ⟨?_, hsmt⟩, ⟨htsp, ?_⟩, hcsm, hspe, hRc, hRcont, hRi, hR0, hR1,
    hRoff, fun σ hσ => ?_, ?_, hu, huv, hv, ha, hlen, hlow⟩
  · linarith [(abs_lt.mp hsmt').1]
  · linarith [(abs_lt.mp hspt').2]
  · rw [mem_ball]
    exact (h5 _ (hRbox hσ)).trans_le hρ₁x
  · exact lt_of_le_of_lt hRlen ((ENNReal.ofReal_lt_ofReal_iff hεL).mpr hcost)

#print axioms s20_09_smallReplacements_of_grid

end PositiveQMetric
