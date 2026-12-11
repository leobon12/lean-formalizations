import PositiveQMetric.S18.O1Clip
import PositiveQMetric.S16.BoundaryAccess

/-!
# O1-Pend, part 1: Lemma 13.16's pendant at one point from small successful annuli (deterministic)

`O1PendantAt E' w r tol x G` asks for a root `q`, a rational interior port `p` (`7/4 < |p − w|/r < 2`), an
injective `E'`-path from `q` to `p` inside `G ∩ {7/4 < |· − w|/r < 5}` of length `≤ tol`, and closed-exterior
access from `x` to `q` of length `< tol/2`. The pendant need not be one-sided, so the root is the point itself
(`q := x`, access `Path.refl`), and the pendant is built in one small annulus around `x`:

* a short initial piece `P` of an injective finite-length path from `x` (`s16_exists_short_initial_subarc`),
* the clipped all-arm connector of the annulus (`o1clip_allArm`) from `P` to a fixed **corner route** `Q` (an
  `E'`-route from the rational corner `c₀ + (3/4) s σ` of the hole to the far corner `c₀ + 65 s σ`, the sign vector
  `σ` pointing from `x` towards `w`, so the corner is strictly inside the collector),
* `Q` reversed back to the corner, and an injective sub-path (`s16_exists_injective_path_of_finite_path`).

The crossing bound makes the unit small (`a·u ≤ len P < τ`), so the whole pendant costs at most
`(3 + Hc/a)(τ + M τ/a)` (`o1pend_join`). `o1pend_at` assembles this at a point with successful annuli at
arbitrarily small scales.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

section Det

variable {d : ℕ}

/-! ## §1. Sign vectors and corners -/

/-- The sign vector of `σ` (`true ↦ 1`, `false ↦ −1`). -/
def o1pendSv (σ : Fin d → Bool) : Space d := WithLp.toLp 2 (fun i => if σ i then (1 : ℝ) else -1)

theorem o1pend_sv_apply (σ : Fin d → Bool) (i : Fin d) :
    o1pendSv σ i = if σ i then (1 : ℝ) else -1 := rfl

theorem o1pend_abs_sv (σ : Fin d → Bool) (i : Fin d) : |o1pendSv σ i| = 1 := by
  rw [o1pend_sv_apply]; split_ifs <;> simp

theorem o1pend_cR_smul_sv (σ : Fin d → Bool) (hd : 0 < d) {l : ℝ} (hl : 0 ≤ l) :
    cubicalRadius (l • o1pendSv σ) = l := by
  rw [cubicalRadius_smul, abs_of_nonneg hl]
  have h1 : cubicalRadius (o1pendSv σ) = 1 := by
    apply le_antisymm
    · unfold cubicalRadius
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      rw [Real.norm_eq_abs]; exact (o1pend_abs_sv σ i).le
    · have := abs_apply_le_cubicalRadius (o1pendSv σ) ⟨0, hd⟩
      rwa [o1pend_abs_sv] at this
  rw [h1, mul_one]

/-- The near corner (unit frame). -/
def o1pendU (σ : Fin d → Bool) : Space d := (3 / 4 : ℝ) • o1pendSv σ

/-- The far corner (unit frame). -/
def o1pendV (σ : Fin d → Bool) : Space d := (65 : ℝ) • o1pendSv σ

/-- The rational near corner at the grid point `q`, level `j`. -/
def o1pendP (q : Fin d → ℚ) (j : ℤ) (σ : Fin d → Bool) : Fin d → ℚ :=
  fun i => q i + 2 * (64 : ℚ) ^ j * (3 / 4) * (if σ i then 1 else -1)

theorem o1pend_ratP (q : Fin d → ℚ) (j : ℤ) (σ : Fin d → Bool) :
    ratPt (o1pendP q j σ) = ratPt q + (2 * (64 : ℝ) ^ j) • o1pendU σ := by
  ext i
  simp only [ratPt, o1pendP, o1pendU, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, o1pend_sv_apply]
  split_ifs <;> push_cast <;> ring

/-- The placed shell, as a cubical-radius condition. -/
theorem o1pend_mem_shell {w x : Space d} {r lo hi : ℝ} (hr : 0 < r) :
    x ∈ t18o1Pt w r '' o1pShell lo hi ↔ lo * r < cubicalRadius (x - w) ∧ cubicalRadius (x - w) < hi * r := by
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    have e : t18o1Pt w r u - w = r • u := by unfold t18o1Pt; abel
    rw [e, cubicalRadius_smul, abs_of_pos hr]
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨r⁻¹ • (x - w), ⟨?_, ?_⟩, ?_⟩
    · rw [cubicalRadius_smul, abs_of_pos (inv_pos.2 hr), lt_inv_mul_iff₀ hr]; linarith
    · rw [cubicalRadius_smul, abs_of_pos (inv_pos.2 hr), inv_mul_lt_iff₀ hr]; linarith
    · simp only [t18o1Pt, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

/-! ## §2. Paths as curves -/

theorem o1pend_curve_of_path (A : ExtMetric (Space d)) (hval : Continuous A.val) {x y : Space d}
    (γ : Path (A.pt x) (A.pt y)) :
    A.IsCurve (fun t => A.val (γ.extend t)) 0 1 ∧ ContinuousOn (fun t => A.val (γ.extend t)) (Icc 0 1) ∧
      A.len (fun t => A.val (γ.extend t)) 0 1 = pathLength γ ∧
      (fun t => A.val (γ.extend t)) 0 = x ∧ (fun t => A.val (γ.extend t)) 1 = y := by
  refine ⟨⟨zero_le_one, γ.continuous_extend.continuousOn⟩,
    (hval.comp γ.continuous_extend).continuousOn, rfl, ?_, ?_⟩
  · show A.val (γ.extend 0) = x
    rw [Path.extend_zero]; rfl
  · show A.val (γ.extend 1) = y
    rw [Path.extend_one]; rfl

/-! ## §3. The join -/

/-- **The pendant join in one annulus** (deterministic): a short arm `P` from the hole leaving the outer cube, the
crossing and clipped-core bounds of the annulus, and a route from a hole point `y` to a point `b` outside the outer
cube give an injective path from `P 0` to `y` inside `U`, of length `≤ (3 + Hc/a)(τ + M τ/a)`. -/
theorem o1pend_join (A : ExtMetric (Space d)) (hval : Continuous A.val) {c₀ : Space d}
    {s u a Hc M τ : ℝ} (hs : 0 < s) (hu : 0 < u) (ha : 0 < a) (hHc : 0 ≤ Hc) (hM : 0 ≤ M) (hτ : 0 < τ)
    {U Kc : Set (Space d)}
    (hband : ∀ x, x ∈ cbox c₀ (64 * s) → x ∉ obox c₀ s → x ∈ Kc) (hKU : Kc ⊆ U)
    (hcross : MiddleShellLowerCrossing A c₀ (2 * s) (a * u))
    (hcore : S15.localCoreExcess (S15.localRho A Kc) Kc (cbox c₀ s) (obox c₀ (64 * s)) 1 u ≤
      ENNReal.ofReal Hc)
    {y b : Space d} (hy : y ∈ obox c₀ s) (hb : b ∉ obox c₀ (64 * s))
    (hroute : O1Route A U y b (ENNReal.ofReal (M * u)))
    {P : ℝ → Space d} {T : ℝ} (hP : A.IsCurve P 0 T) (hPc : ContinuousOn P (Icc 0 T))
    (hPlen : A.len P 0 T < ENNReal.ofReal τ) (hPU : MapsTo P (Icc 0 T) U)
    (hP0 : P 0 ∈ obox c₀ s) (hPT : P T ∉ obox c₀ (64 * s)) (hne : P 0 ≠ y) :
    ∃ pend : Path (A.pt (P 0)) (A.pt y), Function.Injective pend ∧ (∀ t, A.val (pend t) ∈ U) ∧
      pathLength pend ≤ ENNReal.ofReal ((3 + Hc / a) * (τ + M * (τ / a))) := by
  have hs64 : 0 < 64 * s := by positivity
  set C0 : ℝ := 2 + Hc / a with hC0
  have hC00 : 0 ≤ C0 := by positivity
  -- the unit is small
  have hcr := o1clip_len_ge_cross A hs hcross hP.1 hPc ((o1clip_mem_obox_iff hs).1 hP0).le
    (by rw [o1clip_mem_obox_iff hs64, not_lt] at hPT; exact hPT)
  have hau : a * u < τ := (ENNReal.ofReal_lt_ofReal_iff hτ).1 (hcr.trans_lt hPlen)
  have hut : u ≤ τ / a := by rw [le_div_iff₀ ha]; linarith
  -- the connector
  have hAA := o1clip_allArm A hval (Hh := obox c₀ s) (W := Kc) (F := univ) (Kc := Kc) hs hu ha hHc
    subset_rfl (fun x _ hc ho => hband x hc ho) subset_rfl (subset_univ _) hcross hcore
  obtain ⟨γQ, hγQU, hγQlen⟩ := hroute
  obtain ⟨hQcurve, hQc, hQlen, hQ0, hQ1⟩ := o1pend_curve_of_path A hval γQ
  set Q : ℝ → Space d := fun t => A.val (γQ.extend t) with hQdef
  have hQU : ∀ t, Q t ∈ U := fun t => by
    show A.val (γQ.extend t) ∈ U
    rw [Path.extend]
    exact hγQU _
  have hPfin : A.len P 0 T < ∞ := hPlen.trans ENNReal.ofReal_lt_top
  have hQfin : A.len Q 0 1 < ∞ := by
    rw [hQlen]; exact hγQlen.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨u', hu', v', hv', γ, e, f, hγ, hγK, hγe, hγf, hγlen⟩ := hAA P Q 0 T 0 1 hP hQcurve hPc hQc
    hPfin hQfin (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) hP0 hPT (by rw [hQ0]; exact hy)
    (by rw [hQ1]; exact hb)
  -- the three pieces
  obtain ⟨γ1, hγ1len, hγ1r⟩ := exists_path_of_curve (P := A.pt ∘ P) hu'.1
    (hP.2.mono (Icc_subset_Icc le_rfl hu'.2))
  obtain ⟨γ2, hγ2len, hγ2r⟩ := exists_path_of_curve (P := A.pt ∘ γ) hγ.1 hγ.2
  obtain ⟨γ3, hγ3len, hγ3r⟩ := exists_path_of_curve (P := A.pt ∘ Q) hv'.1
    (hQcurve.2.mono (Icc_subset_Icc le_rfl hv'.2))
  let γ2' : Path (A.pt (P u')) (A.pt (Q v')) :=
    γ2.cast (congrArg A.pt hγe.symm) (congrArg A.pt hγf.symm)
  let full0 : Path (A.pt (P 0)) (A.pt (Q 0)) := (γ1.trans γ2').trans γ3.symm
  have hy' : A.pt y = A.pt (Q 0) := by rw [hQ0]
  let full : Path (A.pt (P 0)) (A.pt y) := full0.cast rfl hy'
  -- its range
  have hrange : ∀ z ∈ range full, A.val z ∈ U := by
    intro z hz
    have hz' : z ∈ range full0 := hz
    simp only [full0, Path.trans_range, Path.symm_range, mem_union] at hz'
    rcases hz' with (hz1 | hz2) | hz3
    · obtain ⟨t, ht, rfl⟩ := hγ1r hz1
      exact hPU ⟨ht.1, ht.2.trans hu'.2⟩
    · have hz2' : z ∈ range γ2 := hz2
      obtain ⟨t, ht, rfl⟩ := hγ2r hz2'
      exact hKU (hγK ht).1
    · obtain ⟨t, -, rfl⟩ := hγ3r hz3
      exact hQU t
  -- its length
  have hlen1 : pathLength γ1 ≤ ENNReal.ofReal τ := by
    rw [hγ1len]
    exact (curveLength_mono (A.pt ∘ P) le_rfl hu'.2).trans hPlen.le
  have hlenQ : A.len Q 0 1 ≤ ENNReal.ofReal (M * u) := by rw [hQlen]; exact hγQlen
  have hlen2 : pathLength γ2 ≤ ENNReal.ofReal C0 * (ENNReal.ofReal τ + ENNReal.ofReal (M * u)) := by
    rw [hγ2len]
    refine hγlen.trans ?_
    gcongr
  have hlen3 : pathLength γ3 ≤ ENNReal.ofReal (M * u) := by
    rw [hγ3len]
    exact (curveLength_mono (A.pt ∘ Q) le_rfl hv'.2).trans hlenQ
  have hfull : pathLength full ≤ ENNReal.ofReal ((3 + Hc / a) * (τ + M * (τ / a))) := by
    have e1 : pathLength full = pathLength γ1 + pathLength γ2 + pathLength γ3 := by
      show pathLength ((γ1.trans γ2').trans γ3.symm) = _
      rw [pathLength_trans, pathLength_trans, pathLength_symm]
      rfl
    rw [e1]
    have hMu : 0 ≤ M * u := mul_nonneg hM hu.le
    calc pathLength γ1 + pathLength γ2 + pathLength γ3
        ≤ ENNReal.ofReal τ + ENNReal.ofReal C0 * (ENNReal.ofReal τ + ENNReal.ofReal (M * u)) +
            ENNReal.ofReal (M * u) := add_le_add (add_le_add hlen1 hlen2) hlen3
      _ = ENNReal.ofReal (τ + C0 * (τ + M * u) + M * u) := by
          rw [← ENNReal.ofReal_add hτ.le hMu, ← ENNReal.ofReal_mul hC00,
            ← ENNReal.ofReal_add hτ.le (by positivity), ← ENNReal.ofReal_add (by positivity) hMu]
      _ ≤ ENNReal.ofReal ((3 + Hc / a) * (τ + M * (τ / a))) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : M * u ≤ M * (τ / a) := mul_le_mul_of_nonneg_left hut hM
          have e2 : τ + C0 * (τ + M * u) + M * u = (3 + Hc / a) * (τ + M * u) := by
            rw [hC0]; ring
          rw [e2]
          have : 0 ≤ 3 + Hc / a := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith) this
  have hfin : pathLength full ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfull
  obtain ⟨pend, hinj, hpr, hplen⟩ := s16_exists_injective_path_of_finite_path A hne full hfin
  refine ⟨pend, hinj, fun t => ?_, hplen.trans hfull⟩
  obtain ⟨z, hz, hzt⟩ := hpr ⟨pend t, mem_range_self t, rfl⟩
  rw [← hzt]
  obtain ⟨z', hz', rfl⟩ := hz
  exact hrange _ (mem_range_self _)

/-! ## §4. The pendant at a point -/

/-- **Lemma 13.16's pendant at a point** `x` of the collector sphere `|x − w| = 2r` that is not `A`-singular, from
successful annuli (crossing, clipped core on the clip `{r/2 ≤ |· − w| ≤ 8r}`, corner routes) at arbitrarily small
scales around `x` (deterministic). -/
theorem o1pend_at (A : ExtMetric (Space d)) (hval : Continuous A.val) (hlen : A.IsLength) (hd : 0 < d)
    {w x : Space d} {r tol : ℝ} (hr : 0 < r) (htol : 0 < tol) (hx : cubicalRadius (x - w) = 2 * r)
    {y₁ : Space d} (hy₁ : y₁ ≠ x) (hxy₁ : A (x, y₁) ≠ ∞)
    {a Hc M : ℝ} (ha : 0 < a) (hHc : 0 ≤ Hc) (hM : 0 ≤ M) (K : (Fin d → Bool) → Set (Space d))
    (hK : ∀ σ, ∀ k ∈ K σ, cubicalRadius k ≤ 66)
    (hann : ∀ δ : ℝ, 0 < δ → ∃ (q : Fin d → ℚ) (j : ℤ) (u : ℝ), 0 < u ∧ (64 : ℝ) ^ j ≤ δ ∧
      cubicalRadius (x - ratPt q) < (64 : ℝ) ^ j ∧
      MiddleShellLowerCrossing A (ratPt q) (2 * (2 * (64 : ℝ) ^ j)) (a * u) ∧
      o1clipCore A (ratPt q) (2 * (64 : ℝ) ^ j) w (2 * r) u ≤ ENNReal.ofReal Hc ∧
      ∀ σ, S19.pairInternal A ((fun k => ratPt q + (2 * (64 : ℝ) ^ j) • k) '' K σ)
        (ratPt q + (2 * (64 : ℝ) ^ j) • o1pendU σ) (ratPt q + (2 * (64 : ℝ) ^ j) • o1pendV σ) ≤
        ENNReal.ofReal (M * u))
    (G : Set (Space d)) (hG : IsOpen G) (hxG : x ∈ G) :
    O1PendantAt A w r tol x G := by
  -- an injective finite-length path from `x`
  have hint : internalEDist univ (A.pt x) (A.pt y₁) < ∞ := by
    rw [hlen x y₁]; exact lt_top_iff_ne_top.2 hxy₁
  obtain ⟨γ0', hγ0⟩ := iInf_lt_iff.1 hint
  have hγ0f : pathLength γ0'.1 ≠ ∞ := lt_top_iff_ne_top.1 hγ0
  obtain ⟨γ1, hinj1, -, hlen1⟩ := s16_exists_injective_path_of_finite_path A hy₁.symm γ0'.1 hγ0f
  obtain ⟨hPcurve, hPc, hPlen, hP0, -⟩ := o1pend_curve_of_path A hval γ1
  set P : ℝ → Space d := fun t => A.val (γ1.extend t) with hPdef
  have hPfin : A.len P 0 1 ≠ ∞ := by
    rw [hPlen]; exact ne_top_of_le_ne_top hγ0f hlen1
  have hPinj : InjOn P (Icc 0 1) := by
    intro s hs t ht hst
    have h1 : γ1 ⟨s, hs⟩ = γ1 ⟨t, ht⟩ := by
      rw [← Path.extend_apply γ1 hs, ← Path.extend_apply γ1 ht]
      exact hst
    exact congrArg Subtype.val (hinj1 h1)
  -- the open region
  have hcw : Continuous fun y : Space d => cubicalRadius (y - w) :=
    continuous_cubicalRadius.comp (continuous_id.sub continuous_const)
  set U : Set (Space d) := G ∩ {y | 7 / 4 * r < cubicalRadius (y - w) ∧ cubicalRadius (y - w) < 5 * r}
    with hUdef
  have hUo : IsOpen U := hG.inter ((isOpen_lt continuous_const hcw).inter (isOpen_lt hcw continuous_const))
  have hxU : x ∈ U := ⟨hxG, by rw [hx]; linarith, by rw [hx]; linarith⟩
  -- the budget
  have hden : 0 < (3 + Hc / a) * (1 + (M + 1) / a) := by positivity
  set τ : ℝ := tol / ((3 + Hc / a) * (1 + (M + 1) / a)) with hτdef
  have hτ : 0 < τ := div_pos htol hden
  have hbudget : (3 + Hc / a) * (τ + (M + 1) * (τ / a)) = tol := by
    rw [hτdef]; field_simp
  -- the short arm
  obtain ⟨T, hT0, hT1, hPT, hPTU, hPTlen⟩ := s16_exists_short_initial_subarc A hval P 1 one_pos hPcurve
    hPfin hPinj U hUo (by rw [hP0]; exact hxU) τ hτ
  rw [hP0] at hPT
  have hδ₁ : 0 < cubicalRadius (P T - x) := by
    have h1 : 0 < ‖P T - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hPT)
    have h2 := norm_le_sqrt_mul_cubicalRadius (P T - x)
    by_contra hneg
    have h3 : cubicalRadius (P T - x) ≤ 0 := not_lt.1 hneg
    have h4 : Real.sqrt d * cubicalRadius (P T - x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h3
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo x hxU
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  set δ : ℝ := min (min (cubicalRadius (P T - x) / 400) (ε / (200 * (Real.sqrt d + 1)))) (r / 4000)
    with hδdef
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  obtain ⟨q, j, u, hu, hj, hxq, hcross, hcore, hpi⟩ := hann δ hδ
  set m : ℝ := (64 : ℝ) ^ j with hmdef
  have hm : 0 < m := zpow_pos (by norm_num) j
  set s : ℝ := 2 * m with hsdef
  have hs : 0 < s := by positivity
  set c₀ : Space d := ratPt q with hc₀
  have hm1 : m ≤ cubicalRadius (P T - x) / 400 := hj.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hm2 : m ≤ ε / (200 * (Real.sqrt d + 1)) := hj.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hm3 : m ≤ r / 4000 := hj.trans (min_le_right _ _)
  -- points near `c₀` lie in `U`
  have hnear : ∀ y, cubicalRadius (y - c₀) ≤ 132 * m → y ∈ U := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have t1 := cubicalRadius_sub_le y c₀ x
    rw [cubicalRadius_sub_comm c₀ x] at t1
    have t2 := norm_le_sqrt_mul_cubicalRadius (y - x)
    have t3 : Real.sqrt d * cubicalRadius (y - x) ≤ Real.sqrt d * (133 * m) :=
      mul_le_mul_of_nonneg_left (by linarith) hsd
    have t4 : (200 * (Real.sqrt d + 1)) * m ≤ ε := by
      rw [le_div_iff₀ (by positivity)] at hm2; linarith
    nlinarith
  -- the corner
  set σ : Fin d → Bool := fun i => decide (x i - w i < 0) with hσdef
  set y : Space d := c₀ + s • o1pendU σ with hydef
  set b : Space d := c₀ + s • o1pendV σ with hbdef
  have hyc : cubicalRadius (y - c₀) = 3 / 2 * m := by
    rw [hydef, add_sub_cancel_left, o1pendU, smul_smul, o1pend_cR_smul_sv σ hd (by positivity)]
    ring
  have hbc : cubicalRadius (b - c₀) = 130 * m := by
    rw [hbdef, add_sub_cancel_left, o1pendV, smul_smul, o1pend_cR_smul_sv σ hd (by positivity)]
    ring
  have hy : y ∈ obox c₀ s := by rw [o1clip_mem_obox_iff hs, hyc]; linarith
  have hb : b ∉ obox c₀ (64 * s) := by
    rw [o1clip_mem_obox_iff (by positivity), hbc, not_lt]; linarith
  -- the corner is strictly inside the collector
  have hyw : cubicalRadius (y - w) < 2 * r := by
    have hxo : x ∈ obox c₀ m := (o1clip_mem_obox_iff hm).2 hxq
    rw [← o1clip_mem_obox_iff (by positivity)]
    intro i
    have h1 := hxo i
    have h2 := abs_apply_le_cubicalRadius (x - w) i
    rw [hx, PiLp.sub_apply] at h2
    have hyi : y i = c₀ i + s * (3 / 4 * o1pendSv σ i) := by
      simp only [hydef, o1pendU, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hyi, o1pend_sv_apply]
    rw [abs_lt] at h1 ⊢
    rw [abs_le] at h2
    by_cases hneg : x i - w i < 0
    · have hσi : σ i = true := decide_eq_true hneg
      simp only [hσi, ↓reduceIte]
      constructor <;> linarith
    · have hσi : σ i = false := decide_eq_false hneg
      simp only [hσi, Bool.false_eq_true, ↓reduceIte]
      constructor <;> linarith
  have hyw' : 7 / 4 * r < cubicalRadius (y - w) := by
    have t1 := cubicalRadius_sub_le x y w
    have t2 := cubicalRadius_sub_le x c₀ y
    rw [cubicalRadius_sub_comm c₀ y, hyc] at t2
    rw [hx] at t1
    linarith
  -- the route
  have hroute : O1Route A U y b (ENNReal.ofReal ((M + 1) * u)) := by
    refine o1fam_route_of_pairInternal A ?_ ((hpi σ).trans_lt ?_)
    · rintro _ ⟨k, hk, rfl⟩
      apply hnear
      rw [add_sub_cancel_left, cubicalRadius_smul, abs_of_pos hs]
      have := hK σ k hk
      nlinarith
    · rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]; nlinarith
  -- the band, clipped, lies in `U`
  have hband : ∀ x', x' ∈ cbox c₀ (64 * s) → x' ∉ obox c₀ s → x' ∈ o1clipK c₀ s w (2 * r) := by
    intro x' h1 h2
    refine ⟨⟨h1, h2⟩, ?_, ?_⟩
    · have t1 := cubicalRadius_sub_le x x' w
      have t2 := cubicalRadius_sub_le x c₀ x'
      rw [o1clip_mem_cbox_iff (by positivity)] at h1
      rw [cubicalRadius_sub_comm c₀ x'] at t2
      rw [hx] at t1
      linarith
    · have t1 := cubicalRadius_sub_le x' c₀ w
      have t2 := cubicalRadius_sub_le c₀ x w
      rw [o1clip_mem_cbox_iff (by positivity)] at h1
      rw [cubicalRadius_sub_comm c₀ x, hx] at t2
      linarith
  have hKU : o1clipK c₀ s w (2 * r) ⊆ U := by
    rintro x' ⟨⟨h1, -⟩, -⟩
    rw [o1clip_mem_cbox_iff (by positivity)] at h1
    exact hnear x' (by linarith)
  -- the arm
  have hPT' : P T ∉ obox c₀ (64 * s) := by
    rw [o1clip_mem_obox_iff (by positivity), not_lt]
    have t1 := cubicalRadius_sub_le (P T) c₀ x
    rw [cubicalRadius_sub_comm c₀ x] at t1
    linarith
  have hP0c : P 0 ∈ obox c₀ s := by
    rw [hP0, o1clip_mem_obox_iff hs]; linarith
  have hne : P 0 ≠ y := by
    intro he
    rw [hP0] at he
    rw [← he, hx] at hyw
    exact lt_irrefl _ hyw
  obtain ⟨pend, hinj, hpU, hplen⟩ := o1pend_join A hval hs hu ha hHc (by linarith : (0 : ℝ) ≤ M + 1) hτ
    hband hKU hcross hcore hy hb hroute ⟨hT0.le, hPcurve.2.mono (Icc_subset_Icc le_rfl hT1)⟩
    (hPc.mono (Icc_subset_Icc le_rfl hT1)) hPTlen hPTU hP0c hPT' hne
  rw [hbudget] at hplen
  have hyp : ratPt (o1pendP q j σ) = y := o1pend_ratP q j σ
  let pend' : Path (A.pt x) (A.pt (ratPt (o1pendP q j σ))) :=
    pend.cast (congrArg A.pt hP0.symm) (congrArg A.pt hyp)
  refine ⟨x, o1pendP q j σ, pend', ?_, ?_, fun t => ?_, hplen, Path.refl (A.pt x), fun t => ?_, ?_⟩
  · rw [o1pend_mem_shell hr, hyp]; exact ⟨hyw', hyw⟩
  · show Function.Injective (pend.cast _ _ : unitInterval → A.Space)
    rw [Path.cast_coe]; exact hinj
  · have h := hpU t
    exact ⟨h.1, (o1pend_mem_shell hr).2 h.2⟩
  · rw [Path.refl_apply, o1clip_mem_F hr]
    exact ⟨by rw [ExtMetric.val_pt, hx], by rw [ExtMetric.val_pt, hx]; linarith⟩
  · rw [pathLength_refl]; exact ENNReal.ofReal_pos.2 (by positivity)

end Det

end PositiveQMetric

#print axioms PositiveQMetric.o1pend_join
#print axioms PositiveQMetric.o1pend_at
