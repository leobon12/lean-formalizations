import AlmostSureLFPP.ShrLevel
import AlmostSureLFPP.JonMain
import AlmostSureLFPP.OrtCurve
import AlmostSureLFPP.ShlMain
import StrongConfluence.SucScales

/-!
# Step D1: the non-singular points of `D_h` are a separable set, every `d ≥ 2`

* `sep_of_many` (deterministic): if around every point there are arbitrarily many arbitrarily small shells with disjoint buffers and contact with one constant, then the non-singular points are separable. One curve is chosen between any two rational balls of finite distance; a short curve
  from `x` and one of these curves cross the same `N` shells and are joined at cost `O(1/N)` (J1).
* `ae_sep_of_exp`: this holds almost surely for every assignment with (M1) to (M3) of `StrongConfluence` (`Suc.stage_ae`: good shells around all points at once).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF addConst)
open StrongConfluence (IsExponentialMetric PinDensity Dist)
open LQGMetric.MetricGeometry (edist_le_internalEDist)
open scoped ENNReal

namespace AlmostSureLFPP.Shr
open Skel Ort
variable {d : ℕ}

/-- `N` shells of radius `≤ ε` around points close to `x`, with disjoint buffers and contact with the constant `K` -/
def ManyAt (F : ExtMetric (Space d)) (K : ℝ) (x : Space d) (N : ℕ) (ε : ℝ) : Prop :=
  ∃ (z : Fin N → Space d) (r : Fin N → ℝ), (∀ i, 0 < r i ∧ r i ≤ ε ∧ sup (z i) x ≤ r i / 10 ∧ Contact F (z i) (r i) K) ∧ Pairwise fun i k => Disjoint (buf (z i) (r i)) (buf (z k) (r k))

theorem sup_le_dist (z x : Space d) : sup z x ≤ dist x z := by
  rw [sup, pi_norm_le_iff_of_nonneg dist_nonneg]
  exact fun i => NonposCharge.Proofs.abs_coord_le_dist x z i

theorem sup_pos {z x : Space d} (h : x ≠ z) : 0 < sup z x := by
  refine (norm_nonneg _).lt_of_ne fun h0 => h ?_
  have h1 := norm_eq_zero.1 h0.symm
  exact PiLp.ext fun i => sub_eq_zero.1 (congrFun h1 i)

theorem nb_zero (A : Set (Space d)) : nb 0 A ⊆ A := by
  rintro x ⟨y, hy, hx⟩
  have : x = y := PiLp.ext fun i => sub_eq_zero.1 (abs_nonpos_iff.1 (hx i))
  exact this ▸ hy

theorem sep_of_many {F : ExtMetric (Space d)} (hL : F.IsLength) (hE : EucCont F) {K : ℝ} (hK : 0 ≤ K) (h : ∀ (x : Space d) (N : ℕ) (ε : ℝ), 0 < ε → ManyAt F K x N ε) : Sep F := by
  -- one curve between any two rational balls of finite distance, and a countable dense set of its points
  have key : ∀ k : (ℕ × ℕ) × (ℕ × ℕ), ∃ C : Set (Space d), C.Countable ∧ (setDist F (Proofs.sepBall d k.1) (Proofs.sepBall d k.2) < ∞ →
      ∃ (P : ℝ → Space d) (a b : ℝ), F.IsCurve P a b ∧ P a ∈ Proofs.sepBall d k.1 ∧ P b ∈ Proofs.sepBall d k.2 ∧ F.len P a b ≤ setDist F (Proofs.sepBall d k.1) (Proofs.sepBall d k.2) + 1 ∧
        ∀ t ∈ Icc a b, ∀ e : ℝ≥0∞, 0 < e → ∃ p ∈ C, F (P t, p) < e) := fun k => by
    by_cases hk : setDist F (Proofs.sepBall d k.1) (Proofs.sepBall d k.2) < ∞
    · obtain ⟨P, a, b, hP, ha, hb, hl⟩ := Proofs.exists_isCurve_setDist hL hk
      obtain ⟨C, hC, h⟩ := Proofs.exists_countable_dense_curve hP
      exact ⟨C, hC, fun _ => ⟨P, a, b, hP, ha, hb, hl, h⟩⟩
    · exact ⟨∅, countable_empty, fun h => absurd h hk⟩
  choose C hC hCP using key
  refine ⟨⋃ k, C k, countable_iUnion hC, fun x hx e he => ?_⟩
  obtain ⟨η, hη, hηe⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ e := by
    refine ⟨(min e 1).toReal, ENNReal.toReal_pos (lt_min he one_pos).ne' (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)), ?_⟩
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
    exact min_le_left _ _
  obtain ⟨y, hyx, hy⟩ := mem_nonsing_iff.1 hx
  obtain ⟨Q, s, hQ, hQ0, hQl, t, ht, hQt⟩ := Proofs.exists_short_exit hL hx (show 0 < η / 4 by positivity)
  set c := min (sup x (Q t)) (sup x y) with hcdef
  have hc : 0 < c := lt_min (sup_pos hQt) (sup_pos hyx)
  -- the number of shells
  set M : ℝ := (F (x, y)).toReal + 1 with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (K * (η / 4 + M) / (η / 4))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hNn : 0 < N := by exact_mod_cast hN0
  have hNb : K / N * (η / 4 + M) ≤ η / 4 := by
    rw [div_lt_iff₀ (by positivity)] at hN
    rw [div_mul_eq_mul_div, div_le_iff₀ hN0]; linarith
  obtain ⟨z, r, hzr, hdis⟩ := h x N (c / 10) (by positivity)
  have : Nonempty (Fin N) := ⟨⟨0, hNn⟩⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min r
  obtain ⟨k, hxk, hk⟩ := Proofs.exists_sepBall x (show 0 < r i₀ / 10 by linarith [(hzr i₀).1])
  obtain ⟨l, hyl, hl⟩ := Proofs.exists_sepBall y (show 0 < c / 10 by positivity)
  have hset : setDist F (Proofs.sepBall d k) (Proofs.sepBall d l) ≤ F (x, y) := (iInf₂_le x hxk).trans (iInf₂_le y hyl)
  obtain ⟨P, a, b, hP, ha, hb, hPl, hdense⟩ := hCP (k, l) (hset.trans_lt hy)
  have hPM : F.len P a b ≤ ENNReal.ofReal M := by
    refine (hPl.trans (add_le_add_left hset 1)).trans (le_of_eq ?_)
    rw [hM, ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hy.ne, ENNReal.ofReal_one]
  have hQ' : F.IsCurve Q 0 t := Bind.isCurve_sub hQ le_rfl ht.1 ht.2
  have hQl' : F.len Q 0 t ≤ ENNReal.ofReal (η / 4) := (Bind.len_mono F Q le_rfl ht.2).trans hQl
  -- both curves cross all the shells
  have armQ : ∀ i, HasArm F (z i) (r i) Q 0 t := fun i => by
    obtain ⟨h1, h2, h3, -⟩ := hzr i
    have h4 : c ≤ sup x (Q t) := min_le_left _ _
    have h5 := sup_triangle (Q t) (z i) x
    rw [Ort.sup_comm x (z i)] at h5
    obtain ⟨u, v, h6, h7, h8, h9⟩ := exists_arm hE (z := z i) h1 hQ' (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQl') (by rw [hQ0]; linarith) (by linarith)
    exact ⟨u, v, h6, h7.le, h8, Or.inl h9⟩
  have armP : ∀ i, HasArm F (z i) (r i) P a b := fun i => by
    obtain ⟨h1, h2, h3, -⟩ := hzr i
    have h4 : c ≤ sup x y := min_le_right _ _
    have h5 := sup_triangle (P b) (z i) x
    have h6 : sup x (P a) ≤ r i₀ / 10 := (sup_le_dist _ _).trans (hk ha)
    have h7 : sup y (P b) ≤ c / 10 := (sup_le_dist _ _).trans (hl hb)
    have h8 := sup_triangle y (P b) x
    have h9 := sup_triangle (P a) x (z i)
    rw [Ort.sup_comm x (z i)] at h5
    rw [Ort.sup_comm (P b) y] at h8
    obtain ⟨u, v, k6, k7, k8, k9⟩ := exists_arm hE (z := z i) h1 hP (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hPM) (by linarith [hi₀ i]) (by linarith)
    exact ⟨u, v, k6, k7.le, k8, Or.inl k9⟩
  obtain ⟨i, hi⟩ := Jon.main_a (d := d) F F N z r (fun _ => 1) K 1 0 hNn hK (fun i => (hzr i).1) (fun _ => le_rfl) hdis (fun i => (hzr i).2.2.2.mixed le_rfl) P a b Q 0 t armP armQ
  have hi' : intSetDist F (buf (z i) (r i)) (tr Q 0 t) (nb 0 (tr P a b)) < ENNReal.ofReal (η / 2) := by
    refine (hi.trans ?_).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (show η / 4 < η / 2 by linarith))
    rw [ENNReal.ofReal_one, one_mul]
    refine (mul_le_mul_right (add_le_add hQl' hPM) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) hM0.le, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hNb
  simp only [intSetDist, iInf_lt_iff] at hi'
  obtain ⟨p, ⟨u, hu, rfl⟩, p', hp', hpp⟩ := hi'
  obtain ⟨v, hv, rfl⟩ := nb_zero _ hp'
  obtain ⟨w, hw, hvw⟩ := hdense v hv (ENNReal.ofReal (η / 4)) (ENNReal.ofReal_pos.2 (by positivity))
  refine ⟨w, mem_iUnion.2 ⟨(k, l), hw⟩, lt_of_lt_of_le ?_ hηe⟩
  have h1 : F (x, Q u) ≤ ENNReal.ofReal (η / 4) := by
    have h2 := F.le_len Q hu.1
    rw [hQ0] at h2
    exact (h2.trans (Bind.len_mono F Q le_rfl hu.2)).trans hQl'
  have h2 : F (Q u, P v) < ENNReal.ofReal (η / 2) := (edist_le_internalEDist _ (F.pt (Q u)) (F.pt (P v))).trans_lt hpp
  have h3 : F (x, Q u) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  calc F (x, w) ≤ F (x, Q u) + (F (Q u, P v) + F (P v, w)) := (F.triangle x (Q u) w).trans (add_le_add_right (F.triangle _ (P v) _) _)
    _ < ENNReal.ofReal (η / 4) + (ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 4)) := ENNReal.add_lt_add_of_le_of_lt h3 h1 (ENNReal.add_lt_add h2 hvw)
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-! ### Good shells around every point -/

/-- from the good scales of `StrongConfluence` around all points to many shells with disjoint buffers: every second scale -/
theorem many_of_good {F : ExtMetric (Space d)} {K : ℝ} (h : ∀ R : ℕ, ∀ᶠ m : ℕ in atTop, ∀ x ∈ cbox (0 : Space d) (1 * R), StrongConfluence.Suc.GoodAt F 1 K m ((1 - 1 / 2) * (m + 1)) x)
    (x : Space d) (N : ℕ) (ε : ℝ) (hε : 0 < ε) : ManyAt F (K / 2) x N ε := by
  obtain ⟨R, hR⟩ := exists_nat_ge (sup 0 x)
  have hx : x ∈ cbox (0 : Space d) (1 * R) := (mem_cbox_iff (by positivity)).2 (by rwa [one_mul])
  have hlim : ∀ᶠ m : ℕ in atTop, (1 / 2 : ℝ) ^ m < ε := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually (gt_mem_nhds hε)
  obtain ⟨m, ⟨h1, h2⟩, h3⟩ := (((h R).and hlim).and (eventually_ge_atTop (4 * N))).exists
  obtain ⟨J, g, hJ, hn, hS⟩ := h1 x hx
  have hcard : 2 * N ≤ J.card := by
    have h4 : (4 * N : ℝ) ≤ m := by exact_mod_cast h3
    have h5 : ((2 * N : ℕ) : ℝ) ≤ J.card := by push_cast; linarith
    exact_mod_cast h5
  let e := J.orderEmbOfFin rfl
  let j : Fin N → ℕ := fun i => e ⟨2 * i.1, by omega⟩
  have hj : ∀ i, j i ∈ J := fun i => J.orderEmbOfFin_mem rfl _
  have hlt : ∀ i k : Fin N, i < k → j i + 2 ≤ j k := fun i k hik => by
    have h4 : e ⟨2 * i.1, by omega⟩ < e ⟨2 * i.1 + 1, by omega⟩ := e.strictMono (Fin.mk_lt_mk.2 (by omega))
    have h5 : e ⟨2 * i.1 + 1, by omega⟩ < e ⟨2 * k.1, by omega⟩ := e.strictMono (Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 hik; omega))
    change e ⟨2 * i.1, _⟩ + 2 ≤ e ⟨2 * k.1, _⟩
    omega
  have hz : ∀ i, sup (g (j i)) x ≤ (1 / 2 : ℝ) ^ j i / 100 := fun i => by
    have h4 := (hS _ (hj i)).1
    rw [one_mul] at h4
    exact h4
  have hdis : ∀ i k : Fin N, i < k → Disjoint (buf (g (j i)) ((1 / 2 : ℝ) ^ j i)) (buf (g (j k)) ((1 / 2 : ℝ) ^ j k)) := fun i k hik => disjoint_left.2 fun p hp hp' => by
    have ri : (0 : ℝ) < (1 / 2) ^ j i := by positivity
    have rk : (0 : ℝ) < (1 / 2) ^ j k := by positivity
    have h4 : (1 / 2 : ℝ) ^ j k ≤ (1 / 2) ^ j i / 4 := by
      refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hlt i k hik)).trans (le_of_eq ?_)
      rw [pow_add]; ring
    have h5 := ((mem_buf_iff ri).1 hp).1
    have h6 := ((mem_buf_iff rk).1 hp').2
    have h7 := sup_triangle p (g (j k)) (g (j i))
    have h8 := sup_triangle (g (j k)) x (g (j i))
    have h9 := hz i
    have h10 := hz k
    rw [Ort.sup_comm] at h10
    linarith
  refine ⟨fun i => g (j i), fun i => (1 / 2 : ℝ) ^ j i, fun i => ⟨by positivity, ?_, ?_, ?_⟩, fun i k hik => ?_⟩
  · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_Icc.1 (hJ (hj i))).1).trans h2.le
  · have : (0 : ℝ) < (1 / 2) ^ j i := by positivity
    linarith [hz i]
  · have := (hS _ (hj i)).2
    rw [one_mul] at this
    exact Shl.contact_of_shSucc (by positivity) this
  · rcases lt_or_gt_of_ne hik with h4 | h4
    · exact hdis i k h4
    · exact (hdis k i h4).symm

/-- **Separability for exponential metrics**, every `d ≥ 2`. -/
theorem ae_sep_of_exp (hd : 2 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) {ρ : PinDensity (Space d)} {D : Distribution d → LSCMetric (Space d)} (hD : IsExponentialMetric ξ q ρ D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P)
    (hc : ∀ᵐ ω ∂P, ∀ (c : ℝ) (x y : Space d), D (addConst (h ω) c) (x, y) = ENNReal.ofReal (Real.exp (ξ * c)) * D (h ω) (x, y))
    (hL : ∀ᵐ ω ∂P, (D (h ω)).toExtMetric.IsLength) (hE : ∀ᵐ ω ∂P, Continuous (D (h ω)).toExtMetric.val) : ∀ᵐ ω ∂P, Sep (D (h ω)).toExtMetric := by
  have hf : AllChargeCovariance.IsWholeSpaceField h P := (AllChargeCovariance.ST.isWholeSpaceField_iff_LGF _ _).2 hh.1
  -- the normal form of `D` is `D` itself (as in B11)
  have hn : ∀ᵐ ω ∂P, StrongConfluence.Nrm.nrm ξ ρ D (h ω) = D (h ω) := by
    filter_upwards [hc] with ω hω
    refine StrongConfluence.Nrm.lsc_ext fun ⟨x, y⟩ => ?_
    have h1 : D (StrongConfluence.Lfp.repin ρ (h ω)) (x, y) = _ := hω (-(h ω ρ.toFun)) x y
    rw [StrongConfluence.Nrm.nrm_apply, h1, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_neg, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  obtain ⟨K, hK, H⟩ := StrongConfluence.Suc.stage_ae hd hξ hD (δ := 1 / 2) (by norm_num)
  filter_upwards [H P h hf 0 1 one_pos K le_rfl, hn, hL, hE] with ω h1 h2 h3 h4
  rw [h2] at h1
  exact sep_of_many h3 (eucCont_of h4) (by positivity) (many_of_good h1)

end AlmostSureLFPP.Shr
