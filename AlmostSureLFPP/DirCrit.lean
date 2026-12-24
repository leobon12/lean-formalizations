import AlmostSureLFPP.StatementCheckTopology
import AlmostSureLFPP.StatementCheckField

/-!
# J20, first part: a countable criterion for the lsc convergence

`T_ε/a_ε → D` in the lsc topology if and only if for all balls `A = B(u_i, 1/(n+1))`, `A' = B(u_j, 1/(n+1))` (`u` a dense sequence) and all rational `c > 0`:
* `CL`: `c < D(A,A')` implies `c a_ε ≤ T_ε(A,A')` for small `ε`;
* `CU`: `D(A,A') < c` implies `T_ε(2A,2A') ≤ c a_ε` for small `ε`.
The criterion is for any filter with a countable basis: `atTop` for sequences, `smallScales` for all real `ε`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric NonposCharge
open scoped ENNReal

namespace AlmostSureLFPP.Dir

variable {d : ℕ}

/-- the closed ball of radius `s/(n+1)` around the point `u_i` of a dense sequence -/
def bl (d : ℕ) (s : ℝ) (i n : ℕ) : Set (Space d) := Metric.closedBall (denseSeq (Space d) i) (s / (n + 1))

theorem isCompact_bl (s : ℝ) (i n : ℕ) : IsCompact (bl d s i n) := isCompact_closedBall _ _

theorem exists_bl (x : Space d) (n : ℕ) : ∃ i, dist x (denseSeq (Space d) i) < 1 / (2 * ((n : ℝ) + 1)) :=
  (denseRange_denseSeq (Space d)).exists_dist_lt x (by positivity)

variable {ι : Type*}

/-- lower part of the criterion -/
def CL (l : Filter ι) (T : ι → Space d × Space d → ℝ≥0∞) (a : ι → ℝ≥0∞) (D : Space d × Space d → ℝ≥0∞) : Prop :=
  ∀ (i j n : ℕ) (c : ℚ), ENNReal.ofReal c < setDist D (bl d 1 i n) (bl d 1 j n) → ∀ᶠ e in l, ENNReal.ofReal c * a e ≤ setDist (T e) (bl d 1 i n) (bl d 1 j n)

/-- upper part of the criterion -/
def CU (l : Filter ι) (T : ι → Space d × Space d → ℝ≥0∞) (a : ι → ℝ≥0∞) (D : Space d × Space d → ℝ≥0∞) : Prop :=
  ∀ (i j n : ℕ) (c : ℚ), setDist D (bl d 1 i n) (bl d 1 j n) < ENNReal.ofReal c → ∀ᶠ e in l, setDist (T e) (bl d 2 i n) (bl d 2 j n) ≤ ENNReal.ofReal c * a e

theorem inv_mul_le_iff {a x c : ℝ≥0∞} (h0 : a ≠ 0) (h1 : a ≠ ∞) : a⁻¹ * x ≤ c ↔ x ≤ c * a := by
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.div_le_iff h0 h1]

theorem le_inv_mul_iff {a x c : ℝ≥0∞} (h0 : a ≠ 0) (h1 : a ≠ ∞) : c ≤ a⁻¹ * x ↔ c * a ≤ x := by
  rw [mul_comm a⁻¹, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl h0) (.inl h1)]

theorem setDist_le_apply (F : Space d × Space d → ℝ≥0∞) {A B : Set (Space d)} {p : Space d × Space d} (h1 : p.1 ∈ A) (h2 : p.2 ∈ B) : setDist F A B ≤ F p := iInf₂_le_of_le p.1 h1 (iInf₂_le p.2 h2)

/-- points with a given bound in the product of two sets -/
theorem exists_of_setDist_lt {F : Space d × Space d → ℝ≥0∞} {A B : Set (Space d)} {c : ℝ≥0∞} (h : setDist F A B < c) : ∃ p : Space d × Space d, p.1 ∈ A ∧ p.2 ∈ B ∧ F p < c := by
  rw [setDist_eq_iInf_prod] at h
  obtain ⟨p, hp⟩ := iInf_lt_iff.1 h
  obtain ⟨hp', h⟩ := iInf_lt_iff.1 hp
  exact ⟨p, hp'.1, hp'.2, h⟩

/-- a lsc function is `> c` on small balls around `(x,y)`, if it is at `(x,y)` -/
theorem exists_ball_gt {D : Space d × Space d → ℝ≥0∞} (hD : LowerSemicontinuous D) {x y : Space d} {c : ℝ≥0∞} (h : c < D (x, y)) :
    ∃ r > 0, ∀ x' y', dist x' x < r → dist y' y < r → c < D (x', y') := by
  obtain ⟨r, hr, h1⟩ := Metric.mem_nhds_iff.1 (hD (x, y) c h)
  exact ⟨r, hr, fun x' y' hx hy => h1 (show dist (x', y') (x, y) < r from max_lt hx hy)⟩

theorem exists_small {r : ℝ} (hr : 0 < r) : ∃ N : ℕ, ∀ n ≥ N, 4 / ((n : ℝ) + 1) < r := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / r)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hr] at hN
  nlinarith

/-- the balls of index `n` around `x` -/
theorem mem_bl {x : Space d} {i n : ℕ} (h : dist x (denseSeq (Space d) i) < 1 / (2 * ((n : ℝ) + 1))) : x ∈ bl d 1 i n :=
  h.le.trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; have : (0 : ℝ) ≤ n := n.cast_nonneg; nlinarith)

theorem bl_near {x z : Space d} {i n : ℕ} (h : dist x (denseSeq (Space d) i) < 1 / (2 * ((n : ℝ) + 1))) (hz : z ∈ bl d 2 i n) : dist z x < 4 / ((n : ℝ) + 1) := by
  have h1 : dist z (denseSeq (Space d) i) ≤ 2 / ((n : ℝ) + 1) := hz
  have h2 := dist_triangle_right z x (denseSeq (Space d) i)
  have h3 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by gcongr; have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  have h4 : 2 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) < 4 / ((n : ℝ) + 1) := by rw [← add_div]; gcongr; norm_num
  linarith

theorem bl_mono (i n : ℕ) : bl d 1 i n ⊆ bl d 2 i n := Metric.closedBall_subset_closedBall (by gcongr; norm_num)

/-- **the criterion for sequences** -/
theorem epi_iff {T : ℕ → Space d × Space d → ℝ≥0∞} {a : ℕ → ℝ≥0∞} (h0 : ∀ n, a n ≠ 0) (h1 : ∀ n, a n ≠ ∞) {D : Space d × Space d → ℝ≥0∞} (hD : LowerSemicontinuous D) :
    Assembly.EpiConverges (fun n p => (a n)⁻¹ * T n p) D ↔ CL atTop T a D ∧ CU atTop T a D := by
  constructor
  · rintro ⟨hL, hR⟩
    refine ⟨fun i j n c hc => ?_, fun i j n c hc => ?_⟩
    · by_contra hcon
      rw [not_eventually] at hcon
      obtain ⟨s, hs, hbad⟩ := extraction_of_frequently_atTop hcon
      choose p hp1 hp2 hp3 using fun k => exists_of_setDist_lt (not_le.1 (hbad k))
      obtain ⟨q, hq, t, ht, hlim⟩ := ((isCompact_bl (d := d) 1 i n).prod (isCompact_bl (d := d) 1 j n)).tendsto_subseq (x := p) fun k => ⟨hp1 k, hp2 k⟩
      -- fill the subsequence
      let z : ℕ → Space d × Space d := Function.extend (s ∘ t) (p ∘ t) fun _ => q
      have hst : StrictMono (s ∘ t) := hs.comp ht
      have hz : ∀ k, z (s (t k)) = p (t k) := fun k => hst.injective.extend_apply (p ∘ t) (fun _ => q) k
      have hzl : Tendsto z atTop (𝓝 q) := by
        refine tendsto_nhds.2 fun O hO hqO => ?_
        obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim.eventually (hO.mem_nhds hqO))
        filter_upwards [eventually_ge_atTop (s (t K))] with m hm
        by_cases hmr : ∃ k, (s ∘ t) k = m
        · obtain ⟨k, rfl⟩ := hmr
          change z (s (t k)) ∈ O
          rw [hz]; exact hK k (hst.le_iff_le.1 hm)
        · have : z m = q := Function.extend_apply' _ _ _ hmr
          change z m ∈ O
          rw [this]; exact hqO
      have h2 := hL z q hzl
      have h3 : liminf (fun m => (a m)⁻¹ * T m (z m)) atTop ≤ ENNReal.ofReal c := by
        refine liminf_le_of_frequently_le' (frequently_atTop.2 fun K => ⟨s (t K), (hst.le_apply : K ≤ (s ∘ t) K), ?_⟩)
        rw [hz, inv_mul_le_iff (h0 _) (h1 _)]
        exact (hp3 _).le
      exact absurd (hc.trans_le (setDist_le_apply D hq.1 hq.2)) (not_lt.2 (h2.trans h3))
    · obtain ⟨p, hp1, hp2, hp3⟩ := exists_of_setDist_lt hc
      obtain ⟨z, hz, hl⟩ := hR p
      have hr : (0 : ℝ) < 1 / (n + 1) := by positivity
      have key : ∀ {w v : Space d} {i : ℕ}, v ∈ bl d 1 i n → dist w v < 1 / ((n : ℝ) + 1) → w ∈ bl d 2 i n := fun {w v i} hv hw => by
        have h2 : dist v (denseSeq (Space d) i) ≤ 1 / ((n : ℝ) + 1) := hv
        have h3 := dist_triangle w v (denseSeq (Space d) i)
        change dist w _ ≤ 2 / ((n : ℝ) + 1)
        have : 2 / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by rw [← add_div]; norm_num
        linarith
      filter_upwards [hl.eventually (gt_mem_nhds hp3), (Metric.tendsto_nhds.1 hz.fst_nhds) _ hr, (Metric.tendsto_nhds.1 hz.snd_nhds) _ hr] with m h2 h3 h4
      exact (setDist_le_apply (T m) (key hp1 h3) (key hp2 h4)).trans ((inv_mul_le_iff (h0 _) (h1 _)).1 h2.le)
  · rintro ⟨hL, hU⟩
    have low : ∀ (z : ℕ → Space d × Space d) (x : Space d × Space d), Tendsto z atTop (𝓝 x) → D x ≤ liminf (fun n => (a n)⁻¹ * T n (z n)) atTop := fun z x hz => by
      refine le_of_forall_lt fun c hc => ?_
      obtain ⟨c', hcc, hc'⟩ := exists_between hc
      obtain ⟨q, _, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hc'
      obtain ⟨c'', hq3, hc''⟩ := exists_between hq2
      obtain ⟨r, hr, hr'⟩ := exists_ball_gt hD (x := x.1) (y := x.2) hc''
      obtain ⟨N, hN⟩ := exists_small hr
      obtain ⟨i, hi⟩ := exists_bl x.1 N
      obtain ⟨j, hj⟩ := exists_bl x.2 N
      have h2 : ENNReal.ofReal q < setDist D (bl d 1 i N) (bl d 1 j N) := by
        refine lt_of_lt_of_le hq3 ?_
        rw [setDist_eq_iInf_prod]
        exact le_iInf₂ fun p hp => (hr' p.1 p.2 ((bl_near hi (bl_mono _ _ hp.1)).trans (hN N le_rfl)) ((bl_near hj (bl_mono _ _ hp.2)).trans (hN N le_rfl))).le
      have hδ : (0 : ℝ) < 1 / (2 * ((N : ℝ) + 1)) := by positivity
      have key : ∀ {w v : Space d} {i : ℕ}, dist v (denseSeq (Space d) i) < 1 / (2 * ((N : ℝ) + 1)) → dist w v < 1 / (2 * ((N : ℝ) + 1)) → w ∈ bl d 1 i N := fun {w v i} hv hw => by
        have h3 := dist_triangle w v (denseSeq (Space d) i)
        change dist w _ ≤ 1 / ((N : ℝ) + 1)
        have : 1 / ((N : ℝ) + 1) = 1 / (2 * ((N : ℝ) + 1)) + 1 / (2 * ((N : ℝ) + 1)) := by field_simp; norm_num
        linarith
      refine lt_of_lt_of_le (hcc.trans hq1) (le_liminf_of_le (by isBoundedDefault) ?_)
      filter_upwards [hL i j N q h2, (Metric.tendsto_nhds.1 hz.fst_nhds) _ hδ, (Metric.tendsto_nhds.1 hz.snd_nhds) _ hδ] with m h3 h4 h5
      exact (le_inv_mul_iff (h0 _) (h1 _)).2 (h3.trans (setDist_le_apply (T m) (key hi h4) (key hj h5)))
    refine ⟨low, fun x => ?_⟩
    by_cases hx : D x = ∞
    · refine ⟨fun _ => x, tendsto_const_nhds, ?_⟩
      have h2 := low (fun _ => x) x tendsto_const_nhds
      rw [hx] at h2 ⊢
      exact tendsto_of_le_liminf_of_limsup_le h2 le_top
    -- points in the balls of index `k` with value `≤ D x + 1/(k+1)`
    have h2 : ∀ k : ℕ, ∀ᶠ m in atTop, ∃ p : Space d × Space d, dist p x ≤ 4 / ((k : ℝ) + 1) ∧ (a m)⁻¹ * T m p ≤ D x + ((k : ℝ≥0∞) + 1)⁻¹ := fun k => by
      have hk : ((k : ℝ≥0∞) + 1)⁻¹ ≠ 0 := by simp
      obtain ⟨i, hi⟩ := exists_bl x.1 k
      obtain ⟨j, hj⟩ := exists_bl x.2 k
      have h3 : D x < D x + ((k : ℝ≥0∞) + 1)⁻¹ := ENNReal.lt_add_right hx hk
      obtain ⟨q, _, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h3
      filter_upwards [hU i j k q ((setDist_le_apply D (mem_bl hi) (mem_bl hj)).trans_lt hq1)] with m hm
      have h4 : setDist (T m) (bl d 2 i k) (bl d 2 j k) < (D x + ((k : ℝ≥0∞) + 1)⁻¹) * a m :=
        hm.trans_lt ((ENNReal.mul_lt_mul_iff_left (h0 m) (h1 m)).2 hq2)
      obtain ⟨p, hp1, hp2, hp3⟩ := exists_of_setDist_lt h4
      exact ⟨p, max_le (bl_near hi hp1).le (bl_near hj hp2).le, (inv_mul_le_iff (h0 _) (h1 _)).2 hp3.le⟩
    choose K hK using fun k => eventually_atTop.1 (h2 k)
    -- the largest `k ≤ m` with `K k ≤ m`
    classical
    let κ : ℕ → ℕ := fun m => Nat.findGreatest (fun k => ∀ k' ≤ k, K k' ≤ m) m
    have hκ : Tendsto κ atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop (max b (∑ k ∈ Finset.range (b + 1), K k))] with m hm
      refine Nat.le_findGreatest ((le_max_left _ _).trans hm) fun k' hk' => ?_
      exact (Finset.single_le_sum (f := K) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hk'))).trans ((le_max_right _ _).trans hm)
    have hκ' : ∀ᶠ m in atTop, K (κ m) ≤ m := by
      filter_upwards [eventually_ge_atTop (K 0)] with m hm
      exact Nat.findGreatest_spec (P := fun k => ∀ k' ≤ k, K k' ≤ m) (Nat.zero_le m) (fun k' hk' => by rwa [Nat.le_zero.1 hk']) _ le_rfl
    let z : ℕ → Space d × Space d := fun m => if h : K (κ m) ≤ m then (hK (κ m) m h).choose else x
    have hz : ∀ᶠ m in atTop, dist (z m) x ≤ 4 / ((κ m : ℝ) + 1) ∧ (a m)⁻¹ * T m (z m) ≤ D x + ((κ m : ℝ≥0∞) + 1)⁻¹ := by
      filter_upwards [hκ'] with m hm
      simp only [z, hm, dite_true]
      exact (hK (κ m) m hm).choose_spec
    have hzl : Tendsto z atTop (𝓝 x) := by
      refine Metric.tendsto_nhds.2 fun r hr => ?_
      obtain ⟨N, hN⟩ := exists_small hr
      filter_upwards [hz, hκ.eventually (eventually_ge_atTop N)] with m h3 h4 using h3.1.trans_lt (hN _ h4)
    refine ⟨z, hzl, tendsto_of_le_liminf_of_limsup_le (low z x hzl) ?_⟩
    have h5 : Tendsto (fun m => D x + ((κ m : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (D x + 0)) := by
      have h6 := ENNReal.tendsto_inv_nat_nhds_zero.comp ((tendsto_add_atTop_nat 1).comp hκ)
      refine Tendsto.add tendsto_const_nhds (h6.congr fun m => ?_)
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    rw [add_zero] at h5
    exact (limsup_le_limsup (hz.mono fun m h => h.2)).trans h5.limsup_eq.le

instance : (Assembly.smallScales).IsCountablyGenerated := by unfold Assembly.smallScales; infer_instance

/-- **the criterion for all real `ε ↓ 0`** -/
theorem lsc_iff {T : Scale → Space d × Space d → ℝ≥0∞} {a : Scale → ℝ≥0∞} (h0 : ∀ n, a n ≠ 0) (h1 : ∀ n, a n ≠ ∞) {D : Space d × Space d → ℝ≥0∞} (hD : LowerSemicontinuous D) :
    LscConverges (fun e p => (a e)⁻¹ * T e p) D ↔ CL Assembly.smallScales T a D ∧ CU Assembly.smallScales T a D := by
  have h2 : LscConverges (fun e p => (a e)⁻¹ * T e p) D ↔ ∀ s : ℕ → Scale, Tendsto s atTop Assembly.smallScales → Assembly.EpiConverges (fun n p => (a (s n))⁻¹ * T (s n) p) D := by
    constructor
    · intro h s hs
      have hs' := ST.tendsto_smallScales.1 hs
      refine ⟨fun z x hz => h.lower s hs' x.1 x.2 _ _ hz.fst_nhds hz.snd_nhds, fun x => ?_⟩
      obtain ⟨xs, ys, hx, hy, hl⟩ := h.recovery s hs' x.1 x.2
      exact ⟨fun n => (xs n, ys n), hx.prodMk_nhds hy, hl⟩
    · intro h
      refine ⟨fun s hs x y xs ys hx hy => (h s (ST.tendsto_smallScales.2 hs)).1 (fun n => (xs n, ys n)) (x, y) (hx.prodMk_nhds hy), fun s hs x y => ?_⟩
      obtain ⟨z, hz, hl⟩ := (h s (ST.tendsto_smallScales.2 hs)).2 (x, y)
      exact ⟨fun n => (z n).1, fun n => (z n).2, hz.fst_nhds, hz.snd_nhds, hl⟩
  rw [h2]
  have h3 := fun s : ℕ → Scale => epi_iff (T := fun n => T (s n)) (a := fun n => a (s n)) (fun n => h0 _) (fun n => h1 _) hD
  simp only [h3]
  constructor
  · intro h
    exact ⟨fun i j n c hc => eventually_iff_seq_eventually.2 fun s hs => (h s hs).1 i j n c hc, fun i j n c hc => eventually_iff_seq_eventually.2 fun s hs => (h s hs).2 i j n c hc⟩
  · intro h s hs
    exact ⟨fun i j n c hc => hs.eventually (h.1 i j n c hc), fun i j n c hc => hs.eventually (h.2 i j n c hc)⟩

end AlmostSureLFPP.Dir
