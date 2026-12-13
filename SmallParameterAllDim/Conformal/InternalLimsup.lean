import HigherDimLQGMetric.Metric.Internal
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Internal upper semicontinuity (packet C8 of `blueprint/C.md`; [C] Lemma 3.3)

Source: the website note [C] = `source/inputs/refC-website-higher-dimensional-conformal-covariance.pdf`, Lemma 3.3
("Internal upper semicontinuity", p. 9, (3.3)); the same statement is Lemma 2.3 of the 8-page note that G cites.

> Let `d_n, d` be continuous length metrics on a common open set `B`, with `d_n → d` locally uniformly on `B × B`.
> Let `W` be a bounded smooth domain and suppose `ψ_n` are diffeomorphisms on a neighborhood of `W`, converging there
> smoothly to a similarity `S`, with `S W ⋐ B`. For `K ⋐ W`,
> `lim sup_n sup_{u,v ∈ K} [d_n(ψ_n u, ψ_n v; ψ_n W) − d(Su, Sv; SW)] ≤ 0`.

Lean form (carriers of HigherDimLQGMetric: `ContMetric d`, `ContMetric.IsLength`, the frozen internal metric
`ContMetric.internal` with values in `[0, ∞]`):

* `internal_limsup_le` — the named statement, in the blueprint's shape. The `lim sup ≤ 0` of (3.3) is written as
  "for every `ε > 0`, eventually, for all `u, v ∈ K`, `d_n(ψ_n u, ψ_n v; ψ_n W) ≤ d(Su, Sv; SW) + ε`" in `[0, ∞]`
  (this is the definition of `lim sup_n sup_{u,v} (·) ≤ 0`, and it avoids `∞ − ∞` when `W` is not connected).
  The smooth convergence of the diffeomorphisms is replaced by what the proof uses: `ψ_n → S` uniformly on `K`, and
  right inverses `φ_n` (`ψ_n ∘ φ_n = id` on `SW`) with `φ_n → S⁻¹` locally uniformly on `SW` (Möbius maps have explicit
  global inverses; smooth convergence of diffeomorphisms implies both, but deriving the second from the first alone needs
  invariance of domain). `S` is any homeomorphism of `ℝ^d` (a similarity in [C]); `W` any open set (boundedness,
  smoothness and connectedness are not needed); `SW ⊆ B` suffices (no compact containment).
* `internal_limsup_le_of_tendsto` — the same with `d_n → d` in `ContMetric d` (global locally uniform convergence).
* `internal_limsup_le_core` — the general deterministic statement: any open `T`, any sets `U n` that eventually contain
  every compact subset of `T`, any endpoint maps `ψ n → S` uniformly on `K` with `S K ⊆ T`.
* `eventually_subset_image_of_inv` — the cover condition from the right inverses.

Proof (as in [C], with the sequential argument replaced by a compactness induction over `K × K`): a near-minimizing
`d`-path in `T` with compact image, a buffered compact set `L` around it, the step bound `internal_step_bound` (for
`x, y ∈ L` with `d(x, y) < c`, eventually `d_n(x, y; U n) ≤ d(x, y) + η`, because the `d_n`-distance from `L` to the
frontier of the open `δ`-thickening of `L` stays above `2c`: `HigherDimLQGMetric.ContMetric.internal_eq_of_lt_infEDist_frontier`),
a uniform partition of the path (`internal_chain_bound`), and the endpoint moves; continuity of the internal metric of `d`
(`HigherDimLQGMetric.ContMetric.continuousOn_internal`, LM Lemma 1.1) compares nearby pairs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped ENNReal

namespace SmallParameterAllDim.Mob

open HigherDimLFPP (Rd)
open HigherDimLQGMetric

variable {d : ℕ}

/-- **Step bound.** For a compact `L ⊆ T` there is `c > 0` such that, for every `η > 0`, eventually every pair
`x, y ∈ L` with `d(x, y) < c` has `d_n(x, y; U n) ≤ d(x, y) + η`. -/
theorem internal_step_bound (Dn : ℕ → ContMetric d) (D : ContMetric d)
    (hDn : ∀ n, (Dn n).IsLength) {T : Set (Rd d)} (hT : IsOpen T)
    (hconv : TendstoLocallyUniformlyOn (fun n => ⇑(Dn n).1) ⇑D.1 atTop (T ×ˢ T))
    (U : ℕ → Set (Rd d)) (hU : ∀ L, IsCompact L → L ⊆ T → ∀ᶠ n in atTop, L ⊆ U n)
    {L : Set (Rd d)} (hL : IsCompact L) (hLT : L ⊆ T) :
    ∃ c > 0, ∀ η > 0, ∀ᶠ n in atTop, ∀ x ∈ L, ∀ y ∈ L, D.1 (x, y) < c →
      (Dn n).internal (U n) x y ≤ ENNReal.ofReal (D.1 (x, y) + η) := by
  obtain ⟨δ, hδ, hδT⟩ := hL.exists_cthickening_subset_open hT hLT
  set M := cthickening δ L with hMdef
  set V := thickening δ L with hVdef
  have hM : IsCompact M := hL.cthickening
  have hVM : V ⊆ M := thickening_subset_cthickening δ L
  have hLV : L ⊆ V := self_subset_thickening hδ L
  have hVo : IsOpen V := isOpen_thickening
  have hfr : frontier V ⊆ M \ V := by
    intro z hz
    rw [frontier, hVo.interior_eq] at hz
    exact ⟨closure_thickening_subset_cthickening δ L hz.1, hz.2⟩
  obtain ⟨c, hc, hgap⟩ : ∃ c > 0, ∀ x ∈ L, ∀ z ∈ M \ V, 3 * c ≤ D.1 (x, z) := by
    have hF : IsCompact (L ×ˢ (M \ V)) := hL.prod (hM.diff hVo)
    rcases (L ×ˢ (M \ V)).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun x hx z hz => ?_⟩
      have hmem : (x, z) ∈ L ×ˢ (M \ V) := ⟨hx, hz⟩
      rw [he] at hmem
      exact absurd hmem (notMem_empty _)
    · obtain ⟨p, hp, hmin⟩ := hF.exists_isMinOn hne D.continuous_apply.continuousOn
      have hne' : p.1 ≠ p.2 := fun h => (mem_prod.1 hp).2.2 (h ▸ hLV (mem_prod.1 hp).1)
      have hpos : 0 < D.1 (p.1, p.2) := D.apply_pos hne'
      refine ⟨D.1 (p.1, p.2) / 3, by positivity, fun x hx z hz => ?_⟩
      have h := (isMinOn_iff.1 hmin) (x, z) ⟨hx, hz⟩
      linarith
  refine ⟨c, hc, fun η hη => ?_⟩
  have hunif : TendstoUniformlyOn (fun n => ⇑(Dn n).1) ⇑D.1 atTop (M ×ˢ M) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact (hT.prod hT)).1 hconv _
      (prod_mono hδT hδT) (hM.prod hM)
  have h1 := Metric.tendstoUniformlyOn_iff.1 hunif (min η c) (lt_min hη hc)
  filter_upwards [h1, hU M hM hδT] with n hn hMU x hx y hy hxy
  have hclose : ∀ a ∈ M, ∀ b ∈ M, |D.1 (a, b) - (Dn n).1 (a, b)| < min η c := by
    intro a ha b hb
    have := hn (a, b) ⟨ha, hb⟩
    rwa [Real.dist_eq] at this
  have hxM : x ∈ M := hVM (hLV hx)
  have hyM : y ∈ M := hVM (hLV hy)
  have hxy' := abs_lt.1 (hclose x hxM y hyM)
  have hmη := min_le_left η c
  have hmc := min_le_right η c
  have hdn_lt : (Dn n).1 (x, y) < 2 * c := by linarith
  have hdn_le : (Dn n).1 (x, y) ≤ D.1 (x, y) + η := by linarith
  have hfront : ENNReal.ofReal (2 * c) ≤
      Metric.infEDist ((Dn n).pt x) ((Dn n).pt '' frontier V) := by
    refine Metric.le_infEDist.2 fun w hw => ?_
    obtain ⟨z, hz, rfl⟩ := hw
    rw [ContMetric.edist_pt]
    apply ENNReal.ofReal_le_ofReal
    have hz' := hfr hz
    have h3 := hgap x hx z hz'
    have h4 := abs_lt.1 (hclose x hxM z hz'.1)
    linarith
  have hlt : edist ((Dn n).pt x) ((Dn n).pt y) <
      Metric.infEDist ((Dn n).pt x) ((Dn n).pt '' frontier V) := by
    rw [ContMetric.edist_pt]
    refine lt_of_lt_of_le ?_ hfront
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hdn_lt
  obtain ⟨-, heq⟩ := ContMetric.internal_eq_of_lt_infEDist_frontier (hDn n) hVo (hLV hx) hlt
  calc (Dn n).internal (U n) x y ≤ (Dn n).internal V x y :=
        (Dn n).internal_anti (hVM.trans hMU) x y
    _ = ENNReal.ofReal ((Dn n).1 (x, y)) := by rw [heq, ContMetric.edist_pt]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hdn_le

/-- **Chain bound** along a uniform partition of `[0, 1]` into `m` pieces: if each step costs at most its `D`-distance
plus `η`, the endpoints cost at most `D.len P 0 (k/m) + kη`. -/
theorem internal_chain_bound {I : Rd d → Rd d → ℝ≥0∞} (htri : ∀ x y z, I x z ≤ I x y + I y z)
    (D : ContMetric d) (P : ℝ → Rd d) {m : ℕ} (hm : 0 < m) {η : ℝ} (hη : 0 ≤ η)
    (h0 : I (P 0) (P 0) = 0)
    (hstep : ∀ k : ℕ, k < m → I (P (k / m)) (P (((k : ℝ) + 1) / m)) ≤
      ENNReal.ofReal (D.1 (P (k / m), P (((k : ℝ) + 1) / m)) + η)) :
    ∀ k : ℕ, k ≤ m → I (P 0) (P (k / m)) ≤ D.len P 0 (k / m) + ENNReal.ofReal (k * η) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  intro k
  induction k with
  | zero => intro _; simp [h0]
  | succ k ih =>
    intro hk
    have hk' : k < m := hk
    have ih' := ih hk'.le
    have hdiv0 : (0 : ℝ) ≤ k / m := by positivity
    have hdiv1 : (k : ℝ) / m ≤ ((k : ℝ) + 1) / m := by gcongr; linarith
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    calc I (P 0) (P (((k : ℝ) + 1) / m))
        ≤ I (P 0) (P (k / m)) + I (P (k / m)) (P (((k : ℝ) + 1) / m)) := htri _ _ _
      _ ≤ (D.len P 0 (k / m) + ENNReal.ofReal (k * η)) +
          ENNReal.ofReal (D.1 (P (k / m), P (((k : ℝ) + 1) / m)) + η) :=
          add_le_add ih' (hstep k hk')
      _ = (D.len P 0 (k / m) + ENNReal.ofReal (D.1 (P (k / m), P (((k : ℝ) + 1) / m)))) +
          ENNReal.ofReal (((k : ℝ) + 1) * η) := by
          rw [ENNReal.ofReal_add (D.nonneg _ _) hη, add_mul, one_mul,
            ENNReal.ofReal_add (by positivity) hη]
          ring
      _ ≤ (D.len P 0 (k / m) + D.len P (k / m) (((k : ℝ) + 1) / m)) +
          ENNReal.ofReal (((k : ℝ) + 1) * η) := by
          gcongr
          exact D.ofReal_le_len P hdiv1
      _ = D.len P 0 (((k : ℝ) + 1) / m) + ENNReal.ofReal (((k : ℝ) + 1) * η) := by
          rw [D.len_add P hdiv0 hdiv1]

/-- Near `u₀ ∈ K`, the image `S u` is internally close to `S u₀`. -/
theorem eventually_internal_image_lt (D : ContMetric d) (hD : D.IsLength) {T : Set (Rd d)} (hT : IsOpen T)
    {K : Set (Rd d)} {S : Rd d → Rd d} (hS : ContinuousOn S K) (hSK : MapsTo S K T)
    {u₀ : Rd d} (hu₀ : u₀ ∈ K) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ u in 𝓝[K] u₀, D.internal T (S u₀) (S u) < ENNReal.ofReal a := by
  have hx₀ : S u₀ ∈ T := hSK hu₀
  have hc : ContinuousOn (fun y => D.internal T (S u₀) y) T :=
    (ContMetric.continuousOn_internal D hD hT).comp (continuousOn_const.prodMk continuousOn_id)
      (fun y hy => ⟨hx₀, hy⟩)
  have hcS : ContinuousWithinAt (fun u => D.internal T (S u₀) (S u)) K u₀ :=
    (hc.comp hS hSK).continuousWithinAt hu₀
  have h0 : D.internal T (S u₀) (S u₀) = 0 := D.internal_self hx₀
  have ht := hcS.tendsto
  rw [h0] at ht
  exact ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 ha))

/-- Near `u₀ ∈ K`, eventually `ψ n u` lies in a given neighbourhood of `S u₀`. -/
theorem exists_nhdsWithin_eventually_mem {K : Set (Rd d)} {S : Rd d → Rd d} (hS : ContinuousOn S K)
    {ψ : ℕ → Rd d → Rd d} (hψ : TendstoUniformlyOn ψ S atTop K) {u₀ : Rd d} (hu₀ : u₀ ∈ K)
    {G : Set (Rd d)} (hG : G ∈ 𝓝 (S u₀)) :
    ∃ N ∈ 𝓝[K] u₀, ∀ᶠ n in atTop, ∀ u ∈ N, u ∈ K → ψ n u ∈ G := by
  obtain ⟨r, hr, hrG⟩ := Metric.mem_nhds_iff.1 hG
  refine ⟨S ⁻¹' ball (S u₀) (r / 2),
    (hS u₀ hu₀).preimage_mem_nhdsWithin (ball_mem_nhds _ (by positivity)), ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hψ (r / 2) (by positivity)] with n hn u hu huK
  apply hrG
  have h1 := hn u huK
  have h2 : dist (S u) (S u₀) < r / 2 := hu
  rw [mem_ball]
  calc dist (ψ n u) (S u₀) ≤ dist (ψ n u) (S u) + dist (S u) (S u₀) := dist_triangle _ _ _
    _ < r / 2 + r / 2 := by rw [dist_comm] at h1; exact add_lt_add h1 h2
    _ = r := by ring

/-- **Local step** of the compactness induction: near `(u₀, v₀) ∈ K × K` the bound holds eventually. -/
theorem internal_limsup_local (Dn : ℕ → ContMetric d) (D : ContMetric d)
    (hDn : ∀ n, (Dn n).IsLength) (hD : D.IsLength) {T : Set (Rd d)} (hT : IsOpen T)
    (hconv : TendstoLocallyUniformlyOn (fun n => ⇑(Dn n).1) ⇑D.1 atTop (T ×ˢ T))
    (U : ℕ → Set (Rd d)) (hU : ∀ L, IsCompact L → L ⊆ T → ∀ᶠ n in atTop, L ⊆ U n)
    {K : Set (Rd d)} (S : Rd d → Rd d) (hS : ContinuousOn S K)
    (hSK : MapsTo S K T) (ψ : ℕ → Rd d → Rd d) (hψ : TendstoUniformlyOn ψ S atTop K)
    {ε : ℝ} (hε : 0 < ε) {u₀ v₀ : Rd d} (hu₀ : u₀ ∈ K) (hv₀ : v₀ ∈ K) :
    ∃ t ∈ 𝓝[K ×ˢ K] (u₀, v₀), ∀ᶠ n in atTop, ∀ p ∈ t,
      (Dn n).internal (U n) (ψ n p.1) (ψ n p.2) ≤
        D.internal T (S p.1) (S p.2) + ENNReal.ofReal ε := by
  set x₀ := S u₀ with hx₀def
  set y₀ := S v₀ with hy₀def
  have hx₀T : x₀ ∈ T := hSK hu₀
  have hy₀T : y₀ ∈ T := hSK hv₀
  set e : ℝ≥0∞ := ENNReal.ofReal (ε / 8) with hedef
  have hε8 : 0 < ε / 8 := by positivity
  have hIu := eventually_internal_image_lt D hD hT hS hSK hu₀ hε8
  have hIv := eventually_internal_image_lt D hD hT hS hSK hv₀ hε8
  -- comparison of `D(x₀, y₀; T)` with `D(S u, S v; T)` for nearby pairs
  have hcmp : ∀ u v, D.internal T x₀ (S u) < e → D.internal T y₀ (S v) < e →
      D.internal T x₀ y₀ ≤ e + D.internal T (S u) (S v) + e := by
    intro u v hu hv
    calc D.internal T x₀ y₀ ≤ D.internal T x₀ (S u) + D.internal T (S u) y₀ :=
          D.internal_triangle _ _ _ _
      _ ≤ D.internal T x₀ (S u) + (D.internal T (S u) (S v) + D.internal T (S v) y₀) := by
          gcongr; exact D.internal_triangle _ _ _ _
      _ ≤ e + (D.internal T (S u) (S v) + e) :=
          add_le_add hu.le (add_le_add le_rfl
            (show D.internal T (S v) y₀ ≤ e by rw [D.internal_comm]; exact hv.le))
      _ = e + D.internal T (S u) (S v) + e := by ring
  have hprod : ∀ {A B : Set (Rd d)}, A ∈ 𝓝[K] u₀ → B ∈ 𝓝[K] v₀ → A ×ˢ B ∈ 𝓝[K ×ˢ K] (u₀, v₀) :=
    fun hA hB => by rw [nhdsWithin_prod_eq]; exact prod_mem_prod hA hB
  by_cases hA : D.internal T x₀ y₀ = ⊤
  · -- infinite case: nearby pairs also have infinite internal distance
    refine ⟨{u | D.internal T x₀ (S u) < e} ×ˢ {v | D.internal T y₀ (S v) < e}, hprod hIu hIv,
      Eventually.of_forall fun n p hp => ?_⟩
    have h := hcmp p.1 p.2 hp.1 hp.2
    rw [hA] at h
    have he : e ≠ ⊤ := ENNReal.ofReal_ne_top
    have htop : D.internal T (S p.1) (S p.2) = ⊤ := by
      by_contra hne
      exact absurd h (not_le.2 (by
        exact lt_top_iff_ne_top.2 (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨he, hne⟩, he⟩)))
    rw [htop, top_add]
    exact le_top
  -- finite case: a near-minimizing path
  have hlt : D.internal T x₀ y₀ < D.internal T x₀ y₀ + e :=
    ENNReal.lt_add_right hA (ENNReal.ofReal_pos.2 hε8).ne'
  rw [ContMetric.internal_eq_iInf_len] at hlt
  obtain ⟨P, hPc, hP0, hP1, hPT, hlen⟩ : ∃ P : ℝ → Rd d, ContinuousOn P (Icc 0 1) ∧ P 0 = x₀ ∧
      P 1 = y₀ ∧ MapsTo P (Icc 0 1) T ∧ D.len P 0 1 < D.internal T x₀ y₀ + e := by
    simp only [iInf_lt_iff] at hlt
    obtain ⟨P, hc, h0, h1, hT', h⟩ := hlt
    exact ⟨P, hc, h0, h1, hT', by rw [ContMetric.internal_eq_iInf_len]; exact h⟩
  set L₀ := P '' Icc 0 1 with hL₀def
  have hL₀ : IsCompact L₀ := isCompact_Icc.image_of_continuousOn hPc
  have hL₀T : L₀ ⊆ T := by rintro _ ⟨t, ht, rfl⟩; exact hPT ht
  obtain ⟨ρ, hρ, hρT⟩ := hL₀.exists_cthickening_subset_open hT hL₀T
  set L := cthickening ρ L₀ with hLdef
  have hL : IsCompact L := hL₀.cthickening
  have hL₀L : L₀ ⊆ L := self_subset_cthickening L₀
  have hx₀L₀ : x₀ ∈ L₀ := ⟨0, ⟨le_rfl, zero_le_one⟩, hP0⟩
  have hy₀L₀ : y₀ ∈ L₀ := ⟨1, ⟨zero_le_one, le_rfl⟩, hP1⟩
  obtain ⟨c, hc, hstep⟩ := internal_step_bound Dn D hDn hT hconv U hU hL hρT
  -- uniform continuity of `P` for `D`
  have hUC : UniformContinuousOn (fun t => D.pt (P t)) (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (D.continuous_pt.comp_continuousOn hPc)
  obtain ⟨δ, hδ, hδP⟩ := Metric.uniformContinuousOn_iff.1 hUC c hc
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  set m : ℕ := N + 1 with hmdef
  have hm : 0 < m := Nat.succ_pos N
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set η : ℝ := ε / (8 * m) with hηdef
  have hη : 0 < η := by positivity
  have hmη : (m : ℝ) * η = ε / 8 := by rw [hηdef]; field_simp
  have hηle : η ≤ ε / 8 := by
    rw [hηdef]
    apply div_le_div_of_nonneg_left hε.le (by norm_num)
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  -- endpoint neighbourhoods
  have hG : ∀ z ∈ L₀, {y | y ∈ L ∧ D.1 (z, y) < min c (ε / 8)} ∈ 𝓝 z := by
    intro z hz
    refine inter_mem ?_ ?_
    · exact mem_of_superset (ball_mem_nhds z hρ)
        ((ball_subset_thickening hz ρ).trans (thickening_subset_cthickening ρ L₀))
    · have hcont : Continuous fun y => D.1 (z, y) :=
        D.continuous_apply.comp (continuous_const.prodMk continuous_id)
      refine hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds ?_)
      rw [D.apply_self]
      exact lt_min hc hε8
  obtain ⟨Nu, hNu, hψu⟩ := exists_nhdsWithin_eventually_mem hS hψ hu₀ (hG x₀ hx₀L₀)
  obtain ⟨Nv, hNv, hψv⟩ := exists_nhdsWithin_eventually_mem hS hψ hv₀ (hG y₀ hy₀L₀)
  refine ⟨(Nu ∩ {u | D.internal T x₀ (S u) < e} ∩ K) ×ˢ (Nv ∩ {v | D.internal T y₀ (S v) < e} ∩ K),
    hprod (inter_mem (inter_mem hNu hIu) self_mem_nhdsWithin)
      (inter_mem (inter_mem hNv hIv) self_mem_nhdsWithin), ?_⟩
  filter_upwards [hstep η hη, hψu, hψv, hU L hL hρT] with n hn hnu hnv hLU
  rintro ⟨u, v⟩ ⟨⟨⟨huN, huI⟩, huK⟩, ⟨⟨hvN, hvI⟩, hvK⟩⟩
  simp only
  set In : Rd d → Rd d → ℝ≥0∞ := fun x y => (Dn n).internal (U n) x y with hIndef
  -- endpoint moves
  have hend : ∀ z w, z ∈ L₀ → w ∈ {y | y ∈ L ∧ D.1 (z, y) < min c (ε / 8)} → In z w ≤ e + e := by
    intro z w hz hw
    have h := hn z (hL₀L hz) w hw.1 (lt_of_lt_of_le hw.2 (min_le_left _ _))
    calc In z w ≤ ENNReal.ofReal (D.1 (z, w) + η) := h
      _ = ENNReal.ofReal (D.1 (z, w)) + ENNReal.ofReal η := ENNReal.ofReal_add (D.nonneg _ _) hη.le
      _ ≤ e + e := add_le_add
          (ENNReal.ofReal_le_ofReal (lt_of_lt_of_le hw.2 (min_le_right _ _)).le)
          (ENNReal.ofReal_le_ofReal hηle)
  have hu_end : In (ψ n u) x₀ ≤ e + e := by
    simp only [hIndef]; rw [ContMetric.internal_comm]; exact hend x₀ _ hx₀L₀ (hnu u huN huK)
  have hv_end : In y₀ (ψ n v) ≤ e + e := hend y₀ _ hy₀L₀ (hnv v hvN hvK)
  -- the chain along the path
  have hgrid : ∀ k : ℕ, k ≤ m → (k : ℝ) / m ∈ Icc (0 : ℝ) 1 := by
    intro k hk
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hm']
    exact_mod_cast hk
  have hP00 : In (P 0) (P 0) = 0 := by
    simp only [hIndef]; rw [hP0]; exact (Dn n).internal_self (hLU (hL₀L hx₀L₀))
  have hchain := internal_chain_bound (I := In) (fun x y z => (Dn n).internal_triangle _ x y z) D P hm hη.le
    hP00 ?_ m le_rfl
  swap
  · intro k hk
    have hk1 : k + 1 ≤ m := hk
    have hmem0 := hgrid k hk.le
    have hmem1 : ((k : ℝ) + 1) / m ∈ Icc (0 : ℝ) 1 := by
      have := hgrid (k + 1) hk1; push_cast at this; exact this
    refine hn _ (hL₀L ⟨_, hmem0, rfl⟩) _ (hL₀L ⟨_, hmem1, rfl⟩) ?_
    have h := hδP _ hmem0 _ hmem1 ?_
    · rwa [ContMetric.dist_pt] at h
    · rw [Real.dist_eq, abs_lt]
      have hNm : (1 : ℝ) / m < δ := by
        rw [hmdef]; push_cast; exact hN
      constructor
      · have : ((k : ℝ) / m - ((k : ℝ) + 1) / m) = -(1 / m) := by field_simp; ring
        rw [this]; linarith
      · have : ((k : ℝ) / m - ((k : ℝ) + 1) / m) = -(1 / m) := by field_simp; ring
        rw [this]
        have : (0 : ℝ) < 1 / m := by positivity
        linarith
  have hmm : (m : ℝ) / m = 1 := div_self hm'.ne'
  rw [hmm, hP0, hP1, hmη] at hchain
  -- assemble
  have hcmp' := hcmp u v huI hvI
  have he8 : (8 : ℝ≥0∞) * e = ENNReal.ofReal ε := by
    rw [hedef, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  calc (Dn n).internal (U n) (ψ n u) (ψ n v) = In (ψ n u) (ψ n v) := rfl
    _ ≤ In (ψ n u) x₀ + In x₀ (ψ n v) := (Dn n).internal_triangle _ _ _ _
    _ ≤ In (ψ n u) x₀ + (In x₀ y₀ + In y₀ (ψ n v)) := by
        gcongr; exact (Dn n).internal_triangle _ _ _ _
    _ ≤ (e + e) + ((D.len P 0 1 + e) + (e + e)) := by
        gcongr
    _ ≤ (e + e) + (((D.internal T x₀ y₀ + e) + e) + (e + e)) := by
        gcongr
    _ ≤ (e + e) + ((((e + D.internal T (S u) (S v) + e) + e) + e) + (e + e)) := by
        gcongr
    _ = D.internal T (S u) (S v) + 8 * e := by ring
    _ = D.internal T (S u) (S v) + ENNReal.ofReal ε := by rw [he8]

/-- **Internal upper semicontinuity, general deterministic form.** `T` open, `d_n → d` locally uniformly on `T × T`
(continuous length metrics on `ℝ^d`), sets `U n` eventually containing every compact subset of `T`, `K` compact,
`S` continuous on `K` with `S K ⊆ T`, `ψ n → S` uniformly on `K`. Then for every `ε > 0`, eventually, for all
`u, v ∈ K`: `d_n(ψ_n u, ψ_n v; U n) ≤ d(S u, S v; T) + ε`. -/
theorem internal_limsup_le_core (Dn : ℕ → ContMetric d) (D : ContMetric d)
    (hDn : ∀ n, (Dn n).IsLength) (hD : D.IsLength) {T : Set (Rd d)} (hT : IsOpen T)
    (hconv : TendstoLocallyUniformlyOn (fun n => ⇑(Dn n).1) ⇑D.1 atTop (T ×ˢ T))
    (U : ℕ → Set (Rd d)) (hU : ∀ L, IsCompact L → L ⊆ T → ∀ᶠ n in atTop, L ⊆ U n)
    {K : Set (Rd d)} (hK : IsCompact K) (S : Rd d → Rd d) (hS : ContinuousOn S K)
    (hSK : MapsTo S K T) (ψ : ℕ → Rd d → Rd d) (hψ : TendstoUniformlyOn ψ S atTop K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ K, ∀ v ∈ K,
      (Dn n).internal (U n) (ψ n u) (ψ n v) ≤ D.internal T (S u) (S v) + ENNReal.ofReal ε := by
  suffices h : ∀ᶠ n in atTop, ∀ p ∈ K ×ˢ K, (Dn n).internal (U n) (ψ n p.1) (ψ n p.2) ≤
      D.internal T (S p.1) (S p.2) + ENNReal.ofReal ε by
    filter_upwards [h] with n hn u hu v hv using hn (u, v) ⟨hu, hv⟩
  refine (hK.prod hK).induction_on
    (p := fun s => ∀ᶠ n in atTop, ∀ p ∈ s, (Dn n).internal (U n) (ψ n p.1) (ψ n p.2) ≤
      D.internal T (S p.1) (S p.2) + ENNReal.ofReal ε) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n p hp => absurd hp (notMem_empty p)
  · intro s t hst ht
    exact ht.mono fun n hn p hp => hn p (hst hp)
  · intro s t hs ht
    filter_upwards [hs, ht] with n h1 h2 p hp
    rcases hp with hp | hp
    exacts [h1 p hp, h2 p hp]
  · rintro ⟨u₀, v₀⟩ ⟨hu₀, hv₀⟩
    exact internal_limsup_local Dn D hDn hD hT hconv U hU S hS hSK ψ hψ hε hu₀ hv₀

/-- **The cover condition from right inverses.** If `ψ n ∘ φ n = id` on `S W` eventually and `φ n → S⁻¹` locally
uniformly on `S W` (`W` open, `S` a homeomorphism), then every compact subset of `S W` is eventually contained in
`ψ n W`. -/
theorem eventually_subset_image_of_inv {W : Set (Rd d)} (hW : IsOpen W) (S : Rd d ≃ₜ Rd d)
    (ψ φ : ℕ → Rd d → Rd d) (hinv : ∀ᶠ n in atTop, ∀ x ∈ S '' W, ψ n (φ n x) = x)
    (hφ : TendstoLocallyUniformlyOn φ S.symm atTop (S '' W)) :
    ∀ L, IsCompact L → L ⊆ S '' W → ∀ᶠ n in atTop, L ⊆ ψ n '' W := by
  intro L hL hLT
  have hT : IsOpen (S '' W) := S.isOpenMap W hW
  have hL' : IsCompact (S.symm '' L) := hL.image S.symm.continuous
  have hL'W : S.symm '' L ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hLT hx
    simpa using hw
  obtain ⟨δ, hδ, hδW⟩ := hL'.exists_cthickening_subset_open hW hL'W
  have hunif : TendstoUniformlyOn φ S.symm atTop L :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hT).1 hφ L hLT hL
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif δ hδ, hinv] with n hn hinvn x hx
  refine ⟨φ n x, hδW ?_, hinvn x (hLT hx)⟩
  refine thickening_subset_cthickening δ _ (ball_subset_thickening (mem_image_of_mem S.symm hx) δ ?_)
  rw [mem_ball, dist_comm]
  exact hn x hx

/-- **[C] Lemma 3.3 (internal upper semicontinuity), (3.3)**, for continuous length metrics on `ℝ^d`.
`d_n → d` locally uniformly on `B × B`; `W` open, `K ⊆ W` compact; `S` a homeomorphism of `ℝ^d` (a similarity in [C])
with `S W ⊆ B`; `ψ n → S` uniformly on `K`, with right inverses `φ n` (`ψ n ∘ φ n = id` on `S W`, eventually)
converging to `S⁻¹` locally uniformly on `S W`. Then `lim sup_n sup_{u,v ∈ K} [d_n(ψ_n u, ψ_n v; ψ_n W) −
d(Su, Sv; SW)] ≤ 0`, in the form: for every `ε > 0`, eventually, for all `u, v ∈ K`,
`d_n(ψ_n u, ψ_n v; ψ_n W) ≤ d(Su, Sv; SW) + ε`. -/
theorem internal_limsup_le (Dn : ℕ → ContMetric d) (D : ContMetric d)
    (hDn : ∀ n, (Dn n).IsLength) (hD : D.IsLength) {B : Set (Rd d)}
    (hconv : TendstoLocallyUniformlyOn (fun n => ⇑(Dn n).1) ⇑D.1 atTop (B ×ˢ B))
    {W K : Set (Rd d)} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (S : Rd d ≃ₜ Rd d) (hSW : S '' W ⊆ B) (ψ φ : ℕ → Rd d → Rd d)
    (hψ : TendstoUniformlyOn ψ S atTop K)
    (hinv : ∀ᶠ n in atTop, ∀ x ∈ S '' W, ψ n (φ n x) = x)
    (hφ : TendstoLocallyUniformlyOn φ S.symm atTop (S '' W))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ K, ∀ v ∈ K,
      (Dn n).internal (ψ n '' W) (ψ n u) (ψ n v) ≤
        D.internal (S '' W) (S u) (S v) + ENNReal.ofReal ε :=
  internal_limsup_le_core Dn D hDn hD (S.isOpenMap W hW) (hconv.mono (prod_mono hSW hSW))
    (fun n => ψ n '' W) (eventually_subset_image_of_inv hW S ψ φ hinv hφ) hK S
    S.continuous.continuousOn (fun u hu => ⟨u, hKW hu, rfl⟩) ψ hψ hε

/-- **[C] Lemma 3.3** with `d_n → d` in `ContMetric d` (locally uniformly on `ℝ^d × ℝ^d`). -/
theorem internal_limsup_le_of_tendsto (Dn : ℕ → ContMetric d) (D : ContMetric d)
    (hDn : ∀ n, (Dn n).IsLength) (hD : D.IsLength) (hconv : Tendsto Dn atTop (𝓝 D))
    {W K : Set (Rd d)} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (S : Rd d ≃ₜ Rd d) (ψ φ : ℕ → Rd d → Rd d)
    (hψ : TendstoUniformlyOn ψ S atTop K)
    (hinv : ∀ᶠ n in atTop, ∀ x ∈ S '' W, ψ n (φ n x) = x)
    (hφ : TendstoLocallyUniformlyOn φ S.symm atTop (S '' W))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ K, ∀ v ∈ K,
      (Dn n).internal (ψ n '' W) (ψ n u) (ψ n v) ≤
        D.internal (S '' W) (S u) (S v) + ENNReal.ofReal ε :=
  internal_limsup_le Dn D hDn hD
    ((ContMetric.tendsto_iff_tendstoLocallyUniformly.1 hconv).tendstoLocallyUniformlyOn
      (s := univ ×ˢ univ)) hW hK hKW S (subset_univ _) ψ φ hψ hinv hφ hε

end SmallParameterAllDim.Mob

end
