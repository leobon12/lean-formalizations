import MinkowskiContent.Coarse.Defs
import HigherDimLQGMetric.Select.Internal

/-!
# Lemma 4.1 (b), (c): covering counts are Borel functions of the metric (packet MA-2)

Source: [MC] §4.1, Lemma 4.1 and the remark after it ("the minimum over a compact set of centres is essential");
blueprint `blueprint/A.md` §A4.1 (b), (c).

**The countable characterization** (`coverCount_le_iff_countable`). Let `K_j` be a monotone exhaustion of the centre
set `U` by compact sets (every centre is interior to some `K_j`), `T' ⊆ T` with `T ⊆ closure T'`, and let `ρ` be lower
semicontinuous in each variable, satisfy the triangle inequality and be continuous at the diagonal. Then
`N_ε(T; ρ, centres in U) ≤ k` iff `T = ∅` or there is `j` such that for every `n` some `k` points of the fixed dense
sequence `dseq d` lying in `K_j` cover `T'` up to `ε + 1/(n+1)`. The proof: compactness of `K_j^k` (a limit of the
approximate centres is an exact cover of `T'`; lower semicontinuity), then density of `T'` in `T`; conversely, a cover
by `k` centres sits in some `K_j` and its centres are approximated by points of the dense sequence (triangle
inequality, continuity at the diagonal).

**Consequences** (all for `p = (D, ε) ∈ ContMetric d × ℝ`):

* `measurable_coverNum A`: `(D, ε) ↦ N_ε(A; D)` (the frozen ambient count, closed balls, centres anywhere) is Borel,
  for **every** set `A` and every continuous metric;
* `measurable_freeCoreNum C`: `(D, ε) ↦ F_ε(C; D)` (free-core counts) is Borel for every set `C`;
* `internalCoverNumB U C`, `measurable_internalCoverNumB`, `internalCoverNum_eq_B`: for `U` open and any `C ⊆ U`,
  `(D, ε) ↦ N_ε(C; D^U)` agrees **on length metrics** with the explicit Borel function `internalCoverNumB U C`
  (internal distances replaced by HigherDimLQGMetric's countable chain formula `ContMetric.chainInf`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Coarse

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open MinkowskiContent.Endgame (internalCoverNum)

variable {d : ℕ}

/-- The fixed dense sequence of `ℝ^d` used for centres. -/
def dseq (d : ℕ) : ℕ → Rd d := TopologicalSpace.denseSeq (Rd d)

theorem denseRange_dseq : DenseRange (dseq d) := TopologicalSpace.denseRange_denseSeq (Rd d)

/-! ## A compact exhaustion of an open set -/

/-- `K_j(U) = {x : ‖x‖ ≤ j, dist(x, Uᶜ) ≥ 1/(j+1)}`. -/
def exhaust (U : Set (Rd d)) (j : ℕ) : Set (Rd d) :=
  closedBall 0 j ∩ ⋂ y ∈ Uᶜ, {x | ((j : ℝ) + 1)⁻¹ ≤ dist x y}

theorem isClosed_exhaust (U : Set (Rd d)) (j : ℕ) : IsClosed (exhaust U j) :=
  isClosed_closedBall.inter (isClosed_biInter fun _y _ => isClosed_le continuous_const (continuous_id.dist
    continuous_const))

theorem isCompact_exhaust (U : Set (Rd d)) (j : ℕ) : IsCompact (exhaust U j) :=
  (isCompact_closedBall 0 (j : ℝ)).of_isClosed_subset (isClosed_exhaust U j) inter_subset_left

theorem exhaust_subset (U : Set (Rd d)) (j : ℕ) : exhaust U j ⊆ U := by
  intro x hx
  by_contra hxU
  have h := mem_iInter₂.1 hx.2 x hxU
  simp only [mem_ofPred_eq, dist_self] at h
  exact absurd h (not_le.2 (by positivity))

theorem exhaust_mono (U : Set (Rd d)) : Monotone (exhaust U) := by
  intro j j' hjj' x hx
  have hj : (j : ℝ) ≤ j' := by exact_mod_cast hjj'
  refine ⟨closedBall_subset_closedBall hj hx.1, mem_iInter₂.2 fun y hy => ?_⟩
  have h := mem_iInter₂.1 hx.2 y hy
  simp only [mem_ofPred_eq] at h ⊢
  exact le_trans (inv_anti₀ (by positivity) (by linarith)) h

theorem exhaust_mem_nhds {U : Set (Rd d)} (hU : IsOpen U) {c : Rd d} (hc : c ∈ U) :
    ∃ j, exhaust U j ∈ 𝓝 c := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU c hc
  obtain ⟨j, hj⟩ := exists_nat_gt (‖c‖ + δ + 2 / δ)
  refine ⟨j, Filter.mem_of_superset (ball_mem_nhds c (half_pos hδ)) fun x hx => ?_⟩
  have hxc : dist x c < δ / 2 := hx
  have hδ2 : 0 < 2 / δ := by positivity
  refine ⟨?_, mem_iInter₂.2 fun y hy => ?_⟩
  · rw [mem_closedBall, dist_zero_right]
    have h1 : ‖x‖ ≤ ‖c‖ + dist x c := by
      have := norm_le_insert' x c
      rw [dist_eq_norm]; linarith
    linarith
  · simp only [mem_ofPred_eq]
    have hcy : δ ≤ dist c y := by
      by_contra h
      exact hy (hball (mem_ball.2 (by rw [dist_comm]; exact not_le.1 h)))
    have h1 : dist c y ≤ dist c x + dist x y := dist_triangle c x y
    have h2 : δ / 2 ≤ dist x y := by rw [dist_comm] at hxc; linarith
    have h3 : ((j : ℝ) + 1)⁻¹ ≤ δ / 2 := by
      rw [inv_le_comm₀ (by positivity) (half_pos hδ), inv_div]
      have := norm_nonneg c
      linarith
    linarith

/-! ## The countable characterization -/

/-- **The countable characterization of `N ≤ k`.** -/
theorem coverCount_le_iff_countable {U T T' : Set (Rd d)} {K : ℕ → Set (Rd d)}
    (hK : ∀ j, IsCompact (K j)) (hKmono : Monotone K) (hKU : ∀ j, K j ⊆ U)
    (hUK : ∀ c ∈ U, ∃ j, K j ∈ 𝓝 c) (hT' : T' ⊆ T) (hTT' : T ⊆ closure T')
    {ρ : Rd d → Rd d → ℝ≥0∞}
    (hlsc₁ : ∀ c ∈ U, ∀ x ∈ T, LowerSemicontinuousWithinAt (fun y => ρ y c) T x)
    (hlsc₂ : ∀ x ∈ T', ∀ c ∈ U, LowerSemicontinuousWithinAt (ρ x) U c)
    (htri : ∀ x ∈ T, ∀ c ∈ U, ∀ c' ∈ U, ρ x c' ≤ ρ x c + ρ c c')
    (hdiag : ∀ c ∈ U, Tendsto (ρ c) (𝓝[U] c) (𝓝 0)) (ε : ℝ≥0∞) (k : ℕ) :
    coverCount U T ρ ε ≤ k ↔ T = ∅ ∨ ∃ j, ∀ n : ℕ, ∃ c : Fin k → ℕ, (∀ i, dseq d (c i) ∈ K j) ∧
      ∀ x ∈ T', ∃ i, ρ x (dseq d (c i)) ≤ ε + ((n : ℝ≥0∞) + 1)⁻¹ := by
  rw [coverCount_le_iff]
  constructor
  · rintro (hT | ⟨c, hcU, hc⟩)
    · exact Or.inl hT
    right
    -- a common compact set whose interior contains all centres
    choose J hJ using fun i => hUK (c i) (hcU i)
    let j : ℕ := Finset.univ.sup J
    have hjc : ∀ i, K j ∈ 𝓝 (c i) := fun i =>
      Filter.mem_of_superset (hJ i) (hKmono (Finset.le_sup (Finset.mem_univ i)))
    refine ⟨j, fun n => ?_⟩
    have hδ : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ := ENNReal.inv_pos.2 (by simp)
    have happrox : ∀ i, ∃ m, dseq d m ∈ K j ∧ ρ (c i) (dseq d m) < ((n : ℝ≥0∞) + 1)⁻¹ := by
      intro i
      have h1 : ∀ᶠ y in 𝓝[U] c i, ρ (c i) y < ((n : ℝ≥0∞) + 1)⁻¹ :=
        (hdiag (c i) (hcU i)).eventually (Iio_mem_nhds hδ)
      rw [eventually_nhdsWithin_iff] at h1
      have hN : {y | y ∈ U → ρ (c i) y < ((n : ℝ≥0∞) + 1)⁻¹} ∩ K j ∈ 𝓝 (c i) :=
        Filter.inter_mem h1 (hjc i)
      obtain ⟨m, hm⟩ := denseRange_dseq.exists_mem_open isOpen_interior
        ⟨c i, mem_interior_iff_mem_nhds.2 hN⟩
      have hm' := interior_subset hm
      exact ⟨m, hm'.2, hm'.1 (hKU j hm'.2)⟩
    choose m hmK hmρ using happrox
    refine ⟨m, hmK, fun x hx => ?_⟩
    obtain ⟨i, hi⟩ := hc x (hT' hx)
    refine ⟨i, (htri x (hT' hx) (c i) (hcU i) (dseq d (m i)) (hKU j (hmK i))).trans ?_⟩
    exact add_le_add hi (hmρ i).le
  · rintro (hT | ⟨j, h⟩)
    · exact Or.inl hT
    right
    choose c hcK hc using h
    let a : ℕ → Fin k → Rd d := fun n i => dseq d (c n i)
    have haK : ∀ n, a n ∈ Set.pi univ fun _ : Fin k => K j := fun n i _ => hcK n i
    obtain ⟨b, hb, φ, hφ, hlim⟩ := (isCompact_univ_pi fun _ : Fin k => hK j).tendsto_subseq haK
    have hbU : ∀ i, b i ∈ U := fun i => hKU j (hb i (mem_univ i))
    -- the slack tends to zero
    have hslack : Tendsto (fun n : ℕ => ε + ((φ n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 ε) := by
      have h0 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
        have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
        refine this.congr fun n => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      have h1 := (h0.comp hφ.tendsto_atTop)
      simpa using (tendsto_const_nhds (x := ε)).add h1
    -- exact cover of `T'`
    have hT'cov : ∀ x ∈ T', ∃ i, ρ x (b i) ≤ ε := by
      intro x hx
      by_contra hne
      push Not at hne
      choose e he1 he2 using fun i => exists_between (hne i)
      have hev1 : ∀ᶠ n in atTop, ∀ i, e i < ρ x (a (φ n) i) := by
        refine Filter.eventually_all.2 fun i => ?_
        have hti : Tendsto (fun n => a (φ n) i) atTop (𝓝[U] b i) := by
          refine tendsto_nhdsWithin_iff.2 ⟨(continuous_apply i).continuousAt.tendsto.comp hlim, ?_⟩
          exact Filter.Eventually.of_forall fun n => hKU j (hcK (φ n) i)
        exact hti.eventually (hlsc₂ x hx (b i) (hbU i) (e i) (he2 i))
      have hev2 : ∀ᶠ n in atTop, ∀ i, ε + ((φ n : ℝ≥0∞) + 1)⁻¹ < e i :=
        Filter.eventually_all.2 fun i => hslack.eventually (Iio_mem_nhds (he1 i))
      obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
      obtain ⟨i, hi⟩ := hc (φ n) x hx
      exact absurd (hi.trans_lt (hn2 i)) (not_lt.2 (hn1 i).le)
    refine ⟨b, hbU, fun x hx => ?_⟩
    by_contra hne
    push Not at hne
    have hev : ∀ᶠ y in 𝓝[T] x, ∀ i, ε < ρ y (b i) :=
      Filter.eventually_all.2 fun i => hlsc₁ (b i) (hbU i) x hx ε (hne i)
    have hne' : (𝓝[T'] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hTT' hx)
    obtain ⟨y, hy, hyT'⟩ := ((hev.filter_mono (nhdsWithin_mono x hT')).and self_mem_nhdsWithin).exists
    obtain ⟨i, hi⟩ := hT'cov y hyT'
    exact absurd hi (not_le.2 (hy i))


/-! ## The condition as a predicate, and its Borel measurability in a parameter -/

/-- The countable sublevel condition: either `E` (the target is empty) or, for some `j` and every `n`, `k` points of the
dense sequence in `K j` cover the candidate points `x ∈ T₀` with `A x` up to `ε + 1/(n+1)`. -/
def coverCond (K : ℕ → Set (Rd d)) (T₀ : Set (Rd d)) (E : Prop) (A : Rd d → Prop)
    (ρ : Rd d → Rd d → ℝ≥0∞) (ε : ℝ≥0∞) (k : ℕ) : Prop :=
  E ∨ ∃ j, ∀ n : ℕ, ∃ c : Fin k → ℕ, (∀ i, dseq d (c i) ∈ K j) ∧
    ∀ x ∈ T₀, A x → ∃ i, ρ x (dseq d (c i)) ≤ ε + ((n : ℝ≥0∞) + 1)⁻¹

/-- `coverCount_le_iff_countable` with the candidate points `T₀ ∩ T`. -/
theorem coverCount_le_iff_cond {U T T₀ : Set (Rd d)} {K : ℕ → Set (Rd d)}
    (hK : ∀ j, IsCompact (K j)) (hKmono : Monotone K) (hKU : ∀ j, K j ⊆ U)
    (hUK : ∀ c ∈ U, ∃ j, K j ∈ 𝓝 c) (hTT₀ : T ⊆ closure (T₀ ∩ T))
    {ρ : Rd d → Rd d → ℝ≥0∞}
    (hlsc₁ : ∀ c ∈ U, ∀ x ∈ T, LowerSemicontinuousWithinAt (fun y => ρ y c) T x)
    (hlsc₂ : ∀ x ∈ T₀ ∩ T, ∀ c ∈ U, LowerSemicontinuousWithinAt (ρ x) U c)
    (htri : ∀ x ∈ T, ∀ c ∈ U, ∀ c' ∈ U, ρ x c' ≤ ρ x c + ρ c c')
    (hdiag : ∀ c ∈ U, Tendsto (ρ c) (𝓝[U] c) (𝓝 0)) (ε : ℝ≥0∞) (k : ℕ) :
    coverCount U T ρ ε ≤ k ↔ coverCond K T₀ (T = ∅) (· ∈ T) ρ ε k := by
  rw [coverCount_le_iff_countable hK hKmono hKU hUK inter_subset_right hTT₀ hlsc₁ hlsc₂ htri hdiag ε k]
  unfold coverCond
  refine or_congr Iff.rfl (exists_congr fun j => forall_congr' fun n => exists_congr fun c =>
    and_congr Iff.rfl ?_)
  exact ⟨fun h x hx hxT => h x ⟨hx, hxT⟩, fun h x hx => h x hx.1 hx.2⟩

theorem measurableSet_coverCond {Θ : Type*} [MeasurableSpace Θ] (K : ℕ → Set (Rd d)) {T₀ : Set (Rd d)}
    (hT₀ : T₀.Countable) {E : Θ → Prop} (hE : MeasurableSet {p | E p}) {A : Rd d → Θ → Prop}
    (hA : ∀ x ∈ T₀, MeasurableSet {p | A x p}) {ρ : Θ → Rd d → Rd d → ℝ≥0∞}
    (hρ : ∀ x y, Measurable fun p => ρ p x y) {e : Θ → ℝ≥0∞} (he : Measurable e) (k : ℕ) :
    MeasurableSet {p | coverCond K T₀ (E p) (fun x => A x p) (ρ p) (e p) k} := by
  unfold coverCond
  have h1 : ∀ x ∈ T₀, ∀ (c : Fin k → ℕ) (n : ℕ),
      MeasurableSet {p | A x p → ∃ i, ρ p x (dseq d (c i)) ≤ e p + ((n : ℝ≥0∞) + 1)⁻¹} := by
    intro x hx c n
    have : {p | A x p → ∃ i, ρ p x (dseq d (c i)) ≤ e p + ((n : ℝ≥0∞) + 1)⁻¹} =
        {p | A x p}ᶜ ∪ ⋃ i, {p | ρ p x (dseq d (c i)) ≤ e p + ((n : ℝ≥0∞) + 1)⁻¹} := by
      ext p
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_iUnion]
      tauto
    rw [this]
    exact (hA x hx).compl.union (MeasurableSet.iUnion fun i => measurableSet_le (hρ _ _) (he.add_const _))
  have h2 : ∀ (j : ℕ) (c : Fin k → ℕ) (n : ℕ), MeasurableSet {p | (∀ i, dseq d (c i) ∈ K j) ∧
      ∀ x ∈ T₀, A x p → ∃ i, ρ p x (dseq d (c i)) ≤ e p + ((n : ℝ≥0∞) + 1)⁻¹} := by
    intro j c n
    have : {p | (∀ i, dseq d (c i) ∈ K j) ∧
        ∀ x ∈ T₀, A x p → ∃ i, ρ p x (dseq d (c i)) ≤ e p + ((n : ℝ≥0∞) + 1)⁻¹} =
        {_p | ∀ i, dseq d (c i) ∈ K j} ∩
          ⋂ x ∈ T₀, {p | A x p → ∃ i, ρ p x (dseq d (c i)) ≤ e p + ((n : ℝ≥0∞) + 1)⁻¹} := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [this]
    exact (MeasurableSet.const _).inter (MeasurableSet.biInter hT₀ fun x hx => h1 x hx c n)
  have : {p | E p ∨ ∃ j, ∀ n : ℕ, ∃ c : Fin k → ℕ, (∀ i, dseq d (c i) ∈ K j) ∧
      ∀ x ∈ T₀, A x p → ∃ i, ρ p x (dseq d (c i)) ≤ e p + ((n : ℝ≥0∞) + 1)⁻¹} =
      {p | E p} ∪ ⋃ j, ⋂ n : ℕ, ⋃ c : Fin k → ℕ, {p | (∀ i, dseq d (c i) ∈ K j) ∧
        ∀ x ∈ T₀, A x p → ∃ i, ρ p x (dseq d (c i)) ≤ e p + ((n : ℝ≥0∞) + 1)⁻¹} := by
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_iInter]
  rw [this]
  exact hE.union (MeasurableSet.iUnion fun j => MeasurableSet.iInter fun n =>
    MeasurableSet.iUnion fun c => h2 j c n)

/-! ## `ℕ∞`-valued functions from sublevel conditions -/

/-- `⨅ {k | cond k p}`. -/
def borelCount {Θ : Type*} (cond : ℕ → Θ → Prop) (p : Θ) : ℕ∞ := ⨅ (k : ℕ) (_ : cond k p), (k : ℕ∞)

theorem borelCount_le_iff {Θ : Type*} (cond : ℕ → Θ → Prop) (p : Θ) (n : ℕ) :
    borelCount cond p ≤ n ↔ ∃ m ≤ n, cond m p := by
  constructor
  · intro h
    have hlt : borelCount cond p < (n : ℕ∞) + 1 :=
      h.trans_lt ((ENat.lt_add_one_iff (ENat.natCast_ne_top n)).2 le_rfl)
    simp only [borelCount, iInf_lt_iff] at hlt
    obtain ⟨m, hm, hmn⟩ := hlt
    exact ⟨m, by exact_mod_cast (ENat.lt_add_one_iff (ENat.natCast_ne_top n)).1 hmn, hm⟩
  · rintro ⟨m, hmn, hm⟩
    exact (iInf₂_le (f := fun (k : ℕ) (_ : cond k p) => (k : ℕ∞)) m hm).trans (by exact_mod_cast hmn)

theorem measurable_borelCount {Θ : Type*} [MeasurableSpace Θ] {cond : ℕ → Θ → Prop}
    (h : ∀ k, MeasurableSet {p | cond k p}) : Measurable (borelCount cond) := by
  refine measurable_to_countable' fun v => ?_
  induction v using ENat.recTopCoe with
  | top =>
    have : borelCount cond ⁻¹' {⊤} = ⋂ k, {p | cond k p}ᶜ := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq]
      constructor
      · intro hp k hk
        have := (borelCount_le_iff cond p k).2 ⟨k, le_rfl, hk⟩
        rw [hp] at this
        exact absurd this (by simp)
      · intro hp
        exact iInf₂_eq_top.2 fun k hk => absurd hk (hp k)
    rw [this]
    exact MeasurableSet.iInter fun k => (h k).compl
  | coe n =>
    have : borelCount cond ⁻¹' {(n : ℕ∞)} = {p | cond n p} ∩ ⋂ m ∈ Finset.range n, {p | cond m p}ᶜ := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter, Finset.mem_range,
        mem_compl_iff]
      constructor
      · intro hp
        obtain ⟨m, hmn, hm⟩ := (borelCount_le_iff cond p n).1 hp.le
        have hmn' : m = n := by
          by_contra hne
          have h1 := (borelCount_le_iff cond p m).2 ⟨m, le_rfl, hm⟩
          rw [hp] at h1
          exact absurd (lt_of_le_of_ne hmn hne) (not_lt.2 (by exact_mod_cast h1))
        subst hmn'
        refine ⟨hm, fun k hk hkc => ?_⟩
        have h1 := (borelCount_le_iff cond p k).2 ⟨k, le_rfl, hkc⟩
        rw [hp] at h1
        exact absurd hk (not_lt.2 (by exact_mod_cast h1))
      · rintro ⟨hn, hlt⟩
        refine le_antisymm ((borelCount_le_iff cond p n).2 ⟨n, le_rfl, hn⟩) (le_iInf₂ fun k hk => ?_)
        by_contra hkn
        exact hlt k (by exact_mod_cast not_le.1 hkn) hk
    rw [this]
    exact (h n).inter (MeasurableSet.biInter (Finset.range n).countable_toSet fun m _ => (h m).compl)

/-- A function into `ℕ∞` whose sublevel sets are given by measurable conditions is `borelCount` of them. -/
theorem eq_borelCount {Θ : Type*} {N : ℕ∞} {cond : ℕ → Θ → Prop} {p : Θ}
    (hf : ∀ k : ℕ, N ≤ k ↔ cond k p) : N = borelCount cond p := by
  rw [enat_eq_iInf_coe N, borelCount]
  exact iInf_congr fun k => iInf_congr_Prop (hf k) fun _ => rfl

/-! ## A chosen countable dense subset -/

theorem exists_cdense (T : Set (Rd d)) : ∃ T₀ : Set (Rd d), T₀ ⊆ T ∧ T₀.Countable ∧ T ⊆ closure T₀ :=
  (TopologicalSpace.IsSeparable.of_separableSpace T).exists_countable_dense_subset

/-- A chosen countable subset of `T` dense in `T`. -/
def cdense (T : Set (Rd d)) : Set (Rd d) := (exists_cdense T).choose

theorem cdense_subset (T : Set (Rd d)) : cdense T ⊆ T := (exists_cdense T).choose_spec.1

theorem countable_cdense (T : Set (Rd d)) : (cdense T).Countable := (exists_cdense T).choose_spec.2.1

theorem subset_closure_cdense (T : Set (Rd d)) : T ⊆ closure (cdense T) := (exists_cdense T).choose_spec.2.2

theorem subset_closure_cdense_inter (T : Set (Rd d)) : T ⊆ closure (cdense T ∩ T) := by
  rw [inter_eq_left.2 (cdense_subset T)]; exact subset_closure_cdense T

/-! ## Ambient counts: every metric, every set -/

theorem continuous_ofReal_apply (D : ContMetric d) :
    Continuous fun q : Rd d × Rd d => ENNReal.ofReal (D.1 q) :=
  ENNReal.continuous_ofReal.comp D.continuous_apply

/-- The ambient count `N_ε(A; D)` (the frozen `coverNum`) as a countable condition (`T₀` any set with `T₀ ∩ A` dense in
`A`). -/
theorem coverNum_le_iff_cond (D : ContMetric d) (ε : ℝ) {A T₀ : Set (Rd d)} (hAT₀ : A ⊆ closure (T₀ ∩ A))
    (k : ℕ) :
    coverNum D ε A ≤ k ↔ coverCond (exhaust univ) T₀ (A = ∅) (· ∈ A)
      (fun x c => ENNReal.ofReal (D.1 (x, c))) (ENNReal.ofReal ε) k := by
  have hc := continuous_ofReal_apply D
  have hc1 : ∀ c : Rd d, Continuous fun y : Rd d => ENNReal.ofReal (D.1 (y, c)) := fun c =>
    hc.comp (continuous_id.prodMk continuous_const)
  have hc2 : ∀ x : Rd d, Continuous fun y : Rd d => ENNReal.ofReal (D.1 (x, y)) := fun x =>
    hc.comp (continuous_const.prodMk continuous_id)
  rw [coverNum_eq_coverCount]
  refine coverCount_le_iff_cond (isCompact_exhaust univ) (exhaust_mono univ) (exhaust_subset univ)
    (fun c _ => exhaust_mem_nhds isOpen_univ (mem_univ c)) hAT₀
    (fun c _ x _ => (hc1 c).lowerSemicontinuous.lowerSemicontinuousWithinAt _ _)
    (fun x _ c _ => (hc2 x).lowerSemicontinuous.lowerSemicontinuousWithinAt _ _)
    (fun x _ c _ c' _ => (ENNReal.ofReal_le_ofReal (D.apply_triangle x c c')).trans ENNReal.ofReal_add_le)
    (fun c _ => ?_) _ k
  have h := ((hc2 c).tendsto c).mono_left (nhdsWithin_le_nhds (s := univ))
  rwa [D.apply_self, ENNReal.ofReal_zero] at h

theorem measurable_ofReal_apply (x y : Rd d) : Measurable fun D : ContMetric d => ENNReal.ofReal (D.1 (x, y)) :=
  ENNReal.measurable_ofReal.comp ((ContinuousMap.measurable_eval (x, y)).comp measurable_subtype_coe)

/-- **Lemma 4.1 (b), ambient counts**: `(D, ε) ↦ N_ε(A; D)` is Borel, for every set `A` (every continuous metric). -/
theorem measurable_coverNum (A : Set (Rd d)) : Measurable fun p : ContMetric d × ℝ => coverNum p.1 p.2 A := by
  have hcond : ∀ k, MeasurableSet {p : ContMetric d × ℝ | coverCond (exhaust univ) (cdense A) (A = ∅) (· ∈ A)
      (fun x c => ENNReal.ofReal (p.1.1 (x, c))) (ENNReal.ofReal p.2) k} := fun k =>
    measurableSet_coverCond (E := fun _ => A = ∅) (A := fun x _ => x ∈ A)
      (ρ := fun (p : ContMetric d × ℝ) x c => ENNReal.ofReal (p.1.1 (x, c)))
      (e := fun (p : ContMetric d × ℝ) => ENNReal.ofReal p.2)
      (exhaust univ) (countable_cdense A) (MeasurableSet.const _)
      (fun x _ => MeasurableSet.const _) (fun x y => (measurable_ofReal_apply x y).comp measurable_fst)
      (ENNReal.measurable_ofReal.comp measurable_snd) k
  have heq : (fun p : ContMetric d × ℝ => coverNum p.1 p.2 A) = borelCount fun k p =>
      coverCond (exhaust univ) (cdense A) (A = ∅) (· ∈ A) (fun x c => ENNReal.ofReal (p.1.1 (x, c)))
        (ENNReal.ofReal p.2) k :=
    funext fun p => eq_borelCount fun k => coverNum_le_iff_cond p.1 p.2 (subset_closure_cdense_inter A) k
  rw [heq]
  exact measurable_borelCount hcond


/-! ## Free-core counts (Lemma 4.1 (c)) -/

theorem infEDist_pt_image (D : ContMetric d) (x : Rd d) (S : Set (Rd d)) :
    Metric.infEDist (D.pt x) (D.pt '' S) = ⨅ y : S, ENNReal.ofReal (D.1 (x, y)) := by
  rw [Metric.infEDist, iInf_image, iInf_subtype']
  simp only [ContMetric.edist_pt]

/-- `D ↦ D(x, S)` is Borel. -/
theorem measurable_infEDist_pt (x : Rd d) (S : Set (Rd d)) :
    Measurable fun D : ContMetric d => Metric.infEDist (D.pt x) (D.pt '' S) := by
  simp_rw [infEDist_pt_image]
  have h := measurable_iInf_of_upperSemicontinuous (ι := S) (δ := ContMetric d)
    (f := fun (y : S) (D : ContMetric d) => ENNReal.ofReal (D.1 (x, y)))
    (fun y => measurable_ofReal_apply x y) fun D =>
      ((continuous_ofReal_apply D).comp (continuous_const.prodMk continuous_subtype_val)).upperSemicontinuous
  convert h using 1
  funext D
  rw [iInf_apply]

theorem measurableSet_mem_freeCore (C : Set (Rd d)) (x : Rd d) :
    MeasurableSet {p : ContMetric d × ℝ | x ∈ freeCore p.1 p.2 C} := by
  have : {p : ContMetric d × ℝ | x ∈ freeCore p.1 p.2 C} = {_p | x ∈ C} ∩
      {p : ContMetric d × ℝ | ENNReal.ofReal p.2 < Metric.infEDist (p.1.pt x) (p.1.pt '' frontier C)} := rfl
  rw [this]
  exact (MeasurableSet.const _).inter (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
    ((measurable_infEDist_pt x _).comp measurable_fst))

/-- The free-core count as a countable condition (candidate points: the dense sequence). -/
theorem freeCoreNum_le_iff_cond (D : ContMetric d) (ε : ℝ) (C : Set (Rd d)) (k : ℕ) :
    freeCoreNum D ε C ≤ k ↔ coverCond (exhaust univ) (range (dseq d)) (∀ m, dseq d m ∉ freeCore D ε C)
      (· ∈ freeCore D ε C) (fun x c => ENNReal.ofReal (D.1 (x, c))) (ENNReal.ofReal ε) k := by
  have hopen := isOpen_freeCore D ε C
  have hdense : freeCore D ε C ⊆ closure (range (dseq d) ∩ freeCore D ε C) := by
    rw [inter_comm]; exact denseRange_dseq.open_subset_closure_inter hopen
  rw [freeCoreNum, coverNum_le_iff_cond D ε hdense k]
  have hE : freeCore D ε C = ∅ ↔ ∀ m, dseq d m ∉ freeCore D ε C := by
    constructor
    · intro h m hm
      rw [h] at hm
      exact hm
    · intro h
      by_contra hne
      obtain ⟨m, hm⟩ := denseRange_dseq.exists_mem_open hopen (nonempty_iff_ne_empty.2 hne)
      exact h m hm
  unfold coverCond
  rw [hE]

/-- **Lemma 4.1 (c)**: `(D, ε) ↦ F_ε(C; D)` (free-core counts) is Borel, for every set `C`. -/
theorem measurable_freeCoreNum (C : Set (Rd d)) :
    Measurable fun p : ContMetric d × ℝ => freeCoreNum p.1 p.2 C := by
  have hcond : ∀ k, MeasurableSet {p : ContMetric d × ℝ | coverCond (exhaust univ) (range (dseq d))
      (∀ m, dseq d m ∉ freeCore p.1 p.2 C) (· ∈ freeCore p.1 p.2 C)
      (fun x c => ENNReal.ofReal (p.1.1 (x, c))) (ENNReal.ofReal p.2) k} := fun k =>
    measurableSet_coverCond (E := fun (p : ContMetric d × ℝ) => ∀ m, dseq d m ∉ freeCore p.1 p.2 C)
      (A := fun x (p : ContMetric d × ℝ) => x ∈ freeCore p.1 p.2 C)
      (ρ := fun (p : ContMetric d × ℝ) x c => ENNReal.ofReal (p.1.1 (x, c)))
      (e := fun (p : ContMetric d × ℝ) => ENNReal.ofReal p.2)
      (exhaust univ) (countable_range _)
      (by
        have : {p : ContMetric d × ℝ | ∀ m, dseq d m ∉ freeCore p.1 p.2 C} =
            ⋂ m, {p : ContMetric d × ℝ | dseq d m ∈ freeCore p.1 p.2 C}ᶜ := by
          ext p; simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
        rw [this]
        exact MeasurableSet.iInter fun m => (measurableSet_mem_freeCore C _).compl)
      (fun x _ => measurableSet_mem_freeCore C x)
      (fun x y => (measurable_ofReal_apply x y).comp measurable_fst)
      (ENNReal.measurable_ofReal.comp measurable_snd) k
  have heq : (fun p : ContMetric d × ℝ => freeCoreNum p.1 p.2 C) = borelCount fun k (p : ContMetric d × ℝ) =>
      coverCond (exhaust univ) (range (dseq d)) (∀ m, dseq d m ∉ freeCore p.1 p.2 C) (· ∈ freeCore p.1 p.2 C)
        (fun x c => ENNReal.ofReal (p.1.1 (x, c))) (ENNReal.ofReal p.2) k :=
    funext fun p => eq_borelCount fun k => freeCoreNum_le_iff_cond p.1 p.2 C k
  rw [heq]
  exact measurable_borelCount hcond

/-! ## Internal counts (Lemma 4.1 (b)) -/

/-- The internal count as a countable condition (length metrics, `U` open, `C ⊆ U`). -/
theorem internalCoverNum_le_iff_cond (D : ContMetric d) (hD : D.IsLength) {U C : Set (Rd d)} (hU : IsOpen U)
    (hCU : C ⊆ U) (ε : ℝ) (k : ℕ) :
    internalCoverNum D U ε C ≤ k ↔
      coverCond (exhaust U) (cdense C) (C = ∅) (· ∈ C) (D.internal U) (ENNReal.ofReal ε) k := by
  have hc := D.continuousOn_internal hD hU
  rw [internalCoverNum_eq_coverCount]
  refine coverCount_le_iff_cond (isCompact_exhaust U) (exhaust_mono U) (exhaust_subset U)
    (fun c hc => exhaust_mem_nhds hU hc) (subset_closure_cdense_inter C) ?_ ?_ ?_ ?_ _ k
  · intro c hcU x hx
    have h : ContinuousOn (fun y => D.internal U y c) C :=
      hc.comp (continuousOn_id.prodMk continuousOn_const) fun y hy => ⟨hCU hy, hcU⟩
    exact (h x hx).lowerSemicontinuousWithinAt
  · intro x hx c hcU
    have h : ContinuousOn (fun y => D.internal U x y) U :=
      hc.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hCU hx.2, hy⟩
    exact (h c hcU).lowerSemicontinuousWithinAt
  · intro x _ c _ c' _
    exact D.internal_triangle U x c c'
  · intro c hcU
    have h : ContinuousOn (fun y => D.internal U c y) U :=
      hc.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hcU, hy⟩
    have h' := h c hcU
    rw [ContinuousWithinAt, D.internal_self hcU] at h'
    exact h'

/-- **The Borel version of `N_ε(C; D^U)`**: the countable condition with the internal distance replaced by
HigherDimLQGMetric's chain formula `ContMetric.chainInf` (Borel in the metric, equal to `D^U` on length metrics). -/
def internalCoverNumB (U C : Set (Rd d)) (p : ContMetric d × ℝ) : ℕ∞ :=
  borelCount (fun k (p : ContMetric d × ℝ) => coverCond (exhaust U) (cdense C) (C = ∅) (· ∈ C)
    (p.1.chainInf U) (ENNReal.ofReal p.2) k) p

theorem measurable_internalCoverNumB (U C : Set (Rd d)) : Measurable (internalCoverNumB (d := d) U C) := by
  refine measurable_borelCount fun k => ?_
  exact measurableSet_coverCond (E := fun _ => C = ∅) (A := fun x _ => x ∈ C)
    (ρ := fun (p : ContMetric d × ℝ) x y => p.1.chainInf U x y)
    (e := fun (p : ContMetric d × ℝ) => ENNReal.ofReal p.2)
    (exhaust U) (countable_cdense C) (MeasurableSet.const _) (fun x _ => MeasurableSet.const _)
    (fun x y => (ContMetric.measurable_chainInf U).comp
      (f := fun p : ContMetric d × ℝ => (p.1, x, y)) (measurable_fst.prodMk measurable_const))
    (ENNReal.measurable_ofReal.comp measurable_snd) k

/-- **Lemma 4.1 (b), internal counts**: on length metrics, `N_ε(C; D^U)` is the Borel function
`internalCoverNumB U C` of `(D, ε)` (`U` open, `C ⊆ U` arbitrary). -/
theorem internalCoverNum_eq_B (D : ContMetric d) (hD : D.IsLength) {U C : Set (Rd d)} (hU : IsOpen U)
    (hCU : C ⊆ U) (ε : ℝ) : internalCoverNum D U ε C = internalCoverNumB U C (D, ε) := by
  refine eq_borelCount fun k => ?_
  rw [internalCoverNum_le_iff_cond D hD hU hCU ε k]
  have h : (D, ε).1.chainInf U = D.internal U :=
    funext₂ fun x y => (D.internal_eq_chainInf hD hU x y).symm
  simp only [h]

theorem exists_measurable_internalCoverNum {U C : Set (Rd d)} (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ F : ContMetric d × ℝ → ℕ∞, Measurable F ∧
      ∀ D : ContMetric d, D.IsLength → ∀ ε : ℝ, internalCoverNum D U ε C = F (D, ε) :=
  ⟨internalCoverNumB U C, measurable_internalCoverNumB U C, fun D hD ε => internalCoverNum_eq_B D hD hU hCU ε⟩

end MinkowskiContent.Coarse
