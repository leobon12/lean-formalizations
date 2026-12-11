import PositiveQMetric.S11.CompactPaths
import LQGMetric.Metric.Geodesic
import LQGMetric.Metric.InternalOps

/-!
# Geodesics from their original prelimit paths

SV-11.14, Proposition 12.7, paper p. 44, text lines 2332–2352.
The prelimit paths retained here are constructed from endpoint recovery and the
actual prelimit length-space property; no later path-recovery theorem is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology unitInterval
open scoped NNReal ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

/-- The actual length-metric property supplies a finite near-minimizer, with
its constant-speed parametrization, for every finite-distance pair. -/
theorem ExtMetric.exists_lipschitz_near_minimizer {X : Type*} (D : ExtMetric X)
    (hD : D.IsLength) (x y : X) (hxy : D (x, y) < ∞)
    {η : ℝ} (hη : 0 < η) :
    ∃ γ : Path (D.pt x) (D.pt y),
      pathLength γ < D (x, y) + ENNReal.ofReal η ∧
      LipschitzWith (pathLength γ).toNNReal γ := by
  have hlt : internalEDist univ (D.pt x) (D.pt y) <
      D (x, y) + ENNReal.ofReal η := by
    rw [hD x y]
    exact ENNReal.lt_add_right (ne_of_lt hxy)
      (ne_of_gt (ENNReal.ofReal_pos.mpr hη))
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp hlt
  have hfin : pathLength γ.val ≠ ∞ := ne_of_lt (hγ.trans
    (ENNReal.add_lt_top.mpr ⟨hxy, ENNReal.ofReal_lt_top⟩))
  obtain ⟨δ, hδlen, _, hδlip⟩ := exists_lipschitz_path γ.val hfin
  refine ⟨δ, hδlen.trans_lt hγ, ?_⟩
  simpa only [hδlen] using hδlip

/-- Endpoint recovery and the smooth prelimit length structure produce the
original constant-speed near-minimizers used in SV-11.14 and later SV-11.16. -/
theorem exists_original_prelimit_near_minimizers
    {X : Type*} [TopologicalSpace X] (D : ExtMetric X) (Dn : ℕ → ExtMetric X)
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hLen : ∀ n, (Dn n).IsLength) (hfinite : ∀ n x y, Dn n (x, y) < ∞)
    (x y : X) :
    ∃ (xn yn : ℕ → X)
      (γ : ∀ n, Path ((Dn n).pt (xn n)) ((Dn n).pt (yn n))),
      Tendsto xn atTop (𝓝 x) ∧ Tendsto yn atTop (𝓝 y) ∧
      Tendsto (fun n => pathLength (γ n)) atTop (𝓝 (D (x, y))) ∧
      (∀ n, pathLength (γ n) < Dn n (xn n, yn n) + ENNReal.ofReal (1 / (n + 1 : ℝ))) ∧
      ∀ n, LipschitzWith (pathLength (γ n)).toNNReal (γ n) := by
  obtain ⟨p, hp, hdist⟩ := hD.2 (x, y)
  have hdist' : Tendsto (fun n => Dn n (p n)) atTop (𝓝 (D (x, y))) := by
    have ht := EReal.continuous_toENNReal.continuousAt.tendsto.comp hdist
    simpa only [Function.comp_def, EReal.toENNReal_coe] using ht
  choose γ hγ hγlip using fun n => (Dn n).exists_lipschitz_near_minimizer
    (hLen n) (p n).1 (p n).2 (hfinite n _ _)
    (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))
  have herr : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n => pathLength (γ n)) atTop (𝓝 (D (x, y))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hdist'
      (by simpa only [add_zero] using hdist'.add herr)
      (fun n => edist_le_pathLength (γ n)) (fun n => (hγ n).le)
  exact ⟨fun n => (p n).1, fun n => (p n).2, γ,
    continuous_fst.continuousAt.tendsto.comp hp,
    continuous_snd.continuousAt.tendsto.comp hp, hlim, hγ, hγlip⟩

/-- A path whose Lipschitz constant equals its endpoint distance is an
exact constant-speed geodesic. This is the triangle-inequality saturation
argument at the end of SV-11.14. -/
theorem edist_eq_mul_of_lipschitz_path
    {Y : Type*} [PseudoEMetricSpace Y] {x y : Y} (γ : Path x y)
    (hfin : edist x y < ∞)
    (hlip : LipschitzWith (edist x y).toNNReal γ) :
    ∀ s t : I, edist (γ s) (γ t) = edist x y * edist s t := by
  let L : ℝ := (edist x y).toReal
  have hf (s t : I) : edist (γ s) (γ t) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top s t))
      (hlip s t)
  have hbound (s t : I) : (edist (γ s) (γ t)).toReal ≤ L * dist s t := by
    have hr := (ENNReal.toReal_le_toReal (hf s t)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top s t))).mpr (hlip s t)
    rw [ENNReal.toReal_mul] at hr
    change (edist (γ s) (γ t)).toReal ≤ L * (edist s t).toReal at hr
    simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hr
  have hordered : ∀ s t : I, s ≤ t →
      edist (γ s) (γ t) = ENNReal.ofReal (L * ((t : ℝ) - s)) := by
    intro s t hst
    have h0s := hbound 0 s
    have ht1 := hbound t 1
    have hstbound := hbound s t
    have htime0 : dist (0 : I) s = (s : ℝ) := by
      change dist (0 : ℝ) (s : ℝ) = _
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg s.property.1]
    have htime1 : dist t (1 : I) = 1 - (t : ℝ) := by
      change dist (t : ℝ) 1 = _
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr t.property.2), neg_sub]
    have htimest : dist s t = (t : ℝ) - s := by
      change dist (s : ℝ) (t : ℝ) = _
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ (t : ℝ) from hst)), neg_sub]
    rw [htime0] at h0s
    rw [htime1] at ht1
    rw [htimest] at hstbound
    have htri : edist (γ 0) (γ 1) ≤
        edist (γ 0) (γ s) + edist (γ s) (γ t) + edist (γ t) (γ 1) := by
      exact (edist_triangle (γ 0) (γ t) (γ 1)).trans
        (add_le_add (edist_triangle (γ 0) (γ s) (γ t)) le_rfl)
    have htrir := (ENNReal.toReal_le_toReal (hf 0 1)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hf 0 s, hf s t⟩, hf t 1⟩)).mpr htri
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf 0 s, hf s t⟩) (hf t 1),
      ENNReal.toReal_add (hf 0 s) (hf s t), γ.source, γ.target] at htrir
    rw [γ.source] at h0s
    rw [γ.target] at ht1
    have heq : (edist (γ s) (γ t)).toReal = L * ((t : ℝ) - s) := by
      dsimp [L] at h0s ht1 hstbound ⊢
      linarith
    exact (ENNReal.ofReal_toReal (hf s t)).symm.trans (congrArg ENNReal.ofReal heq)
  intro s t
  rcases le_total s t with hst | hts
  · rw [hordered s t hst, edist_dist]
    have hreal : dist s t = (t : ℝ) - s := by
      change dist (s : ℝ) (t : ℝ) = _
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ (t : ℝ) from hst)), neg_sub]
    rw [hreal]
    have heq := ENNReal.ofReal_mul (p := L) (q := (t : ℝ) - s) ENNReal.toReal_nonneg
    rw [ENNReal.ofReal_toReal (ne_of_lt hfin)] at heq
    exact heq
  · rw [edist_comm (γ s), edist_comm s, hordered t s hts, edist_dist]
    have hreal : dist t s = (s : ℝ) - t := by
      change dist (t : ℝ) (s : ℝ) = _
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (show (t : ℝ) ≤ (s : ℝ) from hts)), neg_sub]
    rw [hreal]
    have heq := ENNReal.ofReal_mul (p := L) (q := (s : ℝ) - t) ENNReal.toReal_nonneg
    rw [ENNReal.ofReal_toReal (ne_of_lt hfin)] at heq
    exact heq

/-- The scalar retained-barrier passage in SV-11.12. The path-crossing
inequality is the geometric trimming predecessor; retained crossings tending
to infinity then confine every bounded-length late prelimit path at once. -/
theorem eventual_prelimit_confinement_of_retained_crossings
    {X : Type*} [TopologicalSpace X] (Dn : ℕ → ExtMetric X)
    (inner outer : ℕ → Set X) (houter : ∀ j, IsCompact (closure (outer j)))
    (hexhaust : ∀ K : Set X, IsCompact K → ∀ᶠ j in atTop, K ⊆ inner j)
    (crossing_n : ℕ → ℕ → ℝ≥0∞) (crossing : ℕ → ℝ≥0∞)
    (hcrossing : ∀ j, Tendsto (fun n => crossing_n n j) atTop (𝓝 (crossing j)))
    (hlarge : Tendsto crossing atTop (𝓝 ∞))
    (hcross : ∀ n j (x y : X)
      (γ : Path ((Dn n).pt x) ((Dn n).pt y)), x ∈ inner j →
        (∃ t, (Dn n).val (γ t) ∉ outer j) → crossing_n n j ≤ pathLength γ)
    (K₀ : Set X) (hK₀ : IsCompact K₀) (L : ℝ≥0∞) (hL : L < ∞) :
    ∃ K : Set X, IsCompact K ∧ ∀ᶠ n in atTop,
      ∀ (x y : X) (γ : Path ((Dn n).pt x) ((Dn n).pt y)),
        x ∈ K₀ → pathLength γ ≤ L → ∀ t, (Dn n).val (γ t) ∈ K := by
  obtain ⟨j, hKj, hLj⟩ := ((hexhaust K₀ hK₀).and
    (hlarge.eventually (lt_mem_nhds hL))).exists
  refine ⟨closure (outer j), houter j, ?_⟩
  filter_upwards [(hcrossing j).eventually (lt_mem_nhds hLj)] with n hn
  intro x y γ hx hγ t
  by_contra ht
  have hout : (Dn n).val (γ t) ∉ outer j :=
    fun h => ht (subset_closure h)
  exact (not_lt_of_ge hγ) (hn.trans_le (hcross n j x y γ (hKj hx) ⟨t, hout⟩))

/-- SV-11.14's geometric passage from the exact SV-11.12 confinement
predecessor. The output retains the original prelimit near-minimizers, their
endpoint recoveries, and the subsequence realizing the limiting geodesic. -/
theorem exists_geodesic_with_prelimit_of_confinement
    {X : Type*} [MetricSpace X] (D : LSCMetric X) (Dn : ℕ → ExtMetric X)
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hLen : ∀ n, (Dn n).IsLength) (hfinite : ∀ n x y, Dn n (x, y) < ∞)
    (hambient : ∀ n, Continuous (Dn n).val)
    (hconfine : ∀ (K₀ : Set X), IsCompact K₀ → ∀ (L : ℝ≥0∞), L < ∞ →
      ∃ K : Set X, IsCompact K ∧ ∀ᶠ n in atTop,
        ∀ (x y : X) (γ : Path ((Dn n).pt x) ((Dn n).pt y)),
          x ∈ K₀ → pathLength γ ≤ L → ∀ t, (Dn n).val (γ t) ∈ K)
    (x y : X) (hxy : D (x, y) < ∞) :
    ∃ (xn yn : ℕ → X)
      (γ : ∀ n, Path ((Dn n).pt (xn n)) ((Dn n).pt (yn n)))
      (φ : ℕ → ℕ) (δ : Path (D.toExtMetric.pt x) (D.toExtMetric.pt y)),
      StrictMono φ ∧ Tendsto xn atTop (𝓝 x) ∧ Tendsto yn atTop (𝓝 y) ∧
      Tendsto (fun n => pathLength (γ n)) atTop (𝓝 (D (x, y))) ∧
      TendstoUniformly (fun n t => (Dn (φ n)).val (γ (φ n) t))
        (fun t => D.toExtMetric.val (δ t)) atTop ∧
      Continuous (D.toExtMetric.val ∘ δ) ∧
      (∀ s t, D (D.toExtMetric.val (δ s), D.toExtMetric.val (δ t)) =
        D (x, y) * edist s t) ∧
      pathLength δ = D (x, y) ∧
      (∀ n, pathLength (γ n) < Dn n (xn n, yn n) + ENNReal.ofReal (1 / (n + 1 : ℝ))) ∧
      ∀ n, LipschitzWith (pathLength (γ n)).toNNReal (γ n) := by
  obtain ⟨xn, yn, γ, hxn, hyn, hlength, hnear, hγlip⟩ :=
    exists_original_prelimit_near_minimizers D.toExtMetric Dn hD hLen hfinite x y
  have hγfin (n : ℕ) : pathLength (γ n) ≠ ∞ := ne_of_lt
    ((hnear n).trans (ENNReal.add_lt_top.mpr ⟨hfinite n _ _, ENNReal.ofReal_lt_top⟩))
  have hreal : Tendsto (fun n => (pathLength (γ n)).toReal) atTop
      (𝓝 (D (x, y)).toReal) := (ENNReal.tendsto_toReal (ne_of_lt hxy)).comp hlength
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto _ hreal).subset_closedBall 0
  have hbound (n : ℕ) : (pathLength (γ n)).toReal ≤ R := by
    have hn : dist (pathLength (γ n)).toReal 0 ≤ R := hR (mem_range_self n)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using hn
  have hRnonneg : 0 ≤ R := ENNReal.toReal_nonneg.trans (hbound 0)
  let M : ℝ≥0 := ⟨R, hRnonneg⟩
  have hγbound (n : ℕ) : pathLength (γ n) ≤ (M : ℝ≥0∞) := by
    have hm := ENNReal.ofReal_le_ofReal (hbound n)
    calc
      pathLength (γ n) ≤ ENNReal.ofReal R := by
        simpa only [ENNReal.ofReal_toReal (hγfin n)] using hm
      _ = (M : ℝ≥0∞) := by
        change ENNReal.ofReal (M : ℝ) = (M : ℝ≥0∞)
        exact ENNReal.ofReal_coe_nnreal
  obtain ⟨K, hK, hevent⟩ := hconfine (insert x (range xn)) hxn.isCompact_insert_range
    (M : ℝ≥0∞) ENNReal.coe_lt_top
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  let P : ℕ → C(I, X) := fun n =>
    ⟨fun t => (Dn n).val (γ n t), (hambient n).comp (γ n).continuous⟩
  have hshift : StrictMono (fun n : ℕ => n + N) := fun i j hij => Nat.add_lt_add_right hij N
  have hPK : ∀ n s, P (n + N) s ∈ K := fun n s =>
    hN (n + N) (by omega) _ _ (γ (n + N))
      (mem_insert_of_mem _ (mem_range_self _)) (hγbound _) s
  have hspeed : ∀ n s t, Dn (n + N) (P (n + N) s, P (n + N) t) ≤
      ENNReal.ofReal (M * dist s t) := by
    intro n s t
    have hC : (pathLength (γ (n + N))).toNNReal ≤ M := by
      exact_mod_cast hbound (n + N)
    have hs := (hγlip (n + N)).weaken hC s t
    have heq : ENNReal.ofReal ((M : ℝ) * dist s t) = (M : ℝ≥0∞) * edist s t := by
      simpa only [edist_dist, ENNReal.ofReal_coe_nnreal] using
        (ENNReal.ofReal_mul (p := (M : ℝ)) (q := dist s t) M.property)
    exact hs.trans_eq heq.symm
  obtain ⟨ψ, hψ, Q, hunif, hQK, hQlower⟩ := compact_prelimit_path_subsequence D
    (fun n => Dn (n + N)) (hD.comp_strictMono hshift) hK
    (fun n => P (n + N)) M hPK hspeed
  let φ : ℕ → ℕ := fun n => ψ n + N
  have hφ : StrictMono φ := hshift.comp hψ
  have hQ0 : Q 0 = x := by
    have hh := hunif.tendsto_at 0
    have hx := hxn.comp hφ.tendsto_atTop
    have hsource : (fun n => P (φ n) 0) = (fun n => xn (φ n)) := by
      funext n
      exact congrArg (Dn (φ n)).val (γ (φ n)).source
    rw [hsource] at hh
    exact tendsto_nhds_unique hh hx
  have hQ1 : Q 1 = y := by
    have hh := hunif.tendsto_at 1
    have hy := hyn.comp hφ.tendsto_atTop
    have htarget : (fun n => P (φ n) 1) = (fun n => yn (φ n)) := by
      funext n
      exact congrArg (Dn (φ n)).val (γ (φ n)).target
    rw [htarget] at hh
    exact tendsto_nhds_unique hh hy
  have hQlip : LipschitzWith (D (x, y)).toNNReal
      (fun t => D.toExtMetric.pt (Q t)) := by
    intro s t
    have hupper (n : ℕ) : Dn (φ n) (P (φ n) s, P (φ n) t) ≤
        ENNReal.ofReal ((pathLength (γ (φ n))).toReal * dist s t) := by
      have heq : ENNReal.ofReal ((pathLength (γ (φ n))).toReal * dist s t) =
          ((pathLength (γ (φ n))).toNNReal : ℝ≥0∞) * edist s t := by
        simpa only [edist_dist, ENNReal.toReal, ENNReal.ofReal_coe_nnreal] using
          (ENNReal.ofReal_mul (p := (pathLength (γ (φ n))).toReal)
            (q := dist s t) ENNReal.toReal_nonneg)
      exact (hγlip (φ n) s t).trans_eq heq.symm
    have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hreal.comp hφ.tendsto_atTop).mul_const (dist s t))
    have hupp := (Filter.liminf_le_liminf (Eventually.of_forall hupper)).trans_eq hlim.liminf_eq
    have heq : ENNReal.ofReal ((D (x, y)).toReal * dist s t) =
        ((D (x, y)).toNNReal : ℝ≥0∞) * edist s t := by
      simpa only [edist_dist, ENNReal.toReal, ENNReal.ofReal_coe_nnreal] using
        (ENNReal.ofReal_mul (p := (D (x, y)).toReal) (q := dist s t) ENNReal.toReal_nonneg)
    exact ((hQlower s t).1.trans hupp).trans_eq heq
  let δ : Path (D.toExtMetric.pt x) (D.toExtMetric.pt y) :=
    { toFun := fun t => D.toExtMetric.pt (Q t)
      continuous_toFun := hQlip.continuous
      source' := congrArg D.toExtMetric.pt hQ0
      target' := congrArg D.toExtMetric.pt hQ1 }
  have hδlength : pathLength δ = D (x, y) := by
    apply le_antisymm _ (edist_le_pathLength δ)
    have hl := length_le_liminf_of_epigraph D.toExtMetric (fun n => Dn (φ n))
      (hD.comp_strictMono hφ)
      (P := fun t => D.toExtMetric.val (δ.extend t))
      (Pn := fun n t => (Dn (φ n)).val ((γ (φ n)).extend t))
      (a := 0) (b := 1) (by
        intro t ht
        have hp := hunif.tendsto_at (⟨t, ht⟩ : I)
        have hδt : D.toExtMetric.val (δ.extend t) = Q (⟨t, ht⟩ : I) := by
          rw [Path.extend_apply δ ht]
          rfl
        rw [hδt]
        apply hp.congr'
        exact Eventually.of_forall fun n =>
          congrArg (Dn (φ n)).val (Path.extend_apply (γ (φ n)) ht).symm)
    change pathLength δ ≤ liminf (fun n => pathLength (γ (φ n))) atTop at hl
    exact hl.trans_eq (hlength.comp hφ.tendsto_atTop).liminf_eq
  refine ⟨xn, yn, γ, φ, δ, hφ, hxn, hyn, hlength, hunif, Q.continuous, ?_, hδlength, hnear, hγlip⟩
  exact edist_eq_mul_of_lipschitz_path δ hxy hQlip

/-- The global internal-distance identity includes infinite pairs: only
finite pairs require an actual geodesic. This is the final clause of SV-11.14. -/
theorem ExtMetric.isLength_of_finite_geodesics {X : Type*} (D : ExtMetric X)
    (hgeo : ∀ x y : X, D (x, y) < ∞ →
      ∃ γ : Path (D.pt x) (D.pt y), pathLength γ = D (x, y)) : D.IsLength := by
  intro x y
  apply le_antisymm _ (edist_le_internalEDist univ (D.pt x) (D.pt y))
  by_cases hfin : D (x, y) < ∞
  · obtain ⟨γ, hγ⟩ := hgeo x y hfin
    exact (internalEDist_le_pathLength γ (fun _ => mem_univ _)).trans hγ.le
  · exact le_top.trans (le_of_not_gt hfin)

/-- SV-11.15's bounded-ball passage from the retained large crossings.
Recovery endpoints are used only for the tested pair; the chosen outer compact
set depends on the center and radius, so the conclusion is uniform in the ball. -/
theorem LSCMetric.metric_ball_euclidean_bounded_of_retained_crossings
    {X : Type*} [MetricSpace X] (D : LSCMetric X) (Dn : ℕ → ExtMetric X)
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hLen : ∀ n, (Dn n).IsLength) (hfinite : ∀ n x y, Dn n (x, y) < ∞)
    (inner outer : ℕ → Set X) (hinner : ∀ j, IsOpen (inner j))
    (houter : ∀ j, IsCompact (closure (outer j)))
    (hexhaust : ∀ x : X, ∀ᶠ j in atTop, x ∈ inner j)
    (crossing_n : ℕ → ℕ → ℝ≥0∞) (crossing : ℕ → ℝ≥0∞)
    (hcrossing : ∀ j, Tendsto (fun n => crossing_n n j) atTop (𝓝 (crossing j)))
    (hlarge : Tendsto crossing atTop (𝓝 ∞))
    (hcross : ∀ n j (x y : X)
      (γ : Path ((Dn n).pt x) ((Dn n).pt y)), x ∈ inner j →
        (∃ t, (Dn n).val (γ t) ∉ outer j) → crossing_n n j ≤ pathLength γ)
    (x : X) (R : ℝ≥0∞) (hR : R < ∞) :
    Bornology.IsBounded {y : X | D (x, y) ≤ R} := by
  obtain ⟨j, hxj, hRj⟩ := ((hexhaust x).and
    (hlarge.eventually (lt_mem_nhds hR))).exists
  apply (houter j).isBounded.subset
  intro y hy
  by_contra hyK
  obtain ⟨xn, yn, γ, hxn, hyn, hlength, _, _⟩ :=
    exists_original_prelimit_near_minimizers D.toExtMetric Dn hD hLen hfinite x y
  have hstart : ∀ᶠ n in atTop, xn n ∈ inner j :=
    hxn.eventually ((hinner j).mem_nhds hxj)
  have hend : ∀ᶠ n in atTop, yn n ∉ closure (outer j) :=
    hyn.eventually (isClosed_closure.isOpen_compl.mem_nhds hyK)
  have hineq : ∀ᶠ n in atTop, crossing_n n j ≤ pathLength (γ n) := by
    filter_upwards [hstart, hend] with n hn hm
    apply hcross n j _ _ (γ n) hn
    refine ⟨1, ?_⟩
    rw [(γ n).target]
    exact fun h => hm (subset_closure h)
  have hlimit : crossing j ≤ D (x, y) :=
    le_of_tendsto_of_tendsto (hcrossing j) hlength hineq
  exact (not_lt_of_ge hy) (hRj.trans_le hlimit)

end PositiveQMetric
