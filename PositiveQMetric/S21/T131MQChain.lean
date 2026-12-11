import PositiveQMetric.S21.T131MBridgeQ
import PositiveQMetric.S15.T13ACM

/-!
# R4a-CubField: field 2's consumer chain with cubical buffers (ruling Q38, QAUDIT-9 §F1.4 item 5)

Field 2 of recount 9 restated with cubical buffers is `T131MPrelimitCoreMomentsQ p` (`S21/T131MQ.lean`). This file
carries it to the two places where the proof of `sv01_21_frozen_theorem12_open9` consumes field 2, by copies of the
consumers with a `Q` suffix in which only the buffer changes (`cthickening δ` ↦ `cubThick δ`, and, for the recovery of
the limiting arms, `thickening δ` ↦ `cubThickOpen δ`):

* **Cubical neighbourhoods** (the simp lemmas of F1.4): `cubThick_cbox`, `cubThick_obox_compl_compl`,
  `self_subset_cubThick`, `cubThick_subset_cthickening`, `cthickening_subset_cubThick` (for CLOSED sets — false in
  general), and for the limit lemma `isOpen_cubThickOpen`, `self_subset_cubThickOpen`, `cubThickOpen_subset_cubThick`,
  `cubThick_mono`, `mem_cubThick_of_dist_le`. Compactness and closedness of cubical neighbourhoods are reused from
  R4b-CubBridge (`t131mbq_isCompact_cubThick`, `t131mbq_isClosed_cubThick`, `S21/T131MBridgeQ.lean`).
* **§12's limit passage with cubical buffers** `t131m_localCoreExcess_le_liminfQ`: the proof of
  `t131m_localCoreExcess_le_liminf` verbatim, with the open buffer `cubThickOpen` for path recovery, the closed buffer
  `cubThick` for prelimit codes and connections, and the shrinking step through `cubThick ⊆ cthickening (√d δ)`.
* **The prelimit section** (`t131mBufCoreOfCodeQ`, `t131m_bufCoreOfCodeQ_nullMeasurable`, `t131m_prelimitCoreQ_eq_code`,
  `t131m_prelimitCoreQ_aemeasurable`, `t131m_coreOfCode_le_liminfQ`) and **the buffer-free outputs**
  `t131m_limitPassageInput_of_prelimitQ : T131MPrelimitCoreMomentsQ p → T131MLimitPassageInput p`,
  `t131m_t21r4Input_of_prelimitQ`, `t131m_chainCoreMoments_canonical_of_prelimitQ`.
* **T13-ACM's annulus consumer** (`S15/T13ACM.lean`, field 2's second use, through `s09_annulusCoreMoments_holds`):
  `t13acmPrelimitCoreQ`, `T13ACMPrelimitAnnulusMomentsQ`, `t13acm_prelimitAnnulus_of_t131mQ`, `t13acm_limitPassageQ`,
  `t13acm_unitCoreMoments_unifQ`, `t13acm_annulusCoreMoments_of_leQ`, `t13acm_coreMomentsFieldQ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Pointwise

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces

attribute [local instance] epigraphBorel

section CubThick

variable {d : ℕ}

theorem t131mq_cubicalRadius_self (x : Space d) : cubicalRadius (x - x) = 0 := by
  unfold cubicalRadius
  have h : (fun i : Fin d => (x - x) i) = 0 := funext fun i => by simp
  rw [h, norm_zero]

theorem t131mq_abs_le_cubicalRadius (v : Space d) (i : Fin d) : |v i| ≤ cubicalRadius v := by
  have h := norm_le_pi_norm (fun j : Fin d => v j) i
  rwa [Real.norm_eq_abs] at h

/-- `K` lies in its closed cubical `δ`-neighbourhood (`δ ≥ 0`). -/
@[simp] theorem self_subset_cubThick {δ : ℝ} (hδ : 0 ≤ δ) (K : Set (Space d)) :
    K ⊆ cubThick δ K := fun x hx => ⟨x, hx, by rw [t131mq_cubicalRadius_self]; exact hδ⟩

/-- `K` lies in its open cubical `δ`-neighbourhood (`δ > 0`). -/
theorem self_subset_cubThickOpen {δ : ℝ} (hδ : 0 < δ) (K : Set (Space d)) :
    K ⊆ cubThickOpen δ K := fun x hx => ⟨x, hx, by rw [t131mq_cubicalRadius_self]; exact hδ⟩

theorem cubThickOpen_subset_cubThick (δ : ℝ) (K : Set (Space d)) :
    cubThickOpen δ K ⊆ cubThick δ K := fun _ ⟨y, hy, hxy⟩ => ⟨y, hy, hxy.le⟩

/-- The open cubical neighbourhood is open (a Minkowski sum with an open set). -/
theorem isOpen_cubThickOpen (δ : ℝ) (K : Set (Space d)) : IsOpen (cubThickOpen δ K) := by
  have heq : cubThickOpen δ K = K + {v : Space d | cubicalRadius v < δ} := by
    ext x
    simp only [cubThickOpen, mem_ofPred_eq, Set.mem_add]
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨y, hy, x - y, hxy, by abel⟩
    · rintro ⟨y, hy, v, hv, rfl⟩
      refine ⟨y, hy, ?_⟩
      have : y + v - y = v := by abel
      rwa [this]
  rw [heq]
  refine IsOpen.add_left ?_
  have hc : Continuous (fun v : Space d => cubicalRadius v) := by
    unfold cubicalRadius
    exact continuous_norm.comp (continuous_pi fun i => (EuclideanSpace.proj i).continuous)
  exact isOpen_lt hc continuous_const

theorem cubThick_mono {δ δ' : ℝ} (h : δ ≤ δ') (K : Set (Space d)) :
    cubThick δ K ⊆ cubThick δ' K := fun _ ⟨y, hy, hxy⟩ => ⟨y, hy, hxy.trans h⟩

theorem mem_cubThick_of_dist_le {δ : ℝ} {K : Set (Space d)} {x y : Space d} (hy : y ∈ K)
    (h : dist x y ≤ δ) : x ∈ cubThick δ K :=
  ⟨y, hy, (cubicalRadius_le_norm (x - y)).trans (by rwa [← dist_eq_norm])⟩

/-- The closed cubical neighbourhood lies in the Euclidean closed `√d δ`-neighbourhood. -/
@[simp] theorem cubThick_subset_cthickening (δ : ℝ) (K : Set (Space d)) :
    cubThick δ K ⊆ cthickening (Real.sqrt d * δ) K := by
  rintro x ⟨y, hy, hxy⟩
  refine mem_cthickening_of_dist_le x y _ K hy ?_
  rw [dist_eq_norm]
  exact (norm_le_sqrt_mul_cubicalRadius (x - y)).trans
    (mul_le_mul_of_nonneg_left hxy (Real.sqrt_nonneg _))

/-- The Euclidean open `δ`-neighbourhood lies in the open cubical one. -/
theorem thickening_subset_cubThickOpen (δ : ℝ) (K : Set (Space d)) :
    thickening δ K ⊆ cubThickOpen δ K := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
  exact ⟨y, hy, (cubicalRadius_le_norm (x - y)).trans_lt (by rwa [← dist_eq_norm])⟩

/-- The Euclidean closed `δ`-neighbourhood of a CLOSED set lies in the closed cubical one
(`δ ≥ 0`). Closedness is needed: for `K = {(1 + 1/n) e₁}` and `x = 0` the infimum distance `1` is
not attained. -/
@[simp] theorem cthickening_subset_cubThick {δ : ℝ} (hδ : 0 ≤ δ) {K : Set (Space d)}
    (hK : IsClosed K) : cthickening δ K ⊆ cubThick δ K := by
  rw [hK.cthickening_eq_biUnion_closedBall hδ]
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
  exact mem_cubThick_of_dist_le hy (mem_closedBall.mp hxy)

/-- **The cubical neighbourhood of a closed box is the enlarged box.** -/
@[simp] theorem cubThick_cbox {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 ≤ r) (c : Space d) :
    cubThick δ (HigherDimLFPP.DGZ.cbox c r) = HigherDimLFPP.DGZ.cbox c (r + δ) := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩ i
    have h1 := (t131mq_abs_le_cubicalRadius (x - y) i).trans hxy
    have h2 := hy i
    simp only [PiLp.sub_apply] at h1
    have h3 := abs_sub_le (x i) (y i) (c i)
    linarith
  · intro hx
    set y : Space d := WithLp.toLp 2 (fun i => c i + max (-r) (min r (x i - c i))) with hydef
    refine ⟨y, fun i => ?_, ?_⟩
    · have : y i - c i = max (-r) (min r (x i - c i)) := by
        rw [hydef]; simp
      rw [this, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    · rw [t131mbq_cubicalRadius_le_iff hδ]
      intro i
      have : (x - y) i = (x i - c i) - max (-r) (min r (x i - c i)) := by
        rw [hydef]; simp; ring
      rw [this]
      have hxi := abs_le.mp (hx i)
      rw [abs_le]
      constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

/-- **The complement of the cubical neighbourhood of the complement of an open box is the shrunk
open box.** -/
@[simp] theorem cubThick_obox_compl_compl {δ r : ℝ} (hδ : 0 ≤ δ) (c : Space d) :
    (cubThick δ (HigherDimLFPP.DGZ.obox c r)ᶜ)ᶜ = HigherDimLFPP.DGZ.obox c (r - δ) := by
  ext x
  rw [mem_compl_iff]
  constructor
  · intro hx i
    by_contra hi
    have hi : r - δ ≤ |x i - c i| := not_lt.mp hi
    apply hx
    set t : ℝ := if 0 ≤ x i - c i then δ else -δ with ht
    refine ⟨x + EuclideanSpace.single i t, ?_, ?_⟩
    · intro hmem
      have h := hmem i
      simp only [PiLp.add_apply, PiLp.single_apply, ite_true] at h
      rw [show x i + t - c i = (x i - c i) + t by ring] at h
      by_cases h0 : 0 ≤ x i - c i
      · have htv : t = δ := by rw [ht, if_pos h0]
        rw [htv, abs_of_nonneg (by linarith)] at h
        rw [abs_of_nonneg h0] at hi
        linarith
      · have h0' : x i - c i < 0 := not_le.mp h0
        have htv : t = -δ := by rw [ht, if_neg h0]
        rw [htv, abs_of_neg (by linarith)] at h
        rw [abs_of_neg h0'] at hi
        linarith
    · rw [t131mbq_cubicalRadius_le_iff hδ]
      intro k
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.single_apply]
      by_cases hk : k = i
      · subst hk
        rw [if_pos rfl, show x k - (x k + t) = -t by ring, abs_neg, ht]
        split_ifs <;> simp [abs_of_nonneg hδ]
      · rw [if_neg hk, add_zero, sub_self, abs_zero]; exact hδ
  · rintro hx ⟨y, hy, hxy⟩
    apply hy
    intro i
    have h1 := (t131mq_abs_le_cubicalRadius (x - y) i).trans hxy
    simp only [PiLp.sub_apply] at h1
    have h2 := hx i
    have h3 := abs_sub_le (y i) (x i) (c i)
    rw [abs_sub_comm] at h1
    linarith

end CubThick

section T131MQPhase2

open Metric LQGMetric.MetricGeometry

/-- **§12's limit passage for the intrinsic core, with shrinking CUBICAL buffers (deterministic)**
(`t131m_localCoreExcess_le_liminf` with `cubThick` for `cthickening`; recovery in `cubThickOpen`). If
`D_n → D` in the lower-semicontinuous sense, with Euclidean-continuous point maps and finite-path
recovery, then for every compact `K` the intrinsic core excess of `D` on `K` is at most
`liminf_j liminf_n` of the buffered prelimit cores. -/
theorem t131m_localCoreExcess_le_liminfQ {d : ℕ} (D : LSCMetric (Space d))
    (Dn : ℕ → ExtMetric (Space d))
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hval : ∀ n, Continuous (Dn n).val)
    (hrec : B_FinitePathRecoveryInput D.toExtMetric Dn)
    {K hole outer : Set (Space d)} (hK : IsCompact K) (ε : ℝ) :
    localCoreExcess (localRho D.toExtMetric K) K hole outer ε 1 ≤
      liminf (fun j => liminf (fun n => t131mBufCoreQ (Dn n) K hole outer ε j) atTop) atTop := by
  classical
  set Y : ℕ → ℕ → ℝ≥0∞ := fun j n => t131mBufCoreQ (Dn n) K hole outer ε j with hYdef
  set L : ℝ≥0∞ := liminf (fun j => liminf (fun n => Y j n) atTop) atTop with hLdef
  set ρK := localRho D.toExtMetric K with hρK
  refine iSup₂_le fun x hx => ?_
  obtain ⟨⟨P, Q⟩, M⟩ := x
  obtain ⟨hPa, hQa, hPl, hQl⟩ := hx
  change (codeSetDist ρK K P Q - ENNReal.ofReal ε * (codeLen ρK P + codeLen ρK Q)) /
    ENNReal.ofReal 1 ≤ L
  rw [ENNReal.ofReal_one, div_one, tsub_le_iff_right]
  rcases eq_or_ne L ⊤ with hLtop | hLtop
  · rw [hLtop, top_add]; exact le_top
  -- the limiting arms as curves
  set P' : ℝ → Space d := IccExtend zero_le_one P with hP'
  set Q' : ℝ → Space d := IccExtend zero_le_one Q with hQ'
  have hP'c : Continuous P' := P.continuous.Icc_extend'
  have hQ'c : Continuous Q' := Q.continuous.Icc_extend'
  have hspeed : ∀ (R : CurveCode d), IsLipCode ρK M R → ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      ρK (IccExtend zero_le_one R u) (IccExtend zero_le_one R v) ≤
        ENNReal.ofReal ((M : ℝ) * (v - u)) := by
    intro R hR u v hu huv hv
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu, huv.trans hv⟩
    have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hu.trans huv, hv⟩
    rw [IccExtend_of_mem zero_le_one R hu', IccExtend_of_mem zero_le_one R hv']
    have h := hR ⟨u, hu'⟩ ⟨v, hv'⟩
    have he : edist (⟨u, hu'⟩ : Icc (0 : ℝ) 1) ⟨v, hv'⟩ = ENNReal.ofReal (v - u) := by
      rw [Subtype.edist_eq, edist_dist, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (by linarith)]
    rw [he, ← ENNReal.ofReal_natCast] at h
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg M)]
    exact h
  have hcodeLen_le : ∀ (R : CurveCode d), IsLipCode ρK M R → codeLen ρK R ≤ M := by
    intro R hR
    unfold codeLen
    refine (s6b_curveLengthWith_le_of_speed (Nat.cast_nonneg M) (hspeed R hR)).trans
      (le_of_eq ?_)
    rw [sub_zero, mul_one, ENNReal.ofReal_natCast]
  have hcurve : ∀ (R : CurveCode d), IsLipCode ρK M R →
      D.toExtMetric.IsCurve (IccExtend zero_le_one R) 0 1 ∧
        D.toExtMetric.len (IccExtend zero_le_one R) 0 1 ≤ codeLen ρK R := by
    intro R hR
    have hlip : LipschitzOnWith (M : ℝ≥0) (D.toExtMetric.pt ∘ IccExtend zero_le_one R)
        (Icc (0 : ℝ) 1) := by
      intro u hu v hv
      change D.toExtMetric (IccExtend zero_le_one R u, IccExtend zero_le_one R v) ≤ _
      rw [IccExtend_of_mem zero_le_one R hu, IccExtend_of_mem zero_le_one R hv]
      refine (le_localRho D.toExtMetric K _ _).trans ((hR ⟨u, hu⟩ ⟨v, hv⟩).trans (le_of_eq ?_))
      rw [Subtype.edist_eq]
      rfl
    refine ⟨⟨zero_le_one, hlip.continuousOn⟩, ?_⟩
    unfold codeLen ExtMetric.len
    rw [← curveLengthWith_edist]
    change curveLengthWith (fun x y : Space d => D.toExtMetric (x, y)) (IccExtend zero_le_one R)
      0 1 ≤ _
    exact curveLengthWith_mono fun u v _ _ _ => le_localRho D.toExtMetric K _ _
  obtain ⟨hPcurve, hPlen⟩ := hcurve P hPl
  obtain ⟨hQcurve, hQlen⟩ := hcurve Q hQl
  have hPfin : D.toExtMetric.len P' 0 1 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (hPlen.trans (hcodeLen_le P hPl))
  have hQfin : D.toExtMetric.len Q' 0 1 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (hQlen.trans (hcodeLen_le Q hQl))
  have hP'K : ∀ t ∈ Icc (0 : ℝ) 1, P' t ∈ K := fun t ht => by
    rw [hP', IccExtend_of_mem zero_le_one P ht]; exact hPa.1 _
  have hQ'K : ∀ t ∈ Icc (0 : ℝ) 1, Q' t ∈ K := fun t ht => by
    rw [hQ', IccExtend_of_mem zero_le_one Q ht]; exact hQa.1 _
  -- recovery at every buffer level
  have hrecP : ∀ j, ∃ Pn : ℕ → ℝ → Space d,
      (∀ n, (Dn n).IsCurve (Pn n) 0 1 ∧ (Dn n).len (Pn n) 0 1 < ∞ ∧
        MapsTo (Pn n) (Icc 0 1) (cubThickOpen (t131mBuf j) K)) ∧
      TendstoUniformlyOn Pn P' atTop (Icc 0 1) ∧
      Tendsto (fun n => (Dn n).len (Pn n) 0 1) atTop (𝓝 (D.toExtMetric.len P' 0 1)) := by
    intro j
    obtain ⟨Pn, h1, h2, h3, -, -⟩ := hrec P' 0 1 hPcurve (lt_top_iff_ne_top.mpr hPfin)
      (cubThickOpen (t131mBuf j) K) (isOpen_cubThickOpen _ _)
      (fun t ht => self_subset_cubThickOpen (t131mBuf_pos j) K (hP'K t ht))
    exact ⟨Pn, h1, h2, h3⟩
  have hrecQ : ∀ j, ∃ Qn : ℕ → ℝ → Space d,
      (∀ n, (Dn n).IsCurve (Qn n) 0 1 ∧ (Dn n).len (Qn n) 0 1 < ∞ ∧
        MapsTo (Qn n) (Icc 0 1) (cubThickOpen (t131mBuf j) K)) ∧
      TendstoUniformlyOn Qn Q' atTop (Icc 0 1) ∧
      Tendsto (fun n => (Dn n).len (Qn n) 0 1) atTop (𝓝 (D.toExtMetric.len Q' 0 1)) := by
    intro j
    obtain ⟨Qn, h1, h2, h3, -, -⟩ := hrec Q' 0 1 hQcurve (lt_top_iff_ne_top.mpr hQfin)
      (cubThickOpen (t131mBuf j) K) (isOpen_cubThickOpen _ _)
      (fun t ht => self_subset_cubThickOpen (t131mBuf_pos j) K (hQ'K t ht))
    exact ⟨Qn, h1, h2, h3⟩
  choose PR hPRall hPRunif hPRlen using hrecP
  choose QR hQRall hQRunif hQRlen using hrecQ
  -- slack
  set η : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (1 / ((k : ℝ) + 1)) with hηdef
  have hηpos : ∀ k, 0 < η k := fun k => ENNReal.ofReal_pos.mpr (by positivity)
  have hηtop : ∀ k, η k ≠ ⊤ := fun k => ENNReal.ofReal_ne_top
  have hηle : ∀ k, η k ≤ 1 := fun k => by
    rw [hηdef]
    refine ENNReal.ofReal_le_one.mpr ?_
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hηtend : Tendsto η atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  -- buffer levels along which the inner liminf is close to `L`
  have hfreqj : ∀ k : ℕ, ∃ᶠ j in atTop, liminf (fun n => Y j n) atTop < L + η k := fun k =>
    frequently_lt_of_liminf_lt (h := ENNReal.lt_add_right hLtop (hηpos k).ne')
  obtain ⟨ψ, hψ, hψL⟩ := extraction_forall_of_frequently hfreqj
  -- prelimit indices
  have hfreqn : ∀ k : ℕ, ∃ᶠ n in atTop,
      (∀ t ∈ Icc (0 : ℝ) 1, dist (P' t) (PR (ψ k) n t) < t131mBuf (ψ k)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, dist (Q' t) (QR (ψ k) n t) < t131mBuf (ψ k)) ∧
      (Dn n).len (PR (ψ k) n) 0 1 < D.toExtMetric.len P' 0 1 + η k ∧
      (Dn n).len (QR (ψ k) n) 0 1 < D.toExtMetric.len Q' 0 1 + η k ∧
      Y (ψ k) n < liminf (fun n => Y (ψ k) n) atTop + η k := by
    intro k
    have hlimfin : liminf (fun n => Y (ψ k) n) atTop ≠ ⊤ :=
      ne_top_of_lt ((hψL k).trans (ENNReal.add_lt_top.mpr
        ⟨lt_top_iff_ne_top.mpr hLtop, lt_top_iff_ne_top.mpr (hηtop k)⟩))
    have hf : ∃ᶠ n in atTop, Y (ψ k) n < liminf (fun n => Y (ψ k) n) atTop + η k :=
      frequently_lt_of_liminf_lt (h := ENNReal.lt_add_right hlimfin (hηpos k).ne')
    have e1 := Metric.tendstoUniformlyOn_iff.mp (hPRunif (ψ k)) _ (t131mBuf_pos (ψ k))
    have e2 := Metric.tendstoUniformlyOn_iff.mp (hQRunif (ψ k)) _ (t131mBuf_pos (ψ k))
    have e3 := (hPRlen (ψ k)).eventually (gt_mem_nhds (ENNReal.lt_add_right hPfin (hηpos k).ne'))
    have e4 := (hQRlen (ψ k)).eventually (gt_mem_nhds (ENNReal.lt_add_right hQfin (hηpos k).ne'))
    exact (((e1.and e2).and (e3.and e4)).and_frequently hf).mono
      fun n ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨ν, hν, hνgood⟩ := extraction_forall_of_frequently hfreqn
  -- budgets
  set B : ℝ≥0∞ := ENNReal.ofReal ε * (D.toExtMetric.len P' 0 1 + D.toExtMetric.len Q' 0 1) + L
    with hBdef
  set cst : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ε *
    ((D.toExtMetric.len P' 0 1 + η k) + (D.toExtMetric.len Q' 0 1 + η k)) + (L + η k + η k)
    with hcstdef
  -- prelimit connections
  have hstep : ∀ k, ∃ σ ∈ Icc (0 : ℝ) 1, ∃ τ ∈ Icc (0 : ℝ) 1,
      NetworkConnection (Dn (ν k)) (cubThick (t131mBuf (ψ k)) K)
        (PR (ψ k) (ν k) σ) (QR (ψ k) (ν k) τ) (cst k) := by
    intro k
    obtain ⟨hdP, hdQ, hlP, hlQ, hYk⟩ := hνgood k
    set j := ψ k
    set n := ν k
    obtain ⟨hPc, hPf, hPm⟩ := hPRall j n
    obtain ⟨hQc, hQf, hQm⟩ := hQRall j n
    have hPm' : MapsTo (PR j n) (Icc 0 1) (cubThick (t131mBuf j) K) :=
      hPm.mono_right (cubThickOpen_subset_cubThick _ _)
    have hQm' : MapsTo (QR j n) (Icc 0 1) (cubThick (t131mBuf j) K) :=
      hQm.mono_right (cubThickOpen_subset_cubThick _ _)
    obtain ⟨c₁, h10, h11, h1img, ⟨N₁, hN₁⟩, h1len⟩ :=
      t131m_code_of_curve (Dn n) (hval n) hPc hPf hPm'
    obtain ⟨c₂, h20, h21, h2img, ⟨N₂, hN₂⟩, h2len⟩ :=
      t131m_code_of_curve (Dn n) (hval n) hQc hQf hQm'
    have hP0 : P' 0 ∈ hole := by
      rw [hP', IccExtend_of_mem zero_le_one P ⟨le_rfl, zero_le_one⟩]; exact hPa.2.1
    have hP1 : P' 1 ∈ outerᶜ := by
      rw [hP', IccExtend_of_mem zero_le_one P ⟨zero_le_one, le_rfl⟩]; exact hPa.2.2
    have hQ0 : Q' 0 ∈ hole := by
      rw [hQ', IccExtend_of_mem zero_le_one Q ⟨le_rfl, zero_le_one⟩]; exact hQa.2.1
    have hQ1 : Q' 1 ∈ outerᶜ := by
      rw [hQ', IccExtend_of_mem zero_le_one Q ⟨zero_le_one, le_rfl⟩]; exact hQa.2.2
    have harm : ∀ (c : CurveCode d) (R : ℝ → Space d) (R' : ℝ → Space d),
        c code0 = R 0 → c code1 = R 1 → (∀ t, ∃ σ ∈ Icc (0 : ℝ) 1, c t = R σ) →
        MapsTo R (Icc 0 1) (cubThick (t131mBuf j) K) →
        (∀ t ∈ Icc (0 : ℝ) 1, dist (R' t) (R t) < t131mBuf j) → R' 0 ∈ hole → R' 1 ∈ outerᶜ →
        IsArmCode (cubThick (t131mBuf j) K) (cubThick (t131mBuf j) hole)
          (cubThick (t131mBuf j) outerᶜ)ᶜ c := by
      intro c R R' hc0 hc1 himg hRm hdist hR0 hR1
      refine ⟨fun t => ?_, ?_, ?_⟩
      · obtain ⟨σ, hσ, hσe⟩ := himg t
        rw [hσe]; exact hRm hσ
      · rw [hc0]
        refine mem_cubThick_of_dist_le hR0 ?_
        rw [dist_comm]; exact (hdist 0 ⟨le_rfl, zero_le_one⟩).le
      · rw [hc1, Set.notMem_compl_iff]
        refine mem_cubThick_of_dist_le hR1 ?_
        rw [dist_comm]; exact (hdist 1 ⟨zero_le_one, le_rfl⟩).le
    have hadm : AdmissiblePair (localRho (Dn n) (cubThick (t131mBuf j) K))
        (cubThick (t131mBuf j) K) (cubThick (t131mBuf j) hole)
        (cubThick (t131mBuf j) outerᶜ)ᶜ ((c₁, c₂), max N₁ N₂) :=
      ⟨harm c₁ (PR j n) P' h10 h11 h1img hPm' hdP hP0 hP1,
        harm c₂ (QR j n) Q' h20 h21 h2img hQm' hdQ hQ0 hQ1,
        t131m_isLipCode_mono (le_max_left _ _) hN₁, t131m_isLipCode_mono (le_max_right _ _) hN₂⟩
    have hval_le : coreExcessValue (localRho (Dn n) (cubThick (t131mBuf j) K))
        (cubThick (t131mBuf j) K) ε 1 c₁ c₂ ≤ Y j n :=
      le_iSup₂ (f := fun (x : (CurveCode d × CurveCode d) × ℕ) (_ : AdmissiblePair
        (localRho (Dn n) (cubThick (t131mBuf j) K)) (cubThick (t131mBuf j) K)
        (cubThick (t131mBuf j) hole) (cubThick (t131mBuf j) outerᶜ)ᶜ x) =>
          coreExcessValue (localRho (Dn n) (cubThick (t131mBuf j) K))
            (cubThick (t131mBuf j) K) ε 1 x.1.1 x.1.2) ((c₁, c₂), max N₁ N₂) hadm
    unfold coreExcessValue at hval_le
    rw [ENNReal.ofReal_one, div_one, tsub_le_iff_right] at hval_le
    have hlt : codeSetDist (localRho (Dn n) (cubThick (t131mBuf j) K))
        (cubThick (t131mBuf j) K) c₁ c₂ < cst k := by
      refine hval_le.trans_lt ?_
      have hA : ENNReal.ofReal ε * (codeLen (localRho (Dn n) (cubThick (t131mBuf j) K)) c₁ +
          codeLen (localRho (Dn n) (cubThick (t131mBuf j) K)) c₂) ≤
          ENNReal.ofReal ε * ((D.toExtMetric.len P' 0 1 + η k) +
            (D.toExtMetric.len Q' 0 1 + η k)) := by
        gcongr
        · exact h1len.trans hlP.le
        · exact h2len.trans hlQ.le
      have hAfin : ENNReal.ofReal ε * ((D.toExtMetric.len P' 0 1 + η k) +
          (D.toExtMetric.len Q' 0 1 + η k)) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
          ⟨ENNReal.add_ne_top.mpr ⟨hPfin, hηtop k⟩, ENNReal.add_ne_top.mpr ⟨hQfin, hηtop k⟩⟩)
      have hYlt : Y j n < L + η k + η k :=
        hYk.trans (ENNReal.add_lt_add_right (hηtop k) (hψL k))
      calc Y j n + ENNReal.ofReal ε * (codeLen (localRho (Dn n) (cubThick (t131mBuf j) K)) c₁ +
            codeLen (localRho (Dn n) (cubThick (t131mBuf j) K)) c₂)
          < (L + η k + η k) + ENNReal.ofReal ε * ((D.toExtMetric.len P' 0 1 + η k) +
            (D.toExtMetric.len Q' 0 1 + η k)) :=
            ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top hAfin hA) hYlt hA
        _ = cst k := by rw [hcstdef]; ring
    obtain ⟨u, v, c', hc', γ, hγK, hγlen⟩ := t131m_connection_of_codeSetDist (Dn n) c₁ c₂ hlt
    obtain ⟨σ, hσ, hσe⟩ := h1img u
    obtain ⟨τ, hτ, hτe⟩ := h2img v
    refine ⟨σ, hσ, τ, hτ, ?_⟩
    rw [← hσe, ← hτe]
    exact ⟨γ, hγK, hγlen.trans hc'.le⟩
  choose σ hσ τ hτ hnet using hstep
  -- limiting contact parameters
  obtain ⟨⟨σs, τs⟩, ⟨hσs, hτs⟩, φ', hφ', hconv⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
      (x := fun k => (σ k, τ k)) (fun k => ⟨hσ k, hτ k⟩)
  have hσconv : Tendsto (fun k => σ (φ' k)) atTop (𝓝 σs) := hconv.fst_nhds
  have hτconv : Tendsto (fun k => τ (φ' k)) atTop (𝓝 τs) := hconv.snd_nhds
  have hψφ : StrictMono (fun k => ψ (φ' k)) := hψ.comp hφ'
  have hx : Tendsto (fun k => PR (ψ (φ' k)) (ν (φ' k)) (σ (φ' k))) atTop (𝓝 (P' σs)) := by
    refine ((hP'c.tendsto σs).comp hσconv).congr_dist ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (t131mBuf_tendsto hψφ)
    exact ((hνgood (φ' k)).1 _ (hσ (φ' k))).le
  have hy : Tendsto (fun k => QR (ψ (φ' k)) (ν (φ' k)) (τ (φ' k))) atTop (𝓝 (Q' τs)) := by
    refine ((hQ'c.tendsto τs).comp hτconv).congr_dist ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (t131mBuf_tendsto hψφ)
    exact ((hνgood (φ' k)).2.1 _ (hτ (φ' k))).le
  have hcst : Tendsto (fun k => cst (φ' k)) atTop (𝓝 B) := by
    have hη' : Tendsto (fun k => η (φ' k)) atTop (𝓝 0) := hηtend.comp hφ'.tendsto_atTop
    have h1 : Tendsto (fun k => ENNReal.ofReal ε *
        ((D.toExtMetric.len P' 0 1 + η (φ' k)) + (D.toExtMetric.len Q' 0 1 + η (φ' k)))) atTop
        (𝓝 (ENNReal.ofReal ε * ((D.toExtMetric.len P' 0 1 + 0) +
          (D.toExtMetric.len Q' 0 1 + 0)))) :=
      ENNReal.Tendsto.const_mul ((tendsto_const_nhds.add hη').add (tendsto_const_nhds.add hη'))
        (Or.inr ENNReal.ofReal_ne_top)
    have h2 : Tendsto (fun k => L + η (φ' k) + η (φ' k)) atTop (𝓝 (L + 0 + 0)) :=
      (tendsto_const_nhds.add hη').add hη'
    have h3 := h1.add h2
    simp only [add_zero] at h3
    exact h3
  set C0 : ℝ≥0∞ := ENNReal.ofReal ε * ((D.toExtMetric.len P' 0 1 + 1) +
    (D.toExtMetric.len Q' 0 1 + 1)) + (L + 1 + 1) with hC0
  have hC0fin : C0 ≠ ⊤ := by
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hPfin, ENNReal.one_ne_top⟩,
        ENNReal.add_ne_top.mpr ⟨hQfin, ENNReal.one_ne_top⟩⟩),
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hLtop, ENNReal.one_ne_top⟩,
        ENNReal.one_ne_top⟩⟩
  have hcstC : ∀ k, cst (φ' k) ≤ (C0.toNNReal : ℝ≥0∞) := by
    intro k
    rw [ENNReal.coe_toNNReal hC0fin, hcstdef, hC0]
    have := hηle (φ' k)
    dsimp only
    gcongr
  have hconn := t131m_networkConnection_limit_var D (fun k => Dn (ν (φ' k)))
    (hD.comp_strictMono (hν.comp hφ')) (fun k => hval _) (t131mbq_isCompact_cubThick (t131mBuf_pos 0).le hK)
    (fun k => cubThick (t131mBuf (ψ (φ' k))) K)
    (fun k => cubThick_mono (t131mBuf_anti (Nat.zero_le _)) K) (Klim := K)
    (by
      intro φ'' hφ'' zs z hzs hz
      have hidx : StrictMono (fun k => ψ (φ' (φ'' k))) := hψφ.comp hφ''
      have hbound : ∀ k, Metric.infEDist z K ≤
          ENNReal.ofReal (Real.sqrt d * t131mBuf (ψ (φ' (φ'' k)))) + edist z (zs k) := by
        intro k
        exact (Metric.infEDist_le_infEDist_add_edist (y := zs k)).trans
          (add_le_add_left (Metric.mem_cthickening_iff.mp
            (cubThick_subset_cthickening _ K (hzs k))) _)
      have hlim : Tendsto (fun k => ENNReal.ofReal (Real.sqrt d * t131mBuf (ψ (φ' (φ'' k)))) +
          edist z (zs k)) atTop (𝓝 (0 + 0)) := by
        refine Tendsto.add ?_ ?_
        · rw [← ENNReal.ofReal_zero]
          have h0 := (t131mBuf_tendsto hidx).const_mul (Real.sqrt d)
          rw [mul_zero] at h0
          exact ENNReal.tendsto_ofReal h0
        · have := (tendsto_iff_edist_tendsto_0.mp hz)
          simpa only [edist_comm] using this
      rw [add_zero] at hlim
      have h0 : Metric.infEDist z K ≤ 0 := ge_of_tendsto' hlim hbound
      have hcl : z ∈ closure K := Metric.mem_closure_iff_infEDist_zero.mpr (le_antisymm h0 bot_le)
      rwa [hK.isClosed.closure_eq] at hcl)
    hx hy hcst C0.toNNReal hcstC (fun k => hnet (φ' k))
  have hcsi := t131m_csi_le_of_connection D.toExtMetric hconn
  have hPσ : P' σs = P ⟨σs, hσs⟩ := IccExtend_of_mem zero_le_one P hσs
  have hQτ : Q' τs = Q ⟨τs, hτs⟩ := IccExtend_of_mem zero_le_one Q hτs
  rw [hPσ, hQτ] at hcsi
  calc codeSetDist ρK K P Q ≤ Appendix.constrainedSpeedInf ρK K (P ⟨σs, hσs⟩) (Q ⟨τs, hτs⟩) :=
        iInf_le (fun uv : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 =>
          Appendix.constrainedSpeedInf ρK K (P uv.1) (Q uv.2)) (⟨σs, hσs⟩, ⟨τs, hτs⟩)
    _ ≤ B := hcsi
    _ ≤ L + ENNReal.ofReal ε * (codeLen ρK P + codeLen ρK Q) := by
        rw [hBdef, add_comm]
        gcongr

/-! ## The cubically buffered prelimit core: measurability and the realization step -/

section PrelimitQ

/-- The cubically buffered core read from an A.4 epigraph code (`t131mBufCoreOfCode` with `cubThick`). -/
def t131mBufCoreOfCodeQ {d : ℕ} (K hole outer : Set (Space d)) (ε : ℝ) (j : ℕ)
    (w : Appendix.EpigraphFun (Space d × Space d)) : ℝ≥0∞ :=
  localCoreExcess
    (fun x y => Appendix.constrainedSpeedInf (fun u v => w (u, v)) (cubThick (t131mBuf j) K) x y)
    (cubThick (t131mBuf j) K) (cubThick (t131mBuf j) hole)
    (cubThick (t131mBuf j) outerᶜ)ᶜ ε 1

/-- The code-level cubically buffered core is null-measurable for every finite law on the code space
(compact working set, closed buffered hole, open complement of the buffered outer complement: here,
unlike for `cthickening`, the hole must be closed and the outer set open). -/
theorem t131m_bufCoreOfCodeQ_nullMeasurable {d : ℕ} {K hole outer : Set (Space d)} (hK : IsCompact K)
    (hhole : IsClosed hole) (houter : IsOpen outer) (ε : ℝ) (j : ℕ)
    (μ : Measure (Appendix.EpigraphFun (Space d × Space d))) [IsFiniteMeasure μ] :
    NullMeasurable (t131mBufCoreOfCodeQ K hole outer ε j) μ :=
  nullMeasurable_localCoreExcess
    (fun (w : Appendix.EpigraphFun (Space d × Space d)) (x y : Space d) =>
      Appendix.constrainedSpeedInf (fun u v => w (u, v)) (cubThick (t131mBuf j) K) x y)
    (t131m_code_csi_lsc_gen (t131mbq_isCompact_cubThick (t131mBuf_pos j).le hK))
    (t131mbq_isCompact_cubThick (t131mBuf_pos j).le hK)
    (t131mbq_isClosed_cubThick (t131mBuf_pos j).le hhole)
    (t131mbq_isClosed_cubThick (t131mBuf_pos j).le houter.isClosed_compl).isOpen_compl ε 1 μ

theorem t131m_prelimitCoreQ_eq_code (p : Parameters) (z : Space p.d) (R ε : ℝ) (j : ℕ)
    (s : Scale) (h : Distribution p.d) :
    t131mPrelimitCoreQ p z R ε j s h = t131mBufCoreOfCodeQ (t21r4UnitRegion z R)
      (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64) ε j
      (epiVal p s h) := by
  unfold t131mPrelimitCoreQ t131mBufCoreQ t131mBufCoreOfCodeQ
  congr 1
  funext x y
  rw [t21r2_localRho_eq_csi]
  rfl

/-- **The cubically buffered prelimit core is a.e.-measurable** under the pinned field law. -/
theorem t131m_prelimitCoreQ_aemeasurable (p : Parameters) (z : Space p.d) (R ε : ℝ) (j : ℕ)
    (s : Scale) : AEMeasurable (t131mPrelimitCoreQ p z R ε j s) (normLGFLaw p.d) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have h1 : AEMeasurable (t131mBufCoreOfCodeQ (t21r4UnitRegion z R)
      (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64) ε j)
      ((normLGFLaw p.d).map (epiVal p s)) :=
    (t131m_bufCoreOfCodeQ_nullMeasurable (t131m_unitRegion_isCompact z R)
      (HigherDimLFPP.DGZ.isClosed_cbox _ _) (HigherDimLFPP.DGZ.isOpen_obox _ _) ε j _).aemeasurable
  have h2 := h1.comp_measurable (measurable_epiVal p s)
  have heq : t131mPrelimitCoreQ p z R ε j s = t131mBufCoreOfCodeQ (t21r4UnitRegion z R)
      (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64) ε j
      ∘ epiVal p s :=
    funext fun h => t131m_prelimitCoreQ_eq_code p z R ε j s h
  rw [heq]
  exact h2

/-- **§12's limit passage on a realization, cubical buffers.** On every realization of §§12.1–12.4
whose prelimit metrics are the normalized LFPP metrics, the clipped unit core of the retained limit
epigraph is at most `liminf_j liminf_n` of the cubically buffered prelimit cores. -/
theorem t131m_coreOfCode_le_liminfQ (p : Parameters) (z : Space p.d) (R ε : ℝ)
    (ρ : S11Realization p.d) (εs : ℕ → Scale) (hs : ℕ → Distribution p.d)
    (hρ : ∀ n, ρ.Dn n = prelimitMetric p (εs n) (hs n)) :
    t131mCoreOfCode z R ε ρ.E ≤
      liminf (fun j => liminf (fun n => t131mPrelimitCoreQ p z R ε j (εs n) (hs n)) atTop)
        atTop := by
  have hd : 0 < p.d := lt_of_lt_of_le (by norm_num) p.dimension
  have hcode : (fun x y => Appendix.constrainedSpeedInf (fun u v => ρ.E (u, v))
      (t21r4UnitRegion z R) x y) = localRho (ρ.metric hd).toExtMetric (t21r4UnitRegion z R) := by
    funext x y
    rw [t21r2_localRho_eq_csi]
    congr 1
    funext u v
    exact ((ρ.prop_12_3 hd).2.2.2.1 (u, v)).symm
  have hmain := t131m_localCoreExcess_le_liminfQ (ρ.metric hd) ρ.Dext (ρ.lscTendsto hd)
    (fun n => continuous_contExtMetric_val _) (ρ.pathRecovery hd)
    (t131m_unitRegion_isCompact z R) (hole := HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1)
    (outer := HigherDimLFPP.DGZ.obox (0 : Space p.d) 64) ε
  unfold t131mCoreOfCode
  rw [hcode]
  refine hmain.trans (le_of_eq ?_)
  congr 1
  funext j
  congr 1
  funext n
  unfold t131mPrelimitCoreQ S11Realization.Dext
  rw [hρ n]

/-- **Field 2 with cubical buffers gives the (buffer-free) limit-passage input**
(`t131m_limitPassageInput_of_prelimit` with `t131mPrelimitCoreQ`). -/
theorem t131m_limitPassageInput_of_prelimitQ (p : Parameters)
    (hin : T131MPrelimitCoreMomentsQ p) : T131MLimitPassageInput p := by
  intro ε hε m
  obtain ⟨M, hM, hall⟩ := hin ε hε m
  refine ⟨M + 1, ENNReal.add_lt_top.mpr ⟨hM, ENNReal.one_lt_top⟩, fun z R _ => ?_⟩
  rcases lt_or_ge (8 * R) 63 with hsmall | hbig
  · -- small clips: no arm, the core is `0`
    have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
    obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
    have := hprob
    refine ⟨fun _ _ _ => 0, fun _ _ => aemeasurable_const, fun _ => Eventually.of_forall
      fun _ => ?_, fun ρ εs hs _ _ => ?_⟩
    · calc ∫⁻ _, (0 : ℝ≥0∞) ^ (m : ℝ) ∂normLGFLaw p.d ≤ ∫⁻ _, 1 ∂normLGFLaw p.d := by
            refine lintegral_mono fun _ => ?_
            rcases Nat.eq_zero_or_pos m with hm | hm
            · rw [hm, Nat.cast_zero, ENNReal.rpow_zero]
            · rw [ENNReal.zero_rpow_of_pos (by exact_mod_cast hm)]; exact zero_le_one
        _ = 1 := by rw [lintegral_const, measure_univ, one_mul]
        _ ≤ M + 1 := le_add_self
    · rw [t131m_coreOfCode_eq_zero_of_small z hsmall ε ρ.E]
      exact bot_le
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (hall z R hbig)
  refine ⟨fun j => t131mPrelimitCoreQ p z R ε (j + j₀),
    fun j s => t131m_prelimitCoreQ_aemeasurable p z R ε (j + j₀) s,
    fun j => (hj₀ (j + j₀) (Nat.le_add_left _ _)).mono fun _ h => h.trans le_self_add,
    fun ρ εs hs _ hρ => ?_⟩
  exact (t131m_coreOfCode_le_liminfQ p z R ε ρ εs hs hρ).trans_eq
    (liminf_nat_add (fun j => liminf (fun n => t131mPrelimitCoreQ p z R ε j (εs n) (hs n)) atTop)
      j₀).symm

/-- **T13-1M, conditional on field 2 with cubical buffers only.** -/
theorem t131m_t21r4Input_of_prelimitQ (p : Parameters) (H : XferS11InputsA p)
    (hin : T131MPrelimitCoreMomentsQ p) : T21R4Input p :=
  t131m_t21r4Input p H (t131m_limitPassageInput_of_prelimitQ p hin)

end PrelimitQ

/-- **IF-15's consumer form, conditional on field 2 with cubical buffers only.** -/
theorem t131m_chainCoreMoments_canonical_of_prelimitQ (p : Parameters) (H : XferS11InputsA p)
    (hin : T131MPrelimitCoreMomentsQ p) :
    ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan →
      ∀ {C κc : ℝ}, 0 < C → 0 < κc → ∀ (δ₀ : ℝ) (ℓ : ℕ) {pH : ℝ}, 0 ≤ pH →
        ∃ M' : ℝ≥0∞, M' < ⊤ ∧ ∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M' :=
  t21r4_chainCoreMoments_canonical p (t131m_t21r4Input_of_prelimitQ p H hin)

end T131MQPhase2

/-! ## T13-ACM's annulus consumer with cubical buffers (`S15/T13ACM.lean`, copied) -/

namespace S15

/-- The buffered prelimit core of the unit annulus box `annulusBox 0 1 64`: T13-1M's
`t131mBufCoreQ` (cubical buffers) for the normalized LFPP metric `prelimitMetric p s h`, with region, hole and outer
complement thickened by `1/(j+1)`, unit `1`. -/
def t13acmPrelimitCoreQ (p : Parameters) (ε : ℝ) (j : ℕ) (s : Scale) (h : Distribution p.d) :
    ℝ≥0∞ :=
  t131mBufCoreQ (contExtMetric (prelimitMetric p s h)) (annulusBox (0 : Space p.d) 1 64)
    (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64) ε j

/-- **The named input: (13.1)'s moment clause for the prelimit LFPP metric on the full unit
annulus box** (Proposition 8.2 for one full band, normalized by `a_s`, with buffers). For every
`ε > 0` and order `m` one finite `M` bounds the `m`-th moment of the buffered prelimit core for all
large buffer levels `j` and all small cutoffs `s`. It is the unclipped instance of T13-1M's
`T131MPrelimitCoreMomentsQ` (`t13acm_prelimitAnnulus_of_t131mQ`). Cubical copy of
`T13ACMPrelimitAnnulusMoments`. -/
def T13ACMPrelimitAnnulusMomentsQ (p : Parameters) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ M : ℝ≥0∞, M < ⊤ ∧
    ∀ᶠ j in atTop, ∀ᶠ s in smallScales,
      ∫⁻ h, t13acmPrelimitCoreQ p ε j s h ^ (m : ℝ) ∂normLGFLaw p.d ≤ M

theorem t13acm_prelimitCoreQ_eq (p : Parameters) (i₀ : Fin p.d) (ε : ℝ) (j : ℕ) (s : Scale)
    (h : Distribution p.d) :
    t13acmPrelimitCoreQ p ε j s h = t131mPrelimitCoreQ p (t13acmClipCentre i₀) 64 ε j s h := by
  unfold t13acmPrelimitCoreQ t131mPrelimitCoreQ
  rw [t13acm_annulus_eq_unitRegion i₀]

/-- T13-1M's clipped prelimit input contains the full-annulus one (the clip `K_{80 e₁, 64}`). -/
theorem t13acm_prelimitAnnulus_of_t131mQ (p : Parameters) (hin : T131MPrelimitCoreMomentsQ p) :
    T13ACMPrelimitAnnulusMomentsQ p := by
  have hd1 : 0 < p.d := by have := p.dimension; omega
  intro ε hε m
  obtain ⟨M, hM, hall⟩ := hin ε hε m
  refine ⟨M, hM, (hall (t13acmClipCentre ⟨0, hd1⟩) 64 (by norm_num)).mono fun j hj =>
    hj.mono fun s hs => ?_⟩
  simpa only [t13acm_prelimitCoreQ_eq p ⟨0, hd1⟩] using hs

/-- §12's limit passage for the full annulus (T13-1M's phase 2 at the clip `K_{80 e₁, 64}`):
measurable prelimit masses with the input's moments, dominating the unit-annulus core of the
retained limit on every realization with normalized LFPP prelimit metrics. -/
theorem t13acm_limitPassageQ (p : Parameters) (hpre : T13ACMPrelimitAnnulusMomentsQ p)
    (i₀ : Fin p.d) : ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∃ Y : ℕ → Scale → Distribution p.d → ℝ≥0∞,
        (∀ j s, AEMeasurable (Y j s) (normLGFLaw p.d)) ∧
        (∀ j, ∀ᶠ s in smallScales, ∫⁻ h, Y j s h ^ (m : ℝ) ∂normLGFLaw p.d ≤ M) ∧
        ∀ (ρ : S11Realization p.d) (εs : ℕ → Scale) (hs : ℕ → Distribution p.d),
          Tendsto εs atTop smallScales →
          (∀ n, ρ.Dn n = prelimitMetric p (εs n) (hs n)) →
          t131mCoreOfCode (t13acmClipCentre i₀) 64 ε ρ.E ≤
            liminf (fun j => liminf (fun n => Y j (εs n) (hs n)) atTop) atTop := by
  intro ε hε m
  obtain ⟨M, hM, hall⟩ := hpre ε hε m
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hall
  refine ⟨M, hM, fun j => t131mPrelimitCoreQ p (t13acmClipCentre i₀) 64 ε (j + j₀),
    fun j s => t131m_prelimitCoreQ_aemeasurable p _ 64 ε (j + j₀) s,
    fun j => (hj₀ (j + j₀) (Nat.le_add_left _ _)).mono fun s hs => ?_,
    fun ρ εs hs _ hρ => ?_⟩
  · simpa only [t13acm_prelimitCoreQ_eq p i₀] using hs
  · exact (t131m_coreOfCode_le_liminfQ p _ 64 ε ρ εs hs hρ).trans_eq
      (liminf_nat_add (fun j => liminf (fun n =>
        t131mPrelimitCoreQ p (t13acmClipCentre i₀) 64 ε j (εs n) (hs n)) atTop) j₀).symm

/-! ## (13.1) at the unit annulus, uniformly over canonical rules -/

/-- **The unit-annulus core moments with one bound for all canonical rules.** T13-1M's step 1
(`t131m_unitClippedCoreMoments`, copied): the bound `1 + M` comes from the prelimit input before
the rule is chosen, so it serves every canonical rule. -/
theorem t13acm_unitCoreMoments_unifQ (p : Parameters) (H : XferS11InputsA p)
    (hpre : T13ACMPrelimitAnnulusMomentsQ p) (i₀ : Fin p.d) :
    ∀ ε : ℝ, 0 < ε → ∀ q : ℝ, 0 < q → ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∀ E : Rule p, Canonical p E →
        ∫⁻ h, t21r4UnitCore p E (t13acmClipCentre i₀) 64 ε h ^ q ∂normLGFLaw p.d ≤ M := by
  intro ε hε q hq
  set m : ℕ := ⌈q⌉₊ with hmdef
  have hqm : q ≤ (m : ℝ) := Nat.le_ceil q
  have hm0 : (0 : ℝ) < m := hq.trans_le hqm
  obtain ⟨M, hMtop, Y, hYm, hYmom, hYdet⟩ := t13acm_limitPassageQ p hpre i₀ ε hε m
  refine ⟨1 + M, ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hMtop⟩, fun E hE => ?_⟩
  obtain ⟨hDB, εc, C, hC, hDC⟩ := hE
  obtain ⟨I2⟩ := H.I2 εc hC.1
  obtain ⟨I8⟩ := H.I8 εc hC.1
  obtain ⟨S, -⟩ := xfer_exists_lfppCoupling_sbA I2 I8
  obtain ⟨k₀, hSgood⟩ := S.ae_good H.hQ hC.1 H.I1 H.I2c (pointMoment_of_internal H.I3)
  -- in the enhanced coupling, the limit metric is `E` of the limiting field
  have hSD : ∀ᵐ ω ∂S.P, S.epiLim ω = epi (E (S.hlim ω)) := by
    let G : Set (Distribution p.d × Appendix.EpigraphFun (Space p.d × Space p.d)) :=
      {x | x.2 = epi (E x.1)}
    have hG : MeasurableSet G :=
      measurableSet_eq_fun measurable_snd ((by exact hDB : Measurable fun h => epi (E h)).comp
        measurable_fst)
    have hCG : ∀ᵐ ω ∂C.P, (C.field ω, epi (C.metric ω)) ∈ G := by
      filter_upwards [hDC] with ω hω
      change epi (C.metric ω) = epi (E (C.field ω))
      rw [hω]
    have hmS : Measurable fun ω => (S.hlim ω, S.epiLim ω) :=
      S.measurable_hlim.prodMk (by exact S.measurable_epiLim)
    have hm : Measurable fun ω => (C.field ω, epi (C.metric ω)) :=
      hC.2.2.2.1.prodMk (by exact hC.2.2.2.2.2.1)
    have h2 : ∀ᵐ x ∂C.P.map (fun ω => (C.field ω, epi (C.metric ω))), x ∈ G :=
      (ae_map_iff hm.aemeasurable hG).mpr hCG
    rw [← xfer_projection_lawA S hC] at h2
    exact (ae_map_iff hmS.aemeasurable hG).mp h2
  have hεs : Tendsto (fun n => εc (S.φ n)) atTop smallScales :=
    hC.1.comp S.mono.tendsto_atTop
  -- the retained double liminf on the coupling (measurable modifications of the masses)
  let Ym : ℕ → ℕ → Distribution p.d → ℝ≥0∞ := fun j n => (hYm j (εc (S.φ n))).mk
  have hYmm : ∀ j n, Measurable (Ym j n) := fun j n => (hYm j _).measurable_mk
  let X : ℕ → ℕ → S.Ω → ℝ≥0∞ := fun j n ω => Ym j n (S.hk n ω)
  have hX : ∀ j n, Measurable (X j n) := fun j n => (hYmm j n).comp (S.measurable_hk n)
  have hXeq : ∀ᵐ ω ∂S.P, ∀ j n, Y j (εc (S.φ n)) (S.hk n ω) = X j n ω := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun n => ?_
    have h1 : Y j (εc (S.φ n)) =ᵐ[S.P.map (S.hk n)] Ym j n := by
      rw [S.hk_law n]
      exact (hYm j _).ae_eq_mk
    exact ae_of_ae_map (S.measurable_hk n).aemeasurable h1
  have hdom : ∀ᵐ ω ∂S.P, t21r4UnitCore p E (t13acmClipCentre i₀) 64 ε (S.hlim ω) ≤
      liminf (fun j => liminf (fun n => X j n ω) atTop) atTop := by
    filter_upwards [hSgood, hSD, hXeq] with ω hω hωD hωX
    rw [t131m_unitCore_eq_code, ← hωD]
    have h := hYdet (S.realizationAt k₀ ω hω) (fun n => εc (S.φ n)) (fun n => S.hk n ω) hεs
      (fun n => rfl)
    simp only [hωX] at h
    exact h
  have hXmom : ∀ j, ∀ᶠ n in atTop, ∫⁻ ω, X j n ω ^ (m : ℝ) ∂S.P ≤ M := by
    intro j
    filter_upwards [hεs.eventually (hYmom j)] with n hn
    have hmap : ∫⁻ ω, X j n ω ^ (m : ℝ) ∂S.P =
        ∫⁻ h, Ym j n h ^ (m : ℝ) ∂(S.P.map (S.hk n)) :=
      (lintegral_map ((hYmm j n).pow_const _) (S.measurable_hk n)).symm
    rw [hmap, S.hk_law n]
    refine le_of_eq_of_le (lintegral_congr_ae ?_) hn
    filter_upwards [(hYm j (εc (S.φ n))).ae_eq_mk] with h hh
    rw [hh]
  have hlim : ∫⁻ ω, (liminf (fun j => liminf (fun n => X j n ω) atTop) atTop) ^ (m : ℝ) ∂S.P ≤ M :=
    t131m_lintegral_liminf2_rpow_le S.P X hX hm0 hXmom
  -- the core's `m`-th moment under the pinned law
  have hcore :
      ∫⁻ h, t21r4UnitCore p E (t13acmClipCentre i₀) 64 ε h ^ (m : ℝ) ∂normLGFLaw p.d ≤ M := by
    have hlaw : normLGFLaw p.d = S.P.map S.hlim := S.hlim_law.symm
    calc ∫⁻ h, t21r4UnitCore p E (t13acmClipCentre i₀) 64 ε h ^ (m : ℝ) ∂normLGFLaw p.d
        = ∫⁻ h, t21r4UnitCore p E (t13acmClipCentre i₀) 64 ε h ^ (m : ℝ) ∂(S.P.map S.hlim) := by
          rw [← hlaw]
      _ ≤ ∫⁻ ω, t21r4UnitCore p E (t13acmClipCentre i₀) 64 ε (S.hlim ω) ^ (m : ℝ) ∂S.P :=
          lintegral_map_le _ S.measurable_hlim.aemeasurable
      _ ≤ ∫⁻ ω, (liminf (fun j => liminf (fun n => X j n ω) atTop) atTop) ^ (m : ℝ) ∂S.P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hdom] with ω hω
          exact ENNReal.rpow_le_rpow hω hm0.le
      _ ≤ M := hlim
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  calc ∫⁻ h, t21r4UnitCore p E (t13acmClipCentre i₀) 64 ε h ^ q ∂normLGFLaw p.d
      ≤ ∫⁻ h, (1 + t21r4UnitCore p E (t13acmClipCentre i₀) 64 ε h ^ (m : ℝ)) ∂normLGFLaw p.d :=
        lintegral_mono fun h => t131m_rpow_le_one_add hq hqm
    _ = 1 + ∫⁻ h, t21r4UnitCore p E (t13acmClipCentre i₀) 64 ε h ^ (m : ℝ) ∂normLGFLaw p.d := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
    _ ≤ 1 + M := by gcongr


/-- **(13.1)'s annulus-box core moments for a canonical rule `D` in the rescaling profile `c` of a
rule `E` with `D ≤ K₁ E`** (`κ = 1`), from the transfer bundle, Theorem 11.1(1) and the
full-annulus prelimit input. At each scale `r` the normalizer ratios of `D`'s cutoffs converge
along a subsequence to some `b_r > 0`; for every centre `z` the affine rule `b_r⁻¹ D(z + r·)` is
canonical (`t13acm_canonical_affine_lim`) and carries the core (`t13acm_core_ae_eq`); its
unit-annulus core has moments bounded uniformly over canonical rules
(`t13acm_unitCoreMoments_unifQ`), and `b_r ≤ K c_r` (`t13acm_ratio_le_profile`). -/
theorem t13acm_annulusCoreMoments_of_leQ (p : Parameters) (H : XferS11InputsA p)
    (est : UniformEstimates p) (hpre : T13ACMPrelimitAnnulusMomentsQ p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) {c : ℝ → ℝ} (hc : I11RescalingProfile p E c)
    {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (hDE : ∀ᵐ h ∂i11Law p, ∀ x y, D h (x, y) ≤ ENNReal.ofReal K₁ * E h (x, y)) :
    AnnulusCoreMomentsInput p.ξ.1 c 1 (i11Law p) id (i11Metric D) := by
  have hd1 : 0 < p.d := by have := p.dimension; omega
  set i₀ : Fin p.d := ⟨0, hd1⟩
  obtain ⟨K, hK, hcmp⟩ := t13acm_ratio_le_profile p H hc hK₁ hDE
  obtain ⟨hDB, ε', C, hC, hDC⟩ := hD
  have key : ∀ r : Scale, ∃ b : Scale, b.1 ≤ K * c r.1 ∧ ∀ z : Space p.d,
      Canonical p (i12cAffineRule p D r z ⟨b.1⁻¹, inv_pos.mpr b.2⟩) := by
    intro r
    obtain ⟨φ₀, b, hφ₀, hlim⟩ := t13acm_exists_ratio_lim p est r hC.1
    have hcan : ∀ z, Canonical p (i12cAffineRule p D r z ⟨b.1⁻¹, inv_pos.mpr b.2⟩) :=
      fun z => t13acm_canonical_affine_lim p D hDB hDpre hC hDC r hφ₀ b hlim z
    refine ⟨b, hcmp r b _ (hcan 0) ?_, hcan⟩
    filter_upwards [t13acm_affineRule_ae p D hDpre r 0 ⟨b.1⁻¹, inv_pos.mpr b.2⟩] with h hh u v
    rw [hh u v, inv_inv]
  intro ε hε
  -- the unit-annulus core composed with the recentring map
  have hcomp : ∀ (r : Scale) (z : Space p.d) (F : Rule p), BorelRule F →
      AEMeasurable (fun h => t13acmUnitCore p F ε (i12cNormAffine r z h)) (normLGFLaw p.d) := by
    intro r z F hF
    have h1 : AEMeasurable (t13acmUnitCore p F ε) ((normLGFLaw p.d).map (i12cNormAffine r z)) := by
      rw [i12c_map_normAffine]
      exact t13acm_unitCore_aemeasurable p F hF ε
    exact h1.comp_measurable (i12c_measurable_normAffine r z)
  refine ⟨fun r hr x => ?_, fun q hq => ?_⟩
  · obtain ⟨b, -, hcan⟩ := key ⟨r, hr⟩
    have hcr : 0 < c r := (hc r hr).1
    have hae : ∀ᵐ h ∂normLGFLaw p.d, annulusCoreExcess p.ξ.1 c 1 id (i11Metric D) r x ε h =
        ENNReal.ofReal (b.1 / c r) *
          t13acmUnitCore p (i12cAffineRule p D ⟨r, hr⟩ x ⟨b.1⁻¹, inv_pos.mpr b.2⟩) ε
            (i12cNormAffine ⟨r, hr⟩ x h) :=
      t13acm_core_ae_eq p D hDpre ⟨r, hr⟩ x b c hcr ε
    exact ((hcomp ⟨r, hr⟩ x _ (hcan x).1).const_mul _).congr (hae.mono fun h hh => hh.symm)
  · obtain ⟨M, hMtop, hM⟩ := t13acm_unitCoreMoments_unifQ p H hpre i₀ ε hε q hq
    refine ⟨K ^ q * M.toReal, fun r hr x => ?_⟩
    obtain ⟨b, hbK, hcan⟩ := key ⟨r, hr⟩
    have hcr : 0 < c r := (hc r hr).1
    set F := i12cAffineRule p D ⟨r, hr⟩ x ⟨b.1⁻¹, inv_pos.mpr b.2⟩ with hF
    set T := i12cNormAffine (d := p.d) ⟨r, hr⟩ x with hT
    have hae : ∀ᵐ h ∂normLGFLaw p.d, annulusCoreExcess p.ξ.1 c 1 id (i11Metric D) r x ε h =
        ENNReal.ofReal (b.1 / c r) * t13acmUnitCore p F ε (T h) :=
      t13acm_core_ae_eq p D hDpre ⟨r, hr⟩ x b c hcr ε
    have hratio : b.1 / c r ≤ K := by
      rw [div_le_iff₀ hcr]
      exact hbK
    have hFm : AEMeasurable (fun g => t13acmUnitCore p F ε g ^ q) ((i11Law p).map T) := by
      rw [i12c_map_normAffine]
      exact (t13acm_unitCore_aemeasurable p F (hcan x).1 ε).pow_const q
    have hunit : ∫⁻ g, t13acmUnitCore p F ε g ^ q ∂i11Law p ≤ M := by
      have h := hM F (hcan x)
      refine le_of_eq_of_le (lintegral_congr fun g => ?_) h
      rw [t13acm_unitCore_eq p F i₀ ε g]
    calc ∫⁻ h, annulusCoreExcess p.ξ.1 c 1 id (i11Metric D) r x ε h ^ q ∂i11Law p
        = ∫⁻ h, ENNReal.ofReal (b.1 / c r) ^ q * t13acmUnitCore p F ε (T h) ^ q ∂i11Law p := by
          refine lintegral_congr_ae (hae.mono fun h hh => ?_)
          dsimp only
          rw [hh, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
      _ = ENNReal.ofReal (b.1 / c r) ^ q * ∫⁻ h, t13acmUnitCore p F ε (T h) ^ q ∂i11Law p :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)
      _ = ENNReal.ofReal (b.1 / c r) ^ q * ∫⁻ g, t13acmUnitCore p F ε g ^ q ∂i11Law p := by
          congr 1
          rw [← lintegral_map' hFm (i12c_measurable_normAffine _ _).aemeasurable,
            i12c_map_normAffine]
      _ ≤ ENNReal.ofReal K ^ q * M := by gcongr
      _ = ENNReal.ofReal (K ^ q * M.toReal) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos hK,
            ENNReal.ofReal_toReal hMtop.ne]


/-- **T13-ACM: `T15ConvCoreMomentsField`**, the form `t15conv_cappedSpanFieldC` consumes (the
cores of `D` normalized by the rescaling profile `c` of `E`, `κ = 1`), from the A-form transfer
bundle, Theorem 11.1(1) (`UniformEstimates`) and the full-annulus prelimit input. Corollary 13.9
(`t13acm_pairCor139A`) supplies `c₀ D ≤ E`, which compares `D`'s normalizer with `c`. -/
theorem t13acm_coreMomentsFieldQ (p : Parameters) (H : XferS11InputsA p)
    (est : UniformEstimates p) (hpre : T13ACMPrelimitAnnulusMomentsQ p) :
    S01.T15ConvCoreMomentsField p := by
  intro D E hD hDpre hE hEpre c _hc0 hc
  obtain ⟨c₀, C₀, hc₀, hlow, -, -⟩ := t13acm_pairCor139A p H est D E hD hDpre hE hEpre
  refine ⟨1, one_pos, t13acm_annulusCoreMoments_of_leQ p H est hpre hD hDpre hc
    (inv_nonneg.mpr hc₀.le) ?_⟩
  filter_upwards [hlow.2] with h hh x y
  have h1 : ENNReal.ofReal c₀ * D h (x, y) ≤ E h (x, y) := hh x y
  calc D h (x, y) = ENNReal.ofReal c₀⁻¹ * (ENNReal.ofReal c₀ * D h (x, y)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₀.le), inv_mul_cancel₀ hc₀.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal c₀⁻¹ * E h (x, y) := by gcongr


end S15

end PositiveQMetric

#print axioms PositiveQMetric.t131mq_cubicalRadius_self
#print axioms PositiveQMetric.t131mq_abs_le_cubicalRadius
#print axioms PositiveQMetric.self_subset_cubThick
#print axioms PositiveQMetric.self_subset_cubThickOpen
#print axioms PositiveQMetric.cubThickOpen_subset_cubThick
#print axioms PositiveQMetric.isOpen_cubThickOpen
#print axioms PositiveQMetric.cubThick_mono
#print axioms PositiveQMetric.mem_cubThick_of_dist_le
#print axioms PositiveQMetric.cubThick_subset_cthickening
#print axioms PositiveQMetric.thickening_subset_cubThickOpen
#print axioms PositiveQMetric.cthickening_subset_cubThick
#print axioms PositiveQMetric.cubThick_cbox
#print axioms PositiveQMetric.cubThick_obox_compl_compl
#print axioms PositiveQMetric.t131m_localCoreExcess_le_liminfQ
#print axioms PositiveQMetric.t131m_bufCoreOfCodeQ_nullMeasurable
#print axioms PositiveQMetric.t131m_prelimitCoreQ_eq_code
#print axioms PositiveQMetric.t131m_prelimitCoreQ_aemeasurable
#print axioms PositiveQMetric.t131m_coreOfCode_le_liminfQ
#print axioms PositiveQMetric.t131m_limitPassageInput_of_prelimitQ
#print axioms PositiveQMetric.t131m_t21r4Input_of_prelimitQ
#print axioms PositiveQMetric.t131m_chainCoreMoments_canonical_of_prelimitQ
#print axioms PositiveQMetric.S15.t13acm_prelimitCoreQ_eq
#print axioms PositiveQMetric.S15.t13acm_prelimitAnnulus_of_t131mQ
#print axioms PositiveQMetric.S15.t13acm_limitPassageQ
#print axioms PositiveQMetric.S15.t13acm_unitCoreMoments_unifQ
#print axioms PositiveQMetric.S15.t13acm_annulusCoreMoments_of_leQ
#print axioms PositiveQMetric.S15.t13acm_coreMomentsFieldQ
