import PositiveQMetric.S20.CertifiedCost
import PositiveQMetric.S20.ObstacleInternal
import PositiveQMetric.S20.MissedBoxes
import PositiveQMetric.S20.Anchors

/-!
# The window fiber of SV-20.3 as an obstacle family (SV-20.7 adapter)

Lemma 13.39, paper pp. 89–90, text lines 4736–4770. For a code `c = (α, t₋, t₊)` of the
geometric obstacle class (port = quotient image of the compact band `Kp`), the relevant
old trace is its Euclidean lift in a compact buffer `K₂` (where the cutoff `χ` is one),
the windows are the lifts of the open time windows `(t± - h, t± + h)`, and the anchors are
the lifts of `α(t±)`. This file proves the per-obstacle fields of `S20ObstacleFamily` for
codes of the internal-speed fiber.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP (Rd)

namespace PositiveQMetric

section WindowFamily

variable {d : ℕ} {A M a β h τ : ℝ} {hA : 0 ≤ A} {χ : C(CollapsedAnnulus d, ℝ)}

/-- Lifts of port points lie in the compact port band. -/
theorem annulusPortLift_mem {K : Set (Space d)} (hK : IsCompact K) (hKO : K ⊆ s20Annulus d)
    (y : annulusPort K) : (annulusPortLift hK hKO y : Space d) ∈ K :=
  ((isEmbedding_annulusQuotient hK hKO).toHomeomorph.symm y).property

/-- The open time window of a center. -/
def s20WinTimes (A h t : ℝ) : Set (Icc (0 : ℝ) A) := {s | t - h < (s : ℝ) ∧ (s : ℝ) < t + h}

theorem isOpen_s20WinTimes (A h t : ℝ) : IsOpen (s20WinTimes A h t) :=
  (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)

/-- The relevant old trace of a code in the buffer `K₂`. -/
def s20CodeTrace (K₂ : Set (Space d)) (c : ObstacleCode A (CollapsedAnnulus d)) :
    Set (Space d) :=
  K₂ ∩ annulusQuotient ⁻¹' range c.1

/-- The lift of an open window of a code. -/
def s20CodeWindow (A h : ℝ) (K₂ : Set (Space d)) (c : ObstacleCode A (CollapsedAnnulus d))
    (i : Bool) : Set (Space d) :=
  K₂ ∩ annulusQuotient ⁻¹' (c.1 '' s20WinTimes A h (obstacleCenter c i))

open Classical in
/-- The anchor of a window: the lift of `α(t±)` (any default off the port). -/
def s20CodeAnchor {Kp : Set (Space d)} (hKp : IsCompact Kp) (hKpO : Kp ⊆ s20Annulus d)
    (hA : 0 ≤ A) (h : ℝ) (c : ObstacleCode A (CollapsedAnnulus d)) (i : Bool) : Space d :=
  if hm : obstacleWindowEval hA h c i 0 ∈ annulusPort Kp then
    (annulusPortLift hKp hKpO ⟨_, hm⟩ : Space d)
  else 0

variable {Kp K₂ : Set (Space d)} (hKp : IsCompact Kp) (hKpO : Kp ⊆ s20Annulus d)

/-- Injectivity of a class code at times spent in the buffer. -/
theorem s20_code_injOn (hχ : ∀ x ∈ K₂, χ (annulusQuotient x) = 1) (hβ : 0 < β)
    {c : ObstacleCode A (CollapsedAnnulus d)}
    (hc : c ∈ obstacleClass A M a β h τ hA χ (annulusPort Kp)) :
    InjOn c.1 (c.1 ⁻¹' (annulusQuotient '' K₂)) := by
  intro s hs t ht heq
  obtain ⟨x, hx, hxs⟩ := hs
  obtain ⟨y, hy, hyt⟩ := ht
  exact obstacleClass_injective_on_cutoff_one hc hβ (hxs ▸ hχ x hx) (hyt ▸ hχ y hy) heq

/-- Unique time of a trace point. -/
theorem s20_code_time_unique (hχ : ∀ x ∈ K₂, χ (annulusQuotient x) = 1) (hβ : 0 < β)
    {c : ObstacleCode A (CollapsedAnnulus d)}
    (hc : c ∈ obstacleClass A M a β h τ hA χ (annulusPort Kp)) {x : Space d} (hx : x ∈ K₂)
    {s t : Icc (0 : ℝ) A} (hs : c.1 s = annulusQuotient x) (ht : c.1 t = annulusQuotient x) :
    s = t :=
  s20_code_injOn (M := M) (a := a) (τ := τ) (hA := hA) (Kp := Kp) hχ hβ hc
    ⟨x, hx, hs.symm⟩ ⟨x, hx, ht.symm⟩ (hs.trans ht.symm)

theorem isClosed_s20CodeTrace (hK₂ : IsCompact K₂) (c : ObstacleCode A (CollapsedAnnulus d)) :
    IsClosed (s20CodeTrace K₂ c) :=
  hK₂.isClosed.inter ((isCompact_range c.1.continuous).isClosed.preimage
    (collapseMap_lipschitz (s20Annulus d)ᶜ).continuous)

theorem s20CodeTrace_embedded (hK₂ : IsCompact K₂) (hK₂O : K₂ ⊆ s20Annulus d)
    (hχ : ∀ x ∈ K₂, χ (annulusQuotient x) = 1) (hβ : 0 < β)
    {c : ObstacleCode A (CollapsedAnnulus d)}
    (hc : c ∈ obstacleClass A M a β h τ hA χ (annulusPort Kp)) :
    Appendix.IsEmbeddedIntervalSubset (s20CodeTrace K₂ c) :=
  isEmbeddedIntervalSubset_quotient_trace annulusQuotient
    (collapseMap_lipschitz (s20Annulus d)ᶜ).continuous hK₂ (isEmbedding_annulusQuotient hK₂ hK₂O)
    c.1 (s20_code_injOn (Kp := Kp) hχ hβ hc)

theorem s20CodeWindow_sub (c : ObstacleCode A (CollapsedAnnulus d)) (i : Bool) :
    s20CodeWindow A h K₂ c i ⊆ s20CodeTrace K₂ c := fun x hx =>
  ⟨hx.1, by obtain ⟨s, -, hs⟩ := hx.2; exact ⟨s, hs⟩⟩

/-- The forbidden part of the trace outside an open window is closed. -/
theorem isClosed_s20Code_forbidden (hK₂ : IsCompact K₂)
    (hχ : ∀ x ∈ K₂, χ (annulusQuotient x) = 1) (hβ : 0 < β)
    {c : ObstacleCode A (CollapsedAnnulus d)}
    (hc : c ∈ obstacleClass A M a β h τ hA χ (annulusPort Kp)) (i : Bool) :
    IsClosed (s20CodeTrace K₂ c \ s20CodeWindow A h K₂ c i) := by
  have heq : s20CodeTrace K₂ c \ s20CodeWindow A h K₂ c i =
      K₂ ∩ annulusQuotient ⁻¹' (c.1 '' (s20WinTimes A h (obstacleCenter c i))ᶜ) := by
    ext x
    constructor
    · rintro ⟨⟨hxK, s, hs⟩, hxW⟩
      refine ⟨hxK, s, fun hsW => hxW ⟨hxK, s, hsW, hs⟩, hs⟩
    · rintro ⟨hxK, s, hsW, hs⟩
      refine ⟨⟨hxK, s, hs⟩, fun ⟨_, s', hs'W, hs'⟩ => hsW ?_⟩
      have := s20_code_time_unique (M := M) (a := a) (τ := τ) (Kp := Kp) hχ hβ hc hxK hs hs'
      rwa [this]
  rw [heq]
  exact hK₂.isClosed.inter (((isOpen_s20WinTimes A h _).isClosed_compl.isCompact.image
    c.1.continuous).isClosed.preimage (collapseMap_lipschitz (s20Annulus d)ᶜ).continuous)

/-- The two windows are disjoint. -/
theorem s20CodeWindow_disjoint (hχ : ∀ x ∈ K₂, χ (annulusQuotient x) = 1) (hβ : 0 < β)
    (hτ : 0 ≤ τ) {c : ObstacleCode A (CollapsedAnnulus d)}
    (hc : c ∈ obstacleClass A M a β h τ hA χ (annulusPort Kp)) :
    Disjoint (s20CodeWindow A h K₂ c false) (s20CodeWindow A h K₂ c true) := by
  rw [disjoint_left]
  rintro x ⟨hxK, s, hsW, hs⟩ ⟨-, s', hs'W, hs'⟩
  have := s20_code_time_unique (M := M) (a := a) (τ := τ) (Kp := Kp) hχ hβ hc hxK hs hs'
  subst this
  have hsep := hc.2.2.2.1
  simp only [s20WinTimes, mem_ofPred_eq] at hsW hs'W
  linarith [hsW.2, hs'W.1]

/-- The anchor of a class code is the lift of its center, lies in the port band and in
its open window. -/
theorem s20CodeAnchor_spec (hKpK₂ : Kp ⊆ K₂) (hh : 0 < h)
    {c : ObstacleCode A (CollapsedAnnulus d)}
    (hc : c ∈ obstacleClass A M a β h τ hA χ (annulusPort Kp)) (i : Bool) :
    s20CodeAnchor hKp hKpO hA h c i ∈ Kp ∧
      s20CodeAnchor hKp hKpO hA h c i ∈ s20CodeWindow A h K₂ c i := by
  have hmem : obstacleWindowEval hA h c i 0 ∈ annulusPort Kp :=
    hc.2.2.2.2 i ⟨0, by norm_num, by norm_num⟩
  have hdef : s20CodeAnchor hKp hKpO hA h c i =
      (annulusPortLift hKp hKpO ⟨_, hmem⟩ : Space d) := by
    unfold s20CodeAnchor
    rw [dif_pos hmem]
  have hq : annulusQuotient (s20CodeAnchor hKp hKpO hA h c i) =
      obstacleWindowEval hA h c i 0 := by
    rw [hdef, annulusQuotient_annulusPortLift]
  have heval := obstacleClass_windowEval_eq hc hh.le i ⟨0, by norm_num, by norm_num⟩
  have hKp' : s20CodeAnchor hKp hKpO hA h c i ∈ Kp := hdef ▸ annulusPortLift_mem hKp hKpO _
  refine ⟨hKp', hKpK₂ hKp', _, ?_, (hq.trans heval).symm⟩
  simp only [s20WinTimes, mem_ofPred_eq, mul_zero, add_zero]
  constructor <;> linarith

/-- Every point of the collapsed annulus is the class of some ambient point. -/
theorem s20_exists_quotient_preimage (y : CollapsedAnnulus d) : ∃ x : Space d,
    annulusQuotient x = y :=
  collapseMap_surjective _ y

/-- Near the routing region, quotient closeness is Euclidean closeness inside the buffer. -/
theorem s20_quotient_close {K₂ Ω : Set (Space d)} {m : ℝ}
    (hmargin : ∀ x, (∃ z ∈ Ω, dist x z < m) →
      Metric.ball x m ⊆ K₂ ∧ m ≤ Metric.infDist x (s20Annulus d)ᶜ)
    {x y : Space d} (hx : ∃ z ∈ Ω, dist x z < m) {ε : ℝ} (hεm : ε ≤ m)
    (hxy : dist (annulusQuotient x) (annulusQuotient y) < ε) : dist x y < ε ∧ y ∈ K₂ := by
  obtain ⟨hball, hinf⟩ := hmargin x hx
  rw [collapsed_annulus_dist_formula] at hxy
  have hxy' : dist x y < ε := by
    rcases min_lt_iff.mp hxy with h | h
    · exact h
    · have := Metric.infDist_nonneg (x := y) (s := (s20Annulus d)ᶜ)
      linarith
  exact ⟨hxy', hball (by rw [Metric.mem_ball, dist_comm]; linarith)⟩

/-- Upper semicontinuity of the relevant trace near the routing region. -/
theorem s20_code_trace_usc {K₂ Ω : Set (Space d)} {m : ℝ} (hm : 0 < m)
    (hmargin : ∀ x, (∃ z ∈ Ω, dist x z < m) →
      Metric.ball x m ⊆ K₂ ∧ m ≤ Metric.infDist x (s20Annulus d)ᶜ)
    (S : Set (ObstacleCode A (CollapsedAnnulus d))) (o : ObstacleCode A (CollapsedAnnulus d))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ o' in 𝓝[S] o, ∀ x ∈ s20CodeTrace K₂ o',
      (∃ y ∈ s20CodeTrace K₂ o, dist x y < δ) ∨ ∀ z ∈ Ω, m ≤ dist x z := by
  set ε := min δ m with hε
  have hεpos : 0 < ε := lt_min hδ hm
  have hnhds : {o' : ObstacleCode A (CollapsedAnnulus d) | dist o'.1 o.1 < ε} ∈ 𝓝 o :=
    (continuous_fst.dist continuous_const).isOpen_preimage _ isOpen_Iio |>.mem_nhds
      (by simp [hεpos])
  filter_upwards [nhdsWithin_le_nhds hnhds] with o' ho' x hx
  by_cases hnear : ∃ z ∈ Ω, dist x z < m
  · left
    obtain ⟨hxK, s, hs⟩ := hx
    obtain ⟨y, hy⟩ := s20_exists_quotient_preimage (o.1 s)
    have hq : dist (annulusQuotient x) (annulusQuotient y) < ε := by
      rw [← hs, hy]
      exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist s) ho'
    obtain ⟨hxy, hyK⟩ := s20_quotient_close hmargin hnear (min_le_right _ _) hq
    exact ⟨y, ⟨hyK, s, hy.symm⟩, lt_of_lt_of_le hxy (min_le_left _ _)⟩
  · right
    push Not at hnear
    exact hnear

/-- Upper semicontinuity of the forbidden trace outside a moving open window. -/
theorem s20_code_forbidden_usc {K₂ Ω : Set (Space d)} {m : ℝ} (hm : 0 < m)
    (hmargin : ∀ x, (∃ z ∈ Ω, dist x z < m) →
      Metric.ball x m ⊆ K₂ ∧ m ≤ Metric.infDist x (s20Annulus d)ᶜ)
    {Kp : Set (Space d)} (hχ : ∀ x ∈ K₂, χ (annulusQuotient x) = 1) (hβ : 0 < β)
    (hh : 0 < h) (S : Set (ObstacleCode A (CollapsedAnnulus d)))
    {o : ObstacleCode A (CollapsedAnnulus d)}
    (ho : o ∈ obstacleClass A M a β h τ hA χ (annulusPort Kp)) (i : Bool) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ o' in 𝓝[S] o, ∀ x ∈ s20CodeTrace K₂ o' \ s20CodeWindow A h K₂ o' i,
      (∃ y ∈ s20CodeTrace K₂ o \ s20CodeWindow A h K₂ o i, dist x y < δ) ∨
        ∀ z ∈ Ω, m ≤ dist x z := by
  set ε := min δ m with hε
  have hεpos : 0 < ε := lt_min hδ hm
  -- uniform continuity of the limiting curve
  have huc := CompactSpace.uniformContinuous_of_continuous o.1.continuous
  obtain ⟨κ, hκ, hκuc⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (by positivity)
  have hnhds₁ : {o' : ObstacleCode A (CollapsedAnnulus d) | dist o'.1 o.1 < ε / 2} ∈ 𝓝 o :=
    (continuous_fst.dist continuous_const).isOpen_preimage _ isOpen_Iio |>.mem_nhds
      (by simp [hεpos])
  have hnhds₂ : {o' : ObstacleCode A (CollapsedAnnulus d) |
      |obstacleCenter o' i - obstacleCenter o i| < κ} ∈ 𝓝 o :=
    (((continuous_obstacleCenter i).sub continuous_const).abs).isOpen_preimage _ isOpen_Iio
      |>.mem_nhds (by simp [hκ])
  have hcb := ho.2.2.1 i
  filter_upwards [nhdsWithin_le_nhds hnhds₁, nhdsWithin_le_nhds hnhds₂] with o' ho'₁ ho'₂ x hx
  by_cases hnear : ∃ z ∈ Ω, dist x z < m
  · left
    obtain ⟨⟨hxK, s, hs⟩, hxW⟩ := hx
    have hsW' : s ∉ s20WinTimes A h (obstacleCenter o' i) := fun hsW => hxW ⟨hxK, s, hsW, hs⟩
    set c := obstacleCenter o i
    set c' := obstacleCenter o' i
    simp only [s20WinTimes, mem_ofPred_eq, not_and_or, not_lt] at hsW'
    -- a nearby time outside the limiting open window
    obtain ⟨s', hs'W, hss'⟩ : ∃ s' : Icc (0 : ℝ) A, s' ∉ s20WinTimes A h c ∧
        dist s s' < κ := by
      by_cases hsin : s ∈ s20WinTimes A h c
      · simp only [s20WinTimes, mem_ofPred_eq] at hsin
        have hcc := abs_lt.mp ho'₂
        rcases hsW' with h1 | h1
        · refine ⟨⟨c - h, by linarith [hcb.1], by linarith [hcb.2]⟩, ?_, ?_⟩
          · simp [s20WinTimes]
          · rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
            constructor <;> simp only <;> linarith
        · refine ⟨⟨c + h, by linarith [hcb.1], by linarith [hcb.2]⟩, ?_, ?_⟩
          · simp [s20WinTimes]
          · rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
            constructor <;> simp only <;> linarith
      · exact ⟨s, hsin, by rw [dist_self]; exact hκ⟩
    obtain ⟨y, hy⟩ := s20_exists_quotient_preimage (o.1 s')
    have hq : dist (annulusQuotient x) (annulusQuotient y) < ε := by
      rw [← hs, hy]
      calc dist (o'.1 s) (o.1 s') ≤ dist (o'.1 s) (o.1 s) + dist (o.1 s) (o.1 s') :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 :=
            add_lt_add (lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist s) ho'₁) (hκuc hss')
        _ = ε := by ring
    obtain ⟨hxy, hyK⟩ := s20_quotient_close hmargin hnear (min_le_right _ _) hq
    refine ⟨y, ⟨⟨hyK, s', hy.symm⟩, ?_⟩, lt_of_lt_of_le hxy (min_le_left _ _)⟩
    rintro ⟨-, s'', hs''W, hs''⟩
    have := s20_code_time_unique (M := M) (a := a) (τ := τ) (Kp := Kp) hχ hβ ho hyK hs''
      hy.symm
    exact hs'W (this ▸ hs''W)
  · right
    push Not at hnear
    exact hnear

open Classical in
/-- The lifted window curve of a code, in affine window time `u ∈ [-1,1]`. -/
def s20CodeWinCurve {Kp : Set (Space d)} (hKp : IsCompact Kp) (hKpO : Kp ⊆ s20Annulus d)
    (hA : 0 ≤ A) (h : ℝ) (c : ObstacleCode A (CollapsedAnnulus d)) (i : Bool) (u : ℝ) :
    Space d :=
  if hm : obstacleWindowEval hA h c i u ∈ annulusPort Kp then
    (annulusPortLift hKp hKpO ⟨_, hm⟩ : Space d)
  else 0

theorem s20CodeWinCurve_zero {Kp : Set (Space d)} (hKp : IsCompact Kp)
    (hKpO : Kp ⊆ s20Annulus d) (c : ObstacleCode A (CollapsedAnnulus d)) (i : Bool) :
    s20CodeWinCurve hKp hKpO hA h c i 0 = s20CodeAnchor hKp hKpO hA h c i := rfl

theorem s20CodeWinCurve_spec {Kp : Set (Space d)} (hKp : IsCompact Kp)
    (hKpO : Kp ⊆ s20Annulus d) {c : ObstacleCode A (CollapsedAnnulus d)}
    (hc : c ∈ obstacleClass A M a β h τ hA χ (annulusPort Kp)) (i : Bool) {u : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1) :
    s20CodeWinCurve hKp hKpO hA h c i u ∈ Kp ∧
      annulusQuotient (s20CodeWinCurve hKp hKpO hA h c i u) = obstacleWindowEval hA h c i u ∧
      ∃ hm : obstacleWindowEval hA h c i u ∈ annulusPort Kp,
        s20CodeWinCurve hKp hKpO hA h c i u = (annulusPortLift hKp hKpO ⟨_, hm⟩ : Space d) := by
  have hm : obstacleWindowEval hA h c i u ∈ annulusPort Kp := hc.2.2.2.2 i ⟨u, hu⟩
  have hdef : s20CodeWinCurve hKp hKpO hA h c i u =
      (annulusPortLift hKp hKpO ⟨_, hm⟩ : Space d) := by
    unfold s20CodeWinCurve
    rw [dif_pos hm]
  refine ⟨hdef ▸ annulusPortLift_mem hKp hKpO _, ?_, hm, hdef⟩
  rw [hdef, annulusQuotient_annulusPortLift]

/-- Uniform convergence of the moving window evaluations. -/
theorem s20_windowEval_tendstoUniformly {o : ObstacleCode A (CollapsedAnnulus d)}
    {os : ℕ → ObstacleCode A (CollapsedAnnulus d)} (hos : Tendsto os atTop (𝓝 o))
    (i : Bool) :
    TendstoUniformly (fun n u => obstacleWindowEval hA h (os n) i u)
      (fun u => obstacleWindowEval hA h o i u) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  -- uniform continuity of the extended limiting curve
  have huc : UniformContinuous (IccExtend hA o.1) :=
    (CompactSpace.uniformContinuous_of_continuous o.1.continuous).comp
      (LipschitzWith.projIcc hA).uniformContinuous
  obtain ⟨κ, hκ, hκuc⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (by positivity)
  have h1 : ∀ᶠ n in atTop, dist (os n).1 o.1 < ε / 2 :=
    ((continuous_fst.tendsto o).comp hos).eventually (Metric.ball_mem_nhds _ (by positivity))
  have h2 : ∀ᶠ n in atTop, dist (obstacleCenter (os n) i) (obstacleCenter o i) < κ / (|h| + 1) :=
    (((continuous_obstacleCenter i).tendsto o).comp hos).eventually
      (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [h1, h2] with n hn1 hn2 u
  unfold obstacleWindowEval
  rw [dist_comm]
  calc dist (IccExtend hA (os n).1 (obstacleCenter (os n) i + h * u))
        (IccExtend hA o.1 (obstacleCenter o i + h * u))
      ≤ dist (IccExtend hA (os n).1 (obstacleCenter (os n) i + h * u))
          (IccExtend hA o.1 (obstacleCenter (os n) i + h * u)) +
        dist (IccExtend hA o.1 (obstacleCenter (os n) i + h * u))
          (IccExtend hA o.1 (obstacleCenter o i + h * u)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        apply add_lt_add
        · simp only [IccExtend_apply]
          exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist _) hn1
        · apply hκuc
          rw [Real.dist_eq, show obstacleCenter (os n) i + h * u - (obstacleCenter o i + h * u) =
            obstacleCenter (os n) i - obstacleCenter o i by ring, ← Real.dist_eq]
          have : κ / (|h| + 1) ≤ κ := div_le_self hκ.le (by linarith [abs_nonneg h])
          linarith
    _ = ε := by ring

/-- The internal-speed window fiber of SV-20.3 as a set of codes. -/
def s20Fiber (E : ExtMetric (Space d)) {Kp : Set (Space d)} (hKp : IsCompact Kp)
    (hKpO : Kp ⊆ s20Annulus d) (A M a β h τ : ℝ) (hA : 0 ≤ A) (χ : C(CollapsedAnnulus d, ℝ))
    (hh : 0 ≤ h) : Set (ObstacleCode A (CollapsedAnnulus d)) :=
  Subtype.val '' obstacleWindowFiber (A := A) (M := M) (a := a) (β := β) (τ := τ) (hA := hA)
    (χ := χ) (B := annulusPort Kp) (obstaclePortInternal E hKp hKpO) hh

/-- Window curves of fiber codes are `E`-Lipschitz with constant `h` in affine time. -/
theorem s20CodeWinCurve_lip (E : ExtMetric (Space d)) {Kp : Set (Space d)} (hKp : IsCompact Kp)
    (hKpO : Kp ⊆ s20Annulus d) (hh : 0 < h) {o : ObstacleCode A (CollapsedAnnulus d)}
    (ho : o ∈ s20Fiber E hKp hKpO A M a β h τ hA χ hh.le) (i : Bool) {u u' : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1) (hu' : u' ∈ Icc (-1 : ℝ) 1) :
    E (s20CodeWinCurve hKp hKpO hA h o i u, s20CodeWinCurve hKp hKpO hA h o i u') ≤
      ENNReal.ofReal (h * dist u u') := by
  obtain ⟨c, hc, rfl⟩ := ho
  have hspeed := (obstacleWindowFiber_iff_affine_speed _ hh.le c).mp hc i ⟨u, hu⟩ ⟨u', hu'⟩
  rw [obstacleWindow_time_dist hh.le] at hspeed
  obtain ⟨-, -, hm, hdef⟩ := s20CodeWinCurve_spec (M := M) (a := a) (β := β) (τ := τ) (χ := χ)
    hKp hKpO c.property i hu
  obtain ⟨-, -, hm', hdef'⟩ := s20CodeWinCurve_spec (M := M) (a := a) (β := β) (τ := τ) (χ := χ)
    hKp hKpO c.property i hu'
  have hpc : obstaclePortCurve c i u = ⟨_, hm⟩ := Subtype.ext (obstaclePortCurve_coe c i hu)
  have hpc' : obstaclePortCurve c i u' = ⟨_, hm'⟩ := Subtype.ext (obstaclePortCurve_coe c i hu')
  rw [hpc, hpc'] at hspeed
  rw [hdef, hdef']
  exact (E.le_internal (s20Annulus d) _).trans hspeed

/-- The inverse modulus of fiber window curves, from (13.34) with `χ = 1` on the port. -/
theorem s20CodeWinCurve_inv {Kp : Set (Space d)} (hKp : IsCompact Kp)
    (hKpO : Kp ⊆ s20Annulus d) (hχp : ∀ x ∈ Kp, χ (annulusQuotient x) = 1) (hβ : 0 < β)
    (hh : 0 < h) {o : ObstacleCode A (CollapsedAnnulus d)}
    (ho : o ∈ obstacleClass A M a β h τ hA χ (annulusPort Kp)) (i : Bool) {u u' : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1) (hu' : u' ∈ Icc (-1 : ℝ) 1) :
    dist u u' ≤ max 0 (M / h * dist (s20CodeWinCurve hKp hKpO hA h o i u)
      (s20CodeWinCurve hKp hKpO hA h o i u') ^ β) := by
  obtain ⟨hK, hq, -⟩ := s20CodeWinCurve_spec (M := M) (a := a) (β := β) (τ := τ) (χ := χ)
    hKp hKpO ho i hu
  obtain ⟨hK', hq', -⟩ := s20CodeWinCurve_spec (M := M) (a := a) (β := β) (τ := τ) (χ := χ)
    hKp hKpO ho i hu'
  have hmem := obstacleClass_window_time_mem ho hh.le i ⟨u, hu⟩
  have hmem' := obstacleClass_window_time_mem ho hh.le i ⟨u', hu'⟩
  have heval := obstacleClass_windowEval_eq ho hh.le i ⟨u, hu⟩
  have heval' := obstacleClass_windowEval_eq ho hh.le i ⟨u', hu'⟩
  have hinv := ho.2.1 ⟨_, hmem⟩ ⟨_, hmem'⟩
  have hχ1 : χ (o.1 ⟨_, hmem⟩) = 1 := by
    rw [← heval, ← hq]; exact hχp _ hK
  have hχ1' : χ (o.1 ⟨_, hmem'⟩) = 1 := by
    rw [← heval', ← hq']; exact hχp _ hK'
  rw [hχ1, hχ1', one_mul, one_mul, Subtype.dist_eq, obstacleWindow_time_dist hh.le] at hinv
  have hdY : dist (o.1 ⟨_, hmem⟩) (o.1 ⟨_, hmem'⟩) ≤
      dist (s20CodeWinCurve hKp hKpO hA h o i u) (s20CodeWinCurve hKp hKpO hA h o i u') := by
    rw [← heval, ← heval', ← hq, ← hq']
    exact (collapseMap_lipschitz (s20Annulus d)ᶜ).dist_le_mul _ _ |>.trans (by simp)
  rcases le_or_gt 0 M with hM | hM
  · apply le_max_of_le_right
    have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdY hβ.le) hM
    rw [div_mul_eq_mul_div, le_div_iff₀ hh, mul_comm (dist u u')]
    linarith
  · apply le_max_of_le_left
    have h0 : M * dist (o.1 ⟨_, hmem⟩) (o.1 ⟨_, hmem'⟩) ^ β ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hM.le (Real.rpow_nonneg dist_nonneg _)
    nlinarith [dist_nonneg (x := u) (y := u')]

/-- Continuity of a class code's lifted window curve on `[-1,1]`. -/
theorem s20CodeWinCurve_continuousOn {Kp : Set (Space d)} (hKp : IsCompact Kp)
    (hKpO : Kp ⊆ s20Annulus d) {o : ObstacleCode A (CollapsedAnnulus d)}
    (ho : o ∈ obstacleClass A M a β h τ hA χ (annulusPort Kp)) (i : Bool) :
    ContinuousOn (s20CodeWinCurve hKp hKpO hA h o i) (Icc (-1 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_restrict]
  have hm : ∀ u : Icc (-1 : ℝ) 1, obstacleWindowEval hA h o i u ∈ annulusPort Kp :=
    fun u => ho.2.2.2.2 i u
  have hc : Continuous (fun u : Icc (-1 : ℝ) 1 =>
      (⟨obstacleWindowEval hA h o i u, hm u⟩ : annulusPort Kp)) := by
    apply Continuous.subtype_mk
    exact (continuous_obstacleWindowEval_joint hA h i).comp
      (continuous_const.prodMk continuous_subtype_val)
  have heq : (Icc (-1 : ℝ) 1).domRestrict (s20CodeWinCurve hKp hKpO hA h o i) =
      fun u : Icc (-1 : ℝ) 1 =>
        (annulusPortLift hKp hKpO ⟨obstacleWindowEval hA h o i (u : ℝ), hm u⟩ : Space d) := by
    funext u
    show s20CodeWinCurve hKp hKpO hA h o i (u : ℝ) = _
    obtain ⟨-, -, hm', hdef⟩ := s20CodeWinCurve_spec (M := M) (a := a) (β := β) (τ := τ)
      (χ := χ) hKp hKpO ho i u.2
    exact hdef
  rw [heq]
  exact continuous_subtype_val.comp ((continuous_annulusPortLift hKp hKpO).comp hc)

/-- SV-20.1 applied to window curves: moving anchors of fiber codes reach the limiting
anchor at vanishing actual internal cost in any open set containing it. -/
theorem s20_code_anchor_conv (E : LSCMetric (Space d))
    (haccess : BoundedPathGermAccessInput E.toExtMetric) {Kp : Set (Space d)}
    (hKp : IsCompact Kp) (hKpO : Kp ⊆ s20Annulus d)
    (hχp : ∀ x ∈ Kp, χ (annulusQuotient x) = 1) (hβ : 0 < β) (hh : 0 < h)
    {o : ObstacleCode A (CollapsedAnnulus d)}
    (ho : o ∈ s20Fiber E.toExtMetric hKp hKpO A M a β h τ hA χ hh.le) (i : Bool)
    (T : Set (Space d)) (hT : IsOpen T) (hoT : s20CodeAnchor hKp hKpO hA h o i ∈ T)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ o' in 𝓝[s20Fiber E.toExtMetric hKp hKpO A M a β h τ hA χ hh.le] o,
      ∃ h' : s20CodeAnchor hKp hKpO hA h o' i ∈ T,
        E.toExtMetric.internal T (⟨_, h'⟩, ⟨_, hoT⟩) < ENNReal.ofReal ε := by
  set Fib := s20Fiber E.toExtMetric hKp hKpO A M a β h τ hA χ hh.le with hFib
  have hFibC : ∀ {o'}, o' ∈ Fib → o' ∈ obstacleClass A M a β h τ hA χ (annulusPort Kp) := by
    rintro o' ⟨c, -, rfl⟩
    exact c.property
  have hoC := hFibC ho
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨os, hos, hnot⟩ := exists_seq_forall_of_frequently hcon
  obtain ⟨hos', hosF⟩ := tendsto_nhdsWithin_iff.mp hos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hosF
  -- the compact neighbourhood of the limiting anchor
  obtain ⟨r, hr, hballT⟩ := Metric.isOpen_iff.mp hT _ hoT
  set x₀ := s20CodeAnchor hKp hKpO hA h o i
  set K := Metric.closedBall x₀ (r / 2)
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hKT : K ⊆ T := (Metric.closedBall_subset_ball (by linarith)).trans hballT
  -- continuity of the limiting curve at `0`
  have hPc := s20CodeWinCurve_continuousOn (M := M) (a := a) (β := β) (τ := τ) (χ := χ)
    hKp hKpO hoC i
  obtain ⟨h₁', hh₁', hcl⟩ := Metric.continuousWithinAt_iff.mp
    (hPc 0 ⟨by norm_num, by norm_num⟩) (r / 4) (by positivity)
  set h₁ := min (h₁' / 2) 1 with hh₁
  have hh₁pos : 0 < h₁ := lt_min (by positivity) one_pos
  have hh₁le : h₁ ≤ 1 := min_le_right _ _
  have hh₁lt : h₁ < h₁' := by have := min_le_left (h₁' / 2) 1; linarith
  have hsubI : Icc (-h₁) h₁ ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by linarith) hh₁le
  -- the tail of fiber codes and the uniform convergence of their curves
  set os' : ℕ → ObstacleCode A (CollapsedAnnulus d) := fun k => os (k + N₀)
  have hos'F : ∀ k, os' k ∈ Fib := fun k => hN₀ (k + N₀) (Nat.le_add_left _ _)
  have hos'T : Tendsto os' atTop (𝓝 o) := hos'.comp (tendsto_add_atTop_nat N₀)
  have hq := s20_windowEval_tendstoUniformly (hA := hA) (h := h) hos'T i
  let f : ℕ → Icc (-1 : ℝ) 1 → Kp := fun k u =>
    ⟨s20CodeWinCurve hKp hKpO hA h (os' k) i u,
      (s20CodeWinCurve_spec (M := M) (a := a) (β := β) (τ := τ) (χ := χ) hKp hKpO
        (hFibC (hos'F k)) i u.2).1⟩
  let g : Icc (-1 : ℝ) 1 → Kp := fun u =>
    ⟨s20CodeWinCurve hKp hKpO hA h o i u,
      (s20CodeWinCurve_spec (M := M) (a := a) (β := β) (τ := τ) (χ := χ) hKp hKpO hoC i u.2).1⟩
  have hqf : TendstoUniformly (fun k u => annulusQuotient (f k u : Space d))
      (fun u => annulusQuotient (g u : Space d)) atTop := by
    have : (fun k (u : Icc (-1 : ℝ) 1) => annulusQuotient (f k u : Space d)) =
        fun k (u : Icc (-1 : ℝ) 1) => obstacleWindowEval hA h (os' k) i (u : ℝ) := by
      funext k u
      exact (s20CodeWinCurve_spec (M := M) (a := a) (β := β) (τ := τ) (χ := χ) hKp hKpO
        (hFibC (hos'F k)) i u.2).2.1
    have h2 : (fun (u : Icc (-1 : ℝ) 1) => annulusQuotient (g u : Space d)) =
        fun (u : Icc (-1 : ℝ) 1) => obstacleWindowEval hA h o i (u : ℝ) := by
      funext u
      exact (s20CodeWinCurve_spec (M := M) (a := a) (β := β) (τ := τ) (χ := χ) hKp hKpO
        hoC i u.2).2.1
    rw [this, h2]
    exact hq.comp Subtype.val
  have hlift := uniform_lift_annulus_on_compact_buffer hKp hKpO hqf
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformly_iff.mp hlift) (r / 4) (by positivity))
  -- the data of SV-20.1
  set Pn : ℕ → ℝ → Space d := fun k => s20CodeWinCurve hKp hKpO hA h (os' (k + N₁)) i
  set P : ℝ → Space d := s20CodeWinCurve hKp hKpO hA h o i
  have hPK : ∀ k, MapsTo (Pn k) (Icc (-h₁) h₁) K := by
    intro k u hu
    have hu1 := hsubI hu
    have e1 : dist (Pn k u) (P u) < r / 4 := by
      have := hN₁ (k + N₁) (Nat.le_add_left _ _) ⟨u, hu1⟩
      rw [dist_comm]; exact this
    have e2 : dist (P u) x₀ < r / 4 := by
      apply hcl hu1
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    rw [Metric.mem_closedBall]
    linarith [dist_triangle (Pn k u) (P u) x₀]
  have hunif : TendstoUniformlyOn Pn P atTop (Icc (-h₁) h₁) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have := (Metric.tendstoUniformly_iff.mp hlift) δ hδ
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp this
    filter_upwards [eventually_ge_atTop N₂] with k hk u hu
    exact hN₂ (k + N₁) (by omega) ⟨u, hsubI hu⟩
  have hLip : ∀ k, LipschitzOnWith ⟨h, hh.le⟩ (E.toExtMetric.pt ∘ Pn k) (Icc (-h₁) h₁) := by
    intro k u hu u' hu'
    have := s20CodeWinCurve_lip E.toExtMetric hKp hKpO hh (hos'F (k + N₁)) i (hsubI hu)
      (hsubI hu')
    calc edist ((E.toExtMetric.pt ∘ Pn k) u) ((E.toExtMetric.pt ∘ Pn k) u')
        = E.toExtMetric (Pn k u, Pn k u') := rfl
      _ ≤ ENNReal.ofReal (h * dist u u') := this
      _ = _ := by
          rw [ENNReal.ofReal_mul hh.le, edist_dist]
          congr 1
          exact ENNReal.ofReal_eq_coe_nnreal hh.le
  set Mp : ℝ := max 0 (M / h)
  have hMp : 0 ≤ Mp := le_max_left _ _
  let ω : ℝ≥0 → ℝ≥0 := fun t => ⟨Mp * (t : ℝ) ^ β, mul_nonneg hMp (Real.rpow_nonneg t.2 _)⟩
  have hωmono : Monotone ω := fun t t' htt' => by
    change Mp * (t : ℝ) ^ β ≤ Mp * (t' : ℝ) ^ β
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t.2 htt' hβ.le) hMp
  have hωzero : Tendsto ω (𝓝 0) (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    have hc : Continuous (fun t : ℝ≥0 => Mp * (t : ℝ) ^ β) :=
      continuous_const.mul ((Real.continuous_rpow_const hβ.le).comp NNReal.continuous_coe)
    have := hc.tendsto 0
    have h' : Tendsto (fun t : ℝ≥0 => Mp * (t : ℝ) ^ β) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hβ.ne'] using this
    exact h'
  have hinv : ∀ k, ∀ s ∈ Icc (-h₁) h₁, ∀ t ∈ Icc (-h₁) h₁,
      nndist s t ≤ ω (nndist (Pn k s) (Pn k t)) := by
    intro k s hs t ht
    have := s20CodeWinCurve_inv (M := M) (a := a) (τ := τ) hKp hKpO hχp hβ hh
      (hFibC (hos'F (k + N₁))) i (hsubI hs) (hsubI ht)
    rw [← NNReal.coe_le_coe]
    change dist s t ≤ Mp * dist (Pn k s) (Pn k t) ^ β
    refine this.trans (max_le (mul_nonneg hMp (Real.rpow_nonneg dist_nonneg _)) ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
  have hconv := window_anchor_converges E haccess hT hKc hKT hh₁pos ⟨h, hh.le⟩ ω hωmono hωzero
    Pn P hPK hunif hLip hinv
  obtain ⟨k, hk⟩ := (hconv.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  apply hnot (k + N₁ + N₀)
  have hmemT : s20CodeAnchor hKp hKpO hA h (os (k + N₁ + N₀)) i ∈ T :=
    hKT (hPK k ⟨by linarith, hh₁pos.le⟩)
  exact ⟨hmemT, hk⟩

/-- Quotient trace clearance of a box (SV-20.4) gives Euclidean clearance of any mark
inside the box from the lifted trace. -/
theorem s20_mark_clearance_of_box {K₂ B : Set (Space d)} {o : ObstacleCode A (CollapsedAnnulus d)}
    (hB : HasTraceClearance annulusQuotient B o.1) {S : Set (Space d)} (hSB : S ⊆ B) :
    ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ s20CodeTrace K₂ o, δ ≤ dist x y := by
  obtain ⟨δ, hδ, hcl⟩ := hB
  refine ⟨δ, hδ, fun x hx y hy => ?_⟩
  obtain ⟨-, t, ht⟩ := hy
  have := hcl x (hSB hx) t
  rw [ht] at this
  exact (this.trans_le ((collapseMap_lipschitz (s20Annulus d)ᶜ).dist_le_mul x y |>.trans
    (by simp))).le

/-- SV-20.7 for the actual window fiber of SV-20.3: the window-fiber codes form an
obstacle family (`S20ObstacleFamily`), so the certified detour cost is upper
semicontinuous and bounded on the compact fiber, and one `K` bounds an actual protected
replacement for every code. Inputs: Lemma 13.12 (`BoundedPathGermAccessInput`),
Proposition 12.7 (`MetricBallsBoundedInput`, rational density/connectivity). The mark
catalog is the output of SV-20.4–SV-20.5. -/
theorem certified_detour_cost_codes (hd : 3 ≤ d) (E : LSCMetric (Space d))
    (hEuclidean : Continuous E.toExtMetric.val)
    (hbox : S16RationalBufferedBoxInput E.toExtMetric)
    (hdense : S16LocalRationalDensityInput E.toExtMetric)
    (haccess : BoundedPathGermAccessInput E.toExtMetric)
    (hbounded : MetricBallsBoundedInput E.toExtMetric)
    {Kp K₂ Ω : Set (Space d)} (hKp : IsCompact Kp) (hKpO : Kp ⊆ s20Annulus d)
    (hK₂ : IsCompact K₂) (hK₂O : K₂ ⊆ s20Annulus d) (hKpK₂ : Kp ⊆ K₂) (hKpΩ : Kp ⊆ Ω)
    (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) {m : ℝ} (hm : 0 < m)
    (hmargin : ∀ x, (∃ z ∈ Ω, dist x z < m) →
      Metric.ball x m ⊆ K₂ ∧ m ≤ Metric.infDist x (s20Annulus d)ᶜ)
    (hχ : ∀ x ∈ K₂, χ (annulusQuotient x) = 1) (ha : 0 < a) (hβ : 0 < β) (hh : 0 < h)
    (hτ : 0 ≤ τ)
    (Mk : S20MarkCatalog E.toExtMetric Ω (ObstacleCode A (CollapsedAnnulus d))
      (s20Fiber E.toExtMetric hKp hKpO A M a β h τ hA χ hh.le) (s20CodeTrace K₂)) :
    ∃ F : S20ObstacleFamily E.toExtMetric Ω (ObstacleCode A (CollapsedAnnulus d))
        (s20Fiber E.toExtMetric hKp hKpO A M a β h τ hA χ hh.le),
      F.Tr = s20CodeTrace K₂ ∧
      ∃ Mk' : S20MarkCatalog E.toExtMetric Ω (ObstacleCode A (CollapsedAnnulus d))
          (s20Fiber E.toExtMetric hKp hKpO A M a β h τ hA χ hh.le) F.Tr,
      UpperSemicontinuousOn (F.certifiedCost Mk')
        (s20Fiber E.toExtMetric hKp hKpO A M a β h τ hA χ hh.le) ∧
      BddAbove (F.certifiedCost Mk' '' s20Fiber E.toExtMetric hKp hKpO A M a β h τ hA χ hh.le) ∧
      ∃ K : ℝ, ∀ o ∈ s20Fiber E.toExtMetric hKp hKpO A M a β h τ hA χ hh.le,
        ∃ R : S16JoiningArc E.toExtMetric, ∃ zm ∈ F.Wm o, ∃ zp ∈ F.Wp o,
          R.curve 0 = zm ∧ R.curve 1 = zp ∧ R.carrier ⊆ Ω ∧
          (∀ t ∈ Ioo (0 : ℝ) 1, R.curve t ∉ F.Tr o) ∧
          (∃ j, (Mk'.m j).curve '' Icc (Mk'.u j) (Mk'.v j) ⊆ R.carrier) ∧
          E.toExtMetric.len R.curve 0 1 ≤ ENNReal.ofReal K := by
  set Fib := s20Fiber E.toExtMetric hKp hKpO A M a β h τ hA χ hh.le
  have hFibC : ∀ {o}, o ∈ Fib → o ∈ obstacleClass A M a β h τ hA χ (annulusPort Kp) := by
    rintro o ⟨c, -, rfl⟩
    exact c.property
  have hχp : ∀ x ∈ Kp, χ (annulusQuotient x) = 1 := fun x hx => hχ x (hKpK₂ hx)
  have hns : ∀ o ∈ Fib, ∀ i, E.toExtMetric.Nonsingular (s20CodeAnchor hKp hKpO hA h o i) := by
    intro o ho i
    have hoC := hFibC ho
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h12 : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    refine ⟨s20CodeWinCurve hKp hKpO hA h o i (1 / 2), ?_, ?_⟩
    · intro heq
      obtain ⟨hK0, hq0, -⟩ := s20CodeWinCurve_spec (M := M) (a := a) (β := β) (τ := τ)
        (χ := χ) hKp hKpO hoC i h0
      obtain ⟨hK1, hq1, -⟩ := s20CodeWinCurve_spec (M := M) (a := a) (β := β) (τ := τ)
        (χ := χ) hKp hKpO hoC i h12
      have e0 := obstacleClass_windowEval_eq hoC hh.le i ⟨0, h0⟩
      have e1 := obstacleClass_windowEval_eq hoC hh.le i ⟨1 / 2, h12⟩
      rw [s20CodeWinCurve_zero] at hq0 hK0
      have hx : s20CodeAnchor hKp hKpO hA h o i ∈ K₂ := hKpK₂ hK0
      have ht := s20_code_time_unique (M := M) (a := a) (τ := τ) (Kp := Kp) hχ hβ hoC hx
        (e0.symm.trans hq0.symm) (heq ▸ (e1.symm.trans hq1.symm))
      have := congrArg Subtype.val ht
      simp only at this
      linarith
    · have := s20CodeWinCurve_lip E.toExtMetric hKp hKpO hh ho i h0 h12
      rw [s20CodeWinCurve_zero] at this
      exact this.trans_lt ENNReal.ofReal_lt_top
  let F : S20ObstacleFamily E.toExtMetric Ω (ObstacleCode A (CollapsedAnnulus d)) Fib :=
    { Tr := s20CodeTrace K₂
      Wm := fun o => s20CodeWindow A h K₂ o false
      Wp := fun o => s20CodeWindow A h K₂ o true
      am := fun o => s20CodeAnchor hKp hKpO hA h o false
      ap := fun o => s20CodeAnchor hKp hKpO hA h o true
      Z := s20CodeTrace K₂
      hTr := fun o _ => isClosed_s20CodeTrace hK₂ o
      hZ := fun o ho => s20CodeTrace_embedded hK₂ hK₂O hχ hβ (hFibC ho)
      hTrZ := fun o _ => inter_subset_left
      hWm := fun o _ => s20CodeWindow_sub o false
      hWp := fun o _ => s20CodeWindow_sub o true
      hFm := fun o ho => isClosed_s20Code_forbidden hK₂ hχ hβ (hFibC ho) false
      hFp := fun o ho => isClosed_s20Code_forbidden hK₂ hχ hβ (hFibC ho) true
      hWmWp := fun o ho => s20CodeWindow_disjoint hχ hβ hτ (hFibC ho)
      ham := fun o ho => (s20CodeAnchor_spec hKp hKpO hKpK₂ hh (hFibC ho) false).2
      hap := fun o ho => (s20CodeAnchor_spec hKp hKpO hKpK₂ hh (hFibC ho) true).2
      hamΩ := fun o ho => hKpΩ (s20CodeAnchor_spec (K₂ := K₂) hKp hKpO hKpK₂ hh
        (hFibC ho) false).1
      hapΩ := fun o ho => hKpΩ (s20CodeAnchor_spec (K₂ := K₂) hKp hKpO hKpK₂ hh
        (hFibC ho) true).1
      hnsm := fun o ho => hns o ho false
      hnsp := fun o ho => hns o ho true
      margin := m
      margin_pos := hm
      trace_usc := fun o _ δ hδ => s20_code_trace_usc hm hmargin Fib o hδ
      forbm_usc := fun o ho δ hδ => s20_code_forbidden_usc hm hmargin hχ hβ hh Fib
        (hFibC ho) false hδ
      forbp_usc := fun o ho δ hδ => s20_code_forbidden_usc hm hmargin hχ hβ hh Fib
        (hFibC ho) true hδ
      anchor_m := fun o ho T hT hoT ε hε =>
        s20_code_anchor_conv E haccess hKp hKpO hχp hβ hh ho false T hT hoT hε
      anchor_p := fun o ho T hT hoT ε hε => by
        filter_upwards [s20_code_anchor_conv E haccess hKp hKpO hχp hβ hh ho true T hT hoT hε]
          with o' ⟨h', hlt⟩
        exact ⟨h', by rw [E.toExtMetric.internal_comm]; exact hlt⟩ }
  have hFib : IsCompact Fib :=
    isCompact_internalObstacleWindowFiber E hbounded haccess hKp hKpO A M a β h τ hA χ ha
      hβ.le hh.le
  exact ⟨F, rfl, Mk, F.certified_detour_cost Mk hd hEuclidean hbox hdense hΩ hΩc hFib⟩

#print axioms s20_code_anchor_conv
#print axioms certified_detour_cost_codes

end WindowFamily

end PositiveQMetric
