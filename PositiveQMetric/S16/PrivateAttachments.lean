import PositiveQMetric.S16.Forest
import PositiveQMetric.S16.Nonseparation
import PositiveQMetric.S16.NonsingularConnectivity
import PositiveQMetric.S16.BoundaryAccess
import PositiveQMetric.S16.TerminalStubs

/-!
# Disjoint private attachments (SV-16.5)

Lemma 13.17, paper pp. 66–67, text lines 3562–3580. The construction
uses the actual `E` metric for every curve and length. Its trial contact is
strictly inside the left stub: the connector starts at an interior
nonsingular point and the parameter-zero point is forbidden. This repairs
the written last-contact argument, which alone yields only `[0,α)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open LQGMetric.MetricGeometry HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

namespace S16JoiningArc
variable {X : Type*} {E : ExtMetric X}

/-- A compact subarc (including a singleton) is an admissible B.8 obstacle. -/
theorem intervalObstacle [TopologicalSpace X] [T2Space X]
    (a : S16JoiningArc E) (hEuclidean : Continuous E.val)
    {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) :
    Appendix.IsEmbeddedIntervalSubset (a.curve '' Icc s t) := by
  let f : C(Icc s t, X) := ⟨fun u => a.curve u,
    continuousOn_iff_continuous_domRestrict.mp
      ((hEuclidean.comp_continuousOn a.isCurve.2).mono (Icc_subset_Icc hs ht))⟩
  have hf : Function.Injective f := by
    intro u v huv
    exact Subtype.ext (a.injective ⟨hs.trans u.2.1, u.2.2.trans ht⟩
      ⟨hs.trans v.2.1, v.2.2.trans ht⟩ huv)
  have hrange : range f = a.curve '' Icc s t := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, u.2, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, rfl⟩
  refine ⟨Icc s t, isCompact_Icc, ?_⟩
  have hc : CompactSpace (Icc s t) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact ⟨(f.continuous.isClosedEmbedding hf).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hrange)⟩

/-- Every point of a nonconstant finite actual arc is nonsingular. -/
theorem nonsingular (a : S16JoiningArc E) {t : ℝ} (ht : t ∈ Icc 0 1) :
    E.Nonsingular (a.curve t) := by
  by_cases ht0 : t = 0
  · subst t
    refine ⟨a.curve 1, ?_, ?_⟩
    · intro heq
      have h := a.injective ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ heq
      norm_num at h
    · exact lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top a.finite (E.le_len a.curve zero_le_one))
  · refine ⟨a.curve 0, ?_, ?_⟩
    · intro heq
      exact ht0 (a.injective ⟨le_rfl, zero_le_one⟩ ht heq).symm
    · rw [ExtMetric.FiniteDist, E.comm]
      exact lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top a.finite ((E.le_len a.curve ht.1).trans
        (curveLength_mono (E.pt ∘ a.curve) le_rfl ht.2)))

/-- The affine parameter subpath retains its exact actual metric length. -/
def subpath (a : S16JoiningArc E) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1)
    (hst : s ≤ t) : Path (E.pt (a.curve s)) (E.pt (a.curve t)) where
  toFun u := E.pt (a.curve (s + (u : ℝ) * (t - s)))
  continuous_toFun := a.isCurve.2.comp_continuous
    (continuous_const.add (continuous_subtype_val.mul continuous_const)) (by
      intro u
      constructor
      · nlinarith [u.2.1]
      · nlinarith [u.2.2])
  source' := by simp
  target' := by simp

theorem subpath_length (a : S16JoiningArc E) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t) :
    pathLength (a.subpath hs ht hst) = E.len a.curve s t := by
  unfold pathLength
  rw [curveLength_congr (Q := (E.pt ∘ a.curve) ∘ fun u => s + u * (t - s))
    (fun u hu => by rw [Path.extend_apply _ hu]; rfl)]
  rw [curveLength_comp_of_continuousOn_monotoneOn _ (φ := fun u : ℝ => s + u * (t - s))
    zero_le_one (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
    (fun u _ v _ huv => by
      dsimp only
      nlinarith [mul_le_mul_of_nonneg_right huv (sub_nonneg.mpr hst)])]
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel]
  rfl

theorem subpath_injective (a : S16JoiningArc E) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s < t) :
    Function.Injective (a.subpath hs ht hst.le) := by
  intro u v huv
  have hm (w : unitInterval) : s + (w : ℝ) * (t - s) ∈ Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [w.2.1, w.2.2]
  have h := a.injective (hm u) (hm v) (congrArg E.val huv)
  apply Subtype.ext
  nlinarith

theorem subpath_range (a : S16JoiningArc E) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t) :
    (E.val '' range (a.subpath hs ht hst)) = a.curve '' Icc s t := by
  ext x
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨s + (u : ℝ) * (t - s), ?_, rfl⟩
    constructor <;> nlinarith [u.2.1, u.2.2]
  · rintro ⟨r, hr, rfl⟩
    by_cases heq : s = t
    · subst t
      have hr' : r = s := le_antisymm hr.2 hr.1
      subst r
      exact ⟨a.subpath hs ht hst 0, mem_range_self 0, by simp [subpath]⟩
    · have hst' : s < t := lt_of_le_of_ne hst heq
      have hts : 0 < t - s := sub_pos.mpr hst'
      let u : unitInterval := ⟨(r - s) / (t - s),
        ⟨div_nonneg (by linarith [hr.1]) hts.le,
          (div_le_one hts).mpr (by linarith [hr.2])⟩⟩
      refine ⟨a.subpath hs ht hst u, mem_range_self u, ?_⟩
      change a.curve (s + (r - s) / (t - s) * (t - s)) = a.curve r
      congr 1
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hst'.ne')]
      ring

/-- Convert an injective finite actual path to the common arc inventory. -/
def ofPath {x y : X} (P : Path (E.pt x) (E.pt y))
    (hP : Function.Injective P) (hf : pathLength P ≠ ∞) : S16JoiningArc E where
  curve := E.val ∘ P.extend
  isCurve := ⟨zero_le_one, P.continuous_extend.continuousOn⟩
  injective := by
    intro s hs t ht hst
    have h : P ⟨s, hs⟩ = P ⟨t, ht⟩ := by
      change E.val (P ⟨s, hs⟩) = E.val (P ⟨t, ht⟩)
      simpa only [Function.comp_apply, Path.extend_apply _ hs, Path.extend_apply _ ht] using hst
    exact congrArg Subtype.val (hP h)
  finite := hf

@[simp] theorem ofPath_zero {x y : X} (P : Path (E.pt x) (E.pt y))
    (hP : Function.Injective P) (hf : pathLength P ≠ ∞) :
    (ofPath P hP hf).curve 0 = x := by simp [ofPath]

@[simp] theorem ofPath_one {x y : X} (P : Path (E.pt x) (E.pt y))
    (hP : Function.Injective P) (hf : pathLength P ≠ ∞) :
    (ofPath P hP hf).curve 1 = y := by simp [ofPath]

theorem ofPath_carrier {x y : X} (P : Path (E.pt x) (E.pt y))
    (hP : Function.Injective P) (hf : pathLength P ≠ ∞) :
    (ofPath P hP hf).carrier = E.val '' range P := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨P ⟨t, ht⟩, mem_range_self _, by simp [ofPath, Path.extend_apply _ ht]⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, t.2, by simp [ofPath, Path.extend_apply _ t.2]⟩

/-- Terminal stubs can be chosen short while remaining in the prescribed
open neighborhood of the port. -/
theorem short_terminal_stub [TopologicalSpace X]
    (a : S16JoiningArc E) (hEuclidean : Continuous E.val)
    {O : Set X} (hO : IsOpen O) (hp : a.curve 1 ∈ O)
    {η : ℝ} (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ MapsTo a.curve (Icc τ 1) O ∧
      E.len a.curve τ 1 < ENNReal.ofReal η := by
  obtain ⟨τ, hτ0, hτ1, hτlen⟩ := s16_exists_short_terminal_stub E a.curve a.isCurve a.finite hη
  have hg : {t : ℝ | a.curve t ∈ O} ∈ 𝓝[Icc (0 : ℝ) 1] 1 :=
    ((hEuclidean.comp_continuousOn a.isCurve.2) 1 ⟨zero_le_one, le_rfl⟩).eventually
      (hO.mem_nhds hp)
  obtain ⟨r, hr, hlocal⟩ := Metric.mem_nhdsWithin_iff.mp hg
  let ε : ℝ := min r 1 / 2
  have hε : 0 < ε := div_pos (lt_min hr zero_lt_one) (by norm_num)
  have hεr : ε < r := by dsimp [ε]; linarith [min_le_left r 1]
  have hε1 : ε < 1 := by dsimp [ε]; linarith [min_le_right r 1]
  refine ⟨max τ (1 - ε), lt_of_lt_of_le hτ0 (le_max_left _ _),
    max_lt hτ1 (by linarith), ?_, ?_⟩
  · intro u hu
    apply hlocal
    refine ⟨?_, ⟨le_trans (le_max_left _ _) hu.1 |>.trans' hτ0.le, hu.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2)]
    have hlow : 1 - ε ≤ u := (le_max_right _ _).trans hu.1
    linarith
  · exact lt_of_le_of_lt (curveLength_mono (E.pt ∘ a.curve) (le_max_left _ _) le_rfl) hτlen

/-- Append the terminal access tail to a bridge which has no other access
contacts. The resulting normalized actual arc has exactly the union image. -/
theorem append_terminal_tail (a e : S16JoiningArc E) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (he : e.curve 1 = a.curve θ)
    (hcontact : ∀ x ∈ e.carrier, x ∈ a.carrier → x = a.curve θ) :
    ∃ b : S16JoiningArc E, b.curve 0 = a.curve 1 ∧ b.curve 1 = e.curve 0 ∧
      b.carrier = e.carrier ∪ a.curve '' Icc θ 1 := by
  let B := e.subpath le_rfl le_rfl zero_le_one
  have hBinj : Function.Injective B := e.subpath_injective le_rfl le_rfl zero_lt_one
  have hBlen : pathLength B ≠ ∞ := by rw [subpath_length]; exact e.finite
  have hBrange : E.val '' range B = e.carrier := e.subpath_range le_rfl le_rfl zero_le_one
  let C : Path (E.pt (a.curve θ)) (E.pt (e.curve 0)) :=
    B.symm.cast (congrArg E.pt he.symm) rfl
  have hCinj : Function.Injective C := hBinj.comp unitInterval.symm_involutive.injective
  have hClen : pathLength C ≠ ∞ := by
    change pathLength B.symm ≠ ∞
    rwa [pathLength_symm]
  have hCrange : E.val '' range C = e.carrier := by
    change E.val '' range B.symm = _
    rwa [Path.symm_range]
  by_cases hθ1 : θ = 1
  · subst θ
    let b := ofPath C hCinj hClen
    refine ⟨b, ofPath_zero _ _ _, ofPath_one _ _ _, ?_⟩
    rw [ofPath_carrier, hCrange]
    apply (union_eq_left.mpr ?_).symm
    rintro x ⟨t, ht, rfl⟩
    have ht1 : t = 1 := le_antisymm ht.2 ht.1
    subst t
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, he⟩
  · have hθlt : θ < 1 := lt_of_le_of_ne hθ.2 hθ1
    let A := (a.subpath hθ.1 le_rfl hθlt.le).symm
    have hAinj : Function.Injective A :=
      (a.subpath_injective hθ.1 le_rfl hθlt).comp unitInterval.symm_involutive.injective
    have hAlen : pathLength A ≠ ∞ := by
      rw [pathLength_symm, subpath_length]
      exact ne_top_of_le_ne_top a.finite (curveLength_mono (E.pt ∘ a.curve) hθ.1 le_rfl)
    have hArange : E.val '' range A = a.curve '' Icc θ 1 := by
      rw [Path.symm_range, subpath_range]
    have hmeet (u v : unitInterval) (huv : A u = C v) : A u = E.pt (a.curve θ) := by
      have hxE : E.val (C v) ∈ e.carrier := hCrange ▸ mem_image_of_mem E.val (mem_range_self v)
      have hxA : E.val (A u) ∈ a.carrier := by
        have hx : E.val (A u) ∈ a.curve '' Icc θ 1 :=
          hArange ▸ mem_image_of_mem E.val (mem_range_self u)
        exact image_mono (Icc_subset_Icc hθ.1 le_rfl) hx
      change E.val (A u) = a.curve θ
      exact (congrArg E.val huv).trans (hcontact _ hxE ((congrArg E.val huv) ▸ hxA))
    let P := A.trans C
    have hPinj := s16_injective_path_trans A C hAinj hCinj hmeet
    have hPlen : pathLength P ≠ ∞ := by
      rw [pathLength_trans]
      exact ENNReal.add_ne_top.mpr ⟨hAlen, hClen⟩
    let b := ofPath P hPinj hPlen
    refine ⟨b, ofPath_zero _ _ _, ofPath_one _ _ _, ?_⟩
    rw [ofPath_carrier, Path.trans_range, image_union, hArange, hCrange, union_comm]

end S16JoiningArc

open HigherDimLFPP

/-- SV-16.5, one private attachment (Lemma 13.17, text lines 3571–3580).
The connector starts at the interior left-stub point `S(α/2)` and avoids the
given finite family of interval obstacles, the compact initial part
`Fa([0,τ])` of its own access arc, the protected/right part `S([α,1])`, and
the singleton `S(0)`. Its last mark contact before its first contact with the
allowed terminal stub `Fa([τ,1])` gives an actual simple bridge `e`. -/
theorem s16_private_attachment_step {d : ℕ} (hd : 3 ≤ d)
    (E : ExtMetric (Rd d)) (hEuclidean : Continuous E.val)
    (hbox : S16RationalBufferedBoxInput E) (hdense : S16LocalRationalDensityInput E)
    {O : Set (Rd d)} (hO : IsOpen O) (hOc : IsConnected O)
    {ι : Type*} (s : Finset ι) (A : ι → Set (Rd d))
    (hA : ∀ k ∈ s, Appendix.IsEmbeddedIntervalSubset (A k))
    (S Fa : S16JoiningArc E) {α τ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hτ : 0 < τ) (hτ1 : τ < 1) (p : Fin d → ℚ) (hp : Fa.curve 1 = ratPt p)
    (hSO : S.curve (α / 2) ∈ O) (hpO : ratPt p ∈ O)
    (hSF : Disjoint S.carrier Fa.carrier)
    (hSA : ∀ k ∈ s, Disjoint S.carrier (A k)) (hFA : ∀ k ∈ s, Disjoint Fa.carrier (A k)) :
    ∃ (θ σ : ℝ) (e : S16JoiningArc E), 0 < θ ∧ θ < α ∧ τ < σ ∧ σ ≤ 1 ∧
      e.curve 0 = S.curve θ ∧ e.curve 1 = Fa.curve σ ∧ e.carrier ⊆ O ∧
      (∀ k ∈ s, Disjoint e.carrier (A k)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, e.curve t ∈ S.carrier → t = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, e.curve t ∈ Fa.carrier → t = 1) := by
  classical
  let A' : ι ⊕ Fin 3 → Set (Rd d) :=
    Sum.elim A ![Fa.curve '' Icc 0 τ, S.curve '' Icc α 1, S.curve '' Icc 0 0]
  let s' : Finset (ι ⊕ Fin 3) := s.disjSum Finset.univ
  have hA' : ∀ k ∈ s', Appendix.IsEmbeddedIntervalSubset (A' k) := by
    intro k hk
    rcases Finset.mem_disjSum.mp hk with ⟨a, ha, rfl⟩ | ⟨b, -, rfl⟩
    · exact hA a ha
    · fin_cases b
      · exact Fa.intervalObstacle hEuclidean le_rfl hτ1.le
      · exact S.intervalObstacle hEuclidean hα.le le_rfl
      · exact S.intervalObstacle hEuclidean le_rfl zero_le_one
  obtain ⟨hGo, hGc⟩ := finiteIntervalObstacle_complement_connected hd hO hOc s' A' hA'
  have hunion : ∀ x, x ∈ (⋃ k ∈ s', A' k) ↔ ((∃ k ∈ s, x ∈ A k) ∨
      x ∈ Fa.curve '' Icc 0 τ ∨ x ∈ S.curve '' Icc α 1 ∨ x ∈ S.curve '' Icc 0 0) := by
    intro x
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨k, hk, hx⟩
      rcases Finset.mem_disjSum.mp hk with ⟨a, ha, rfl⟩ | ⟨b, -, rfl⟩
      · exact Or.inl ⟨a, ha, hx⟩
      · fin_cases b
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr (Or.inl hx))
        · exact Or.inr (Or.inr (Or.inr hx))
    · rintro (⟨a, ha, hx⟩ | hx | hx | hx)
      · exact ⟨Sum.inl a, Finset.mem_disjSum.mpr (Or.inl ⟨a, ha, rfl⟩), hx⟩
      · exact ⟨Sum.inr 0, Finset.mem_disjSum.mpr (Or.inr ⟨0, Finset.mem_univ _, rfl⟩), hx⟩
      · exact ⟨Sum.inr 1, Finset.mem_disjSum.mpr (Or.inr ⟨1, Finset.mem_univ _, rfl⟩), hx⟩
      · exact ⟨Sum.inr 2, Finset.mem_disjSum.mpr (Or.inr ⟨2, Finset.mem_univ _, rfl⟩), hx⟩
  set G : Set (Rd d) := O \ ⋃ k ∈ s', A' k with hGdef
  have hmemG : ∀ x, x ∈ G ↔ x ∈ O ∧ (∀ k ∈ s, x ∉ A k) ∧ x ∉ Fa.curve '' Icc 0 τ ∧
      x ∉ S.curve '' Icc α 1 ∧ x ∉ S.curve '' Icc 0 0 := by
    intro x
    rw [hGdef, Set.mem_sdiff, hunion]
    constructor
    · rintro ⟨hxO, hx⟩
      exact ⟨hxO, fun k hk hxk => hx (Or.inl ⟨k, hk, hxk⟩),
        fun h => hx (Or.inr (Or.inl h)), fun h => hx (Or.inr (Or.inr (Or.inl h))),
        fun h => hx (Or.inr (Or.inr (Or.inr h)))⟩
    · rintro ⟨hxO, h₁, h₂, h₃, h₄⟩
      refine ⟨hxO, ?_⟩
      rintro (⟨k, hk, hxk⟩ | h | h | h)
      · exact h₁ k hk hxk
      · exact h₂ h
      · exact h₃ h
      · exact h₄ h
  have hαmem : α / 2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hx0S : S.curve (α / 2) ∈ S.carrier := ⟨α / 2, hαmem, rfl⟩
  have hx0G : S.curve (α / 2) ∈ G := by
    rw [hmemG]
    refine ⟨hSO, fun k hk hx => Set.disjoint_left.mp (hSA k hk) hx0S hx, ?_, ?_, ?_⟩
    · rintro ⟨u, hu, hux⟩
      exact Set.disjoint_left.mp hSF hx0S ⟨u, ⟨hu.1, hu.2.trans hτ1.le⟩, hux⟩
    · rintro ⟨u, hu, hux⟩
      have h := S.injective ⟨hu.1.trans' hα.le, hu.2⟩ hαmem hux
      linarith [hu.1]
    · rintro ⟨u, hu, hux⟩
      have hu0 : u = 0 := le_antisymm hu.2 hu.1
      subst hu0
      have h := S.injective ⟨le_rfl, zero_le_one⟩ hαmem hux
      linarith
  have hpF : ratPt p ∈ Fa.carrier := ⟨1, ⟨zero_le_one, le_rfl⟩, hp⟩
  have hpG : ratPt p ∈ G := by
    rw [hmemG]
    refine ⟨hpO, fun k hk hx => Set.disjoint_left.mp (hFA k hk) hpF hx, ?_, ?_, ?_⟩
    · rintro ⟨u, hu, hux⟩
      have h := Fa.injective ⟨hu.1, hu.2.trans hτ1.le⟩ ⟨zero_le_one, le_rfl⟩ (hux.trans hp.symm)
      linarith [hu.2]
    · rintro ⟨u, hu, hux⟩
      exact Set.disjoint_left.mp hSF ⟨u, ⟨hα.le.trans hu.1, hu.2⟩, hux⟩ hpF
    · rintro ⟨u, hu, hux⟩
      exact Set.disjoint_left.mp hSF ⟨u, ⟨hu.1, hu.2.trans zero_le_one⟩, hux⟩ hpF
  have hx0ns : E.Nonsingular (S.curve (α / 2)) := S.nonsingular hαmem
  obtain ⟨P, hPG, hPfin⟩ := s16_nonsingular_to_rational_connected E hbox hdense hGo hGc
    ⟨S.curve (α / 2), hx0G⟩ hx0ns p hpG
  let P' : ℝ → Rd d := fun t => E.val (P.extend t)
  have hP' : E.IsCurve P' 0 1 := ⟨zero_le_one, P.continuous_extend.continuousOn⟩
  have hP'fin : E.len P' 0 1 ≠ ∞ := hPfin
  have hP'G : ∀ t, P' t ∈ G := fun t => hPG _
  have hP'0 : P' 0 = S.curve (α / 2) := by simp [P']
  have hP'1 : P' 1 = ratPt p := by simp [P']
  have hSclosed : IsClosed S.carrier := (S.isCompact hEuclidean).isClosed
  have hBcompact : IsCompact (Fa.curve '' Icc τ 1) :=
    isCompact_Icc.image_of_continuousOn
      ((hEuclidean.comp_continuousOn Fa.isCurve.2).mono (Icc_subset_Icc hτ.le le_rfl))
  have hBF : Fa.curve '' Icc τ 1 ⊆ Fa.carrier := image_mono (Icc_subset_Icc hτ.le le_rfl)
  have hSB : Disjoint S.carrier (Fa.curve '' Icc τ 1) := hSF.mono_right hBF
  obtain ⟨e, he0, he1, hecar, hemiss⟩ := s16_normalized_bridge E hEuclidean hP' hP'fin
    hSclosed hBcompact.isClosed hSB (hP'0 ▸ hx0S)
    (hP'1 ▸ hp ▸ ⟨1, ⟨hτ1.le, le_rfl⟩, rfl⟩)
  have heG : e.carrier ⊆ G := by
    intro x hx
    obtain ⟨t, -, rfl⟩ := hecar hx
    exact hP'G t
  obtain ⟨θ, hθ, hθe⟩ := he0
  obtain ⟨σ, hσ, hσe⟩ := he1
  have he0G := heG ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have he1G := heG ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  rw [hmemG] at he0G he1G
  have hθ0 : 0 < θ := by
    rcases lt_or_eq_of_le hθ.1 with h | h
    · exact h
    · exact (he0G.2.2.2.2 ⟨θ, ⟨h.le, h.symm.le⟩, hθe⟩).elim
  have hθα : θ < α := by
    by_contra hn
    exact he0G.2.2.2.1 ⟨θ, ⟨le_of_not_gt hn, hθ.2⟩, hθe⟩
  have hτσ : τ < σ := by
    rcases lt_or_eq_of_le hσ.1 with h | h
    · exact h
    · exact (he1G.2.2.1 ⟨σ, ⟨hτ.le.trans h.le, h.symm.le⟩, hσe⟩).elim
  refine ⟨θ, σ, e, hθ0, hθα, hτσ, hσ.2, hθe.symm, hσe.symm, fun x hx => ((hmemG x).mp (heG hx)).1,
    ?_, ?_, ?_⟩
  · intro k hk
    rw [Set.disjoint_left]
    intro x hx hxk
    exact ((hmemG x).mp (heG hx)).2.1 k hk hxk
  · intro t ht htS
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact h0.symm
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · subst h1
      exact (Set.disjoint_left.mp hSF htS (hBF ⟨σ, hσ, hσe⟩)).elim
    · exact ((hemiss t ⟨h0, h1⟩).1 htS).elim
  · intro t ht htF
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · exact h1
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      exact (Set.disjoint_left.mp hSF ⟨θ, hθ, hθe⟩ htF).elim
    · obtain ⟨u, hu, hue⟩ := htF
      have htG := (hmemG _).mp (heG ⟨t, ht, rfl⟩)
      by_cases huτ : u ≤ τ
      · exact (htG.2.2.1 ⟨u, ⟨hu.1, huτ⟩, hue⟩).elim
      · exact ((hemiss t ⟨h0, h1⟩).2 ⟨u, ⟨le_of_not_ge huτ, hu.2⟩, hue⟩).elim

/-- The literal per-leaf conclusion of SV-16.5. -/
def S16AttachmentProps {d : ℕ} {E : ExtMetric (Rd d)} {I : Type*}
    (O : Set (Rd d)) (S Fa : I → S16JoiningArc E) (α τ θ σ : I → ℝ)
    (e : I → S16JoiningArc E) (i : I) : Prop :=
  0 < θ i ∧ θ i < α i ∧ τ i < σ i ∧ σ i ≤ 1 ∧
    (e i).curve 0 = (S i).curve (θ i) ∧ (e i).curve 1 = (Fa i).curve (σ i) ∧
    (e i).carrier ⊆ O ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (e i).curve t ∈ (S i).carrier → t = 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (e i).curve t ∈ (Fa i).carrier → t = 1) ∧
    (∀ j, j ≠ i → Disjoint (e i).carrier (S j).carrier ∧
      Disjoint (e i).carrier (Fa j).carrier)

/-- SV-16.5 (Lemma 13.17, text lines 3562–3580): for every `κ > 0`, disjoint
private attachments for all leaves. Each `e i` is an actual simple finite `E`
arc from an interior point `S i (θ i)` of the left unprotected stub
(`0 < θ i < α i`) to a point `Fa i (σ i)` of the chosen terminal stub of its own
access arc; the full attachment is `e i` followed by `Fa i` on `[σ i, 1]` to the
port `p i`. The terminal stubs have total original length below `κ / 2`, every
attachment meets its mark only at its initial point and its own access only at
its final point, and attachments miss all other marks, accesses and
attachments. The strict parameter `θ i > 0` uses the repair recorded in
`NonsingularConnectivity` (Proposition 12.7). -/
theorem s16_private_attachments {d : ℕ} (hd : 3 ≤ d)
    (E : ExtMetric (Rd d)) (hEuclidean : Continuous E.val)
    (hbox : S16RationalBufferedBoxInput E) (hdense : S16LocalRationalDensityInput E)
    {O : Set (Rd d)} (hO : IsOpen O) (hOc : IsConnected O)
    {I : Type*} [Fintype I] [DecidableEq I]
    (S Fa : I → S16JoiningArc E) (α : I → ℝ) (hα : ∀ i, 0 < α i ∧ α i < 1)
    (p : I → Fin d → ℚ) (hp : ∀ i, (Fa i).curve 1 = ratPt (p i))
    (hSO : ∀ i, (S i).carrier ⊆ O) (hpO : ∀ i, ratPt (p i) ∈ O)
    (hSS : Pairwise fun i j => Disjoint (S i).carrier (S j).carrier)
    (hFF : Pairwise fun i j => Disjoint (Fa i).carrier (Fa j).carrier)
    (hSF : ∀ i j, Disjoint (S i).carrier (Fa j).carrier)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ (τ θ σ : I → ℝ) (e : I → S16JoiningArc E),
      (∀ i, 0 < τ i ∧ τ i < 1 ∧ MapsTo (Fa i).curve (Icc (τ i) 1) O) ∧
      (∑ i, E.len (Fa i).curve (τ i) 1) < ENNReal.ofReal (κ / 2) ∧
      (∀ i, S16AttachmentProps O S Fa α τ θ σ e i) ∧
      Pairwise (fun i j => Disjoint (e i).carrier (e j).carrier) := by
  classical
  set η : ℝ := κ / (2 * ((Fintype.card I : ℝ) + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hstub := fun i => (Fa i).short_terminal_stub hEuclidean hO
    (show (Fa i).curve 1 ∈ O by rw [hp i]; exact hpO i) hη
  choose τ hτ0 hτ1 hτO hτlen using hstub
  have hsum : (∑ i, E.len (Fa i).curve (τ i) 1) < ENNReal.ofReal (κ / 2) := by
    calc (∑ i, E.len (Fa i).curve (τ i) 1) ≤ ∑ _i : I, ENNReal.ofReal η :=
          Finset.sum_le_sum fun i _ => (hτlen i).le
      _ = ENNReal.ofReal ((Fintype.card I : ℝ) * η) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ < ENNReal.ofReal (κ / 2) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), hηdef]
          have hc : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have hclaim : ∀ t : Finset I, ∃ (θ σ : I → ℝ) (e : I → S16JoiningArc E),
      (∀ i ∈ t, S16AttachmentProps O S Fa α τ θ σ e i) ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (e i).carrier (e j).carrier := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun _ => 0, S, by simp, by simp⟩
    | insert i t hi ih =>
      obtain ⟨θ, σ, e, hprops, hdisj⟩ := ih
      let A : Fin 3 × I → Set (Rd d) := fun k =>
        ![(S k.2).carrier, (Fa k.2).carrier, (e k.2).carrier] k.1
      let s : Finset (Fin 3 × I) :=
        Finset.univ.filter (fun k => k.2 ≠ i ∧ (k.1 = 2 → k.2 ∈ t))
      have hA : ∀ k ∈ s, Appendix.IsEmbeddedIntervalSubset (A k) := by
        rintro ⟨m, j⟩ -
        fin_cases m
        · exact (S j).intervalObstacle hEuclidean le_rfl le_rfl
        · exact (Fa j).intervalObstacle hEuclidean le_rfl le_rfl
        · exact (e j).intervalObstacle hEuclidean le_rfl le_rfl
      have hSA : ∀ k ∈ s, Disjoint (S i).carrier (A k) := by
        rintro ⟨m, j⟩ hk
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        fin_cases m
        · exact hSS (Ne.symm hk.1)
        · exact hSF i j
        · exact ((hprops j (hk.2 rfl)).2.2.2.2.2.2.2.2.2 i (Ne.symm hk.1)).1.symm
      have hFA : ∀ k ∈ s, Disjoint (Fa i).carrier (A k) := by
        rintro ⟨m, j⟩ hk
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        fin_cases m
        · exact (hSF j i).symm
        · exact hFF (Ne.symm hk.1)
        · exact ((hprops j (hk.2 rfl)).2.2.2.2.2.2.2.2.2 i (Ne.symm hk.1)).2.symm
      have hαi := hα i
      obtain ⟨θi, σi, ei, hθ0, hθα, hτσ, hσ1, he0, he1, heO, heA, heS, heF⟩ :=
        s16_private_attachment_step hd E hEuclidean hbox hdense hO hOc s A hA (S i) (Fa i)
          hαi.1 hαi.2 (hτ0 i) (hτ1 i) (p i) (hp i)
          (hSO i ⟨α i / 2, ⟨by linarith, by linarith⟩, rfl⟩) (hpO i) (hSF i i) hSA hFA
      refine ⟨Function.update θ i θi, Function.update σ i σi, Function.update e i ei, ?_, ?_⟩
      · intro i' hi'
        by_cases hii : i' = i
        · subst hii
          simp only [S16AttachmentProps, Function.update_self]
          refine ⟨hθ0, hθα, hτσ, hσ1, he0, he1, heO, heS, heF, fun j hj => ⟨?_, ?_⟩⟩
          · exact heA (0, j) (by simp [s]; exact hj)
          · exact heA (1, j) (by simp [s]; exact hj)
        · have hi't : i' ∈ t := (Finset.mem_insert.mp hi').resolve_left hii
          simpa only [S16AttachmentProps, Function.update_of_ne hii] using hprops i' hi't
      · intro i' hi' j' hj' hij
        by_cases hii : i' = i
        · subst hii
          have hj't : j' ∈ t := (Finset.mem_insert.mp hj').resolve_left (Ne.symm hij)
          rw [Function.update_self, Function.update_of_ne (Ne.symm hij)]
          exact heA (2, j') (by simp [s, Ne.symm hij, hj't])
        · have hi't : i' ∈ t := (Finset.mem_insert.mp hi').resolve_left hii
          by_cases hjj : j' = i
          · subst hjj
            rw [Function.update_self, Function.update_of_ne hii]
            exact (heA (2, i') (by simp [s, hii, hi't])).symm
          · have hj't : j' ∈ t := (Finset.mem_insert.mp hj').resolve_left hjj
            rw [Function.update_of_ne hii, Function.update_of_ne hjj]
            exact hdisj i' hi't j' hj't hij
  obtain ⟨θ, σ, e, hprops, hdisj⟩ := hclaim Finset.univ
  exact ⟨τ, θ, σ, e, fun i => ⟨hτ0 i, hτ1 i, hτO i⟩, hsum,
    fun i => hprops i (Finset.mem_univ i),
    fun i j hij => hdisj i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩

end PositiveQMetric
