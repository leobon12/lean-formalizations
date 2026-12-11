import MinkowskiContent.Endgame.Defs
import HigherDimLQGMetric.Metric.Internal

/-!
# Deterministic endgame (packet MA-5): covering-number toolkit

Elementary facts about external covering numbers (Mathlib's `Metric.externalCoveringNumber`, which is the frozen
`coverNum`), used in nodes A13.6, A13.10, A14.1, A14.2 and A14.4 of blueprint A.

* Generic (any pseudo-emetric space): the infimum is attained (`exists_isCover_encard_eq`); subadditivity over finite
  unions (`externalCoveringNumber_biUnion_le`); additivity over finite families at mutual distance `> 2ε`
  (`sum_le_externalCoveringNumber_biUnion`); transfer of covers along a map that is locally controlled at radius `δ`
  (`externalCoveringNumber_image_le`).
* For a continuous metric `D` on `ℝ^d`: monotonicity of `coverNum` in the set and in the radius, the same sub/superadditivity,
  the **local transfer lemma** `coverNum_le_of_internal_le` (if `D'^U ≤ e^β D^U` on an open neighbourhood `U` of `K`
  that contains every point `D`-closer than `r` to `K`, and `D` is a length metric, then a `D`-ball of radius `ε < r`
  centred in `K` lies in the `D'`-ball of radius `ε e^β`), open versus closed balls
  (`coverNum_le_openCoverNum`, `openCoverNum_le_coverNum`), and the radius change of a content limit
  (`HasContent.tendsto_mul_exp`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MinkowskiContent.Endgame

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-! ### Generic covering numbers -/

section Generic

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

open Metric

/-- The infimum defining the external covering number is attained. -/
theorem exists_isCover_encard_eq (ε : ℝ≥0) (A : Set X) :
    ∃ N : Set X, IsCover ε A N ∧ N.encard = externalCoveringNumber ε A := by
  have : Nonempty {N : Set X // IsCover ε A N} := ⟨⟨A, IsCover.refl ε A⟩⟩
  obtain ⟨N, hN⟩ := ENat.exists_eq_iInf fun N : {N : Set X // IsCover ε A N} => (N : Set X).encard
  refine ⟨N, N.2, ?_⟩
  rw [hN, externalCoveringNumber, iInf_subtype]

/-- Covers of `A` and `B` give a cover of `A ∪ B`. -/
theorem isCover_union {ε : ℝ≥0} {A B N M : Set X} (hN : IsCover ε A N) (hM : IsCover ε B M) :
    IsCover ε (A ∪ B) (N ∪ M) := by
  rintro x (hx | hx)
  · obtain ⟨c, hc, hxc⟩ := hN hx
    exact ⟨c, Or.inl hc, hxc⟩
  · obtain ⟨c, hc, hxc⟩ := hM hx
    exact ⟨c, Or.inr hc, hxc⟩

/-- Subadditivity of external covering numbers. -/
theorem externalCoveringNumber_union_le (ε : ℝ≥0) (A B : Set X) :
    externalCoveringNumber ε (A ∪ B) ≤ externalCoveringNumber ε A + externalCoveringNumber ε B := by
  obtain ⟨N, hN, hNe⟩ := exists_isCover_encard_eq ε A
  obtain ⟨M, hM, hMe⟩ := exists_isCover_encard_eq ε B
  rw [← hNe, ← hMe]
  exact (isCover_union hN hM).externalCoveringNumber_le_encard.trans (Set.encard_union_le N M)

/-- Subadditivity over finite unions. -/
theorem externalCoveringNumber_biUnion_le {ι : Type*} (ε : ℝ≥0) (S : Finset ι) (A : ι → Set X) :
    externalCoveringNumber ε (⋃ i ∈ S, A i) ≤ ∑ i ∈ S, externalCoveringNumber ε (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (externalCoveringNumber_union_le ε _ _).trans (add_le_add le_rfl ih)

/-- Additivity for two sets at mutual distance `> 2ε`: no closed `ε`-ball meets both. -/
theorem add_le_externalCoveringNumber_union {ε : ℝ≥0} {A B : Set X}
    (hsep : ∀ x ∈ A, ∀ y ∈ B, 2 * (ε : ℝ≥0∞) < edist x y) :
    externalCoveringNumber ε A + externalCoveringNumber ε B ≤ externalCoveringNumber ε (A ∪ B) := by
  refine le_iInf₂ fun N hN => ?_
  let NA : Set X := {c | c ∈ N ∧ ∃ x ∈ A, edist x c ≤ ε}
  let NB : Set X := {c | c ∈ N ∧ ∃ y ∈ B, edist y c ≤ ε}
  have hA : IsCover ε A NA := fun x hx => by
    obtain ⟨c, hc, hxc⟩ := hN (Or.inl hx)
    exact ⟨c, ⟨hc, x, hx, hxc⟩, hxc⟩
  have hB : IsCover ε B NB := fun y hy => by
    obtain ⟨c, hc, hyc⟩ := hN (Or.inr hy)
    exact ⟨c, ⟨hc, y, hy, hyc⟩, hyc⟩
  have hdisj : Disjoint NA NB := by
    rw [Set.disjoint_left]
    rintro c ⟨-, x, hx, hxc⟩ ⟨-, y, hy, hyc⟩
    have h2 : edist x y ≤ 2 * (ε : ℝ≥0∞) :=
      calc edist x y ≤ edist x c + edist c y := edist_triangle _ _ _
        _ ≤ ε + ε := add_le_add hxc (by rw [edist_comm]; exact hyc)
        _ = 2 * ε := (two_mul _).symm
    exact absurd h2 (not_le.2 (hsep x hx y hy))
  calc externalCoveringNumber ε A + externalCoveringNumber ε B ≤ NA.encard + NB.encard :=
        add_le_add hA.externalCoveringNumber_le_encard hB.externalCoveringNumber_le_encard
    _ = (NA ∪ NB).encard := (Set.encard_union_eq hdisj).symm
    _ ≤ N.encard := Set.encard_le_encard (Set.union_subset (fun c hc => hc.1) fun c hc => hc.1)

/-- Additivity over finite families at mutual distance `> 2ε`. -/
theorem sum_le_externalCoveringNumber_biUnion {ι : Type*} {ε : ℝ≥0} (S : Finset ι) {A : ι → Set X}
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, 2 * (ε : ℝ≥0∞) < edist x y) :
    ∑ i ∈ S, externalCoveringNumber ε (A i) ≤ externalCoveringNumber ε (⋃ i ∈ S, A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    have hsep' : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ x ∈ A a, ∀ y ∈ A b, 2 * (ε : ℝ≥0∞) < edist x y :=
      fun a ha b hb hab => hsep a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab
    refine (add_le_add le_rfl (ih hsep')).trans (add_le_externalCoveringNumber_union ?_)
    intro x hx y hy
    obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.1 hy
    exact hsep i (Finset.mem_insert_self i S) j (Finset.mem_insert_of_mem hj)
      (fun h => hi (h ▸ hj)) x hx y hyj

/-- **Transfer of covers.** If every point of `A` maps every `δ`-close point to an `ε`-close one, then
`N_ε(φ A) ≤ N_δ(A)`. -/
theorem externalCoveringNumber_image_le {φ : X → Y} {A : Set X} {ε δ : ℝ≥0}
    (h : ∀ x ∈ A, ∀ c : X, edist x c ≤ δ → edist (φ x) (φ c) ≤ ε) :
    externalCoveringNumber ε (φ '' A) ≤ externalCoveringNumber δ A := by
  refine le_iInf₂ fun N hN => ?_
  refine (IsCover.externalCoveringNumber_le_encard ?_).trans (Set.encard_image_le φ N)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc, hxc⟩ := hN hx
  exact ⟨φ c, ⟨c, hc, rfl⟩, h x hx c hxc⟩

end Generic

/-! ### Covering numbers of a continuous metric on `ℝ^d` -/

variable {d : ℕ}

/-- `coverNum` is monotone in the set. -/
theorem coverNum_mono_set (D : ContMetric d) (ε : ℝ) {A B : Set (Rd d)} (h : A ⊆ B) :
    coverNum D ε A ≤ coverNum D ε B :=
  Metric.externalCoveringNumber_mono_set (Set.image_mono h)

/-- `coverNum` is antitone in the radius. -/
theorem coverNum_anti (D : ContMetric d) {ε ε' : ℝ} (h : ε ≤ ε') (A : Set (Rd d)) :
    coverNum D ε' A ≤ coverNum D ε A :=
  Metric.externalCoveringNumber_anti (Real.toNNReal_le_toNNReal h)

/-- Subadditivity of `coverNum` over finite unions. -/
theorem coverNum_biUnion_le (D : ContMetric d) (ε : ℝ) {ι : Type*} (S : Finset ι)
    (A : ι → Set (Rd d)) : coverNum D ε (⋃ i ∈ S, A i) ≤ ∑ i ∈ S, coverNum D ε (A i) := by
  unfold coverNum
  rw [Set.image_iUnion₂]
  exact externalCoveringNumber_biUnion_le _ S _

/-- Additivity of `coverNum` over finite families at mutual `D`-distance `> 2ε`. -/
theorem sum_le_coverNum_biUnion (D : ContMetric d) {ε : ℝ} (hε : 0 ≤ ε) {ι : Type*}
    (S : Finset ι) {A : ι → Set (Rd d)}
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, 2 * ε < D.1 (x, y)) :
    ∑ i ∈ S, coverNum D ε (A i) ≤ coverNum D ε (⋃ i ∈ S, A i) := by
  unfold coverNum
  rw [Set.image_iUnion₂]
  refine sum_le_externalCoveringNumber_biUnion S ?_
  rintro i hi j hj hij _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have h := hsep i hi j hj hij x hx y hy
  rw [ContMetric.edist_pt]
  have h2 : (2 : ℝ≥0∞) * (ε.toNNReal : ℝ≥0∞) = ENNReal.ofReal (2 * ε) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    rfl
  rw [h2]
  exact (ENNReal.ofReal_lt_ofReal_iff ((by positivity : (0 : ℝ) ≤ 2 * ε).trans_lt h)).2 h

/-- **Local transfer lemma.** Let `D` be a length metric and `D'` a continuous metric, `K ⊆ ℝ^d`, and `U` a set that
contains every point `D`-closer than `r` to a point of `K`. If `D'^U ≤ e^β D^U` on `U`, then for `0 ≤ ε < r`,
every `D`-ball of radius `ε` centred near `K` lies in the `D'`-ball of radius `ε e^β`, so
`N_{ε e^β}(K; D') ≤ N_ε(K; D)`. -/
theorem coverNum_le_of_internal_le {D D' : ContMetric d} (hD : D.IsLength) {K U : Set (Rd d)}
    {r β ε : ℝ} (hball : ∀ x ∈ K, ∀ y, D.1 (x, y) < r → y ∈ U)
    (hcmp : ∀ z ∈ U, ∀ w ∈ U,
      D'.internal U z w ≤ ENNReal.ofReal (Real.exp β) * D.internal U z w)
    (hε : 0 ≤ ε) (hεr : ε < r) :
    coverNum D' (ε * Real.exp β) K ≤ coverNum D ε K := by
  unfold coverNum
  have himg : D'.pt '' K = (fun c : D.Space => D'.pt (D.unpt c)) '' (D.pt '' K) := by
    rw [Set.image_image]
    rfl
  rw [himg]
  refine externalCoveringNumber_image_le ?_
  rintro _ ⟨x, hx, rfl⟩ c hc
  have hc' : edist (D.pt x) (D.pt (D.unpt c)) ≤ ENNReal.ofReal ε := hc
  rw [ContMetric.edist_pt] at hc'
  have hxy : D.1 (x, D.unpt c) ≤ ε := (ENNReal.ofReal_le_ofReal_iff hε).1 hc'
  have hyU : D.unpt c ∈ U := hball x hx _ (hxy.trans_lt hεr)
  have hxU : x ∈ U := hball x hx x (by rw [ContMetric.apply_self]; linarith)
  have hint : D.internal U x (D.unpt c) = ENNReal.ofReal (D.1 (x, D.unpt c)) :=
    ContMetric.internal_eq_of_ball_subset D hD (hball x hx) (hxy.trans_lt hεr)
  show edist (D'.pt x) (D'.pt (D.unpt c)) ≤ ENNReal.ofReal (ε * Real.exp β)
  calc edist (D'.pt x) (D'.pt (D.unpt c)) = ENNReal.ofReal (D'.1 (x, D.unpt c)) :=
        ContMetric.edist_pt D' _ _
    _ ≤ D'.internal U x (D.unpt c) := ContMetric.ofReal_le_internal D' U _ _
    _ ≤ ENNReal.ofReal (Real.exp β) * D.internal U x (D.unpt c) := hcmp x hxU _ hyU
    _ = ENNReal.ofReal (Real.exp β) * ENNReal.ofReal (D.1 (x, D.unpt c)) := by rw [hint]
    _ ≤ ENNReal.ofReal (Real.exp β) * ENNReal.ofReal ε := by gcongr
    _ = ENNReal.ofReal (ε * Real.exp β) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos β).le, mul_comm]

/-- Closed balls versus open balls: `N_ε ≤ N^open_ε`. -/
theorem coverNum_le_openCoverNum (D : ContMetric d) (ε : ℝ) (A : Set (Rd d)) :
    coverNum D ε A ≤ openCoverNum D ε A := by
  refine le_iInf₂ fun C hC => ?_
  refine Metric.IsCover.externalCoveringNumber_le_encard ?_
  intro y hy
  obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.1 (hC hy)
  refine ⟨c, hc, ?_⟩
  show edist y c ≤ ENNReal.ofReal ε
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (Metric.mem_ball.1 hyc).le

/-- Open balls versus closed balls: `N^open_ε ≤ N_{ε'}` for `ε' < ε`, `0 < ε`. -/
theorem openCoverNum_le_coverNum (D : ContMetric d) {ε ε' : ℝ} (hε : 0 < ε) (h : ε' < ε)
    (A : Set (Rd d)) : openCoverNum D ε A ≤ coverNum D ε' A := by
  refine le_iInf₂ fun N hN => ?_
  refine iInf₂_le N ?_
  intro y hy
  obtain ⟨c, hc, hyc⟩ := hN hy
  refine Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩
  have hyc' : edist y c ≤ ENNReal.ofReal ε' := hyc
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff'] at hyc'
  rw [Metric.mem_ball]
  rcases hyc' with h1 | h1
  · exact h1.trans_lt h
  · exact h1.trans_lt hε

/-- **Radius change in a content limit**: if `ε^Δ N_ε(A; D) → L`, then
`ε^Δ N_{ε e^{-b}}(A; D) → e^{Δ b} L`. -/
theorem HasContent.tendsto_mul_exp {D : ContMetric d} {Δ c : ℝ} {μ : Measure (Rd d)}
    {A : Set (Rd d)} (h : HasContent D Δ c μ A) (b : ℝ) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Δ) * (coverNum D (ε * Real.exp (-b)) A : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp (Δ * b)) * (ENNReal.ofReal c * μ A))) := by
  have hφ : Tendsto (fun ε : ℝ => ε * Real.exp (-b)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 : Tendsto (fun ε : ℝ => ε * Real.exp (-b)) (𝓝 0) (𝓝 (0 * Real.exp (-b))) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hε (Real.exp_pos _)
  have h2 := ENNReal.Tendsto.const_mul (h.comp hφ) (Or.inr ENNReal.ofReal_ne_top)
    (a := ENNReal.ofReal (Real.exp (Δ * b)))
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [Function.comp]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    Real.mul_rpow (le_of_lt hε) (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2
  rw [show Real.exp (Δ * b) * (ε ^ Δ * Real.exp (-b * Δ)) =
      ε ^ Δ * (Real.exp (Δ * b) * Real.exp (-b * Δ)) by ring, ← Real.exp_add,
    show Δ * b + -b * Δ = 0 by ring, Real.exp_zero, mul_one]

end MinkowskiContent.Endgame
