import ParameterizedWalk.Analysis.NewtonianKernel
import ParameterizedWalk.Frozen.IsC1HolderOn

/-!
# Local Hölder estimates and the anchor `IsC1HolderOn`

Tools for Paper Cor 9.7.A (blueprint W5 §9), which is local:

* `holderOnWith_add`: sum of Hölder functions;
* `exists_holderOnWith_of_locally`: a function continuous on a compact `K` which is `α`-Hölder near
  every point of `K` is `α`-Hölder on `K` (finite subcover, Lebesgue number, boundedness for far pairs);
* `IsC1HolderOn.mono_of_subset`, `IsC1HolderOn.congr`, `IsC1HolderOn.add` (open sets);
* `isC1HolderOn_of_locally`: `C^{1,α}_loc` is a local property on open sets;
* `isC1HolderOn_of_contDiffOn`: `C²(O) ⊆ C^{1,α}_loc(O)` for `α ≤ 1`.
-/

open MeasureTheory Metric Filter Set Function
open scoped Topology NNReal ENNReal

namespace ParameterizedWalk

open BouRabeeGwynne

/-- The sum of two `r`-Hölder functions on `s` is `r`-Hölder on `s`. -/
theorem holderOnWith_add {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    {C C' r : ℝ≥0} {f g : X → Y} {s : Set X} (hf : HolderOnWith C r f s)
    (hg : HolderOnWith C' r g s) : HolderOnWith (C + C') r (f + g) s := by
  intro x hx y hy
  simp only [Pi.add_apply, ENNReal.coe_add]
  calc edist (f x + g x) (f y + g y) ≤ edist (f x) (f y) + edist (g x) (g y) :=
        edist_add_add_le _ _ _ _
    _ ≤ C * edist x y ^ (r : ℝ) + C' * edist x y ^ (r : ℝ) :=
        add_le_add (hf x hx y hy) (hg x hx y hy)
    _ = (C + C') * edist x y ^ (r : ℝ) := by rw [add_mul]

/-- Hölder bounds only see the values on the set. -/
theorem holderOnWith_congr_set {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {C r : ℝ≥0} {f g : X → Y} {s : Set X} (hf : HolderOnWith C r f s) (h : EqOn f g s) :
    HolderOnWith C r g s := by
  intro x hx y hy
  rw [← h hx, ← h hy]
  exact hf x hx y hy

/-- **Patching Hölder bounds over a compact set.** If `f` is continuous on the compact set `K` and each
point of `K` has a ball on which `f` is `α`-Hölder (on the part inside `K`), then `f` is `α`-Hölder
on `K`. -/
theorem exists_holderOnWith_of_locally {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K) {α : ℝ≥0}
    (hloc : ∀ x ∈ K, ∃ ε > 0, ∃ C : ℝ≥0, HolderOnWith C α f (ball x ε ∩ K)) :
    ∃ C : ℝ≥0, HolderOnWith C α f K := by
  choose! ε hε C hC using hloc
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun x => ball x (ε x))
    fun x hx => ball_mem_nhds x (hε x hx)
  have hcov : K ⊆ ⋃ i : t, ball (i : X) (ε i) := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (hKt hy)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hyi⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK (fun _ => isOpen_ball) hcov
  obtain ⟨M, hM⟩ := Metric.isBounded_iff.1 (hK.image_of_continuousOn hf).isBounded
  set M' : ℝ := max M 0 with hM'
  set Cₜ : ℝ≥0 := (∑ i ∈ t, C i) + (M' / δ ^ (α : ℝ)).toNNReal with hCₜ
  refine ⟨Cₜ, holderOnWith_of_dist_le fun x hx y hy => ?_⟩
  have hpow : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
  by_cases hxy : dist x y < δ
  · obtain ⟨i, hi⟩ := hleb x hx
    have hiK : (i : X) ∈ K := htK i i.2
    have hxB : x ∈ ball (i : X) (ε i) ∩ K := ⟨hi (mem_ball_self hδ), hx⟩
    have hyB : y ∈ ball (i : X) (ε i) ∩ K := ⟨hi (by rw [mem_ball, dist_comm]; exact hxy), hy⟩
    have h1 := (hC i hiK).dist_le hxB hyB
    have hCi : (C i : ℝ) ≤ Cₜ := by
      have : C i ≤ ∑ j ∈ t, C j := Finset.single_le_sum (fun j _ => bot_le (a := C j)) i.2
      exact NNReal.coe_le_coe.2 (this.trans (le_add_of_nonneg_right bot_le))
    exact h1.trans (mul_le_mul_of_nonneg_right hCi hpow)
  · push Not at hxy
    have hfxy : dist (f x) (f y) ≤ M' := (hM (mem_image_of_mem f hx)
      (mem_image_of_mem f hy)).trans (le_max_left _ _)
    have hδα : 0 < δ ^ (α : ℝ) := Real.rpow_pos_of_pos hδ _
    have hle : δ ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) := Real.rpow_le_rpow hδ.le hxy α.2
    have hM'0 : 0 ≤ M' := le_max_right _ _
    calc dist (f x) (f y) ≤ M' := hfxy
      _ = M' / δ ^ (α : ℝ) * δ ^ (α : ℝ) := by field_simp
      _ ≤ M' / δ ^ (α : ℝ) * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_left hle (div_nonneg hM'0 hδα.le)
      _ ≤ Cₜ * dist x y ^ (α : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hpow
          rw [hCₜ, NNReal.coe_add, Real.coe_toNNReal _ (div_nonneg hM'0 hδα.le)]
          linarith [NNReal.coe_nonneg (∑ i ∈ t, C i)]

variable {d : ℕ}

theorem IsC1HolderOn.mono_of_subset {u : Euc d → ℝ} {O O' : Set (Euc d)} {α : ℝ≥0}
    (h : IsC1HolderOn u O α) (hO' : O' ⊆ O) : IsC1HolderOn u O' α :=
  ⟨h.1.mono hO', fun K hK hKc => h.2 K (hK.trans hO') hKc⟩

/-- `C^{1,α}_loc` only depends on the values on the open set. -/
theorem IsC1HolderOn.congr {u v : Euc d → ℝ} {O : Set (Euc d)} (hO : IsOpen O) {α : ℝ≥0}
    (h : IsC1HolderOn u O α) (huv : EqOn u v O) : IsC1HolderOn v O α := by
  refine ⟨h.1.congr fun x hx => (huv hx).symm, fun K hK hKc => ?_⟩
  obtain ⟨C, hC⟩ := h.2 K hK hKc
  refine ⟨C, holderOnWith_congr_set hC fun x hx => ?_⟩
  have : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_of_mem (hO.mem_nhds (hK hx)) huv
  exact this.fderiv_eq

theorem IsC1HolderOn.add {u v : Euc d → ℝ} {O : Set (Euc d)} (hO : IsOpen O) {α : ℝ≥0}
    (hu : IsC1HolderOn u O α) (hv : IsC1HolderOn v O α) : IsC1HolderOn (u + v) O α := by
  refine ⟨hu.1.add hv.1, fun K hK hKc => ?_⟩
  obtain ⟨C, hC⟩ := hu.2 K hK hKc
  obtain ⟨C', hC'⟩ := hv.2 K hK hKc
  refine ⟨C + C', holderOnWith_congr_set (holderOnWith_add hC hC') fun x hx => ?_⟩
  have hx' : x ∈ O := hK hx
  have hdu : DifferentiableAt ℝ u x :=
    (hu.1.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hx')
  have hdv : DifferentiableAt ℝ v x :=
    (hv.1.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hx')
  exact (fderiv_add hdu hdv).symm

theorem IsC1HolderOn.neg {u : Euc d → ℝ} {O : Set (Euc d)} {α : ℝ≥0}
    (hu : IsC1HolderOn u O α) : IsC1HolderOn (-u) O α := by
  refine ⟨hu.1.neg, fun K hK hKc => ?_⟩
  obtain ⟨C, hC⟩ := hu.2 K hK hKc
  refine ⟨C, fun x hx y hy => ?_⟩
  have hfx : fderiv ℝ (-u) x = -fderiv ℝ u x := fderiv_neg
  have hfy : fderiv ℝ (-u) y = -fderiv ℝ u y := fderiv_neg
  rw [hfx, hfy, edist_neg_neg]
  exact hC x hx y hy

theorem IsC1HolderOn.sub {u v : Euc d → ℝ} {O : Set (Euc d)} (hO : IsOpen O) {α : ℝ≥0}
    (hu : IsC1HolderOn u O α) (hv : IsC1HolderOn v O α) : IsC1HolderOn (u - v) O α := by
  rw [sub_eq_add_neg]
  exact hu.add hO hv.neg

/-- `C^{1,α}_loc` is local: if every point of the open set `O` has a ball in `O` on which `u` is
`C^{1,α}_loc`, then `u` is `C^{1,α}_loc` on `O`. -/
theorem isC1HolderOn_of_locally {u : Euc d → ℝ} {O : Set (Euc d)} (hO : IsOpen O) {α : ℝ≥0}
    (h : ∀ x ∈ O, ∃ ε > 0, ball x ε ⊆ O ∧ IsC1HolderOn u (ball x ε) α) : IsC1HolderOn u O α := by
  have hC1 : ContDiffOn ℝ 1 u O := by
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    obtain ⟨ε, hε, -, hu⟩ := h x hx
    exact ⟨ball x ε, isOpen_ball, mem_ball_self hε, hu.1.mono inter_subset_right⟩
  refine ⟨hC1, fun K hK hKc => ?_⟩
  have hcont : ContinuousOn (fderiv ℝ u) O := hC1.continuousOn_fderiv_of_isOpen hO le_rfl
  refine exists_holderOnWith_of_locally hKc (hcont.mono hK) fun x hx => ?_
  obtain ⟨ε, hε, -, hu⟩ := h x (hK hx)
  obtain ⟨C, hC⟩ := hu.2 (closedBall x (ε / 2)) (closedBall_subset_ball (half_lt_self hε))
    (isCompact_closedBall x _)
  exact ⟨ε / 2, half_pos hε, C, hC.mono (inter_subset_left.trans ball_subset_closedBall)⟩

/-- `C²(O) ⊆ C^{1,α}_loc(O)` for `α ≤ 1` (`O` open). -/
theorem isC1HolderOn_of_contDiffOn {u : Euc d → ℝ} {O : Set (Euc d)} (hO : IsOpen O)
    (hu : ContDiffOn ℝ 2 u O) {α : ℝ≥0} (hα : α ≤ 1) : IsC1HolderOn u O α := by
  have hD : ContDiffOn ℝ 1 (fderiv ℝ u) O := hu.fderiv_of_isOpen hO (by norm_num)
  refine isC1HolderOn_of_locally hO fun x hx => ?_
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO x hx
  have hcb : closedBall x (ε / 2) ⊆ O := (closedBall_subset_ball (half_lt_self hε)).trans hεO
  refine ⟨ε / 2, half_pos hε, ball_subset_closedBall.trans hcb,
    (hu.of_le (by norm_num)).mono (ball_subset_closedBall.trans hcb), fun K hK hKc => ?_⟩
  -- `fderiv u` is Lipschitz on `closedBall x (ε/2)`
  obtain ⟨L, hLip⟩ := (hD.mono hcb).exists_lipschitzOnWith one_ne_zero (convex_closedBall x _)
    (isCompact_closedBall x _)
  have hdiam : ∀ y ∈ closedBall x (ε / 2), ∀ z ∈ closedBall x (ε / 2),
      edist y z ≤ ((ε : ℝ).toNNReal : ℝ≥0∞) := by
    intro y hy z hz
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := dist_triangle y x z
    rw [mem_closedBall] at hy hz
    linarith [dist_comm x z]
  exact ⟨_, ((hLip.holderOnWith.of_le hdiam hα).mono (hK.trans ball_subset_closedBall))⟩

end ParameterizedWalk
