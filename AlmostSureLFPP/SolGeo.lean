import AlmostSureLFPP.SkelVocC
import NonposCharge.Proofs.S11BindBasic

/-!
# Step B4a (solid sets), part 1: chains of cubes in a connected open set; arms of curves

* `exists_chain`: any two points of a compact subset of a connected open set `U` are joined by a chain of at most `M` way points with steps `≤ 1`; the cube around each way point which contains the previous one, enlarged by `δ`, is in `U ∩ Q_{1/δ}`.
* `exists_curve`: a curve below any bound larger than the internal distance.
* `exists_arm`: a finite curve from the inside of the shell to the outside contains an arm.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open NonposCharge.Proofs.Bind (cbox_symm cbox_trans cbox_le cbox_sub_cbox self_mem_cbox)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Sol
variable {d : ℕ}

/-! ### Chains -/

/-- the points of `U` in `Q_{1/δ}(0)` -/
def reg (U : Set (Space d)) (δ : ℝ) : Set (Space d) := U ∩ cbox 0 δ⁻¹

/-- one step of a chain -/
def Stp (U : Set (Space d)) (δ : ℝ) (x y : Space d) : Prop := ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x ∈ cbox y s ∧ cbox y (s + δ) ⊆ reg U δ

/-- a chain with `n` steps from `x` -/
def Ch (U : Set (Space d)) (δ : ℝ) (x : Space d) : ℕ → Space d → Prop
  | 0, y => x = y ∧ cbox x δ ⊆ reg U δ
  | n + 1, y => ∃ u, Ch U δ x n u ∧ Stp U δ u y

variable {U : Set (Space d)} {δ δ' : ℝ} {x y u : Space d}

theorem reg_anti (h0 : 0 < δ') (h : δ' ≤ δ) : reg U δ ⊆ reg U δ' := fun _ hx => ⟨hx.1, cbox_le hx.2 (inv_anti₀ h0 h)⟩

theorem Stp.anti (h0 : 0 < δ') (h : δ' ≤ δ) (H : Stp U δ x y) : Stp U δ' x y := by
  obtain ⟨s, h1, h2, h3, h4⟩ := H
  exact ⟨s, h1, h2, h3, fun w hw => reg_anti h0 h (h4 (cbox_le hw (by linarith)))⟩

theorem Ch.anti (h0 : 0 < δ') (h : δ' ≤ δ) : ∀ {n : ℕ} {y : Space d}, Ch U δ x n y → Ch U δ' x n y
  | 0, _, H => ⟨H.1, fun _ hw => reg_anti h0 h (H.2 (cbox_le hw h))⟩
  | _ + 1, _, ⟨u, H, H'⟩ => ⟨u, H.anti h0 h, H'.anti h0 h⟩

theorem Ch.trans {m : ℕ} (H : Ch U δ x m u) : ∀ {n : ℕ} {y : Space d}, Ch U δ u n y → Ch U δ x (m + n) y
  | 0, _, H' => H'.1 ▸ H
  | _ + 1, _, ⟨w, H1, H2⟩ => ⟨w, H.trans H1, H2⟩

theorem norm_coord_le (x : Space d) (i : Fin d) : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i

theorem exists_cbox_subset (hU : IsOpen U) (hx : x ∈ U) : ∃ ε : ℝ, 0 < ε ∧ cbox x ε ⊆ U := by
  have h := hU.mem_nhds hx
  have hc : Continuous fun y : Fin d → ℝ => (WithLp.toLp 2 y : Space d) := PiLp.continuous_toLp 2 _
  obtain ⟨ε, hε, H⟩ := Metric.mem_nhds_iff.1 ((hc.continuousAt (x := WithLp.ofLp x)).preimage_mem_nhds h)
  refine ⟨ε / 2, by linarith, fun y hy => ?_⟩
  have : WithLp.ofLp y ∈ Metric.ball (WithLp.ofLp x) ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    exact fun i => (hy i).trans_lt (by linarith)
  exact H this

theorem cbox_mem_nhds (x : Space d) {ε : ℝ} (hε : 0 < ε) : cbox x ε ∈ 𝓝 x :=
  mem_of_superset (Metric.closedBall_mem_nhds x hε) fun y hy i => by
    have h := norm_coord_le (y - x) i
    rw [PiLp.sub_apply] at h
    exact h.trans (by simpa [dist_eq_norm] using hy)

theorem local_step (hU : IsOpen U) (hx : x ∈ U) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ t ∈ 𝓝 x, ∀ y ∈ t, ∀ y' ∈ t, Stp U δ y y' := by
  obtain ⟨ε, hε, H⟩ := exists_cbox_subset hU hx
  set δ := min (min (ε / 4) (1 / 4)) (‖x‖ + 1)⁻¹ 
  have hp : 0 < ‖x‖ + 1 := by positivity
  have h0 : 0 < δ := by positivity
  have h1 : δ ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : δ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : ‖x‖ + 1 ≤ δ⁻¹ := by
    rw [le_inv_comm₀ hp h0]; exact min_le_right _ _
  refine ⟨δ, h0, by linarith, cbox x δ, cbox_mem_nhds x h0, fun y hy y' hy' => ⟨2 * δ, by linarith, by linarith, cbox_le (cbox_trans hy (cbox_symm hy')) (by linarith), fun w hw => ?_⟩⟩
  have hw' : w ∈ cbox x (4 * δ) := cbox_le (cbox_trans hw hy') (by linarith)
  refine ⟨H (cbox_le hw' (by linarith)), fun i => ?_⟩
  have h4 := hw' i
  have h5 := norm_coord_le x i
  have h6 := abs_add_le (w i - x i) (x i)
  rw [sub_add_cancel] at h6
  simp only [PiLp.zero_apply, sub_zero]
  linarith

theorem Stp.base (h : Stp U δ x y) : Ch U δ y 0 y := by
  obtain ⟨s, h1, -, -, h4⟩ := h
  exact ⟨rfl, fun w hw => h4 (cbox_le hw (by linarith))⟩

/-- **Chains of bounded length** between the points of a compact set. -/
theorem exists_chain (hU : IsOpen U) (hc : IsConnected U) {K : Set (Space d)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (δ : ℝ) (M : ℕ), 0 < δ ∧ δ ≤ 1 ∧ ∀ x ∈ K, ∀ y ∈ K, ∃ n ≤ M, Ch U δ x n y := by
  have hall : ∀ x ∈ U, ∀ y ∈ U, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ n, Ch U δ x n y := by
    intro x hx y hy
    refine IsPreconnected.induction₂' hc.isPreconnected (fun x y => ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ n, Ch U δ x n y) (fun x hx => ?_) (fun x y z _ _ _ => ?_) hx hy
    · obtain ⟨δ, h0, h1, t, ht, H⟩ := local_step hU hx
      filter_upwards [mem_nhdsWithin_of_mem_nhds ht] with y hy
      have hxt := mem_of_mem_nhds ht
      exact ⟨⟨δ, h0, h1, 1, x, (H x hxt x hxt).base, H x hxt y hy⟩, ⟨δ, h0, h1, 1, y, (H y hy y hy).base, H y hy x hxt⟩⟩
    · rintro ⟨δ, h0, h1, n, H⟩ ⟨δ', h0', h1', n', H'⟩
      exact ⟨min δ δ', lt_min h0 h0', (min_le_left _ _).trans h1, n + n', (H.anti (lt_min h0 h0') (min_le_left _ _)).trans (H'.anti (lt_min h0 h0') (min_le_right _ _))⟩
  obtain ⟨x₀, hx₀⟩ := hc.nonempty
  have key : ∃ (δ : ℝ) (M : ℕ), 0 < δ ∧ δ ≤ 1 ∧ ∀ y ∈ K, (∃ n ≤ M, Ch U δ x₀ n y) ∧ ∃ n ≤ M, Ch U δ y n x₀ := by
    refine hK.induction_on (p := fun s => ∃ (δ : ℝ) (M : ℕ), 0 < δ ∧ δ ≤ 1 ∧ ∀ y ∈ s, (∃ n ≤ M, Ch U δ x₀ n y) ∧ ∃ n ≤ M, Ch U δ y n x₀) ⟨1, 0, one_pos, le_rfl, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨δ, M, h0, h1, H⟩
      exact ⟨δ, M, h0, h1, fun y hy => H y (hst hy)⟩
    · rintro s t ⟨δ, M, h0, h1, H⟩ ⟨δ', M', h0', h1', H'⟩
      have hm := lt_min h0 h0'
      refine ⟨min δ δ', max M M', hm, (min_le_left _ _).trans h1, ?_⟩
      rintro y (hy | hy)
      · obtain ⟨⟨n, hn, h⟩, ⟨n', hn', h'⟩⟩ := H y hy
        exact ⟨⟨n, hn.trans (le_max_left _ _), h.anti hm (min_le_left _ _)⟩, ⟨n', hn'.trans (le_max_left _ _), h'.anti hm (min_le_left _ _)⟩⟩
      · obtain ⟨⟨n, hn, h⟩, ⟨n', hn', h'⟩⟩ := H' y hy
        exact ⟨⟨n, hn.trans (le_max_right _ _), h.anti hm (min_le_right _ _)⟩, ⟨n', hn'.trans (le_max_right _ _), h'.anti hm (min_le_right _ _)⟩⟩
    · intro y hy
      obtain ⟨δ, h0, h1, t, ht, H⟩ := local_step hU (hKU hy)
      obtain ⟨δ', h0', h1', n', H'⟩ := hall x₀ hx₀ y (hKU hy)
      obtain ⟨δ'', h0'', h1'', n'', H''⟩ := hall y (hKU hy) x₀ hx₀
      have hyt := mem_of_mem_nhds ht
      have hm : 0 < min δ (min δ' δ'') := lt_min h0 (lt_min h0' h0'')
      refine ⟨t, mem_nhdsWithin_of_mem_nhds ht, min δ (min δ' δ''), n' + 1 + (1 + n''), hm, (min_le_left _ _).trans h1, fun w hw => ⟨⟨n' + 1, by omega, y, H'.anti hm ?_, (H y hyt w hw).anti hm (min_le_left _ _)⟩, ⟨1 + n'', by omega, ?_⟩⟩⟩
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · have h2 : Ch U (min δ (min δ' δ'')) w 1 y := ⟨w, ((H w hw w hw).base).anti hm (min_le_left _ _), (H w hw y hyt).anti hm (min_le_left _ _)⟩
        exact h2.trans (H''.anti hm ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨δ, M, h0, h1, H⟩ := key
  refine ⟨δ, M + M, h0, h1, fun x hx y hy => ?_⟩
  obtain ⟨n, hn, h⟩ := (H x hx).2
  obtain ⟨n', hn', h'⟩ := (H y hy).1
  exact ⟨n + n', by omega, h.trans h'⟩

/-! ### Curves and arms -/

theorem exists_curve {F : ExtMetric (Space d)} {V : Set (Space d)} {x y : Space d} {c : ℝ≥0∞} (h : intDist F V x y < c) :
    ∃ (Q : ℝ → Space d) (l : ℝ), F.IsCurve Q 0 l ∧ MapsTo Q (Icc 0 l) V ∧ Q 0 = x ∧ Q l = y ∧ F.len Q 0 l < c := by
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 h
  refine ⟨F.val ∘ γ.1.extend, 1, ⟨zero_le_one, γ.1.continuous_extend.continuousOn⟩, fun t ht => ?_, congrArg F.val γ.1.extend_zero, congrArg F.val γ.1.extend_one, hγ⟩
  obtain ⟨z, hz, hzt⟩ := γ.2 ⟨t, ht⟩
  change F.val (γ.1.extend t) ∈ V
  rw [γ.1.extend_apply ht, ← hzt]
  exact hz

theorem obox_mono {z : Space d} {r s : ℝ} (h : r ≤ s) : obox z r ⊆ obox z s := fun _ hx i => (hx i).trans_le h

/-- A finite curve from the open cube `Q_r(z)` to the outside of the open cube `Q_{2r}(z)` contains an arm of `A_r(z)`. -/
theorem exists_arm {F : ExtMetric (Space d)} (hF : EucCont F) {P : ℝ → Space d} {a b r : ℝ} {z : Space d} (hP : F.IsCurve P a b) (hL : F.len P a b ≠ ∞) (hr : 0 < r)
    (ha : P a ∈ obox z r) (hb : P b ∉ obox z (2 * r)) : ∃ u v, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧ IsArm F z r P u v := by
  have hc := hF P a b hP hL
  have hab := hP.1
  have hr2 : r ≤ 2 * r := by linarith
  -- the first exit `v` from the larger cube
  obtain ⟨v, ⟨hv, hv2⟩, hvm⟩ := ((isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc (HigherDimLFPP.DGZ.isOpen_obox z (2 * r)).isClosed_compl) inter_subset_left :
    IsCompact (Icc a b ∩ P ⁻¹' (obox z (2 * r))ᶜ))).exists_isLeast ⟨b, right_mem_Icc.2 hab, hb⟩
  have hin : ∀ t ∈ Icc a b, t < v → P t ∈ obox z (2 * r) := fun t ht htv => by
    by_contra hn
    exact absurd (hvm ⟨ht, hn⟩) (not_le.2 htv)
  have hav : a < v := lt_of_le_of_ne hv.1 fun h => hv2 (h ▸ obox_mono hr2 ha)
  have hvc : P v ∈ cbox z (2 * r) := by
    have hcl : IsClosed (Icc a b ∩ P ⁻¹' cbox z (2 * r)) := hc.preimage_isClosed_of_isClosed isClosed_Icc (isCompact_cbox z (2 * r)).isClosed
    have h4 := hcl.closure_subset_iff.2 fun t (ht : t ∈ Ico a v) => ⟨⟨ht.1, ht.2.le.trans hv.2⟩, fun i => (hin t ⟨ht.1, ht.2.le.trans hv.2⟩ ht.2 i).le⟩
    rw [closure_Ico hav.ne] at h4
    exact (h4 (right_mem_Icc.2 hav.le)).2
  have hcv : ContinuousOn P (Icc a v) := hc.mono (Icc_subset_Icc_right hv.2)
  -- the last time `u ≤ v` in the smaller cube
  obtain ⟨u, ⟨hu, hu2⟩, hum⟩ := ((isCompact_Icc.of_isClosed_subset (hcv.preimage_isClosed_of_isClosed isClosed_Icc (isCompact_cbox z r).isClosed) inter_subset_left :
    IsCompact (Icc a v ∩ P ⁻¹' cbox z r))).exists_isGreatest ⟨a, left_mem_Icc.2 hav.le, fun i => (ha i).le⟩
  have huv : u < v := lt_of_le_of_ne hu.2 fun h => hv2 fun i => by
    have := hu2 i
    rw [h] at this; linarith
  have hout : ∀ t ∈ Icc u v, P t ∉ obox z r := by
    have hcl : IsClosed (Icc a v ∩ P ⁻¹' (obox z r)ᶜ) := hcv.preimage_isClosed_of_isClosed isClosed_Icc (HigherDimLFPP.DGZ.isOpen_obox z r).isClosed_compl
    have h4 := hcl.closure_subset_iff.2 fun t (ht : t ∈ Ioc u v) =>
      ⟨⟨hu.1.trans ht.1.le, ht.2⟩, fun h => absurd (hum ⟨⟨hu.1.trans ht.1.le, ht.2⟩, fun i => (h i).le⟩) (not_le.2 ht.1)⟩
    rw [closure_Ioc huv.ne] at h4
    exact fun t ht => (h4 ht).2
  refine ⟨u, v, hu.1, huv.le, hv.2, ⟨⟨Bind.isCurve_sub hP hu.1 huv.le hv.2, ne_top_of_le_ne_top hL (Bind.len_mono F P hu.1 hv.2), fun t ht => ⟨?_, hout t ht⟩⟩, ⟨hu2, hout u (left_mem_Icc.2 huv.le)⟩, ⟨hvc, hv2⟩⟩⟩
  rcases ht.2.eq_or_lt with h | h
  · rw [h]; exact hvc
  · exact fun i => (hin t ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩ h i).le

end AlmostSureLFPP.Sol
