import ParameterizedWalk.Joint.StepOscillation
import ParameterizedWalk.Joint.WindowSequence

/-!
# The time meshes `δ_n` and window thresholds `w_n` (Paper Cor 6.11), and Paper (6.2)

Blueprint W4 §6.1.1. PW-WP8A proves Cor 6.11 in two forms: under (A) from (6.21) (`exists_windowSequence_of_steps`, which
needs its hypotheses for every `n`), under (B) for finite tilings (`exists_windowSequence_finite`). Here:

* `exists_windowSequence_lebesgue`: **Paper Cor 6.11 under (A)** (`μ = λ`): (6.21) is Paper Lemma 6.10
  (`forall_exists_eventually_measure_stepExceeds_le`), and the walk exists only for large `n`, so the sequence is shifted;
  `w_n = δ_n^{1/4}`;
* `exists_windowSequence_finiteTilings`: **Paper Cor 6.11 under (B)** (finite tilings, any admissible `μ`), with
  `w_n = 2ε_n` (`ε_n` the mesh);
* `eventually_measure_leaves_thickening_le`: **Paper (6.2)**: with probability tending to one, uniformly in
  `v ∈ V_n[B]`, the walk stays in the `(ε_n + 2w_n)`-neighbourhood of `B` up to the sampling time `S^n`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk ReflectedWalk.Theorem16

variable {d : ℕ} {D U₀ : Set (Euc d)} {μ : Measure (Euc d)} {G : ℕ → OrthogonalTiling d}

/-- **Paper Cor 6.11 under (A)** (`μ = λ`, ruling W11): for a finite family of balls with closures in `U₀`, there are
`δ_n → 0`, `δ_n > 0`, with `sup_{v ∈ V_n[B]} P_v[Win^n_B > δ_n^{1/4}] → 0` for every ball `B` of the family. -/
theorem exists_windowSequence_lebesgue (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (hU₀o : IsOpen U₀) (hU₀c : IsConnected U₀) (hU₀b : Bornology.IsBounded U₀)
    (hU₀D : closure U₀ ⊆ D) {α : ℝ≥0} (hL : LInftyOnBalls G hG.locallyFinite U₀ (volume.restrict D) α)
    (hC1 : FeynmanKacOnBalls D (volume.restrict D) (lebesguePCAF D) α)
    (hC2 : ExitLaplaceStability D (lebesguePCAF D)) (hC3 : ExitClockBounded D (lebesguePCAF D))
    (𝓧 : ∀ n, ProcessFamily (closedCellsMeeting (G n) U₀))
    (h𝓧 : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U₀ (volume.restrict D) (𝓧 n)) {ι : Type*} [Finite ι]
    (c : ι → Euc d) (R : ι → ℝ) (hR : ∀ i, 0 < R i) (hB : ∀ i, closure (ball (c i) (R i)) ⊆ U₀) :
    ∃ δ : ℕ → ℝ≥0, (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧ ∀ i, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop,
      ∀ v ∈ ballCells (G n) U₀ (ball (c i) (R i)), (𝓧 n).P v {ζ | WindowExceeds
        (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v) (ballBoundary (G n) U₀ (ball (c i) (R i))) (δ n)
          (((δ n : ℝ≥0) : ℝ) ^ (1 / 4 : ℝ)) ((𝓧 n).trajectory ζ)} ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h𝓧
  obtain ⟨δ', hδ'pos, hδ'lim, hδ'win⟩ := exists_windowSequence_of_steps (ι := ι)
    (V := fun n => closedCellsMeeting (G (n + N₀)) U₀) (fun n => 𝓧 (n + N₀))
    (fun n v => (G (n + N₀)).pos v) (fun n i => ballBoundary (G (n + N₀)) U₀ (ball (c i) (R i)))
    (fun n i => ballCells (G (n + N₀)) U₀ (ball (c i) (R i)))
    (fun n i v hv => by
      obtain ⟨hmin, hrw⟩ := hN₀ (n + N₀) (by omega)
      exact ae_hitT_pos hrw (notMem_ballBoundary_of_mem hv))
    (fun i η hη => by
      obtain ⟨δ₀, hδ₀, h⟩ := forall_exists_eventually_measure_stepExceeds_le hG hd hDo hDb hU₀o hU₀c hU₀b hU₀D hL hC1
        hC2 hC3 𝓧 h𝓧 (hR i) (hB i) η hη
      exact ⟨δ₀, hδ₀, fun δ hδ hδle => (tendsto_add_atTop_nat N₀).eventually (h δ hδ hδle)⟩)
  refine ⟨fun n => δ' (n - N₀), fun n => hδ'pos _, hδ'lim.comp (tendsto_sub_atTop_nat N₀), fun i ε hε => ?_⟩
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hδ'win i ε hε)
  refine eventually_atTop.2 ⟨m₀ + N₀, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + N₀ := ⟨n - N₀, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact hm₀ m (by omega)

/-- **Paper Cor 6.11 under (B)** (finite tilings, any admissible `μ`; ruling W11): for a finite family of balls with
closures in `U₀`, there are `δ_n → 0`, `δ_n > 0`, with `sup_{v ∈ V_n[B]} P_v[Win^n_B > 2ε_n] → 0`, `ε_n` the mesh. -/
theorem exists_windowSequence_finiteTilings (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hDo : IsOpen D)
    (hU₀o : IsOpen U₀) (hU₀c : IsConnected U₀) (hU₀D : closure U₀ ⊆ D) (hfinite : ∀ n, Finite (G n).V)
    (𝓧 : ∀ n, ProcessFamily (closedCellsMeeting (G n) U₀))
    (h𝓧 : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U₀ μ (𝓧 n)) {ι : Type*} [Finite ι]
    (c : ι → Euc d) (R : ι → ℝ) (hR : ∀ i, 0 < R i) (hB : ∀ i, closure (ball (c i) (R i)) ⊆ U₀) :
    ∃ δ : ℕ → ℝ≥0, (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧ ∀ i, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop,
      ∀ v ∈ ballCells (G n) U₀ (ball (c i) (R i)), (𝓧 n).P v {ζ | WindowExceeds
        (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v) (ballBoundary (G n) U₀ (ball (c i) (R i))) (δ n)
          (2 * (G n).mesh.toReal) ((𝓧 n).trajectory ζ)} ≤ ε := by
  obtain ⟨δ, hδpos, hδlim, hδwin⟩ := exists_windowSequence_finite G hG.locallyFinite U₀ μ (fun i => ball (c i) (R i))
    (fun n => (G n).mesh.toReal) 𝓧
  refine ⟨δ, hδpos, hδlim, fun i ε hε => ?_⟩
  have hU₀D' : U₀ ⊆ D := subset_closure.trans hU₀D
  have hbd : ∀ j, ∀ᶠ n in atTop, (ballBoundary (G n) U₀ (ball (c j) (R j))).Nonempty := fun j =>
    hG.eventually_ballBoundary_nonempty hd hDo (hR j) ((hB j).trans hU₀D') (subset_closure.trans (hB j))
  have hsmall : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ε := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    exact h1.eventually (ge_mem_nhds hε)
  filter_upwards [h𝓧, eventually_all.2 hbd, hG.eventually_mesh_lt (ε := 1) one_pos, hsmall] with n hX hbdn hmesh hsn
    v hv
  have := hX.nontrivial v
  have hdiam : ∀ w, ∀ x ∈ ((G n).cell w).carrier, ∀ y ∈ ((G n).cell w).carrier, dist x y ≤ (G n).mesh.toReal :=
    fun w x hx y hy => (G n).toTilingData.dist_le_mesh hx hy hmesh.1
  have hconn := hG.connected_refGraph hd hU₀o hU₀c hU₀D' n
  have hfin' : Finite (closedCellsMeeting (G n) U₀) := by
    have := hfinite n
    exact Subtype.finite
  refine (hδwin n hfin' this hX hconn hdiam (fun j => ⟨subset_closure.trans (hB j), hbdn j⟩) i v).trans ?_
  exact hsn

/-- **Paper (6.2)**: given the window bound (6.2′) along `δ_n`, `w_n > 0`, with probability tending to one, uniformly in
`v ∈ V_n[B]`, every vertex visited by the walk up to the sampling time `S^n = δ_n⌈T^n_B/δ_n⌉` lies in the open
`(ε_n + 2w_n)`-neighbourhood of `B`, `ε_n` the mesh. The bad event is measured by outer measure. -/
theorem eventually_measure_leaves_thickening_le (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (hU₀o : IsOpen U₀) (hU₀c : IsConnected U₀) (hU₀D : closure U₀ ⊆ D)
    (hμD : μ Dᶜ = 0) {δd Cd : ℝ} (hdec : DecayCondition D μ δd Cd)
    (𝓧 : ∀ n, ProcessFamily (closedCellsMeeting (G n) U₀))
    (h𝓧 : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U₀ μ (𝓧 n)) {x₀ : Euc d} {R : ℝ} (hR : 0 < R)
    (hB : closure (ball x₀ R) ⊆ U₀) (δ : ℕ → ℝ≥0) (hδpos : ∀ n, 0 < δ n) (r : ℕ → ℝ) (hrpos : ∀ n, 0 < r n)
    (hwin : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U₀ (ball x₀ R),
      (𝓧 n).P v {ζ | WindowExceeds (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
        (ballBoundary (G n) U₀ (ball x₀ R)) (δ n) (r n) ((𝓧 n).trajectory ζ)} ≤ ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U₀ (ball x₀ R),
      (𝓧 n).P v {ζ | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ samplingTime (ballBoundary (G n) U₀ (ball x₀ R)) (δ n)
        ((𝓧 n).trajectory ζ) ∧ ∃ y, (𝓧 n).trajectory ζ t = some y ∧
          (G n).pos y ∉ thickening ((G n).mesh.toReal + 2 * r n) (ball x₀ R)} ≤ ε := by
  intro ε hε
  have hU₀D' : U₀ ⊆ D := subset_closure.trans hU₀D
  have hBU : ball x₀ R ⊆ U₀ := subset_closure.trans hB
  have hBD : closure (ball x₀ R) ⊆ D := hB.trans hU₀D'
  filter_upwards [hwin ε hε, h𝓧, hG.eventually_ballBoundary_nonempty hd hDo hR hBD hBU,
    hG.eventually_mesh_lt (ε := 1) one_pos] with n hn hX hbn hmesh v hv
  have hconn := hG.connected_refGraph hd hU₀o hU₀c hU₀D' n
  have hs := summable_cellMass_refGraph hdec hμD (by omega) hDb (G n) U₀
  have hmass := hX.cellMass_pos
  have := hX.nontrivial v
  have hW4 := hX.ae_mem_ballCells_of_lt_hitT hconn hmass hs hBU hv
  have hgrid := hX.ae_grid_mem_ballCells_of_lt_hitT hconn hmass hs hBU hv (δ n)
  obtain ⟨hmin, hrw⟩ := hX
  have hvA : v ∉ ballBoundary (G n) U₀ (ball x₀ R) := notMem_ballBoundary_of_mem hv
  -- a vertex of `V_n[B]` lies within `ε_n` of `B`
  have hnear : ∀ y ∈ ballCells (G n) U₀ (ball x₀ R), ∃ p ∈ ball x₀ R, dist ((G n).pos y) p ≤ (G n).mesh.toReal :=
    fun y hy => by
      obtain ⟨p, hpcell, hpB⟩ := hy
      exact ⟨p, hpB, (G n).toTilingData.dist_le_mesh (interior_subset ((G n).pos_mem_interior y)) hpcell hmesh.1⟩
  refine le_trans (measure_mono_ae ?_) (hn v hv)
  filter_upwards [hW4, hgrid, ae_sampling_bounds hrw hvA (hδpos n), ae_hitT_ne_top hrw hbn v] with ζ hζW4 hζgrid hζb
    hζT hbad
  obtain ⟨t, htS, y, hyt, hyout⟩ := hbad
  by_contra hwinζ
  apply hyout
  obtain ⟨T₀, hT₀⟩ := WithTop.ne_top_iff_exists.1 hζT
  by_cases htT : (t : WithTop ℝ≥0) < hitT (ballBoundary (G n) U₀ (ball x₀ R)) ((𝓧 n).trajectory ζ)
  · rcases hζW4 t htT with hnone | ⟨y', hy'B, hy'⟩
    · rw [hyt] at hnone
      exact absurd hnone (by simp)
    · rw [hyt] at hy'
      obtain rfl := Option.some.inj hy'
      obtain ⟨p, hpB, hdp⟩ := hnear y hy'B
      exact mem_thickening_iff.2 ⟨p, hpB, by linarith [hrpos n]⟩
  · -- `t` lies in the window `[S - δ, S]`
    rw [not_lt, ← hT₀, WithTop.coe_le_coe] at htT
    obtain ⟨h₁, -, h₃⟩ := hζb T₀ hT₀.symm
    have hT0 : 0 < T₀ := by
      rw [pos_iff_ne_zero]
      rintro rfl
      have h0 : gridCeil (δ n) 0 = 0 := by simp [gridCeil]
      rw [h0] at h₃
      exact absurd (le_antisymm h₃ zero_le) (hδpos n).ne'
    obtain ⟨k, hk, hkT⟩ := exists_gridCeil_eq (hδpos n) hT0
    have hSk : gridCeil (δ n) T₀ - δ n = (k : ℝ≥0) * δ n := by
      rw [hk]
      push_cast
      rw [add_mul, one_mul, add_tsub_cancel_right]
    have hkT' : ((((k : ℝ≥0) * δ n : ℝ≥0)) : WithTop ℝ≥0) <
        hitT (ballBoundary (G n) U₀ (ball x₀ R)) ((𝓧 n).trajectory ζ) := by
      rw [← hT₀]
      exact WithTop.coe_lt_coe.2 hkT
    obtain ⟨y₀, hy₀B, hy₀⟩ := hζgrid k hkT'
    have hS : samplingTime (ballBoundary (G n) U₀ (ball x₀ R)) (δ n) ((𝓧 n).trajectory ζ) =
        ((gridCeil (δ n) T₀ : ℝ≥0) : WithTop ℝ≥0) := by
      rw [samplingTime, ← hT₀]
      rfl
    rw [hS, WithTop.coe_le_coe] at htS
    have hd : dist ((G n).pos y) ((G n).pos y₀) ≤ r n := by
      by_contra hc
      refine hwinζ ⟨gridCeil (δ n) T₀, hS, t, ⟨(h₁.trans_le htT).le, htS⟩, y, y₀, hyt, ?_, not_le.1 hc⟩
      rw [hSk]
      exact hy₀
    obtain ⟨p, hpB, hdp⟩ := hnear y₀ hy₀B
    refine mem_thickening_iff.2 ⟨p, hpB, ?_⟩
    calc dist ((G n).pos y) p ≤ dist ((G n).pos y) ((G n).pos y₀) + dist ((G n).pos y₀) p := dist_triangle _ _ _
      _ ≤ r n + (G n).mesh.toReal := add_le_add hd hdp
      _ < (G n).mesh.toReal + 2 * r n := by linarith [hrpos n]

end ParameterizedWalk
