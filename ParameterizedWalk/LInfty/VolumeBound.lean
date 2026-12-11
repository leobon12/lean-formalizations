import ParameterizedWalk.LInfty.ShapeBound
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The bound under the volume condition (Paper Thm 5.6), abstract form

Blueprint W3 Theorem 5.6 and the conclusion step of Theorem 5.5, with the energy estimate (Cor 4.G) and the solvability
of the discrete problem on subsets of `A` (Lemma 4.D(f)) as hypotheses; `LInfty/Convergence.lean` discharges them.

* `exists_constant_iteration`: the iteration with `κ_i = T ε^θ`, `τ_i = 2ε`, (5.59), (5.62);
* `abs_sub_le_of_volume_lower_bound`: (5.65), when `Vol(P_v) ≥ y` on `A` (in Thm 5.5, `y = m_n ε_n`);
* `abs_sub_le_of_thin_components`: (5.55), with `A_y = {v ∈ A : Vol(P_v) < y}` (in Thm 5.6, `y = ε^K`).
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk CellGeometry

variable {d : ℕ} {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {b : T.V → ℝ≥0} {A : Set T.V}
  {f φ : T.V → ℝ}

/-- The edges of `Ē[W]` have length at most `2 𝔢(W)` (4.1a). -/
lemma IsEffectiveMeshBound.norm_pos_sub_le {W : Set T.V} {e : ℝ} (he : IsEffectiveMeshBound T W e) {v w : T.V}
    (hvw : touchingEdge T W v w) : ‖T.pos w - T.pos v‖ ≤ 2 * e := by
  have key : ∀ a c : T.V, a ∈ W → T.adj a c → dist (T.pos a) (T.pos c) ≤ 2 * e := fun a c ha hac => by
    obtain ⟨z, hza, hzc⟩ := hac.2.1
    have h1 := he.dist_le a ha _ (interior_subset (T.pos_mem_interior a)) z hza
    have h2 := he.facet_dist_le a ha c hac z ⟨hza, hzc⟩
    linarith [dist_triangle (T.pos a) z (T.pos c)]
  rw [← dist_eq_norm]
  rcases hvw.2 with hv | hw
  · rw [dist_comm]
    exact key v w hv hvw.1
  · exact key w v hw (T.adj_symm hvw.1)

lemma IsEffectiveMeshBound.mono' {W W' : Set T.V} {e : ℝ} (he : IsEffectiveMeshBound T W e) (h : W' ⊆ W) :
    IsEffectiveMeshBound T W' e :=
  ⟨he.nonneg, fun v hv => he.dist_le v (h hv), fun v hv => he.facet_dist_le v (h hv)⟩

/-- The iteration of the proof of Thm 5.6 (blueprint W3): `κ_i = T ε^θ`, `τ_i = 2ε`, with (5.59) and (5.62). -/
theorem exists_constant_iteration (hd : 2 ≤ d) (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (hz : ZeroPerimeterAtInfinity T) (hcov : ∀ v ∈ A, EssentiallyCovered T v)
    {Γ θ Dh Astar ε : ℝ} (hΓ : 0 ≤ Γ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hDh : 1 ≤ Dh)
    (hdiam : Metric.ediam (starRegion T A) ≤ ENNReal.ofReal Dh)
    (hAstar : massArea T b A ≤ ENNReal.ofReal Astar) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hmesh : IsEffectiveMeshBound T A ε) (hsmall : Γ * ε ^ (2 * θ) ≤ d / 4)
    (hE : CellEnergyBound T hfin b A f φ Γ θ)
    (hsol : ∀ S ⊆ A, ∃ u', IsDiscreteSolution T hfin b S f u' ∧ ∀ v ∉ S, u' v = φ v)
    {uD : T.V → ℝ} (huD : IsDiscreteSolution T hfin b A f uD) (heq : ∀ v ∉ A, uD v = φ v) :
    ∃ (κ τ : ℕ → ℝ) (u : ℕ → T.V → ℝ), IsIteration T hfin b A f φ κ τ u ∧ u 0 = uD ∧ (∀ i, 0 ≤ κ i) ∧
      (∀ i v, v ∉ iterCore T φ κ τ u i → |uD v - φ v| ≤ (i + 1) * ((2 * Dh * √Γ + 1 + 2) * ε ^ θ)) ∧
      ∀ i, massArea T b (iterCore T φ κ τ u i) ≤ ENNReal.ofReal (Astar / 2 ^ i) := by
  have hDh0 : 0 ≤ Dh := by linarith
  have hacc := cellsAccessible_of_essentiallyCovered hd hbd hz hcov
  set Thr : ℝ := 2 * Dh * √Γ + 1 with hThr
  have hThr0 : 0 < Thr := by positivity
  have hs0 : 0 < Thr * ε ^ θ := by positivity
  obtain ⟨u, δ, hit0, hu0, -, -⟩ := exists_isIteration (T := T) (hfin := hfin) (b := b) (A := A) (f := f)
    (φ := φ) hsol huD heq (fun _ => 0) (fun _ => Thr * ε ^ θ) (fun _ => 2 * ε) 0 (fun _ => hs0.le)
  set κ : ℕ → ℝ := fun _ => Thr * ε ^ θ with hκdef
  set τ : ℕ → ℝ := fun _ => 2 * ε with hτdef
  have hit : IsIteration T hfin b A f φ κ τ u := hit0
  have hκ : ∀ i, 0 ≤ κ i := fun _ => hs0.le
  have hτ : ∀ i, 0 ≤ τ i := fun _ => by positivity
  have hSA := hit.iterCore_subset hκ
  have hstep : ∀ i, massArea T b (iterCore T φ κ τ u (i + 1)) ≤ massArea T b (iterCore T φ κ τ u i) / 2 := by
    intro i
    refine massArea_coreSet_le_half (W := iterCore T φ κ τ u i) (hfin := hfin) (c := Γ * ε ^ (2 * θ)) (Dh := Dh)
      hd hbd hz (fun x hx => hcov x (hSA i hx)) (fun x hx => by simp [hit.eq_succ i x hx]) (by positivity) hs0 hDh
      ((Metric.ediam_mono (biUnion_subset_biUnion_left (hSA i))).trans hdiam) ?_ hsmall
      (hE _ (hSA i) _ (hit.sol_succ i) (hit.eq_succ i) ε (hmesh.mono' (hSA i)) hε1)
      (fun x y hxy => (hmesh.mono' (hSA i)).norm_pos_sub_le hxy)
    rw [rpow_two_mul_eq_sq hε.le]
    have h1 := four_mul_le_threshold_sq hDh0 hΓ
    calc 4 * Dh ^ 2 * (Γ * (ε ^ θ) ^ 2) = (4 * Dh ^ 2 * Γ) * (ε ^ θ) ^ 2 := by ring
      _ ≤ Thr ^ 2 * (ε ^ θ) ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  refine ⟨κ, τ, u, hit, hu0, hκ, fun i v hv => ?_, fun i => ?_⟩
  · have hmain := hit.abs_zero_sub_le_of_notMem hκ hτ hacc hv
    rw [hu0] at hmain
    refine hmain.trans ?_
    have h4 : ε ≤ ε ^ θ := by
      calc ε = ε ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ε ^ θ := Real.rpow_le_rpow_of_exponent_ge' hε.le hε1 hθ0.le hθ1
    simp only [hκdef, hτdef, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  · refine (IsIteration.massArea_le hstep i).trans ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    gcongr
    exact (massArea_mono (hSA 0)).trans hAstar

/-- The index `i_K` of (5.63), for a threshold `y ≤ ½`: `A* 2^{-i} < y` with `i + 1 ≤ (|log₂ A*| + 4) log₂(1/y)`. -/
lemma exists_nat_div_two_pow_lt {Astar y : ℝ} (hA : 0 < Astar) (hy : 0 < y) (hy2 : y ≤ 1 / 2) :
    ∃ i : ℕ, Astar / 2 ^ i < y ∧ (i : ℝ) + 1 ≤ (|Real.logb 2 Astar| + 4) * Real.logb 2 y⁻¹ := by
  have hb : (1 : ℝ) < 2 := by norm_num
  set l := Real.logb 2 y⁻¹ with hl
  set a := Real.logb 2 Astar with ha
  have hl1 : 1 ≤ l := by
    rw [hl, Real.le_logb_iff_rpow_le hb (inv_pos.2 hy), Real.rpow_one, le_inv_comm₀ (by norm_num) hy]
    simpa using hy2
  set X := l + a + 1 with hX
  have ht0 : 0 ≤ max 0 X := le_max_left _ _
  refine ⟨⌈max 0 X⌉₊, ?_, ?_⟩
  · have hle : X ≤ ⌈max 0 X⌉₊ := (le_max_right 0 X).trans (Nat.le_ceil _)
    set i := ⌈max 0 X⌉₊
    have h1 : Astar = (2 : ℝ) ^ a := (Real.rpow_logb (by norm_num) (by norm_num) hA).symm
    have h2 : y = (2 : ℝ) ^ (-l) := by
      rw [hl, Real.logb_inv, neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hy]
    have h3 : (2 : ℝ) ^ i = (2 : ℝ) ^ (i : ℝ) := (Real.rpow_natCast _ _).symm
    have h4 : y * (2 : ℝ) ^ (i : ℝ) = (2 : ℝ) ^ (-l + i) := by
      rw [Real.rpow_add (by norm_num), ← h2]
    rw [h3, div_lt_iff₀ (by positivity), h4]
    calc Astar = (2 : ℝ) ^ a := h1
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt hb (by linarith)
  · have hlt : (⌈max 0 X⌉₊ : ℝ) < max 0 X + 1 := Nat.ceil_lt_add_one ht0
    have ha' := le_abs_self a
    have ha0 := abs_nonneg a
    have h5 : |a| * 1 ≤ |a| * l := mul_le_mul_of_nonneg_left hl1 ha0
    rcases le_total X 0 with hx | hx
    · have h7 := max_eq_left hx
      linarith
    · have h7 := max_eq_right hx
      linarith

/-- **Paper (5.65)** (blueprint W3, proof of Thm 5.5), abstract form: if `Vol(P_v) ≥ y` on `A`, `y ≤ ½`, then
`|u_D - φ| ≤ C₁ ε^θ log(1/y)` everywhere, with `C₁ = (T + 2)(|log₂ A*| + 4) / log 2`. The sets `S_i` become empty, so the
local bound Lemma 5.1 and the densities play no role. -/
theorem abs_sub_le_of_volume_lower_bound (hd : 2 ≤ d) (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (hz : ZeroPerimeterAtInfinity T) (hcov : ∀ v ∈ A, EssentiallyCovered T v)
    {Γ θ Dh Astar ε y : ℝ} (hΓ : 0 ≤ Γ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hDh : 1 ≤ Dh)
    (hdiam : Metric.ediam (starRegion T A) ≤ ENNReal.ofReal Dh)
    (hAstar : massArea T b A ≤ ENNReal.ofReal Astar) (hAstar0 : 0 < Astar) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hmesh : IsEffectiveMeshBound T A ε) (hsmall : Γ * ε ^ (2 * θ) ≤ d / 4)
    (hE : CellEnergyBound T hfin b A f φ Γ θ)
    (hsol : ∀ S ⊆ A, ∃ u', IsDiscreteSolution T hfin b S f u' ∧ ∀ v ∉ S, u' v = φ v)
    {uD : T.V → ℝ} (huD : IsDiscreteSolution T hfin b A f uD) (heq : ∀ v ∉ A, uD v = φ v)
    (hy : 0 < y) (hy2 : y ≤ 1 / 2) (hvol : ∀ v ∈ A, ENNReal.ofReal y ≤ volume (T.cell v).carrier) (v : T.V) :
    |uD v - φ v| ≤ (2 * Dh * √Γ + 1 + 2) * (|Real.logb 2 Astar| + 4) * (ε ^ θ * Real.logb 2 y⁻¹) := by
  obtain ⟨κ, τ, u, hit, -, hκ, hbound, harea⟩ := exists_constant_iteration hd hbd hz hcov hΓ hθ0 hθ1 hDh hdiam
    hAstar hε hε1 hmesh hsmall hE hsol huD heq
  obtain ⟨i, hi, hi1⟩ := exists_nat_div_two_pow_lt hAstar0 hy hy2
  have hnot : v ∉ iterCore T φ κ τ u i := fun hvS => by
    have hvA := hit.iterCore_subset hκ i hvS
    have h1 : volume (T.cell v).carrier ≤ massArea T b (iterCore T φ κ τ u i) :=
      (volume_cell_le_volume_starCell v).trans (volume_starCell_le_massArea hvS)
    have h2 := (hvol v hvA).trans (h1.trans (harea i))
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    linarith
  refine (hbound i v hnot).trans ?_
  have h0 : 0 ≤ (2 * Dh * √Γ + 1 + 2) * ε ^ θ := by
    have : 0 ≤ Dh := by linarith
    positivity
  calc ((i : ℝ) + 1) * ((2 * Dh * √Γ + 1 + 2) * ε ^ θ)
      ≤ ((|Real.logb 2 Astar| + 4) * Real.logb 2 y⁻¹) * ((2 * Dh * √Γ + 1 + 2) * ε ^ θ) :=
        mul_le_mul_of_nonneg_right hi1 h0
    _ = _ := by ring

/-- The component of `x` in `S ⊆ A'` lies in its component in `A'`. -/
lemma componentOf_subset_componentOf {S A' : Set T.V} (h : S ⊆ A') (x : S) :
    componentOf T S x ⊆ componentOf T A' ⟨x, h x.2⟩ := by
  rintro _ ⟨y, hy, rfl⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy
  have hr : (inducedGraph T S).Reachable x y := (SimpleGraph.ConnectedComponent.exact hy).symm
  let φ' : inducedGraph T S →g inducedGraph T A' :=
    { toFun := fun a => ⟨a, h a.2⟩
      map_rel' := fun hab => hab }
  have hr' := hr.map φ'
  refine ⟨⟨y, h y.2⟩, ?_, rfl⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  exact (SimpleGraph.ConnectedComponent.sound hr').symm

/-- **Paper Thm 5.6, (5.55)** (blueprint W3), abstract form, for `y ≤ ½`: with `A_y = {v ∈ A : Vol(P_v) < y}` and `R` a bound of
`diam(Q_L)` over the components `L` of `A_y` (`R_K` of (5.54), for `y = ε^K`),
`|u_D - φ| ≤ C₁ ε^θ log(1/y) + L_C R + (M_f + M_b M_u) R² / d`. -/
theorem abs_sub_le_of_thin_components (hd : 2 ≤ d) (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (hz : ZeroPerimeterAtInfinity T) (hcov : ∀ v ∈ A, EssentiallyCovered T v)
    {Γ θ Dh Astar ε y : ℝ} (hΓ : 0 ≤ Γ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hDh : 1 ≤ Dh)
    (hdiam : Metric.ediam (starRegion T A) ≤ ENNReal.ofReal Dh)
    (hAstar : massArea T b A ≤ ENNReal.ofReal Astar) (hAstar0 : 0 < Astar) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hmesh : IsEffectiveMeshBound T A ε) (hsmall : Γ * ε ^ (2 * θ) ≤ d / 4)
    (hE : CellEnergyBound T hfin b A f φ Γ θ)
    (hsol : ∀ S ⊆ A, ∃ u', IsDiscreteSolution T hfin b S f u' ∧ ∀ v ∉ S, u' v = φ v)
    {uD : T.V → ℝ} (huD : IsDiscreteSolution T hfin b A f uD) (heq : ∀ v ∉ A, uD v = φ v)
    (hy : 0 < y) (hy2 : y ≤ 1 / 2) {Mf Mb Mu LC R : ℝ}
    (hMf : 0 ≤ Mf) (hMb : 0 ≤ Mb) (hMu : 0 ≤ Mu) (hLC : 0 ≤ LC)
    (hf : ∀ v ∈ A, |f v| ≤ Mf * (volume (T.cell v).carrier).toReal)
    (hb : ∀ v ∈ A, (b v : ℝ) ≤ Mb * (volume (T.cell v).carrier).toReal)
    (hφ : ∀ v ∈ A, |φ v| ≤ Mu)
    (hLip : ∀ v ∈ A, ∀ w ∈ T.closedVertexSet A, |φ w - φ v| ≤ LC * ‖T.pos w - T.pos v‖)
    (hR0 : 0 ≤ R)
    (hR : ∀ x : {v | v ∈ A ∧ volume (T.cell v).carrier < ENNReal.ofReal y},
      Metric.ediam (starRegion T (componentOf T _ x)) ≤ ENNReal.ofReal R) (v : T.V) :
    |uD v - φ v| ≤ (2 * Dh * √Γ + 1 + 2) * (|Real.logb 2 Astar| + 4) * (ε ^ θ * Real.logb 2 y⁻¹) +
      LC * R + (Mf + Mb * Mu) * (R ^ 2 / d) := by
  have hDh0 : 0 ≤ Dh := by linarith
  have hacc := cellsAccessible_of_essentiallyCovered hd hbd hz hcov
  obtain ⟨κ, τ, u, hit, hu0, hκ, hbound, harea⟩ := exists_constant_iteration hd hbd hz hcov hΓ hθ0 hθ1 hDh hdiam
    hAstar hε hε1 hmesh hsmall hE hsol huD heq
  obtain ⟨i, hi, hi1⟩ := exists_nat_div_two_pow_lt hAstar0 hy hy2
  set M := (2 * Dh * √Γ + 1 + 2) * (|Real.logb 2 Astar| + 4) * (ε ^ θ * Real.logb 2 y⁻¹) with hM
  have hl1 : 0 ≤ Real.logb 2 y⁻¹ := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (inv_pos.2 hy), Real.rpow_zero, le_inv_comm₀ (by norm_num) hy]
    simpa using hy2.trans (by norm_num)
  have hM0 : 0 ≤ M := by positivity
  have hoff : ∀ w, w ∉ iterCore T φ κ τ u i → |uD w - φ w| ≤ M := fun w hw => by
    refine (hbound i w hw).trans ?_
    have h0 : 0 ≤ (2 * Dh * √Γ + 1 + 2) * ε ^ θ := by positivity
    calc ((i : ℝ) + 1) * ((2 * Dh * √Γ + 1 + 2) * ε ^ θ)
        ≤ ((|Real.logb 2 Astar| + 4) * Real.logb 2 y⁻¹) * ((2 * Dh * √Γ + 1 + 2) * ε ^ θ) :=
          mul_le_mul_of_nonneg_right hi1 h0
      _ = _ := by rw [hM]; ring
  have hextra : 0 ≤ LC * R + (Mf + Mb * Mu) * (R ^ 2 / d) := by positivity
  by_cases hvS : v ∈ iterCore T φ κ τ u i
  swap
  · have := hoff v hvS
    linarith
  set S := iterCore T φ κ τ u i with hS
  have hSA : S ⊆ A := hit.iterCore_subset hκ i
  set Ay : Set T.V := {v | v ∈ A ∧ volume (T.cell v).carrier < ENNReal.ofReal y} with hAy
  have hSAy : S ⊆ Ay := fun x hx => by
    refine ⟨hSA hx, ?_⟩
    have h1 : volume (T.cell x).carrier ≤ massArea T b S :=
      (volume_cell_le_volume_starCell x).trans (volume_starCell_le_massArea hx)
    refine (h1.trans (harea i)).trans_lt ?_
    exact (ENNReal.ofReal_lt_ofReal_iff hy).2 hi
  -- Lemma 5.1 on the component of `v` in `S_i`
  refine (huD.mono hSA).abs_sub_le_of_component hd hbd hz (fun x hx => hcov x (hSA hx)) hMf hMb hMu hLC hM0
    (fun x hx => hf x (hSA hx)) (fun x hx => hb x (hSA hx)) (fun x hx => hφ x (hSA hx))
    (fun x hx w hw => hLip x (hSA hx) w (closedVertexSet_mono hSA (Or.inr hw)))
    (fun w hw => hoff w hw.1) ⟨v, hvS⟩ fun x hx w hw => ?_
  have hsubL := componentOf_subset_componentOf hSAy (⟨v, hvS⟩ : S)
  have hdiamL := hR ⟨v, hSAy hvS⟩
  have hreg : starRegion T (componentOf T S ⟨v, hvS⟩) ⊆ starRegion T (componentOf T Ay ⟨v, hSAy hvS⟩) :=
    biUnion_subset_biUnion_left hsubL
  have hfinite : Metric.ediam (starRegion T (componentOf T S ⟨v, hvS⟩)) ≤ ENNReal.ofReal R :=
    (Metric.ediam_mono hreg).trans hdiamL
  have h1 := norm_pos_sub_le_toReal_ediam (hfinite.trans_lt ENNReal.ofReal_lt_top).ne (Or.inl hx) hw
  exact h1.trans (ENNReal.toReal_le_of_le_ofReal hR0 hfinite)

end ParameterizedWalk
