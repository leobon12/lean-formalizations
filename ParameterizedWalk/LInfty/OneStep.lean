import ParameterizedWalk.LInfty.LocalBound

/-!
# One step of the iteration (Paper Lemmas 5.3 and 5.C)

Blueprint W3:

* `dim_mul_tsum_dualVolume_le_edgeEnergy`: Lemma 5.3 = [BRG25, Lemma 3.5], (5.22), for an oriented set of edges with
  large gradient;
* `massArea`: `𝒜(Z) = max(Vol(Q_Z), μ(P_Z))`, with `∑_Z b` for `μ(P_Z)`;
* `levelSet`, `coreSet`: the sets `N`, `S'`;
* `massArea_coreSet_le_half`: Lemma 5.C, with the energy bound `𝓔_W(g) ≤ c 𝒜(W)` (the conclusion of Cor 4.G, (5.C1)) as a
  hypothesis.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk CellGeometry

variable {d : ℕ} {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {b : T.V → ℝ≥0} {A W : Set T.V}

/-- `𝒜(Z) = max(Vol(Q_Z), ∑_{v ∈ Z} b(v))` (blueprint W3, §5.3; `∑_Z b = μ(P_Z)` for `b = μ(P_·)`). -/
noncomputable def massArea (T : OrthogonalTiling d) (b : T.V → ℝ≥0) (Z : Set T.V) : ℝ≥0∞ :=
  max (volume (starRegion T Z)) (∑' v, Z.indicator (fun v => (b v : ℝ≥0∞)) v)

/-- `N = {v : |g(v)| > s}`. -/
def levelSet (g : T.V → ℝ) (s : ℝ) : Set T.V := {v | s < |g v|}

/-- `S' = N \ {v ∈ N : ∃ w ∼ v, w ∉ N, |∇g(v, w)| ≤ τ}`. -/
def coreSet (T : OrthogonalTiling d) (g : T.V → ℝ) (s τ : ℝ) : Set T.V :=
  {v | v ∈ levelSet g s ∧ ∀ w, T.adj v w → w ∉ levelSet g s → τ < |g v - g w|}

lemma coreSet_subset_levelSet (g : T.V → ℝ) (s τ : ℝ) : coreSet T g s τ ⊆ levelSet g s := fun _ hv => hv.1

lemma levelSet_subset {g : T.V → ℝ} {s : ℝ} (hs : 0 ≤ s) (h0 : ∀ v ∉ W, g v = 0) : levelSet g s ⊆ W := by
  intro v hv
  by_contra hvW
  have := hv
  have h : s < |g v| := this
  rw [h0 v hvW, abs_zero] at h
  linarith

lemma energyTerm_swap (g : T.V → ℝ) (p : T.V × T.V) : energyTerm T A g p.swap = energyTerm T A g p := by
  by_cases hp : touchingEdge T A p.1 p.2
  · have hp' : touchingEdge T A p.2 p.1 := ⟨T.adj_symm hp.1, hp.2.symm⟩
    rw [energyTerm, energyTerm, Set.indicator_of_mem (show p.swap ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2} from hp'),
      Set.indicator_of_mem (show p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2} from hp), Prod.fst_swap, Prod.snd_swap,
      T.conductanceReal_symm]
    ring
  · have hp' : ¬touchingEdge T A p.2 p.1 := fun h => hp ⟨T.adj_symm h.1, h.2.symm⟩
    rw [energyTerm, energyTerm, Set.indicator_of_notMem (show p.swap ∉ {p : T.V × T.V | touchingEdge T A p.1 p.2} from hp'),
      Set.indicator_of_notMem (show p ∉ {p : T.V × T.V | touchingEdge T A p.1 p.2} from hp)]

/-- An oriented set of edges takes at most half the energy. -/
lemma tsum_energyTerm_oriented_le {S : Set (T.V × T.V)} (hS : IsOrientedEdgeSet S) (g : T.V → ℝ) :
    ∑' p : S, ENNReal.ofReal (energyTerm T A g p) ≤ edgeEnergy T A g := by
  set E : T.V × T.V → ℝ≥0∞ := fun p => ENNReal.ofReal (energyTerm T A g p) with hE
  have hsw : ∀ p, E p.swap = E p := fun p => by simp only [hE, energyTerm_swap]
  set S' : Set (T.V × T.V) := {p | p.swap ∈ S} with hS'
  have h1 : ∑' p, S'.indicator E p = ∑' p, S.indicator E p := by
    rw [← (Equiv.prodComm T.V T.V).tsum_eq (fun p => S.indicator E p)]
    refine tsum_congr fun p => ?_
    by_cases hp : p.swap ∈ S
    · rw [Set.indicator_of_mem (show p ∈ S' from hp), Equiv.prodComm_apply, Set.indicator_of_mem hp, hsw]
    · rw [Set.indicator_of_notMem (show p ∉ S' from hp), Equiv.prodComm_apply, Set.indicator_of_notMem hp]
  have h2 : ∑' p, S.indicator E p + ∑' p, S'.indicator E p ≤ ∑' p, E p := by
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun p => ?_
    by_cases hp : p ∈ S
    · have hp' : p ∉ S' := hS.antisymm p hp
      rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hp', add_zero]
    · rw [Set.indicator_of_notMem hp, zero_add]
      exact Set.indicator_le_self _ _ _
  rw [h1] at h2
  rw [tsum_subtype S E, edgeEnergy_eq_tsum, ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl (by simp)),
    mul_two]
  exact h2

/-- **Paper Lemma 5.3 = [BRG25, Lemma 3.5]** (blueprint W3, (5.22)), for an oriented set `S` of edges of `Ē[A]`:
if `‖e‖ ≤ τ < |∇g(e)|` on `S`, then `d ∑_{e ∈ S} Vol(Q_e) ≤ 𝒟(g, Ē[A])`. -/
theorem dim_mul_tsum_dualVolume_le_edgeEnergy (hd : 1 ≤ d) {S : Set (T.V × T.V)} (hS : IsOrientedEdgeSet S)
    (hA : ∀ p ∈ S, touchingEdge T A p.1 p.2) {g : T.V → ℝ} {τ : ℝ}
    (hnorm : ∀ p ∈ S, ‖T.pos p.2 - T.pos p.1‖ ≤ τ) (hlarge : ∀ p ∈ S, τ < |g p.1 - g p.2|) :
    (d : ℝ≥0∞) * ∑' p : S, T.toTilingData.dualVolume p.1.1 p.1.2 ≤ edgeEnergy T A g := by
  refine le_trans ?_ (tsum_energyTerm_oriented_le hS g)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  have hadj := hS.adj p.1 p.2
  rw [← ofReal_norm_mul_facetVolume hd hadj]
  have hp : (p : T.V × T.V) ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2} := hA p.1 p.2
  rw [energyTerm, Set.indicator_of_mem hp]
  have hvol : ENNReal.ofReal ‖T.pos p.1.2 - T.pos p.1.1‖ * T.facetVolume p.1.1 p.1.2 =
      ENNReal.ofReal (T.conductanceReal p.1.1 p.1.2 * ‖T.pos p.1.2 - T.pos p.1.1‖ ^ 2) := by
    rw [conductance_mul_norm_sq hadj, ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_toReal (T.toTilingData.facetVolume_ne_top hadj)]
  rw [hvol]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (T.conductanceReal_nonneg _ _))
  have h1 := hnorm p.1 p.2
  have h2 := hlarge p.1 p.2
  have h3 : ‖T.pos p.1.2 - T.pos p.1.1‖ ≤ |g p.1.2 - g p.1.1| := by
    rw [abs_sub_comm]
    linarith
  calc ‖T.pos p.1.2 - T.pos p.1.1‖ ^ 2 ≤ |g p.1.2 - g p.1.1| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    _ = _ := sq_abs _

/-- Cancellation of a positive real factor. -/
private lemma le_of_ofReal_mul_le_ofReal_mul {s : ℝ} (hs : 0 < s) {x y : ℝ≥0∞}
    (h : ENNReal.ofReal s * x ≤ ENNReal.ofReal s * y) : x ≤ y :=
  (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top).1 h

/-- **Paper Lemma 5.C (one step)** (blueprint W3), for `g = u - u_C`, vanishing off `W`, with `s = T 𝔢^{1-δ̄}`
and `c = Γ 𝔢^{2(1-δ̄)}`: if `𝓔_W(g) ≤ c 𝒜(W)` (5.C1), `T² ≥ 4 D̂² Γ` and `c ≤ d / 4`, then `𝒜(S') ≤ ½ 𝒜(W)`. -/
theorem massArea_coreSet_le_half (hd : 2 ≤ d) (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (hz : ZeroPerimeterAtInfinity T) (hcov : ∀ v ∈ W, EssentiallyCovered T v) {g : T.V → ℝ}
    (h0 : ∀ v ∉ W, g v = 0) {c s τ Dh : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (hDh : 1 ≤ Dh)
    (hdiam : Metric.ediam (starRegion T W) ≤ ENNReal.ofReal Dh) (hs2 : 4 * Dh ^ 2 * c ≤ s ^ 2)
    (hcd : c ≤ d / 4) (hE : cellEnergy T hfin b W g ≤ ENNReal.ofReal c * massArea T b W)
    (hτ : ∀ v w, touchingEdge T W v w → ‖T.pos w - T.pos v‖ ≤ τ) :
    massArea T b (coreSet T g s τ) ≤ massArea T b W / 2 := by
  have hcount := countable_vertices T
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hDh0 : 0 ≤ Dh := by linarith
  set 𝒜 := massArea T b W with h𝒜
  set N := levelSet g s with hN
  have hNW : N ⊆ W := levelSet_subset hs.le h0
  have hs20 : 0 < s ^ 2 := by positivity
  have hs4 : ENNReal.ofReal (s ^ 2 / 4) = ENNReal.ofReal (s ^ 2) / 4 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hdiv4 : ENNReal.ofReal (s ^ 2) * (𝒜 / 4) = ENNReal.ofReal (s ^ 2 / 4) * 𝒜 := by
    rw [hs4, div_eq_mul_inv, div_eq_mul_inv]
    ring
  -- the energy controls the Dirichlet and killing parts
  have hEdge : edgeEnergy T W g ≤ ENNReal.ofReal c * 𝒜 := (edgeEnergy_le_cellEnergy g).trans hE
  have hKill : killingEnergy b Wᶜ g ≤ ENNReal.ofReal c * 𝒜 :=
    (killingEnergy_le_killedEnergy (G := touchingCellGraph T hfin W) g).trans hE
  -- the volume of `P_N` (the paper's (5.40))
  set X := ∑' v, N.indicator (fun v => volume (T.cell v).carrier) v with hX
  have hX1 : X ≤ 𝒜 / 4 := by
    refine le_of_ofReal_mul_le_ofReal_mul hs20 ?_
    calc ENNReal.ofReal (s ^ 2) * X
        = ∑' v, ENNReal.ofReal (s ^ 2) * N.indicator (fun v => volume (T.cell v).carrier) v :=
          ENNReal.tsum_mul_left.symm
      _ ≤ ∑' v, W.indicator (fun v => ENNReal.ofReal (g v ^ 2) * volume (T.cell v).carrier) v := by
          refine ENNReal.tsum_le_tsum fun v => ?_
          by_cases hv : v ∈ N
          · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (hNW hv)]
            have : s < |g v| := hv
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            rw [← sq_abs (g v)]
            exact pow_le_pow_left₀ hs.le this.le 2
          · rw [Set.indicator_of_notMem hv, mul_zero]
            exact zero_le
      _ ≤ Metric.ediam (starRegion T W) ^ 2 * edgeEnergy T W g :=
          tsum_sq_mul_volume_le hd hbd hz hcov fun u hu => h0 u hu.1
      _ ≤ ENNReal.ofReal Dh ^ 2 * (ENNReal.ofReal c * 𝒜) := by gcongr
      _ = ENNReal.ofReal (Dh ^ 2 * c) * 𝒜 := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hDh0, mul_assoc]
      _ ≤ ENNReal.ofReal (s ^ 2 / 4) * 𝒜 := by
          gcongr
          linarith
      _ = _ := hdiv4.symm
  -- the mass of `P_N` (the paper's (5.43))
  set Y := ∑' v, N.indicator (fun v => (b v : ℝ≥0∞)) v with hY
  have hY1 : Y ≤ 𝒜 / 4 := by
    refine le_of_ofReal_mul_le_ofReal_mul hs20 ?_
    calc ENNReal.ofReal (s ^ 2) * Y
        = ∑' v, ENNReal.ofReal (s ^ 2) * N.indicator (fun v => (b v : ℝ≥0∞)) v :=
          ENNReal.tsum_mul_left.symm
      _ ≤ killingEnergy b Wᶜ g := by
          refine ENNReal.tsum_le_tsum fun v => ?_
          rw [compl_compl]
          by_cases hv : v ∈ N
          · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (hNW hv), ← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_mul hs20.le]
            refine ENNReal.ofReal_le_ofReal ?_
            have : s < |g v| := hv
            have h3 : s ^ 2 ≤ g v ^ 2 := by
              rw [← sq_abs (g v)]
              exact pow_le_pow_left₀ hs.le this.le 2
            have h4 := (b v).coe_nonneg
            nlinarith
          · rw [Set.indicator_of_notMem hv, mul_zero]
            exact zero_le
      _ ≤ ENNReal.ofReal c * 𝒜 := hKill
      _ ≤ ENNReal.ofReal (s ^ 2 / 4) * 𝒜 := by
          have h1 : 1 ≤ Dh ^ 2 := by nlinarith
          have h2 : c ≤ Dh ^ 2 * c := by nlinarith
          gcongr
          linarith
      _ = _ := hdiv4.symm
  -- the edges leaving `N` from `S'` (the paper's (5.41))
  set S' := coreSet T g s τ with hS'
  set F : Set (T.V × T.V) := {p | p.1 ∈ S' ∧ T.adj p.1 p.2 ∧ p.2 ∉ N} with hF
  have hFor : IsOrientedEdgeSet F := ⟨fun p hp => hp.2.1, fun p hp hsw => hsw.2.2 hp.1.1⟩
  set Z := ∑' p : F, T.toTilingData.dualVolume p.1.1 p.1.2 with hZ
  have hZ1 : Z ≤ 𝒜 / 4 := by
    have h1 : (d : ℝ≥0∞) * Z ≤ edgeEnergy T W g :=
      dim_mul_tsum_dualVolume_le_edgeEnergy (τ := τ) (by omega) hFor
        (fun p hp => ⟨hp.2.1, Or.inl (hNW hp.1.1)⟩)
        (fun p hp => hτ _ _ ⟨hp.2.1, Or.inl (hNW hp.1.1)⟩)
        (fun p hp => hp.1.2 _ hp.2.1 hp.2.2)
    have h2 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    refine (ENNReal.mul_le_mul_iff_right h2 (ENNReal.natCast_ne_top d)).1 ?_
    calc (d : ℝ≥0∞) * Z ≤ ENNReal.ofReal c * 𝒜 := h1.trans hEdge
      _ ≤ ENNReal.ofReal (d / 4) * 𝒜 := by gcongr
      _ = _ := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast, div_eq_mul_inv,
            div_eq_mul_inv]
          norm_num
          ring
  -- covering `Q_{S'}` (the paper's (5.39))
  have hcover : starRegion T S' ⊆ (⋃ v ∈ N, (T.cell v).carrier) ∪
      ⋃ p : F, T.toTilingData.dualPolytope p.1.1 p.1.2 := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hx
    have hvN : v ∈ N := hv.1
    rcases hxv with hxv | hxv
    · exact Or.inl (mem_iUnion₂.2 ⟨v, hvN, hxv⟩)
    · obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hxv
      by_cases hwN : w ∈ N
      · rcases T.toTilingData.dualPolytope_subset_cells v w hxw with h | h
        · exact Or.inl (mem_iUnion₂.2 ⟨v, hvN, h⟩)
        · exact Or.inl (mem_iUnion₂.2 ⟨w, hwN, h⟩)
      · exact Or.inr (mem_iUnion.2 ⟨⟨(v, w), hv, hw, hwN⟩, hxw⟩)
  have hvolN : volume (⋃ v ∈ N, (T.cell v).carrier) ≤ X := by
    rw [hX, ← tsum_subtype N fun v => volume (T.cell v).carrier]
    exact measure_biUnion_le _ N.to_countable _
  have hvolF : volume (⋃ p : F, T.toTilingData.dualPolytope p.1.1 p.1.2) ≤ Z := by
    rw [hZ, tsum_dualVolume_eq_volume_iUnion (by omega) hFor]
  have hhalf : 𝒜 / 4 + 𝒜 / 4 = 𝒜 / 2 := by
    rw [ENNReal.div_add_div_same, ← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
  refine max_le ?_ ?_
  · calc volume (starRegion T S') ≤ volume ((⋃ v ∈ N, (T.cell v).carrier) ∪
          ⋃ p : F, T.toTilingData.dualPolytope p.1.1 p.1.2) := measure_mono hcover
      _ ≤ X + Z := (measure_union_le _ _).trans (add_le_add hvolN hvolF)
      _ ≤ 𝒜 / 4 + 𝒜 / 4 := add_le_add hX1 hZ1
      _ = _ := hhalf
  · calc ∑' v, S'.indicator (fun v => (b v : ℝ≥0∞)) v ≤ Y :=
        ENNReal.tsum_le_tsum fun v => Set.indicator_le_indicator_of_subset
          (coreSet_subset_levelSet g s τ) (fun _ => zero_le) v
      _ ≤ 𝒜 / 4 := hY1
      _ ≤ 𝒜 / 2 := by rw [← hhalf]; exact le_self_add

end ParameterizedWalk
