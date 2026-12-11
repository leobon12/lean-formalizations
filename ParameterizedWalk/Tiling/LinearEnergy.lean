import ParameterizedWalk.Tiling.NoFlux
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Discrete gradients at zero perimeter; affine functions minimize the energy

Blueprint W2 Lemma 3.G and Proposition 3.9 (paper Prop 3.9): affine functions are the unique minimizers of `E_A` among
functions with the same values on `∂A`, for `A` a set of essentially covered cells with connected induced subgraph.
-/

open scoped BigOperators ENNReal NNReal MeasureTheory Topology
open MeasureTheory Filter

namespace ParameterizedWalk.CellGeometry

open BouRabeeGwynne

variable {d : ℕ} {T : OrthogonalTiling d}

/-- Blueprint Lemma 3.G, first claim: a function Lipschitz along the edges of `Ē[A]` has finite energy, by (3.A1). -/
theorem edgeEnergy_ne_top_of_lipschitz (hd : 1 ≤ d)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) {A : Set T.V} {f : T.V → ℝ} {C : ℝ}
    (hf : ∀ v w, touchingEdge T A v w → |f v - f w| ≤ C * ‖T.pos v - T.pos w‖) :
    edgeEnergy T A f ≠ ⊤ := by
  have hsumm : Summable (energyTerm T A f) := by
    refine Summable.of_nonneg_of_le (energyTerm_nonneg A f) (fun p => ?_)
      ((summable_norm_mul_facetVolume hd hb).mul_left (C ^ 2))
    by_cases hp : p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2}
    · have hadj : T.adj p.1 p.2 := hp.1
      rw [energyTerm, Set.indicator_of_mem hp,
        Set.indicator_of_mem (show p ∈ {p : T.V × T.V | T.adj p.1 p.2} from hadj),
        ← conductance_mul_norm_sq hadj]
      have ha := T.conductanceReal_nonneg p.1 p.2
      have hle : (f p.2 - f p.1) ^ 2 ≤ (C * ‖T.pos p.2 - T.pos p.1‖) ^ 2 := by
        have h1 := hf _ _ hp
        rw [norm_sub_rev] at h1
        have h2 : (f p.2 - f p.1) ^ 2 = |f p.1 - f p.2| ^ 2 := by rw [sq_abs]; ring
        rw [h2]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc
        _ ≤ T.conductanceReal p.1 p.2 * (C * ‖T.pos p.2 - T.pos p.1‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hle ha
        _ = _ := by ring
    · rw [energyTerm, Set.indicator_of_notMem hp]
      exact mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun p _ => by positivity) p)
  rw [edgeEnergy_eq_ofReal hsumm]
  exact ENNReal.ofReal_ne_top

/-- The discrete gradient `∇_a f(w, v) = a(w,v)(f(w) - f(v))` as an edge function. -/
noncomputable def edgeGradient (T : OrthogonalTiling d) (f : T.V → ℝ) (w v : T.V) : ℝ :=
  T.conductanceReal w v * (f w - f v)

/-- The divergence of the discrete gradient is the discrete Laplacian. -/
theorem edgeDiv_edgeGradient (f : T.V → ℝ) (v : T.V) :
    edgeDiv T (edgeGradient T f) v = discreteLaplacian T f v := by
  refine tsum_congr fun w => ?_
  by_cases hw : w ∈ T.neighbors v
  · rw [Set.indicator_of_mem hw, edgeGradient, T.conductanceReal_symm]
  · have hna : ¬ T.adj v w := hw
    rw [Set.indicator_of_notMem hw]
    simp [OrthogonalTiling.conductanceReal, hna]

private lemma edgeGradient_bound {A : Set T.V} {f : T.V → ℝ} {C : ℝ}
    (hf : ∀ v w, touchingEdge T A v w → |f v - f w| ≤ C * ‖T.pos v - T.pos w‖) (v w : T.V)
    (h : touchingEdge T A v w) :
    |edgeGradient T f v w| ≤ C * (T.facetVolume v w).toReal := by
  have hadj : T.adj v w := h.1
  have ha := T.conductanceReal_nonneg v w
  rw [edgeGradient, abs_mul, abs_of_nonneg ha]
  have hne : ‖T.pos w - T.pos v‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (T.toTilingData.pos_injective.ne hadj.1.symm))
  have hval : (T.facetVolume v w).toReal = T.conductanceReal v w * ‖T.pos w - T.pos v‖ := by
    rw [T.conductanceReal_of_adj hadj]
    field_simp
  have h1 := hf v w h
  rw [norm_sub_rev] at h1
  rw [hval]
  calc
    _ ≤ T.conductanceReal v w * (C * ‖T.pos w - T.pos v‖) := mul_le_mul_of_nonneg_left h1 ha
    _ = _ := by ring

private lemma edgeGradient_anti (f : T.V → ℝ) (v w : T.V) :
    edgeGradient T f v w = -edgeGradient T f w v := by
  rw [edgeGradient, edgeGradient, T.conductanceReal_symm v w]
  ring

/-- **Blueprint W2 Lemma 3.G, (3.A3)**: for `f` Lipschitz along the edges of `Ē[A]`, `∑_{v ∈ A} |Δf(v)| < ∞`, and `ψ`
bounded on `A`, of finite energy, vanishing on `∂A`: `∑_{e ∈ Ē[A]} a(e) ∇f(e) ∇ψ(e) = -∑_{v ∈ A} Δf(v) ψ(v)`. -/
theorem tsum_gradient_pairing_eq (hd : 2 ≤ d) (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (hz : ZeroPerimeterAtInfinity T) {A : Set T.V} (hconn : (inducedGraph T A).Connected)
    (hfin : ∀ v ∈ A, (T.neighbors v).Finite) {f : T.V → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ v w, touchingEdge T A v w → |f v - f w| ≤ C * ‖T.pos v - T.pos w‖)
    (hΔabs : Summable fun v : A => |discreteLaplacian T f v|)
    {ψ : T.V → ℝ} {M : ℝ} (hM : ∀ v ∈ A, |ψ v| ≤ M) (hψ0 : ∀ u ∈ T.vertexBoundary A, ψ u = 0)
    (hψE : edgeEnergy T A ψ ≠ ⊤) :
    (∑' p, pairingTerm T A (edgeGradient T f) ψ p) / 2 =
      -∑' v : A, discreteLaplacian T f v * ψ v := by
  have hdiv : Summable fun v : A => edgeDiv T (edgeGradient T f) v * ψ v := by
    simp only [edgeDiv_edgeGradient]
    refine Summable.of_norm_bounded (g := fun v : A => |discreteLaplacian T f v| * M)
      (hΔabs.mul_right M) fun v => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM v v.2) (abs_nonneg _)
  have h := tsum_pairingTerm_eq hd hb hz hconn hfin (fun v w _ => edgeGradient_anti f v w) hC
    (edgeGradient_bound hf) hM hψ0 hψE hdiv
  simpa only [edgeDiv_edgeGradient] using h

section Truncation

/-- The truncation `max(min(ψ, M), -M)`. -/
private noncomputable def truncate (M : ℝ) (ψ : T.V → ℝ) (v : T.V) : ℝ := max (min (ψ v) M) (-M)

private lemma abs_truncate_le {M : ℝ} (hM : 0 ≤ M) (ψ : T.V → ℝ) (v : T.V) :
    |truncate M ψ v| ≤ M := by
  rw [abs_le]
  exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩

private lemma truncate_eq_of_abs_le {M : ℝ} {ψ : T.V → ℝ} {v : T.V} (h : |ψ v| ≤ M) :
    truncate M ψ v = ψ v := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [truncate, min_eq_left h2, max_eq_left h1]

private lemma abs_truncate_sub_le (M : ℝ) (ψ : T.V → ℝ) (v w : T.V) :
    |truncate M ψ v - truncate M ψ w| ≤ |ψ v - ψ w| :=
  (abs_max_sub_max_le_abs _ _ _).trans (abs_min_sub_min_le_max _ _ _ _ |>.trans (by
    simp))

end Truncation

/-- **Blueprint W2 Lemma 3.G, last claim**: if `Δf = 0` on `A`, then (3.A3) holds, with right side `0`, without the
boundedness of `ψ`. -/
theorem tsum_gradient_pairing_eq_zero (hd : 2 ≤ d) (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (hz : ZeroPerimeterAtInfinity T) {A : Set T.V} (hconn : (inducedGraph T A).Connected)
    (hfin : ∀ v ∈ A, (T.neighbors v).Finite) {f : T.V → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ v w, touchingEdge T A v w → |f v - f w| ≤ C * ‖T.pos v - T.pos w‖)
    (hΔ : ∀ v ∈ A, discreteLaplacian T f v = 0)
    {ψ : T.V → ℝ} (hψ0 : ∀ u ∈ T.vertexBoundary A, ψ u = 0) (hψE : edgeEnergy T A ψ ≠ ⊤) :
    ∑' p, pairingTerm T A (edgeGradient T f) ψ p = 0 := by
  have hbound := edgeGradient_bound hf
  have hsumm := summable_pairingTerm (by omega) hb hC hbound hψE
  -- the truncations satisfy the identity
  have hzero (n : ℕ) : ∑' p, pairingTerm T A (edgeGradient T f) (truncate (n : ℝ) ψ) p = 0 := by
    have hE : edgeEnergy T A (truncate (n : ℝ) ψ) ≠ ⊤ := by
      refine fun htop => hψE (top_le_iff.mp ?_)
      rw [← htop, edgeEnergy, edgeEnergy]
      refine ENNReal.div_le_div_right (ENNReal.tsum_le_tsum fun p => ?_) _
      by_cases hp : p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2}
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
        refine ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left ?_ (T.conductanceReal_nonneg _ _))
        rw [← sq_abs, ← sq_abs (ψ p.2 - ψ p.1)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncate_sub_le _ _ _ _) 2
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
    have h0 : ∀ u ∈ T.vertexBoundary A, truncate (n : ℝ) ψ u = 0 := by
      intro u hu
      refine truncate_eq_of_abs_le ?_ |>.trans (hψ0 u hu)
      rw [hψ0 u hu, abs_zero]
      positivity
    have h := tsum_gradient_pairing_eq hd hb hz hconn hfin hC hf
      (summable_zero.congr fun v => by rw [hΔ v v.2, abs_zero])
      (M := n) (fun v _ => abs_truncate_le (by positivity) ψ v) h0 hE
    rw [tsum_congr fun v : A => by rw [hΔ v v.2, zero_mul], tsum_zero, neg_zero] at h
    have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
    exact (div_eq_zero_iff.mp h).resolve_right h2
  -- dominated convergence
  have hlim : Tendsto (fun n : ℕ => ∑' p, pairingTerm T A (edgeGradient T f) (truncate (n : ℝ) ψ) p)
      atTop (𝓝 (∑' p, pairingTerm T A (edgeGradient T f) ψ p)) := by
    refine tendsto_tsum_of_dominated_convergence hsumm.abs (fun p => ?_) (Eventually.of_forall fun n p => ?_)
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (max |ψ p.1| |ψ p.2|)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hle : max |ψ p.1| |ψ p.2| ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
      have h1 := truncate_eq_of_abs_le ((le_max_left _ _).trans hle)
      have h2 := truncate_eq_of_abs_le ((le_max_right _ _).trans hle)
      by_cases hp : p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2}
      · simp only [pairingTerm, Set.indicator_of_mem hp, h1, h2]
      · simp only [pairingTerm, Set.indicator_of_notMem hp]
    · by_cases hp : p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2}
      · simp only [pairingTerm, Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_truncate_sub_le _ _ _ _) (abs_nonneg _)
      · simp only [pairingTerm, Set.indicator_of_notMem hp, norm_zero, abs_zero, le_refl]
  simp only [hzero] at hlim
  exact (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- Energy of a difference: `E_A(f - g) ≤ 2 (E_A(f) + E_A(g))`. -/
theorem summable_energyTerm_sub {A : Set T.V} {f g : T.V → ℝ}
    (hf : Summable (energyTerm T A f)) (hg : Summable (energyTerm T A g)) :
    Summable (energyTerm T A fun v => f v - g v) := by
  refine Summable.of_nonneg_of_le (energyTerm_nonneg A _) (fun p => ?_)
    ((hf.add hg).mul_left 2)
  by_cases hp : p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2}
  · simp only [energyTerm, Set.indicator_of_mem hp]
    have ha := T.conductanceReal_nonneg p.1 p.2
    nlinarith [mul_nonneg ha (sq_nonneg ((f p.2 - f p.1) + (g p.2 - g p.1)))]
  · simp only [energyTerm, Set.indicator_of_notMem hp, mul_zero, add_zero, le_refl]

/-- The affine function `v ↦ ⟨c, v⟩ + b` on the vertices. -/
noncomputable def affineOnVertices (T : OrthogonalTiling d) (c : Euc d) (b : ℝ) (v : T.V) : ℝ :=
  inner ℝ c (T.pos v) + b

private lemma affine_lipschitz {A : Set T.V} (c : Euc d) (b : ℝ) (v w : T.V)
    (_ : touchingEdge T A v w) :
    |affineOnVertices T c b v - affineOnVertices T c b w| ≤ ‖c‖ * ‖T.pos v - T.pos w‖ := by
  have : affineOnVertices T c b v - affineOnVertices T c b w = inner ℝ c (T.pos v - T.pos w) := by
    simp only [affineOnVertices, inner_sub_right]
    ring
  rw [this]
  exact abs_real_inner_le_norm _ _

/-- **Paper Prop 3.9; blueprint W2 Proposition 3.9**: let `A` be a nonempty set of essentially covered cells of finite
degree with connected induced subgraph, and `ℓ` affine. Then `E_A(ℓ) < ∞`, and for every `f` with `f = ℓ` on `∂A`:
`E_A(f) ≥ E_A(ℓ)`, with equality only if `f = ℓ` on `B₁A`. -/
theorem affine_edgeEnergy_le (hd : 2 ≤ d) (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (hz : ZeroPerimeterAtInfinity T) {A : Set T.V} (hconn : (inducedGraph T A).Connected)
    (hfin : ∀ v ∈ A, (T.neighbors v).Finite) (hA : ∀ v ∈ A, EssentiallyCovered T v)
    (c : Euc d) (b : ℝ) :
    edgeEnergy T A (affineOnVertices T c b) ≠ ⊤ ∧
      ∀ f : T.V → ℝ, (∀ u ∈ T.vertexBoundary A, f u = affineOnVertices T c b u) →
        edgeEnergy T A (affineOnVertices T c b) ≤ edgeEnergy T A f ∧
        (edgeEnergy T A f = edgeEnergy T A (affineOnVertices T c b) →
          ∀ v ∈ T.closedVertexSet A, f v = affineOnVertices T c b v) := by
  set ℓ := affineOnVertices T c b with hℓ
  have hlip : ∀ v w, touchingEdge T A v w → |ℓ v - ℓ w| ≤ ‖c‖ * ‖T.pos v - T.pos w‖ :=
    fun v w h => affine_lipschitz c b v w h
  have hℓE : edgeEnergy T A ℓ ≠ ⊤ :=
    edgeEnergy_ne_top_of_lipschitz (by omega) hb hlip
  have hΔ : ∀ v ∈ A, discreteLaplacian T ℓ v = 0 := fun v hv =>
    discreteLaplacian_affine_eq_zero (by omega) (hA v hv) (hfin v hv) c b
  refine ⟨hℓE, fun f hfℓ => ?_⟩
  by_cases hfE : edgeEnergy T A f = ⊤
  · rw [hfE]
    exact ⟨le_top, fun h => absurd h.symm hℓE⟩
  -- the orthogonal decomposition (3.40)
  let φ : T.V → ℝ := fun v => f v - ℓ v
  have hφ0 : ∀ u ∈ T.vertexBoundary A, φ u = 0 := fun u hu => sub_eq_zero.mpr (hfℓ u hu)
  have hsf := summable_energyTerm hfE
  have hsℓ := summable_energyTerm hℓE
  have hsφ : Summable (energyTerm T A φ) := summable_energyTerm_sub hsf hsℓ
  have hφE : edgeEnergy T A φ ≠ ⊤ := by
    rw [edgeEnergy_eq_ofReal hsφ]
    exact ENNReal.ofReal_ne_top
  have hpair := tsum_gradient_pairing_eq_zero hd hb hz hconn hfin (norm_nonneg c) hlip hΔ hφ0 hφE
  have hspair := summable_pairingTerm (by omega) hb (norm_nonneg c) (edgeGradient_bound hlip) hφE
  have hterm : ∀ p, energyTerm T A f p = energyTerm T A ℓ p + energyTerm T A φ p +
      2 * pairingTerm T A (edgeGradient T ℓ) φ p := by
    intro p
    by_cases hp : p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2}
    · simp only [energyTerm, pairingTerm, Set.indicator_of_mem hp, edgeGradient, φ]
      ring
    · simp only [energyTerm, pairingTerm, Set.indicator_of_notMem hp, mul_zero, add_zero]
  have hsum : ∑' p, energyTerm T A f p =
      ∑' p, energyTerm T A ℓ p + ∑' p, energyTerm T A φ p := by
    rw [tsum_congr hterm, ((hsℓ.add hsφ).tsum_add (hspair.mul_left 2)), hsℓ.tsum_add hsφ,
      tsum_mul_left, hpair]
    ring
  have hν0 : 0 ≤ ∑' p, energyTerm T A φ p := tsum_nonneg (energyTerm_nonneg A φ)
  have hl0 : 0 ≤ ∑' p, energyTerm T A ℓ p := tsum_nonneg (energyTerm_nonneg A ℓ)
  refine ⟨?_, fun heq v hv => ?_⟩
  · rw [edgeEnergy_eq_ofReal hsf, edgeEnergy_eq_ofReal hsℓ, hsum]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  · -- equality: the energy of `φ` vanishes, hence `φ = 0` by the Poincaré inequality
    have hφzero : edgeEnergy T A φ = 0 := by
      rw [edgeEnergy_eq_ofReal hsf, edgeEnergy_eq_ofReal hsℓ, hsum] at heq
      have h3 := (ENNReal.ofReal_eq_ofReal_iff (by linarith) (by linarith)).mp heq
      have h4 : ∑' p, energyTerm T A φ p = 0 := by linarith
      rw [edgeEnergy_eq_ofReal hsφ, h4]
      simp
    have hP := tsum_sq_mul_volume_le hd hb hz hA hφ0
    rw [hφzero, mul_zero, nonpos_iff_eq_zero] at hP
    rcases hv with hvA | hvB
    · have h5 := ENNReal.tsum_eq_zero.mp hP v
      rw [Set.indicator_of_mem hvA] at h5
      have hvol : volume (T.cell v).carrier ≠ 0 :=
        (lt_of_lt_of_le (isOpen_interior.measure_pos volume (T.cell v).interior_nonempty)
          (measure_mono interior_subset)).ne'
      have h6 : ENNReal.ofReal (φ v ^ 2) = 0 := (mul_eq_zero.mp h5).resolve_right hvol
      have h7 : φ v ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp h6
      have h8 : φ v = 0 := by nlinarith [sq_nonneg (φ v)]
      exact sub_eq_zero.mp h8
    · exact hfℓ v hvB

/-- Request Q57: `∑_{(v,w)} a(v,w) ‖v - w‖² < ∞` over the ordered pairs (blueprint (3.A1); `a` vanishes off the
edges). -/
theorem summable_conductance_mul_norm_sq (hd : 1 ≤ d)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) :
    Summable fun p : T.V × T.V => T.conductanceReal p.1 p.2 * ‖T.pos p.2 - T.pos p.1‖ ^ 2 := by
  refine (summable_norm_mul_facetVolume hd hb).congr fun p => ?_
  by_cases hp : T.adj p.1 p.2
  · rw [Set.indicator_of_mem (show p ∈ {p : T.V × T.V | T.adj p.1 p.2} from hp),
      conductance_mul_norm_sq hp]
  · rw [Set.indicator_of_notMem (show p ∉ {p : T.V × T.V | T.adj p.1 p.2} from hp)]
    simp [OrthogonalTiling.conductanceReal, hp]

/-- Blueprint W2 §3.4 (before Lemma 3.H), W4 §6: `∑_{v ∈ A} Vol_d(Q_v) ≤ 2 Vol_d(⋃_v P_v)` for a set `A` of essentially
covered cells of finite degree (each edge is counted at most twice). -/
theorem tsum_volume_starCell_le (hd : 1 ≤ d) {A : Set T.V} (hA : ∀ v ∈ A, EssentiallyCovered T v)
    (hfin : ∀ v ∈ A, (T.neighbors v).Finite) :
    ∑' v, A.indicator (fun v => volume (starCell T v)) v ≤ 2 * volume (⋃ v, (T.cell v).carrier) := by
  classical
  let Adj : Set (T.V × T.V) := {p | T.adj p.1 p.2}
  let G : T.V × T.V → ℝ≥0∞ := Adj.indicator fun p => T.toTilingData.dualVolume p.1 p.2
  have hstep (v : T.V) : A.indicator (fun v => volume (starCell T v)) v ≤ ∑' w, G (v, w) := by
    by_cases hv : v ∈ A
    · rw [Set.indicator_of_mem hv, starCell_ae_eq hd (hA v hv) (hfin v hv)]
      refine le_trans (Finset.sum_le_sum fun w hw => ?_) (ENNReal.sum_le_tsum _)
      have hadj : (v, w) ∈ Adj := (T.mem_neighborFinset (hfin v hv)).mp hw
      simp only [G, Set.indicator_of_mem hadj, le_refl]
    · rw [Set.indicator_of_notMem hv]
      exact zero_le
  have hG : (d : ℝ≥0∞) * ∑' p, G p ≤ (d : ℝ≥0∞) * (2 * volume (⋃ v, (T.cell v).carrier)) := by
    rw [← ENNReal.tsum_mul_left]
    refine le_trans (le_of_eq (tsum_congr fun p => ?_)) ((tsum_adj_norm_mul_facetVolume_le hd).trans_eq
      (by ring))
    by_cases hp : p ∈ Adj
    · simp only [G, Set.indicator_of_mem hp]
      rw [Set.indicator_of_mem (show p ∈ {p : T.V × T.V | T.adj p.1 p.2} from hp),
        ofReal_norm_mul_facetVolume hd hp]
    · simp only [G, Set.indicator_of_notMem hp, mul_zero]
      rw [Set.indicator_of_notMem (show p ∉ {p : T.V × T.V | T.adj p.1 p.2} from hp)]
  have hdz : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hd)
  have hG' := (ENNReal.mul_le_mul_iff_right hdz (ENNReal.natCast_ne_top d)).mp hG
  calc
    _ ≤ ∑' v, ∑' w, G (v, w) := ENNReal.tsum_le_tsum hstep
    _ = ∑' p, G p := (ENNReal.tsum_prod (f := fun v w => G (v, w))).symm
    _ ≤ _ := hG'

/-- **Blueprint W2 (3.A6)** (request Q57): with `Θ(v) = (R² - ‖v - x‖²)/d`, where `‖v - x‖ ≤ R` on `B₁A`, for `ψ` bounded on
`A`, of finite energy, vanishing on `∂A`: `∑_{e ∈ Ē[A]} a(e) ∇Θ(e) ∇ψ(e) = ∑_{v ∈ A} Vol_d(Q_v) ψ(v)`. -/
theorem tsum_pairing_normSq_eq (hd : 2 ≤ d) (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (hz : ZeroPerimeterAtInfinity T) {A : Set T.V} (hconn : (inducedGraph T A).Connected)
    (hfin : ∀ v ∈ A, (T.neighbors v).Finite) (hA : ∀ v ∈ A, EssentiallyCovered T v)
    {x : Euc d} {R : ℝ} (hR : ∀ v ∈ T.closedVertexSet A, ‖T.pos v - x‖ ≤ R)
    {ψ : T.V → ℝ} {M : ℝ} (hM : ∀ v ∈ A, |ψ v| ≤ M) (hψ0 : ∀ u ∈ T.vertexBoundary A, ψ u = 0)
    (hψE : edgeEnergy T A ψ ≠ ⊤) :
    (∑' p, pairingTerm T A (edgeGradient T fun v => (R ^ 2 - ‖T.pos v - x‖ ^ 2) / d) ψ p) / 2 =
      ∑' v : A, (volume (starCell T v)).toReal * ψ v := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set Θ : T.V → ℝ := fun v => (R ^ 2 - ‖T.pos v - x‖ ^ 2) / d with hΘ
  have hR0 : 0 ≤ R := by
    obtain ⟨a⟩ := hconn.nonempty
    exact (norm_nonneg _).trans (hR a (Or.inl a.2))
  have hclosed {v w : T.V} (h : touchingEdge T A v w) :
      v ∈ T.closedVertexSet A ∧ w ∈ T.closedVertexSet A := by
    constructor
    · by_cases hv : v ∈ A
      · exact Or.inl hv
      · exact Or.inr ⟨hv, w, h.2.resolve_left hv, T.adj_symm h.1⟩
    · by_cases hw : w ∈ A
      · exact Or.inl hw
      · exact Or.inr ⟨hw, v, h.2.resolve_right hw, h.1⟩
  have hlip : ∀ v w, touchingEdge T A v w → |Θ v - Θ w| ≤ (2 * R / d) * ‖T.pos v - T.pos w‖ := by
    intro v w h
    obtain ⟨hv, hw⟩ := hclosed h
    have h1 : Θ v - Θ w = (‖T.pos w - x‖ - ‖T.pos v - x‖) * (‖T.pos w - x‖ + ‖T.pos v - x‖) / d := by
      simp only [hΘ]
      ring
    have h2 : |‖T.pos w - x‖ - ‖T.pos v - x‖| ≤ ‖T.pos v - T.pos w‖ := by
      have h4 := abs_norm_sub_norm_le (T.pos w - x) (T.pos v - x)
      rw [sub_sub_sub_cancel_right] at h4
      rwa [norm_sub_rev (T.pos v) (T.pos w)]
    have h3 : |‖T.pos w - x‖ + ‖T.pos v - x‖| ≤ 2 * R := by
      rw [abs_of_nonneg (by positivity)]
      linarith [hR w hw, hR v hv]
    rw [h1, abs_div, abs_mul, abs_of_pos hd0, div_mul_eq_mul_div, mul_comm (2 * R)]
    exact div_le_div_of_nonneg_right (mul_le_mul h2 h3 (abs_nonneg _) (norm_nonneg _)) hd0.le
  have hΔ : ∀ v ∈ A, discreteLaplacian T Θ v = -(volume (starCell T v)).toReal := by
    intro v hv
    have h := discreteLaplacian_normSq_sub (by omega) (hA v hv) (hfin v hv) x
    rw [discreteLaplacian_eq_sum v (hfin v hv)] at h ⊢
    have hval : (volume (starCell T v)).toReal =
        (∑ w ∈ T.neighborFinset v (hfin v hv), T.conductanceReal v w *
          (‖T.pos w - x‖ ^ 2 - ‖T.pos v - x‖ ^ 2)) / d := by
      rw [h]
      field_simp
    rw [hval, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hΘ]
    field_simp
    ring
  have hVsumm : Summable fun v : A => (volume (starCell T v)).toReal := by
    have hle := tsum_volume_starCell_le (by omega) hA hfin
    have htop : ∑' v : A, volume (starCell T v) ≠ ⊤ := by
      rw [tsum_subtype A fun v => volume (starCell T v)]
      exact (hle.trans_lt (ENNReal.mul_lt_top (by simp) hb.measure_lt_top)).ne
    exact ENNReal.summable_toReal htop
  have hΔabs : Summable fun v : A => |discreteLaplacian T Θ v| :=
    hVsumm.congr fun v => by rw [hΔ v v.2, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
  have h := tsum_gradient_pairing_eq hd hb hz hconn hfin (by positivity) hlip hΔabs hM hψ0 hψE
  rw [h, ← tsum_neg]
  exact tsum_congr fun v => by rw [hΔ v v.2]; ring

end ParameterizedWalk.CellGeometry
