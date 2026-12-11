import ParameterizedWalk.LInfty.Forms

/-!
# The discrete core of Props 4.1 and 4.2: error identity and absorption

Blueprint W3 Lemma 4.F and the proof of Props 4.1, 4.2. Everything here is about a field `θ` on the edges of `Ē[A]`
whose divergence is known and which is close to the discrete gradient of `u`:

* `cellForm_sub_tsum_eq`: the error identity (4.F1);
* `cellEnergy_sub_le_of_connected`: the first inequality of (4.9) for `A` with connected induced subgraph.

The geometric facts (4.5), (4.7), (4.13/4.26) are hypotheses here; `EnergyConvergence.lean` supplies them.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk CellGeometry

variable {d : ℕ} {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {b : T.V → ℝ≥0} {A : Set T.V}

lemma summable_mul_of_abs_le {ι : Type*} {g h : ι → ℝ} (hg : Summable fun i => |g i|) {M : ℝ}
    (hM : ∀ i, |h i| ≤ M) : Summable fun i => g i * h i :=
  Summable.of_norm_bounded (g := fun i => |g i| * M) (hg.mul_right M) fun i => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM i) (abs_nonneg _)

/-- The polarised killing terms are summable. -/
lemma summable_killing_mul_subtype {f g : T.V → ℝ} (hf : cellEnergy T hfin b A f < ⊤)
    (hg : cellEnergy T hfin b A g < ⊤) : Summable fun v : A => (b v : ℝ) * (f v * g v) := by
  have h := summable_killing_mul (b := b) (B := Aᶜ)
    ((killingEnergy_le_killedEnergy (G := touchingCellGraph T hfin A) f).trans_lt hf)
    ((killingEnergy_le_killedEnergy (G := touchingCellGraph T hfin A) g).trans_lt hg)
  rw [compl_compl] at h
  exact (summable_subtype_iff_indicator (s := A) (f := fun v => (b v : ℝ) * (f v * g v))).2 h

lemma pairingTerm_sub (θ θ' : T.V → T.V → ℝ) (ψ : T.V → ℝ) (p : T.V × T.V) :
    pairingTerm T A (fun x y => θ x y - θ' x y) ψ p =
      pairingTerm T A θ ψ p - pairingTerm T A θ' ψ p := by
  by_cases hp : p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2}
  · simp only [pairingTerm, Set.indicator_of_mem hp]
    ring
  · simp only [pairingTerm, Set.indicator_of_notMem hp, sub_zero]

/-- **Blueprint W3 Lemma 4.F, (4.F1)** (Paper (4.14), (4.27)), for a field `θ` with `div θ = I - f` on `A`:
`𝓔_A(u, ψ) - ∑_A f ψ = -∑_e (θ - ∇_a u)(e) ∇ψ(e) - ∑_A ψ (I - b u)`. In the application `I(v) = ∫_{P_v} u_C dμ` and
`I(v) - b(v) u(v) = ∫_{P_v} (u_C(y) - u_C(v)) dμ(y)`. -/
theorem cellForm_sub_tsum_eq (hd : 2 ≤ d) (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (hz : ZeroPerimeterAtInfinity T) (hconn : (inducedGraph T A).Connected)
    {u ψ I f : T.V → ℝ} {θ : T.V → T.V → ℝ} (hu : cellEnergy T hfin b A u < ⊤)
    (hanti : ∀ v w, touchingEdge T A v w → θ v w = -θ w v) {κ K : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ v w, touchingEdge T A v w → |θ v w| ≤ κ * (T.facetVolume v w).toReal) (hK0 : 0 ≤ K)
    (hK : ∀ v w, touchingEdge T A v w →
      |θ v w - gradField T u v w| ≤ K * (T.facetVolume v w).toReal)
    (hψ : IsCellTest T hfin b A ψ) (hdiv : ∀ v ∈ A, edgeDiv T θ v = I v - f v)
    (hI : Summable fun v : A => |I v|) (hf : Summable fun v : A => |f v|) :
    cellForm T hfin b A u ψ - ∑' v : A, f v * ψ v =
      -(∑' p, pairingTerm T A (fun x y => θ x y - gradField T u x y) ψ p) / 2 -
        ∑' v : A, ψ v * (I v - b v * u v) := by
  obtain ⟨M, hM⟩ := hψ.bounded
  have hM' : ∀ v : A, |ψ v| ≤ M := fun v => hM v v.2
  have hψE := edgeEnergy_ne_top_of_cellEnergy hψ.energy_lt_top
  have hS1 := summable_pairingTerm (by omega) hbd hκ0 hκ hψE
  have hS2 := summable_pairingTerm (by omega) hbd hK0 hK hψE
  have hIψ : Summable fun v : A => I v * ψ v := summable_mul_of_abs_le hI hM'
  have hfψ : Summable fun v : A => f v * ψ v := summable_mul_of_abs_le hf hM'
  have hbuψ := summable_killing_mul_subtype hu hψ.energy_lt_top
  have hdivψ : Summable fun v : A => edgeDiv T θ v * ψ v := by
    refine (hIψ.sub hfψ).congr fun v => ?_
    rw [hdiv v v.2]
    ring
  have hflux := tsum_pairingTerm_eq hd hbd hz hconn (fun v _ => hfin v) hanti hκ0 hκ hM hψ.boundary hψE hdivψ
  have hsplit : ∀ p, pairingTerm T A (gradField T u) ψ p = pairingTerm T A θ ψ p -
      pairingTerm T A (fun x y => θ x y - gradField T u x y) ψ p := fun p => by
    rw [pairingTerm_sub]
    ring
  have hdivsum : ∑' v : A, edgeDiv T θ v * ψ v =
      ∑' v : A, I v * ψ v - ∑' v : A, f v * ψ v := by
    rw [← hIψ.tsum_sub hfψ]
    refine tsum_congr fun v => ?_
    rw [hdiv v v.2]
    ring
  have hlast : ∑' v : A, ψ v * (I v - b v * u v) =
      ∑' v : A, I v * ψ v - ∑' v : A, (b v : ℝ) * (u v * ψ v) := by
    rw [← hIψ.tsum_sub hbuψ]
    refine tsum_congr fun v => ?_
    ring
  rw [cellForm_eq, tsum_congr hsplit, hS1.tsum_sub hS2, sub_div, hflux, hdivsum, hlast]
  ring

/-- `|K V t| ≤ ½ K² ‖e‖ V + ½ a t²` when `V = a ‖e‖` (the paper's (4.16)). -/
private lemma mul_abs_le_half (K a n t : ℝ) (ha : 0 ≤ a) :
    K * (a * n) * t ≤ 1 / 2 * K ^ 2 * (n * (a * n)) + 1 / 2 * (a * t ^ 2) := by
  nlinarith [mul_nonneg ha (sq_nonneg (K * n - t))]

/-- The ordered-pair volume term. -/
noncomputable def volumeTerm (T : OrthogonalTiling d) (A : Set T.V) (p : T.V × T.V) : ℝ :=
  {p : T.V × T.V | touchingEdge T A p.1 p.2}.indicator
    (fun p => ‖T.pos p.2 - T.pos p.1‖ * (T.facetVolume p.1 p.2).toReal) p

lemma volumeTerm_nonneg (p : T.V × T.V) : 0 ≤ volumeTerm T A p :=
  Set.indicator_nonneg (fun _ _ => by positivity) p

lemma summable_volumeTerm (hd : 1 ≤ d) (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) :
    Summable (volumeTerm T A) := by
  refine Summable.of_nonneg_of_le volumeTerm_nonneg (fun p => ?_) (summable_norm_mul_facetVolume hd hbd)
  by_cases hp : p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2}
  · rw [volumeTerm, Set.indicator_of_mem hp,
      Set.indicator_of_mem (show p ∈ {p : T.V × T.V | T.adj p.1 p.2} from hp.1)]
  · rw [volumeTerm, Set.indicator_of_notMem hp]
    exact Set.indicator_nonneg (fun _ _ => by positivity) p

/-- `edgeVolumeSum` in real form. -/
lemma edgeVolumeSum_eq_ofReal (hd : 1 ≤ d) (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) :
    edgeVolumeSum T A = ENNReal.ofReal ((∑' p, volumeTerm T A p) / 2) := by
  rw [edgeVolumeSum, ENNReal.ofReal_div_of_pos two_pos,
    ENNReal.ofReal_tsum_of_nonneg volumeTerm_nonneg (summable_volumeTerm hd hbd), ENNReal.ofReal_ofNat]
  congr 1
  refine tsum_congr fun p => ?_
  by_cases hp : p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2}
  · rw [volumeTerm, Set.indicator_of_mem hp, Set.indicator_of_mem hp, ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_toReal (T.toTilingData.facetVolume_ne_top hp.1)]
  · rw [volumeTerm, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, ENNReal.ofReal_zero]

/-- The pointwise bound of the pairing (the paper's (4.16)). -/
lemma abs_pairingTerm_le {θ : T.V → T.V → ℝ} {K : ℝ}
    (hK : ∀ v w, touchingEdge T A v w → |θ v w| ≤ K * (T.facetVolume v w).toReal) (r : T.V → ℝ)
    (p : T.V × T.V) :
    |pairingTerm T A θ r p| ≤ 1 / 2 * K ^ 2 * volumeTerm T A p + 1 / 2 * energyTerm T A r p := by
  by_cases hp : p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2}
  · have hadj : T.adj p.1 p.2 := hp.1
    have hne : ‖T.pos p.2 - T.pos p.1‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (T.toTilingData.pos_injective.ne hadj.1.symm))
    have hval : (T.facetVolume p.1 p.2).toReal = T.conductanceReal p.1 p.2 * ‖T.pos p.2 - T.pos p.1‖ := by
      rw [T.conductanceReal_of_adj hadj]
      field_simp
    have ha := T.conductanceReal_nonneg p.1 p.2
    rw [pairingTerm, volumeTerm, energyTerm, Set.indicator_of_mem hp, Set.indicator_of_mem hp,
      Set.indicator_of_mem hp, abs_mul, hval]
    have h1 : |θ p.1 p.2| * |r p.1 - r p.2| ≤
        K * (T.conductanceReal p.1 p.2 * ‖T.pos p.2 - T.pos p.1‖) * |r p.1 - r p.2| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [← hval]
      exact hK _ _ hp
    refine h1.trans ((mul_abs_le_half K _ _ _ ha).trans (le_of_eq ?_))
    rw [sq_abs]
    ring
  · simp [pairingTerm, volumeTerm, energyTerm, Set.indicator_of_notMem hp]

/-- **The absorption argument of Props 4.1, 4.2 (blueprint W3, proof of Props 4.1 and 4.2)**, abstract form: the first
inequality of (4.9) for `A` with connected induced subgraph, with `K = M_δ 𝔢^{1-δ}` and `L = M_g 𝔢`. -/
theorem cellEnergy_sub_le_of_connected (hd : 2 ≤ d) (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (hz : ZeroPerimeterAtInfinity T) (hconn : (inducedGraph T A).Connected)
    {u uD I f : T.V → ℝ} {θ : T.V → T.V → ℝ} (hu : cellEnergy T hfin b A u < ⊤)
    (huM : ∃ M, ∀ v ∈ A, |u v| ≤ M)
    (hanti : ∀ v w, touchingEdge T A v w → θ v w = -θ w v) {κ K L : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ v w, touchingEdge T A v w → |θ v w| ≤ κ * (T.facetVolume v w).toReal) (hK0 : 0 ≤ K)
    (hK : ∀ v w, touchingEdge T A v w →
      |θ v w - gradField T u v w| ≤ K * (T.facetVolume v w).toReal)
    (hdiv : ∀ v ∈ A, edgeDiv T θ v = I v - f v)
    (hI : Summable fun v : A => |I v|) (hf : Summable fun v : A => |f v|)
    (hb : Summable fun v : A => (b v : ℝ))
    (hL : ∀ v ∈ A, |I v - b v * u v| ≤ L * b v)
    (hD : IsDiscreteSolution T hfin b A f uD) (hbdry : ∀ v ∈ T.vertexBoundary A, uD v = u v) :
    cellEnergy T hfin b A (uD - u) ≤ ENNReal.ofReal (K ^ 2) * edgeVolumeSum T A +
      ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (∑' v : A, (b v : ℝ)) := by
  have hr : cellEnergy T hfin b A (uD - u) < ⊤ := killedEnergy_sub_lt_top hD.energy_lt_top hu
  have hrtest : IsCellTest T hfin b A (uD - u) := by
    refine ⟨?_, fun v hv => by simp [hbdry v hv], hr⟩
    obtain ⟨M₁, hM₁⟩ := hD.bounded
    obtain ⟨M₂, hM₂⟩ := huM
    refine ⟨M₁ + M₂, fun v hv => ?_⟩
    have h1 := hM₁ v (Or.inl hv)
    have h2 := hM₂ v hv
    calc |(uD - u) v| = |uD v - u v| := rfl
      _ ≤ |uD v| + |u v| := abs_sub _ _
      _ ≤ _ := add_le_add h1 h2
  -- the identity
  have hid := cellForm_sub_tsum_eq hd hbd hz hconn hu hanti hκ0 hκ hK0 hK hrtest hdiv hI hf
  have hweak := hD.weak _ hrtest
  have hadd : cellForm T hfin b A uD (uD - u) =
      cellForm T hfin b A (uD - u) (uD - u) + cellForm T hfin b A u (uD - u) := by
    have := killedForm_add_left (G := touchingCellGraph T hfin A) (b := b) (B := Aᶜ) hr hu hr
    rw [show (uD - u) + u = uD by abel] at this
    exact this
  set r := uD - u with hrdef
  set θ' : T.V → T.V → ℝ := fun x y => θ x y - gradField T u x y with hθ'
  set E := cellForm T hfin b A r r with hE
  have hEeq : E = (∑' p, pairingTerm T A θ' r p) / 2 + ∑' v : A, r v * (I v - b v * u v) := by
    linarith
  -- the real parts of the energy
  have hrE := edgeEnergy_ne_top_of_cellEnergy hr
  have hen := summable_energyTerm hrE
  have hkill := summable_killing_sq hr
  have hEreal : E = (∑' p, energyTerm T A r p) / 2 + ∑' v : A, (b v : ℝ) * r v ^ 2 := by
    rw [hE, cellForm, killedForm, tsum_killing_eq_subtype, ConductanceGraph.dirichletForm]
    simp_rw [ConductanceGraph.gradProd_self, gradSq_touchingCellGraph, sq]
  have hvol : Summable (volumeTerm T A) := summable_volumeTerm (by omega) hbd
  -- first bound
  have hS := summable_pairingTerm (by omega) hbd hK0 hK hrE
  have hbound1 : (∑' p, pairingTerm T A θ' r p) / 2 ≤
      1 / 2 * K ^ 2 * ((∑' p, volumeTerm T A p) / 2) + 1 / 2 * ((∑' p, energyTerm T A r p) / 2) := by
    have hsum2 : Summable fun p => 1 / 2 * K ^ 2 * volumeTerm T A p + 1 / 2 * energyTerm T A r p :=
      (hvol.mul_left _).add (hen.mul_left _)
    have hle : ∑' p, pairingTerm T A θ' r p ≤
        ∑' p, (1 / 2 * K ^ 2 * volumeTerm T A p + 1 / 2 * energyTerm T A r p) :=
      hS.tsum_le_tsum (fun p => (le_abs_self _).trans (abs_pairingTerm_le hK r p)) hsum2
    rw [(hvol.mul_left _).tsum_add (hen.mul_left _), tsum_mul_left, tsum_mul_left] at hle
    linarith
  -- second bound
  have hsumr : Summable fun v : A => r v * (I v - b v * u v) := by
    obtain ⟨M, hM⟩ := hrtest.bounded
    have hIb : Summable fun v : A => |I v - b v * u v| := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun v => hL v v.2) ?_
      · exact (hb.mul_left L)
    simpa [mul_comm] using summable_mul_of_abs_le hIb (fun v : A => hM v v.2)
  have hbound2 : ∑' v : A, r v * (I v - b v * u v) ≤
      1 / 2 * ∑' v : A, (b v : ℝ) * r v ^ 2 + 1 / 2 * L ^ 2 * ∑' v : A, (b v : ℝ) := by
    have hsum2 : Summable fun v : A => 1 / 2 * ((b v : ℝ) * r v ^ 2) + 1 / 2 * L ^ 2 * (b v : ℝ) :=
      (hkill.mul_left _).add (hb.mul_left _)
    have hle := hsumr.tsum_le_tsum (f := fun v : A => r v * (I v - b v * u v))
      (g := fun v : A => 1 / 2 * ((b v : ℝ) * r v ^ 2) + 1 / 2 * L ^ 2 * (b v : ℝ)) (fun v => by
        have hb0 : (0 : ℝ) ≤ b v := (b v).coe_nonneg
        have h1 := hL v v.2
        have h2 : r v * (I v - b v * u v) ≤ |r v| * (L * b v) := by
          calc r v * (I v - b v * u v) ≤ |r v * (I v - b v * u v)| := le_abs_self _
            _ = |r v| * |I v - b v * u v| := abs_mul _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        have h3 : r v ^ 2 = |r v| ^ 2 := (sq_abs _).symm
        rw [h3]
        nlinarith [mul_nonneg hb0 (sq_nonneg (|r v| - L))]) hsum2
    rw [(hkill.mul_left _).tsum_add (hb.mul_left _), tsum_mul_left, tsum_mul_left] at hle
    linarith
  -- absorption
  have hfinal : E ≤ K ^ 2 * ((∑' p, volumeTerm T A p) / 2) + L ^ 2 * ∑' v : A, (b v : ℝ) := by
    linarith
  have hvol0 : 0 ≤ (∑' p, volumeTerm T A p) / 2 := by
    have : 0 ≤ ∑' p, volumeTerm T A p := tsum_nonneg volumeTerm_nonneg
    positivity
  have hb0 : 0 ≤ ∑' v : A, (b v : ℝ) := tsum_nonneg fun v => (b v).coe_nonneg
  calc cellEnergy T hfin b A r = ENNReal.ofReal E := by
        rw [← ENNReal.ofReal_toReal hr.ne, cellEnergy_toReal hr]
    _ ≤ ENNReal.ofReal (K ^ 2 * ((∑' p, volumeTerm T A p) / 2) + L ^ 2 * ∑' v : A, (b v : ℝ)) :=
        ENNReal.ofReal_le_ofReal hfinal
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), edgeVolumeSum_eq_ofReal (by omega) hbd]

end ParameterizedWalk
