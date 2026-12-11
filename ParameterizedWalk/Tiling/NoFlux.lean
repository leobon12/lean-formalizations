import ParameterizedWalk.Tiling.Poincare

/-!
# Integration by parts at zero perimeter

Blueprint W3 Lemma 4.E (no flux through infinity), W2 Lemma 3.G. The zero perimeter condition (through the exhaustion of
Prop 3.2) gives `∑_e Θ(e) ∇ψ(e) = -∑_{v ∈ A} div Θ(v) ψ(v)` for bounded `ψ` of finite energy vanishing on `∂A`, for
every antisymmetric `Θ` on the edges of `Ē[A]` with `|Θ(e)| ≤ κ Vol_{d-1}(H_e)`. The sums over edges are written as
half the sums over ordered pairs.
-/

open scoped BigOperators ENNReal NNReal MeasureTheory Topology
open MeasureTheory Filter

namespace ParameterizedWalk.CellGeometry

open BouRabeeGwynne

variable {d : ℕ} {T : OrthogonalTiling d}

/-- The term of `𝒟(g, Ē[A])` at an ordered pair. -/
noncomputable def energyTerm (T : OrthogonalTiling d) (A : Set T.V) (g : T.V → ℝ) (p : T.V × T.V) : ℝ :=
  {p : T.V × T.V | touchingEdge T A p.1 p.2}.indicator
    (fun p => T.conductanceReal p.1 p.2 * (g p.2 - g p.1) ^ 2) p

theorem energyTerm_nonneg (A : Set T.V) (g : T.V → ℝ) (p : T.V × T.V) : 0 ≤ energyTerm T A g p :=
  Set.indicator_nonneg (fun _ _ => mul_nonneg (T.conductanceReal_nonneg _ _) (sq_nonneg _)) p

theorem edgeEnergy_eq_tsum (A : Set T.V) (g : T.V → ℝ) :
    edgeEnergy T A g = (∑' p, ENNReal.ofReal (energyTerm T A g p)) / 2 := by
  unfold edgeEnergy
  congr 1
  refine tsum_congr fun p => ?_
  by_cases hp : p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2} <;>
    simp [energyTerm, Set.indicator_of_mem, Set.indicator_of_notMem, hp]

/-- A family of nonnegative reals with finite `ℝ≥0∞`-sum is summable. -/
theorem summable_of_tsum_ofReal_ne_top {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (h : ∑' a, ENNReal.ofReal (f a) ≠ ⊤) : Summable f := by
  exact (ENNReal.summable_toReal h).congr fun a => ENNReal.toReal_ofReal (hf a)

theorem summable_energyTerm {A : Set T.V} {g : T.V → ℝ} (h : edgeEnergy T A g ≠ ⊤) :
    Summable (energyTerm T A g) := by
  refine summable_of_tsum_ofReal_ne_top (energyTerm_nonneg A g) fun htop => h ?_
  rw [edgeEnergy_eq_tsum, htop]
  exact ENNReal.top_div_of_ne_top (by simp)

theorem edgeEnergy_eq_ofReal {A : Set T.V} {g : T.V → ℝ} (h : Summable (energyTerm T A g)) :
    edgeEnergy T A g = ENNReal.ofReal ((∑' p, energyTerm T A g p) / 2) := by
  rw [edgeEnergy_eq_tsum, ← ENNReal.ofReal_tsum_of_nonneg (energyTerm_nonneg A g) h,
    ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- `∑_{w ∼ v} Θ(w, v)` (2.25). -/
noncomputable def edgeDiv (T : OrthogonalTiling d) (Θ : T.V → T.V → ℝ) (v : T.V) : ℝ :=
  ∑' w, (T.neighbors v).indicator (fun w => Θ w v) w

theorem edgeDiv_eq_sum (Θ : T.V → T.V → ℝ) {v : T.V} (hfin : (T.neighbors v).Finite) :
    edgeDiv T Θ v = ∑ w ∈ T.neighborFinset v hfin, Θ w v := by
  classical
  rw [edgeDiv, tsum_eq_sum (s := T.neighborFinset v hfin)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    rw [Set.indicator_of_mem (show w ∈ T.neighbors v from (T.mem_neighborFinset hfin).mp hw)]
  · intro w hw
    exact Set.indicator_of_notMem
      (show w ∉ T.neighbors v from fun h => hw ((T.mem_neighborFinset hfin).mpr h)) _

/-- The term of `∑_e Θ(e) ∇ψ(e)` at an ordered pair `p = (w, v)`: `Θ(w, v)(ψ(w) - ψ(v))`. -/
noncomputable def pairingTerm (T : OrthogonalTiling d) (A : Set T.V) (Θ : T.V → T.V → ℝ) (ψ : T.V → ℝ)
    (p : T.V × T.V) : ℝ :=
  {p : T.V × T.V | touchingEdge T A p.1 p.2}.indicator
    (fun p => Θ p.1 p.2 * (ψ p.1 - ψ p.2)) p

/-- The term `‖e‖ Vol_{d-1}(H_e)` is summable over the ordered edges (blueprint (3.A1)). -/
theorem summable_norm_mul_facetVolume (hd : 1 ≤ d)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) :
    Summable fun p : T.V × T.V => {p : T.V × T.V | T.adj p.1 p.2}.indicator
      (fun p => ‖T.pos p.2 - T.pos p.1‖ * (T.facetVolume p.1 p.2).toReal) p := by
  refine summable_of_tsum_ofReal_ne_top
    (fun p => Set.indicator_nonneg (fun p _ => by positivity) p) fun htop => ?_
  have hle := tsum_adj_norm_mul_facetVolume_le (T := T) hd
  have heq : ∀ p : T.V × T.V, ENNReal.ofReal ({p : T.V × T.V | T.adj p.1 p.2}.indicator
      (fun p => ‖T.pos p.2 - T.pos p.1‖ * (T.facetVolume p.1 p.2).toReal) p) =
        {p : T.V × T.V | T.adj p.1 p.2}.indicator
          (fun p => ENNReal.ofReal ‖T.pos p.2 - T.pos p.1‖ * T.facetVolume p.1 p.2) p := by
    intro p
    by_cases hp : p ∈ {p : T.V × T.V | T.adj p.1 p.2}
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, ENNReal.ofReal_mul (norm_nonneg _),
        ENNReal.ofReal_toReal (T.toTilingData.facetVolume_ne_top hp)]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, ENNReal.ofReal_zero]
  rw [tsum_congr heq] at htop
  rw [htop] at hle
  have hlt : 2 * ((d : ℝ≥0∞) * volume (⋃ v, (T.cell v).carrier)) < ⊤ :=
    ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top (by simp) hb.measure_lt_top)
  exact absurd hle (not_le.mpr hlt)

/-- W3 Lemma 4.E: the left side of (4.E1) converges absolutely. -/
theorem summable_pairingTerm (hd : 1 ≤ d)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) {A : Set T.V} {Θ : T.V → T.V → ℝ}
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ v w, touchingEdge T A v w → |Θ v w| ≤ κ * (T.facetVolume v w).toReal)
    {ψ : T.V → ℝ} (hψ : edgeEnergy T A ψ ≠ ⊤) : Summable (pairingTerm T A Θ ψ) := by
  refine Summable.of_norm_bounded (g := fun p => κ * ({p : T.V × T.V | T.adj p.1 p.2}.indicator
      (fun p => ‖T.pos p.2 - T.pos p.1‖ * (T.facetVolume p.1 p.2).toReal) p + energyTerm T A ψ p))
    (((summable_norm_mul_facetVolume hd hb).add (summable_energyTerm hψ)).mul_left κ) fun p => ?_
  by_cases hp : p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2}
  · have hadj : T.adj p.1 p.2 := hp.1
    rw [pairingTerm, Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ {p : T.V × T.V | T.adj p.1 p.2} from hadj),
      energyTerm, Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_right (hκ _ _ hp) (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hκ0
    have hne : ‖T.pos p.2 - T.pos p.1‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (T.toTilingData.pos_injective.ne hadj.1.symm))
    have hval : (T.facetVolume p.1 p.2).toReal = T.conductanceReal p.1 p.2 * ‖T.pos p.2 - T.pos p.1‖ := by
      rw [T.conductanceReal_of_adj hadj]
      field_simp
    have ha := T.conductanceReal_nonneg p.1 p.2
    rw [hval]
    have hsq : (ψ p.2 - ψ p.1) ^ 2 = |ψ p.1 - ψ p.2| ^ 2 := by
      rw [sq_abs]; ring
    rw [hsq]
    nlinarith [mul_nonneg ha (sq_nonneg (‖T.pos p.2 - T.pos p.1‖ - |ψ p.1 - ψ p.2|)),
      mul_nonneg ha (sq_nonneg ‖T.pos p.2 - T.pos p.1‖), mul_nonneg ha (sq_nonneg |ψ p.1 - ψ p.2|)]
  · rw [pairingTerm, Set.indicator_of_notMem hp, norm_zero]
    exact mul_nonneg hκ0 (add_nonneg (Set.indicator_nonneg (fun p _ => by positivity) p)
      (energyTerm_nonneg A ψ p))

/-- **Blueprint W3 Lemma 4.E, (4.E1)** (no flux through infinity): for `A` with connected induced subgraph, `ψ` bounded
on `A`, of finite energy, vanishing on `∂A`, and `Θ` antisymmetric on the edges of `Ē[A]` with
`|Θ(e)| ≤ κ Vol_{d-1}(H_e)` and `∑_{v ∈ A} |div Θ(v) ψ(v)| < ∞`,
`∑_{e ∈ Ē[A]} Θ(e) ∇ψ(e) = -∑_{v ∈ A} div Θ(v) ψ(v)`. The left side is half the sum over ordered pairs; it converges
absolutely by `summable_pairingTerm`. -/
theorem tsum_pairingTerm_eq (hd : 2 ≤ d) (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (hz : ZeroPerimeterAtInfinity T) {A : Set T.V} (hconn : (inducedGraph T A).Connected)
    (hfin : ∀ v ∈ A, (T.neighbors v).Finite) {Θ : T.V → T.V → ℝ}
    (hanti : ∀ v w, touchingEdge T A v w → Θ v w = -Θ w v) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ v w, touchingEdge T A v w → |Θ v w| ≤ κ * (T.facetVolume v w).toReal)
    {ψ : T.V → ℝ} {M : ℝ} (hM : ∀ v ∈ A, |ψ v| ≤ M) (hψ0 : ∀ u ∈ T.vertexBoundary A, ψ u = 0)
    (hψE : edgeEnergy T A ψ ≠ ⊤) (hdiv : Summable fun v : A => edgeDiv T Θ v * ψ v) :
    (∑' p, pairingTerm T A Θ ψ p) / 2 = -∑' v : A, edgeDiv T Θ v * ψ v := by
  classical
  have hM0 : 0 ≤ M := by
    obtain ⟨a⟩ := hconn.nonempty
    exact (abs_nonneg _).trans (hM a a.2)
  let S : Set T.V := T.closedVertexSet A
  have hAS : A ⊆ S := Set.subset_union_left
  let H : SimpleGraph S :=
    { Adj := fun a b => touchingEdge T A a b
      symm := ⟨fun _ _ h => ⟨T.adj_symm h.1, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1.1 rfl⟩ }
  have hHconn : H.Connected := by
    obtain ⟨a₀⟩ := hconn.nonempty
    let f : inducedGraph T A →g H :=
      ⟨fun a => ⟨a, hAS a.2⟩, fun {a _} h => ⟨h, Or.inl a.2⟩⟩
    have hto : ∀ x : S, H.Reachable (f a₀) x := by
      rintro ⟨x, hx⟩
      rcases hx with hx | ⟨_, a, ha, hau⟩
      · exact (hconn.preconnected a₀ ⟨x, hx⟩).map f
      · refine ((hconn.preconnected a₀ ⟨a, ha⟩).map f).trans (SimpleGraph.Adj.reachable ?_)
        exact (⟨hau, Or.inl ha⟩ : touchingEdge T A a x)
    exact (SimpleGraph.connected_iff _).mpr
      ⟨fun a b => (hto a).symm.trans (hto b), ⟨f a₀⟩⟩
  obtain ⟨W, hWmono, hWcov, -, hWper⟩ :=
    exists_exhaustion_perimeter_tendsto_zero hd hb hz H (fun _ _ h => h.1) hHconn
  -- notation on `S`
  let θ : S → S → ℝ := fun a b => if H.Adj a b then Θ a b else 0
  have hθanti (a b : S) : θ a b = -θ b a := by
    by_cases hab : H.Adj a b
    · have hba : H.Adj b a := hab.symm
      simp only [θ, hab, hba, ↓reduceIte]
      exact hanti _ _ hab
    · have hba : ¬ H.Adj b a := fun h => hab h.symm
      simp [θ, hab, hba]
  let φ : S × S → ℝ := fun q => θ q.1 q.2 * (ψ q.1 - ψ q.2)
  let r : T.V → ℝ := fun v => edgeDiv T Θ v * ψ v
  let ρ : S → ℝ := fun b => A.indicator r b
  have hφeq (q : S × S) : φ q = pairingTerm T A Θ ψ (q.1.1, q.2.1) := by
    by_cases hq : H.Adj q.1 q.2
    · have hq' : ((q.1.1, q.2.1) : T.V × T.V) ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2} := hq
      simp only [φ, θ, hq, ↓reduceIte]
      rw [pairingTerm, Set.indicator_of_mem hq']
    · have hq' : ((q.1.1, q.2.1) : T.V × T.V) ∉ {p : T.V × T.V | touchingEdge T A p.1 p.2} := hq
      simp only [φ, θ, hq, ↓reduceIte, zero_mul]
      rw [pairingTerm, Set.indicator_of_notMem hq']
  have hinj : Function.Injective fun q : S × S => ((q.1.1, q.2.1) : T.V × T.V) := fun q q' h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hsumm := summable_pairingTerm (by omega) hb hκ0 hκ hψE
  have hφsumm : Summable φ := by
    have := hsumm.comp_injective hinj
    exact this.congr fun q => (hφeq q).symm
  have hφtsum : ∑' q, φ q = ∑' p, pairingTerm T A Θ ψ p := by
    rw [← hinj.tsum_eq]
    · exact tsum_congr hφeq
    · intro p hp
      have hp' : p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2} := by
        by_contra hn
        exact hp (Set.indicator_of_notMem hn _)
      have h1 : p.1 ∈ S := by
        rcases hp'.2 with h | h
        · exact hAS h
        · by_cases h1 : p.1 ∈ A
          · exact hAS h1
          · exact Or.inr ⟨h1, p.2, h, T.adj_symm hp'.1⟩
      have h2 : p.2 ∈ S := by
        rcases hp'.2 with h | h
        · by_cases h2 : p.2 ∈ A
          · exact hAS h2
          · exact Or.inr ⟨h2, p.1, h, hp'.1⟩
        · exact hAS h
      exact ⟨(⟨p.1, h1⟩, ⟨p.2, h2⟩), rfl⟩
  have hrsumm : Summable (A.indicator r) := (summable_subtype_iff_indicator).mp hdiv
  have hρsumm : Summable ρ := hrsumm.comp_injective Subtype.val_injective
  have hρtsum : ∑' b, ρ b = ∑' v : A, r v := by
    rw [tsum_subtype A r]
    refine Subtype.val_injective.tsum_eq (f := A.indicator r) fun v hv => ?_
    have hvA : v ∈ A := by
      by_contra hn
      exact hv (Set.indicator_of_notMem hn _)
    exact ⟨⟨v, hAS hvA⟩, rfl⟩
  -- the finite summation by parts
  have hparts (F : Finset S) : ∑ q ∈ F ×ˢ F, φ q = -2 * ∑ b ∈ F, ψ b * ∑ a ∈ F, θ a b := by
    rw [Finset.sum_product]
    simp only [φ, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ a ∈ F, ∑ b ∈ F, θ a b * ψ a = -∑ a ∈ F, ∑ b ∈ F, θ a b * ψ b := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hθanti b a]
      ring
    have h2 : ∑ a ∈ F, ∑ b ∈ F, θ a b * ψ b = ∑ b ∈ F, ψ b * ∑ a ∈ F, θ a b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [h1, h2]
    ring
  -- the error term
  let err : Finset S → S → ℝ := fun F b => ψ b * ∑' a : S, ((F : Set S)ᶜ).indicator (fun a => θ a b) a
  have hsuppfin {b : S} (hb' : b.1 ∈ A) : (Function.support fun a : S => θ a b).Finite := by
    refine ((hfin b hb').preimage Subtype.val_injective.injOn).subset fun a ha => ?_
    by_contra hna
    have hnadj : ¬ H.Adj a b := fun h => hna (T.adj_symm h.1)
    exact ha (by simp [θ, hnadj])
  have hθsumm {b : S} (hb' : b.1 ∈ A) : Summable fun a : S => θ a b :=
    summable_of_hasFiniteSupport (hsuppfin hb')
  have hindsumm {b : S} (hb' : b.1 ∈ A) (F : Finset S) :
      Summable fun a : S => ((F : Set S)ᶜ).indicator (fun a => θ a b) a :=
    (hθsumm hb').indicator _
  have hsplit (F : Finset S) (b : S) : ψ b * ∑ a ∈ F, θ a b = ρ b - err F b := by
    by_cases hb' : b.1 ∈ A
    · have hdivS : ∑' a : S, θ a b = edgeDiv T Θ b := by
        rw [edgeDiv, ← Subtype.val_injective.tsum_eq (f := (T.neighbors b).indicator fun w => Θ w b)]
        · refine tsum_congr fun a => ?_
          by_cases hab : T.adj b a
          · have hH : H.Adj a b := ⟨T.adj_symm hab, Or.inr hb'⟩
            simp only [θ, hH, ↓reduceIte]
            rw [Set.indicator_of_mem (show a.1 ∈ T.neighbors b from hab)]
          · have hH : ¬ H.Adj a b := fun h => hab (T.adj_symm h.1)
            simp only [θ, hH, ↓reduceIte]
            rw [Set.indicator_of_notMem (show a.1 ∉ T.neighbors b from hab)]
        · intro w hw
          have hw' : w ∈ T.neighbors b := by
            by_contra hn
            exact hw (Set.indicator_of_notMem hn _)
          by_cases hwA : w ∈ A
          · exact ⟨⟨w, hAS hwA⟩, rfl⟩
          · exact ⟨⟨w, Or.inr ⟨hwA, b, hb', hw'⟩⟩, rfl⟩
      have hdecomp : ∑ a ∈ F, θ a b +
          ∑' a : S, ((F : Set S)ᶜ).indicator (fun a => θ a b) a = ∑' a : S, θ a b := by
        rw [← (hθsumm hb').sum_add_tsum_compl (s := F)]
        congr 1
        exact (tsum_subtype ((F : Set S)ᶜ) fun a => θ a b).symm
      simp only [ρ, err, r, Set.indicator_of_mem hb']
      rw [← hdecomp.trans hdivS]
      ring
    · have hψb : ψ b = 0 := by
        rcases b.2 with h | h
        · exact absurd h hb'
        · exact hψ0 _ h
      simp only [ρ, err, Set.indicator_of_notMem hb', hψb, zero_mul]
      ring
  -- the bound on the error term by the perimeter
  let per : Finset S → S → ℝ≥0∞ := fun F b => ∑' a : S,
    {a : S | H.Adj b a ∧ a ∉ F}.indicator (fun a : S => T.facetVolume b a) a
  have herr (F : Finset S) (b : S) :
      ENNReal.ofReal |err F b| ≤ ENNReal.ofReal M * ENNReal.ofReal κ * per F b := by
    by_cases hb' : b.1 ∈ A
    · have habs : |∑' a : S, ((F : Set S)ᶜ).indicator (fun a => θ a b) a| ≤
          ∑' a : S, |((F : Set S)ᶜ).indicator (fun a => θ a b) a| := by
        have := norm_tsum_le_tsum_norm (hindsumm hb' F).norm
        simpa only [Real.norm_eq_abs] using this
      have hterm : ∑' a : S, ENNReal.ofReal |((F : Set S)ᶜ).indicator (fun a => θ a b) a| ≤
          ENNReal.ofReal κ * per F b := by
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun a => ?_
        by_cases ha : a ∉ F ∧ H.Adj a b
        · have hmem : a ∈ ((F : Set S)ᶜ) := ha.1
          have hmem' : a ∈ {a : S | H.Adj b a ∧ a ∉ F} := ⟨ha.2.symm, ha.1⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
          simp only [θ, ha.2, ↓reduceIte]
          have hne := T.toTilingData.facetVolume_ne_top ha.2.1
          calc
            _ ≤ ENNReal.ofReal (κ * (T.facetVolume a b).toReal) :=
              ENNReal.ofReal_le_ofReal (hκ _ _ ha.2)
            _ = ENNReal.ofReal κ * T.facetVolume a b := by
              rw [ENNReal.ofReal_mul hκ0, ENNReal.ofReal_toReal hne]
            _ = _ := congrArg _ (T.toTilingData.facetVolume_symm _ _)
        · have hzero : ((F : Set S)ᶜ).indicator (fun a => θ a b) a = 0 := by
            by_cases hmem : a ∈ ((F : Set S)ᶜ)
            · rw [Set.indicator_of_mem hmem]
              have hna : ¬ H.Adj a b := fun h => ha ⟨hmem, h⟩
              simp [θ, hna]
            · exact Set.indicator_of_notMem hmem _
          rw [hzero]
          simp
      calc
        ENNReal.ofReal |err F b| ≤ ENNReal.ofReal (M * ∑' a : S,
            |((F : Set S)ᶜ).indicator (fun a => θ a b) a|) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_mul]
          exact mul_le_mul (hM b hb') habs (abs_nonneg _) hM0
        _ = ENNReal.ofReal M * ∑' a : S,
            ENNReal.ofReal |((F : Set S)ᶜ).indicator (fun a => θ a b) a| := by
          rw [ENNReal.ofReal_mul hM0, ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _)
            (hindsumm hb' F).abs]
        _ ≤ _ := by
          rw [mul_assoc]
          gcongr
    · have hψb : ψ b = 0 := by
        rcases b.2 with h | h
        · exact absurd h hb'
        · exact hψ0 _ h
      simp only [err, hψb, zero_mul, abs_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hEsum (m : ℕ) : ENNReal.ofReal |∑ b ∈ W m, err (W m) b| ≤
      ENNReal.ofReal M * ENNReal.ofReal κ * ∑ b ∈ W m, per (W m) b := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ENNReal.ofReal (∑ b ∈ W m, |err (W m) b|) :=
        ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ b ∈ W m, ENNReal.ofReal |err (W m) b| :=
        ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _
      _ ≤ _ := Finset.sum_le_sum fun b _ => herr _ b
  have hElim : Tendsto (fun m => ∑ b ∈ W m, err (W m) b) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => ENNReal.ofReal M * ENNReal.ofReal κ * ∑ b ∈ W m, per (W m) b)
        atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M * ENNReal.ofReal κ) hWper
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
      simpa using this
    have h2 : Tendsto (fun m => ENNReal.ofReal |∑ b ∈ W m, err (W m) b|) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) hEsum
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
    have h4 : Tendsto (fun m => |∑ b ∈ W m, err (W m) b|) atTop (𝓝 0) := by
      refine h3.congr fun m => ?_
      simp [ENNReal.toReal_ofReal (abs_nonneg _)]
    exact (tendsto_zero_iff_abs_tendsto_zero _).mpr h4
  -- passage to the limit
  have hWprod : Tendsto (fun m => W m ×ˢ W m) atTop atTop :=
    Filter.tendsto_atTop_finset_of_monotone (fun m m' h => Finset.product_subset_product (hWmono h)
      (hWmono h)) (fun q => by
        obtain ⟨m, hm⟩ := hWcov q.1
        obtain ⟨m', hm'⟩ := hWcov q.2
        exact ⟨max m m', Finset.mem_product.mpr ⟨hWmono (le_max_left _ _) hm,
          hWmono (le_max_right _ _) hm'⟩⟩)
  have hWtend : Tendsto W atTop atTop := Filter.tendsto_atTop_finset_of_monotone hWmono hWcov
  have hφlim : Tendsto (fun m => ∑ q ∈ W m ×ˢ W m, φ q) atTop (𝓝 (∑' q, φ q)) :=
    hφsumm.hasSum.comp hWprod
  have hρlim : Tendsto (fun m => ∑ b ∈ W m, ρ b) atTop (𝓝 (∑' b, ρ b)) :=
    hρsumm.hasSum.comp hWtend
  have hid (m : ℕ) : (∑ q ∈ W m ×ˢ W m, φ q) / 2 = -∑ b ∈ W m, ρ b + ∑ b ∈ W m, err (W m) b := by
    rw [hparts, Finset.sum_congr rfl fun b _ => hsplit (W m) b, Finset.sum_sub_distrib]
    ring
  have hlim1 := hφlim.div_const 2
  have hlim2 := hρlim.neg.add hElim
  have huniq := tendsto_nhds_unique (hlim1.congr hid) hlim2
  rw [← hφtsum, huniq, hρtsum, add_zero]

end ParameterizedWalk.CellGeometry
