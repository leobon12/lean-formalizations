import PositiveQMetric.S08.B_Inputs
import PositiveQMetric.S08.BudgetAssembly

/-!
# SV-08.13: assemble Proposition 8.2 on every outcome (backward prover PR-SV-08-B)

Proposition 8.2, (8.2) and (8.3), paper text lines 1674–1735 (PDF pp. 31–32); blueprint step
SV-08.13: "If `N < L`, use the smooth fallback of SV-08.9 and set `Y_{N,L} = F_{N,L}`. If `N ≥ L` and
`M ≤ N`, use the good-depth core at `M`, with `Y_{N,L} = Z_{N,M}`. Otherwise use the fallback and set
`Y_{N,L} = F_{N,L}`. ... For any finite family select the individual attaching paths, all ending in the
already fixed connected core. Union them with that core. ... This also works for an empty family."

* `s08CommonCore` — the core of the three exhaustive branches, a deterministic function of the
  depth `M`, the good cores and the fallback core (so the core is fixed before any arm);
* `s08_commonCore_branches` — the per-outcome clauses on the three branches;
* `s08_commonCore_assembly` — the full common-core assertion (8.2) with the blueprint's quantifier
  order `∃ L₀ C c ∃ (𝒦_{N,L}, Y_{N,L}) ∀ ω ∀ finite arm families`: measurability of `Y`, every fixed
  positive moment `≤ e^{C_q L}` uniformly in `N`, and on every outcome: core in `V`, connected, with the
  requested crossing, mass `≤ B_N Y`, a single-arm attachment of cost `≤ C R_N 2^{-cL} len(P)`, and for
  every finite arm family (including the empty one) one connected replacement network containing the
  core and meeting every arm with new mass `≤ C R_N 2^{-cL} ∑_j len(P_j) + B_N Y` (core paid once);
* `s08_commonCore_congr`, `s08_commonCore_measurableFiber` — the unchanged-data identity and the
  Borel (countable-coding) property of the assembled core and budget, from the same properties of the
  branch ingredients (SV-08.12, as applied in SV-08.13: "SV-08.12 proves measurability and locality").

The earlier steps enter only through the named inputs of `S08/B_Inputs.lean` (SV-08.4, SV-08.6,
SV-08.7, SV-08.9, SV-08.10); no §8 conclusion about the assembled core is assumed.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

variable {d : ℕ} {Ω : Type*}

/-- The assembled core `𝒦_{N,L}` of the three exhaustive branches of SV-08.13. -/
def s08CommonCore {E : Type*} (N L : ℕ) (M : Ω → ℕ) (good : ℕ → Ω → PolygonalTrace E)
    (fb : Ω → PolygonalTrace E) (ω : Ω) : PolygonalTrace E :=
  if N < L then fb ω else if M ω ≤ N then good (M ω) ω else fb ω

/-- `2^{-cm}` is antitone in `cm`. -/
theorem rpow_two_neg_le {x y : ℝ} (hxy : x ≤ y) : (2 : ℝ) ^ (-y) ≤ (2 : ℝ) ^ (-x) :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- The blueprint's form `C e^{-c m²/log(m+2)}` of (8.3) is `e^{D - c·armDepthRate m}`. -/
theorem depthTail_form_eq {C c : ℝ} (hC : 0 < C) (m : ℕ) :
    C * Real.exp (-c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)) =
      Real.exp (Real.log C - c * armDepthRate m) := by
  rw [Real.exp_sub, Real.exp_log hC, armDepthRate, div_eq_mul_inv C (Real.exp _),
    ← Real.exp_neg]
  congr 1
  ring_nf

/-- Measurability of the branch budget. -/
theorem measurable_commonCoreBudget [MeasurableSpace Ω] {N L : ℕ} {M : Ω → ℕ}
    {Z : ℕ → Ω → ℝ≥0∞} {F : Ω → ℝ≥0∞} (hM : Measurable M) (hZ : ∀ m, Measurable (Z m))
    (hF : Measurable F) : Measurable (commonCoreBudget N L M Z F) := by
  unfold commonCoreBudget
  by_cases hNL : N < L
  · simpa [hNL] using hF
  · simp only [hNL, ite_false]
    have hset : MeasurableSet {ω | M ω ≤ N} := measurableSet_le hM measurable_const
    refine Measurable.ite hset ?_ hF
    have : (fun ω => Z (M ω) ω) = fun ω => ∑' m : ℕ, {ω | M ω = m}.indicator (Z m) ω := by
      funext ω
      rw [tsum_eq_single (M ω)]
      · simp
      · intro m hm
        have : ω ∉ {ω | M ω = m} := fun h => hm h.symm
        simp [indicator_of_notMem this]
    rw [this]
    exact Measurable.ennreal_tsum fun m =>
      (hZ m).indicator (measurableSet_eq_fun hM measurable_const)

/-- **SV-08.13, the per-outcome branch clauses.** On every outcome, with
`M = armFirstGoodDepth N L (E N)` and `L ≥ max L₀ 1`: the assembled core lies in `V`, is connected,
carries the requested crossing, has mass at most `B_N Y_{N,L}`, and every crossing arm attaches to it
at cost at most `C R_N 2^{-cL} len(P)` with `C = max C_a C_f`, `c = min c_a b`. -/
theorem s08_commonCore_branches (V : Set (Space d)) (Cross : PolygonalTrace (Space d) → Prop)
    (Arm : ℕ → Ω → (ℝ → Space d) → Prop) (len : ℕ → Ω → (ℝ → Space d) → ℝ≥0∞)
    (w : ℕ → Ω → Space d → ℝ≥0∞) (B R : ℕ → ℝ) (hR : ∀ N, 1 ≤ R N)
    (L₀ : ℕ) (E : ℕ → ℕ → Set Ω) (Z : ℕ → ℕ → Ω → ℝ≥0∞)
    (Elig : ℕ → ℕ → Ω → Set (Space d)) (good : ℕ → ℕ → Ω → PolygonalTrace (Space d))
    (hgood : S08GoodCoreInput V Cross w B E L₀ Z Elig good)
    {Ca ca : ℝ} (hCa : 0 < Ca) (hca : 0 < ca)
    (hatt : ∀ N m : ℕ, L₀ ≤ m → m ≤ N → ∀ ω ∈ simultaneousArmRecords N (E N) m, ∀ P, Arm N ω P →
      ∃ A : PolygonalTrace (Space d), A.trace ⊆ V ∧
        (∃ t ∈ Icc (0 : ℝ) 1, ∃ v ∈ Elig N m ω, IsConnected (A.trace ∪ {v}) ∧
          P t ∈ A.trace ∪ {v}) ∧
        A.mass (w N ω) ≤ ENNReal.ofReal (Ca * R N * (2 : ℝ) ^ (-(ca * (m : ℝ)))) * len N ω P)
    (fb : ℕ → ℕ → Ω → PolygonalTrace (Space d)) (F : ℕ → ℕ → Ω → ℝ≥0∞)
    {Cf bf : ℝ} (hCf : 0 < Cf)
    (hfb : ∀ N L : ℕ, 1 ≤ L → ∀ ω,
      (fb N L ω).trace ⊆ V ∧ IsConnected (fb N L ω).trace ∧ Cross (fb N L ω) ∧
      (fb N L ω).mass (w N ω) ≤ ENNReal.ofReal (B N) * F N L ω ∧
      ∀ P, Arm N ω P →
        ∃ A : PolygonalTrace (Space d), A.trace ⊆ V ∧
          (∃ t ∈ Icc (0 : ℝ) 1, ∃ v ∈ (fb N L ω).trace, IsConnected (A.trace ∪ {v}) ∧
            P t ∈ A.trace ∪ {v}) ∧
          A.mass (w N ω) ≤ ENNReal.ofReal (Cf * (2 : ℝ) ^ (-(bf * (L : ℝ)))) * len N ω P)
    (N L : ℕ) (hL₀ : L₀ ≤ L) (hL1 : 1 ≤ L) (ω : Ω) :
    let M := armFirstGoodDepth N L (E N)
    let K := s08CommonCore N L M (good N) (fb N L) ω
    K.trace ⊆ V ∧ IsConnected K.trace ∧ Cross K ∧
      K.mass (w N ω) ≤ ENNReal.ofReal (B N) * commonCoreBudget N L M (Z N) (F N L) ω ∧
      ∀ P, Arm N ω P →
        ∃ A : PolygonalTrace (Space d), A.trace ⊆ V ∧
          (∃ t ∈ Icc (0 : ℝ) 1, ∃ v ∈ K.trace, IsConnected (A.trace ∪ {v}) ∧
            P t ∈ A.trace ∪ {v}) ∧
          A.mass (w N ω) ≤
            ENNReal.ofReal (max Ca Cf * R N * (2 : ℝ) ^ (-(min ca bf * (L : ℝ)))) *
              len N ω P := by
  intro M K
  have hcoefF : ENNReal.ofReal (Cf * (2 : ℝ) ^ (-(bf * (L : ℝ)))) ≤
      ENNReal.ofReal (max Ca Cf * R N * (2 : ℝ) ^ (-(min ca bf * (L : ℝ)))) := by
    apply ENNReal.ofReal_le_ofReal
    have h2 : (2 : ℝ) ^ (-(bf * (L : ℝ))) ≤ (2 : ℝ) ^ (-(min ca bf * (L : ℝ))) :=
      rpow_two_neg_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
    have hp : 0 ≤ (2 : ℝ) ^ (-(bf * (L : ℝ))) := by positivity
    have hp' : 0 ≤ (2 : ℝ) ^ (-(min ca bf * (L : ℝ))) := by positivity
    have hC : Cf ≤ max Ca Cf * R N := by
      calc Cf ≤ max Ca Cf := le_max_right _ _
        _ = max Ca Cf * 1 := (mul_one _).symm
        _ ≤ max Ca Cf * R N := mul_le_mul_of_nonneg_left (hR N) (hCa.le.trans (le_max_left _ _))
    calc Cf * (2 : ℝ) ^ (-(bf * (L : ℝ))) ≤ (max Ca Cf * R N) * (2 : ℝ) ^ (-(bf * (L : ℝ))) :=
          mul_le_mul_of_nonneg_right hC hp
      _ ≤ (max Ca Cf * R N) * (2 : ℝ) ^ (-(min ca bf * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (by nlinarith [hR N, le_max_left Ca Cf])
  -- the fallback branch, shared by `N < L` and terminal failure
  have hfbBranch : K = fb N L ω → commonCoreBudget N L M (Z N) (F N L) ω = F N L ω →
      K.trace ⊆ V ∧ IsConnected K.trace ∧ Cross K ∧
        K.mass (w N ω) ≤ ENNReal.ofReal (B N) * commonCoreBudget N L M (Z N) (F N L) ω ∧
        ∀ P, Arm N ω P →
          ∃ A : PolygonalTrace (Space d), A.trace ⊆ V ∧
            (∃ t ∈ Icc (0 : ℝ) 1, ∃ v ∈ K.trace, IsConnected (A.trace ∪ {v}) ∧
              P t ∈ A.trace ∪ {v}) ∧
            A.mass (w N ω) ≤
              ENNReal.ofReal (max Ca Cf * R N * (2 : ℝ) ^ (-(min ca bf * (L : ℝ)))) *
                len N ω P := by
    intro hK hY
    rw [hK, hY]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hfb N L hL1 ω
    refine ⟨h1, h2, h3, h4, fun P hP => ?_⟩
    obtain ⟨A, hA1, hA2, hA3⟩ := h5 P hP
    exact ⟨A, hA1, hA2, hA3.trans (mul_le_mul' hcoefF le_rfl)⟩
  by_cases hNL : N < L
  · exact hfbBranch (by simp [K, s08CommonCore, hNL]) (by simp [commonCoreBudget, hNL])
  by_cases hMN : M ω ≤ N
  · -- the good-depth branch at `M`
    push Not at hNL
    have hLM : L ≤ M ω := le_armFirstGoodDepth hNL (E N) ω
    have hK : K = good N (M ω) ω := by simp [K, s08CommonCore, not_lt.mpr hNL, hMN]
    have hY : commonCoreBudget N L M (Z N) (F N L) ω = Z N (M ω) ω := by
      simp [commonCoreBudget, not_lt.mpr hNL, hMN]
    have hrec : ω ∈ simultaneousArmRecords N (E N) (M ω) := armFirstGoodDepth_records hMN
    have hm₀ : L₀ ≤ M ω := hL₀.trans hLM
    rw [hK, hY]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hgood N (M ω) hm₀ hMN ω hrec
    refine ⟨h1, h2, h4, h5, fun P hP => ?_⟩
    obtain ⟨A, hA1, ⟨t, ht, v, hvE, hcon, hPt⟩, hA5⟩ := hatt N (M ω) hm₀ hMN ω hrec P hP
    refine ⟨A, hA1, ⟨t, ht, v, h3 hvE, hcon, hPt⟩, hA5.trans (mul_le_mul' ?_ le_rfl)⟩
    apply ENNReal.ofReal_le_ofReal
    have h2' : (2 : ℝ) ^ (-(ca * (M ω : ℝ))) ≤ (2 : ℝ) ^ (-(min ca bf * (L : ℝ))) := by
      apply rpow_two_neg_le
      have hLM' : (L : ℝ) ≤ M ω := by exact_mod_cast hLM
      calc min ca bf * (L : ℝ) ≤ ca * L :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
        _ ≤ ca * M ω := mul_le_mul_of_nonneg_left hLM' hca.le
    have hp : 0 ≤ (2 : ℝ) ^ (-(ca * (M ω : ℝ))) := by positivity
    have hR0 : 0 ≤ R N := zero_le_one.trans (hR N)
    calc Ca * R N * (2 : ℝ) ^ (-(ca * (M ω : ℝ)))
        ≤ max Ca Cf * R N * (2 : ℝ) ^ (-(ca * (M ω : ℝ))) := by
          gcongr; exact le_max_left _ _
      _ ≤ max Ca Cf * R N * (2 : ℝ) ^ (-(min ca bf * (L : ℝ))) := by
          gcongr
  · -- terminal failure: fallback
    push Not at hNL
    exact hfbBranch (by simp [K, s08CommonCore, not_lt.mpr hNL, hMN])
      (by simp [commonCoreBudget, not_lt.mpr hNL, hMN])

/-- A connected set `C` together with finitely many sets `S j`, each making `C ∪ S j` connected,
has connected union. -/
theorem isConnected_union_iUnion_of_union {E : Type*} [TopologicalSpace E] {k : ℕ} {C : Set E}
    (S : Fin k → Set E) (hC : IsConnected C) (hS : ∀ j, IsConnected (C ∪ S j)) :
    IsConnected (C ∪ ⋃ j, S j) := by
  obtain ⟨c, hc⟩ := hC.nonempty
  have heq : C ∪ ⋃ j, S j = ⋃₀ (insert C (Set.range fun j => C ∪ S j)) := by
    ext x
    simp only [mem_union, mem_iUnion, sUnion_insert, mem_sUnion, mem_range, exists_exists_eq_and]
    constructor
    · rintro (h | ⟨j, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j, Or.inr h⟩
    · rintro (h | ⟨j, h | h⟩)
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr ⟨j, h⟩
  rw [heq]
  refine ⟨⟨c, mem_sUnion.mpr ⟨C, mem_insert _ _, hc⟩⟩, isPreconnected_sUnion c _ ?_ ?_⟩
  · rintro T (rfl | ⟨j, rfl⟩)
    · exact hc
    · exact Or.inl hc
  · rintro T (rfl | ⟨j, rfl⟩)
    · exact hC.isPreconnected
    · exact (hS j).isPreconnected

/-- **SV-08.13, finite arm families.** One connected replacement network containing the core and
meeting every arm, with new mass at most `relative · ∑_j len(P_j) + (core budget)`; the core is
charged once and the empty family is allowed. -/
theorem s08_finiteFamily_network (V : Set (Space d)) (G : PolygonalTrace (Space d))
    (w : Space d → ℝ≥0∞) (relative coreBudget : ℝ≥0∞) {Arm : (ℝ → Space d) → Prop}
    (len : (ℝ → Space d) → ℝ≥0∞) (hGV : G.trace ⊆ V) (hG : IsConnected G.trace)
    (hcore : G.mass w ≤ coreBudget)
    (hatt : ∀ P, Arm P → ∃ A : PolygonalTrace (Space d), A.trace ⊆ V ∧
      (∃ t ∈ Icc (0 : ℝ) 1, ∃ v ∈ G.trace, IsConnected (A.trace ∪ {v}) ∧ P t ∈ A.trace ∪ {v}) ∧
      A.mass w ≤ relative * len P)
    (k : ℕ) (P : Fin k → ℝ → Space d) (hP : ∀ j, Arm (P j)) :
    ∃ net : PolygonalTrace (Space d), IsConnected net.trace ∧ G.trace ⊆ net.trace ∧
      net.trace ⊆ V ∧ (∀ j, ∃ t ∈ Icc (0 : ℝ) 1, P j t ∈ net.trace) ∧
      net.mass w ≤ relative * ∑ j, len (P j) + coreBudget := by
  choose A hAV hcon hA5 using fun j => hatt (P j) (hP j)
  choose t ht v hvG hconn hPt using hcon
  set net := G.append (PolygonalTrace.unionFinset Finset.univ A) with hnet
  have htr : net.trace = G.trace ∪ ⋃ j, (A j).trace := by
    simp only [net, PolygonalTrace.trace_append, PolygonalTrace.trace_unionFinset,
      Finset.mem_univ, iUnion_true]
  have htr' : net.trace = G.trace ∪ ⋃ j, ((A j).trace ∪ {v j}) := by
    rw [htr]
    ext x
    simp only [mem_union, mem_iUnion, mem_singleton_iff]
    constructor
    · rintro (h | ⟨j, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j, Or.inl h⟩
    · rintro (h | ⟨j, h | h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j, h⟩
      · exact Or.inl (h ▸ hvG j)
  refine ⟨net, ?_, ?_, ?_, fun j => ⟨t j, ht j, ?_⟩, ?_⟩
  · rw [htr']
    refine isConnected_union_iUnion_of_union _ hG fun j => ?_
    exact IsConnected.union ⟨v j, hvG j, Or.inr rfl⟩ hG (hconn j)
  · rw [htr]; exact subset_union_left
  · rw [htr]; exact union_subset hGV (iUnion_subset fun j => hAV j)
  · rw [htr']
    exact Or.inr (mem_iUnion.mpr ⟨j, hPt j⟩)
  · calc net.mass w ≤ G.mass w + (PolygonalTrace.unionFinset Finset.univ A).mass w :=
          PolygonalTrace.mass_append_le _ _ w
      _ ≤ coreBudget + ∑ j, (A j).mass w :=
          add_le_add hcore (PolygonalTrace.mass_unionFinset_le _ _ w)
      _ ≤ coreBudget + ∑ j, relative * len (P j) :=
          add_le_add le_rfl (Finset.sum_le_sum fun j _ => hA5 j)
      _ = relative * ∑ j, len (P j) + coreBudget := by rw [Finset.mul_sum, add_comm]

/-- **SV-08.13, Proposition 8.2 / (8.2), assembled on every outcome.** From the conclusions of
SV-08.4 (depth tail (8.3)), SV-08.6 (record attachments), SV-08.7 (good core and its envelope
moments), SV-08.9 (fallback core) and SV-08.10 (fallback moments): there are `L₀ ≥ 1`, `C, c > 0`, and
one core `𝒦_{N,L}` with budget `Y_{N,L}` for all `N` and `L ≥ L₀`, such that `Y` is measurable, every
fixed positive moment of `Y_{N,L}` is at most `e^{C_q L}` uniformly in `N`, and on **every** outcome:
the core is a connected exact polygonal graph in `V` with the requested crossing and mass at most
`B_N Y_{N,L}`; every crossing arm attaches at cost `≤ C R_N 2^{-cL} len(P)`; and every finite arm
family has one connected replacement network containing the core and meeting every arm, with new mass
`≤ C R_N 2^{-cL} ∑_j len(P_j) + B_N Y_{N,L}`. The core and budget are the explicit three-branch
choices `s08CommonCore` and `commonCoreBudget` at `M = armFirstGoodDepth N L (E N)`. -/
theorem s08_commonCore_assembly [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : Set (Space d)) (Cross : PolygonalTrace (Space d) → Prop)
    (Arm : ℕ → Ω → (ℝ → Space d) → Prop) (len : ℕ → Ω → (ℝ → Space d) → ℝ≥0∞)
    (w : ℕ → Ω → Space d → ℝ≥0∞) (B R : ℕ → ℝ) (hR : ∀ N, 1 ≤ R N)
    (L₀ : ℕ) (E : ℕ → ℕ → Set Ω) (hdepth : S08DepthTailInput μ E L₀)
    (Z : ℕ → ℕ → Ω → ℝ≥0∞) (hZ : S08EnvelopeMomentInput μ Z)
    (Elig : ℕ → ℕ → Ω → Set (Space d)) (good : ℕ → ℕ → Ω → PolygonalTrace (Space d))
    (hgood : S08GoodCoreInput V Cross w B E L₀ Z Elig good)
    (hatt : S08RecordAttachmentInput V Arm len w R E L₀ Elig)
    (fb : ℕ → ℕ → Ω → PolygonalTrace (Space d)) (F : ℕ → ℕ → Ω → ℝ≥0∞)
    (hfb : S08FallbackCoreInput V Cross Arm len w B fb F) (hF : S08FallbackMomentInput μ F) :
    ∃ L₁ : ℕ, 1 ≤ L₁ ∧ L₀ ≤ L₁ ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ N L, L₁ ≤ L →
        Measurable (commonCoreBudget N L (armFirstGoodDepth N L (E N)) (Z N) (F N L))) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₁ ≤ L →
        (∫⁻ ω, commonCoreBudget N L (armFirstGoodDepth N L (E N)) (Z N) (F N L) ω ^ q ∂μ) ≤
          ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ N L : ℕ, L₁ ≤ L → ∀ ω,
        let K := s08CommonCore N L (armFirstGoodDepth N L (E N)) (good N) (fb N L) ω
        let Y := commonCoreBudget N L (armFirstGoodDepth N L (E N)) (Z N) (F N L) ω
        K.trace ⊆ V ∧ IsConnected K.trace ∧ Cross K ∧
        K.mass (w N ω) ≤ ENNReal.ofReal (B N) * Y ∧
        (∀ P, Arm N ω P →
          ∃ A : PolygonalTrace (Space d), A.trace ⊆ V ∧
            (∃ t ∈ Icc (0 : ℝ) 1, ∃ v ∈ K.trace, IsConnected (A.trace ∪ {v}) ∧
              P t ∈ A.trace ∪ {v}) ∧
            A.mass (w N ω) ≤ ENNReal.ofReal (C * R N * (2 : ℝ) ^ (-(c * (L : ℝ)))) * len N ω P) ∧
        ∀ (k : ℕ) (P : Fin k → ℝ → Space d), (∀ j, Arm N ω (P j)) →
          ∃ net : PolygonalTrace (Space d), IsConnected net.trace ∧ K.trace ⊆ net.trace ∧
            net.trace ⊆ V ∧ (∀ j, ∃ t ∈ Icc (0 : ℝ) 1, P j t ∈ net.trace) ∧
            net.mass (w N ω) ≤
              ENNReal.ofReal (C * R N * (2 : ℝ) ^ (-(c * (L : ℝ)))) * ∑ j, len N ω (P j) +
                ENNReal.ofReal (B N) * Y := by
  obtain ⟨hEm, Cd, cd, hCd, hcd, htail⟩ := hdepth
  obtain ⟨hZm, hZmom⟩ := hZ
  obtain ⟨Ca, ca, hCa, hca, hattach⟩ := hatt
  obtain ⟨Cf, bf, hCf, hbf, hfb'⟩ := hfb
  obtain ⟨hFm, hFmom⟩ := hF
  refine ⟨max L₀ 1, le_max_right _ _, le_max_left _ _, max Ca Cf, min ca bf,
    hCa.trans_le (le_max_left _ _), lt_min hca hbf, fun N L hL => ?_, fun q hq => ?_,
    fun N L hL ω => ?_⟩
  · exact measurable_commonCoreBudget (measurable_armFirstGoodDepth N L (hEm N)) (hZm N)
      (hFm N L)
  · obtain ⟨A, hA, hZq⟩ := hZmom (2 * q) (by linarith)
    obtain ⟨AF, hAF, hFq⟩ := hFmom (2 * q) (by linarith)
    obtain ⟨Cq, hCq, hmom⟩ := commonCore_budget_moment μ (D := Real.log Cd) hA hAF hcd hq
    refine ⟨Cq, hCq, fun N L hL => ?_⟩
    have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
    have hL0 : L₀ ≤ L := (le_max_left _ _).trans hL
    refine hmom N L hL1 _ (Z N) (F N L) (measurable_armFirstGoodDepth N L (hEm N))
      (fun m => (hZm N m).aemeasurable) (hFm N L).aemeasurable
      (fun ω hLN => le_armFirstGoodDepth hLN (E N) ω) (fun ω => armFirstGoodDepth_le_succ _ _ _ ω)
      (fun m hm => hZq N m (Finset.mem_Icc.mp hm).2) (fun m hm => ?_) (hFq N L hL1)
    by_cases hLN : L ≤ N
    · rw [← depthTail_form_eq hCd]
      exact htail N L m hL0 hLN hm
    · have hNm : N < m := by omega
      rw [armFirstGoodDepth_tail_empty (E N) hNm, measure_empty]
      exact zero_le
  · intro K Y
    have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
    have hL0 : L₀ ≤ L := (le_max_left _ _).trans hL
    obtain ⟨h1, h2, h3, h4, h5⟩ := s08_commonCore_branches V Cross Arm len w B R hR L₀ E Z Elig
      good hgood hCa hca hattach fb F hCf hfb' N L hL0 hL1 ω
    refine ⟨h1, h2, h3, h4, h5, fun k P hP => ?_⟩
    exact s08_finiteFamily_network V K (w N ω) _ _ (len N ω) h1 h2 h4 (fun P hP' => h5 P hP') k P hP

/-- **SV-08.13, measurability and moments of `Y_{N,L}`** (shared by both assembled forms): from the
depth tail (8.3) (SV-08.4), the envelope moments (SV-08.7) and the fallback moments (SV-08.10), the
three-branch budget is measurable and `E Y_{N,L}^q ≤ e^{C_q L}` for every real `q > 0`, uniformly in
`N` and in `L ≥ max L₀ 1`. For `q < 1` no norm triangle inequality is used. -/
theorem s08_commonCoreBudget_moments [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L₀ : ℕ) (E : ℕ → ℕ → Set Ω) (hdepth : S08DepthTailInput μ E L₀)
    (Z : ℕ → ℕ → Ω → ℝ≥0∞) (hZ : S08EnvelopeMomentInput μ Z)
    (F : ℕ → ℕ → Ω → ℝ≥0∞) (hF : S08FallbackMomentInput μ F) :
    (∀ N L, Measurable (commonCoreBudget N L (armFirstGoodDepth N L (E N)) (Z N) (F N L))) ∧
    ∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, 1 ≤ L → L₀ ≤ L →
      (∫⁻ ω, commonCoreBudget N L (armFirstGoodDepth N L (E N)) (Z N) (F N L) ω ^ q ∂μ) ≤
        ENNReal.ofReal (Real.exp (Cq * L)) := by
  obtain ⟨hEm, Cd, cd, hCd, hcd, htail⟩ := hdepth
  obtain ⟨hZm, hZmom⟩ := hZ
  obtain ⟨hFm, hFmom⟩ := hF
  refine ⟨fun N L => measurable_commonCoreBudget (measurable_armFirstGoodDepth N L (hEm N))
    (hZm N) (hFm N L), fun q hq => ?_⟩
  obtain ⟨A, hA, hZq⟩ := hZmom (2 * q) (by linarith)
  obtain ⟨AF, hAF, hFq⟩ := hFmom (2 * q) (by linarith)
  obtain ⟨Cq, hCq, hmom⟩ := commonCore_budget_moment μ (D := Real.log Cd) hA hAF hcd hq
  refine ⟨Cq, hCq, fun N L hL1 hL0 => ?_⟩
  refine hmom N L hL1 _ (Z N) (F N L) (measurable_armFirstGoodDepth N L (hEm N))
    (fun m => (hZm N m).aemeasurable) (hFm N L).aemeasurable
    (fun ω hLN => le_armFirstGoodDepth hLN (E N) ω) (fun ω => armFirstGoodDepth_le_succ _ _ _ ω)
    (fun m hm => hZq N m (Finset.mem_Icc.mp hm).2) (fun m hm => ?_) (hFq N L hL1)
  by_cases hLN : L ≤ N
  · rw [← depthTail_form_eq hCd]
    exact htail N L m hL0 hLN hm
  · have hNm : N < m := by omega
    rw [armFirstGoodDepth_tail_empty (E N) hNm, measure_empty]
    exact zero_le

/-- **SV-08.13, Proposition 8.2 / (8.2), cost form.** Same assembly as `s08_commonCore_assembly`, for
an abstract attachment cost `att N ω P S` of an arm to a target set, antitone in the target (e.g. the
actual internal set distance in `V` from the points of `P` to `S`): on every outcome the assembled
core lies in `V`, is connected, has the requested crossing and mass `≤ B_N Y_{N,L}`, every arm attaches
to it at cost `≤ C R_N 2^{-cL} len(P)`, and every finite family attaches to that same core at total
cost `∑_j att(P_j) + mass(core) ≤ C R_N 2^{-cL} ∑_j len(P_j) + B_N Y_{N,L}` (core paid once). -/
theorem s08_commonCore_assembly_cost [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : Set (Space d)) (Cross : PolygonalTrace (Space d) → Prop)
    (Arm : ℕ → Ω → (ℝ → Space d) → Prop)
    (att : ℕ → Ω → (ℝ → Space d) → Set (Space d) → ℝ≥0∞)
    (hanti : ∀ N ω P S S', S ⊆ S' → att N ω P S' ≤ att N ω P S)
    (len : ℕ → Ω → (ℝ → Space d) → ℝ≥0∞)
    (w : ℕ → Ω → Space d → ℝ≥0∞) (B R : ℕ → ℝ) (hR : ∀ N, 1 ≤ R N)
    (L₀ : ℕ) (E : ℕ → ℕ → Set Ω) (hdepth : S08DepthTailInput μ E L₀)
    (Z : ℕ → ℕ → Ω → ℝ≥0∞) (hZ : S08EnvelopeMomentInput μ Z)
    (Elig : ℕ → ℕ → Ω → Set (Space d)) (good : ℕ → ℕ → Ω → PolygonalTrace (Space d))
    (hgood : S08GoodCoreInput V Cross w B E L₀ Z Elig good)
    (hatt : S08RecordAttachCostInput Arm att len R E L₀ Elig)
    (fb : ℕ → ℕ → Ω → PolygonalTrace (Space d)) (F : ℕ → ℕ → Ω → ℝ≥0∞)
    (hfb : S08FallbackGraphInput V Cross w B fb F)
    (hfbatt : S08FallbackAttachCostInput Arm att len fb) (hF : S08FallbackMomentInput μ F) :
    ∃ L₁ : ℕ, 1 ≤ L₁ ∧ L₀ ≤ L₁ ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ N L, L₁ ≤ L →
        Measurable (commonCoreBudget N L (armFirstGoodDepth N L (E N)) (Z N) (F N L))) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₁ ≤ L →
        (∫⁻ ω, commonCoreBudget N L (armFirstGoodDepth N L (E N)) (Z N) (F N L) ω ^ q ∂μ) ≤
          ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ N L : ℕ, L₁ ≤ L → ∀ ω,
        let K := s08CommonCore N L (armFirstGoodDepth N L (E N)) (good N) (fb N L) ω
        let Y := commonCoreBudget N L (armFirstGoodDepth N L (E N)) (Z N) (F N L) ω
        K.trace ⊆ V ∧ IsConnected K.trace ∧ Cross K ∧
        K.mass (w N ω) ≤ ENNReal.ofReal (B N) * Y ∧
        (∀ P, Arm N ω P →
          att N ω P K.trace ≤ ENNReal.ofReal (C * R N * (2 : ℝ) ^ (-(c * (L : ℝ)))) * len N ω P) ∧
        ∀ (k : ℕ) (P : Fin k → ℝ → Space d), (∀ j, Arm N ω (P j)) →
          ∑ j, att N ω (P j) K.trace + K.mass (w N ω) ≤
            ENNReal.ofReal (C * R N * (2 : ℝ) ^ (-(c * (L : ℝ)))) * ∑ j, len N ω (P j) +
              ENNReal.ofReal (B N) * Y := by
  obtain ⟨hmeas, hmom⟩ := s08_commonCoreBudget_moments μ L₀ E hdepth Z hZ F hF
  obtain ⟨Ca, ca, hCa, hca, hattach⟩ := hatt
  obtain ⟨Cf, bf, hCf, hbf, hfbatt⟩ := hfbatt
  refine ⟨max L₀ 1, le_max_right _ _, le_max_left _ _, max Ca Cf, min ca bf,
    hCa.trans_le (le_max_left _ _), lt_min hca hbf, fun N L _ => hmeas N L, fun q hq => ?_,
    fun N L hL ω => ?_⟩
  · obtain ⟨Cq, hCq, h⟩ := hmom q hq
    exact ⟨Cq, hCq, fun N L hL => h N L ((le_max_right _ _).trans hL) ((le_max_left _ _).trans hL)⟩
  intro K Y
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : L₀ ≤ L := (le_max_left _ _).trans hL
  set M := armFirstGoodDepth N L (E N) with hM_def
  set coef := ENNReal.ofReal (max Ca Cf * R N * (2 : ℝ) ^ (-(min ca bf * (L : ℝ)))) with hcoef
  have hR0 : 0 ≤ R N := zero_le_one.trans (hR N)
  have hcoefF : ENNReal.ofReal (Cf * (2 : ℝ) ^ (-(bf * (L : ℝ)))) ≤ coef := by
    apply ENNReal.ofReal_le_ofReal
    have h2 : (2 : ℝ) ^ (-(bf * (L : ℝ))) ≤ (2 : ℝ) ^ (-(min ca bf * (L : ℝ))) :=
      rpow_two_neg_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
    have hC : Cf ≤ max Ca Cf * R N := by
      calc Cf ≤ max Ca Cf := le_max_right _ _
        _ = max Ca Cf * 1 := (mul_one _).symm
        _ ≤ max Ca Cf * R N := mul_le_mul_of_nonneg_left (hR N) (hCa.le.trans (le_max_left _ _))
    calc Cf * (2 : ℝ) ^ (-(bf * (L : ℝ))) ≤ (max Ca Cf * R N) * (2 : ℝ) ^ (-(bf * (L : ℝ))) :=
          mul_le_mul_of_nonneg_right hC (by positivity)
      _ ≤ (max Ca Cf * R N) * (2 : ℝ) ^ (-(min ca bf * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (by nlinarith [le_max_left Ca Cf])
  -- the per-outcome clauses, by branch
  have hmain : K.trace ⊆ V ∧ IsConnected K.trace ∧ Cross K ∧
      K.mass (w N ω) ≤ ENNReal.ofReal (B N) * Y ∧
      ∀ P, Arm N ω P → att N ω P K.trace ≤ coef * len N ω P := by
    have hfbBranch : K = fb N L ω → Y = F N L ω →
        K.trace ⊆ V ∧ IsConnected K.trace ∧ Cross K ∧
        K.mass (w N ω) ≤ ENNReal.ofReal (B N) * Y ∧
        ∀ P, Arm N ω P → att N ω P K.trace ≤ coef * len N ω P := by
      intro hK hY
      rw [hK, hY]
      obtain ⟨h1, h2, h3, h4⟩ := hfb N L hL1 ω
      exact ⟨h1, h2, h3, h4, fun P hP =>
        (hfbatt N L hL1 ω P hP).trans (mul_le_mul' hcoefF le_rfl)⟩
    by_cases hNL : N < L
    · exact hfbBranch (by simp [K, s08CommonCore, hNL]) (by simp [Y, commonCoreBudget, hNL])
    by_cases hMN : M ω ≤ N
    · push Not at hNL
      have hLM : L ≤ M ω := le_armFirstGoodDepth hNL (E N) ω
      have hK : K = good N (M ω) ω := by simp [K, M, s08CommonCore, not_lt.mpr hNL, hMN]
      have hY : Y = Z N (M ω) ω := by simp [Y, M, commonCoreBudget, not_lt.mpr hNL, hMN]
      have hrec : ω ∈ simultaneousArmRecords N (E N) (M ω) := armFirstGoodDepth_records hMN
      have hm₀ : L₀ ≤ M ω := hL0.trans hLM
      rw [hK, hY]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hgood N (M ω) hm₀ hMN ω hrec
      refine ⟨h1, h2, h4, h5, fun P hP => ?_⟩
      refine (hanti N ω P _ _ h3).trans ((hattach N (M ω) hm₀ hMN ω hrec P hP).trans
        (mul_le_mul' ?_ le_rfl))
      apply ENNReal.ofReal_le_ofReal
      have h2' : (2 : ℝ) ^ (-(ca * (M ω : ℝ))) ≤ (2 : ℝ) ^ (-(min ca bf * (L : ℝ))) := by
        apply rpow_two_neg_le
        have hLM' : (L : ℝ) ≤ M ω := by exact_mod_cast hLM
        calc min ca bf * (L : ℝ) ≤ ca * L :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
          _ ≤ ca * M ω := mul_le_mul_of_nonneg_left hLM' hca.le
      have hp : 0 ≤ (2 : ℝ) ^ (-(ca * (M ω : ℝ))) := by positivity
      calc Ca * R N * (2 : ℝ) ^ (-(ca * (M ω : ℝ)))
          ≤ max Ca Cf * R N * (2 : ℝ) ^ (-(ca * (M ω : ℝ))) := by
            gcongr; exact le_max_left _ _
        _ ≤ max Ca Cf * R N * (2 : ℝ) ^ (-(min ca bf * (L : ℝ))) := by gcongr
    · push Not at hNL
      exact hfbBranch (by simp [K, M, s08CommonCore, not_lt.mpr hNL, hMN])
        (by simp [Y, M, commonCoreBudget, not_lt.mpr hNL, hMN])
  obtain ⟨h1, h2, h3, h4, h5⟩ := hmain
  refine ⟨h1, h2, h3, h4, h5, fun k P hP => ?_⟩
  calc ∑ j, att N ω (P j) K.trace + K.mass (w N ω)
      ≤ ∑ j, coef * len N ω (P j) + ENNReal.ofReal (B N) * Y :=
        add_le_add (Finset.sum_le_sum fun j _ => h5 (P j) (hP j)) h4
    _ = coef * ∑ j, len N ω (P j) + ENNReal.ofReal (B N) * Y := by rw [Finset.mul_sum]

/-! ### Unchanged-data identity and Borel coding (SV-08.12 as used in SV-08.13) -/

/-- **Locality of the assembled core and budget.** If the depth, the good cores, the envelopes, the
fallback core and the fallback budget agree on two outcomes (e.g. because they are functions of the
same unchanged noise restrictions), then the assembled core and budget agree. -/
theorem s08_commonCore_congr {E : Type*} {N L : ℕ} {M : Ω → ℕ}
    {good : ℕ → Ω → PolygonalTrace E} {fb : Ω → PolygonalTrace E}
    {Z : ℕ → Ω → ℝ≥0∞} {F : Ω → ℝ≥0∞} {ω ω' : Ω} (hM : M ω = M ω')
    (hgood : ∀ m ≤ N, good m ω = good m ω') (hfb : fb ω = fb ω')
    (hZ : ∀ m ≤ N, Z m ω = Z m ω') (hF : F ω = F ω') :
    s08CommonCore N L M good fb ω = s08CommonCore N L M good fb ω' ∧
      commonCoreBudget N L M Z F ω = commonCoreBudget N L M Z F ω' := by
  unfold s08CommonCore commonCoreBudget
  rw [← hM]
  by_cases hNL : N < L
  · simp [hNL, hfb, hF]
  · by_cases hMN : M ω ≤ N
    · simp [hNL, hMN, hgood _ hMN, hZ _ hMN]
    · simp [hNL, hMN, hfb, hF]

/-- A graph-valued map is *Borel through a countable coding* when it takes countably many values and
each value is attained on a measurable set (SV-08.12: "measurable_core uses a countable coding of
finite polygonal graphs with the fixed lattice endpoints"). -/
def CountablyBorel {α : Type*} [MeasurableSpace Ω] (f : Ω → α) : Prop :=
  (Set.range f).Countable ∧ ∀ a, MeasurableSet (f ⁻¹' {a})

theorem CountablyBorel.measurableSet_preimage {α : Type*} [MeasurableSpace Ω] {f : Ω → α}
    (hf : CountablyBorel f) (S : Set α) : MeasurableSet (f ⁻¹' S) := by
  have : f ⁻¹' S = ⋃ a ∈ S ∩ Set.range f, f ⁻¹' {a} := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_range, mem_singleton_iff,
      exists_prop]
    exact ⟨fun h => ⟨f ω, ⟨h, ω, rfl⟩, rfl⟩, fun ⟨a, ⟨ha, _⟩, hfa⟩ => hfa ▸ ha⟩
  rw [this]
  exact MeasurableSet.biUnion (hf.1.mono inter_subset_right) fun a _ => hf.2 a

/-- **Borel coding of the assembled core.** If the depth is measurable and the good cores (at the
finitely many depths `≤ N`) and the fallback core are countably Borel, so is the assembled core. -/
theorem s08_commonCore_countablyBorel [MeasurableSpace Ω] {E : Type*} {N L : ℕ} {M : Ω → ℕ}
    (hM : Measurable M) {good : ℕ → Ω → PolygonalTrace E} {fb : Ω → PolygonalTrace E}
    (hgood : ∀ m ≤ N, CountablyBorel (good m)) (hfb : CountablyBorel fb) :
    CountablyBorel (s08CommonCore N L M good fb) := by
  constructor
  · have hsub : Set.range (s08CommonCore N L M good fb) ⊆
        Set.range fb ∪ ⋃ m ∈ Finset.range (N + 1), Set.range (good m) := by
      rintro _ ⟨ω, rfl⟩
      unfold s08CommonCore
      split_ifs with h1 h2
      · exact Or.inl ⟨ω, rfl⟩
      · exact Or.inr (mem_iUnion₂.mpr ⟨M ω, Finset.mem_range.mpr (by omega), ω, rfl⟩)
      · exact Or.inl ⟨ω, rfl⟩
    refine (Countable.union hfb.1 ?_).mono hsub
    exact (Finset.countable_toSet _).biUnion fun m hm =>
      (hgood m (by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).1
  · intro a
    have hset : MeasurableSet {ω | M ω ≤ N} := measurableSet_le hM measurable_const
    by_cases hNL : N < L
    · have : s08CommonCore N L M good fb ⁻¹' {a} = fb ⁻¹' {a} := by
        ext ω; simp [s08CommonCore, hNL]
      rw [this]; exact hfb.2 a
    · have : s08CommonCore N L M good fb ⁻¹' {a} =
          ({ω | M ω ≤ N} ∩ ⋃ m ∈ Finset.range (N + 1), ({ω | M ω = m} ∩ good m ⁻¹' {a})) ∪
            ({ω | M ω ≤ N}ᶜ ∩ fb ⁻¹' {a}) := by
        ext ω
        simp only [s08CommonCore, hNL, ite_false, mem_preimage, mem_singleton_iff, mem_union,
          mem_inter_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_range, exists_prop, mem_compl_iff]
        by_cases hMN : M ω ≤ N
        · simp only [hMN, ite_true, true_and, not_true_eq_false, false_and, or_false]
          constructor
          · intro h; exact ⟨M ω, by omega, rfl, h⟩
          · rintro ⟨m, -, hm, h⟩; rw [hm]; exact h
        · simp [hMN]
      rw [this]
      refine (hset.inter (MeasurableSet.biUnion (Finset.countable_toSet _) fun m hm =>
        (measurableSet_eq_fun hM measurable_const).inter
          ((hgood m ?_).2 a))).union (hset.compl.inter (hfb.2 a))
      simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)

end PositiveQMetric

#print axioms PositiveQMetric.s08_commonCore_branches
#print axioms PositiveQMetric.s08_finiteFamily_network
#print axioms PositiveQMetric.s08_commonCore_assembly
#print axioms PositiveQMetric.s08_commonCoreBudget_moments
#print axioms PositiveQMetric.s08_commonCore_assembly_cost
#print axioms PositiveQMetric.s08_commonCore_congr
#print axioms PositiveQMetric.s08_commonCore_countablyBorel
