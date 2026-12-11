import PositiveQMetric.S18.AssemblyCanonicalGeom2

/-!
# Endpoint-cost dominance from the target weight on the buffers

The restoration bounds (`windowRestoration_of_strictRestoration`, `codeRestoration_le_len`,
`hhybrid_of_swallowed`, `hybridLedgerData_of_obligations`) take the dominance `hcostT` of S17's
endpoint costs over the target cost. `hcostT_of_buffers`: it holds as soon as the buffers lie in
the constraint `K` and the target weight is `≤ 1` on them (S17's endpoint cost is the internal
`E`-distance in the buffer).
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

/-- **Endpoint-cost dominance** from the target weight `≤ 1` on buffers inside `K`. -/
theorem hcostT_of_buffers {X : Type*} (E : ExtMetric X) (K : Set X) (wT : X → ℝ)
    (buffers : ℕ → Set X) (hBK : ∀ k, buffers k ⊆ K) (hw : ∀ k, ∀ z ∈ buffers k, wT z ≤ 1) :
    ∀ k x y, x ∈ K → y ∈ K →
      E.weightedDistOn wT K (x, y) ≤ S17.restorationEndpointCost E (buffers k) x y := by
  intro k x y _ _
  calc E.weightedDistOn wT K (x, y) ≤ E.weightedDistOn wT (buffers k) (x, y) :=
        E.weightedDistOn_anti _ (hBK k) _
    _ ≤ E.weightedDistOn (fun _ => 1) (buffers k) (x, y) :=
        E.weightedDistOn_mono_weight _ (hw k) _
    _ = S17.restorationEndpointCost E (buffers k) x y := by
        rw [weightedDistOn_one_eq_internalEDist]; rfl

/-- **The ledger's weight condition from the windows**: if the target weight is `≤ 1` at every
path time outside the open restoration windows of `Z`, it is `≤ 1` on every non-degenerate gap
avoiding them (the `hweight` field of `S18LedgerSceneSw` / `S18HybridLedgerData`, whatever the
retained shortcuts). -/
theorem hweight_of_offWindows {X α : Type*} (w : X → ℝ) (P : ℝ → X) {L : ℝ}
    (Z Ret : Finset α) (sa sb ra rb : α → ℝ)
    (hoff : ∀ τ ∈ Icc 0 L, (∀ i ∈ Z, τ ∉ Ioo (ra i) (rb i)) → w (P τ) ≤ 1) :
    ∀ x y, 0 ≤ x → x < y → y ≤ L →
      (∀ j ∈ Ret, Disjoint (Ioo x y) (Ioo (sa j) (sb j))) →
      (∀ i ∈ Z, Disjoint (Ioo x y) (Ioo (ra i) (rb i))) → ∀ τ ∈ Icc x y, w (P τ) ≤ 1 := by
  intro x y hx hxy hyL _ hgap τ hτ
  refine hoff τ ⟨hx.trans hτ.1, hτ.2.trans hyL⟩ fun i hi hτi => ?_
  have hcl : τ ∈ closure (Ioo x y) := by rw [closure_Ioo hxy.ne]; exact hτ
  obtain ⟨τ', hτ'i, hτ'xy⟩ := mem_closure_iff_nhds.mp hcl _ (isOpen_Ioo.mem_nhds hτi)
  exact Set.disjoint_left.mp (hgap i hi) hτ'xy hτ'i

open Assembly Interfaces HigherDimLQGMetric in
/-- **The canonical survivor scene for the output events with the near-maximal clause**
(`A_Z = i11FullOutputEvent2`): from a scene for `i11FullOutputEvent` (e.g.
`i11_survivorScene_full_on_commonPath`) and the realization's near-maximality on the common path
(`C·D_h[K](x,y) − δ·u(h) ≤ E_h[K](x,y)`), which puts `h` in the clause for every output. -/
theorem i11_survivorScene2_of_full (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
    (h : Distribution p.d) {K : Set (Space p.d)} (S0 : Finset α) (k r : ℕ) (q : ℝ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) (f : α → Space p.d → ℝ)
    (U : α → Set (Space p.d)) (Fof : Finset α → C(Space p.d, ℝ)) (x y : K) (c : ℝ → ℝ)
    (R θ b c1 κ C' δ' S : ℝ) (hC' : 0 ≤ C')
    (hsc : Nonempty (S18SurvivorScene (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q
      (fun Z => h ∈ i11FullOutputEvent p Dr Er Sel f U Z (Fof Z) K x y c R θ b c1
        ⌈κ * (Z.card : ℝ)⌉₊)))
    (hfin : (Dr h).toExtMetric.internal K (x, y) < ⊤) (hSu : S = i11RawUnit p c R 0 h)
    (hnear : ENNReal.ofReal (C' * s18CommonLength Dr K x y h - δ' * S) ≤
      (Er h).toExtMetric.internal K (x, y)) :
    Nonempty (S18SurvivorScene (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q
      (fun Z => h ∈ i11FullOutputEvent2 p Dr Er Sel f U Z (Fof Z) K x y c R θ b c1
        ⌈κ * (Z.card : ℝ)⌉₊ C' δ')) := by
  obtain ⟨sc⟩ := hsc
  have hLint : (Dr h).toExtMetric.internal K (x, y) =
      ENNReal.ofReal (s18CommonLength Dr K x y h) := by
    rw [s18CommonLength, ENNReal.ofReal_toReal hfin.ne]
  have hN : h ∈ s18NearEvent Dr Er K x y C' δ' (fun g => i11RawUnit p c R 0 g) :=
    i11_nearEvent_of_hnear p Dr Er h K x y hC' _ hSu.symm hLint hnear
  exact ⟨{ sc with hout := fun Z hZ hcert => ⟨sc.hout Z hZ hcert, hN⟩ }⟩

end PositiveQMetric

#print axioms PositiveQMetric.hcostT_of_buffers
#print axioms PositiveQMetric.hweight_of_offWindows
#print axioms PositiveQMetric.i11_survivorScene2_of_full
