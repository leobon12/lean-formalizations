import PositiveQMetric.S18.AssemblyHybridLedger
import PositiveQMetric.S18.AssemblyCanonicalCommonSurvivor

/-!
# The survivor's restoration input from S17's path obligations, with the event's activity count

`i11_hrestore_of_pathObligations`: the `hrestore` input of the canonical survivor scene
(`i11_survivorScene_full_on_commonPath`, `i11_survivorScene_full_of_labels`) — the restoration
bound with the **event's** activity count `s18EvActCount` — from S17's path obligation applied,
for each label of `Z`, to the code of its window on the base path `Sel(pin(h − F_Z))`.
S17's activity of a label (weight `w_i`, field `h`) is converted to the event's rational activity at
the base field (`evact_of_s17act_weyl`) through the Weyl identities `D_{h−F} = D_h^{v}`,
`E_{h−F} = E_h^{v}` with `v = w_i` on the label's activity region; then
`hrestore_of_pathObligations` with `active` = the event's activity.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

open Classical in
/-- **`hrestore` with the event's activity count from S17's path obligations.** -/
theorem i11_hrestore_of_pathObligations (p : Parameters) (Dr Er : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {α : Type*} [DecidableEq α]
    (h : Distribution p.d) (K : Set (Space p.d)) (f : α → Space p.d → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (P : ℝ → Space p.d) {L : ℝ} (hL : 0 ≤ L) (hPK : MapsTo P (Icc 0 L) K) (Z : Finset α)
    (Fof : Finset α → C(Space p.d, ℝ)) (U : α → Set (Space p.d)) (c : ℝ → ℝ) (R b c1 : ℝ)
    {C Arest inactive q S : ℝ} (hArest : 0 ≤ Arest) (hinact : 0 ≤ inactive) (hq : 0 ≤ q)
    (hS : 0 ≤ S)
    -- the base path of `Z` as the selected minimizer
    (hγ : (Dr h).toExtMetric.IsCurve (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h)) 0 1)
    (hγK : MapsTo (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h)) (Icc 0 1) K)
    (hγ0 : IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) 0 = P 0)
    (hγ1 : IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) 1 = P L)
    (hγlen : (Dr h).toExtMetric.weightedLen (discountWeight f ξ Z)
        (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h)) 0 1 =
      (Dr h).toExtMetric.weightedDistOn (discountWeight f ξ Z) K (P 0, P L))
    (hcomp : ∀ x y, (Er h).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dr h).toExtMetric (x, y))
    -- the labels' windows on the base path and their codes
    (u v : α → ℝ) (hu0 : ∀ i ∈ Z, 0 ≤ u i) (huv : ∀ i ∈ Z, u i < v i) (hv1 : ∀ i ∈ Z, v i ≤ 1)
    (hdisjV : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → Disjoint (Ioo (u i) (v i)) (Ioo (u j) (v j)))
    (code : α → C(unitInterval, Space p.d))
    (hcode : ∀ i ∈ Z, ∀ σ : unitInterval,
      code i σ = IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) (u i + (σ : ℝ) * (v i - u i)))
    (hoff : ∀ i ∈ Z, ∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ Ioo (u i) (v i) →
      f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ) ≤ 0)
    (buffers : α → ℕ → Set (Space p.d)) (hbufK : ∀ i ∈ Z, ∀ k, buffers i k ⊆ K)
    -- S17's path obligation per label (S17's weight `wS i`, threshold `thr i`)
    (wS : α → Space p.d → ℝ) (thr : α → ℝ)
    (hobl : ∀ i ∈ Z, (S17.ActiveInterval (Dr h).toExtMetric (Er h).toExtMetric (wS i) (U i) (thr i)
        c1 (IccExtend zero_le_one (code i)) ∨
      S17.StrictRestoration (Er h).toExtMetric (f i) (buffers i)
        (ENNReal.ofReal (2 * inactive * q * S)) (code i)) ∧
      S17.StrictRestoration (Er h).toExtMetric (f i) (buffers i)
        (ENNReal.ofReal (2 * Arest * q * S)) (code i))
    -- Weyl identities at the base field, weights, thresholds, regularity of the base path there
    (wv : Space p.d → ℝ) (hvD : Continuous (wv ∘ (Dr h).toExtMetric.val))
    (hvE : Continuous (wv ∘ (Er h).toExtMetric.val)) (hvpos : ∀ x, 0 < wv x)
    (hD' : (Dr (addFun h (-Fof Z))).toExtMetric = (Dr h).toExtMetric.weighted wv hvD hvpos)
    (hE' : (Er (addFun h (-Fof Z))).toExtMetric = (Er h).toExtMetric.weighted wv hvE hvpos)
    (hvw : ∀ i ∈ Z, ∀ z ∈ U i, wv z = wS i z)
    (hthr : ∀ i ∈ Z, b * i11RawUnit p c R 0 (addFun h (-Fof Z)) ≤ thr i)
    (hPD : ContinuousOn ((Dr (addFun h (-Fof Z))).toExtMetric.pt ∘
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) h)) (Icc 0 1))
    (hPE : ContinuousOn ((Er (addFun h (-Fof Z))).toExtMetric.pt ∘
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) h)) (Icc 0 1))
    (hDfin : (Dr (addFun h (-Fof Z))).toExtMetric.len
      (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h)) 0 1 ≠ ⊤)
    (hEfin : (Er (addFun h (-Fof Z))).toExtMetric.len
      (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h)) 0 1 ≠ ⊤) :
    (Er h).toExtMetric.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩) ≤
      ENNReal.ofReal C * (Dr h).toExtMetric.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) +
        ENNReal.ofReal (2 * Arest * s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1
            Fof h Z * q * S +
          2 * inactive * ((Z.card : ℝ) -
            s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z) * q * S) := by
  set γ : ℝ → Space p.d := IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) with hγdef
  let evact : α → Prop := fun j => S17.RationalActiveInterval (Dr (addFun h (-Fof Z))).toExtMetric
    (Er (addFun h (-Fof Z))).toExtMetric (fun _ => 1) (U j)
    (b * i11RawUnit p c R 0 (addFun h (-Fof Z))) c1 γ
  have himp : ∀ i ∈ Z, S17.ActiveInterval (Dr h).toExtMetric (Er h).toExtMetric (wS i) (U i)
      (thr i) c1 (IccExtend zero_le_one (code i)) → evact i := by
    intro i hi hact
    exact evact_of_s17act_weyl (Dr h).toExtMetric (Er h).toExtMetric wv (wS i) hvD hvE hvpos
      _ _ hD' hE' (U i) (hvw i hi) (hthr i hi) c1 γ (hu0 i hi) (huv i hi) (hv1 i hi) (code i)
      (hcode i hi) hγ.2 hPD hPE hDfin hEfin hact
  have hpath := hpath_of_activeImplies (Er h).toExtMetric f Z code buffers _ _ _ evact himp hobl
  have h := hrestore_of_pathObligations (Dr h).toExtMetric (Er h).toExtMetric K f hξ P hL hPK Z γ
    hArest hinact hq hS hγ hγK hγ0 hγ1 hγlen hcomp u v huv
    (fun i hi => ⟨hu0 i hi, hv1 i hi⟩) hdisjV code hcode hoff buffers hbufK evact hpath
  exact h

end PositiveQMetric

#print axioms PositiveQMetric.i11_hrestore_of_pathObligations
