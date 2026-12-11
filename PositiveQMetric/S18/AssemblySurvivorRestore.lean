import PositiveQMetric.S18.AssemblyCanonicalRestore
import PositiveQMetric.S18.AssemblyLedgerWindows
import PositiveQMetric.S18.AssemblySurvivorLabelCore

/-!
# The survivor side's restoration bound from windows on the base path

`i11_hrestore_of_pathObligations` (run e) gives the survivor scene's restoration bound for an
output `Z` from S17's path obligation on each label's window code of the base path
`Sel(pin(h − F_Z))`, but it still takes the base path's selector facts, the Weyl identities at the
base field, the metric continuity of the base path in the base-field metrics and the finiteness of
its lengths. `s18_hrestore_of_windows` derives all of these at a realization where both rules
are good (`s18GoodField`), `E ≤ C·D`, the selector chooses constrained geodesics and
`D_h[K](x,y) < ∞`, for bounded continuous profiles. What remains are the windows (disjoint,
`f_i ≤ 0` off its window), the buffers in `K`, S17's weight on the activity region (equal to the
discount weight there), the threshold and S17's path obligation.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- The code of the window `[u, v]` of a curve on `[0,1]`: `σ ↦ γ(u + σ(v − u))`. -/
def s18WindowCode {X : Type*} [TopologicalSpace X] (γ : C(unitInterval, X)) (u v : ℝ) :
    C(unitInterval, X) :=
  ⟨fun σ => IccExtend zero_le_one γ (u + (σ : ℝ) * (v - u)),
    (ContinuousMap.IccExtendCM γ).continuous.comp (by fun_prop)⟩

/-- Weighted distances with weights in `[m, M]` are comparable to a length metric. -/
theorem s18_weighted_le_const {X : Type*} (Dh : ExtMetric X) (hlen : Dh.IsLength) (w : X → ℝ)
    {M : ℝ} (hM : 0 < M) (hwM : ∀ z, w z ≤ M) (a b : X) :
    Dh.weightedDistOn w univ (a, b) ≤ ENNReal.ofReal M * Dh (a, b) := by
  have hc := Dh.weightedDistOn_const univ hM ⟨a, mem_univ _⟩ ⟨b, mem_univ _⟩
  rw [Dh.internal_univ hlen] at hc
  calc Dh.weightedDistOn w univ (a, b) ≤ Dh.weightedDistOn (fun _ => M) univ (a, b) :=
        Dh.weightedDistOn_mono_weight univ (fun z _ => hwM z) _
    _ = ENNReal.ofReal M * Dh (a, b) := hc

theorem s18_const_le_weighted {X : Type*} (Dh : ExtMetric X) (hlen : Dh.IsLength) (w : X → ℝ)
    {m : ℝ} (hm : 0 < m) (hwm : ∀ z, m ≤ w z) (a b : X) :
    ENNReal.ofReal m * Dh (a, b) ≤ Dh.weightedDistOn w univ (a, b) := by
  have hc := Dh.weightedDistOn_const univ hm ⟨a, mem_univ _⟩ ⟨b, mem_univ _⟩
  rw [Dh.internal_univ hlen] at hc
  calc ENNReal.ofReal m * Dh (a, b) = Dh.weightedDistOn (fun _ => m) univ (a, b) := hc.symm
    _ ≤ Dh.weightedDistOn w univ (a, b) := Dh.weightedDistOn_mono_weight univ (fun z _ => hwm z) _

open Classical in
/-- **The survivor restoration bound from windows on the base path**, at a good realization. -/
theorem s18_hrestore_of_windows (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
    (h : Distribution p.d) (hgD : h ∈ s18GoodField p Dr) (hgE : h ∈ s18GoodField p Er)
    {K : Set (Space p.d)} (hK : IsCompact K) (x y : K) (hxy : (x : Space p.d) ≠ y)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y K
        (s18ConstrainedSpeed Dr K x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y K (s18ConstrainedSpeed Dr K x y))
    (hDfin : (Dr h).toExtMetric.internal K (x, y) < ⊤)
    {C : ℝ} (hC : 0 ≤ C)
    (hcomp : ∀ a b, (Er h).toExtMetric (a, b) ≤ ENNReal.ofReal C * (Dr h).toExtMetric (a, b))
    (f : α → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) {fb : ℝ} (hfb : ∀ i z, |f i z| ≤ fb)
    (Z : Finset α) (Fof : Finset α → C(Space p.d, ℝ)) (hFof : ∀ z, Fof Z z = ∑ i ∈ Z, f i z)
    (U : α → Set (Space p.d)) (c : ℝ → ℝ) (R b c1 : ℝ) {Arest inactive q S : ℝ}
    (hArest : 0 ≤ Arest) (hinact : 0 ≤ inactive) (hq : 0 ≤ q) (hS : 0 ≤ S)
    -- the windows on the base path of `Z`
    (u v : α → ℝ) (hu0 : ∀ i ∈ Z, 0 ≤ u i) (huv : ∀ i ∈ Z, u i < v i) (hv1 : ∀ i ∈ Z, v i ≤ 1)
    (hdisjV : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → Disjoint (Ioo (u i) (v i)) (Ioo (u j) (v j)))
    (hoff : ∀ i ∈ Z, ∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ Ioo (u i) (v i) →
      f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ) ≤ 0)
    (buffers : α → ℕ → Set (Space p.d)) (hbufK : ∀ i ∈ Z, ∀ k, buffers i k ⊆ K)
    -- S17's weight and threshold per label, and its path obligation on the window code
    (wS : α → Space p.d → ℝ) (thr : α → ℝ)
    (hvw : ∀ i ∈ Z, ∀ z ∈ U i, discountWeight f p.ξ.1 Z z = wS i z)
    (hthr : ∀ i ∈ Z, b * i11RawUnit p c R 0 (addFun h (-Fof Z)) ≤ thr i)
    (hobl : ∀ i ∈ Z, (S17.ActiveInterval (Dr h).toExtMetric (Er h).toExtMetric (wS i) (U i) (thr i)
        c1 (IccExtend zero_le_one (s18WindowCode (s18BasePath Sel (Fof Z) h) (u i) (v i))) ∨
      S17.StrictRestoration (Er h).toExtMetric (f i) (buffers i)
        (ENNReal.ofReal (2 * inactive * q * S))
        (s18WindowCode (s18BasePath Sel (Fof Z) h) (u i) (v i))) ∧
      S17.StrictRestoration (Er h).toExtMetric (f i) (buffers i)
        (ENNReal.ofReal (2 * Arest * q * S))
        (s18WindowCode (s18BasePath Sel (Fof Z) h) (u i) (v i))) :
    (Er h).toExtMetric.internal K (x, y) ≤
      ENNReal.ofReal C * (Dr h).toExtMetric.weightedDistOn (discountWeight f p.ξ.1 Z) K (x, y) +
        ENNReal.ofReal (2 * Arest * s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1
            Fof h Z * q * S +
          2 * inactive * ((Z.card : ℝ) -
            s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z) * q * S) := by
  set ξ : ℝ := p.ξ.1 with hξdef
  have hξ : 0 ≤ ξ := p.ξ.2.le
  set F := Fof Z with hFdef
  -- the discount weight and its bounds
  have hsum : ∀ z, |∑ i ∈ Z, f i z| ≤ (Z.card : ℝ) * fb := by
    intro z
    calc |∑ i ∈ Z, f i z| ≤ ∑ i ∈ Z, |f i z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Z, fb := Finset.sum_le_sum fun i _ => hfb i z
      _ = (Z.card : ℝ) * fb := by rw [Finset.sum_const, nsmul_eq_mul]
  set m : ℝ := Real.exp (-ξ * ((Z.card : ℝ) * fb)) with hmdef
  set Mw : ℝ := Real.exp (ξ * ((Z.card : ℝ) * fb)) with hMwdef
  have hm : 0 < m := Real.exp_pos _
  have hMw : 0 < Mw := Real.exp_pos _
  have hwm : ∀ z, m ≤ discountWeight f ξ Z z := by
    intro z
    unfold discountWeight
    apply Real.exp_le_exp.mpr
    have := (abs_le.mp (hsum z)).2
    nlinarith
  have hwF : ∀ z, Real.exp (-ξ * F z) = discountWeight f ξ Z z := by
    intro z; unfold discountWeight; rw [hFdef, hFof z]
  have hwmF : ∀ z, m ≤ Real.exp (-ξ * F z) := fun z => (hwm z).trans_eq (hwF z).symm
  have hwMF : ∀ z, Real.exp (-ξ * F z) ≤ Mw := by
    intro z
    rw [hwF z]
    unfold discountWeight
    apply Real.exp_le_exp.mpr
    have := (abs_le.mp (hsum z)).1
    nlinarith
  have hcF : Continuous fun z => ∑ i ∈ Z, f i z := continuous_finsetSum _ fun i _ => hf i
  have hw : Continuous (discountWeight f ξ Z ∘ (Dr h).toExtMetric.val) := by
    unfold discountWeight
    exact (Real.continuous_exp.comp (continuous_const.mul hcF)).comp hgD.2.2
  have hpos : ∀ z, 0 < discountWeight f ξ Z z := fun _ => Real.exp_pos _
  -- the pinned base-field metric
  have hM : (Dr (s18Pin (addFun h (-F)))).toExtMetric =
      ((Dr h).toExtMetric.weighted (discountWeight f ξ Z) hw hpos).scale
        (Real.exp (p.ξ.1 * -(sphereAvg (addFun h (-F)) 1 0))) (Real.exp_pos _) := by
    rw [s18_pinBase_eq p Dr hgD F]
    ext ⟨a, a'⟩
    simp only [ExtMetric.scale_apply, ExtMetric.weighted_apply]
    rw [show (fun z => Real.exp (-p.ξ.1 * F z)) = discountWeight f ξ Z from funext hwF]
  have hfinpin : (Dr (s18Pin (addFun h (-F)))).toExtMetric.internal K (x, y) < ⊤ := by
    rw [s18_pinBase_eq p Dr hgD F, ExtMetric.internal_scale, ExtMetric.internal_weighted]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    calc (Dr h).toExtMetric.weightedDistOn (fun z => Real.exp (-p.ξ.1 * F z)) K (x, y)
        ≤ (Dr h).toExtMetric.weightedDistOn (fun _ => Mw) K (x, y) :=
          (Dr h).toExtMetric.weightedDistOn_mono_weight _ (fun z _ => hwMF z) _
      _ = ENNReal.ofReal Mw * (Dr h).toExtMetric.internal K (x, y) :=
          (Dr h).toExtMetric.weightedDistOn_const _ hMw x y
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDfin
  -- the two endpoints as a path on `[0,1]`
  set P : ℝ → Space p.d := fun τ => if τ ≤ 0 then (x : Space p.d) else y with hPdef
  have hP0 : P 0 = x := by simp [hPdef]
  have hP1 : P 1 = y := by simp [hPdef]
  have hPK : MapsTo P (Icc 0 1) K := by
    intro τ _
    simp only [hPdef]
    split_ifs
    · exact x.2
    · exact y.2
  -- the base path
  obtain ⟨hγ, hγK, hγ0, hγ1, hγlen⟩ := i11_hsel_of_basePath p Dr Sel hK x y hxy hSelRel f Z F h
    hgD.2.1 hw hpos hm hwm (Real.exp_pos _) hM hfinpin P hP0 hP1
  set γ : ℝ → Space p.d := IccExtend zero_le_one (s18BasePath Sel F h) with hγdef
  -- base-field metrics
  set wv : Space p.d → ℝ := fun z => Real.exp (-p.ξ.1 * F z) with hwvdef
  have hvD : Continuous (wv ∘ (Dr h).toExtMetric.val) :=
    (Real.continuous_exp.comp (continuous_const.mul F.continuous)).comp hgD.2.2
  have hvE : Continuous (wv ∘ (Er h).toExtMetric.val) :=
    (Real.continuous_exp.comp (continuous_const.mul F.continuous)).comp hgE.2.2
  have hvpos : ∀ z, 0 < wv z := fun _ => Real.exp_pos _
  have hD' := s18_baseField_eq_weighted p Dr hgD F
  have hE' := s18_baseField_eq_weighted p Er hgE F
  -- comparisons with `D_h`
  have hcmpD : ∀ a a', (Dr (addFun h (-F))).toExtMetric (a, a') ≤
      ENNReal.ofReal Mw * (Dr h).toExtMetric (a, a') := by
    intro a a'
    rw [hD', ExtMetric.weighted_apply]
    exact s18_weighted_le_const _ hgD.2.1 wv hMw hwMF a a'
  have hcmpE : ∀ a a', (Er (addFun h (-F))).toExtMetric (a, a') ≤
      ENNReal.ofReal (Mw * C) * (Dr h).toExtMetric (a, a') := by
    intro a a'
    rw [hE', ExtMetric.weighted_apply]
    calc (Er h).toExtMetric.weightedDistOn wv univ (a, a')
        ≤ ENNReal.ofReal Mw * (Er h).toExtMetric (a, a') :=
          s18_weighted_le_const _ hgE.2.1 wv hMw hwMF a a'
      _ ≤ ENNReal.ofReal Mw * (ENNReal.ofReal C * (Dr h).toExtMetric (a, a')) :=
          mul_le_mul' le_rfl (hcomp a a')
      _ = ENNReal.ofReal (Mw * C) * (Dr h).toExtMetric (a, a') := by
          rw [← mul_assoc, ENNReal.ofReal_mul hMw.le]
  have hPD : ContinuousOn ((Dr (addFun h (-F))).toExtMetric.pt ∘ γ) (Icc 0 1) :=
    s18_continuousOn_pt_of_comparison _ _ hcmpD γ _ hγ.2
  have hPE : ContinuousOn ((Er (addFun h (-F))).toExtMetric.pt ∘ γ) (Icc 0 1) :=
    s18_continuousOn_pt_of_comparison _ _ hcmpE γ _ hγ.2
  -- finiteness of the lengths
  have hWlen : ((Dr h).toExtMetric.weighted (discountWeight f ξ Z) hw hpos).len γ 0 1 =
      (Dr h).toExtMetric.weightedLen (discountWeight f ξ Z) γ 0 1 :=
    (Dr h).toExtMetric.len_weighted _ hw hpos hγ.2
  have hWfin : ((Dr h).toExtMetric.weighted (discountWeight f ξ Z) hw hpos).len γ 0 1 < ⊤ := by
    rw [hWlen]
    have hlen' : (Dr h).toExtMetric.weightedLen (discountWeight f ξ Z) γ 0 1 =
        (Dr h).toExtMetric.weightedDistOn (discountWeight f ξ Z) K (P 0, P 1) := hγlen
    rw [hlen', hP0, hP1]
    calc (Dr h).toExtMetric.weightedDistOn (discountWeight f ξ Z) K (x, y)
        ≤ (Dr h).toExtMetric.weightedDistOn (fun _ => Mw) K (x, y) :=
          (Dr h).toExtMetric.weightedDistOn_mono_weight _
            (fun z _ => (hwF z).symm.trans_le (hwMF z)) _
      _ = ENNReal.ofReal Mw * (Dr h).toExtMetric.internal K (x, y) :=
          (Dr h).toExtMetric.weightedDistOn_const _ hMw x y
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDfin
  have hDlenfin : (Dr h).toExtMetric.len γ 0 1 < ⊤ := by
    have hcmp : ∀ a a', (Dr h).toExtMetric (a, a') ≤ ENNReal.ofReal m⁻¹ *
        ((Dr h).toExtMetric.weighted (discountWeight f ξ Z) hw hpos) (a, a') := by
      intro a a'
      rw [ExtMetric.weighted_apply]
      have h1 := s18_const_le_weighted _ hgD.2.1 (discountWeight f ξ Z) hm hwm a a'
      have h0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
      calc (Dr h).toExtMetric (a, a') = ENNReal.ofReal m⁻¹ * (ENNReal.ofReal m *
            (Dr h).toExtMetric (a, a')) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le), inv_mul_cancel₀ hm.ne',
              ENNReal.ofReal_one, one_mul]
        _ ≤ _ := mul_le_mul' le_rfl h1
    exact (s18_len_le_of_comparison _ _ hcmp γ 0 1).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWfin)
  have hDfin' : (Dr (addFun h (-F))).toExtMetric.len γ 0 1 ≠ ⊤ :=
    ((s18_len_le_of_comparison _ _ hcmpD γ 0 1).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDlenfin)).ne
  have hEfin' : (Er (addFun h (-F))).toExtMetric.len γ 0 1 ≠ ⊤ :=
    ((s18_len_le_of_comparison _ _ hcmpE γ 0 1).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDlenfin)).ne
  have hvw' : ∀ i ∈ Z, ∀ z ∈ U i, wv z = wS i z := by
    intro i hi z hz
    rw [hwvdef]
    simp only
    rw [hwF z]
    exact hvw i hi z hz
  have hres := i11_hrestore_of_pathObligations p Dr Er Sel h K f hξ P zero_le_one hPK Z Fof U c
    R b c1 hArest hinact hq hS hγ hγK hγ0 hγ1 hγlen hcomp u v hu0 huv hv1 hdisjV
    (fun i => s18WindowCode (s18BasePath Sel (Fof Z) h) (u i) (v i)) (fun _ _ _ => rfl) hoff
    buffers hbufK wS thr hobl wv hvD hvE hvpos hD' hE' hvw' hthr hPD hPE hDfin' hEfin'
  have hx : (⟨P 0, hPK (left_mem_Icc.mpr zero_le_one)⟩ : K) = x := Subtype.ext hP0
  have hy : (⟨P 1, hPK (right_mem_Icc.mpr zero_le_one)⟩ : K) = y := Subtype.ext hP1
  rw [hx, hy, hP0, hP1] at hres
  exact hres

end PositiveQMetric

#print axioms PositiveQMetric.s18_hrestore_of_windows
