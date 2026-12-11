import PositiveQMetric.S20.S20AnnularBracket
import PositiveQMetric.S20.S20AnnularSpanCap
import PositiveQMetric.S20.S20I1I2AnnularMeas

/-!
# S20-Annular (3/4): one sample, the fixed data and one fixed-depth contract with annular reads

Copy-and-change (generator `planning/drafts/S20-Annular/mksampleA.py`) of
`s20ch_sample_contract` (`S20/S20ChainSample.lean:264–417`): the same fixed geometry, menu, tree
and baseline; the fixed data are `S20FixedDataA` (`S20AnnularBracket.lean`), whose extra
memberships are checked here — the tree `T ⊆ H = {3/2 < r < 29/10}` and the attachment band
`{13/5 < r < 14/5}` lie in `Wi = s20i2Wi d = {1/2 < r < 4}`, and so does the path buffer
`U = {1 < r < 15/4}` (`s20i2_U_sub_Wi`). The sample carries the quantiles `S20LocalQuantilesRA`
with the span cap's tested shortcut read in `Wi`; the output is S20-I1I2's annular contract
`S20I2ContractA … (s20chU d) (s20W d) (s20i2Wi d) cA b (ε/2)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

variable {d : ℕ}


/-- **SV-20.14–SV-20.20 at one sample.** On a sample carrying SV-20.15's quantiles for the five
fixed crossing pairs and the thin-shell span cap (`S20LocalQuantilesRA`), SV-20.14's inputs
(local intrinsic rational density and bounded-path germ access of `E`), the protected-tree
property of Proposition 13.40 at mark constant `c₀ < c_A`, and `E ≤ C·D`: the fixed data
`S20FixedDataA` are built with the deterministic baseline `w₀` and `exists_fixed_depth_contractA`
gives a pure profile supported in `O = {3/2 < r < 29/10}`, with discount below `w₀`, a positive
threshold and the annular contract `S20I2ContractA` in `U = {1 < r < 15/4}`, `W = {r < 4}`, with the
shortcut and the restoration read in `Wi = {1/2 < r < 4}`, ratio `c_A` and budget `ε/2`. -/
theorem s20cha_sample_contract (hd : 3 ≤ d) (E D : LSCMetric (Space d)) (C : ℝ≥0)
    (hEC : ∀ x y, E.toExtMetric (x, y) ≤ C * D.toExtMetric (x, y))
    (hdens : LocalIntrinsicRationalDensityInput E.toExtMetric)
    (hgerm : BoundedPathGermAccessInput E.toExtMetric)
    {c₀ : ℝ} (htree : S20chTreeProp E.toExtMetric D.toExtMetric c₀)
    {shells ends : Set (Space d)}
    (hsh : shells ⊆ {x | 29 / 10 ≤ s20Rad x ∧ s20Rad x < 15 / 4})
    (hends : ends ⊆ {x | 16 / 5 ≤ s20Rad x ∧ s20Rad x < 15 / 4})
    {a₀ : ℝ} (ha₀ : 0 < a₀) {w₀ : Space d → ℝ} {G : Set (Space d)}
    (hw₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w₀) (hG : IsCompact G) (hGU : G ⊆ s20chUann d)
    (hw₀b : ∀ x, a₀ ≤ w₀ x ∧ w₀ x ≤ 1) (hw₀out : ∀ x ∉ G, w₀ x = 1)
    {lower : Fin 5 → ℝ} (hlow : ∀ i, 0 < lower i) {csh A : ℝ}
    (hq : S20LocalQuantilesRA E.toExtMetric D.toExtMetric (s20chIn d) (s20chOut d) lower
      (s20chColl d) (s20W d) (s20i2Wi d) shells ends csh A)
    {ξ cA ε : ℝ} (hξ : 0 < ξ) (hcA : 0 < cA) (hcsh : csh ≤ cA) (hc₀ : c₀ < cA) (hε : 0 < ε) :
    ∃ (f : S20.PureProfile (s20chO d)) (b : ℝ), 0 < b ∧ (∀ x, S20.discount ξ f.1 x ≤ w₀ x) ∧
      S20I2ContractA E.toExtMetric D.toExtMetric (S20.discount ξ f.1) f.1
        (s20chU d) (s20W d) (s20i2Wi d) cA b (ε / 2) := by
  classical
  -- the menu (SV-20.14)
  set M : ℝ := (C : ℝ) * (A / a₀) with hMdef
  set η₀ : ℝ := cA * (a₀ * lower 0) / 4 with hη₀def
  have hη₀ : 0 < η₀ := by have := hlow 0; positivity
  obtain ⟨menu, hmfin, hmband, hmns, hmenu⟩ := s20_exists_menu_field E hdens hgerm M hη₀
    (r₀ := 53 / 20) (r₁ := 11 / 4) (by norm_num) (by norm_num) (by norm_num)
  -- the protected tree through the menu (SV-20.10)
  obtain ⟨T, hmT, hTc, hTH, ⟨LT, hLT0, hLT⟩, hTns, MT, hLuc, hRuc, hLvc, hRvc, hLuRu, hLvRv,
      hvLu, huv, hnearU, hnearV, hLuRuT, hLvRvT⟩ :=
    s20ch_treeData (by omega) htree hmfin hmband hmns (show 0 < ε / 4 by positivity)
  -- the baseline fields (SV-20.15)
  have hGUann : ∀ x ∈ G, 8 / 5 < s20Rad x ∧ s20Rad x < 12 / 5 := fun x hx => hGU hx
  have hshG : Disjoint shells G := Set.disjoint_left.mpr fun x hx hxG => by
    have h1 := (hsh hx).1
    have h2 := (hGUann x hxG).2
    linarith
  obtain ⟨hw₀supp, hw₀sh⟩ := s20_baseline_fields hG.isClosed hw₀out hshG
  have hHrad : ∀ x ∈ s20chH d, 3 / 2 < s20Rad x ∧ s20Rad x < 29 / 10 :=
    fun x hx => s20ch_mem_H_iff.mp hx
  let F : S20FixedDataA d :=
    { E := E.toExtMetric
      D := D.toExtMetric
      C := C
      hEC := hEC
      U := s20chU d
      T := T
      H := s20chH d
      band := attachmentBand d
      G := G
      menu := menu
      shells := shells
      ends := ends
      t₁ := 3 / 2
      t₂ := 29 / 10
      ρc := 3
      ρe := 16 / 5
      e₁ := 17 / 5
      e₂ := 18 / 5
      r₀ := 53 / 20
      r₁ := 11 / 4
      g₁ := 5 / 2
      i₁ := 6 / 5
      i₂ := 7 / 5
      a₀ := a₀
      agap := lower 0
      acoll := lower 1
      aout := lower 2
      ain := lower 3
      A := A
      M := M
      η₀ := η₀
      LT := LT
      csh := csh
      w₀ := w₀
      hGc := hG
      hGann := fun x hx => ⟨by linarith [(hGUann x hx).1], by linarith [(hGUann x hx).2]⟩
      hH := fun x hx => hHrad x hx
      hHo := s20ch_isOpen_H
      hTc := hTc
      hTH := hTH
      hns := hTns
      hbandU := fun x hx => by
        change (13 : ℝ) / 5 < s20Rad x ∧ s20Rad x < (14 : ℝ) / 5 at hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      hendsU := fun x hx => ⟨by linarith [(hends hx).1], (hends hx).2⟩
      hT := fun x hx => by
        change 1 / 2 < s20Rad x ∧ s20Rad x < 4
        exact ⟨by linarith [(hHrad x (hTH hx)).1], by linarith [(hHrad x (hTH hx)).2]⟩
      hband := fun x h1 h2 => by
        change (13 : ℝ) / 5 < s20Rad x ∧ s20Rad x < (14 : ℝ) / 5
        exact ⟨by linarith, by linarith⟩
      hbandW := fun x hx => by
        change (13 : ℝ) / 5 < s20Rad x ∧ s20Rad x < (14 : ℝ) / 5 at hx
        change 1 / 2 < s20Rad x ∧ s20Rad x < 4
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      hUWi := s20i2_U_sub_Wi d
      hGr := fun x hx => by
        change s20Rad x ≤ 5 / 2
        linarith [(hGUann x hx).2]
      hU := fun x h1 h2 => ⟨by linarith, by linarith⟩
      hends := fun x hx => (hends hx).1
      hr := by norm_num
      ht₁₂ := by norm_num
      hi := by norm_num
      ha₀ := ha₀
      hw₀ := hw₀
      hw₀supp := hw₀supp
      hw₀b := hw₀b
      hw₀sh := hw₀sh
      hshH := Set.disjoint_left.mpr fun x hx hxH => by
        have h1 := (hsh hx).1
        have h2 := (hHrad x hxH).2
        linarith
      hshU := fun x hx => ⟨by linarith [(hsh hx).1], (hsh hx).2⟩
      hgap := fun x y hx hy => hq.crossing 0 x hx y hy
      hcoll := fun x y hx hy => hq.crossing 1 x hx y hy
      hout := fun x y hx hy => hq.crossing 2 x hx y hy
      hin := fun x y hx hy => hq.crossing 3 x hx y hy
      hspan := hq.spanCap
      hmenuT := hmT
      hmenu := hmenu
      hroutes := hLT }
  -- the remaining hypotheses of the depth assembly
  have hO : F.G ∪ F.H ⊆ s20chO d := by
    rw [← s20ch_H_eq_O]
    exact union_subset (hGU.trans s20ch_Uann_sub_H) le_rfl
  have hDlsc : LowerSemicontinuous (fun p : Space d × Space d => F.D p) := D.2.2
  have hbarrier : ∀ δ > 0, ∃ b > 0, ∀ x y, x ∈ F.U → y ∈ F.U →
      F.E (x, y) < ENNReal.ofReal b → dist x y < δ := by
    intro δ hδ
    obtain ⟨b, hb, hbar⟩ := E.compact_metric_controls_ambient (s20_isCompact_radLe (d := d) 4) hδ
    refine ⟨b, hb, fun x y hx hy hxy => hbar x ?_ y ?_ hxy⟩
    · change s20Rad x ≤ 4
      linarith [hx.2]
    · change s20Rad y ≤ 4
      linarith [hy.2]
  obtain ⟨amin, hamin, haR⟩ := (haveI := MT.fin; s20_exists_pos_lower MT.aR MT.aR_pos)
  have hcA0 : 0 < cA * (a₀ * lower 0) := by have := hlow 0; positivity
  obtain ⟨lam, f, -, -, hdisc, -, hthr, hcon⟩ := exists_fixed_depth_contractA F
    (germAccessInput_of_boundedPathGermAccess _ hgerm) hξ hO hDlsc MT hLuc hRuc hLvc hRvc
    hLuRu hLvRv hLuRuT hLvRvT hvLu huv hnearU hnearV hbarrier (s20i2_U_sub_Wi d)
    (cA := cA) (T₀ := (LT + 1) / cA) (ε := ε / 2) (amin := amin) le_rfl hη₀.le hLT0 hcA hcsh
    (by positivity) (hlow 0) (hlow 1) (hlow 2) (hlow 3) hamin hc₀
    (by change 2 * η₀ < cA * (a₀ * lower 0); rw [hη₀def]; linarith)
    (by change LT < cA * ((LT + 1) / cA); rw [mul_div_cancel₀ _ hcA.ne']; linarith)
    (by linarith) haR
  exact ⟨f, _, hthr, fun x => (hdisc x).2, hcon⟩

end PositiveQMetric

#print axioms PositiveQMetric.s20cha_sample_contract
