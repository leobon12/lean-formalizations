import PositiveQMetric.S20.FixedChoices
import PositiveQMetric.S20.DepthGates
import PositiveQMetric.S20.DiscountWeight

/-!
# SV-20.16 assembled: the depth family and one fixed-depth contract

SV-20.16 (Proposition 13.42, paper pp. 92–93, text lines 4859–4896) together with
SV-20.17–SV-20.20 (proof of Proposition 13.42, paper pp. 93–94, text lines 4895–4944).

The **fixed data** `S20FixedData` collects everything chosen before the depth: the
metrics, the annular path buffer `U`, the protected tree `T` and an open region `H ⊇ T`
inside the tree annulus, the baseline weight `w₀` with its carrier `G` (SV-20.15), the
attachment band and finite menu (SV-20.14), the crossing quantiles and the span cap
(SV-20.15), and the tree routes (SV-20.10).

At each depth `n` we put `λ_n = s20Depth a₀ n` (so `λ_n → 0⁺`, `λ_n < a₀`), `η_n = λ_n²`
and the gate cap `B_n = max (C·A/λ_n) (C·T₀)`. The proved steps then supply:

* the tube `N_n` and the entry and cut gates at accuracy `η_n` and cap `B_n`
  (`s20_exists_depth_gates`, SV-20.11/SV-20.16), the cut gates confined to the
  depth-independent cut neighbourhoods of `s20_exists_fixed_choices` (SV-20.19);
* the literal pure discount `w_n = (1-χ_n) w₀ + χ_n λ_n = exp(-ξ f_n)`
  (`exists_discount_weight`, SV-20.16).

`S20FixedData.toBracket` packs these into the bracketing data `S20BracketData` of
SV-20.17, and `exists_depth_uniform_restoration` (SV-20.20) selects one fixed depth. The
result, `exists_fixed_depth_contract`, is the per-sample body of
`S20.FixedDepthChronologicalInput` (SV-20.20, B_Inputs): a pure profile `f` supported in
`G ∪ H`, its literal discount `exp(-ξ f)`, a positive threshold `b`, and the universal
chronological contract `LocalChronologicalContract` in the annular buffer `U` with
canonical connections in `W = {r < 4}`.

The tree-side hypotheses are those produced for SV-20.10 (compact branches meeting
exactly at the cut and covering `T`, the near property of `dT`, the mark lower bound).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory
open LQGMetric.MetricGeometry
open scoped ENNReal NNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

/-- The depth-independent data of SV-20.16–SV-20.20 at one sample. -/
structure S20FixedData (d : ℕ) where
  E : ExtMetric (Space d)
  D : ExtMetric (Space d)
  C : ℝ≥0
  hEC : ∀ x y, E (x, y) ≤ C * D (x, y)
  /-- annular path buffer, tree, open region around the tree, attachment band, baseline
  carrier, menu, span-cap shells and ends -/
  U : Set (Space d)
  T : Set (Space d)
  H : Set (Space d)
  band : Set (Space d)
  G : Set (Space d)
  menu : Set (Space d)
  shells : Set (Space d)
  ends : Set (Space d)
  /-- radii -/
  t₁ : ℝ
  t₂ : ℝ
  ρc : ℝ
  ρe : ℝ
  e₁ : ℝ
  e₂ : ℝ
  r₀ : ℝ
  r₁ : ℝ
  g₁ : ℝ
  i₁ : ℝ
  i₂ : ℝ
  /-- constants -/
  a₀ : ℝ
  agap : ℝ
  acoll : ℝ
  aout : ℝ
  ain : ℝ
  A : ℝ
  M : ℝ
  η₀ : ℝ
  LT : ℝ
  csh : ℝ
  /-- the baseline weight (SV-20.15) -/
  w₀ : Space d → ℝ
  -- geometry
  hGc : IsCompact G
  hGann : G ⊆ {x | t₁ < s20Rad x ∧ s20Rad x < t₂}
  hH : H ⊆ {x | t₁ < s20Rad x ∧ s20Rad x < t₂}
  hHo : IsOpen H
  hTc : IsCompact T
  hTH : T ⊆ H
  hns : ∀ x ∈ T, E.Nonsingular x
  hbandU : band ⊆ U
  hendsU : ends ⊆ U
  hT : T ⊆ {x | s20Rad x < 4}
  hband : ∀ x, r₀ ≤ s20Rad x → s20Rad x ≤ r₁ → x ∈ band
  hbandW : band ⊆ {x | s20Rad x < 4}
  hGr : G ⊆ {x | s20Rad x ≤ g₁}
  hU : ∀ x, i₁ ≤ s20Rad x → s20Rad x ≤ e₂ → x ∈ U
  hends : ends ⊆ {x | ρe ≤ s20Rad x}
  hr : t₁ ≤ g₁ ∧ g₁ < r₀ ∧ r₀ < r₁ ∧ r₁ ≤ ρc ∧ t₂ ≤ ρc ∧ ρc < ρe ∧ ρe ≤ e₂ ∧ t₂ ≤ e₁ ∧
    e₁ < e₂ ∧ e₂ < 4
  ht₁₂ : t₁ < t₂
  hi : i₁ < i₂ ∧ i₂ ≤ t₁
  -- baseline weight
  ha₀ : 0 < a₀
  hw₀ : ContDiff ℝ (⊤ : ℕ∞) w₀
  hw₀supp : tsupport (fun x => w₀ x - 1) ⊆ G
  hw₀b : ∀ x, a₀ ≤ w₀ x ∧ w₀ x ≤ 1
  hw₀sh : ∀ x ∈ shells, w₀ x = 1
  hshH : Disjoint shells H
  hshU : shells ⊆ U
  -- crossings (SV-20.15)
  hgap : ∀ x y, s20Rad x = r₀ → s20Rad y = g₁ → ENNReal.ofReal agap ≤ D (x, y)
  hcoll : ∀ x y, s20Rad x = ρe → s20Rad y = ρc → ENNReal.ofReal acoll ≤ D (x, y)
  hout : ∀ x y, s20Rad x = e₁ → s20Rad y = e₂ → ENNReal.ofReal aout ≤ D (x, y)
  hin : ∀ x y, s20Rad x = i₂ → s20Rad y = i₁ → ENNReal.ofReal ain ≤ D (x, y)
  -- the span cap (SV-20.15)
  hspan : ∀ (P : ℝ → Space d) (μ : Measure ℝ),
      ContinuousOn P (Icc (0 : ℝ) 1) → IsFiniteMeasure μ → NullSingletonClass μ →
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → MapsTo P (Icc a b) shells →
        D.len P a b ≤ μ (Icc a b)) →
      ∀ b ∈ Ioc (0 : ℝ) 1,
        (¬ ∃ a t : ℝ, 0 ≤ a ∧ a < t ∧ t ≤ 1 ∧ P a ∈ ends ∧ P t ∈ ends ∧
            (∃ u ∈ Icc a t, P u ∈ {x | s20Rad x ≤ ρc}) ∧
            ∃ ha : P a ∈ s20W d, ∃ ht : P t ∈ s20W d,
            ENNReal.ofReal b ≤ μ (Icc a t) ∧
            E.internal (s20W d) (⟨P a, ha⟩, ⟨P t, ht⟩) <
              ENNReal.ofReal csh * μ (Icc a t)) →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → P s ∈ {x | s20Rad x ≤ ρc} →
          P t ∈ {x | s20Rad x ≤ ρc} → μ (Icc s t) ≤ ENNReal.ofReal A
  -- the menu (SV-20.14)
  hmenuT : menu ⊆ T
  hmenu : ∀ (Q : ℝ → Space d) (a b : ℝ), E.IsCurve Q a b → MapsTo Q (Icc a b) band →
      E.len Q a b ≤ ENNReal.ofReal M →
      (∃ s ∈ Icc a b, ∃ t ∈ Icc a b, s20Rad (Q s) = r₀ ∧ s20Rad (Q t) = r₁) →
      ∃ u ∈ Icc a b, ∃ q ∈ menu, ∃ hu : Q u ∈ band, ∃ hq : q ∈ band,
        E.internal band (⟨Q u, hu⟩, ⟨q, hq⟩) < ENNReal.ofReal η₀
  -- tree routes (SV-20.10)
  hroutes : S16CarrierRoutes E T (ENNReal.ofReal LT)

namespace S20FixedData

variable {d : ℕ} (F : S20FixedData d)

/-- The bracketing data of SV-20.17 at one depth, from the fixed data and the depth
choices (tube, gate buffer, weight, profile, `λ`, `η`, gate cap). -/
def toBracket (N Buf : Set (Space d)) (w f : Space d → ℝ) (lam η B : ℝ)
    (hNH : closure N ⊆ F.H) (hBufH : Buf ⊆ F.H) (hlam : 0 < lam)
    (hw_lo : ∀ x, lam ≤ w x) (hw_w₀ : ∀ x, w x ≤ F.w₀ x) (hwT : ∀ x ∈ F.T, w x ≤ lam)
    (hwN : EqOn w F.w₀ Nᶜ) (hfs : ∀ x, 0 < f x → x ∈ F.G ∪ closure N)
    (hgate : ∀ (Q : ℝ → Space d) (a e : ℝ), F.E.IsCurve Q a e → ContinuousOn Q (Icc a e) →
      F.E.len Q a e ≤ ENNReal.ofReal B → Q a ∉ Buf → Q e ∈ closure N →
      ∃ k ∈ F.T, ∃ t ∈ Icc a e, ∃ hQt : Q t ∈ F.H, ∃ hk : k ∈ F.H,
        F.E.internal F.H (⟨Q t, hQt⟩, ⟨k, hk⟩) < ENNReal.ofReal η) :
    S20BracketData d where
  E := F.E
  D := F.D
  C := F.C
  hEC := F.hEC
  U := F.U
  w := w
  f := f
  T := F.T
  N := N
  H := F.H
  Buf := Buf
  band := F.band
  G := F.G
  menu := F.menu
  shells := F.shells
  ends := F.ends
  t₁ := F.t₁
  t₂ := F.t₂
  ρc := F.ρc
  ρe := F.ρe
  e₁ := F.e₁
  e₂ := F.e₂
  r₀ := F.r₀
  r₁ := F.r₁
  g₁ := F.g₁
  i₁ := F.i₁
  i₂ := F.i₂
  lam := lam
  a₀ := F.a₀
  agap := F.agap
  acoll := F.acoll
  aout := F.aout
  ain := F.ain
  A := F.A
  M := F.M
  B := B
  η₀ := F.η₀
  η := η
  LT := F.LT
  csh := F.csh
  hG := F.hGc.isClosed
  hZ := union_subset F.hGann (hNH.trans F.hH)
  hBuf := hBufH.trans F.hH
  hH := F.hH
  hbandU := F.hbandU
  hendsU := F.hendsU
  hT := F.hT
  hband := F.hband
  hbandW := F.hbandW
  hGr := F.hGr
  hU := F.hU
  hends := F.hends
  hr := F.hr
  ht₁₂ := F.ht₁₂
  hi := F.hi
  hlam := hlam
  ha₀ := F.ha₀
  hw_lo := hw_lo
  hw_hi := fun x => (hw_w₀ x).trans (F.hw₀b x).2
  hwT := hwT
  hw_off := fun x hx => by
    rw [hwN (fun h => hx (subset_closure h))]
    exact (F.hw₀b x).1
  hw_sh := fun x hx => by
    rw [hwN (fun h => Set.disjoint_left.mp F.hshH hx (hNH (subset_closure h)))]
    exact F.hw₀sh x hx
  hshU := F.hshU
  hf := hfs
  hgap := F.hgap
  hcoll := F.hcoll
  hout := F.hout
  hin := F.hin
  hspan := F.hspan
  hmenuT := F.hmenuT
  hmenu := F.hmenu
  hgate := hgate
  hroutes := F.hroutes

end S20FixedData

/-- The threshold `s20Threshold` is positive for positive constants. -/
theorem s20Threshold_pos {a₀ agap acoll aout T₀ amin lam : ℝ} (ha₀ : 0 < a₀)
    (hagap : 0 < agap) (hacoll : 0 < acoll) (haout : 0 < aout) (hT₀ : 0 < T₀)
    (hamin : 0 < amin) (hlam : 0 < lam) :
    0 < s20Threshold a₀ agap acoll aout T₀ amin lam := by
  unfold s20Threshold
  have : 0 < min (min (min 1 (a₀ * agap)) (min (a₀ * acoll) (a₀ * aout)))
      (min (T₀ * lam) (lam * amin)) := by
    simp only [lt_min_iff]
    refine ⟨⟨⟨one_pos, by positivity⟩, by positivity, by positivity⟩, by positivity,
      by positivity⟩
  positivity

/-- **SV-20.16–SV-20.20 assembled.** From the fixed data, the marked protected tree with
its branch decomposition at the cuts, and the fixed numerical choices, some depth
`λ = s20Depth a₀ n < a₀` gives a pure profile `f` (smooth, nonnegative, compactly
supported in `G ∪ H ⊆ O`) whose literal discount `exp(-ξ f)` equals `λ` on the tree and
`w₀` off the tube, together with a positive threshold `b`, satisfying the universal
chronological contract of SV-20.20 at ratio `c_A` and inactive budget `ε`. -/
theorem exists_fixed_depth_contract {d : ℕ} (F : S20FixedData d)
    (haccess : GermAccessInput F.E) {ξ : ℝ} (hξ : 0 < ξ) {O : Set (Space d)}
    (hO : F.G ∪ F.H ⊆ O)
    (hDlscF : LowerSemicontinuous (fun p : Space d × Space d => F.D p))
    {c₀ δtree : ℝ} (MT : S20MarkedTree F.E F.D F.U F.T c₀ δtree)
    (hLuc : ∀ i, IsCompact (MT.Lu i)) (hRuc : ∀ i, IsCompact (MT.Ru i))
    (hLvc : ∀ i, IsCompact (MT.Lv i)) (hRvc : ∀ i, IsCompact (MT.Rv i))
    (hLuRu : ∀ i, MT.Lu i ∩ MT.Ru i = {MT.u i}) (hLvRv : ∀ i, MT.Lv i ∩ MT.Rv i = {MT.v i})
    (hLuRuT : ∀ i, MT.Lu i ∪ MT.Ru i = F.T) (hLvRvT : ∀ i, MT.Lv i ∪ MT.Rv i = F.T)
    (hvLu : ∀ i, MT.v i ∉ MT.Lu i) (huv_ne : ∀ i, MT.u i ≠ MT.v i)
    (hnearU : ∀ i ε, 0 < ε → ∃ θ > 0, ∀ x ∈ F.T, x ∈ obox (MT.u i) θ → MT.dT x (MT.u i) < ε)
    (hnearV : ∀ i ε, 0 < ε → ∃ θ > 0, ∀ x ∈ F.T, x ∈ obox (MT.v i) θ → MT.dT x (MT.v i) < ε)
    (hbarrier : ∀ δ > 0, ∃ b > 0, ∀ x y, x ∈ F.U → y ∈ F.U →
      F.E (x, y) < ENNReal.ofReal b → dist x y < δ)
    (hUW : F.U ⊆ s20W d)
    {cA T₀ ε amin : ℝ}
    (hM : (F.C : ℝ) * (F.A / F.a₀) ≤ F.M) (hη₀ : 0 ≤ F.η₀) (hLT : 0 ≤ F.LT) (hcA : 0 < cA)
    (hcsh : F.csh ≤ cA) (hT₀ : 0 < T₀) (hagap : 0 < F.agap) (hacoll : 0 < F.acoll)
    (haout : 0 < F.aout) (hain : 0 < F.ain) (hamin : 0 < amin) (hc₀ : c₀ < cA)
    (hcore0 : 2 * F.η₀ < cA * (F.a₀ * F.agap)) (hlong0 : F.LT < cA * T₀)
    (hrest0 : δtree < ε) (haR : ∀ i, amin ≤ MT.aR i) :
    ∃ (lam : ℝ) (f : S20.PureProfile O), 0 < lam ∧ lam < F.a₀ ∧
      (∀ x, lam ≤ S20.discount ξ f.1 x ∧ S20.discount ξ f.1 x ≤ F.w₀ x) ∧
      EqOn (S20.discount ξ f.1) (fun _ => lam) F.T ∧
      0 < s20Threshold F.a₀ F.agap F.acoll F.aout T₀ amin lam ∧
      S20.LocalChronologicalContract F.E F.D (S20.discount ξ f.1) f.1 F.U (s20W d) cA
        (s20Threshold F.a₀ F.agap F.acoll F.aout T₀ amin lam) ε := by
  classical
  have := MT.fin
  -- the fixed choices (before the depth)
  obtain ⟨εN, εT, δsm, δbig, bar, ζ, Fu, Fv, hεN, hεT, hζ, hδsm, hδbig, hbar0, hratio0,
      hθu, hθv, hbar, hζK, hDlsc, hδu, hδv, huv, hLu_v, hv_u, hnear_u, hnear_v, hboxu,
      hboxv⟩ :=
    s20_exists_fixed_choices hDlscF MT hLuc hRuc hLvc hRvc (fun i => (hLuRu i).subset)
      (fun i => (hLvRv i).subset) hvLu huv_ne hnearU hnearV hbarrier
      (gap := (cA - c₀) * amin) (mul_pos (sub_pos.mpr hc₀) hamin)
  -- the depth parameters
  set lam : ℕ → ℝ := s20Depth F.a₀ with hlamdef
  have hlam0 : ∀ n, 0 < lam n := s20Depth_pos F.ha₀
  set B : ℕ → ℝ := fun n => max ((F.C : ℝ) * (F.A / lam n)) ((F.C : ℝ) * T₀) with hBdef
  -- the cut family
  let cuts : MT.ι ⊕ MT.ι → Space d := Sum.elim MT.u MT.v
  let left : MT.ι ⊕ MT.ι → Set (Space d) := Sum.elim MT.Lu MT.Lv
  let right : MT.ι ⊕ MT.ι → Set (Space d) := Sum.elim MT.Ru MT.Rv
  let NL : MT.ι ⊕ MT.ι → Set (Space d) := Sum.elim (fun i => (Fu i).NL) (fun i => (Fv i).NL)
  let NR : MT.ι ⊕ MT.ι → Set (Space d) := Sum.elim (fun i => (Fu i).NR) (fun i => (Fv i).NR)
  let θ : MT.ι ⊕ MT.ι → ℝ := Sum.elim (fun i => (Fu i).θ) (fun i => (Fv i).θ)
  -- the depth gates at every depth
  have hgates := fun n => s20_exists_depth_gates F.E haccess F.hTc F.hHo F.hTH F.hns
    cuts left right NL NR θ
    (by rintro (i | i); exacts [hLuc i, hLvc i]) (by rintro (i | i); exacts [hRuc i, hRvc i])
    (by rintro (i | i); exacts [hLuRu i, hLvRv i])
    (by rintro (i | i); exacts [hLuRuT i, hLvRvT i])
    (by rintro (i | i); exacts [(Fu i).NL_open, (Fv i).NL_open])
    (by rintro (i | i); exacts [(Fu i).NR_open, (Fv i).NR_open])
    (by rintro (i | i); exacts [(Fu i).left_sub, (Fv i).left_sub])
    (by rintro (i | i); exacts [(Fu i).right_sub, (Fv i).right_sub])
    (by rintro (i | i); exacts [hθu i, hθv i])
    (B n) (lam n ^ 2) (by have := hlam0 n; positivity)
  choose N Buf hNo hTN hNc hNH hBufH hgate hcut using hgates
  -- the discount weights at every depth
  have hweights := fun n => exists_discount_weight F.hTc (hNo n) (hTN n) (hNc n) F.hGc
    F.w₀ F.hw₀ F.hw₀supp F.ha₀ (hlam0 n) (s20Depth_lt F.ha₀ n).le hξ F.hw₀b
  choose w f hw hwb hwT hwN hfdef hf hfc hfs hf0 hexp using hweights
  -- the depth family
  let K : ℕ → S20BracketData d := fun n => F.toBracket (N n) (Buf n) (w n) (f n) (lam n)
    (lam n ^ 2) (B n) (hNH n) (hBufH n) (hlam0 n) (fun x => (hwb n x).1)
    (fun x => (hwb n x).2) (fun x hx => (hwT n hx).le) (hwN n)
    (fun x hx => hfs n (subset_tsupport _ (ne_of_gt hx)))
    (hgate n)
  have hK : ∀ n, K n = F.toBracket (N n) (Buf n) (w n) (f n) (lam n)
    (lam n ^ 2) (B n) (hNH n) (hBufH n) (hlam0 n) (fun x => (hwb n x).1)
    (fun x => (hwb n x).2) (fun x hx => (hwT n hx).le) (hwN n)
    (fun x hx => hfs n (subset_tsupport _ (ne_of_gt hx))) (hgate n) := fun n => rfl
  let gu : ∀ n i, S20CutGate (K n).E (MT.u i) (MT.Lu i) (MT.Ru i)
      (closure (K n).N) (K n).H (Fu i).NL (Fu i).NR (K n).B (K n).η (Fu i).θ :=
    fun n i => (hcut n (Sum.inl i)).some
  let gv : ∀ n i, S20CutGate (K n).E (MT.v i) (MT.Lv i) (MT.Rv i)
      (closure (K n).N) (K n).H (Fv i).NL (Fv i).NR (K n).B (K n).η (Fv i).θ :=
    fun n i => (hcut n (Sum.inr i)).some
  obtain ⟨n, hn⟩ := exists_depth_uniform_restoration K (E := F.E) (D := F.D) (U := F.U)
    (T := F.T) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) MT Fu Fv gu gv
    hlam0 (s20Depth_tendsto_zero F.a₀) (C := (F.C : ℝ)) (A := F.A) (a₀ := F.a₀)
    (η₀ := F.η₀) (LT := F.LT) (csh := F.csh) (agap := F.agap) (acoll := F.acoll)
    (aout := F.aout) (ain := F.ain) (M := F.M) (T₀ := T₀)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun n => ⟨le_max_left _ _, le_max_right _ _⟩)
    hM hη₀ hLT hcA hcsh hT₀ hagap hacoll haout hain hamin hεN hεT hζ hδsm hδbig hc₀.le
    hcore0 hlong0 hbar0 hratio0 hrest0 haR hUW hbar hζK hDlsc hδu hδv huv hLu_v hv_u
    hnear_u hnear_v hboxu hboxv
  have hdisc : S20.discount ξ (f n) = w n := funext fun x => hexp n x
  let fp : S20.PureProfile O :=
    ⟨f n, ⟨hf n, hfc n, (hfs n).trans (union_subset_union_right _ (hNH n) |>.trans hO)⟩,
      hf0 n⟩
  refine ⟨lam n, fp, hlam0 n, s20Depth_lt F.ha₀ n, ?_, ?_,
    s20Threshold_pos F.ha₀ hagap hacoll haout hT₀ hamin (hlam0 n), ?_⟩
  · intro x
    change lam n ≤ S20.discount ξ (f n) x ∧ S20.discount ξ (f n) x ≤ F.w₀ x
    rw [hdisc]
    exact hwb n x
  · intro x hx
    change S20.discount ξ (f n) x = lam n
    rw [hdisc]
    exact hwT n hx
  · change S20.LocalChronologicalContract F.E F.D (S20.discount ξ (f n)) (f n) F.U (s20W d)
      cA (s20Threshold F.a₀ F.agap F.acoll F.aout T₀ amin (lam n)) ε
    rw [hdisc]
    exact hn

#print axioms exists_fixed_depth_contract

end PositiveQMetric
