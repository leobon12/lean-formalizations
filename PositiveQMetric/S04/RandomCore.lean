import PositiveQMetric.S03.RoutingBounds
import PositiveQMetric.S03.Inputs
import PositiveQMetric.Field.LFPP
import PositiveQMetric.S03.CoarseCost
import PositiveQMetric.S03.MeshSkeleton
import PositiveQMetric.S03.SourceLabels
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# SV-04.14: measurable good-depth selection and unconditional integration

Paper §4.2, text lines 1164–1170. These are local probability helpers for
the random-core argument. They construct the first acceptable depth from
measurable mesh events and establish the weighted Cauchy–Schwarz bound.
They do not assert the geometric starting core exists; that construction
requires the actual routing statements of Lemma 3.2/Proposition 3.3.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PositiveQMetric

open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox mem_obox_self)
open HigherDimLQGMetric.DGZ

/-- The macroscopic starting-core route in a buffered region. Unlike the
microscopic initial route of Proposition 3.3, the endpoints can be far apart.
A bounded working region supplies the actual finite containing-box count.
The `JoinedIn` premise is precisely the prescribed buffered source route. -/
theorem macroscopic_good_core_route {d : ℕ} (hd : 3 ≤ d)
    {Good : Set (Zd d)} (hf : Goodᶜ.Finite) {D : ℕ} (hs : SmallClusters Good D)
    {s R : ℝ} (hsp : 0 < s) {V U : Set (Rd d)} (hVo : IsOpen V)
    (hV : V ⊆ cbox 0 R)
    (hbuffer : ∀ w ∈ V, obox w (((D : ℝ) + 4) * s) ⊆ U)
    {u v : Zd d} (hu : u ∈ infCluster Good) (hv : v ∈ infCluster Good)
    (hjoin : JoinedIn V (latPt s u) (latPt s v)) :
    ∃ γ : List (Zd d), γ.Nodup ∧ γ.IsChain LAdj ∧ γ.head? = some u ∧
      γ.getLast? = some v ∧ γ.length ≤ (2 * ⌈R / s + (D : ℝ) + 2⌉₊ + 1) ^ d ∧
      ∀ z ∈ γ, z ∈ Good ∧
        (∃ w ∈ V, latPt s z ∈ obox w (((D : ℝ) + 2) * s)) ∧
        obox (latPt s z) (2 * s) ⊆ U := by
  classical
  obtain ⟨γ, hnd, hch, hhead, hlast, hmem⟩ :=
    good_route_near hd hf hs hsp hVo hu hv hjoin
  have hbox : ∀ z ∈ γ, z ∈ boxF (0 : Zd d) ⌈R / s + (D : ℝ) + 2⌉₊ := by
    intro z hz
    apply mem_boxF.mpr
    intro i
    obtain ⟨-, w, hw, hzw⟩ := hmem z hz
    have hwR : |w i| ≤ R := by simpa using hV hw i
    have hnear := hzw i
    have htri := abs_sub_le (latPt s z i) (w i) 0
    simp only [sub_zero] at htri
    have hab : s * |(z i : ℝ)| ≤ R + ((D : ℝ) + 2) * s := by
      simp only [HigherDimLFPP.DGZ.latPt_apply] at hnear htri
      rw [abs_mul, abs_of_pos hsp] at htri
      linarith
    have hr : |(z i : ℝ)| ≤ R / s + (D : ℝ) + 2 := by
      have heq : R / s + (D : ℝ) + 2 = (R + ((D : ℝ) + 2) * s) / s := by
        field_simp
        ring
      rw [heq]
      exact (le_div_iff₀ hsp).mpr (by nlinarith)
    have hceil := hr.trans (Nat.le_ceil (R / s + (D : ℝ) + 2))
    simp only [Pi.zero_apply, sub_zero]
    exact_mod_cast hceil
  refine ⟨γ, hnd, hch, hhead, hlast, ?_, fun z hz => ?_⟩
  · rw [← List.toFinset_card_of_nodup hnd,
      ← card_boxF (0 : Zd d) ⌈R / s + (D : ℝ) + 2⌉₊]
    exact Finset.card_le_card fun z hz => hbox z (List.mem_toFinset.mp hz)
  · obtain ⟨hgood, w, hw, hzw⟩ := hmem z hz
    refine ⟨hgood, ⟨w, hw, hzw⟩, fun y hy => hbuffer w hw ?_⟩
    intro i
    have h1 := hy i
    have h2 := hzw i
    have h3 := abs_sub_le (y i) (latPt s z i) (w i)
    nlinarith

/-- Chain charging in an arbitrary domain. Each paid edge supplies its
own path, so no convexity assumption on the whole buffered domain is needed.
This is a small adapter to the existing LFPP triangle inequality. -/
theorem lfpp_route_cost_of_good_edges {d : ℕ} {ξ : ℝ} {φ : Rd d → ℝ}
    (hφ : Continuous φ) {U : Set (Rd d)} {f : Zd d → Rd d} {Good : Set (Zd d)}
    (hvertex : ∀ a ∈ Good, f a ∈ U) {b : ℝ}
    (hstep : ∀ a ∈ Good, ∀ a', LAdj a a' →
      PcwJoined U (f a) (f a') ∧ lfppDistOn ξ φ U (f a) (f a') ≤ b) :
    ∀ (γ : List (Zd d)) (u v : Zd d), γ.IsChain LAdj → γ.head? = some u →
      γ.getLast? = some v → (∀ a ∈ γ, a ∈ Good) →
      PcwJoined U (f u) (f v) ∧
        lfppDistOn ξ φ U (f u) (f v) ≤ ((γ.length - 1 : ℕ) : ℝ) * b := by
  intro γ
  induction γ with
  | nil => intro u v _ hh; simp at hh
  | cons a t ih =>
      intro u v hch hh hl hG
      rw [List.head?_cons, Option.some.injEq] at hh
      subst hh
      cases t with
      | nil =>
          rw [List.getLast?_singleton, Option.some.injEq] at hl
          subst hl
          refine ⟨PcwJoined.refl (hvertex a (hG a List.mem_cons_self)), ?_⟩
          simp [lfppDistOn_self]
      | cons a' t' =>
          rw [List.isChain_cons_cons] at hch
          rw [List.getLast?_cons_cons] at hl
          have hG' : ∀ x ∈ a' :: t', x ∈ Good :=
            fun x hx => hG x (List.mem_cons_of_mem _ hx)
          have ht := ih a' v hch.2 rfl hl hG'
          have he := hstep a (hG a List.mem_cons_self) a' hch.1
          refine ⟨he.1.trans ht.1, ?_⟩
          have htri := lfppDistOn_triangle (ζ := ξ) hφ he.1 ht.1
          have e1 : ((a' :: t').length - 1 : ℕ) = t'.length := by simp
          have e2 : ((a :: a' :: t').length - 1 : ℕ) = t'.length + 1 := by simp
          rw [e1] at ht
          rw [e2]
          push_cast
          linarith [he.2, ht.2]

/-- The actual weighted cost of the macroscopic good core. Fine edges
are charged at the source good-edge threshold `s*b`, and the coarse field
is bounded on the actual allowed domain. The conclusion uses the shared
extended LFPP distance and proves the endpoints are joined before applying
its real-distance adapter. -/
theorem macroscopic_good_core_cost {d : ℕ} (hd : 3 ≤ d)
    {Good : Set (Zd d)} (hf : Goodᶜ.Finite) {D : ℕ} (hs : SmallClusters Good D)
    {s R ξ b S : ℝ} (hsp : 0 < s) (hξ : 0 ≤ ξ) (hb : 0 ≤ b)
    {V U : Set (Rd d)} (hVo : IsOpen V) (hV : V ⊆ cbox 0 R)
    (hbuffer : ∀ w ∈ V, obox w (((D : ℝ) + 4) * s) ⊆ U)
    {u v : Zd d} (hu : u ∈ infCluster Good) (hv : v ∈ infCluster Good)
    (hjoin : JoinedIn V (latPt s u) (latPt s v))
    {φ ψ : Rd d → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hFine : ∀ a ∈ Good, latPt s a ∈ U → ∀ a', LAdj a a' →
      lfppDistOn ξ φ (obox (latPt s a) (2 * s)) (latPt s a) (latPt s a') ≤ s * b)
    (hCoarse : ∀ z ∈ U, ψ z ≤ S) :
    weightedDistanceIn ξ (fun z => φ z + ψ z) U (latPt s u) (latPt s v) ≤
      ENNReal.ofReal (((2 * ⌈R / s + (D : ℝ) + 2⌉₊ + 1) ^ d : ℕ) *
        Real.exp (ξ * S) * (s * b)) := by
  obtain ⟨γ, -, hch, hhead, hlast, hlen, hroute⟩ :=
    macroscopic_good_core_route hd hf hs hsp hVo hV hbuffer hu hv hjoin
  let T : Set (Zd d) := {a | a ∈ γ}
  have hfull : Continuous (fun z => φ z + ψ z) := hφ.add hψ
  have hvertex : ∀ a ∈ T, latPt s a ∈ U := by
    intro a ha
    exact (hroute a ha).2.2 (mem_obox_self _ (by positivity))
  have hstep : ∀ a ∈ T, ∀ a', LAdj a a' →
      PcwJoined U (latPt s a) (latPt s a') ∧
        lfppDistOn ξ (fun z => φ z + ψ z) U (latPt s a) (latPt s a') ≤
          Real.exp (ξ * S) * (s * b) := by
    intro a ha a' haa'
    have hbuf := (hroute a ha).2.2
    have hj := edge_pcwJoined hsp haa'
    refine ⟨hj.mono hbuf, ?_⟩
    calc
      _ ≤ lfppDistOn ξ (fun z => φ z + ψ z)
          (obox (latPt s a) (2 * s)) (latPt s a) (latPt s a') :=
        lfppDistOn_mono hbuf hj
      _ ≤ Real.exp (ξ * S) * lfppDistOn ξ φ
          (obox (latPt s a) (2 * s)) (latPt s a) (latPt s a') := by
        apply lfppDistOn_le_mul_of_exp_le hfull hφ (Real.exp_nonneg _)
        intro z hz
        calc
          Real.exp (ξ * (φ z + ψ z)) = Real.exp (ξ * ψ z) * Real.exp (ξ * φ z) := by
            rw [mul_add, Real.exp_add, mul_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hCoarse z (hbuf hz)) hξ))
            (Real.exp_nonneg _)
      _ ≤ Real.exp (ξ * S) * (s * b) :=
        mul_le_mul_of_nonneg_left (hFine a (hroute a ha).1 (hvertex a ha) a' haa') (Real.exp_nonneg _)
  have hcharge := lfpp_route_cost_of_good_edges hfull hvertex hstep
    γ u v hch hhead hlast (fun a ha => ha)
  rw [weightedDistanceIn_eq_ofReal ξ hfull hcharge.1]
  apply ENNReal.ofReal_le_ofReal
  refine hcharge.2.trans ?_
  have hc : 0 ≤ Real.exp (ξ * S) * (s * b) := by positivity
  have hn : (((γ.length - 1 : ℕ) : ℝ)) ≤
      (((2 * ⌈R / s + (D : ℝ) + 2⌉₊ + 1) ^ d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_le γ.length 1).trans hlen
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hn hc

/-- Construct the macroscopic core using the same compatible nice
representatives as the actual successive endpoint chains. The two
endpoint cubes lie inside the prescribed route neighborhood `V`; this
explicit clearance gives a connection between their representatives in
`V`, so the macroscopic routing theorem applies to the common good
component. No core-cost conclusion is assumed. -/
theorem exists_macroscopic_mesh_core {d : ℕ} (hd : 3 ≤ d)
    (B : ℕ) (Good : ℕ → Set (Zd d)) (hf : ∀ m, (Good m)ᶜ.Finite)
    {r n : ℕ} (hrn : r < n)
    (hgood : SmallClusters (Good r) (B * (1 + r) ^ 2))
    (hnice : ∀ m, r ≤ m → m < n →
      SmallClusters (NiceSitesOf (Good m) (Good (m + 1))) (B * (1 + m) ^ 2))
    {x y : Rd d} {V U : Set (Rd d)} {R : ℝ} (hVo : IsOpen V)
    (hV : V ⊆ cbox 0 R) (hjoin : JoinedIn V x y)
    (hxV : cbox x (((B : ℝ) + 2) * (1 + (r : ℝ)) ^ 2 * rscale r) ⊆ V)
    (hyV : cbox y (((B : ℝ) + 2) * (1 + (r : ℝ)) ^ 2 * rscale r) ⊆ V)
    (hbuffer : ∀ w ∈ V,
      obox w ((((B * (1 + r) ^ 2 : ℕ) : ℝ) + 4) * rscale r) ⊆ U)
    {ξ b S : ℝ} (hξ : 0 ≤ ξ) (hb : 0 ≤ b)
    {φ ψ : Rd d → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hFine : ∀ a ∈ Good r, latPt (rscale r) a ∈ U → ∀ a', LAdj a a' →
      lfppDistOn ξ φ (obox (latPt (rscale r) a) (2 * rscale r))
        (latPt (rscale r) a) (latPt (rscale r) a') ≤ rscale r * b)
    (hCoarse : ∀ z ∈ U, ψ z ≤ S) :
    ∃ sx sy : ℕ → Zd d, MeshRepresentatives B Good r n x sx ∧
      MeshRepresentatives B Good r n y sy ∧
      weightedDistanceIn ξ (fun z => φ z + ψ z) U
        (latPt (rscale r) (sx r)) (latPt (rscale r) (sy r)) ≤ ENNReal.ofReal
          ((((2 * ⌈R / rscale r + ((B * (1 + r) ^ 2 : ℕ) : ℝ) + 2⌉₊ + 1) ^ d : ℕ) : ℝ) *
            Real.exp (ξ * S) * (rscale r * b)) := by
  obtain ⟨sx, hsx⟩ := exists_mesh_representatives hd B Good hf hnice x
  obtain ⟨sy, hsy⟩ := exists_mesh_representatives hd B Good hf hnice y
  obtain ⟨hsxr, hsxnear⟩ := hsx r le_rfl hrn
  obtain ⟨hsyr, hsynear⟩ := hsy r le_rfl hrn
  have hx0 : x ∈ cbox x (((B : ℝ) + 2) * (1 + (r : ℝ)) ^ 2 * rscale r) := by
    intro i
    simp only [sub_self, abs_zero]
    have := rscale_pos r
    positivity
  have hy0 : y ∈ cbox y (((B : ℝ) + 2) * (1 + (r : ℝ)) ^ 2 * rscale r) := by
    intro i
    simp only [sub_self, abs_zero]
    have := rscale_pos r
    positivity
  have hxj : JoinedIn V (latPt (rscale r) (sx r)) x :=
    ((HigherDimLQGMetric.DGZ.cmp_convex_cbox _ _).isPathConnected ⟨x, hx0⟩).joinedIn _ hsxnear _ hx0 |>.mono hxV
  have hyj : JoinedIn V y (latPt (rscale r) (sy r)) :=
    ((HigherDimLQGMetric.DGZ.cmp_convex_cbox _ _).isPathConnected ⟨y, hy0⟩).joinedIn _ hy0 _ hsynear |>.mono hyV
  refine ⟨sx, sy, hsx, hsy, ?_⟩
  exact macroscopic_good_core_cost hd (hf r) hgood (rscale_pos r) hξ hb hVo hV hbuffer
    (nice_infCluster_coarse _ _ hsxr) (nice_infCluster_coarse _ _ hsyr)
    (hxj.trans (hjoin.trans hyj)) hφ hψ hFine hCoarse

/-- SV-04.14's core on the literal source good-mesh event, for the shared
stationary convolution LFPP distance. Both the fine threshold and the
coarse supremum are derived from the source labels and positive unit-mass
mollification. The two level-`r` representatives are the compatible nice
representatives used in the actual endpoint chains. -/
theorem source_mesh_macroscopic_core {d : ℕ} (hd : 3 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ρ : Mollifier d) (H X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (hX : ∀ t, Measurable (X t))
    {ξ q : ℝ} (hξ : 0 < ξ) (hq0 : 0 < q) (hq1 : q < 1)
    {Wplus : Set (Space d)} {zplus : Space d} {Rplus : ℝ}
    (hWplus : Wplus ⊆ cbox zplus Rplus)
    {M n r : ℕ} (hMr : M ≤ r) (hrn : r < n) {ω : Ω}
    (hω : ω ∈ sourceGoodMeshEvent P ρ H X F ξ q Wplus M n)
    {x y : Space d} {V U T : Set (Space d)} {R : ℝ}
    (hVo : IsOpen V) (hV : V ⊆ cbox 0 R) (hjoin : JoinedIn V x y)
    (hxV : cbox x (4 * (1 + (r : ℝ)) ^ 2 * rscale r) ⊆ V)
    (hyV : cbox y (4 * (1 + (r : ℝ)) ^ 2 * rscale r) ⊆ V)
    (hbuffer : ∀ w ∈ V,
      obox w ((((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 4) * rscale r) ⊆ U)
    (hUW : U ⊆ Wplus) (hT : IsCompact T)
    (hρT : edgeMollifierBuffer ρ n U ⊆ T) :
    ∃ sx sy : ℕ → Zd d,
      MeshRepresentatives 2 (fun j => {v | ω ∈ cutoffGoodLabels P X F ξ q Wplus n j v})
        r n x sx ∧
      MeshRepresentatives 2 (fun j => {v | ω ∈ cutoffGoodLabels P X F ξ q Wplus n j v})
        r n y sy ∧
      weightedDistanceIn ξ (X n ω) U
        (latPt (rscale r) (sx r)) (latPt (rscale r) (sy r)) ≤ ENNReal.ofReal
          ((((2 * ⌈R / rscale r + ((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 2⌉₊ + 1) ^ d : ℕ) : ℝ) *
            Real.exp (ξ * sSup ((H r ω) '' T)) *
              (rscale r * pointQuantile P (fun k => X k) ξ q (n - r))) := by
  let Good : ℕ → Set (Zd d) := fun j => {v | ω ∈ cutoffGoodLabels P X F ξ q Wplus n j v}
  have hf : ∀ j, (Good j)ᶜ.Finite :=
    fun j => cutoffGoodLabels_bad_finite P X F ξ q hWplus n j ω
  have hg : SmallClusters (Good r) (2 * (1 + r) ^ 2) :=
    (hω.2 r (Finset.mem_Ico.mpr ⟨by omega, hrn⟩)).1
  have hn : ∀ j, r ≤ j → j < n →
      SmallClusters (NiceSitesOf (Good j) (Good (j + 1))) (2 * (1 + j) ^ 2) := by
    intro j hj hjn
    have hh := (hω.2 j (Finset.mem_Ico.mpr ⟨by omega, hjn⟩)).2
    change SmallClusters {v | ω ∈ meshNice
      (cutoffGoodLabels P X F ξ q Wplus n j)
      (cutoffGoodLabels P X F ξ q Wplus n (j + 1)) v} _ at hh
    rw [meshNice_sites] at hh
    exact hh
  have hfine : ∀ a ∈ Good r, latPt (rscale r) a ∈ U → ∀ a', LAdj a a' →
      lfppDistOn ξ (F (natCutoffs r n hrn.le) ω)
        (obox (latPt (rscale r) a) (2 * rscale r))
        (latPt (rscale r) a) (latPt (rscale r) a') ≤
          rscale r * pointQuantile P (fun k => X k) ξ q (n-r) := by
    intro a ha haU
    change ω ∈ cutoffGoodLabels P X F ξ q Wplus n r a at ha
    rw [cutoffGoodLabels_eq P X F ξ q Wplus hrn.le] at ha
    exact ha.resolve_left (not_not.mpr (hUW haU))
  obtain ⟨sx, sy, hsx, hsy, hcost⟩ := exists_macroscopic_mesh_core hd 2 Good hf hrn hg hn
    hVo hV hjoin (by convert hxV using 1 <;> norm_num)
    (by convert hyV using 1 <;> norm_num) hbuffer hξ.le
    (point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 (n-r)).le
    (F (natCutoffs r n hrn.le) ω).continuous
    (coarseConvolution ρ (fun t => H t ω) r n).continuous hfine
    (fun z hz => coarse_convolution_le ρ n (H r ω) hT hρT hz)
  refine ⟨sx, sy, hsx, hsy, ?_⟩
  convert hcost using 1
  congr 1
  funext z
  simpa only [coarseConvolution, mollifiedField, add_comm] using
    regularSplitEvent_split hω.1 r n hrn.le z

/-- At a dyadic mesh with polynomial bad-cluster diameter, the actual
containing-box count grows at most exponentially in the starting depth. -/
theorem macroscopic_good_core_count_le {R : ℝ} (hR : 0 ≤ R)
    (B d j : ℕ) :
    (((2 * ⌈R / rscale j + ((B * (1 + j) ^ 2 : ℕ) : ℝ) + 2⌉₊ + 1) ^ d : ℕ) : ℝ) ≤
      (2 * R + 2 * (B : ℝ) + 7) ^ d * (4 : ℝ) ^ (d * j) := by
  have hp : 1 + (j : ℝ) ≤ (2 : ℝ) ^ j := by
    have hnat : 1 + j ≤ 2 ^ j := by have := j.lt_two_pow_self; omega
    exact_mod_cast hnat
  have hpoly : (1 + (j : ℝ)) ^ 2 ≤ (4 : ℝ) ^ j := by
    calc
      _ ≤ ((2 : ℝ) ^ j) ^ 2 := pow_le_pow_left₀ (by positivity) hp 2
      _ = _ := by rw [← pow_mul, Nat.mul_comm j 2, pow_mul]; norm_num
  have hpow : (2 : ℝ) ^ j ≤ (4 : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have hOne : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hscale : R / rscale j = R * (2 : ℝ) ^ j := by
    simp [rscale, div_eq_mul_inv, ← inv_pow]
  have hD : ((B * (1 + j) ^ 2 : ℕ) : ℝ) = (B : ℝ) * (1 + (j : ℝ)) ^ 2 := by
    push_cast
    rfl
  have hrs := rscale_pos j
  have hceil := Nat.ceil_lt_add_one (show
      0 ≤ R / rscale j + ((B * (1 + j) ^ 2 : ℕ) : ℝ) + 2 by
        positivity)
  rw [hscale, hD] at hceil
  have hcount : ((2 * ⌈R / rscale j + ((B * (1 + j) ^ 2 : ℕ) : ℝ) + 2⌉₊ + 1 : ℕ) : ℝ) ≤
      (2 * R + 2 * (B : ℝ) + 7) * (4 : ℝ) ^ j := by
    rw [hscale]
    push_cast
    have hRp := mul_le_mul_of_nonneg_left hpow hR
    have hBp := mul_le_mul_of_nonneg_left hpoly (Nat.cast_nonneg B)
    nlinarith
  rw [Nat.cast_pow]
  calc
    _ ≤ ((2 * R + 2 * (B : ℝ) + 7) * (4 : ℝ) ^ j) ^ d :=
      pow_le_pow_left₀ (by positivity) hcount d
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm j d]

/-- The first acceptable depth in `[j₀,n]`; `n+1` is the source fallback.
The events may depend on the cutoff through the parameter `E`. -/
def firstGoodDepth {Ω : Type*} (j₀ n : ℕ) (E : ℕ → Set Ω) (ω : Ω) : ℕ :=
  by
    classical
    exact if h : ∃ j, j₀ ≤ j ∧ j ≤ n ∧ ω ∈ E j then Nat.find h else n + 1

/-- The selected depth always lies in the source's finite range. -/
theorem firstGoodDepth_le_succ {Ω : Type*} (j₀ n : ℕ) (E : ℕ → Set Ω) (ω : Ω) :
    firstGoodDepth j₀ n E ω ≤ n + 1 := by
  classical
  unfold firstGoodDepth
  split_ifs with h
  · exact (Nat.find_spec h).2.1.trans (Nat.le_succ n)
  · exact le_rfl

/-- If a depth is acceptable, selection occurs no later. -/
theorem firstGoodDepth_le_of_good {Ω : Type*} {j₀ n j : ℕ} {E : ℕ → Set Ω}
    {ω : Ω} (hj₀ : j₀ ≤ j) (hjn : j ≤ n) (hE : ω ∈ E j) :
    firstGoodDepth j₀ n E ω ≤ j := by
  classical
  have h : ∃ k, j₀ ≤ k ∧ k ≤ n ∧ ω ∈ E k := ⟨j, hj₀, hjn, hE⟩
  simp only [firstGoodDepth, dite_eq_left h]
  exact Nat.find_min' h ⟨hj₀, hjn, hE⟩

/-- On a nonfallback outcome, the selected level is acceptable. -/
theorem firstGoodDepth_good {Ω : Type*} {j₀ n : ℕ} {E : ℕ → Set Ω}
    {ω : Ω} (h : firstGoodDepth j₀ n E ω ≤ n) :
    j₀ ≤ firstGoodDepth j₀ n E ω ∧ ω ∈ E (firstGoodDepth j₀ n E ω) := by
  classical
  unfold firstGoodDepth at h ⊢
  split_ifs at h ⊢ with hgood
  · exact ⟨(Nat.find_spec hgood).1, (Nat.find_spec hgood).2.2⟩
  · omega

/-- Threshold characterization used to prove measurability. -/
theorem firstGoodDepth_le_iff {Ω : Type*} {j₀ n j : ℕ} {E : ℕ → Set Ω} {ω : Ω} :
    firstGoodDepth j₀ n E ω ≤ j ↔
      n + 1 ≤ j ∨ ∃ k, j₀ ≤ k ∧ k ≤ n ∧ k ≤ j ∧ ω ∈ E k := by
  constructor
  · intro h
    by_cases hsmall : firstGoodDepth j₀ n E ω ≤ n
    · have hg := firstGoodDepth_good hsmall
      exact Or.inr ⟨_, hg.1, hsmall, h, hg.2⟩
    · exact Or.inl (by have hb := firstGoodDepth_le_succ j₀ n E ω; omega)
  · rintro (h | ⟨k, hk₀, hkn, hkj, hk⟩)
    · exact (firstGoodDepth_le_succ j₀ n E ω).trans h
    · exact (firstGoodDepth_le_of_good hk₀ hkn hk).trans hkj

/-- The first good depth is measurable because it is selected from finitely
many measurable events. No conditioning of the field is used. -/
theorem measurable_firstGoodDepth {Ω : Type*} [MeasurableSpace Ω]
    (j₀ n : ℕ) {E : ℕ → Set Ω} (hE : ∀ j, MeasurableSet (E j)) :
    Measurable (firstGoodDepth j₀ n E) := by
  apply measurable_of_Iic
  intro j
  have hEx : MeasurableSet {ω | ∃ k, j₀ ≤ k ∧ k ≤ n ∧ k ≤ j ∧ ω ∈ E k} := by
    simp only [ofPred_exists, ofPred_and]
    exact MeasurableSet.iUnion fun k =>
      (if h : j₀ ≤ k ∧ k ≤ n ∧ k ≤ j then by
        simpa [h.1, h.2.1, h.2.2] using hE k
      else by
        have : ¬ (j₀ ≤ k ∧ k ≤ n ∧ k ≤ j) := h
        convert MeasurableSet.empty using 1
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false]
        tauto)
  have heq : firstGoodDepth j₀ n E ⁻¹' Iic j =
      {ω | n + 1 ≤ j ∨ ∃ k, j₀ ≤ k ∧ k ≤ n ∧ k ≤ j ∧ ω ∈ E k} := by
    ext ω
    exact firstGoodDepth_le_iff
  rw [heq]
  by_cases h : n + 1 ≤ j
  · simp only [h, true_or, ofPred_true]
    exact MeasurableSet.univ
  · simpa only [h, false_or] using hEx

/-- Tail events are contained in failure of the candidate event at depth
`j`, independently of correlations among events or with the field. -/
theorem firstGoodDepth_tail_subset {Ω : Type*} {j₀ n j : ℕ} {E : ℕ → Set Ω}
    (hj₀ : j₀ ≤ j) (hjn : j ≤ n) :
    {ω | j < firstGoodDepth j₀ n E ω} ⊆ (E j)ᶜ := by
  intro ω hω hgood
  exact (not_lt_of_ge (firstGoodDepth_le_of_good hj₀ hjn hgood)) hω

/-- A uniform bound for mesh failure transfers directly to the selected
good depth. The displayed bound can be the Gaussian-in-depth tail. -/
theorem firstGoodDepth_tail_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {j₀ n j : ℕ} {E : ℕ → Set Ω} (hj₀ : j₀ ≤ j) (hjn : j ≤ n)
    {b : ℝ≥0∞} (hfail : P (E j)ᶜ ≤ b) :
    P {ω | j < firstGoodDepth j₀ n E ω} ≤ b :=
  (measure_mono (firstGoodDepth_tail_subset hj₀ hjn)).trans hfail

/-- Above the cutoff fallback index, the selected-depth tail is empty. -/
theorem firstGoodDepth_tail_eq_empty {Ω : Type*} {j₀ n j : ℕ} {E : ℕ → Set Ω}
    (hj : n + 1 ≤ j) : {ω | j < firstGoodDepth j₀ n E ω} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro ω hω
  exact (not_lt_of_ge ((firstGoodDepth_le_succ j₀ n E ω).trans hj)) hω

/-- The candidate-event failure bound gives a cutoff-uniform depth bound,
including the empty-event branch above `n`. -/
theorem firstGoodDepth_tail_le_uniform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {j₀ n j : ℕ} {E : ℕ → Set Ω} (hj₀ : j₀ ≤ j)
    {b : ℝ≥0∞} (hfail : j ≤ n → P (E j)ᶜ ≤ b) :
    P {ω | j < firstGoodDepth j₀ n E ω} ≤ b := by
  by_cases hjn : j ≤ n
  · exact firstGoodDepth_tail_le P hj₀ hjn (hfail hjn)
  · rw [firstGoodDepth_tail_eq_empty (by omega : n + 1 ≤ j), measure_empty]
    exact bot_le

/-- The weighted-indicator Cauchy–Schwarz estimate in SV-04.14.  The
moment `2p` belongs to the coarse-supremum variable `Z`; no independence
between the selected-depth event and `Z` is assumed. -/
theorem lintegral_indicator_rpow_le_cauchySchwarz
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {E : Set Ω}
    (hE : MeasurableSet E) {Z : Ω → ℝ≥0∞} (hZ : AEMeasurable Z P) (p : ℝ) :
    (∫⁻ ω, E.indicator (fun ω => Z ω ^ p) ω ∂P) ≤
      (P E) ^ (1 / 2 : ℝ) * (∫⁻ ω, Z ω ^ (2 * p) ∂P) ^ (1 / 2 : ℝ) := by
  have hI : AEMeasurable (E.indicator (fun _ : Ω => (1 : ℝ≥0∞))) P :=
    measurable_const.aemeasurable.indicator hE
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq P
    (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    hI (hZ.pow_const p)
  have hmul : (fun ω => E.indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω * Z ω ^ p) =
      E.indicator (fun ω => Z ω ^ p) := by
    funext ω
    by_cases hω : ω ∈ E <;> simp [hω]
  have hpow : (fun ω => E.indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω ^ (2 : ℝ)) =
      E.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    by_cases hω : ω ∈ E <;> simp [hω]
  change (∫⁻ ω, E.indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω * Z ω ^ p ∂P) ≤
    (∫⁻ ω, E.indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
      (∫⁻ ω, (Z ω ^ p) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) at hcs
  rw [hmul, hpow] at hcs
  simpa only [lintegral_indicator hE, lintegral_one, Measure.restrict_apply_univ,
    ← ENNReal.rpow_mul, mul_comm p 2] using hcs

/-- A smaller moment can be restricted to the selected-depth event with
any strictly larger admissible moment. Unlike doubling the point moment,
this preserves the full open interval in (4.10). -/
theorem lintegral_indicator_rpow_le_holder
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {E : Set Ω}
    (hE : MeasurableSet E) {Z : Ω → ℝ≥0∞} (hZ : AEMeasurable Z P)
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    (∫⁻ ω, E.indicator (fun ω => Z ω ^ p) ω ∂P) ≤
      (P E) ^ (1 - p / q) * (∫⁻ ω, Z ω ^ q ∂P) ^ (p / q) := by
  have hq : 0 < q := hp.trans hpq
  have hr : 0 < q - p := sub_pos.mpr hpq
  have hconj : (q / (q - p)).HolderConjugate (q / p) := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨(one_lt_div hr).mpr (by linarith), ?_⟩
    field_simp
    ring
  have hI : AEMeasurable (E.indicator (fun _ : Ω => (1 : ℝ≥0∞))) P :=
    measurable_const.aemeasurable.indicator hE
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P hconj hI (hZ.pow_const p)
  have hmul : (fun ω => E.indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω * Z ω ^ p) =
      E.indicator (fun ω => Z ω ^ p) := by
    funext ω
    by_cases hω : ω ∈ E <;> simp [hω]
  have hpow : (fun ω => E.indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω ^ (q / (q - p))) =
      E.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    by_cases hω : ω ∈ E <;> simp [hω, div_pos hq hr]
  have hleft : 1 / (q / (q - p)) = 1 - p / q := by field_simp
  have hright : 1 / (q / p) = p / q := by field_simp
  have hpower : p * (q / p) = q := by field_simp
  change (∫⁻ ω, E.indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω * Z ω ^ p ∂P) ≤
    (∫⁻ ω, E.indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω ^ (q / (q - p)) ∂P) ^
      (1 / (q / (q - p))) *
      (∫⁻ ω, (Z ω ^ p) ^ (q / p) ∂P) ^ (1 / (q / p)) at h
  rw [hmul, hpow] at h
  simpa only [lintegral_indicator hE, lintegral_one,
    Measure.restrict_apply_univ, ← ENNReal.rpow_mul, hpower, hleft, hright] using h

/-- Disjoint selected-depth events split the moment exactly. In particular,
for orders above one the depth sum requires no repeated triangle inequality. -/
theorem lintegral_selected_rpow_eq_tsum
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : Ω → ℕ} (hM : Measurable M) {Z : ℕ → Ω → ℝ≥0∞}
    (hZ : ∀ j, AEMeasurable (Z j) P) (p : ℝ) :
    (∫⁻ ω, Z (M ω) ω ^ p ∂P) =
      ∑' j : ℕ, ∫⁻ ω, {ω | M ω = j}.indicator (fun ω => Z j ω ^ p) ω ∂P := by
  have hdecomp : (fun ω => Z (M ω) ω ^ p) =
      fun ω => ∑' j : ℕ, {ω | M ω = j}.indicator (fun ω => Z j ω ^ p) ω := by
    funext ω
    symm
    rw [tsum_eq_single (M ω)]
    · simp
    · intro j hj
      simp [Ne.symm hj]
  rw [hdecomp, lintegral_tsum]
  intro j
  exact (hZ j |>.pow_const p).indicator
    (measurableSet_eq_fun hM measurable_const)

/-- The full selected-core integration bound, with arbitrary dependence
between selection and the coarse field. -/
theorem lintegral_selected_rpow_le_cauchySchwarz_sum
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : Ω → ℕ} (hM : Measurable M) {Z : ℕ → Ω → ℝ≥0∞}
    (hZ : ∀ j, AEMeasurable (Z j) P) (p : ℝ) :
    (∫⁻ ω, Z (M ω) ω ^ p ∂P) ≤
      ∑' j : ℕ, (P {ω | M ω = j}) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, Z j ω ^ (2 * p) ∂P) ^ (1 / 2 : ℝ) := by
  rw [lintegral_selected_rpow_eq_tsum P hM hZ p]
  exact ENNReal.tsum_le_tsum fun j => lintegral_indicator_rpow_le_cauchySchwarz P
    (measurableSet_eq_fun hM measurable_const) (hZ j) p

/-- The exceptional weighted-moment majorant is summable: the Gaussian
in-depth tail beats every fixed exponential coarse-moment growth. -/
theorem summable_goodDepth_weight {c C : ℝ} (hc : 0 < c) :
    Summable (fun j : ℕ => Real.exp
      (C * (j : ℝ) - c * (j : ℝ) ^ 2 / Real.log ((j : ℝ) + 2))) := by
  let K : ℝ := |C| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hg : Filter.Tendsto (fun j : ℕ => (j : ℝ) + 2) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [Filter.eventually_ge_atTop ⌈b⌉₊] with j hj
    have hcast : (⌈b⌉₊ : ℝ) ≤ j := by exact_mod_cast hj
    linarith [Nat.le_ceil b]
  have hlog : Filter.Tendsto (fun j : ℕ =>
      Real.log ((j : ℝ) + 2) / (j : ℝ)) Filter.atTop (nhds 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp hg
    convert h using 1
    ext j
    simp
  have hev : ∀ᶠ j : ℕ in Filter.atTop,
      Real.log ((j : ℝ) + 2) / (j : ℝ) < c / K :=
    hlog.eventually (gt_mem_nhds (div_pos hc hK))
  apply Real.summable_exp_neg_nat.of_norm_bounded_eventually_nat
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with j hj hj1
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hlogpos : 0 < Real.log ((j : ℝ) + 2) := Real.log_pos (by linarith)
  have hsmall : K * Real.log ((j : ℝ) + 2) ≤ c * (j : ℝ) := by
    have hh := (div_lt_iff₀ hjpos).mp hj
    have hh' := mul_lt_mul_of_pos_left hh hK
    have heq : K * (c / K * (j : ℝ)) = c * (j : ℝ) := by
      field_simp
    rw [heq] at hh'
    exact hh'.le
  have hCK : C + 1 ≤ K := by dsimp [K]; linarith [le_abs_self C]
  have hscaled := mul_le_mul_of_nonneg_right hsmall hjpos.le
  have hscaled' := mul_le_mul_of_nonneg_right hCK
    (mul_nonneg hjpos.le hlogpos.le)
  have hquot : (C + 1) * (j : ℝ) ≤ c * (j : ℝ) ^ 2 /
      Real.log ((j : ℝ) + 2) := by
    apply (le_div_iff₀ hlogpos).mpr
    nlinarith
  linarith

/-- A Gaussian mesh-failure tail remains Gaussian after summing all
finer depths. This supplies the numerical summation in the starting-depth
selection, independently of a cutoff. -/
theorem gaussian_mesh_tail_bound {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
      (∑' k : ℕ, Real.exp
        (a * ((k + j : ℕ) : ℝ) - c * ((k + j : ℕ) : ℝ) ^ 2)) ≤
          C * Real.exp (-(c / 2) * (j : ℝ) ^ 2) := by
  let A := a ^ 2 / (2 * c)
  let g : ℕ → ℝ := fun k => Real.exp (-(c / 2) * (k : ℝ))
  have hg : Summable g := by
    simpa only [g, mul_comm] using
      (Real.summable_exp_nat_mul_iff.mpr (by linarith : -(c / 2) < 0))
  have hg0 : 0 ≤ ∑' k, g k := tsum_nonneg fun k => Real.exp_nonneg _
  let C := Real.exp A * (∑' k, g k) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun j => ?_⟩
  have hterm : ∀ k : ℕ, Real.exp
      (a * ((k + j : ℕ) : ℝ) - c * ((k + j : ℕ) : ℝ) ^ 2) ≤
        (Real.exp A * Real.exp (-(c / 2) * (j : ℝ) ^ 2)) * g k := by
    intro k
    dsimp [g]
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (a - c * ((k + j : ℕ) : ℝ)) ^ 2 / (2 * c) := by positivity
    have hid : (a - c * ((k + j : ℕ) : ℝ)) ^ 2 / (2 * c) =
        A - a * ((k + j : ℕ) : ℝ) + c / 2 * ((k + j : ℕ) : ℝ) ^ 2 := by
      dsimp [A]
      field_simp
      ring
    rw [hid] at hsq
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast (show k ≤ k ^ 2 by simpa only [pow_two] using Nat.le_mul_self k)
    have hkj : 0 ≤ (k : ℝ) * (j : ℝ) := by positivity
    push_cast at hsq ⊢
    nlinarith
  have hs : Summable (fun k : ℕ => Real.exp
      (a * ((k + j : ℕ) : ℝ) - c * ((k + j : ℕ) : ℝ) ^ 2)) :=
    (hg.mul_left (Real.exp A * Real.exp (-(c / 2) * (j : ℝ) ^ 2))).of_nonneg_of_le
      (fun _ => Real.exp_nonneg _) hterm
  calc
    _ ≤ ∑' k : ℕ, (Real.exp A * Real.exp (-(c / 2) * (j : ℝ) ^ 2)) * g k :=
      hs.tsum_le_tsum hterm (hg.mul_left _)
    _ = (Real.exp A * (∑' k, g k)) * Real.exp (-(c / 2) * (j : ℝ) ^ 2) := by
      rw [tsum_mul_left]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.exp_nonneg _)

/-- A summable weighted Cauchy–Schwarz majorant implies finiteness of the
selected moment. This is an integration helper, independent of construction
of the actual starting core and its estimates. -/
theorem lintegral_selected_rpow_ne_top_of_summable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : Ω → ℕ} (hM : Measurable M) {Z : ℕ → Ω → ℝ≥0∞}
    (hZ : ∀ j, AEMeasurable (Z j) P) (p : ℝ)
    {f : ℕ → ℝ} (hf : Summable f)
    (hbound : ∀ j, (P {ω | M ω = j}) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, Z j ω ^ (2 * p) ∂P) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (f j)) :
    (∫⁻ ω, Z (M ω) ω ^ p ∂P) ≠ ⊤ := by
  apply ne_top_of_le_ne_top hf.tsum_ofReal_ne_top
  exact (lintegral_selected_rpow_le_cauchySchwarz_sum P hM hZ p).trans
    (ENNReal.tsum_le_tsum hbound)

/-- Uniform integration of the selected starting core from the displayed
depth tail and the `2p` coarse-supremum moment. The bound depends only on
those deterministic constants and permits arbitrary dependence between
`M` and the field. Constructing the actual geometric core is a separate
obligation and is not asserted by this integration lemma. -/
theorem exists_selected_core_moment_bound {C₀ c A : ℝ}
    (hC₀ : 0 ≤ C₀) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) {M : Ω → ℕ}, Measurable M →
      ∀ {Z : ℕ → Ω → ℝ≥0∞}, (∀ j, AEMeasurable (Z j) P) → ∀ p : ℝ,
      (∀ j : ℕ, P {ω | M ω = j} ≤ ENNReal.ofReal
        (C₀ * Real.exp (-c * (j : ℝ) ^ 2 / Real.log ((j : ℝ) + 2)))) →
      (∀ j : ℕ, (∫⁻ ω, Z j ω ^ (2 * p) ∂P) ≤
        ENNReal.ofReal (Real.exp (A * ((j : ℝ) + 1)))) →
      (∫⁻ ω, Z (M ω) ω ^ p ∂P) ≤ ENNReal.ofReal K := by
  let f : ℕ → ℝ := fun j => C₀ ^ (1 / 2 : ℝ) * Real.exp (A / 2) *
    Real.exp ((A / 2) * (j : ℝ) - (c / 2) * (j : ℝ) ^ 2 / Real.log ((j : ℝ) + 2))
  have hf : Summable f :=
    (summable_goodDepth_weight (c := c/2) (C := A/2) (by positivity)).mul_left _
  have hf0 : ∀ j, 0 ≤ f j := fun j => by dsimp [f]; positivity
  refine ⟨(∑' j, f j) + 1, by have hsum : 0 ≤ ∑' j, f j := tsum_nonneg hf0; linarith,
    fun {Ω} _ P {M} hM {Z} hZ p htail hmom => ?_⟩
  have hbound : ∀ j, (P {ω | M ω = j}) ^ (1 / 2 : ℝ) *
      (∫⁻ ω, Z j ω ^ (2 * p) ∂P) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (f j) := by
    intro j
    calc
      _ ≤ (ENNReal.ofReal (C₀ * Real.exp
          (-c * (j : ℝ) ^ 2 / Real.log ((j : ℝ) + 2)))) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (Real.exp (A * ((j : ℝ) + 1)))) ^ (1 / 2 : ℝ) := by
        gcongr
        · exact htail j
        · exact hmom j
      _ = ENNReal.ofReal (f j) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ C₀ * Real.exp
          (-c * (j : ℝ) ^ 2 / Real.log ((j : ℝ) + 2))) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        apply congrArg ENNReal.ofReal
        dsimp [f]
        rw [Real.mul_rpow hC₀ (Real.exp_nonneg _), ← Real.exp_mul, ← Real.exp_mul]
        calc
          _ = C₀ ^ (1 / 2 : ℝ) *
              Real.exp ((-c * (j : ℝ) ^ 2 / Real.log ((j : ℝ) + 2)) * (1 / 2 : ℝ) +
                (A * ((j : ℝ) + 1)) * (1 / 2 : ℝ)) := by
            rw [Real.exp_add]
            ring
          _ = _ := by
            conv_rhs => rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
  calc
    _ ≤ ∑' j : ℕ, (P {ω | M ω = j}) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, Z j ω ^ (2 * p) ∂P) ^ (1 / 2 : ℝ) :=
      lintegral_selected_rpow_le_cauchySchwarz_sum P hM hZ p
    _ ≤ ∑' j, ENNReal.ofReal (f j) := ENNReal.tsum_le_tsum hbound
    _ = ENNReal.ofReal (∑' j, f j) := (ENNReal.ofReal_tsum_of_nonneg hf0 hf).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

end PositiveQMetric

#print axioms PositiveQMetric.measurable_firstGoodDepth
#print axioms PositiveQMetric.firstGoodDepth_tail_le
#print axioms PositiveQMetric.lintegral_indicator_rpow_le_cauchySchwarz

#print axioms PositiveQMetric.lintegral_selected_rpow_eq_tsum
#print axioms PositiveQMetric.lintegral_selected_rpow_le_cauchySchwarz_sum

#print axioms PositiveQMetric.summable_goodDepth_weight

#print axioms PositiveQMetric.firstGoodDepth_tail_le_uniform
#print axioms PositiveQMetric.lintegral_selected_rpow_ne_top_of_summable

#print axioms PositiveQMetric.macroscopic_good_core_route

#print axioms PositiveQMetric.lfpp_route_cost_of_good_edges

#print axioms PositiveQMetric.macroscopic_good_core_cost

#print axioms PositiveQMetric.macroscopic_good_core_count_le

#print axioms PositiveQMetric.exists_selected_core_moment_bound
#print axioms PositiveQMetric.lintegral_indicator_rpow_le_holder
#print axioms PositiveQMetric.exists_macroscopic_mesh_core
#print axioms PositiveQMetric.gaussian_mesh_tail_bound
#print axioms PositiveQMetric.source_mesh_macroscopic_core
