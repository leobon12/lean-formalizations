import PositiveQMetric.S18.O1RealParts

/-!
# O1-Asm3, part 3: the unit template carrying a placed profile

Piece (iii) builds the profile of Proposition 13.19 at the realization, in the placed coordinates of the label
`(w, r)`. The construction data (`o1realDataSet`) ask for a **unit** template `τ` (`Λ`-bounded, K₀-admissible:
`O1TplBnd`) whose placement `o1certPlaceC7S` carries that profile. This file builds it (`o1asm3Tpl`) and proves:

* `o1asm3_tpl_bnd`: `τ` is `Λ`-bounded for some `Λ` (all margins of `O1TplBnd` come from compactness: the
  profile's support, the discount set and the buffer sets are compact inside open shells), with buffers that
  contain the prescribed compact buffer sets after placement (`o1asm3_tpl_buffers`);
* placement identities: the placed profile is the given one (`o1asm3_tpl_f`), the placed working and activity
  regions are `Wr` (`o1asm3_tpl_U`), the placed data buffer contains `Wr` (`o1asm3_tpl_B`), the placed insertion
  region is the placed shell `1/2 < |u| < 5`.

The unit regions: `B = Bt = Ui = {1/2 < |u| < 5}`, `W = U = (placement)⁻¹ Wr`, the canonical collar
`{2 ≤ |u| ≤ 4}` with ends `|u| = 2`, `|u| = 4` (as `o1pCanon`, so the eligible class is the menu's), other regions
`{|u| > wm}`, buffers the unit preimages of `ε`-thickenings of the prescribed compact sets, discount set the unit
preimage of the compact carrier. The record is `K₀` with `b'` and `rG` replaced (`o1asm3Rec`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

section Tpl

variable {d : ℕ}

/-! ## §1. The placement map -/

theorem o1asm3_pt_continuous (w : Space d) (r : ℝ) : Continuous (t18o1Pt w r) :=
  continuous_const.add (continuous_id.const_smul r)

theorem o1asm3_pt_inv {w : Space d} {r : ℝ} (hr : r ≠ 0) (x : Space d) :
    t18o1Pt w r (r⁻¹ • (x - w)) = x := by
  simp only [t18o1Pt, smul_inv_smul₀ hr, add_sub_cancel]

theorem o1asm3_pt_inv' {w : Space d} {r : ℝ} (hr : r ≠ 0) (u : Space d) :
    r⁻¹ • (t18o1Pt w r u - w) = u := by
  simp only [t18o1Pt, add_sub_cancel_left, inv_smul_smul₀ hr]

theorem o1asm3_pt_injective {w : Space d} {r : ℝ} (hr : r ≠ 0) : Function.Injective (t18o1Pt w r) := by
  intro u v h
  rw [← o1asm3_pt_inv' (w := w) hr u, ← o1asm3_pt_inv' (w := w) hr v, h]

theorem o1asm3_image_preimage {w : Space d} {r : ℝ} (hr : r ≠ 0) (S : Set (Space d)) :
    t18o1Pt w r '' (t18o1Pt w r ⁻¹' S) = S :=
  image_preimage_eq S fun x => ⟨r⁻¹ • (x - w), o1asm3_pt_inv hr x⟩

theorem o1asm3_preimage_eq_image {w : Space d} {r : ℝ} (hr : r ≠ 0) (S : Set (Space d)) :
    t18o1Pt w r ⁻¹' S = (fun x => r⁻¹ • (x - w)) '' S := by
  ext u
  constructor
  · intro hu
    exact ⟨t18o1Pt w r u, hu, o1asm3_pt_inv' hr u⟩
  · rintro ⟨x, hx, rfl⟩
    show t18o1Pt w r (r⁻¹ • (x - w)) ∈ S
    rw [o1asm3_pt_inv hr]
    exact hx

theorem o1asm3_preimage_compact {w : Space d} {r : ℝ} (hr : r ≠ 0) {S : Set (Space d)}
    (hS : IsCompact S) : IsCompact (t18o1Pt w r ⁻¹' S) := by
  rw [o1asm3_preimage_eq_image hr]
  exact hS.image (by fun_prop)

theorem o1asm3_mem_preimage_image {w : Space d} {r : ℝ} (hr : r ≠ 0) {S : Set (Space d)} {u : Space d}
    (hu : t18o1Pt w r u ∈ t18o1Pt w r '' S) : u ∈ S := by
  obtain ⟨v, hv, hvu⟩ := hu
  rwa [← o1asm3_pt_injective hr hvu]

theorem o1asm3_cr_continuous : Continuous (@cubicalRadius d) := by
  unfold cubicalRadius
  exact continuous_norm.comp (continuous_pi fun i => (EuclideanSpace.proj i).continuous)

/-- Distances scale by `r` under the placement. -/
theorem o1asm3_norm_pt_sub (w : Space d) {r : ℝ} (hr : 0 < r) (u v : Space d) :
    ‖t18o1Pt w r u - t18o1Pt w r v‖ = r * ‖u - v‖ := by
  simp only [t18o1Pt, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr]

/-! ## §2. Margins from compactness -/

theorem o1asm3_margin {K : Set (Space d)} (hK : IsCompact K) {lo hi : ℝ}
    (h : ∀ u ∈ K, lo < cubicalRadius u ∧ cubicalRadius u < hi) :
    ∃ m : ℝ, 0 < m ∧ ∀ u ∈ K, lo + m ≤ cubicalRadius u ∧ cubicalRadius u ≤ hi - m := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun u hu => hu.elim⟩
  obtain ⟨a, ha, hamin⟩ := hK.exists_isMinOn hne o1asm3_cr_continuous.continuousOn
  obtain ⟨b, hb, hbmax⟩ := hK.exists_isMaxOn hne o1asm3_cr_continuous.continuousOn
  have h1 := (h a ha).1
  have h2 := (h b hb).2
  refine ⟨min (cubicalRadius a - lo) (hi - cubicalRadius b), lt_min (by linarith) (by linarith),
    fun u hu => ⟨?_, ?_⟩⟩
  · have hau : cubicalRadius a ≤ cubicalRadius u := isMinOn_iff.mp hamin u hu
    have := min_le_left (cubicalRadius a - lo) (hi - cubicalRadius b)
    linarith
  · have hub : cubicalRadius u ≤ cubicalRadius b := isMaxOn_iff.mp hbmax u hu
    have := min_le_right (cubicalRadius a - lo) (hi - cubicalRadius b)
    linarith

/-! ## §3. The template -/

/-- The C7 record `K₀` with threshold `b'` and budget `rG` replaced. -/
def o1asm3Rec (K₀ : T18C7Consts) (b' rG : ℝ) (hb' : 0 < b') (hrG : 0 < rG) : T18C7Consts :=
  { K₀ with
    b' := b'
    rG := rG
    h_thr := ⟨K₀.h_thr.1, hb', K₀.h_thr.2.2.1, K₀.h_thr.2.2.2.1, hrG⟩ }

/-- **The unit template carrying a placed profile** `F`, working region `Wr`, discount set `Dp` and buffer sets
`Lb` (thickened by `ε`). -/
def o1asm3Tpl (K₀ : T18C7Consts) (b' rG : ℝ) (hb' : 0 < b') (hrG : 0 < rG) (w : Space d) (r : ℝ)
    (F : C(Space d, ℝ)) (Wr Dp : Set (Space d)) (ε : ℝ) (Lb : ℕ → Set (Space d)) :
    T18C7Consts × (T18O1Template d × Set (Space d)) :=
  (o1asm3Rec K₀ b' rG hb' hrG,
    ({ f := F.comp ⟨t18o1Pt w r, o1asm3_pt_continuous w r⟩
       B := o1pShell (1 / 2) 5
       W := t18o1Pt w r ⁻¹' Wr
       U := t18o1Pt w r ⁻¹' Wr
       Bt := o1pShell (1 / 2) 5
       Ui := o1pShell (1 / 2) 5
       buffers := fun k => t18o1Pt w r ⁻¹' thickening ε (Lb k) ∩ o1pShell (1 / 2) 5
       other := fun _ _ => {u | K₀.wm < cubicalRadius u}
       K := {u | 2 ≤ cubicalRadius u ∧ cubicalRadius u ≤ 4}
       A0 := {u | cubicalRadius u = 2}
       A1 := {u | cubicalRadius u = 4} },
     t18o1Pt w r ⁻¹' Dp))

variable (K₀ : T18C7Consts) {b' rG : ℝ} (hb' : 0 < b') (hrG : 0 < rG) (w : Space d) {r : ℝ}
  (F : C(Space d, ℝ)) (Wr Dp : Set (Space d)) (ε : ℝ) (Lb : ℕ → Set (Space d))

/-- The placed profile is `F`. -/
theorem o1asm3_tpl_f (hr : r ≠ 0) (x : Space d) :
    t18o1PlaceF (o1asm3Tpl K₀ b' rG hb' hrG w r F Wr Dp ε Lb).2.1 w r x = F x := by
  have : t18o1PlaceF (o1asm3Tpl K₀ b' rG hb' hrG w r F Wr Dp ε Lb).2.1 w r x =
      F (t18o1Pt w r (r⁻¹ • (x - w))) := rfl
  rw [this, o1asm3_pt_inv hr]

/-- The placed working and activity regions are `Wr`. -/
theorem o1asm3_tpl_U (hr : r ≠ 0) :
    t18o1Pt w r '' (o1asm3Tpl K₀ b' rG hb' hrG w r F Wr Dp ε Lb).2.1.U = Wr :=
  o1asm3_image_preimage hr Wr

/-- The placed data buffer contains `Wr` when `Wr` lies in the placed shell `1 < |u| < 2`. -/
theorem o1asm3_tpl_B (_hr : r ≠ 0) (hWsub : Wr ⊆ t18o1Pt w r '' o1pShell 1 2) :
    Wr ⊆ t18o1Pt w r '' (o1asm3Tpl K₀ b' rG hb' hrG w r F Wr Dp ε Lb).2.1.B := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := hWsub hx
  refine ⟨u, ?_, rfl⟩
  show u ∈ o1pShell (1 / 2) 5
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- The prescribed buffer sets lie in the placed buffers. -/
theorem o1asm3_tpl_buffers (_hr : r ≠ 0) (hε : 0 < ε) (hWsub : Wr ⊆ t18o1Pt w r '' o1pShell 1 2)
    (hLW : ∀ k, Lb k ⊆ Wr) (k : ℕ) :
    Lb k ⊆ t18o1Pt w r '' (o1asm3Tpl K₀ b' rG hb' hrG w r F Wr Dp ε Lb).2.1.buffers k := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := hWsub (hLW k hx)
  refine ⟨u, ?_, rfl⟩
  show t18o1Pt w r u ∈ thickening ε (Lb k) ∧ u ∈ o1pShell (1 / 2) 5
  exact ⟨self_subset_thickening hε _ hx, by linarith [hu.1], by linarith [hu.2]⟩

/-- **The template is `Λ`-bounded.** -/
theorem o1asm3_tpl_bnd (hd : 0 < d) (hr : 0 < r)
    (hFs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ⇑F) (hFc : HasCompactSupport ⇑F)
    (hWo : IsOpen Wr) {s : ℝ} (hs : 0 < s) (hWsub : Wr ⊆ t18o1Pt w r '' o1pShell 1 (2 - s))
    (hFW : tsupport ⇑F ⊆ Wr) (hDc : IsCompact Dp) (hDW : Dp ⊆ Wr) (hFpos : ∀ x, 0 < F x → x ∈ Dp)
    (n₀ : ℕ) (hLc : ∀ k, IsCompact (Lb k)) (hLe : ∀ k, n₀ ≤ k → Lb k = ∅)
    (hLD : ∀ k, Disjoint (Lb k) Dp) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ Λ : ℝ, O1TplBnd K₀ Λ (o1asm3Tpl K₀ b' rG hb' hrG w r F Wr Dp ε Lb) := by
  classical
  have hr0 : r ≠ 0 := hr.ne'
  have hcr := o1asm3_cr_continuous (d := d)
  have hpc := o1asm3_pt_continuous w r
  have hρc : K₀.ρc = 2 := K₀.ρc_eq
  have haf := K₀.h_band.1
  have hbf := K₀.h_band.2.2.1
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hshO : ∀ lo hi : ℝ, IsOpen (o1pShell (d := d) lo hi) := fun lo hi =>
    (isOpen_lt continuous_const hcr).inter (isOpen_lt hcr continuous_const)
  -- the unit working region lies in the shell `1 < |u| < 2 − s`
  have hWu : ∀ u, t18o1Pt w r u ∈ Wr → 1 < cubicalRadius u ∧ cubicalRadius u < 2 - s := fun u hu =>
    o1asm3_mem_preimage_image hr0 (hWsub hu)
  -- the buffer sets and the discount set are separated
  let Lall : Set (Space d) := ⋃ k : Fin n₀, Lb k
  have hLall : IsCompact Lall := isCompact_iUnion fun k => hLc k
  have hLsub : ∀ k, Lb k ⊆ Lall := by
    intro k
    by_cases hk : k < n₀
    · exact subset_iUnion_of_subset (⟨k, hk⟩ : Fin n₀) le_rfl
    · rw [hLe k (not_lt.mp hk)]; exact empty_subset _
  have hLDall : Lall ⊆ Dpᶜ := by
    intro x hx hxD
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (hLD k) hk hxD
  obtain ⟨δ, hδ, hδsub⟩ := hLall.exists_thickening_subset_open hDc.isClosed.isOpen_compl hLDall
  have hsep : ∀ k, ∀ x ∈ thickening (δ / 2) (Lb k), ∀ y ∈ Dp, δ / 2 ≤ dist x y := by
    intro k x hx y hy
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.mp hx
    have hyz : y ∈ thickening δ Lall := mem_thickening_iff.mpr ⟨z, hLsub k hz, by
      calc dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := by rw [dist_comm]; exact add_lt_add hlt hxz
        _ = δ := by ring⟩
    exact hδsub hyz hy
  refine ⟨δ / 2, by positivity, ?_⟩
  set ε := δ / 2 with hεdef
  have hε : 0 < ε := by positivity
  -- the Lipschitz constant
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hFc hFs (by simp)
  -- the margins of the support and of the discount set
  have hK1 : IsCompact (t18o1Pt w r ⁻¹' tsupport ⇑F) := o1asm3_preimage_compact hr0 hFc
  obtain ⟨m1, hm1, hm1K⟩ := o1asm3_margin hK1 (lo := 1) (hi := 2) fun u hu => by
    have := hWu u (hFW hu); exact ⟨this.1, by linarith [this.2]⟩
  have hK2 : IsCompact (t18o1Pt w r ⁻¹' Dp) := o1asm3_preimage_compact hr0 hDc
  obtain ⟨m2, hm2, hm2K⟩ := o1asm3_margin hK2 (lo := 1) (hi := 2) fun u hu => by
    have := hWu u (hDW hu); exact ⟨this.1, by linarith [this.2]⟩
  have haf0 : 0 < 1 / 2 - K₀.a_f := by linarith
  set Λ : ℝ := 1 + b'⁻¹ + rG + (L : ℝ) * (r * Real.sqrt d) + (n₀ : ℝ) + (1 / 2 - K₀.a_f)⁻¹ + s⁻¹ +
    m1⁻¹ + m2⁻¹ + (ε / (r * Real.sqrt d))⁻¹ with hΛdef
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hrs : 0 < r * Real.sqrt d := mul_pos hr hsd
  have t1 : (0 : ℝ) ≤ b'⁻¹ := (inv_pos.mpr hb').le
  have t2 : (0 : ℝ) ≤ (L : ℝ) * (r * Real.sqrt d) := mul_nonneg hL0 hrs.le
  have t3 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  have t4 : (0 : ℝ) ≤ (1 / 2 - K₀.a_f)⁻¹ := (inv_pos.mpr haf0).le
  have t5 : (0 : ℝ) ≤ s⁻¹ := (inv_pos.mpr hs).le
  have t6 : (0 : ℝ) ≤ m1⁻¹ := (inv_pos.mpr hm1).le
  have t7 : (0 : ℝ) ≤ m2⁻¹ := (inv_pos.mpr hm2).le
  have t8 : (0 : ℝ) ≤ (ε / (r * Real.sqrt d))⁻¹ := (inv_pos.mpr (div_pos hε hrs)).le
  have hΛ1 : 1 ≤ Λ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hinv : ∀ X : ℝ, 0 < X → X⁻¹ ≤ Λ → Λ⁻¹ ≤ X := fun X hX h => inv_le_of_inv_le₀ hX h
  have hΛ1' : Λ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΛ1
  have hΛaf : Λ⁻¹ ≤ 1 / 2 - K₀.a_f := hinv _ haf0 (by linarith)
  have hΛs : Λ⁻¹ ≤ s := hinv _ hs (by linarith)
  have hΛm1 : Λ⁻¹ ≤ m1 := hinv _ hm1 (by linarith)
  have hΛm2 : Λ⁻¹ ≤ m2 := hinv _ hm2 (by linarith)
  have hΛε : Λ⁻¹ ≤ ε / (r * Real.sqrt d) := hinv _ (div_pos hε hrs) (by linarith)
  have hΛb : Λ⁻¹ ≤ b' := by
    have := hinv b' hb' (by linarith)
    exact this
  -- the shell bounds
  have hshell : ∀ u ∈ o1pShell (d := d) (1 / 2) 5,
      K₀.a_f + Λ⁻¹ ≤ cubicalRadius u ∧ cubicalRadius u ≤ K₀.b_f - Λ⁻¹ := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨Λ, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_⟩, ?_, ?_⟩,
    hΛ0, hΛb, by show rG ≤ Λ; linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the geometric part of the contract
    have hsub : t18o1Pt w r ⁻¹' Wr ⊆ o1pShell (1 / 2) 5 := fun u hu =>
      ⟨by linarith [(hWu u hu).1], by linarith [(hWu u hu).2]⟩
    have hsupp : tsupport (⇑F ∘ t18o1Pt w r) ⊆ t18o1Pt w r ⁻¹' Wr :=
      (tsupport_comp_subset_preimage _ hpc).trans (preimage_mono hFW)
    exact {
      hB := hshO _ _
      hW := hWo.preimage hpc
      hU := hWo.preimage hpc
      hUB := hsub
      hBt := hshO _ _
      hUi := hshO _ _
      hbuf := fun k => (isOpen_thickening.preimage hpc).inter (hshO _ _)
      hbufB := fun k => inter_subset_right
      hbufBt := fun k => inter_subset_right
      hother := fun _ _ => isOpen_lt continuous_const hcr
      band := by
        show closure (o1pShell (1 / 2) 5 ∪ o1pShell (1 / 2) 5 ∪ o1pShell (1 / 2) 5) ⊆ _
        refine closure_minimal ?_ ((isClosed_le continuous_const hcr).inter
          (isClosed_le hcr continuous_const))
        rintro u ((hu | hu) | hu) <;>
        exact ⟨by show K₀.a_f ≤ _; linarith [hu.1], by show _ ≤ K₀.b_f; linarith [hu.2]⟩
      hsupp := fun u hu => ⟨hsupp hu, hsupp hu⟩
      hann := fun u hu => by
        have := hWu u (hsupp hu)
        exact ⟨this.1, by show _ < K₀.ρc; rw [hρc]; linarith [this.2]⟩
      hWin := fun u hu => by
        show _ < K₀.ρc; rw [hρc]; linarith [(hWu u hu).2]
      hKB := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
      hKc := o1fin_isCompact_le 2 4
      hA0m := (isClosed_eq hcr continuous_const).measurableSet
      hA1m := (isClosed_eq hcr continuous_const).measurableSet
      hA0 := fun u hu => by
        show cubicalRadius u = 2
        have : cubicalRadius u = K₀.ρc := hu
        rw [this, hρc]
      hA1 := fun u hu => by
        show cubicalRadius u = 4
        have : cubicalRadius u = 2 * K₀.ρc := hu
        rw [this, hρc]; norm_num
      hcollar := fun u hu => by
        have h1 : K₀.ρc ≤ cubicalRadius u := hu.1
        have h2 : cubicalRadius u ≤ 2 * K₀.ρc := hu.2
        rw [hρc] at h1 h2
        exact ⟨h1, by linarith⟩
      hdisj := by
        rw [Set.disjoint_left]
        intro u h1 h2
        have e1 : cubicalRadius u = 2 := h1
        have e2 : cubicalRadius u = 4 := h2
        linarith
      hWB := hsub
      hotherExt := fun _ _ => le_rfl }
  · exact hFs.comp (contDiff_const.add (contDiff_id.const_smul r))
  · -- the convention
    refine ⟨fun u hu => hFpos _ hu, fun k => ?_⟩
    rw [Set.disjoint_left]
    intro u hu hu2
    have := hsep k _ hu.1 _ hu2
    rw [dist_self] at this
    linarith
  · intro u hu
    have := hWu u (hDW hu)
    exact ⟨this.1, by show _ < K₀.ρc; rw [hρc]; linarith [this.2]⟩
  · -- Lipschitz
    intro x y
    show |F (t18o1Pt w r x) - F (t18o1Pt w r y)| ≤ Λ * cubicalRadius (x - y)
    have h1 := hL.dist_le_mul (t18o1Pt w r x) (t18o1Pt w r y)
    rw [Real.dist_eq, dist_eq_norm, o1asm3_norm_pt_sub w hr] at h1
    have h2 := norm_le_sqrt_mul_cubicalRadius (x - y)
    have hcr0 : 0 ≤ cubicalRadius (x - y) := norm_nonneg _
    calc |F (t18o1Pt w r x) - F (t18o1Pt w r y)| ≤ L * (r * ‖x - y‖) := h1
      _ ≤ L * (r * (Real.sqrt d * cubicalRadius (x - y))) := by gcongr
      _ = (L * (r * Real.sqrt d)) * cubicalRadius (x - y) := by ring
      _ ≤ Λ * cubicalRadius (x - y) := by gcongr; linarith
  · -- buffers vanish from `Λ` on
    intro k hk
    have hk' : n₀ ≤ k := by
      have : (n₀ : ℝ) ≤ k := le_trans (by linarith) hk
      exact_mod_cast this
    show t18o1Pt w r ⁻¹' thickening ε (Lb k) ∩ o1pShell (1 / 2) 5 = ∅
    rw [hLe k hk', thickening_empty, preimage_empty, empty_inter]
  · rintro u ((hu | hu) | hu) <;> exact hshell u hu
  · intro u hu
    have := hWu u hu
    show _ ≤ K₀.ρc - Λ⁻¹
    rw [hρc]; linarith [this.2]
  · intro u hu
    have hmem : u ∈ t18o1Pt w r ⁻¹' tsupport ⇑F := subset_tsupport _ (show F (t18o1Pt w r u) ≠ 0 from hu)
    have := hm1K u hmem
    exact ⟨by linarith [this.1], by rw [hρc]; linarith [this.2]⟩
  · intro u hu
    have := hm2K u hu
    exact ⟨by linarith [this.1], by rw [hρc]; linarith [this.2]⟩
  · intro k u hu v hv
    have h1 := hsep k _ hu.1 _ hv
    rw [dist_eq_norm, o1asm3_norm_pt_sub w hr] at h1
    have h2 := norm_le_sqrt_mul_cubicalRadius (u - v)
    have h3 : ε ≤ (r * Real.sqrt d) * cubicalRadius (u - v) := by nlinarith
    have h4 : ε / (r * Real.sqrt d) ≤ cubicalRadius (u - v) := by
      rw [div_le_iff₀ hrs]; linarith
    linarith

end Tpl

end PositiveQMetric

#print axioms PositiveQMetric.o1asm3_tpl_bnd
#print axioms PositiveQMetric.o1asm3_tpl_f
#print axioms PositiveQMetric.o1asm3_tpl_buffers
