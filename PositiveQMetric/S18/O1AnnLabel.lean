import PositiveQMetric.S18.O1AnnUnit

/-!
# O1-Ann, part 5: the per-label event, its deterministic consequence and its tail

At a label placed by `ψ = o1annPsi c₀ ρ : x ↦ c₀ + ρ x` (rational centre `c₀`, rational radius `ρ`), the
label event `o1annLab` is the conjunction of
* (K1) the crossing lower bound `MiddleShellLowerCrossing (E h) c₀ ρ (a·s)` at the raw unit `s = s_ρ(c₀)`;
* (K2) the code-level all-arm event `CodeGood` of every placed site shell `ψ(stdWork q_k 5)`;
* (K3) the fixed-pair internal bounds `≤ M_l·s` (O1-Fam's `o1famIntEvent`) between every site centre / anchor
  and the hub, in a compact `ψ(K_l) ⊆ o1Work c₀ ρ`.

* `o1ann_succ_of_lab`: with a continuous identity, the label event gives a successful annulus
  (`O1AnnSucc`) at `(c₀, ρ)` with anchors `ψ(E0)` and constants `(a, 2C+1, 2C(ΣM+1)+2ΣM+2)`
  (`o1ann_succ_of_clauses` with the unit geometry of `O1AnnUnit`).
* `o1ann_lab_tail`: for every budget `β > 0` there are `a, C, M` (and the compacts `K_l`) such that at
  **every** label the event fails with probability `≤ (1 + #sites + #pairs)·β`
  (`c7r_crossD`, `o1ann_codeTail`, `o1fam_intTail`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces T12LS

variable {d : ℕ}

/-! ## §1. Pairs and placement -/

/-- Pair index: the sites, then the anchors (each paired with the hub). -/
abbrev O1AnnPairIdx (d : ℕ) (E0 : Finset (Space d)) : Type := (o1annSites d) ⊕ E0

/-- The first point of a fixed pair (the second is the hub). -/
def o1annPairPt {E0 : Finset (Space d)} : O1AnnPairIdx d E0 → Space d
  | Sum.inl k => HigherDimLFPP.ratPt (o1annSiteQ k.1)
  | Sum.inr e => e.1

theorem o1ann_pairPt_work {E0 : Finset (Space d)}
    (hE0 : ∀ e ∈ E0, 1 / 2 < cubicalRadius e ∧ cubicalRadius e < 3) (l : O1AnnPairIdx d E0) :
    o1annPairPt l ∈ o1Work 0 1 := by
  rcases l with ⟨k, hk⟩ | ⟨e, he⟩
  · exact o1ann_sitePt_work hk
  · show e ∈ o1Work 0 1
    simp only [o1Work, mem_ofPred_eq, sub_zero, mul_one]
    exact hE0 e he

/-- The placement map of a label: `x ↦ c₀ + ρ x`. -/
abbrev o1annPsi (c₀ : Fin d → ℚ) (ρ : {r : ℚ // 0 < r}) : Space d ≃ₜ Space d :=
  o1annAff (HigherDimLFPP.ratPt c₀) (ρ.1 : ℝ) (by exact_mod_cast ρ.2.ne')

/-- **The label event** at `(c₀, ρ)`. -/
def o1annLab (p : Parameters) (E : Rule p) (c : ℝ → ℝ) (E0 : Finset (Space p.d)) (a : ℝ) (C : ℝ≥0)
    (K : O1AnnPairIdx p.d E0 → Set (Space p.d)) (M : O1AnnPairIdx p.d E0 → ℝ)
    (c₀ : Fin p.d → ℚ) (ρ : {r : ℚ // 0 < r}) (h : Distribution p.d) : Prop :=
  MiddleShellLowerCrossing (E h).toExtMetric (HigherDimLFPP.ratPt c₀) (ρ.1 : ℝ)
      (a * i11RawUnit p c (ρ.1 : ℝ) (HigherDimLFPP.ratPt c₀) h) ∧
    (∀ k ∈ o1annSites p.d, CodeGood (fun x y => (E h).toExtMetric (x, y))
      (o1annPsi c₀ ρ '' stdWork (o1annSiteQ k) 5) (o1annPsi c₀ ρ '' stdWork (o1annSiteQ k) 5)
      (o1annCube c₀ ρ.1 ρ.2 (dcube (o1annSiteQ k) 5 aI))
      (o1annCube c₀ ρ.1 ρ.2 (dcube (o1annSiteQ k) 5 aO)) C) ∧
    ∀ l, h ∈ o1famIntEvent p E c (K l) (M l) (ρ.1 : ℝ) (HigherDimLFPP.ratPt c₀) (o1annPairPt l)
      (o1annHub p.d)

/-! ## §2. The deterministic consequence -/

theorem o1ann_psi_sub (c₀ : Fin d → ℚ) (ρ : {r : ℚ // 0 < r}) (x : Space d) :
    o1annPsi c₀ ρ x - HigherDimLFPP.ratPt c₀ = (ρ.1 : ℝ) • x := by
  show HigherDimLFPP.ratPt c₀ + (ρ.1 : ℝ) • x - HigherDimLFPP.ratPt c₀ = _
  abel

theorem o1ann_psi_cr (c₀ : Fin d → ℚ) (ρ : {r : ℚ // 0 < r}) (x : Space d) :
    cubicalRadius (o1annPsi c₀ ρ x - HigherDimLFPP.ratPt c₀) = (ρ.1 : ℝ) * cubicalRadius x := by
  have hr : (0 : ℝ) < ρ.1 := by exact_mod_cast ρ.2
  rw [o1ann_psi_sub, cubicalRadius_smul, abs_of_pos hr]

theorem o1ann_psi_work (c₀ : Fin d → ℚ) (ρ : {r : ℚ // 0 < r}) {x : Space d}
    (hx : x ∈ o1Work 0 1) : o1annPsi c₀ ρ x ∈ o1Work (HigherDimLFPP.ratPt c₀) (ρ.1 : ℝ) := by
  have hr : (0 : ℝ) < ρ.1 := by exact_mod_cast ρ.2
  simp only [o1Work, mem_ofPred_eq, sub_zero, mul_one] at hx ⊢
  rw [o1ann_psi_cr]
  constructor <;> nlinarith [hx.1, hx.2]

/-- **The label event gives a successful annulus.** -/
theorem o1ann_succ_of_lab (p : Parameters) {E : Rule p} {c : ℝ → ℝ} {E0 : Finset (Space p.d)}
    {a : ℝ} {C : ℝ≥0} (hC : 0 < C) {K : O1AnnPairIdx p.d E0 → Set (Space p.d)}
    {M : O1AnnPairIdx p.d E0 → ℝ} (hK : ∀ l, K l ⊆ o1Work 0 1) (hM : ∀ l, 0 ≤ M l)
    {c₀ : Fin p.d → ℚ} {ρ : {r : ℚ // 0 < r}} {h : Distribution p.d}
    (hval : Continuous (E h).toExtMetric.val)
    (hs : 0 < i11RawUnit p c (ρ.1 : ℝ) (HigherDimLFPP.ratPt c₀) h)
    (hW : o1annLab p E c E0 a C K M c₀ ρ h) :
    O1AnnSucc (E h).toExtMetric (HigherDimLFPP.ratPt c₀) (ρ.1 : ℝ) (o1annPsi c₀ ρ '' (E0 : Set _))
      (i11RawUnit p c (ρ.1 : ℝ) (HigherDimLFPP.ratPt c₀) h) a (2 * (C : ℝ) + 1)
      (2 * (C : ℝ) * (∑ l, M l + 1) + 2 * ∑ l, M l + 2) := by
  obtain ⟨hcross, hcode, hpair⟩ := hW
  have hr : (0 : ℝ) < ρ.1 := by exact_mod_cast ρ.2
  set ψ := o1annPsi c₀ ρ with hψdef
  set v : Space p.d := HigherDimLFPP.ratPt c₀ with hv
  set r : ℝ := (ρ.1 : ℝ) with hrdef
  set s := i11RawUnit p c r v h with hsdef
  set Mt := ∑ l, M l with hMtdef
  have hMt : 0 ≤ Mt := Finset.sum_nonneg fun l _ => hM l
  have hMl : ∀ l, M l ≤ Mt := fun l => Finset.single_le_sum (fun l _ => hM l) (Finset.mem_univ l)
  have hψ : ∀ x, ψ x = v + r • x := fun x => rfl
  have hpairW : ∀ l : O1AnnPairIdx p.d E0, S19.pairInternal (E h).toExtMetric (o1Work v r)
      (ψ (o1annPairPt l))
      (ψ (o1annHub p.d)) ≤ ENNReal.ofReal (Mt * s) := by
    intro l
    have h1 : S19.pairInternal (E h).toExtMetric ((fun a => v + r • a) '' K l)
        (v + r • o1annPairPt l) (v + r • o1annHub p.d) ≤ ENNReal.ofReal (M l * s) := hpair l
    have hsub : (fun a => v + r • a) '' K l ⊆ o1Work v r := by
      rintro _ ⟨x, hx, rfl⟩
      exact o1ann_psi_work c₀ ρ (hK l hx)
    calc _ ≤ S19.pairInternal (E h).toExtMetric ((fun a => v + r • a) '' K l)
          (v + r • o1annPairPt l) (v + r • o1annHub p.d) := o1ann_pi_anti _ hsub _ _
      _ ≤ ENNReal.ofReal (M l * s) := h1
      _ ≤ ENNReal.ofReal (Mt * s) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hMl l) hs.le)
  have hC0 : (0 : ℝ) ≤ 2 * (C : ℝ) := by positivity
  refine o1ann_succ_of_clauses (E h).toExtMetric hval hr hs hC0 hMt (hub := ψ (o1annHub p.d))
    hcross ?_ ?_
  · intro y hy
    set x := ψ.symm y with hxdef
    have hyx : y = ψ x := (ψ.apply_symm_apply y).symm
    have hx : cubicalRadius x = 3 / 2 := by
      have := o1ann_psi_cr c₀ ρ x
      rw [← hψdef, ← hyx, hy] at this
      have h2 : r * cubicalRadius x = r * (3 / 2) := by rw [← this]; ring
      exact mul_left_cancel₀ hr.ne' h2
    obtain ⟨k, hk, hxk⟩ := o1ann_site_cover hx
    refine ⟨ψ '' (dcube (o1annSiteQ k) 5 aI).openSet, ψ '' (dcube (o1annSiteQ k) 5 aO).openSet,
      ψ '' stdWork (o1annSiteQ k) 5, ψ (HigherDimLFPP.ratPt (o1annSiteQ k)), ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · rw [hyx]; exact mem_image_of_mem ψ hxk
    · rintro w hw ⟨x', hx', rfl⟩
      refine o1ann_site_far hk ?_ hx'
      rw [o1ann_psi_cr] at hw
      rcases hw with hw | hw
      · left
        exact mul_left_cancel₀ hr.ne' (hw.trans (mul_one r).symm)
      · right
        exact mul_left_cancel₀ hr.ne' (hw.trans (mul_comm 2 r))
    · rintro _ ⟨x', hx', rfl⟩
      exact o1ann_psi_work c₀ ρ (o1ann_site_work hk hx')
    · exact o1ann_allArm_placed (E h).toExtMetric c₀ (o1annSiteQ k) 5 ρ.2 hC (hcode k hk)
    · exact mem_image_of_mem ψ (o1ann_sitePt_hole k)
    · rintro ⟨x', hx', hx'eq⟩
      have := ψ.injective hx'eq
      subst this
      exact o1ann_hub_far hk hx'
    · exact hpairW (Sum.inl ⟨k, hk⟩)
  · rintro _ ⟨e, he, rfl⟩
    exact hpairW (Sum.inr ⟨e, he⟩)

/-! ## §3. The tail of the label event, uniformly over labels -/

/-- **The label event fails with small probability, uniformly over all labels.** -/
theorem o1ann_lab_tail (p : Parameters) (hQ : 0 < Q p) {E : Rule p} (hE : Canonical p E)
    {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) (E0 : Finset (Space p.d))
    (hE0 : ∀ e ∈ E0, 1 / 2 < cubicalRadius e ∧ cubicalRadius e < 3) {β : ℝ} (hβ : 0 < β) :
    ∃ K : O1AnnPairIdx p.d E0 → Set (Space p.d), (∀ l, IsCompact (K l) ∧ K l ⊆ o1Work 0 1) ∧
    ∃ (a : ℝ) (C : ℝ≥0) (M : O1AnnPairIdx p.d E0 → ℝ), 0 < a ∧ 0 < C ∧ (∀ l, 0 < M l) ∧
      ∀ (c₀ : Fin p.d → ℚ) (ρ : {r : ℚ // 0 < r}),
        i11Law p {h | ¬ o1annLab p E c E0 a C K M c₀ ρ h} ≤
          ENNReal.ofReal ((1 + (o1annSites p.d).card + Fintype.card (O1AnnPairIdx p.d E0)) * β) := by
  have hd2 : 2 ≤ p.d := i11_two_le_dim p
  have hd0 : 0 < p.d := by omega
  -- the compacts of the fixed pairs
  have hbuf : ∀ l : O1AnnPairIdx p.d E0, ∃ (W : TopologicalSpace.Opens (Space p.d))
      (K : Set (Space p.d)), IsConnected (W : Set (Space p.d)) ∧ o1annPairPt l ∈ W ∧
        o1annHub p.d ∈ W ∧ IsCompact K ∧ (W : Set (Space p.d)) ⊆ K ∧ K ⊆ o1Work 0 1 :=
    fun l => o1fam_buffer o1ann_work_open (o1ann_work_connected hd2) (o1ann_pairPt_work hE0 l)
      (o1ann_hub_work hd0)
  choose W K hWc hxW hyW hKc hWK hKV using hbuf
  have htail : ∀ l, ∃ M : ℝ, 0 < M ∧ ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
      i11Law p (o1famIntEvent p E c (K l) M r z (o1annPairPt l) (o1annHub p.d))ᶜ ≤
        ENNReal.ofReal β :=
    fun l => o1fam_intTail p hQ hE hc (W l) (hWc l) (hxW l) (hyW l) (hKc l) (hWK l) hβ
  choose M hM hMt using htail
  obtain ⟨a, ha, hcross⟩ := c7r_crossD p hQ hE hc (ρ₁ := 1) one_pos β hβ
  obtain ⟨C, hC, hcode⟩ := o1ann_codeTail p hQ hE hc hβ
  refine ⟨K, fun l => ⟨hKc l, hKV l⟩, a, C, M, ha, hC, hM, fun c₀ ρ => ?_⟩
  have hr : (0 : ℝ) < ρ.1 := by exact_mod_cast ρ.2
  set S1 : Set (Distribution p.d) := {h | ¬ MiddleShellLowerCrossing (E h).toExtMetric
    (HigherDimLFPP.ratPt c₀) (ρ.1 : ℝ) (a * i11RawUnit p c (ρ.1 : ℝ) (HigherDimLFPP.ratPt c₀) h)}
  set S2 : (Fin p.d → ℤ) → Set (Distribution p.d) := fun k => {h | ¬ CodeGood
    (fun x y => (E h).toExtMetric (x, y))
      (o1annPsi c₀ ρ '' stdWork (o1annSiteQ k) 5) (o1annPsi c₀ ρ '' stdWork (o1annSiteQ k) 5)
      (o1annCube c₀ ρ.1 ρ.2 (dcube (o1annSiteQ k) 5 aI))
      (o1annCube c₀ ρ.1 ρ.2 (dcube (o1annSiteQ k) 5 aO)) C}
  set S3 : O1AnnPairIdx p.d E0 → Set (Distribution p.d) := fun l =>
    (o1famIntEvent p E c (K l) (M l) (ρ.1 : ℝ) (HigherDimLFPP.ratPt c₀) (o1annPairPt l)
      (o1annHub p.d))ᶜ
  have hsub : {h | ¬ o1annLab p E c E0 a C K M c₀ ρ h} ⊆
      S1 ∪ (⋃ k ∈ o1annSites p.d, S2 k) ∪ ⋃ l, S3 l := by
    intro h hh
    simp only [mem_ofPred_eq, o1annLab, not_and_or, not_forall] at hh
    rcases hh with h1 | ⟨k, hk, h2⟩ | ⟨l, h3⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (mem_biUnion hk h2))
    · exact Or.inr (mem_iUnion.2 ⟨l, h3⟩)
  have h1 : i11Law p S1 ≤ ENNReal.ofReal β := by
    have := hcross (ρ.1 : ℝ) hr (HigherDimLFPP.ratPt c₀)
    simpa only [one_mul] using this
  have h2 : i11Law p (⋃ k ∈ o1annSites p.d, S2 k) ≤
      (o1annSites p.d).card * ENNReal.ofReal β := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ k ∈ o1annSites p.d, i11Law p (S2 k) ≤ ∑ _k ∈ o1annSites p.d, ENNReal.ofReal β :=
          Finset.sum_le_sum fun k _ => hcode (o1annSiteQ k) 5 c₀ ρ.1 ρ.2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : i11Law p (⋃ l, S3 l) ≤ Fintype.card (O1AnnPairIdx p.d E0) * ENNReal.ofReal β := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    calc ∑ l, i11Law p (S3 l) ≤ ∑ _l : O1AnnPairIdx p.d E0, ENNReal.ofReal β :=
          Finset.sum_le_sum fun l _ => hMt l (ρ.1 : ℝ) hr (HigherDimLFPP.ratPt c₀)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc _ ≤ i11Law p (S1 ∪ (⋃ k ∈ o1annSites p.d, S2 k) ∪ ⋃ l, S3 l) := measure_mono hsub
    _ ≤ i11Law p S1 + i11Law p (⋃ k ∈ o1annSites p.d, S2 k) + i11Law p (⋃ l, S3 l) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal β + (o1annSites p.d).card * ENNReal.ofReal β +
          Fintype.card (O1AnnPairIdx p.d E0) * ENNReal.ofReal β := by gcongr
    _ = ENNReal.ofReal ((1 + (o1annSites p.d).card + Fintype.card (O1AnnPairIdx p.d E0)) * β) := by
        rw [add_mul, add_mul, one_mul, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

end PositiveQMetric

#print axioms PositiveQMetric.o1ann_succ_of_lab
#print axioms PositiveQMetric.o1ann_lab_tail
